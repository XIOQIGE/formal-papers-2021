module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental

/-!
# Within-Host Cholera Model Definitions

This module defines the parameters, vector fields, absorbing sets, linearizations, equilibria, and
singular-limit slow manifold for the within-host cholera model with quadratic pathogen Allee effect
and slow immune response:

1. **Model parameters and sign regimes**: `Cholera.WithinHostParams` bundles the eight real rate
   parameters `(Λ, μ, α, γ, δ, ε, κ, c)` without embedded `Prop` fields, accompanied by the
   nonnegativity predicate `Cholera.WithinHostParams.IsNonneg`, the dissipative positivity
   predicate `Cholera.WithinHostParams.IsDissipativePos`, and strict positivity
   `Cholera.WithinHostParams.IsPos`.
2. **Full 3D within-host vector field**: `Cholera.withinHostField` defines the autonomous ODE right
   hand side on `EuclideanSpace ℝ (Fin 3)` for `(T, P, W)`, together with continuity, inward
   boundary pointing on `ODE.nonnegOrthant (Fin 3)`, explicit Lipschitz bounds on
   `ODE.boxCube (Fin 3) 0 M`, and global local Lipschitz regularity on `Set.univ`.
3. **Absorbing sets**: `Cholera.withinHostAbsorbingSetOrig` (written with denominator `μ + γ`) and
   `Cholera.withinHostAbsorbingSet` (with uniform dissipation rate `min μ γ`), together with
   closedness, hypercube inclusion, and compactness.
4. **Fast `(T, P)` subsystem and Jacobian**: `Cholera.fastGamma`, `Cholera.fastWithinHostField`,
   and `Cholera.fastJacobian` on `Fin 2 → ℝ` for frozen immune level `W`, with trace and
   determinant formulas, `C¹` smoothness `Cholera.contDiff_fastWithinHostField`, and Fréchet
   derivative `Cholera.hasFDerivAt_fastWithinHostField`.
5. **Stationary points, slow manifold, and simulation benchmark**: `Cholera.fastDFE`,
   `Cholera.fastDiscriminant`, `Cholera.fastEndemicP`, `Cholera.fastEndemicEquilibrium`,
   `Cholera.slowManifoldW`, and the positive numerical benchmark `Cholera.choleraSimParams`.

## Main declarations

- `Cholera.WithinHostParams`, `Cholera.WithinHostParams.IsNonneg`,
  `Cholera.WithinHostParams.IsDissipativePos`, `Cholera.WithinHostParams.IsPos`
- `Cholera.withinHostField`, `Cholera.continuous_withinHostField`,
  `Cholera.withinHostField_inward`, `Cholera.lipschitzOnWith_withinHostField_boxCube`,
  `Cholera.locallyLipschitzOn_withinHostField`
- `Cholera.withinHostAbsorbingSetOrig`, `Cholera.withinHostAbsorbingSet`,
  `Cholera.withinHostAbsorbingSet_subset_boxCube`, `Cholera.isCompact_withinHostAbsorbingSet`
- `Cholera.fastGamma`, `Cholera.fastWithinHostField`, `Cholera.fastJacobian`,
  `Cholera.fastJacobian_trace`, `Cholera.fastJacobian_det`,
  `Cholera.contDiff_fastWithinHostField`, `Cholera.hasFDerivAt_fastWithinHostField`
- `Cholera.fastDFE`, `Cholera.fastDiscriminant`, `Cholera.fastEndemicP`,
  `Cholera.fastEndemicEquilibrium`, `Cholera.slowManifoldW`
- `Cholera.choleraSimParams`, `Cholera.choleraSimParams_isPos`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 2.
- System `\label{1}` (Section 2.1): `Cholera.WithinHostParams`, `Cholera.withinHostField`.
- Positivity and absorbing set (Section 2.2): `Cholera.withinHostField_inward`,
  `Cholera.withinHostAbsorbingSetOrig`, `Cholera.withinHostAbsorbingSet`,
  `Cholera.isCompact_withinHostAbsorbingSet`.
- Fast subsystem `\label{2}`, equilibria `\label{3}`, `\label{5}`–`\label{6}`, Proposition
  `\label{a}`, and Jacobian `\label{4}` (Section 2.3.1): `Cholera.fastGamma`,
  `Cholera.fastWithinHostField`, `Cholera.fastJacobian`, `Cholera.fastDFE`,
  `Cholera.fastDiscriminant`, `Cholera.fastEndemicP`, `Cholera.fastEndemicEquilibrium`.
- Numerical simulation parameters (Section 2.3.1): `Cholera.choleraSimParams`,
  `Cholera.choleraSimParams_isPos`.
- Singular-limit slow system `\label{10}` and slow manifold `W = φ(P)` (Section 2.3.2):
  `Cholera.slowManifoldW`.

## Formalization Notes

- In Section 2.2 of `arXiv:2105.12675v1`, the differential inequality for `N = T + P` bounds
  `-μ T - γ P` above by `-(μ + γ) N` to define the candidate absorbing set with denominator
  `μ + γ` (`Cholera.withinHostAbsorbingSetOrig`). When `μ ≠ γ` on the nonnegative orthant, the
  sharp uniform linear dissipation rate for `T + P` is `min μ γ`, captured by
  `Cholera.withinHostAbsorbingSet`.
-/

@[expose] public section

open Matrix Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Within-Host Model Parameters and Positivity Regimes -/

/-- Rate parameters `(Λ, μ, α, γ, δ, ε, κ, c)` for the within-host cholera ODE system modeling
target cells `T`, cholera pathogen load `P`, and immune response `W`. -/
@[ext]
structure WithinHostParams where
  /-- Production rate of healthy target cells. -/
  Λ : ℝ
  /-- Natural death rate of healthy target cells. -/
  μ : ℝ
  /-- Infection rate of target cells under quadratic pathogen Allee incidence. -/
  α : ℝ
  /-- Natural clearance/death rate of cholera pathogens. -/
  γ : ℝ
  /-- Immune-mediated clearance rate of cholera pathogens. -/
  δ : ℝ
  /-- Slow time-scale separation factor of the immune response. -/
  ε : ℝ
  /-- Activation rate of the immune response per unit pathogen load. -/
  κ : ℝ
  /-- Self-deactivation rate of the immune response. -/
  c : ℝ

namespace WithinHostParams

/-- All eight within-host rate parameters `(Λ, μ, α, γ, δ, ε, κ, c)` are nonnegative. -/
def IsNonneg (p : WithinHostParams) : Prop :=
  0 ≤ p.Λ ∧ 0 ≤ p.μ ∧ 0 ≤ p.α ∧ 0 ≤ p.γ ∧ 0 ≤ p.δ ∧ 0 ≤ p.ε ∧ 0 ≤ p.κ ∧ 0 ≤ p.c

/-- Defining equality for `Cholera.WithinHostParams.IsNonneg`. -/
theorem isNonneg_def (p : WithinHostParams) :
    p.IsNonneg =
      (0 ≤ p.Λ ∧ 0 ≤ p.μ ∧ 0 ≤ p.α ∧ 0 ≤ p.γ ∧ 0 ≤ p.δ ∧ 0 ≤ p.ε ∧ 0 ≤ p.κ ∧ 0 ≤ p.c) := rfl

@[simp, grind =]
theorem isNonneg_iff {p : WithinHostParams} :
    p.IsNonneg ↔
      0 ≤ p.Λ ∧ 0 ≤ p.μ ∧ 0 ≤ p.α ∧ 0 ≤ p.γ ∧ 0 ≤ p.δ ∧ 0 ≤ p.ε ∧ 0 ≤ p.κ ∧ 0 ≤ p.c := Iff.rfl

namespace IsNonneg

theorem Λ_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.Λ := h.1
theorem μ_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.μ := h.2.1
theorem α_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.α := h.2.2.1
theorem γ_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.γ := h.2.2.2.1
theorem δ_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.δ := h.2.2.2.2.1
theorem ε_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.ε := h.2.2.2.2.2.1
theorem κ_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.κ := h.2.2.2.2.2.2.1
theorem c_nonneg {p : WithinHostParams} (h : p.IsNonneg) : 0 ≤ p.c := h.2.2.2.2.2.2.2

end IsNonneg

/-- Nonnegative within-host parameters whose linear dissipation rates `μ`, `γ`, `ε`, and `c` are
strictly positive. -/
def IsDissipativePos (p : WithinHostParams) : Prop :=
  p.IsNonneg ∧ 0 < p.μ ∧ 0 < p.γ ∧ 0 < p.ε ∧ 0 < p.c

/-- Defining equality for `Cholera.WithinHostParams.IsDissipativePos`. -/
theorem isDissipativePos_def (p : WithinHostParams) :
    p.IsDissipativePos = (p.IsNonneg ∧ 0 < p.μ ∧ 0 < p.γ ∧ 0 < p.ε ∧ 0 < p.c) := rfl

@[grind =]
theorem isDissipativePos_iff {p : WithinHostParams} :
    p.IsDissipativePos ↔ p.IsNonneg ∧ 0 < p.μ ∧ 0 < p.γ ∧ 0 < p.ε ∧ 0 < p.c := Iff.rfl

namespace IsDissipativePos

theorem isNonneg {p : WithinHostParams} (h : p.IsDissipativePos) : p.IsNonneg := h.1
theorem μ_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < p.μ := h.2.1
theorem γ_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < p.γ := h.2.2.1
theorem ε_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < p.ε := h.2.2.2.1
theorem c_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < p.c := h.2.2.2.2

/-- Under `IsDissipativePos`, `μ + γ` is strictly positive. -/
theorem μ_add_γ_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < p.μ + p.γ :=
  add_pos h.μ_pos h.γ_pos

/-- Under `IsDissipativePos`, `min μ γ` is strictly positive. -/
theorem min_μ_γ_pos {p : WithinHostParams} (h : p.IsDissipativePos) : 0 < min p.μ p.γ :=
  lt_min h.μ_pos h.γ_pos

end IsDissipativePos

/-- All eight within-host rate parameters `(Λ, μ, α, γ, δ, ε, κ, c)` are strictly positive. -/
def IsPos (p : WithinHostParams) : Prop :=
  0 < p.Λ ∧ 0 < p.μ ∧ 0 < p.α ∧ 0 < p.γ ∧ 0 < p.δ ∧ 0 < p.ε ∧ 0 < p.κ ∧ 0 < p.c

/-- Defining equality for `Cholera.WithinHostParams.IsPos`. -/
theorem isPos_def (p : WithinHostParams) :
    p.IsPos =
      (0 < p.Λ ∧ 0 < p.μ ∧ 0 < p.α ∧ 0 < p.γ ∧ 0 < p.δ ∧ 0 < p.ε ∧ 0 < p.κ ∧ 0 < p.c) := rfl

@[simp, grind =]
theorem isPos_iff {p : WithinHostParams} :
    p.IsPos ↔
      0 < p.Λ ∧ 0 < p.μ ∧ 0 < p.α ∧ 0 < p.γ ∧ 0 < p.δ ∧ 0 < p.ε ∧ 0 < p.κ ∧ 0 < p.c := Iff.rfl

namespace IsPos

theorem Λ_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.Λ := h.1
theorem μ_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.μ := h.2.1
theorem α_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.α := h.2.2.1
theorem γ_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.γ := h.2.2.2.1
theorem δ_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.δ := h.2.2.2.2.1
theorem ε_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.ε := h.2.2.2.2.2.1
theorem κ_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.κ := h.2.2.2.2.2.2.1
theorem c_pos {p : WithinHostParams} (h : p.IsPos) : 0 < p.c := h.2.2.2.2.2.2.2

/-- Strictly positive parameters are nonnegative. -/
theorem isNonneg {p : WithinHostParams} (h : p.IsPos) : p.IsNonneg :=
  ⟨h.Λ_pos.le, h.μ_pos.le, h.α_pos.le, h.γ_pos.le,
    h.δ_pos.le, h.ε_pos.le, h.κ_pos.le, h.c_pos.le⟩

/-- Strictly positive parameters satisfy `IsDissipativePos`. -/
theorem isDissipativePos {p : WithinHostParams} (h : p.IsPos) : p.IsDissipativePos :=
  ⟨h.isNonneg, h.μ_pos, h.γ_pos, h.ε_pos, h.c_pos⟩

end IsPos

end WithinHostParams

/-! ## 2. Full 3D Within-Host Vector Field -/

/-- Autonomous vector field on `EuclideanSpace ℝ (Fin 3)` for the 3D within-host cholera model with
state `x = (T, P, W)`:
`(Λ - μ T - α P² T, α P² T - γ P - δ P W, ε (κ P - c W))`. -/
def withinHostField (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
      p.α * x 1 ^ 2 * x 0 - p.γ * x 1 - p.δ * x 1 * x 2,
      p.ε * (p.κ * x 1 - p.c * x 2)]

/-- Defining equality for `Cholera.withinHostField`. -/
theorem withinHostField_def (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) :
    withinHostField p x = WithLp.toLp 2
      ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
        p.α * x 1 ^ 2 * x 0 - p.γ * x 1 - p.δ * x 1 * x 2,
        p.ε * (p.κ * x 1 - p.c * x 2)] := rfl

@[simp, grind =]
theorem withinHostField_apply_zero (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) :
    withinHostField p x 0 = p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0 := rfl

@[simp, grind =]
theorem withinHostField_apply_one (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) :
    withinHostField p x 1 = p.α * x 1 ^ 2 * x 0 - p.γ * x 1 - p.δ * x 1 * x 2 := rfl

@[simp, grind =]
theorem withinHostField_apply_two (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) :
    withinHostField p x 2 = p.ε * (p.κ * x 1 - p.c * x 2) := rfl

/-- Coordinatewise evaluation formula for `Cholera.withinHostField`. -/
theorem withinHostField_apply (p : WithinHostParams) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    withinHostField p x i =
      ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
        p.α * x 1 ^ 2 * x 0 - p.γ * x 1 - p.δ * x 1 * x 2,
        p.ε * (p.κ * x 1 - p.c * x 2)] i := rfl

/-- `Cholera.withinHostField p` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_withinHostField (p : WithinHostParams) : Continuous (withinHostField p) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  fin_cases i <;> dsimp <;> fun_prop

/-- Under nonnegative parameters `p.IsNonneg`, `Cholera.withinHostField p` points inward on every
boundary face `y i = 0` of `ODE.nonnegOrthant (Fin 3)`. -/
theorem withinHostField_inward {p : WithinHostParams} (hp : p.IsNonneg)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.nonnegOrthant (Fin 3))
    {i : Fin 3} (hyi : y i = 0) :
    0 ≤ withinHostField p y i := by
  fin_cases i <;> dsimp at hyi ⊢
  · rw [hyi]
    linarith [hp.Λ_nonneg]
  · rw [hyi]
    norm_num
  · rw [hyi, mul_zero, sub_zero]
    exact mul_nonneg hp.ε_nonneg (mul_nonneg hp.κ_nonneg (ODE.mem_nonnegOrthant_iff.mp hy 1))

private lemma abs_coord_le_norm_fin3 (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |z i| ≤ ‖z‖ := by
  have hsq : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg z)

private lemma norm_le_sum_abs_fin3 (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  have hsum_nonneg : 0 ≤ |z 0| + |z 1| + |z 2| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg z) hsum_nonneg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_abs (z 0), sq_abs (z 1), sq_abs (z 2),
    abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]

private lemma lipschitzOnWith_withinHostField_abs_le (p : WithinHostParams) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith
      (‖p.μ‖₊ + ‖p.γ‖₊ + 6 * ‖p.α‖₊ * ‖M‖₊ ^ 2 + 2 * ‖p.δ‖₊ * ‖M‖₊ +
        ‖p.ε‖₊ * (‖p.κ‖₊ + ‖p.c‖₊))
      (withinHostField p) {x : EuclideanSpace ℝ (Fin 3) | ∀ i, |x i| ≤ M} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set d := ‖x - y‖
  have hd0 : |x 0 - y 0| ≤ d := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm_fin3 (x - y) 0
  have hd1 : |x 1 - y 1| ≤ d := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm_fin3 (x - y) 1
  have hd2 : |x 2 - y 2| ≤ d := by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm_fin3 (x - y) 2
  have hx0 : |x 0| ≤ M := hx 0
  have hx2 : |x 2| ≤ M := hx 2
  have hy1 : |y 1| ≤ M := hy 1
  have hx1y1 : |x 1 + y 1| ≤ 2 * M :=
    (abs_add_le (x 1) (y 1)).trans (by linarith [hx 1, hy 1])
  have hy1_sq : |y 1 ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
  have hquad1 : |p.α * y 1 ^ 2 * (x 0 - y 0)| ≤ |p.α| * M ^ 2 * d := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy1_sq (abs_nonneg p.α)) hd0
      (abs_nonneg _) (by positivity)
  have hquad2 : |p.α * x 0 * (x 1 + y 1) * (x 1 - y 1)| ≤ 2 * |p.α| * M ^ 2 * d := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |p.α| * |x 0| ≤ |p.α| * M := mul_le_mul_of_nonneg_left hx0 (abs_nonneg p.α)
    have h2 : |p.α| * |x 0| * |x 1 + y 1| ≤ |p.α| * M * (2 * M) :=
      mul_le_mul h1 hx1y1 (abs_nonneg _) (by positivity)
    exact (mul_le_mul h2 hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbilin1 : |p.δ * x 2 * (x 1 - y 1)| ≤ |p.δ| * M * d := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx2 (abs_nonneg p.δ)) hd1
      (abs_nonneg _) (by positivity)
  have hbilin2 : |p.δ * y 1 * (x 2 - y 2)| ≤ |p.δ| * M * d := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy1 (abs_nonneg p.δ)) hd2
      (abs_nonneg _) (by positivity)
  have hc0 : |(withinHostField p x - withinHostField p y) 0| ≤
      (|p.μ| + 3 * |p.α| * M ^ 2) * d := by
    rw [PiLp.sub_apply, withinHostField_apply_zero, withinHostField_apply_zero,
      show (p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0) -
          (p.Λ - p.μ * y 0 - p.α * y 1 ^ 2 * y 0) =
        -(p.μ * (x 0 - y 0)) - p.α * y 1 ^ 2 * (x 0 - y 0) -
          p.α * x 0 * (x 1 + y 1) * (x 1 - y 1) by ring]
    have ha := abs_sub (-(p.μ * (x 0 - y 0)) - p.α * y 1 ^ 2 * (x 0 - y 0))
      (p.α * x 0 * (x 1 + y 1) * (x 1 - y 1))
    have hb := abs_sub (-(p.μ * (x 0 - y 0))) (p.α * y 1 ^ 2 * (x 0 - y 0))
    rw [abs_neg, abs_mul] at hb
    have hμ0 : |p.μ| * |x 0 - y 0| ≤ |p.μ| * d := mul_le_mul_of_nonneg_left hd0 (abs_nonneg p.μ)
    linarith
  have hc1 : |(withinHostField p x - withinHostField p y) 1| ≤
      (3 * |p.α| * M ^ 2 + |p.γ| + 2 * |p.δ| * M) * d := by
    rw [PiLp.sub_apply, withinHostField_apply_one, withinHostField_apply_one,
      show (p.α * x 1 ^ 2 * x 0 - p.γ * x 1 - p.δ * x 1 * x 2) -
          (p.α * y 1 ^ 2 * y 0 - p.γ * y 1 - p.δ * y 1 * y 2) =
        (p.α * y 1 ^ 2 * (x 0 - y 0) + p.α * x 0 * (x 1 + y 1) * (x 1 - y 1)) -
          p.γ * (x 1 - y 1) - p.δ * x 2 * (x 1 - y 1) - p.δ * y 1 * (x 2 - y 2) by ring]
    have h1 := abs_sub
      ((p.α * y 1 ^ 2 * (x 0 - y 0) + p.α * x 0 * (x 1 + y 1) * (x 1 - y 1)) -
        p.γ * (x 1 - y 1) - p.δ * x 2 * (x 1 - y 1))
      (p.δ * y 1 * (x 2 - y 2))
    have h2 := abs_sub
      ((p.α * y 1 ^ 2 * (x 0 - y 0) + p.α * x 0 * (x 1 + y 1) * (x 1 - y 1)) -
        p.γ * (x 1 - y 1))
      (p.δ * x 2 * (x 1 - y 1))
    have h3 := abs_sub
      (p.α * y 1 ^ 2 * (x 0 - y 0) + p.α * x 0 * (x 1 + y 1) * (x 1 - y 1))
      (p.γ * (x 1 - y 1))
    have h4 := abs_add_le
      (p.α * y 1 ^ 2 * (x 0 - y 0)) (p.α * x 0 * (x 1 + y 1) * (x 1 - y 1))
    rw [abs_mul] at h3
    have hγ1 : |p.γ| * |x 1 - y 1| ≤ |p.γ| * d := mul_le_mul_of_nonneg_left hd1 (abs_nonneg p.γ)
    linarith
  have hc2 : |(withinHostField p x - withinHostField p y) 2| ≤
      |p.ε| * (|p.κ| + |p.c|) * d := by
    rw [PiLp.sub_apply, withinHostField_apply_two, withinHostField_apply_two,
      show p.ε * (p.κ * x 1 - p.c * x 2) - p.ε * (p.κ * y 1 - p.c * y 2) =
        p.ε * (p.κ * (x 1 - y 1) - p.c * (x 2 - y 2)) by ring, abs_mul]
    have hinner : |p.κ * (x 1 - y 1) - p.c * (x 2 - y 2)| ≤ (|p.κ| + |p.c|) * d := by
      have ha := abs_sub (p.κ * (x 1 - y 1)) (p.c * (x 2 - y 2))
      rw [abs_mul, abs_mul] at ha
      have hκ1 : |p.κ| * |x 1 - y 1| ≤ |p.κ| * d := mul_le_mul_of_nonneg_left hd1 (abs_nonneg p.κ)
      have hc2' : |p.c| * |x 2 - y 2| ≤ |p.c| * d := mul_le_mul_of_nonneg_left hd2 (abs_nonneg p.c)
      linarith
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg p.ε)).trans_eq (by ring)
  have hsum := norm_le_sum_abs_fin3 (withinHostField p x - withinHostField p y)
  push_cast
  simp only [Real.norm_eq_abs, abs_of_nonneg hM]
  linarith

/-- Explicit Lipschitz constant for `Cholera.withinHostField p` on the hypercube
`ODE.boxCube (Fin 3) 0 M` (`0 ≤ M`). -/
theorem lipschitzOnWith_withinHostField_boxCube (p : WithinHostParams) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith
      (‖p.μ‖₊ + ‖p.γ‖₊ + 6 * ‖p.α‖₊ * ‖M‖₊ ^ 2 + 2 * ‖p.δ‖₊ * ‖M‖₊ +
        ‖p.ε‖₊ * (‖p.κ‖₊ + ‖p.c‖₊))
      (withinHostField p) (ODE.boxCube (Fin 3) 0 M) :=
  (lipschitzOnWith_withinHostField_abs_le p hM).mono fun x hx i ↦ by
    have hxi := ODE.mem_boxCube_iff.mp hx i
    rw [abs_of_nonneg hxi.1]
    exact hxi.2

/-- `Cholera.withinHostField p` is locally Lipschitz on all of `EuclideanSpace ℝ (Fin 3)`. -/
theorem locallyLipschitzOn_withinHostField (p : WithinHostParams) :
    LocallyLipschitzOn Set.univ (withinHostField p) := by
  intro z _
  let M : ℝ := ‖z‖ + 1
  have hM : 0 ≤ M := by positivity
  refine ⟨‖p.μ‖₊ + ‖p.γ‖₊ + 6 * ‖p.α‖₊ * ‖M‖₊ ^ 2 + 2 * ‖p.δ‖₊ * ‖M‖₊ +
      ‖p.ε‖₊ * (‖p.κ‖₊ + ‖p.c‖₊),
    closedBall 0 M,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem (by simp [M])),
    (lipschitzOnWith_withinHostField_abs_le p hM).mono fun x hx i ↦
      (abs_coord_le_norm_fin3 x i).trans (mem_closedBall_zero_iff.mp hx)⟩

/-! ## 3. Absorbing Sets for the 3D Within-Host System -/

/-- Candidate absorbing set written in the source paper with denominator `μ + γ`:
`{x ∈ ℝ₊³ | T + P ≤ Λ / (μ + γ) + 1 ∧ W ≤ κ Λ / (c (μ + γ)) + 1}`. -/
def withinHostAbsorbingSetOrig (p : WithinHostParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧
    x 0 + x 1 ≤ p.Λ / (p.μ + p.γ) + 1 ∧
    x 2 ≤ p.κ * p.Λ / (p.c * (p.μ + p.γ)) + 1}

/-- Defining equality for `Cholera.withinHostAbsorbingSetOrig`. -/
theorem withinHostAbsorbingSetOrig_def (p : WithinHostParams) :
    withinHostAbsorbingSetOrig p =
      {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧
        x 0 + x 1 ≤ p.Λ / (p.μ + p.γ) + 1 ∧
        x 2 ≤ p.κ * p.Λ / (p.c * (p.μ + p.γ)) + 1} := rfl

@[simp, grind =]
theorem mem_withinHostAbsorbingSetOrig_iff {p : WithinHostParams}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ withinHostAbsorbingSetOrig p ↔
      x ∈ ODE.nonnegOrthant (Fin 3) ∧
        x 0 + x 1 ≤ p.Λ / (p.μ + p.γ) + 1 ∧
        x 2 ≤ p.κ * p.Λ / (p.c * (p.μ + p.γ)) + 1 := Iff.rfl

/-- Compact absorbing set for the 3D within-host system using the uniform linear dissipation rate
`min μ γ`:
`{x ∈ ℝ₊³ | T + P ≤ Λ / min μ γ + 1 ∧ W ≤ κ Λ / (c * min μ γ) + 1}`. -/
def withinHostAbsorbingSet (p : WithinHostParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧
    x 0 + x 1 ≤ p.Λ / min p.μ p.γ + 1 ∧
    x 2 ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + 1}

/-- Defining equality for `Cholera.withinHostAbsorbingSet`. -/
theorem withinHostAbsorbingSet_def (p : WithinHostParams) :
    withinHostAbsorbingSet p =
      {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧
        x 0 + x 1 ≤ p.Λ / min p.μ p.γ + 1 ∧
        x 2 ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + 1} := rfl

@[simp, grind =]
theorem mem_withinHostAbsorbingSet_iff {p : WithinHostParams}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ withinHostAbsorbingSet p ↔
      x ∈ ODE.nonnegOrthant (Fin 3) ∧
        x 0 + x 1 ≤ p.Λ / min p.μ p.γ + 1 ∧
        x 2 ≤ p.κ * p.Λ / (p.c * min p.μ p.γ) + 1 := Iff.rfl

private lemma isCompact_nonneg_sum_cap (B₁ B₂ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) |
      x ∈ ODE.nonnegOrthant (Fin 3) ∧ x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂} := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      x ∈ ODE.nonnegOrthant (Fin 3) ∧ x 0 + x 1 ≤ B₁ ∧ x 2 ≤ B₂} :=
    (ODE.isClosed_nonnegOrthant (Fin 3)).inter
      ((isClosed_Iic.preimage (h0.add h1)).inter (isClosed_Iic.preimage h2))
  let M : ℝ := max (max B₁ B₂) 0
  refine isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.mpr ⟨3 * M, fun x hx ↦ ?_⟩)
  rcases hx with ⟨hnn, h01, hx2⟩
  have hx0_nn : 0 ≤ x 0 := ODE.mem_nonnegOrthant_iff.mp hnn 0
  have hx1_nn : 0 ≤ x 1 := ODE.mem_nonnegOrthant_iff.mp hnn 1
  have hx2_nn : 0 ≤ x 2 := ODE.mem_nonnegOrthant_iff.mp hnn 2
  have hB₁ : B₁ ≤ M := (le_max_left B₁ B₂).trans (le_max_left _ _)
  have hB₂ : B₂ ≤ M := (le_max_right B₁ B₂).trans (le_max_left _ _)
  have hc0 : |x 0| ≤ M := by rw [abs_of_nonneg hx0_nn]; linarith
  have hc1 : |x 1| ≤ M := by rw [abs_of_nonneg hx1_nn]; linarith
  have hc2 : |x 2| ≤ M := by rw [abs_of_nonneg hx2_nn]; linarith
  exact (norm_le_sum_abs_fin3 x).trans (by linarith)

/-- `Cholera.withinHostAbsorbingSet p` is contained in the closed hypercube bounded above by
`max (max (p.Λ / min p.μ p.γ + 1) (p.κ * p.Λ / (p.c * min p.μ p.γ) + 1)) 0`. -/
theorem withinHostAbsorbingSet_subset_boxCube (p : WithinHostParams) :
    withinHostAbsorbingSet p ⊆
      ODE.boxCube (Fin 3) 0
        (max (max (p.Λ / min p.μ p.γ + 1) (p.κ * p.Λ / (p.c * min p.μ p.γ) + 1)) 0) := by
  intro x hx i
  rcases hx with ⟨hnn, h01, hx2⟩
  have hx0_nn : 0 ≤ x 0 := ODE.mem_nonnegOrthant_iff.mp hnn 0
  have hx1_nn : 0 ≤ x 1 := ODE.mem_nonnegOrthant_iff.mp hnn 1
  have hx2_nn : 0 ≤ x 2 := ODE.mem_nonnegOrthant_iff.mp hnn 2
  have hB₁ : p.Λ / min p.μ p.γ + 1 ≤
      max (max (p.Λ / min p.μ p.γ + 1) (p.κ * p.Λ / (p.c * min p.μ p.γ) + 1)) 0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hB₂ : p.κ * p.Λ / (p.c * min p.μ p.γ) + 1 ≤
      max (max (p.Λ / min p.μ p.γ + 1) (p.κ * p.Λ / (p.c * min p.μ p.γ) + 1)) 0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  fin_cases i <;> dsimp
  · exact ⟨hx0_nn, by linarith⟩
  · exact ⟨hx1_nn, by linarith⟩
  · exact ⟨hx2_nn, hx2.trans hB₂⟩

/-- `Cholera.withinHostAbsorbingSet p` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_withinHostAbsorbingSet (p : WithinHostParams) :
    IsCompact (withinHostAbsorbingSet p) :=
  isCompact_nonneg_sum_cap _ _

/-- `Cholera.withinHostAbsorbingSetOrig p` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_withinHostAbsorbingSetOrig (p : WithinHostParams) :
    IsCompact (withinHostAbsorbingSetOrig p) :=
  isCompact_nonneg_sum_cap _ _

/-! ## 4. Fast `(T, P)` Subsystem and Linearization -/

/-- Effective pathogen clearance rate `Γ(W) = γ + δ W` in the fast subsystem at frozen immune
response `W`. -/
def fastGamma (p : WithinHostParams) (W : ℝ) : ℝ := p.γ + p.δ * W

/-- Defining equality for `Cholera.fastGamma`. -/
theorem fastGamma_def (p : WithinHostParams) (W : ℝ) : fastGamma p W = p.γ + p.δ * W := rfl

/-- When `p.IsNonneg` and `0 ≤ W`, `fastGamma p W` is nonnegative. -/
theorem fastGamma_nonneg {p : WithinHostParams} (hp : p.IsNonneg) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ fastGamma p W :=
  add_nonneg hp.γ_nonneg (mul_nonneg hp.δ_nonneg hW)

/-- When `p.IsDissipativePos` and `0 ≤ W`, `fastGamma p W` is strictly positive. -/
theorem fastGamma_pos {p : WithinHostParams} (hp : p.IsDissipativePos) {W : ℝ} (hW : 0 ≤ W) :
    0 < fastGamma p W :=
  add_pos_of_pos_of_nonneg hp.γ_pos (mul_nonneg hp.isNonneg.δ_nonneg hW)

/-- Planar fast-subsystem vector field on `Fin 2 → ℝ` for `x = (T, P)` at frozen immune level `W`:
`(Λ - μ T - α P² T, α P² T - (γ + δ W) P)`. -/
def fastWithinHostField (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
    p.α * x 1 ^ 2 * x 0 - (p.γ + p.δ * W) * x 1]

/-- Defining equality for `Cholera.fastWithinHostField`. -/
theorem fastWithinHostField_def (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) :
    fastWithinHostField p W x =
      ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
        p.α * x 1 ^ 2 * x 0 - (p.γ + p.δ * W) * x 1] := rfl

@[simp, grind =]
theorem fastWithinHostField_apply_zero (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) :
    fastWithinHostField p W x 0 = p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0 := rfl

@[simp, grind =]
theorem fastWithinHostField_apply_one (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) :
    fastWithinHostField p W x 1 = p.α * x 1 ^ 2 * x 0 - (p.γ + p.δ * W) * x 1 := rfl

/-- Coordinatewise evaluation formula for `Cholera.fastWithinHostField`. -/
theorem fastWithinHostField_apply (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    fastWithinHostField p W x i =
      ![p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0,
        p.α * x 1 ^ 2 * x 0 - (p.γ + p.δ * W) * x 1] i := rfl

/-- Jacobian matrix of `Cholera.fastWithinHostField p W` at state `(T, P)`:
`[[-μ - α P², -2 α P T], [α P², 2 α P T - fastGamma p W]]`. -/
def fastJacobian (p : WithinHostParams) (W T P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -p.μ - p.α * P ^ 2 else -2 * p.α * P * T
    else
      if j = 0 then p.α * P ^ 2 else 2 * p.α * P * T - fastGamma p W

/-- Defining equality for `Cholera.fastJacobian`. -/
theorem fastJacobian_def (p : WithinHostParams) (W T P : ℝ) :
    fastJacobian p W T P =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -p.μ - p.α * P ^ 2 else -2 * p.α * P * T
        else
          if j = 0 then p.α * P ^ 2 else 2 * p.α * P * T - fastGamma p W := rfl

@[simp, grind =]
theorem fastJacobian_apply_zero_zero (p : WithinHostParams) (W T P : ℝ) :
    fastJacobian p W T P 0 0 = -p.μ - p.α * P ^ 2 := rfl

@[simp, grind =]
theorem fastJacobian_apply_zero_one (p : WithinHostParams) (W T P : ℝ) :
    fastJacobian p W T P 0 1 = -2 * p.α * P * T := rfl

@[simp, grind =]
theorem fastJacobian_apply_one_zero (p : WithinHostParams) (W T P : ℝ) :
    fastJacobian p W T P 1 0 = p.α * P ^ 2 := rfl

@[simp, grind =]
theorem fastJacobian_apply_one_one (p : WithinHostParams) (W T P : ℝ) :
    fastJacobian p W T P 1 1 = 2 * p.α * P * T - fastGamma p W := rfl

/-- Trace of `Cholera.fastJacobian p W T P`:
`-μ - α P² + 2 α P T - fastGamma p W`. -/
theorem fastJacobian_trace (p : WithinHostParams) (W T P : ℝ) :
    (fastJacobian p W T P).trace = -p.μ - p.α * P ^ 2 + 2 * p.α * P * T - fastGamma p W := by
  rw [Matrix.trace_fin_two, fastJacobian_apply_zero_zero, fastJacobian_apply_one_one]
  ring

/-- Determinant of `Cholera.fastJacobian p W T P`, simplified via cancellation of the cubic
`± 2 α² P³ T` terms to `(μ + α P²) * fastGamma p W - 2 μ α P T`. -/
theorem fastJacobian_det (p : WithinHostParams) (W T P : ℝ) :
    (fastJacobian p W T P).det =
      (p.μ + p.α * P ^ 2) * fastGamma p W - 2 * p.μ * p.α * P * T := by
  rw [Matrix.det_fin_two, fastJacobian_apply_zero_zero, fastJacobian_apply_zero_one,
    fastJacobian_apply_one_zero, fastJacobian_apply_one_one]
  ring

/-- `Cholera.fastWithinHostField p W` is `C¹` smooth on `Fin 2 → ℝ`. -/
theorem contDiff_fastWithinHostField (p : WithinHostParams) (W : ℝ) :
    ContDiff ℝ 1 (fastWithinHostField p W) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, fastWithinHostField_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, fastWithinHostField_apply_one]
    fun_prop

/-- The Fréchet derivative of `Cholera.fastWithinHostField p W` at `x : Fin 2 → ℝ` is the
continuous linear map induced by `Cholera.fastJacobian p W (x 0) (x 1)`. -/
theorem hasFDerivAt_fastWithinHostField (p : WithinHostParams) (W : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fastWithinHostField p W)
      (fastJacobian p W (x 0) (x 1)).mulVecLin.toContinuousLinearMap x := by
  let J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (fastJacobian p W (x 0) (x 1)).mulVecLin.toContinuousLinearMap
  have hpi : HasFDerivAt (fastWithinHostField p W)
      (ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp J) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let π0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let π1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) π0 x := π0.hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) π1 x := π1.hasFDerivAt
    have h1sq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) ((2 * x 1) • π1) x := by
      simpa only [sq] using (h1.fun_mul h1).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [π1]; ring)
    have hinc : HasFDerivAt (fun y : Fin 2 → ℝ ↦ p.α * y 1 ^ 2 * y 0)
        ((p.α * x 1 ^ 2) • π0 + (2 * p.α * x 1 * x 0) • π1) x := by
      refine ((h1sq.const_mul p.α).fun_mul h0).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, π0, π1, ContinuousLinearMap.proj_apply]
      ring
    fin_cases i
    · simp only [Fin.zero_eta, fastWithinHostField_apply_zero]
      refine (((hasFDerivAt_const (p.Λ) x).fun_sub (h0.const_mul p.μ)).fun_sub hinc).congr_fderiv ?_
      ext v
      simp only [J, sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
        π0, π1, ContinuousLinearMap.proj_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        fastJacobian_apply_zero_zero, fastJacobian_apply_zero_one]
      ring
    · simp only [Fin.mk_one, fastWithinHostField_apply_one]
      refine (hinc.fun_sub (h1.const_mul (p.γ + p.δ * W))).congr_fderiv ?_
      ext v
      simp only [J, sub_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, π0, π1,
        ContinuousLinearMap.proj_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        fastJacobian_apply_one_zero, fastJacobian_apply_one_one, fastGamma_def]
      ring
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-! ## 5. Stationary Points, Slow Manifold, and Numerical Benchmark -/

/-- Trivial infection-free stationary point `E₀ = (Λ / μ, 0)` of the fast subsystem. -/
def fastDFE (p : WithinHostParams) : Fin 2 → ℝ := ![p.Λ / p.μ, 0]

/-- Defining equality for `Cholera.fastDFE`. -/
theorem fastDFE_def (p : WithinHostParams) : fastDFE p = ![p.Λ / p.μ, 0] := rfl

@[simp, grind =]
theorem fastDFE_apply_zero (p : WithinHostParams) : fastDFE p 0 = p.Λ / p.μ := rfl

@[simp, grind =]
theorem fastDFE_apply_one (p : WithinHostParams) : fastDFE p 1 = 0 := rfl

/-- Coordinatewise evaluation formula for `Cholera.fastDFE`. -/
theorem fastDFE_apply (p : WithinHostParams) (i : Fin 2) : fastDFE p i = ![p.Λ / p.μ, 0] i := rfl

/-- Whenever `p.μ ≠ 0`, `Cholera.fastDFE p` is an equilibrium of `Cholera.fastWithinHostField p W`
for every immune level `W`. -/
theorem fastWithinHostField_fastDFE {p : WithinHostParams} (hμ : p.μ ≠ 0) (W : ℝ) :
    fastWithinHostField p W (fastDFE p) = 0 := by
  ext i
  fin_cases i
  · rw [Fin.zero_eta, fastWithinHostField_apply_zero, fastDFE_apply_zero, fastDFE_apply_one,
      Pi.zero_apply, mul_div_cancel₀ _ hμ]
    ring
  · rw [Fin.mk_one, fastWithinHostField_apply_one, fastDFE_apply_one, Pi.zero_apply]
    ring

/-- Quadratic discriminant `α² Λ² - 4 α μ Γ(W)²` governing existence of positive pathogen
equilibria of the fast subsystem. -/
def fastDiscriminant (p : WithinHostParams) (W : ℝ) : ℝ :=
  p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2

/-- Defining equality for `Cholera.fastDiscriminant`. -/
theorem fastDiscriminant_def (p : WithinHostParams) (W : ℝ) :
    fastDiscriminant p W = p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2 := rfl

/-- Non-trivial stationary pathogen coordinate
`P* = (α Λ + sgn * √(fastDiscriminant p W)) / (2 Γ(W) α)` of the fast subsystem, parameterized by
the branch sign `sgn` (`+1` or `-1`, or `0` at the saddle-node collision). -/
def fastEndemicP (p : WithinHostParams) (W sgn : ℝ) : ℝ :=
  (p.α * p.Λ + sgn * Real.sqrt (fastDiscriminant p W)) / (2 * fastGamma p W * p.α)

/-- Defining equality for `Cholera.fastEndemicP`. -/
theorem fastEndemicP_def (p : WithinHostParams) (W sgn : ℝ) :
    fastEndemicP p W sgn =
      (p.α * p.Λ + sgn * Real.sqrt (fastDiscriminant p W)) / (2 * fastGamma p W * p.α) := rfl

/-- Non-trivial stationary point `E₁ = (Λ / (μ + α P*²), P*)` of the fast subsystem. -/
def fastEndemicEquilibrium (p : WithinHostParams) (W sgn : ℝ) : Fin 2 → ℝ :=
  ![p.Λ / (p.μ + p.α * fastEndemicP p W sgn ^ 2), fastEndemicP p W sgn]

/-- Defining equality for `Cholera.fastEndemicEquilibrium`. -/
theorem fastEndemicEquilibrium_def (p : WithinHostParams) (W sgn : ℝ) :
    fastEndemicEquilibrium p W sgn =
      ![p.Λ / (p.μ + p.α * fastEndemicP p W sgn ^ 2), fastEndemicP p W sgn] := rfl

@[simp, grind =]
theorem fastEndemicEquilibrium_apply_zero (p : WithinHostParams) (W sgn : ℝ) :
    fastEndemicEquilibrium p W sgn 0 = p.Λ / (p.μ + p.α * fastEndemicP p W sgn ^ 2) := rfl

@[simp, grind =]
theorem fastEndemicEquilibrium_apply_one (p : WithinHostParams) (W sgn : ℝ) :
    fastEndemicEquilibrium p W sgn 1 = fastEndemicP p W sgn := rfl

/-- Coordinatewise evaluation formula for `Cholera.fastEndemicEquilibrium`. -/
theorem fastEndemicEquilibrium_apply (p : WithinHostParams) (W sgn : ℝ) (i : Fin 2) :
    fastEndemicEquilibrium p W sgn i =
      ![p.Λ / (p.μ + p.α * fastEndemicP p W sgn ^ 2), fastEndemicP p W sgn] i := rfl

/-- Infected branch `W = φ(P) = -γ / δ + α Λ P / (δ (α P² + μ))` of the singular-limit slow
manifold for the within-host system. -/
def slowManifoldW (p : WithinHostParams) (P : ℝ) : ℝ :=
  -p.γ / p.δ + p.α * p.Λ * P / (p.δ * (p.α * P ^ 2 + p.μ))

/-- Defining equality for `Cholera.slowManifoldW`. -/
theorem slowManifoldW_def (p : WithinHostParams) (P : ℝ) :
    slowManifoldW p P = -p.γ / p.δ + p.α * p.Λ * P / (p.δ * (p.α * P ^ 2 + p.μ)) := rfl

/-- Concrete positive within-host parameter benchmark matching the numerical simulation regime
`Λ = 1`, `μ = 0.1`, `α = 1`, `γ = 0.5`, `δ = 0.3`, with slow-scale immune parameters
`ε = 0.05`, `κ = 0.2`, `c = 0.1`. -/
def choleraSimParams : WithinHostParams :=
  ⟨1, 0.1, 1, 0.5, 0.3, 0.05, 0.2, 0.1⟩

/-- Defining equality for `Cholera.choleraSimParams`. -/
theorem choleraSimParams_def :
    choleraSimParams = ⟨1, 0.1, 1, 0.5, 0.3, 0.05, 0.2, 0.1⟩ := rfl

@[simp, grind =] theorem choleraSimParams_Λ : choleraSimParams.Λ = 1 := rfl
@[simp, grind =] theorem choleraSimParams_μ : choleraSimParams.μ = 0.1 := rfl
@[simp, grind =] theorem choleraSimParams_α : choleraSimParams.α = 1 := rfl
@[simp, grind =] theorem choleraSimParams_γ : choleraSimParams.γ = 0.5 := rfl
@[simp, grind =] theorem choleraSimParams_δ : choleraSimParams.δ = 0.3 := rfl
@[simp, grind =] theorem choleraSimParams_ε : choleraSimParams.ε = 0.05 := rfl
@[simp, grind =] theorem choleraSimParams_κ : choleraSimParams.κ = 0.2 := rfl
@[simp, grind =] theorem choleraSimParams_c : choleraSimParams.c = 0.1 := rfl

/-- The numerical benchmark `Cholera.choleraSimParams` has strictly positive parameters. -/
theorem choleraSimParams_isPos : choleraSimParams.IsPos := by
  rw [WithinHostParams.isPos_iff]
  norm_num

end

end Papers.arxiv_2105_12675.Cholera

end
