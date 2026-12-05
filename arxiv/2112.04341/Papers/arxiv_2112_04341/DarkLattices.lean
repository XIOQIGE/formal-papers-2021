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

public import Papers.arxiv_2112_04341.Duffing
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Dark Breather Lattice Solutions of the Duffing Equation

This module formalizes the periodic **dark breather lattice** family of the cubic Duffing
equation `ψ'' - α ψ + β ψ³ = 0` for `α < 0`, `β < 0`,
and positive first integral `0 < c < -α² / (2 β)` from Sec. II–IV of `arXiv:2112.04341v1`:

* `darkModulus`, `darkAmp`, `darkPeriod`, `darkLattice`: elliptic modulus
  `κ² = (α + √(α² + 2 β c)) / (α - √(α² + 2 β c))`, amplitude
  `A = √(α / β - √(α² / β² + 2 c / β))`, spatial period
  `L_d = 4 K(κ) (-α / 2 + √(α² / 4 + β c / 2))^(-1/2)`, and `sn` lattice mode `±A sn(u, κ)`.
* `solvesDuffing_darkLattice`, `solvesDuffing_neg_darkLattice`, `periodic_darkLattice`,
  `duffingFirstIntegral_darkLattice`, `darkLattice_quarter_period`, `firstIntegral_of_darkAmp`,
  `darkPeriod_eq_four_mul_K_sqrt`: exact ODE, periodicity, conserved integral `c`, peak attainment,
  and period rewrite `L_d = 4 K √((1 + κ²) / |α|)`.
* `abs_darkLattice_lt_one_iff`: sharp amplitude-smallness criterion `|ψ_d^(+)| < 1 ↔ β < α ∨
  c < β / 2 - α` correcting `DarkBreathers.tex:193`.
* `tendsto_darkLattice_nhdsLT`: pointwise hyperbolic limit to `singleDarkBreather` as
  `c → (-α² / (2 β))⁻`.
* `duffingFirstIntegral_nonneg_of_solvesDuffing`, `exists_local_unbounded_neg_firstIntegral`:
  nonexistence of global `c < 0` solutions on `ℝ` and an explicit local `c < 0` blow-up branch.

## Source correspondence

* `DarkBreathers.tex`: Sec. II, Sec. III (peak-to-first-integral identity), Sec. IV (period
  formula).

## Formalization Notes

* `DarkBreathers.tex:193` states that the parameter `c > 0` for dark breather lattices repeats
  the bright-mode bound `0 < c < β / 2 - α`; for `α < 0`, `β < 0`, the sharp
  criterion for `∀ z, |ψ_d^(+)(z)| < 1` is `β < α ∨ c < β / 2 - α`.
-/

public section

namespace Papers.arxiv_2112_04341

open Filter Real TauCeti.Real Topology

/-! ### Dark Breather Lattice Parameters and Definition -/

/-- Elliptic modulus `κ(α, β, c)` for the dark breather lattice:
`κ² = (α + √(α² + 2 β c)) / (α - √(α² + 2 β c))`. -/
noncomputable def darkModulus (α β c : ℝ) : ℝ :=
  √((α + √(α ^ 2 + 2 * β * c)) / (α - √(α ^ 2 + 2 * β * c)))

theorem darkModulus_def (α β c : ℝ) :
    darkModulus α β c =
      √((α + √(α ^ 2 + 2 * β * c)) / (α - √(α ^ 2 + 2 * β * c))) := by rfl

/-- Amplitude `A(α, β, c) = √(α / β - √(α² / β² + 2 c / β))` of `\label{BL2}`. -/
noncomputable def darkAmp (α β c : ℝ) : ℝ :=
  √(α / β - √(α ^ 2 / β ^ 2 + 2 * c / β))

theorem darkAmp_def (α β c : ℝ) :
    darkAmp α β c = √(α / β - √(α ^ 2 / β ^ 2 + 2 * c / β)) := by rfl

/-- Spatial period `L_d = 4 K(κ) (-α / 2 + √(α² / 4 + β c / 2))^(-1/2)` of `\label{BL2}`. -/
noncomputable def darkPeriod (α β c : ℝ) : ℝ :=
  4 * legendreK (darkModulus α β c) * (-α / 2 + √(α ^ 2 / 4 + β * c / 2)) ^ (-(1 : ℝ) / 2)

theorem darkPeriod_def (α β c : ℝ) :
    darkPeriod α β c =
      4 * legendreK (darkModulus α β c) *
        (-α / 2 + √(α ^ 2 / 4 + β * c / 2)) ^ (-(1 : ℝ) / 2) := by rfl

/-- Positive-branch dark breather lattice solution:
`ψ_d^(+)(z) = A sn((4 K / L_d) (z - z₀), κ)` (negative branch is `-darkLattice α β c z0`). -/
noncomputable def darkLattice (α β c z0 z : ℝ) : ℝ :=
  darkAmp α β c *
    jacobiSn (darkModulus α β c)
      ((4 * legendreK (darkModulus α β c) / darkPeriod α β c) * (z - z0))

theorem darkLattice_def (α β c z0 z : ℝ) :
    darkLattice α β c z0 z =
      darkAmp α β c *
        jacobiSn (darkModulus α β c)
          ((4 * legendreK (darkModulus α β c) / darkPeriod α β c) * (z - z0)) := by rfl

/-! ### Parameter Bounds and Algebraic Identities -/

private lemma darkRad_pos {α β c : ℝ} (hβ : β < 0) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    0 < α ^ 2 + 2 * β * c := by
  have h := mul_lt_mul_of_neg_left hc_hi (by linarith : 2 * β < 0)
  have heq : 2 * β * -(α ^ 2 / (2 * β)) = -(α ^ 2) := by field_simp [hβ.ne]
  linarith

private lemma darkRad_lt {α β c : ℝ} (hα : α < 0) (hβ : β < 0) (hc_pos : 0 < c) :
    √(α ^ 2 + 2 * β * c) < -α := by
  rw [Real.sqrt_lt' (by linarith)]; nlinarith

private lemma darkModulus_sq_eq {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    darkModulus α β c ^ 2 = (α + √(α ^ 2 + 2 * β * c)) / (α - √(α ^ 2 + 2 * β * c)) := by
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hR_lt := darkRad_lt hα hβ hc_pos
  have hnonneg : 0 ≤ (α + √(α ^ 2 + 2 * β * c)) / (α - √(α ^ 2 + 2 * β * c)) := by
    rw [← neg_div_neg_eq (α + √(α ^ 2 + 2 * β * c)) (α - √(α ^ 2 + 2 * β * c))]
    exact div_nonneg (by linarith) (by linarith)
  rw [darkModulus_def, Real.sq_sqrt hnonneg]

private lemma darkSqrt_quarter_eq {α β c : ℝ} (hβ : β < 0) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    √(α ^ 2 / 4 + β * c / 2) = √(α ^ 2 + 2 * β * c) / 2 := by
  have hrad := darkRad_pos hβ hc_hi
  rw [show α ^ 2 / 4 + β * c / 2 = (α ^ 2 + 2 * β * c) / 2 ^ 2 by ring,
    Real.sqrt_div hrad.le, Real.sqrt_sq (by norm_num)]

/-- For `α < 0`, `β < 0`, and `0 < c < -α² / (2 β)`, the dark elliptic modulus satisfies
`0 < κ² < 1`. -/
theorem darkModulus_sq_bounds {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    0 < darkModulus α β c ^ 2 ∧ darkModulus α β c ^ 2 < 1 := by
  set R := √(α ^ 2 + 2 * β * c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hR_lt : R < -α := darkRad_lt hα hβ hc_pos
  rw [darkModulus_sq_eq hα hβ hc_pos hc_hi, ← neg_div_neg_eq (α + R) (α - R)]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Positivity of `darkModulus α β c` on the parameter domain `0 < c < -α² / (2 β)`. -/
theorem darkModulus_pos {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    0 < darkModulus α β c := by
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hR_lt := darkRad_lt hα hβ hc_pos
  rw [darkModulus_def, ← neg_div_neg_eq]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Squared amplitude formula `darkAmp α β c ^ 2 = (α + √(α² + 2 β c)) / β`. -/
theorem darkAmp_sq {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    darkAmp α β c ^ 2 = (α + √(α ^ 2 + 2 * β * c)) / β := by
  have hrad := darkRad_pos hβ hc_hi
  set R := √(α ^ 2 + 2 * β * c)
  have hR_lt : R < -α := darkRad_lt hα hβ hc_pos
  have hS : √(α ^ 2 / β ^ 2 + 2 * c / β) = R / (-β) := by
    have hid : α ^ 2 / β ^ 2 + 2 * c / β = (α ^ 2 + 2 * β * c) / (-β) ^ 2 := by
      field_simp [hβ.ne]
    rw [hid, Real.sqrt_div hrad.le, Real.sqrt_sq (by linarith)]
  have hdiff : α / β - √(α ^ 2 / β ^ 2 + 2 * c / β) = (α + R) / β := by
    rw [hS]; field_simp [hβ.ne]; ring
  have hnonneg : 0 ≤ (α + R) / β := by
    rw [← neg_div_neg_eq (α + R) β]
    exact div_nonneg (by linarith) (by linarith)
  rw [darkAmp_def, hdiff, Real.sq_sqrt hnonneg]

/-- Positivity of the dark breather amplitude `darkAmp α β c`. -/
theorem darkAmp_pos {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    0 < darkAmp α β c := by
  have hR_lt := darkRad_lt hα hβ hc_pos
  have hsq : 0 < darkAmp α β c ^ 2 := by
    rw [darkAmp_sq hα hβ hc_pos hc_hi, ← neg_div_neg_eq]
    exact div_pos (by linarith) (by linarith)
  by_contra! hle
  have h0 : darkAmp α β c = 0 :=
    le_antisymm hle (by rw [darkAmp_def]; exact Real.sqrt_nonneg _)
  nlinarith

/-- Spatial frequency identity `4 K(κ) / L_d = √((-α + √(α² + 2 β c)) / 2)`. -/
theorem darkFreq_eq {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    4 * legendreK (darkModulus α β c) / darkPeriod α β c =
      √((-α + √(α ^ 2 + 2 * β * c)) / 2) := by
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hK : legendreK (darkModulus α β c) ≠ 0 := (legendreK_pos hk).ne'
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  set R := √(α ^ 2 + 2 * β * c)
  have haR : 0 < (-α + R) / 2 := by linarith
  have hsum : -α / 2 + √(α ^ 2 / 4 + β * c / 2) = (-α + R) / 2 := by
    rw [darkSqrt_quarter_eq hβ hc_hi]; ring
  have hrpow : ((-α + R) / 2) ^ (-(1 : ℝ) / 2) = (√((-α + R) / 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg haR.le,
      ← Real.sqrt_eq_rpow]
  rw [darkPeriod_def, hsum, hrpow]
  field_simp [hK, (Real.sqrt_pos.mpr haR).ne']

/-- Positivity of the dark breather period `darkPeriod α β c`. -/
theorem darkPeriod_pos {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    0 < darkPeriod α β c := by
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hK := legendreK_pos hk
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hpos : 0 < -α / 2 + √(α ^ 2 / 4 + β * c / 2) := by
    rw [darkSqrt_quarter_eq hβ hc_hi]; linarith
  rw [darkPeriod_def]
  exact mul_pos (mul_pos (by norm_num) hK) (Real.rpow_pos_of_pos hpos _)

/-- Period formula in Sec. IV (`DarkBreathers.tex:433`):
`L_d = 4 K(κ) √((1 + κ²) / |α|)`. -/
theorem darkPeriod_eq_four_mul_K_sqrt {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    darkPeriod α β c =
      4 * legendreK (darkModulus α β c) * √((1 + darkModulus α β c ^ 2) / |α|) := by
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hR_lt := darkRad_lt hα hβ hc_pos
  have hk2 := darkModulus_sq_eq hα hβ hc_pos hc_hi
  have hsq := darkSqrt_quarter_eq hβ hc_hi
  set R := √(α ^ 2 + 2 * β * c)
  have haR : 0 < (-α + R) / 2 := by linarith
  have harg : -α / 2 + √(α ^ 2 / 4 + β * c / 2) = (-α + R) / 2 := by rw [hsq]; ring
  have hrpow : ((-α + R) / 2) ^ (-(1 : ℝ) / 2) = (√((-α + R) / 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg haR.le,
      ← Real.sqrt_eq_rpow]
  have hid : (1 + darkModulus α β c ^ 2) / |α| = ((-α + R) / 2)⁻¹ := by
    rw [hk2, abs_of_neg hα]
    change (1 + (α + R) / (α - R)) / -α = ((-α + R) / 2)⁻¹
    field_simp [hα.ne, (by linarith : α - R ≠ 0), (by linarith : -α + R ≠ 0)]
    ring
  rw [darkPeriod_def, harg, hrpow, hid, Real.sqrt_inv]

/-! ### Duffing ODE, Periodicity, First Integral, and Amplitude Bounds -/

/-- The positive-branch dark breather lattice solves the Duffing ODE
`ψ'' - α ψ + β ψ³ = 0`. -/
theorem solvesDuffing_darkLattice {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 : ℝ) :
    SolvesDuffing α β (darkLattice α β c z0) := by
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hR_pos := Real.sqrt_pos.mpr (darkRad_pos hβ hc_hi)
  have hR_lt := darkRad_lt hα hβ hc_pos
  have hk2' := darkModulus_sq_eq hα hβ hc_pos hc_hi
  have hA2' := darkAmp_sq hα hβ hc_pos hc_hi
  have hfn : darkLattice α β c z0 = fun z ↦
      darkAmp α β c * jacobiSn (darkModulus α β c)
        (√((-α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)) := by
    ext z; rw [darkLattice_def, darkFreq_eq hα hβ hc_pos hc_hi]
  rw [hfn]
  set κ := darkModulus α β c
  set A := darkAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  set w := √((-α + R) / 2)
  have hw2 : w ^ 2 = (-α + R) / 2 := Real.sq_sqrt (by linarith)
  refine solvesDuffing_of_hasDerivAt
    (ψ' := fun z ↦ A * w * jacobiCn κ (w * (z - z0)) * jacobiDn κ (w * (z - z0)))
    (fun z ↦ ?_) (fun z ↦ ?_)
  · have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    exact (((hasDerivAt_jacobiSn hk (w * (z - z0))).comp z hlin).const_mul A).congr_deriv
      (by ring)
  · set u := w * (z - z0)
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    have hprod := (((hasDerivAt_jacobiCn hk u).comp z hlin).mul
      ((hasDerivAt_jacobiDn hk u).comp z hlin)).const_mul (A * w)
    refine (hprod.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      dsimp [Function.comp_def]; ring)).congr_deriv ?_
    have hdn2 : jacobiDn κ u ^ 2 = 1 - κ ^ 2 * jacobiSn κ u ^ 2 := jacobiDn_sq hk.le u
    have hcn2 : jacobiCn κ u ^ 2 = 1 - jacobiSn κ u ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq κ u]
    have hc1 : -(w ^ 2 * (1 + κ ^ 2)) = α := by
      rw [hw2, hk2']; field_simp [(by linarith : α - R ≠ 0)]; ring
    have hc2 : 2 * w ^ 2 * κ ^ 2 = -(β * A ^ 2) := by
      rw [hw2, hk2', hA2']; field_simp [hβ.ne, (by linarith : α - R ≠ 0)]; ring
    calc
      (A * w) * ((-jacobiSn κ u * jacobiDn κ u * w) * jacobiDn κ u +
          jacobiCn κ u * (-κ ^ 2 * jacobiSn κ u * jacobiCn κ u * w))
        = -A * w ^ 2 * jacobiSn κ u * (jacobiDn κ u ^ 2 + κ ^ 2 * jacobiCn κ u ^ 2) := by ring
      _ = -A * w ^ 2 * jacobiSn κ u * ((1 + κ ^ 2) - 2 * κ ^ 2 * jacobiSn κ u ^ 2) := by
            rw [hdn2, hcn2]; ring
      _ = (-(w ^ 2 * (1 + κ ^ 2))) * (A * jacobiSn κ u) +
            (2 * w ^ 2 * κ ^ 2) * A * jacobiSn κ u ^ 3 := by ring
      _ = α * (A * jacobiSn κ u) - β * (A * jacobiSn κ u) ^ 3 := by
            rw [hc1, hc2]; ring

/-- The negative-branch dark breather lattice `-darkLattice α β c z0` also solves the Duffing
ODE `ψ'' - α ψ + β ψ³ = 0`. -/
theorem solvesDuffing_neg_darkLattice {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 : ℝ) :
    SolvesDuffing α β (-darkLattice α β c z0) :=
  (solvesDuffing_darkLattice hα hβ hc_pos hc_hi z0).neg

/-- Periodicity of `darkLattice α β c z0` with period `darkPeriod α β c`. -/
theorem periodic_darkLattice {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 : ℝ) :
    Function.Periodic (darkLattice α β c z0) (darkPeriod α β c) := by
  intro z
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hL : darkPeriod α β c ≠ 0 := (darkPeriod_pos hα hβ hc_pos hc_hi).ne'
  rw [darkLattice_def, darkLattice_def]
  have harg :
      (4 * legendreK (darkModulus α β c) / darkPeriod α β c) *
          (z + darkPeriod α β c - z0) =
        (4 * legendreK (darkModulus α β c) / darkPeriod α β c) * (z - z0) +
          4 * legendreK (darkModulus α β c) := by
    field_simp [hL]; ring
  rw [harg, jacobiSn_periodic hk]

/-- The dark breather lattice has conserved first integral `c`. -/
theorem duffingFirstIntegral_darkLattice {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 z : ℝ) :
    duffingFirstIntegral α β (darkLattice α β c z0) z = c := by
  rw [duffingFirstIntegral_const (solvesDuffing_darkLattice hα hβ hc_pos hc_hi z0) z z0]
  have hrad := darkRad_pos hβ hc_hi
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hA2 := darkAmp_sq hα hβ hc_pos hc_hi
  set κ := darkModulus α β c
  set A := darkAmp α β c
  set R := √(α ^ 2 + 2 * β * c)
  set w := √((-α + R) / 2)
  have hderiv0 : deriv (darkLattice α β c z0) z0 = A * w := by
    have hfn : darkLattice α β c z0 = fun t ↦ A * jacobiSn κ (w * (t - z0)) := by
      ext t; rw [darkLattice_def, darkFreq_eq hα hβ hc_pos hc_hi]
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z0 := by
      simpa using ((hasDerivAt_id z0).sub_const z0).const_mul w
    have hd : HasDerivAt (darkLattice α β c z0)
        (A * (jacobiCn κ (w * (z0 - z0)) * jacobiDn κ (w * (z0 - z0)) * w)) z0 :=
      (((hasDerivAt_jacobiSn hk (w * (z0 - z0))).comp z0 hlin).const_mul A).congr_of_eventuallyEq
        (.of_forall fun t ↦ by dsimp [Function.comp_def]; rw [hfn])
    have hderiv' := hd.deriv
    rw [sub_self, mul_zero, jacobiCn_zero, jacobiDn_zero, one_mul, one_mul] at hderiv'
    exact hderiv'
  have hval0 : darkLattice α β c z0 z0 = 0 := by simp [darkLattice_def]
  rw [duffingFirstIntegral_def, hderiv0, hval0]
  have hw2 : w ^ 2 = (-α + R) / 2 :=
    Real.sq_sqrt (by linarith [Real.sqrt_nonneg (α ^ 2 + 2 * β * c)])
  have hR2 : R ^ 2 = α ^ 2 + 2 * β * c := Real.sq_sqrt hrad.le
  calc
    (A * w) ^ 2 - α * 0 ^ 2 + β / 2 * 0 ^ 4 = A ^ 2 * w ^ 2 := by ring
    _ = ((α + R) / β) * ((-α + R) / 2) := by rw [hA2, hw2]
    _ = (R ^ 2 - α ^ 2) / (2 * β) := by ring
    _ = (2 * β * c) / (2 * β) := by rw [hR2]; ring
    _ = c := by field_simp [hβ.ne]

/-- Quarter-period peak value: `darkLattice α β c z0 (z0 + darkPeriod α β c / 4) =
darkAmp α β c`. -/
theorem darkLattice_quarter_period {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 : ℝ) :
    darkLattice α β c z0 (z0 + darkPeriod α β c / 4) = darkAmp α β c := by
  have hk := (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2
  have hL : darkPeriod α β c ≠ 0 := (darkPeriod_pos hα hβ hc_pos hc_hi).ne'
  have harg :
      (4 * legendreK (darkModulus α β c) / darkPeriod α β c) *
          (z0 + darkPeriod α β c / 4 - z0) =
        legendreK (darkModulus α β c) := by
    field_simp [hL]; ring
  rw [darkLattice_def, harg, jacobiSn_legendreK hk, mul_one]

/-- First-integral peak identity (`DarkBreathers.tex:367`):
`A² (|α| - (|β| / 2) A²) = c`. -/
theorem firstIntegral_of_darkAmp {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) :
    darkAmp α β c ^ 2 * (|α| - (|β| / 2) * darkAmp α β c ^ 2) = c := by
  have hrad := darkRad_pos hβ hc_hi
  set R := √(α ^ 2 + 2 * β * c)
  rw [darkAmp_sq hα hβ hc_pos hc_hi, abs_of_neg hα, abs_of_neg hβ]
  calc
    (α + R) / β * (-α - (-β) / 2 * ((α + R) / β))
      = (R ^ 2 - α ^ 2) / (2 * β) := by field_simp [hβ.ne]; ring
    _ = (2 * β * c) / (2 * β) := by rw [Real.sq_sqrt hrad.le]; ring
    _ = c := by field_simp [hβ.ne]

/-- Pointwise amplitude bound `|darkLattice α β c z0 z| ≤ darkAmp α β c`. -/
theorem abs_darkLattice_le {α β c : ℝ} (z0 z : ℝ) :
    |darkLattice α β c z0 z| ≤ darkAmp α β c := by
  have hA_nn : 0 ≤ darkAmp α β c := by rw [darkAmp_def]; exact Real.sqrt_nonneg _
  rw [darkLattice_def, abs_mul, abs_of_nonneg hA_nn, jacobiSn_def]
  exact mul_le_of_le_one_right hA_nn (Real.abs_sin_le_one _)

/-- Sharp amplitude-smallness criterion for the dark breather lattice (correcting
`DarkBreathers.tex:193`): `(∀ z : ℝ, |ψ_d^(+)(z)| < 1) ↔ β < α ∨ c < β / 2 - α`. -/
theorem abs_darkLattice_lt_one_iff {α β c : ℝ} (hα : α < 0) (hβ : β < 0)
    (hc_pos : 0 < c) (hc_hi : c < -(α ^ 2 / (2 * β))) (z0 : ℝ) :
    (∀ z : ℝ, |darkLattice α β c z0 z| < 1) ↔ β < α ∨ c < β / 2 - α := by
  have hrad := darkRad_pos hβ hc_hi
  set R := √(α ^ 2 + 2 * β * c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad
  have hR2 : R ^ 2 = α ^ 2 + 2 * β * c := Real.sq_sqrt hrad.le
  have hA_pos := darkAmp_pos hα hβ hc_pos hc_hi
  have hA_lt : darkAmp α β c < 1 ↔ β < α ∨ c < β / 2 - α := by
    have hsq : darkAmp α β c < 1 ↔ darkAmp α β c ^ 2 < 1 :=
      ⟨fun h ↦ by simpa [one_pow] using pow_lt_pow_left₀ h hA_pos.le (by decide : 2 ≠ 0),
       fun h ↦ lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [one_pow] using h)⟩
    rw [hsq, darkAmp_sq hα hβ hc_pos hc_hi, div_lt_one_of_neg hβ]
    constructor
    · intro h
      rcases lt_or_ge β α with hβα | hαβ
      · exact Or.inl hβα
      · right
        have hsq' : (β - α) ^ 2 < R ^ 2 :=
          pow_lt_pow_left₀ (by linarith : β - α < R) (by linarith) (by decide : 2 ≠ 0)
        rw [hR2] at hsq'
        nlinarith
    · rintro (hβα | hc_lt)
      · linarith
      · rcases le_or_gt (β - α) 0 with hle | hpos
        · linarith
        · have hmul : 2 * β * (β / 2 - α) < 2 * β * c :=
            mul_lt_mul_of_neg_left hc_lt (by linarith : 2 * β < 0)
          have hsq' : (β - α) ^ 2 < R ^ 2 := by rw [hR2]; linarith
          linarith [lt_of_pow_lt_pow_left₀ 2 hR_pos.le hsq']
  refine ⟨fun hz ↦ ?_, fun hcond z ↦ (abs_darkLattice_le z0 z).trans_lt (hA_lt.mpr hcond)⟩
  have hpeak := hz (z0 + darkPeriod α β c / 4)
  rw [darkLattice_quarter_period hα hβ hc_pos hc_hi z0, abs_of_pos hA_pos] at hpeak
  exact hA_lt.mp hpeak

/-! ### Hyperbolic Limit and Nonexistence of Global `c < 0` Solutions -/

private lemma abs_jacobiSn_sub_le (k u v : ℝ) :
    |jacobiSn k u - jacobiSn k v| ≤ |u - v| := by
  have hsin_d : ∀ t : ℝ, HasDerivAt Real.sin (Real.cos t) t := fun t ↦ by
    simpa [jacobiSn_zero_modulus, jacobiCn_zero_modulus, jacobiDn_zero_modulus] using
      hasDerivAt_jacobiSn (by norm_num : (0 : ℝ) ^ 2 < 1) t
  have hlip_sin : LipschitzWith 1 Real.sin := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hsin_d t).differentiableAt) fun t ↦ ?_
    rw [(hsin_d t).deriv]
    exact_mod_cast (by rw [Real.norm_eq_abs]; exact abs_cos_le_one t : ‖Real.cos t‖ ≤ 1)
  have hsin := hlip_sin.dist_le_mul (jacobiAm k u) (jacobiAm k v)
  have ham := (lipschitzWith_jacobiAm k).dist_le_mul u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsin ham
  rw [jacobiSn_def, jacobiSn_def]
  exact hsin.trans ham

/-- Hyperbolic kink limit (`DarkBreathers.tex:196`): as `c → (-α² / (2 β))⁻`, `darkLattice`
converges pointwise to `singleDarkBreather α β z0 z`. -/
theorem tendsto_darkLattice_nhdsLT {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 z : ℝ) :
    Tendsto (fun c ↦ darkLattice α β c z0 z) (𝓝[<] (-(α ^ 2 / (2 * β))))
      (𝓝 (singleDarkBreather α β z0 z)) := by
  set c₀ := -(α ^ 2 / (2 * β))
  have hc₀_pos : 0 < c₀ := neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_neg hα) (by linarith))
  have hev_dom : ∀ᶠ c in 𝓝[<] c₀, 0 < c ∧ c < c₀ :=
    eventually_and.mpr ⟨nhdsWithin_le_nhds (Ioi_mem_nhds hc₀_pos), self_mem_nhdsWithin⟩
  have hrad0 : α ^ 2 + 2 * β * c₀ = 0 := by dsimp [c₀]; field_simp [hβ.ne]; ring
  have hR : Tendsto (fun c : ℝ ↦ √(α ^ 2 + 2 * β * c)) (𝓝[<] c₀) (𝓝 0) := by
    have hcont : Continuous fun c : ℝ ↦ √(α ^ 2 + 2 * β * c) := by fun_prop
    simpa [hrad0] using (hcont.tendsto c₀).mono_left (nhdsWithin_le_nhds (s := Set.Iio c₀))
  have hw :
      Tendsto (fun c : ℝ ↦ √((-α + √(α ^ 2 + 2 * β * c)) / 2)) (𝓝[<] c₀) (𝓝 √(-α / 2)) :=
    (Real.continuous_sqrt.tendsto (-α / 2)).comp (by simpa using (hR.const_add (-α)).div_const 2)
  have hk : Tendsto (fun c ↦ darkModulus α β c) (𝓝[<] c₀) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun c ↦ darkModulus α β c) c₀ := by
        rw [show (fun c ↦ darkModulus α β c) =
            fun c ↦ √((α + √(α ^ 2 + 2 * β * c)) / (α - √(α ^ 2 + 2 * β * c))) from
          funext fun c ↦ darkModulus_def α β c]
        refine ContinuousAt.sqrt ?_
        have hdenom : α - √(α ^ 2 + 2 * β * c₀) ≠ 0 := by
          rw [hrad0, Real.sqrt_zero, sub_zero]; exact hα.ne
        exact (ContinuousAt.add continuousAt_const
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt)).div
          (ContinuousAt.sub continuousAt_const
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt))
          hdenom
      have h0 : darkModulus α β c₀ = 1 := by
        rw [darkModulus_def, hrad0, Real.sqrt_zero, add_zero, sub_zero, div_self hα.ne,
          Real.sqrt_one]
      rw [← h0]
      exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio c₀))
    · filter_upwards [hev_dom] with c ⟨hc_pos, hc_hi⟩
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one
        (by simpa using (darkModulus_sq_bounds hα hβ hc_pos hc_hi).2)
  have hA : Tendsto (fun c ↦ darkAmp α β c) (𝓝[<] c₀) (𝓝 √(α / β)) := by
    have hcont : Continuous fun c : ℝ ↦ darkAmp α β c := by
      rw [show (fun c : ℝ ↦ darkAmp α β c) =
          fun c ↦ √(α / β - √(α ^ 2 / β ^ 2 + 2 * c / β)) from
        funext fun c ↦ darkAmp_def α β c]
      fun_prop
    have h0 : darkAmp α β c₀ = √(α / β) := by
      have hrad' : α ^ 2 / β ^ 2 + 2 * c₀ / β = 0 := by dsimp [c₀]; field_simp [hβ.ne]; ring
      rw [darkAmp_def, hrad', Real.sqrt_zero, sub_zero]
    rw [← h0]
    exact (hcont.tendsto c₀).mono_left (nhdsWithin_le_nhds (s := Set.Iio c₀))
  have hsn_u :
      Tendsto (fun c ↦ jacobiSn (darkModulus α β c) (√(-α / 2) * (z - z0))) (𝓝[<] c₀)
        (𝓝 (Real.tanh (√(-α / 2) * (z - z0)))) :=
    (tendsto_jacobiSn_nhdsLT_one (√(-α / 2) * (z - z0))).comp hk
  have hsn_var :
      Tendsto (fun c ↦
        jacobiSn (darkModulus α β c) (√((-α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)))
        (𝓝[<] c₀) (𝓝 (Real.tanh (√(-α / 2) * (z - z0)))) := by
    have harg :
        Tendsto (fun c ↦
          |√((-α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0) - √(-α / 2) * (z - z0)|)
          (𝓝[<] c₀) (𝓝 0) := by
      simpa using ((hw.mul_const (z - z0)).sub_const (√(-α / 2) * (z - z0))).abs
    have hdiff_zero :
        Tendsto (fun c ↦
          |jacobiSn (darkModulus α β c) (√((-α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)) -
            jacobiSn (darkModulus α β c) (√(-α / 2) * (z - z0))|)
          (𝓝[<] c₀) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun c ↦ abs_jacobiSn_sub_le _ _ _) harg
    have hdiff :
        Tendsto (fun c ↦
          jacobiSn (darkModulus α β c) (√((-α + √(α ^ 2 + 2 * β * c)) / 2) * (z - z0)) -
            jacobiSn (darkModulus α β c) (√(-α / 2) * (z - z0)))
          (𝓝[<] c₀) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_zero)
    simpa using hdiff.add hsn_u
  have hprod := hA.mul hsn_var
  rw [← singleDarkBreather_def α β z0 z] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_dom] with c ⟨hc_pos, hc_hi⟩
  rw [darkLattice_def, darkFreq_eq hα hβ hc_pos hc_hi]

private lemma solvesDuffing_rev {α β : ℝ} {ψ : ℝ → ℝ} (h : SolvesDuffing α β ψ) :
    SolvesDuffing α β (fun t ↦ ψ (-t)) := by
  rw [solvesDuffing_def] at h
  refine solvesDuffing_of_hasDerivAt (ψ' := fun t ↦ -deriv ψ (-t)) ?_ ?_
  · intro t
    exact (((h (-t)).1.comp t (hasDerivAt_neg t)).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  · intro t
    exact ((((h (-t)).2.comp t (hasDerivAt_neg t)).neg).congr_deriv
      (by ring)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

private lemma strictMono_deriv_of_solvesDuffing {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {ψ : ℝ → ℝ} (hψ : SolvesDuffing α β ψ) (hc : duffingFirstIntegral α β ψ 0 < 0)
    (hpos : ∀ t : ℝ, 0 < ψ t) : StrictMono (deriv ψ) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hconst := duffingFirstIntegral_const hψ t 0
  rw [duffingFirstIntegral_def] at hconst
  have hsq : (-β / 2) * ψ t ^ 4 + α * ψ t ^ 2 > 0 := by nlinarith [sq_nonneg (deriv ψ t)]
  have hquad : (-β / 2) * ψ t ^ 2 + α > 0 :=
    pos_of_mul_pos_right (by linarith : ψ t ^ 2 * ((-β / 2) * ψ t ^ 2 + α) > 0) (sq_nonneg _)
  have hlin : (-β) * ψ t ^ 2 + α > 0 := by
    have : 0 < (-β / 2) * ψ t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (hpos t))
    linarith
  rw [solvesDuffing_def] at hψ
  rw [(hψ t).2.deriv, show α * ψ t - β * ψ t ^ 3 = ψ t * ((-β) * ψ t ^ 2 + α) by ring]
  exact mul_pos (hpos t) hlin

private lemma duffing_blowup_contradiction {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {ψ : ℝ → ℝ} (hψ : SolvesDuffing α β ψ) (hc : duffingFirstIntegral α β ψ 0 < 0)
    {t0 : ℝ} (hpos : ∀ t : ℝ, 0 < ψ t) (hd0 : 0 < deriv ψ t0) : False := by
  set c := duffingFirstIntegral α β ψ 0
  have hsm := strictMono_deriv_of_solvesDuffing hα hβ hψ hc hpos
  have hd_pos : ∀ t ≥ t0, 0 < deriv ψ t := fun t ht ↦ hd0.trans_le (hsm.monotone ht)
  have hψd : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t ↦ ((solvesDuffing_def _ _ _).mp hψ t).1
  have hmono_ψ : MonotoneOn ψ (Set.Ici t0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t0)
      (fun t _ ↦ (hψd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    exact (hd_pos t ht.le).le
  set k := deriv ψ t0 / ψ t0 ^ 2
  have hk_pos : 0 < k := div_pos hd0 (sq_pos_of_pos (hpos t0))
  have hsq_eq : ∀ t : ℝ,
      (deriv ψ t / ψ t ^ 2) ^ 2 = -β / 2 + α / ψ t ^ 2 + c / (ψ t ^ 2) ^ 2 := by
    intro t
    have ht_int := duffingFirstIntegral_const hψ t 0
    rw [duffingFirstIntegral_def] at ht_int
    field_simp [(hpos t).ne']; linarith
  have hk_le : ∀ t ≥ t0, k ≤ deriv ψ t / ψ t ^ 2 := by
    intro t ht
    have hu0 : 0 < ψ t0 ^ 2 := sq_pos_of_pos (hpos t0)
    have hu_le : ψ t0 ^ 2 ≤ ψ t ^ 2 :=
      pow_le_pow_left₀ (hpos t0).le (hmono_ψ le_rfl ht ht) 2
    have hinv1 := inv_anti₀ hu0 hu_le
    have hinv2 := inv_anti₀ (sq_pos_of_pos hu0) (pow_le_pow_left₀ hu0.le hu_le 2)
    have hterm1 : α / ψ t0 ^ 2 ≤ α / ψ t ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv1 hα.le
    have hterm2 : c / (ψ t0 ^ 2) ^ 2 ≤ c / (ψ t ^ 2) ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv2 hc.le
    have hsq_le : k ^ 2 ≤ (deriv ψ t / ψ t ^ 2) ^ 2 := by
      dsimp [k]; rw [hsq_eq t0, hsq_eq t]; linarith
    exact le_of_sq_le_sq hsq_le (div_pos (hd_pos t ht) (sq_pos_of_pos (hpos t))).le
  set g : ℝ → ℝ := fun t ↦ -(ψ t)⁻¹ - k * t
  have hg_deriv : ∀ t, HasDerivAt g (deriv ψ t / ψ t ^ 2 - k) t := fun t ↦
    (((hψd t).inv (hpos t).ne').neg.sub ((hasDerivAt_id t).const_mul k)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici t0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact sub_nonneg.mpr (hk_le t ht.le)
  set t1 := t0 + (ψ t0)⁻¹ / k + 1
  have ht1 : t0 ≤ t1 := by
    have : 0 < (ψ t0)⁻¹ / k := div_pos (inv_pos.mpr (hpos t0)) hk_pos
    linarith
  have hgle : g t0 ≤ g t1 := hg_mono le_rfl ht1 ht1
  have hkt1 : k * t1 = k * t0 + (ψ t0)⁻¹ + k := by
    dsimp [t1]; rw [mul_add, mul_add, mul_div_cancel₀ _ hk_pos.ne']; ring
  dsimp [g] at hgle
  linarith [inv_pos.mpr (hpos t1)]

/-- No global solution of the cubic Duffing ODE exists on `ℝ` with negative first integral when
`α < 0` and `β < 0`: every `c < 0` trajectory blows up in finite time. -/
theorem duffingFirstIntegral_nonneg_of_solvesDuffing {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {ψ : ℝ → ℝ} (hψ : SolvesDuffing α β ψ) (z : ℝ) :
    0 ≤ duffingFirstIntegral α β ψ z := by
  by_contra! hneg
  have hc0 : duffingFirstIntegral α β ψ 0 < 0 := by rwa [duffingFirstIntegral_const hψ 0 z]
  have hne : ∀ {φ : ℝ → ℝ}, SolvesDuffing α β φ → duffingFirstIntegral α β φ 0 < 0 →
      ∀ t : ℝ, φ t ≠ 0 := by
    intro φ hφ hφc t ht0
    have hct := duffingFirstIntegral_const hφ t 0
    rw [duffingFirstIntegral_def, ht0] at hct
    nlinarith [sq_nonneg (deriv φ t)]
  have hpos_of_pos0 : ∀ {φ : ℝ → ℝ}, SolvesDuffing α β φ → duffingFirstIntegral α β φ 0 < 0 →
      0 < φ 0 → ∀ t : ℝ, 0 < φ t := by
    intro φ hφ hφc h0 t
    by_contra! hle
    have hlt : φ t < 0 := lt_of_le_of_ne hle (hne hφ hφc t)
    have hcont : Continuous φ :=
      continuous_iff_continuousAt.mpr fun s ↦ ((solvesDuffing_def _ _ _).mp hφ s).1.continuousAt
    rcases le_total 0 t with ht | ht
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' ht hcont.continuousOn ⟨hlt.le, h0.le⟩
      exact hne hφ hφc s hs0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc ht hcont.continuousOn ⟨hlt.le, h0.le⟩
      exact hne hφ hφc s hs0
  have hblow_pos0 : ∀ {φ : ℝ → ℝ}, SolvesDuffing α β φ → duffingFirstIntegral α β φ 0 < 0 →
      0 < φ 0 → False := by
    intro φ hφ hφc h0
    have hpos := hpos_of_pos0 hφ hφc h0
    rcases le_or_gt 0 (deriv φ 0) with hd0 | hd0
    · have hsm := strictMono_deriv_of_solvesDuffing hα hβ hφ hφc hpos
      exact duffing_blowup_contradiction hα hβ hφ hφc hpos (hd0.trans_lt (hsm zero_lt_one))
    · have hrev := solvesDuffing_rev hφ
      have hd_rev : deriv (fun t ↦ φ (-t)) 0 = -deriv φ 0 := by
        have h0' : HasDerivAt φ (deriv φ 0) (-0) := by
          simpa using ((solvesDuffing_def _ _ _).mp hφ 0).1
        dsimp [Function.comp_def] at *
        simpa [Function.comp_def] using
          ((h0'.comp 0 (hasDerivAt_neg 0)).congr_deriv (by ring)).deriv
      have hrev_c : duffingFirstIntegral α β (fun t ↦ φ (-t)) 0 < 0 := by
        rw [duffingFirstIntegral_def, hd_rev]; rw [duffingFirstIntegral_def] at hφc; simpa using hφc
      exact duffing_blowup_contradiction hα hβ hrev hrev_c (fun t ↦ hpos (-t)) (by linarith)
  rcases lt_or_gt_of_ne (hne hψ hc0 0) with h0_neg | h0_pos
  · have hneg_c : duffingFirstIntegral α β (-ψ) 0 < 0 := by
      have hd_neg : deriv (-ψ) 0 = -deriv ψ 0 := ((solvesDuffing_def _ _ _).mp hψ 0).1.neg.deriv
      rw [duffingFirstIntegral_def, hd_neg, Pi.neg_apply]
      rw [duffingFirstIntegral_def] at hc0
      linarith [show (-deriv ψ 0) ^ 2 - α * (-ψ 0) ^ 2 + β / 2 * (-ψ 0) ^ 4 =
        deriv ψ 0 ^ 2 - α * ψ 0 ^ 2 + β / 2 * ψ 0 ^ 4 by ring]
    exact hblow_pos0 hψ.neg hneg_c (by simpa using neg_pos.mpr h0_neg)
  · exact hblow_pos0 hψ hc0 h0_pos

/-- Explicit local `c < 0` solution (`DarkBreathers.tex:193`): for `α < 0`, `β < 0`, and
`c = -(3 / 2) α² / (-β) < 0`, `ψ(z) = √(3 α / β) / cn(√(-2 α) (z - z₀), 1 / 2)` solves the
Duffing ODE on `(z₀ - K(1/2)/√(-2α), z₀ + K(1/2)/√(-2α))` with conserved first integral `c` and
diverges to `+∞` as `z → (z₀ + K(1/2)/√(-2α))⁻`. -/
theorem exists_local_unbounded_neg_firstIntegral {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 : ℝ) :
    let r := legendreK (1 / 2 : ℝ) / √(-2 * α)
    let c := -(3 / 2 : ℝ) * α ^ 2 / (-β)
    ∃ ψ : ℝ → ℝ,
      c < 0 ∧
      (∀ z ∈ Set.Ioo (z0 - r) (z0 + r),
        HasDerivAt ψ (deriv ψ z) z ∧
          HasDerivAt (deriv ψ) (α * ψ z - β * ψ z ^ 3) z ∧
          duffingFirstIntegral α β ψ z = c) ∧
      Tendsto ψ (𝓝[<] (z0 + r)) atTop := by
  set κ : ℝ := 1 / 2
  set w : ℝ := √(-2 * α)
  set r : ℝ := legendreK κ / w
  set c : ℝ := -(3 / 2 : ℝ) * α ^ 2 / (-β)
  set A : ℝ := √(3 * α / β)
  have hk : κ ^ 2 < 1 := by dsimp [κ]; norm_num
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = -2 * α := Real.sq_sqrt (by linarith)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (by linarith) hβ)
  have hA2 : A ^ 2 = 3 * α / β := Real.sq_sqrt (div_pos_of_neg_of_neg (by linarith) hβ).le
  have hβ_eq : β = 3 * α / A ^ 2 := by rw [hA2]; field_simp [hα.ne, hβ.ne]
  have hc_neg : c < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_neg hα)) (by linarith)
  let ψ : ℝ → ℝ := fun z ↦ A * (jacobiCn κ (w * (z - z0)))⁻¹
  let ψ' : ℝ → ℝ := fun z ↦
    A * w * jacobiSn κ (w * (z - z0)) * jacobiDn κ (w * (z - z0)) /
      jacobiCn κ (w * (z - z0)) ^ 2
  have hcn_pos : ∀ z ∈ Set.Ioo (z0 - r) (z0 + r), 0 < jacobiCn κ (w * (z - z0)) := by
    intro z hz
    have hwr : w * r = legendreK κ := by dsimp [r]; exact mul_div_cancel₀ _ hw_pos.ne'
    have hu_lo : -legendreK κ < w * (z - z0) := by
      have := mul_lt_mul_of_pos_left (by linarith [hz.1] : -r < z - z0) hw_pos; linarith
    have hu_hi : w * (z - z0) < legendreK κ := by
      have := mul_lt_mul_of_pos_left (by linarith [hz.2] : z - z0 < r) hw_pos; linarith
    rw [jacobiCn_def]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by rw [← jacobiAm_legendreK hk, ← jacobiAm_neg]; exact strictMono_jacobiAm κ hu_lo,
       by rw [← jacobiAm_legendreK hk]; exact strictMono_jacobiAm κ hu_hi⟩
  have hderiv1 : ∀ z ∈ Set.Ioo (z0 - r) (z0 + r), HasDerivAt ψ (ψ' z) z := by
    intro z hz
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    have hd := (((hasDerivAt_jacobiCn hk (w * (z - z0))).comp z hlin).inv
      (hcn_pos z hz).ne').const_mul A
    exact (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [ψ']; ring)
  have hderiv2 : ∀ z ∈ Set.Ioo (z0 - r) (z0 + r),
      HasDerivAt ψ' (α * ψ z - β * ψ z ^ 3) z := by
    intro z hz
    dsimp [ψ]
    set u := w * (z - z0)
    have hlin : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
      simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
    have hcn_ne : jacobiCn κ u ≠ 0 := (hcn_pos z hz).ne'
    have hcn_d := (hasDerivAt_jacobiCn hk u).comp z hlin
    have hnum := (((hasDerivAt_jacobiSn hk u).comp z hlin).mul
      ((hasDerivAt_jacobiDn hk u).comp z hlin)).const_mul (A * w)
    have hdiv := hnum.div (hcn_d.mul hcn_d) (mul_ne_zero hcn_ne hcn_ne)
    refine (hdiv.congr_of_eventuallyEq (.of_forall fun t ↦ by
      dsimp [ψ']; rw [sq]; ring)).congr_deriv ?_
    have hsn2 : jacobiSn κ u ^ 2 = 1 - jacobiCn κ u ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq κ u]
    have hdn2 : jacobiDn κ u ^ 2 = 3 / 4 + 1 / 4 * jacobiCn κ u ^ 2 := by
      rw [jacobiDn_sq hk.le u, hsn2]; dsimp [κ]; ring
    have hk2 : κ ^ 2 = 1 / 4 := by dsimp [κ]; norm_num
    dsimp only [Function.comp_def, Pi.mul_apply]
    rw [show w * (z - z0) = u from rfl, hβ_eq]
    field_simp [hcn_ne, hA_pos.ne']
    rw [hw2, hdn2, hsn2, hk2]
    ring
  refine ⟨ψ, hc_neg, ?_, ?_⟩
  · intro z hz
    have h1 := hderiv1 z hz
    have h2 := hderiv2 z hz
    have hev : deriv ψ =ᶠ[𝓝 z] ψ' := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact (hderiv1 t ht).deriv
    refine ⟨h1.deriv ▸ h1, h2.congr_of_eventuallyEq hev, ?_⟩
    rw [duffingFirstIntegral_def, h1.deriv]
    dsimp [ψ, ψ', c]
    set u := w * (z - z0)
    have hcn_ne : jacobiCn κ u ≠ 0 := (hcn_pos z hz).ne'
    have hsn2 : jacobiSn κ u ^ 2 = 1 - jacobiCn κ u ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq κ u]
    have hdn2 : jacobiDn κ u ^ 2 = 3 / 4 + 1 / 4 * jacobiCn κ u ^ 2 := by
      rw [jacobiDn_sq hk.le u, hsn2]; dsimp [κ]; ring
    simp only [mul_pow, div_pow, inv_pow]
    rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, hA2, hw2, hsn2, hdn2]
    field_simp [hcn_ne, hβ.ne]
    ring
  · have harg : Tendsto (fun z : ℝ ↦ w * (z - z0)) (𝓝[<] (z0 + r)) (𝓝[<] legendreK κ) := by
      have hwr : w * r = legendreK κ := by dsimp [r]; exact mul_div_cancel₀ _ hw_pos.ne'
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont : Continuous fun z : ℝ ↦ w * (z - z0) := by fun_prop
        have heq : w * (z0 + r - z0) = legendreK κ := by rw [add_sub_cancel_left]; exact hwr
        rw [← heq]
        exact (hcont.tendsto (z0 + r)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (z0 + r)))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [Set.mem_Iio]
        have := mul_lt_mul_of_pos_left (by linarith [Set.mem_Iio.mp hz] : z - z0 < r) hw_pos
        linarith
    have ham : Tendsto (jacobiAm κ) (𝓝[<] legendreK κ) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [jacobiAm_legendreK hk] using
          ((continuous_jacobiAm κ).tendsto (legendreK κ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (legendreK κ)))
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rw [Set.mem_Iio, ← jacobiAm_legendreK hk]
        exact strictMono_jacobiAm κ (Set.mem_Iio.mp hu)
    have hcos : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.tendsto (π / 2)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity : (0 : ℝ) < π / 2)),
          self_mem_nhdsWithin] with φ hφ_pos hφ_lt
        rw [Set.mem_Ioi]
        exact Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, Set.mem_Ioi.mp hφ_pos], Set.mem_Iio.mp hφ_lt⟩
    have hcn : Tendsto (fun z : ℝ ↦ jacobiCn κ (w * (z - z0))) (𝓝[<] (z0 + r)) (𝓝[>] 0) := by
      rw [show (fun z : ℝ ↦ jacobiCn κ (w * (z - z0))) =
          fun z ↦ Real.cos (jacobiAm κ (w * (z - z0))) from funext fun z ↦ jacobiCn_def _ _]
      exact hcos.comp (ham.comp harg)
    exact (tendsto_inv_nhdsGT_zero.comp hcn).const_mul_atTop hA_pos

end Papers.arxiv_2112_04341
