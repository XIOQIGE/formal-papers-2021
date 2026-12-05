module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions, BDN Tensors, Causality, and Symmetries

Foundational definitions for Heinrich Freistühler's *"Non-Existence and Existence of Shock Profiles
in the Bemfica-Disconzi-Noronha Model"* (`arXiv:2103.16661`, Phys. Rev. D 103, 124045 (2021)):

* State cones (`stateCone4`, `TauCeti.futureCone ℝ`), temperature (`theta4`, `theta2`), and
  four-velocity (`fourVel4`, `velUV := TauCeti.hyperboloidNormalize`), ideal radiation
  stress-energy tensor (`stressEnergy4`, `stressFlux2`), and potential derivative `(1.2)`.
* BDN viscosity/thermal/velocity dissipation tensors `(1.4)`–`(1.6)` in 3+1D (`Bvisc4`, `Bther4`,
  `Bvelo4`, `B4`) and their exact 1+1D planar reductions `(3.2)`–`(3.8)` (`BviscTilde2`, `Bther2`,
  `Bvelo2`, `B2`, `F2`, `F2Qtilde`, `dT2`, `A2`) via `g2 = diag(-1, 1)` metric conjugation.
* Sharp, strict, and general causality predicates `(1.7)`, `(1.14)`, `(1.15)` (`nuStar`,
  `IsCausal`, `IsStrictlyCausal`, `IsSharplyCausal`) along with literal misprinted variants
  (`IsLiteralCausal`, `IsLiteralStrictlyCausal`) for formal discrepancy analysis.
* 3+1D and 1+1D Rankine–Hugoniot shock, Lax shock, and dissipation profile predicates
  `(1.8)`–`(1.13)`, orthochronous Lorentz covariance, homothety scaling invariance, parity
  symmetry, `C¹` regularity, and the exact Fréchet derivative `HasFDerivAt` of `F2`.

## Source correspondence

`TWRFD_v270321.tex` (§1 L74–219, §2 L244–276, §3 L424–496).

## Formalization Notes

* L102 prints `Π^{αγ} = u^α u^β + g^{αγ}` (index typo for `g^{αγ} + u^α u^γ`, corrected at L253).
* `(1.7)` `\label{generallycausal}` (L141–143) and `(1.14)` `\label{strictlycausal}` (L180–182)
  reverse `≥` / `>` as `≤` / `<`; both repaired and literal predicates are defined.
* L359 prints `(ψ, q) ↦ (a ψ, a^{-2} q)` (scaling exponent typo for `a^{-4} q`).
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology

/-! ### 1. Minkowski Signatures, State Cones, Temperature, and Four-Velocity -/

section StateSpace

/-- Minkowski diagonal sign `g4 = (-1, 1, 1, 1)` on `Fin 4` (`PseudoEuclidean.minkowski13Sign`). -/
def g4 : Fin 4 → ℝ := PseudoEuclidean.minkowski13Sign

theorem g4_def : g4 = PseudoEuclidean.minkowski13Sign := by rfl

@[simp] theorem g4_zero : g4 0 = -1 := by rfl
@[simp] theorem g4_one : g4 1 = 1 := by rfl
@[simp] theorem g4_two : g4 2 = 1 := by rfl
@[simp] theorem g4_three : g4 3 = 1 := by rfl

theorem g4_sq (α : Fin 4) : g4 α ^ 2 = 1 := by fin_cases α <;> norm_num

@[simp] theorem g4_mul_self (α : Fin 4) : g4 α * g4 α = 1 := by fin_cases α <;> norm_num

/-- 1+1D Minkowski diagonal sign `g2 = (-1, 1)` on `Fin 2`. -/
def g2 : Fin 2 → ℝ := ![-1, 1]

theorem g2_def : g2 = ![-1, 1] := by rfl

@[simp] theorem g2_zero : g2 0 = -1 := by rfl
@[simp] theorem g2_one : g2 1 = 1 := by rfl

/-- Diagonal matrix `diag(-1, 1)` used to pass between covariant and contravariant indices. -/
def g2Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal g2

theorem g2Mat_def : g2Mat = Matrix.diagonal g2 := by rfl

@[simp] theorem g2Mat_apply (i j : Fin 2) : g2Mat i j = if i = j then g2 i else 0 := by
  rw [g2Mat_def, Matrix.diagonal_apply]

@[simp] theorem g2Mat_mul_g2Mat : g2Mat * g2Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Metric index lowering/raising `v ↦ g · v` on `Fin 4 → ℝ`. -/
def covector4 (w : Fin 4 → ℝ) : Fin 4 → ℝ := fun α ↦ g4 α * w α

theorem covector4_def (w : Fin 4 → ℝ) : covector4 w = fun α ↦ g4 α * w α := by rfl

@[simp] theorem covector4_apply (w : Fin 4 → ℝ) (α : Fin 4) :
    covector4 w α = g4 α * w α := by rfl

@[simp] theorem covector4_covector4 (w : Fin 4 → ℝ) : covector4 (covector4 w) = w := by
  ext α; rw [covector4_apply, covector4_apply, ← mul_assoc, g4_mul_self, one_mul]

/-- Metric index lowering/raising `(p⁰, p¹) ↦ (-p⁰, p¹)` on `ℝ × ℝ`. -/
def covector2 (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

theorem covector2_def (p : ℝ × ℝ) : covector2 p = (-p.1, p.2) := by rfl

@[simp] theorem covector2_apply (p : ℝ × ℝ) : covector2 p = (-p.1, p.2) := by rfl

theorem covector2_covector2 (p : ℝ × ℝ) : covector2 (covector2 p) = p := by
  ext <;> simp

/-- Minkowski square norm `-ψ_γ ψ^γ = (ψ^0)^2 - (ψ^1)^2 - (ψ^2)^2 - (ψ^3)^2` on `Fin 4 → ℝ`. -/
def minkowskiSq4 (ψ : Fin 4 → ℝ) : ℝ := -PseudoEuclidean.minkowskiInner ψ ψ

theorem minkowskiSq4_def (ψ : Fin 4 → ℝ) :
    minkowskiSq4 ψ = -PseudoEuclidean.minkowskiInner ψ ψ := by rfl

@[simp] theorem minkowskiSq4_apply (ψ : Fin 4 → ℝ) :
    minkowskiSq4 ψ = ψ 0 ^ 2 - ψ 1 ^ 2 - ψ 2 ^ 2 - ψ 3 ^ 2 := by
  rw [minkowskiSq4_def, PseudoEuclidean.minkowskiInner_apply]
  ring

theorem minkowskiSq4_embed (ψ : ℝ × ℝ) :
    minkowskiSq4 ![ψ.1, ψ.2, 0, 0] = TauCeti.minkowskiNormSq ψ := by
  rw [minkowskiSq4_apply, TauCeti.minkowskiNormSq_def]
  simp [Real.norm_eq_abs]

/-- 3+1D future-timelike Godunov state cone `ψ⁰ > √((ψ¹)² + (ψ²)² + (ψ³)²)`. -/
def stateCone4 : Set (Fin 4 → ℝ) :=
  {ψ : Fin 4 → ℝ | 0 < ψ 0 ∧ PseudoEuclidean.minkowskiInner ψ ψ < 0}

theorem stateCone4_def :
    stateCone4 = {ψ : Fin 4 → ℝ | 0 < ψ 0 ∧ PseudoEuclidean.minkowskiInner ψ ψ < 0} := by rfl

@[simp] theorem mem_stateCone4_iff {ψ : Fin 4 → ℝ} :
    ψ ∈ stateCone4 ↔ 0 < ψ 0 ∧ 0 < minkowskiSq4 ψ := by
  rw [stateCone4_def, mem_ofPred_eq, minkowskiSq4_def, neg_pos]

/-- Embedding `(ψ⁰, ψ¹) ↦ (ψ⁰, ψ¹, 0, 0)` maps `TauCeti.futureCone ℝ` into `stateCone4`. -/
theorem embed_mem_stateCone4_iff {ψ : ℝ × ℝ} :
    ![ψ.1, ψ.2, 0, 0] ∈ stateCone4 ↔ ψ ∈ TauCeti.futureCone ℝ := by
  rw [mem_stateCone4_iff, TauCeti.mem_futureCone, minkowskiSq4_embed, TauCeti.minkowskiNormSq_def]
  simp only [Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨h0, hsq⟩
    have hlt : ψ.2 ^ 2 < ψ.1 ^ 2 := sub_pos.mp hsq
    rw [← sq_abs ψ.2] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 h0.le hlt
  · intro h
    refine ⟨(abs_nonneg _).trans_lt h, sub_pos.mpr ?_⟩
    rw [← sq_abs ψ.2]
    exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero

/-- Map from `Fin 4 → ℝ` to `ℝ × EuclideanSpace ℝ (Fin 3)` bridging `stateCone4` to
`TauCeti.futureCone (EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def toConeSpace4 (ψ : Fin 4 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ψ 0, WithLp.toLp 2 ![ψ 1, ψ 2, ψ 3])

theorem toConeSpace4_def (ψ : Fin 4 → ℝ) :
    toConeSpace4 ψ = (ψ 0, WithLp.toLp 2 ![ψ 1, ψ 2, ψ 3]) := by rfl

theorem minkowskiNormSq_toConeSpace4 (ψ : Fin 4 → ℝ) :
    TauCeti.minkowskiNormSq (toConeSpace4 ψ) = minkowskiSq4 ψ := by
  rw [TauCeti.minkowskiNormSq_def, toConeSpace4_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, minkowskiSq4_apply]
  ring

theorem toConeSpace4_mem_futureCone_iff {ψ : Fin 4 → ℝ} :
    toConeSpace4 ψ ∈ TauCeti.futureCone (EuclideanSpace ℝ (Fin 3)) ↔ ψ ∈ stateCone4 := by
  rw [TauCeti.mem_futureCone, mem_stateCone4_iff, ← minkowskiNormSq_toConeSpace4]
  constructor
  · intro h
    refine ⟨(norm_nonneg _).trans_lt h, ?_⟩
    rw [TauCeti.minkowskiNormSq_def, sub_pos]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  · rintro ⟨h0, hsq⟩
    rw [TauCeti.minkowskiNormSq_def, sub_pos] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 h0.le hsq

theorem isOpen_stateCone4 : IsOpen stateCone4 := by
  have hcont : Continuous toConeSpace4 := by
    have hvec : Continuous (fun ψ : Fin 4 → ℝ ↦ ![ψ 1, ψ 2, ψ 3]) :=
      continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _
    exact (continuous_apply 0).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hvec)
  have hset : TauCeti.futureCone (EuclideanSpace ℝ (Fin 3)) =
      {v : ℝ × EuclideanSpace ℝ (Fin 3) | ‖v.2‖ < v.1} :=
    Set.ext fun _ ↦ TauCeti.mem_futureCone
  have hopen : IsOpen (TauCeti.futureCone (EuclideanSpace ℝ (Fin 3))) := by
    rw [hset]
    exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
  have hpre : stateCone4 = toConeSpace4 ⁻¹' TauCeti.futureCone (EuclideanSpace ℝ (Fin 3)) := by
    ext ψ; exact toConeSpace4_mem_futureCone_iff.symm
  rw [hpre]
  exact hopen.preimage hcont

theorem isOpen_futureCone_real : IsOpen (TauCeti.futureCone ℝ) := by
  have hset : TauCeti.futureCone ℝ = {v : ℝ × ℝ | ‖v.2‖ < v.1} :=
    Set.ext fun _ ↦ TauCeti.mem_futureCone
  rw [hset]
  exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst

/-- 3+1D temperature `θ = (-ψ_γ ψ^γ)^{-1/2}` (`(1.2)`). -/
noncomputable def theta4 (ψ : Fin 4 → ℝ) : ℝ := (Real.sqrt (minkowskiSq4 ψ))⁻¹

theorem theta4_def (ψ : Fin 4 → ℝ) : theta4 ψ = (Real.sqrt (minkowskiSq4 ψ))⁻¹ := by rfl

@[simp] theorem theta4_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) : 0 < theta4 ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mem_stateCone4_iff.mp hψ).2)

theorem theta4_sq_inv {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) :
    (theta4 ψ)⁻¹ ^ 2 = minkowskiSq4 ψ := by
  rw [theta4_def, inv_inv, Real.sq_sqrt (mem_stateCone4_iff.mp hψ).2.le]

/-- 3+1D fluid four-velocity `u^γ = θ ψ^γ` (`(1.2)`). -/
noncomputable def fourVel4 (ψ : Fin 4 → ℝ) : Fin 4 → ℝ := theta4 ψ • ψ

theorem fourVel4_def (ψ : Fin 4 → ℝ) : fourVel4 ψ = theta4 ψ • ψ := by rfl

@[simp] theorem fourVel4_apply (ψ : Fin 4 → ℝ) (α : Fin 4) :
    fourVel4 ψ α = theta4 ψ * ψ α := by rfl

theorem toConeSpace4_fourVel4 (ψ : Fin 4 → ℝ) :
    toConeSpace4 (fourVel4 ψ) = TauCeti.hyperboloidNormalize (toConeSpace4 ψ) := by
  rw [TauCeti.hyperboloidNormalize_def, minkowskiNormSq_toConeSpace4, ← theta4_def]
  ext1
  · simp [toConeSpace4_def, fourVel4_apply]
  · ext i
    fin_cases i <;> simp [toConeSpace4_def, fourVel4_apply]

theorem minkowskiInner_fourVel4 {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) :
    PseudoEuclidean.minkowskiInner (fourVel4 ψ) (fourVel4 ψ) = -1 := by
  have hsq : 0 < minkowskiSq4 ψ := (mem_stateCone4_iff.mp hψ).2
  rw [← neg_eq_iff_eq_neg, ← minkowskiSq4_def, minkowskiSq4_apply]
  simp only [fourVel4_apply, mul_pow, theta4_def, inv_pow, Real.sq_sqrt hsq.le]
  calc (minkowskiSq4 ψ)⁻¹ * ψ 0 ^ 2 - (minkowskiSq4 ψ)⁻¹ * ψ 1 ^ 2 -
        (minkowskiSq4 ψ)⁻¹ * ψ 2 ^ 2 - (minkowskiSq4 ψ)⁻¹ * ψ 3 ^ 2
      = (minkowskiSq4 ψ)⁻¹ * minkowskiSq4 ψ := by rw [minkowskiSq4_apply]; ring
    _ = 1 := inv_mul_cancel₀ hsq.ne'

/-- 1+1D temperature `θ = ((ψ⁰)² - (ψ¹)²)^{-1/2}` (§2). -/
noncomputable def theta2 (ψ : ℝ × ℝ) : ℝ := (Real.sqrt (TauCeti.minkowskiNormSq ψ))⁻¹

theorem theta2_def (ψ : ℝ × ℝ) : theta2 ψ = (Real.sqrt (TauCeti.minkowskiNormSq ψ))⁻¹ := by rfl

@[simp] theorem theta4_embed (ψ : ℝ × ℝ) : theta4 ![ψ.1, ψ.2, 0, 0] = theta2 ψ := by
  rw [theta4_def, theta2_def, minkowskiSq4_embed]

theorem theta2_pos {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) : 0 < theta2 ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos hψ))

theorem theta2_sq {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    theta2 ψ ^ 2 = (TauCeti.minkowskiNormSq ψ)⁻¹ := by
  rw [theta2_def, inv_pow, Real.sq_sqrt (TauCeti.minkowskiNormSq_pos hψ).le]

private lemma minkowskiNormSq_real (ψ : ℝ × ℝ) : TauCeti.minkowskiNormSq ψ = ψ.1 ^ 2 - ψ.2 ^ 2 := by
  simp [TauCeti.minkowskiNormSq_def, Real.norm_eq_abs]

theorem theta2_inv_fourth {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    theta2 ψ ^ (-4 : ℝ) = TauCeti.minkowskiNormSq ψ ^ 2 := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (theta2_pos hψ).le,
    Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, theta2_sq hψ, inv_pow, inv_inv]

/-- 1+1D normalized velocity `(u, v) = θ (ψ⁰, ψ¹) = TauCeti.hyperboloidNormalize ψ` (§2). -/
noncomputable def velUV (ψ : ℝ × ℝ) : ℝ × ℝ := TauCeti.hyperboloidNormalize ψ

theorem velUV_def (ψ : ℝ × ℝ) : velUV ψ = TauCeti.hyperboloidNormalize ψ := by rfl

@[simp] theorem velUV_apply (ψ : ℝ × ℝ) :
    velUV ψ = (theta2 ψ * ψ.1, theta2 ψ * ψ.2) := by
  rw [velUV_def, TauCeti.hyperboloidNormalize_def, ← theta2_def]
  rfl

theorem velUV_mem_hyperboloid {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    velUV ψ ∈ TauCeti.hyperboloid ℝ :=
  TauCeti.hyperboloidNormalize_mem hψ

theorem velUV_fst_pos {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) : 0 < (velUV ψ).1 :=
  (TauCeti.mem_hyperboloid.mp (velUV_mem_hyperboloid hψ)).1

theorem velUV_sq_sub {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (velUV ψ).1 ^ 2 - (velUV ψ).2 ^ 2 = 1 := by
  have h := (TauCeti.mem_hyperboloid.mp (velUV_mem_hyperboloid hψ)).2
  rw [TauCeti.minkowskiNormSq_def, Real.norm_eq_abs, sq_abs] at h
  exact h

theorem velUV_fst_eq_sqrt {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (velUV ψ).1 = Real.sqrt (1 + (velUV ψ).2 ^ 2) := by
  rw [show 1 + (velUV ψ).2 ^ 2 = (velUV ψ).1 ^ 2 by linarith [velUV_sq_sub hψ],
    Real.sqrt_sq (velUV_fst_pos hψ).le]

@[simp] theorem fourVel4_embed (ψ : ℝ × ℝ) :
    fourVel4 ![ψ.1, ψ.2, 0, 0] = ![(velUV ψ).1, (velUV ψ).2, 0, 0] := by
  ext α
  fin_cases α <;> simp [fourVel4_apply, theta4_embed]

/-- Reconstruct `(ψ⁰, ψ¹) = θ⁻¹ (√(1 + v²), v)` from `(θ, v)`. -/
noncomputable def stateFromUV (θ v : ℝ) : ℝ × ℝ :=
  (θ⁻¹ * Real.sqrt (1 + v ^ 2), θ⁻¹ * v)

theorem stateFromUV_def (θ v : ℝ) :
    stateFromUV θ v = (θ⁻¹ * Real.sqrt (1 + v ^ 2), θ⁻¹ * v) := by rfl

@[simp] theorem stateFromUV_fst (θ v : ℝ) :
    (stateFromUV θ v).1 = θ⁻¹ * Real.sqrt (1 + v ^ 2) := by rfl

@[simp] theorem stateFromUV_snd (θ v : ℝ) :
    (stateFromUV θ v).2 = θ⁻¹ * v := by rfl

theorem stateFromUV_mem_futureCone {θ : ℝ} (hθ : 0 < θ) (v : ℝ) :
    stateFromUV θ v ∈ TauCeti.futureCone ℝ := by
  rw [TauCeti.mem_futureCone, Real.norm_eq_abs, stateFromUV_fst, stateFromUV_snd]
  have hlt : |v| < Real.sqrt (1 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  simpa [abs_mul, abs_of_pos (inv_pos.mpr hθ)] using
    mul_lt_mul_of_pos_left hlt (inv_pos.mpr hθ)

@[simp] theorem theta2_stateFromUV {θ : ℝ} (hθ : 0 < θ) (v : ℝ) :
    theta2 (stateFromUV θ v) = θ := by
  rw [theta2_def, minkowskiNormSq_real, stateFromUV_fst, stateFromUV_snd]
  have h1 : (θ⁻¹ * Real.sqrt (1 + v ^ 2)) ^ 2 - (θ⁻¹ * v) ^ 2 = (θ⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h1, Real.sqrt_sq (inv_pos.mpr hθ).le, inv_inv]

theorem velUV_stateFromUV {θ : ℝ} (hθ : 0 < θ) (v : ℝ) :
    velUV (stateFromUV θ v) = (Real.sqrt (1 + v ^ 2), v) := by
  rw [velUV_apply, theta2_stateFromUV hθ v, stateFromUV_fst, stateFromUV_snd]
  ext <;> field_simp [hθ.ne']

theorem stateFromUV_velUV {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    stateFromUV (theta2 ψ) (velUV ψ).2 = ψ := by
  have hθ : 0 < theta2 ψ := theta2_pos hψ
  rw [stateFromUV_def, ← velUV_fst_eq_sqrt hψ, velUV_apply]
  ext <;> field_simp [hθ.ne']

end StateSpace

/-! ### 2. Ideal Stress-Energy Tensor and `(1.2)` Identity -/

section StressEnergy

/-- Radiation fluid pressure `p(θ) = (1 / 3) * θ ^ 4` (`(1.2)`). -/
noncomputable def radiationPressure (θ : ℝ) : ℝ := (1 / 3 : ℝ) * θ ^ 4

theorem radiationPressure_def (θ : ℝ) : radiationPressure θ = (1 / 3 : ℝ) * θ ^ 4 := by rfl

@[simp] theorem radiationPressure_apply (θ : ℝ) : radiationPressure θ = (1 / 3 : ℝ) * θ ^ 4 := by
  rfl

/-- 3+1D ideal radiation stress-energy tensor `T^{αβ}(ψ) = (4/3) θ⁴ u^α u^β + (1/3) θ⁴ g^{αβ}`. -/
noncomputable def stressEnergy4 (ψ : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (4 / 3 : ℝ) * theta4 ψ ^ 4 * fourVel4 ψ α * fourVel4 ψ β +
    radiationPressure (theta4 ψ) * (if α = β then g4 α else 0)

theorem stressEnergy4_def (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    stressEnergy4 ψ α β =
      (4 / 3 : ℝ) * theta4 ψ ^ 4 * fourVel4 ψ α * fourVel4 ψ β +
        radiationPressure (theta4 ψ) * (if α = β then g4 α else 0) := by rfl

/-- Alternative `(1.2)` expression `θ³ p'(θ) ψ^α ψ^β + p(θ) g^{αβ}`. -/
theorem stressEnergy4_eq_psiForm (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    stressEnergy4 ψ α β =
      theta4 ψ ^ 3 * ((4 / 3 : ℝ) * theta4 ψ ^ 3) * ψ α * ψ β +
        radiationPressure (theta4 ψ) * (if α = β then g4 α else 0) := by
  rw [stressEnergy4_def, fourVel4_apply, fourVel4_apply]
  ring

/-- Derivative identity `(1.2)`: the partial derivative of `p(θ(φ)) ψ^α(φ)` with respect to
covariant `φ_β` at `φ = covector4 ψ` equals `T^{αβ}(ψ)` for `ψ ∈ stateCone4`. -/
theorem hasFDerivAt_pressurePsi4 {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) (α : Fin 4) :
    HasFDerivAt
      (fun φ : Fin 4 → ℝ ↦ radiationPressure (theta4 (covector4 φ)) * covector4 φ α)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ ∑ β : Fin 4, stressEnergy4 ψ α β * h β
           map_add' := fun h₁ h₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
           map_smul' := fun c h ↦ by
             simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum, RingHom.id_apply]
             congr 1; ext β; ring } : (Fin 4 → ℝ) →ₗ[ℝ] ℝ))
      (covector4 ψ) := by
  have hsq_pos : 0 < minkowskiSq4 ψ := (mem_stateCone4_iff.mp hψ).2
  let Q : (Fin 4 → ℝ) → ℝ := fun φ ↦
    (g4 0 * φ 0) ^ 2 - (g4 1 * φ 1) ^ 2 - (g4 2 * φ 2) ^ 2 - (g4 3 * φ 3) ^ 2
  have hQ_eq (φ : Fin 4 → ℝ) : Q φ = minkowskiSq4 (covector4 φ) := by
    rw [minkowskiSq4_apply]; simp [Q, covector4_apply]
  have hQ_at : Q (covector4 ψ) = minkowskiSq4 ψ := by rw [hQ_eq, covector4_covector4]
  have hQ_cont : Continuous Q := by
    dsimp [Q]; fun_prop
  let dQ : (Fin 4 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ({ toFun := fun h ↦ -2 * ∑ β : Fin 4, ψ β * h β
       map_add' := fun h₁ h₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c h ↦ by
         simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum, RingHom.id_apply]
         congr 1; ext β; ring } : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
  have hQ_deriv : HasFDerivAt Q dQ (covector4 ψ) := by
    let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
    have h0 := ((p0.hasFDerivAt (x := covector4 ψ)).const_mul (g4 0)).pow 2
    have h1 := ((p1.hasFDerivAt (x := covector4 ψ)).const_mul (g4 1)).pow 2
    have h2 := ((p2.hasFDerivAt (x := covector4 ψ)).const_mul (g4 2)).pow 2
    have h3 := ((p3.hasFDerivAt (x := covector4 ψ)).const_mul (g4 3)).pow 2
    refine (((h0.sub h1).sub h2).sub h3).congr_fderiv ?_
    ext h
    simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, p0, p1, p2, p3, dQ,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
      covector4_apply, g4_zero, g4_one, g4_two, g4_three, smul_eq_mul]
    ring
  have hQ_sq_deriv : HasFDerivAt (fun φ ↦ ((Q φ) ^ 2)⁻¹)
      ((-(((Q (covector4 ψ)) ^ 2) ^ 2)⁻¹) • ((2 * Q (covector4 ψ)) • dQ)) (covector4 ψ) := by
    have hpow := hQ_deriv.pow 2
    have hinv := (hasFDerivAt_inv (pow_ne_zero 2 (hQ_at ▸ hsq_pos.ne'))).comp (covector4 ψ) hpow
    exact hinv.congr_fderiv (by
      ext h
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring)
  have hcoord : HasFDerivAt (fun φ : Fin 4 → ℝ ↦ covector4 φ α)
      ((g4 α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) α) (covector4 ψ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) α).hasFDerivAt).const_mul (g4 α)
  have hprod := (hQ_sq_deriv.const_mul (1 / 3 : ℝ)).mul hcoord
  have hev : (fun φ : Fin 4 → ℝ ↦ radiationPressure (theta4 (covector4 φ)) * covector4 φ α) =ᶠ[
      𝓝 (covector4 ψ)] fun φ ↦ (1 / 3 : ℝ) * ((Q φ) ^ 2)⁻¹ * covector4 φ α := by
    have hopen : IsOpen {φ : Fin 4 → ℝ | 0 < Q φ} := isOpen_lt continuous_const hQ_cont
    filter_upwards [hopen.mem_nhds (show (covector4 ψ) ∈ {φ : Fin 4 → ℝ | 0 < Q φ} by
      rw [mem_ofPred_eq, hQ_at]; exact hsq_pos)] with φ hφ
    rw [radiationPressure_def, theta4_def, ← hQ_eq φ, inv_pow,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hφ.le]
  refine (hprod.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext h
  have hcov_at : covector4 (covector4 ψ) α = ψ α := congr_fun (covector4_covector4 ψ) α
  have hth_sq : (minkowskiSq4 ψ)⁻¹ = theta4 ψ ^ 2 := by
    rw [← theta4_sq_inv hψ, inv_pow, inv_inv]
  have hth_four : ((minkowskiSq4 ψ) ^ 2)⁻¹ = theta4 ψ ^ 4 := by
    rw [← inv_pow, hth_sq]; ring
  have hth_six : ((minkowskiSq4 ψ) ^ 3)⁻¹ = theta4 ψ ^ 6 := by
    rw [← inv_pow, hth_sq]; ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hcov_at, hQ_at,
    smul_eq_mul, dQ]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hsimp : (4 / 3 : ℝ) * ((minkowskiSq4 ψ) ^ 3)⁻¹ * ψ α *
      (ψ 0 * h 0 + ψ 1 * h 1 + ψ 2 * h 2 + ψ 3 * h 3) +
      (1 / 3 : ℝ) * ((minkowskiSq4 ψ) ^ 2)⁻¹ * (g4 α * h α) =
      stressEnergy4 ψ α 0 * h 0 + stressEnergy4 ψ α 1 * h 1 +
        stressEnergy4 ψ α 2 * h 2 + stressEnergy4 ψ α 3 * h 3 := by
    rw [hth_four, hth_six]
    fin_cases α <;>
      simp [stressEnergy4_def, radiationPressure_apply, fourVel4_apply] <;> ring
  rw [← hsimp]
  field_simp [hsq_pos.ne']
  ring

/-- 1+1D Rankine–Hugoniot stress flux `(T^{01}(ψ), T^{11}(ψ))` (`(2.1)`). -/
noncomputable def stressFlux2 (ψ : ℝ × ℝ) : ℝ × ℝ :=
  ((4 / 3 : ℝ) * theta2 ψ ^ 4 * (velUV ψ).1 * (velUV ψ).2,
   ((4 / 3 : ℝ) * (velUV ψ).2 ^ 2 + 1 / 3) * theta2 ψ ^ 4)

theorem stressFlux2_def (ψ : ℝ × ℝ) :
    stressFlux2 ψ =
      ((4 / 3 : ℝ) * theta2 ψ ^ 4 * (velUV ψ).1 * (velUV ψ).2,
       ((4 / 3 : ℝ) * (velUV ψ).2 ^ 2 + 1 / 3) * theta2 ψ ^ 4) := by rfl

@[simp] theorem stressFlux2_fst (ψ : ℝ × ℝ) :
    (stressFlux2 ψ).1 = (4 / 3 : ℝ) * theta2 ψ ^ 4 * (velUV ψ).1 * (velUV ψ).2 := by rfl

@[simp] theorem stressFlux2_snd (ψ : ℝ × ℝ) :
    (stressFlux2 ψ).2 = ((4 / 3 : ℝ) * (velUV ψ).2 ^ 2 + 1 / 3) * theta2 ψ ^ 4 := by rfl

theorem stressEnergy4_embed_0_1 (ψ : ℝ × ℝ) :
    stressEnergy4 ![ψ.1, ψ.2, 0, 0] 0 1 = (stressFlux2 ψ).1 := by
  simp [stressEnergy4_def, theta4_embed]

theorem stressEnergy4_embed_1_1 (ψ : ℝ × ℝ) :
    stressEnergy4 ![ψ.1, ψ.2, 0, 0] 1 1 = (stressFlux2 ψ).2 := by
  simp [stressEnergy4_def, radiationPressure_apply, theta4_embed]; ring

theorem stressEnergy4_embed_2_1 (ψ : ℝ × ℝ) :
    stressEnergy4 ![ψ.1, ψ.2, 0, 0] 2 1 = 0 := by
  simp [stressEnergy4_def]

theorem stressEnergy4_embed_3_1 (ψ : ℝ × ℝ) :
    stressEnergy4 ![ψ.1, ψ.2, 0, 0] 3 1 = 0 := by
  simp [stressEnergy4_def]

theorem stressFlux2_stateFromUV {θ : ℝ} (hθ : 0 < θ) (v : ℝ) :
    stressFlux2 (stateFromUV θ v) =
      ((4 / 3 : ℝ) * θ ^ 4 * Real.sqrt (1 + v ^ 2) * v,
       ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) * θ ^ 4) := by
  rw [stressFlux2_def, theta2_stateFromUV hθ, velUV_stateFromUV hθ]

theorem stressFlux2_rational {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    stressFlux2 ψ =
      ((4 / 3 : ℝ) * ψ.1 * ψ.2 * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-3 : ℤ),
       (4 / 3 : ℝ) * ψ.2 ^ 2 * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-3 : ℤ) +
         (1 / 3 : ℝ) * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-2 : ℤ)) := by
  have hsq : 0 < ψ.1 ^ 2 - ψ.2 ^ 2 := by
    rw [← minkowskiNormSq_real]; exact TauCeti.minkowskiNormSq_pos hψ
  have hth2 : theta2 ψ ^ 2 = (ψ.1 ^ 2 - ψ.2 ^ 2)⁻¹ := by
    rw [theta2_sq hψ, minkowskiNormSq_real]
  have hth4 : theta2 ψ ^ 4 = (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-2 : ℤ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hth2, inv_pow, _root_.zpow_neg, zpow_ofNat]
  have hth6 : theta2 ψ ^ 6 = (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-3 : ℤ) := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hth2, inv_pow, _root_.zpow_neg, zpow_ofNat]
  ext
  · rw [stressFlux2_fst, velUV_apply]
    calc (4 / 3 : ℝ) * theta2 ψ ^ 4 * (theta2 ψ * ψ.1) * (theta2 ψ * ψ.2)
        = (4 / 3 : ℝ) * ψ.1 * ψ.2 * theta2 ψ ^ 6 := by ring
      _ = (4 / 3 : ℝ) * ψ.1 * ψ.2 * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-3 : ℤ) := by rw [hth6]
  · rw [stressFlux2_snd, velUV_apply]
    calc ((4 / 3 : ℝ) * (theta2 ψ * ψ.2) ^ 2 + 1 / 3) * theta2 ψ ^ 4
        = (4 / 3 : ℝ) * ψ.2 ^ 2 * theta2 ψ ^ 6 + (1 / 3 : ℝ) * theta2 ψ ^ 4 := by ring
      _ = (4 / 3 : ℝ) * ψ.2 ^ 2 * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-3 : ℤ) +
            (1 / 3 : ℝ) * (ψ.1 ^ 2 - ψ.2 ^ 2) ^ (-2 : ℤ) := by rw [hth6, hth4]

end StressEnergy

/-! ### 3. BDN Dissipation Tensors (`(1.4)`–`(1.6)`) and 1+1D Reduction (`(3.2)`–`(3.8)`) -/

section DissipationTensors

/-- Spatial projection tensor `Π^{αγ} = g^{αγ} + u^α u^γ` (`(1.4)` / L253). -/
def projPi4 (u : Fin 4 → ℝ) (α γ : Fin 4) : ℝ :=
  (if α = γ then g4 α else 0) + u α * u γ

theorem projPi4_def (u : Fin 4 → ℝ) (α γ : Fin 4) :
    projPi4 u α γ = (if α = γ then g4 α else 0) + u α * u γ := by rfl

@[simp] theorem projPi4_apply (u : Fin 4 → ℝ) (α γ : Fin 4) :
    projPi4 u α γ = (if α = γ then g4 α else 0) + u α * u γ := by rfl

/-- Eckart shear-viscosity tensor `B_{visc}^{αβγδ}` (`(1.4)`). -/
noncomputable def Bvisc4 (u : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  projPi4 u α γ * projPi4 u β δ + projPi4 u α δ * projPi4 u β γ -
    (2 / 3 : ℝ) * projPi4 u α β * projPi4 u γ δ

theorem Bvisc4_def (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bvisc4 u α β γ δ =
      projPi4 u α γ * projPi4 u β δ + projPi4 u α δ * projPi4 u β γ -
        (2 / 3 : ℝ) * projPi4 u α β * projPi4 u γ δ := by rfl

/-- BDN thermal regulator tensor `B_{ther}^{αβγδ}` (`(1.6)`). -/
def Bther4 (u : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  (3 * u α * u β + projPi4 u α β) * (3 * u γ * u δ + projPi4 u γ δ)

theorem Bther4_def (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bther4 u α β γ δ =
      (3 * u α * u β + projPi4 u α β) * (3 * u γ * u δ + projPi4 u γ δ) := by rfl

/-- BDN velocity regulator tensor `B_{velo}^{αβγδ}` (`(1.6)`). -/
def Bvelo4 (u : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  ∑ ε : Fin 4, g4 ε * (u α * projPi4 u β ε + u β * projPi4 u α ε) *
    (u γ * projPi4 u δ ε + u δ * projPi4 u γ ε)

theorem Bvelo4_def (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bvelo4 u α β γ δ =
      ∑ ε : Fin 4, g4 ε * (u α * projPi4 u β ε + u β * projPi4 u α ε) *
        (u γ * projPi4 u δ ε + u δ * projPi4 u γ ε) := by rfl

/-- Full 3+1D BDN dissipation tensor `B^{αβγδ} = η B_{visc} - μ B_{ther} - ν B_{velo}` (`(1.5)`). -/
noncomputable def B4 (η μ ν : ℝ) (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  η * Bvisc4 (fourVel4 ψ) α β γ δ - μ * Bther4 (fourVel4 ψ) α β γ δ -
    ν * Bvelo4 (fourVel4 ψ) α β γ δ

theorem B4_def (η μ ν : ℝ) (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    B4 η μ ν ψ α β γ δ =
      η * Bvisc4 (fourVel4 ψ) α β γ δ - μ * Bther4 (fourVel4 ψ) α β γ δ -
        ν * Bvelo4 (fourVel4 ψ) α β γ δ := by rfl

/-- Scaled viscosity parameter `\tilde{η} = (4 / 3) η` (`(3.3)`). -/
noncomputable def etaTilde (η : ℝ) : ℝ := (4 / 3 : ℝ) * η

theorem etaTilde_def (η : ℝ) : etaTilde η = (4 / 3 : ℝ) * η := by rfl

@[simp] theorem etaTilde_pos_iff {η : ℝ} : 0 < etaTilde η ↔ 0 < η := by
  rw [etaTilde_def]; constructor <;> intro h <;> linarith

/-- Reduced 1+1D viscosity matrix `\tilde{B}_{visc}(ψ)` (`(3.3)`). -/
noncomputable def BviscTilde2 (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := (velUV ψ).1
  let v := (velUV ψ).2
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then u ^ 2 * v ^ 2 else -u ^ 3 * v)
    else (if j = 0 then -u ^ 3 * v else u ^ 4)

theorem BviscTilde2_def (ψ : ℝ × ℝ) :
    BviscTilde2 ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2
        else -(velUV ψ).1 ^ 3 * (velUV ψ).2)
      else (if j = 0 then -(velUV ψ).1 ^ 3 * (velUV ψ).2 else (velUV ψ).1 ^ 4) := by rfl

@[simp] theorem BviscTilde2_00 (ψ : ℝ × ℝ) :
    BviscTilde2 ψ 0 0 = (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 := by rfl

@[simp] theorem BviscTilde2_01 (ψ : ℝ × ℝ) :
    BviscTilde2 ψ 0 1 = -(velUV ψ).1 ^ 3 * (velUV ψ).2 := by rfl

@[simp] theorem BviscTilde2_10 (ψ : ℝ × ℝ) :
    BviscTilde2 ψ 1 0 = -(velUV ψ).1 ^ 3 * (velUV ψ).2 := by rfl

@[simp] theorem BviscTilde2_11 (ψ : ℝ × ℝ) :
    BviscTilde2 ψ 1 1 = (velUV ψ).1 ^ 4 := by rfl

/-- Reduced 1+1D thermal regulator matrix `B_{ther}(ψ)` (`(3.4)`). -/
noncomputable def Bther2 (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := (velUV ψ).1
  let v := (velUV ψ).2
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 16 * u ^ 2 * v ^ 2 else -4 * u * v * (4 * v ^ 2 + 1))
    else (if j = 0 then -4 * u * v * (4 * v ^ 2 + 1) else (4 * v ^ 2 + 1) ^ 2)

theorem Bther2_def (ψ : ℝ × ℝ) :
    Bther2 ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 16 * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2
        else -4 * (velUV ψ).1 * (velUV ψ).2 * (4 * (velUV ψ).2 ^ 2 + 1))
      else (if j = 0 then -4 * (velUV ψ).1 * (velUV ψ).2 * (4 * (velUV ψ).2 ^ 2 + 1)
        else (4 * (velUV ψ).2 ^ 2 + 1) ^ 2) := by rfl

@[simp] theorem Bther2_00 (ψ : ℝ × ℝ) :
    Bther2 ψ 0 0 = 16 * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 := by rfl

@[simp] theorem Bther2_01 (ψ : ℝ × ℝ) :
    Bther2 ψ 0 1 = -4 * (velUV ψ).1 * (velUV ψ).2 * (4 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem Bther2_10 (ψ : ℝ × ℝ) :
    Bther2 ψ 1 0 = -4 * (velUV ψ).1 * (velUV ψ).2 * (4 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem Bther2_11 (ψ : ℝ × ℝ) :
    Bther2 ψ 1 1 = (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 := by rfl

/-- Reduced 1+1D velocity regulator matrix `B_{velo}(ψ)` (`(3.5)`). -/
noncomputable def Bvelo2 (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := (velUV ψ).1
  let v := (velUV ψ).2
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (u ^ 2 + v ^ 2) ^ 2 else -2 * (u ^ 2 + v ^ 2) * u * v)
    else (if j = 0 then -2 * (u ^ 2 + v ^ 2) * u * v else 4 * u ^ 2 * v ^ 2)

theorem Bvelo2_def (ψ : ℝ × ℝ) :
    Bvelo2 ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) ^ 2
        else -2 * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) * (velUV ψ).1 * (velUV ψ).2)
      else (if j = 0 then -2 * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) * (velUV ψ).1 * (velUV ψ).2
        else 4 * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2) := by rfl

@[simp] theorem Bvelo2_00 (ψ : ℝ × ℝ) :
    Bvelo2 ψ 0 0 = ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) ^ 2 := by rfl

@[simp] theorem Bvelo2_01 (ψ : ℝ × ℝ) :
    Bvelo2 ψ 0 1 = -2 * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) * (velUV ψ).1 * (velUV ψ).2 := by rfl

@[simp] theorem Bvelo2_10 (ψ : ℝ × ℝ) :
    Bvelo2 ψ 1 0 = -2 * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) * (velUV ψ).1 * (velUV ψ).2 := by rfl

@[simp] theorem Bvelo2_11 (ψ : ℝ × ℝ) :
    Bvelo2 ψ 1 1 = 4 * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 := by rfl

/-- Reduced 1+1D BDN matrix `B(ψ) = \tilde{η} \tilde{B}_{visc}(ψ) - μ B_{ther}(ψ) - ν B_{velo}(ψ)`
(`(3.2)`). -/
noncomputable def B2 (η μ ν : ℝ) (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  etaTilde η • BviscTilde2 ψ - μ • Bther2 ψ - ν • Bvelo2 ψ

theorem B2_def (η μ ν : ℝ) (ψ : ℝ × ℝ) :
    B2 η μ ν ψ = etaTilde η • BviscTilde2 ψ - μ • Bther2 ψ - ν • Bvelo2 ψ := by rfl

@[simp] theorem B2_00 (η μ ν : ℝ) (ψ : ℝ × ℝ) :
    B2 η μ ν ψ 0 0 = etaTilde η * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 -
      16 * μ * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 -
      ν * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) ^ 2 := by
  simp [B2_def]; ring

@[simp] theorem B2_01 (η μ ν : ℝ) (ψ : ℝ × ℝ) :
    B2 η μ ν ψ 0 1 = -((velUV ψ).1 * (velUV ψ).2) *
      (etaTilde η * (velUV ψ).1 ^ 2 - 4 * μ * (4 * (velUV ψ).2 ^ 2 + 1) -
        2 * ν * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2)) := by
  simp [B2_def]; ring

@[simp] theorem B2_10 (η μ ν : ℝ) (ψ : ℝ × ℝ) :
    B2 η μ ν ψ 1 0 = B2 η μ ν ψ 0 1 := by
  simp [B2_def]; ring

@[simp] theorem B2_11 (η μ ν : ℝ) (ψ : ℝ × ℝ) :
    B2 η μ ν ψ 1 1 = etaTilde η * (velUV ψ).1 ^ 4 - μ * (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 -
      4 * ν * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 := by
  simp [B2_def]; ring

theorem B2_isSymm (η μ ν : ℝ) (ψ : ℝ × ℝ) : (B2 η μ ν ψ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma B4_embed_block_entries (η μ ν u v : ℝ) (huv : u ^ 2 - v ^ 2 = 1) :
    let U : Fin 4 → ℝ := ![u, v, 0, 0]
    (η * Bvisc4 U 0 1 0 1 - μ * Bther4 U 0 1 0 1 - ν * Bvelo4 U 0 1 0 1 =
      (4 / 3 : ℝ) * η * u ^ 2 * v ^ 2 - 16 * μ * u ^ 2 * v ^ 2 - ν * (u ^ 2 + v ^ 2) ^ 2) ∧
    (η * Bvisc4 U 0 1 1 1 - μ * Bther4 U 0 1 1 1 - ν * Bvelo4 U 0 1 1 1 =
      u * v * ((4 / 3 : ℝ) * η * u ^ 2 - 4 * μ * (4 * v ^ 2 + 1) -
        2 * ν * (u ^ 2 + v ^ 2))) ∧
    (η * Bvisc4 U 1 1 0 1 - μ * Bther4 U 1 1 0 1 - ν * Bvelo4 U 1 1 0 1 =
      u * v * ((4 / 3 : ℝ) * η * u ^ 2 - 4 * μ * (4 * v ^ 2 + 1) -
        2 * ν * (u ^ 2 + v ^ 2))) ∧
    (η * Bvisc4 U 1 1 1 1 - μ * Bther4 U 1 1 1 1 - ν * Bvelo4 U 1 1 1 1 =
      (4 / 3 : ℝ) * η * u ^ 4 - μ * (4 * v ^ 2 + 1) ^ 2 - 4 * ν * u ^ 2 * v ^ 2) := by
  intro U
  have hU0 : U 0 = u := by rfl
  have hU1 : U 1 = v := by rfl
  have hU2 : U 2 = 0 := by rfl
  have hU3 : U 3 = 0 := by rfl
  simp only [Bvisc4_def, Bther4_def, Bvelo4_def, projPi4_def, Fin.sum_univ_four,
    hU0, hU1, hU2, hU3, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
    g4_zero, g4_one, g4_two, g4_three]
  have hu2 : u ^ 2 = 1 + v ^ 2 := by linarith [huv]
  have hu3 : u ^ 3 = u * (1 + v ^ 2) := by rw [pow_succ, hu2]; ring
  have hu4 : u ^ 4 = (1 + v ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ring_nf; simp only [hu2, hu3, hu4]; ring)

/-- Exact 1+1D reduction bridge: for `ψ ∈ TauCeti.futureCone ℝ`, `B2 η μ ν ψ` equals the metric
conjugation `g2Mat * M * g2Mat` of the `(0, 1)` block of `B4 η μ ν (![ψ.1, ψ.2, 0, 0]) · 1 · 1`. -/
theorem B2_eq_g2Mat_mul_B4 {η μ ν : ℝ} {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    B2 η μ ν ψ = g2Mat * (Matrix.of fun α γ : Fin 2 ↦
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) * g2Mat := by
  have huv : (velUV ψ).1 ^ 2 - (velUV ψ).2 ^ 2 = 1 := velUV_sq_sub hψ
  obtain ⟨h00, h01, h10, h11⟩ := B4_embed_block_entries η μ ν (velUV ψ).1 (velUV ψ).2 huv
  have hM00 : (Matrix.of fun α γ : Fin 2 ↦
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) 0 0 =
      (4 / 3 : ℝ) * η * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 -
        16 * μ * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 -
        ν * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2) ^ 2 := by
    change B4 η μ ν ![ψ.1, ψ.2, 0, 0] 0 1 0 1 = _
    simpa only [B4_def, fourVel4_embed] using h00
  have hM01 : (Matrix.of fun α γ : Fin 2 ↦
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) 0 1 =
      (velUV ψ).1 * (velUV ψ).2 * ((4 / 3 : ℝ) * η * (velUV ψ).1 ^ 2 -
        4 * μ * (4 * (velUV ψ).2 ^ 2 + 1) - 2 * ν * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2)) := by
    change B4 η μ ν ![ψ.1, ψ.2, 0, 0] 0 1 1 1 = _
    simpa only [B4_def, fourVel4_embed] using h01
  have hM10 : (Matrix.of fun α γ : Fin 2 ↦
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) 1 0 =
      (velUV ψ).1 * (velUV ψ).2 * ((4 / 3 : ℝ) * η * (velUV ψ).1 ^ 2 -
        4 * μ * (4 * (velUV ψ).2 ^ 2 + 1) - 2 * ν * ((velUV ψ).1 ^ 2 + (velUV ψ).2 ^ 2)) := by
    change B4 η μ ν ![ψ.1, ψ.2, 0, 0] 1 1 0 1 = _
    simpa only [B4_def, fourVel4_embed] using h10
  have hM11 : (Matrix.of fun α γ : Fin 2 ↦
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) 1 1 =
      (4 / 3 : ℝ) * η * (velUV ψ).1 ^ 4 - μ * (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 -
        4 * ν * (velUV ψ).1 ^ 2 * (velUV ψ).2 ^ 2 := by
    change B4 η μ ν ![ψ.1, ψ.2, 0, 0] 1 1 1 1 = _
    simpa only [B4_def, fourVel4_embed] using h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply,
      Fin.isValue, g2_zero, g2_one, ite_true, ite_false, zero_ne_one, one_ne_zero, hM00, hM01,
      hM10, hM11, B2_00, B2_01, B2_10, B2_11, etaTilde_def] <;> ring

/-- Transverse `(2, 3)` entries of `B4` on planar states `![ψ.1, ψ.2, 0, 0]`. -/
theorem B4_embed_transverse_block (η μ ν : ℝ) {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (∀ α : Fin 2, ∀ γ : Fin 2,
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.natAdd 2 γ) 1 = 0) ∧
    (∀ α : Fin 2, ∀ γ : Fin 2,
      B4 η μ ν ![ψ.1, ψ.2, 0, 0] (Fin.natAdd 2 α) 1 (Fin.castAdd 2 γ) 1 = 0) ∧
    B4 η μ ν ![ψ.1, ψ.2, 0, 0] 2 1 2 1 = η * (velUV ψ).1 ^ 2 - ν * (velUV ψ).2 ^ 2 ∧
    B4 η μ ν ![ψ.1, ψ.2, 0, 0] 3 1 3 1 = η * (velUV ψ).1 ^ 2 - ν * (velUV ψ).2 ^ 2 ∧
    B4 η μ ν ![ψ.1, ψ.2, 0, 0] 2 1 3 1 = 0 ∧
    B4 η μ ν ![ψ.1, ψ.2, 0, 0] 3 1 2 1 = 0 := by
  have huv : (velUV ψ).1 ^ 2 - (velUV ψ).2 ^ 2 = 1 := velUV_sq_sub hψ
  rw [velUV_apply] at huv
  dsimp only at huv
  have hu2 : theta2 ψ ^ 2 * ψ.1 ^ 2 = 1 + theta2 ψ ^ 2 * ψ.2 ^ 2 := by
    have : (theta2 ψ * ψ.1) ^ 2 = 1 + (theta2 ψ * ψ.2) ^ 2 := by linarith [huv]
    linarith [show (theta2 ψ * ψ.1) ^ 2 = theta2 ψ ^ 2 * ψ.1 ^ 2 by ring,
      show (theta2 ψ * ψ.2) ^ 2 = theta2 ψ ^ 2 * ψ.2 ^ 2 by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α γ
    fin_cases α <;> fin_cases γ <;>
      simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]
  · intro α γ
    fin_cases α <;> fin_cases γ <;>
      simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]
  · simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]
    linear_combination -η * hu2
  · simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]
    linear_combination -η * hu2
  · simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]
  · simp [B4_def, Bvisc4_def, Bther4_def, Bvelo4_def]

/-- Profile ODE RHS `F(ψ, q) = (-(T^{01}(ψ) - q⁰), T^{11}(ψ) - q¹)` (`(3.1)`). -/
noncomputable def F2 (ψ : ℝ × ℝ) (q0 q1 : ℝ) : ℝ × ℝ :=
  (-((stressFlux2 ψ).1 - q0), (stressFlux2 ψ).2 - q1)

theorem F2_def (ψ : ℝ × ℝ) (q0 q1 : ℝ) :
    F2 ψ q0 q1 = (-((stressFlux2 ψ).1 - q0), (stressFlux2 ψ).2 - q1) := by rfl

@[simp] theorem F2_fst (ψ : ℝ × ℝ) (q0 q1 : ℝ) :
    (F2 ψ q0 q1).1 = -((stressFlux2 ψ).1 - q0) := by rfl

@[simp] theorem F2_snd (ψ : ℝ × ℝ) (q0 q1 : ℝ) :
    (F2 ψ q0 q1).2 = (stressFlux2 ψ).2 - q1 := by rfl

/-- Normalized profile ODE RHS `F(ψ, q̃)` with `q¹ = 1`, `q⁰ = q̃^{-1/2}` (`(3.1)`). -/
noncomputable def F2Qtilde (ψ : ℝ × ℝ) (qtilde : ℝ) : ℝ × ℝ :=
  F2 ψ ((Real.sqrt qtilde)⁻¹) 1

theorem F2Qtilde_def (ψ : ℝ × ℝ) (qtilde : ℝ) :
    F2Qtilde ψ qtilde = F2 ψ ((Real.sqrt qtilde)⁻¹) 1 := by rfl

@[simp] theorem F2Qtilde_fst (ψ : ℝ × ℝ) (qtilde : ℝ) :
    (F2Qtilde ψ qtilde).1 = -((stressFlux2 ψ).1 - (Real.sqrt qtilde)⁻¹) := by rfl

@[simp] theorem F2Qtilde_snd (ψ : ℝ × ℝ) (qtilde : ℝ) :
    (F2Qtilde ψ qtilde).2 = (stressFlux2 ψ).2 - 1 := by rfl

/-- Unconjugated Jacobian matrix `(2.5)` `(3/4) θ⁻⁵ ∂T^{α1}/∂ψ_γ`. -/
noncomputable def dT2 (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := (velUV ψ).1
  let v := (velUV ψ).2
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then v * (6 * v ^ 2 + 5) else u * (6 * v ^ 2 + 1))
    else (if j = 0 then u * (6 * v ^ 2 + 1) else v * (6 * v ^ 2 + 3))

theorem dT2_def (ψ : ℝ × ℝ) :
    dT2 ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 5)
        else (velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1))
      else (if j = 0 then (velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1)
        else (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 3)) := by rfl

@[simp] theorem dT2_00 (ψ : ℝ × ℝ) :
    dT2 ψ 0 0 = (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 5) := by rfl

@[simp] theorem dT2_01 (ψ : ℝ × ℝ) :
    dT2 ψ 0 1 = (velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem dT2_10 (ψ : ℝ × ℝ) :
    dT2 ψ 1 0 = (velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem dT2_11 (ψ : ℝ × ℝ) :
    dT2 ψ 1 1 = (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 3) := by rfl

/-- Scaled linearization matrix `A(ψ)` of `F(·, q)` (`(3.8)`). -/
noncomputable def A2 (ψ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := (velUV ψ).1
  let v := (velUV ψ).2
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then v * (6 * u ^ 2 - 1) else -u * (6 * v ^ 2 + 1))
    else (if j = 0 then -u * (6 * v ^ 2 + 1) else v * (6 * v ^ 2 + 3))

theorem A2_def (ψ : ℝ × ℝ) :
    A2 ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (velUV ψ).2 * (6 * (velUV ψ).1 ^ 2 - 1)
        else -(velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1))
      else (if j = 0 then -(velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1)
        else (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 3)) := by rfl

@[simp] theorem A2_00 (ψ : ℝ × ℝ) :
    A2 ψ 0 0 = (velUV ψ).2 * (6 * (velUV ψ).1 ^ 2 - 1) := by rfl

@[simp] theorem A2_01 (ψ : ℝ × ℝ) :
    A2 ψ 0 1 = -(velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem A2_10 (ψ : ℝ × ℝ) :
    A2 ψ 1 0 = -(velUV ψ).1 * (6 * (velUV ψ).2 ^ 2 + 1) := by rfl

@[simp] theorem A2_11 (ψ : ℝ × ℝ) :
    A2 ψ 1 1 = (velUV ψ).2 * (6 * (velUV ψ).2 ^ 2 + 3) := by rfl

theorem A2_isSymm (ψ : ℝ × ℝ) : (A2 ψ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem A2_eq_g2Mat_mul_dT2 {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    A2 ψ = g2Mat * dT2 ψ * g2Mat := by
  have huv : (velUV ψ).1 ^ 2 = 1 + (velUV ψ).2 ^ 2 := by linarith [velUV_sq_sub hψ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply,
      Fin.isValue, g2_zero, g2_one, ite_true, ite_false, zero_ne_one, one_ne_zero,
      dT2_00, dT2_01, dT2_10, dT2_11, A2_00, A2_01, A2_10, A2_11] <;>
    (try rw [huv]) <;> ring

theorem A2_det {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (A2 ψ).det = 2 * (velUV ψ).2 ^ 2 - 1 := by
  have huv : (velUV ψ).1 ^ 2 - (velUV ψ).2 ^ 2 = 1 := velUV_sq_sub hψ
  rw [Matrix.det_fin_two, A2_00, A2_01, A2_10, A2_11]
  nlinarith [huv, sq_nonneg (velUV ψ).2]

/-- Exact Fréchet derivative of `F2 · q0 q1` on `TauCeti.futureCone ℝ`:
`D_ψ F2(ψ) = (4 / 3) θ(ψ)⁵ A(ψ)` (`(3.1)–(3.8)`). -/
theorem hasFDerivAt_F2 {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) (q0 q1 : ℝ) :
    HasFDerivAt (fun p ↦ F2 p q0 q1)
      (ODE.prodMatrixCLM (((4 / 3 : ℝ) * theta2 ψ ^ 5) • A2 ψ)) ψ := by
  let Q : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  have hQ_pos : 0 < Q ψ := by
    dsimp [Q]; rw [← minkowskiNormSq_real]; exact TauCeti.minkowskiNormSq_pos hψ
  have hQ_deriv : HasFDerivAt Q
      ((2 * ψ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * ψ.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) ψ := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ)).pow 2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ)).pow 2
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [smul_eq_mul]
  have hQm2 := (hasFDerivAt_inv (pow_ne_zero 2 hQ_pos.ne')).comp ψ (hQ_deriv.pow 2)
  have hQm3 := (hasFDerivAt_inv (pow_ne_zero 3 hQ_pos.ne')).comp ψ (hQ_deriv.pow 3)
  have h12 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ))
  have hfst_rat := (((h12.mul hQm3).const_mul (4 / 3 : ℝ)).sub_const q0).neg
  have h2sq := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ)).pow 2
  have hsnd_rat := (((h2sq.mul hQm3).const_mul (4 / 3 : ℝ)).add
    (hQm2.const_mul (1 / 3 : ℝ))).sub_const q1
  have hev : (fun p ↦ F2 p q0 q1) =ᶠ[𝓝 ψ]
      fun p ↦ (-((4 / 3 : ℝ) * (p.1 * p.2 * ((Q p) ^ 3)⁻¹) - q0),
        (4 / 3 : ℝ) * (p.2 ^ 2 * ((Q p) ^ 3)⁻¹) + (1 / 3 : ℝ) * ((Q p) ^ 2)⁻¹ - q1) := by
    filter_upwards [isOpen_futureCone_real.mem_nhds hψ] with p hp
    rw [F2_def, stressFlux2_rational hp]
    simp only [Q, _root_.zpow_neg, zpow_ofNat]
    ext <;> dsimp <;> ring
  refine ((hfst_rat.prodMk hsnd_rat).congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  have hQ_sq_th : Q ψ = (theta2 ψ ^ 2)⁻¹ := by
    dsimp [Q]; rw [← minkowskiNormSq_real, theta2_sq hψ, inv_inv]
  have hth_pos : 0 < theta2 ψ := theta2_pos hψ
  ext
  · simp only [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, add_apply, sub_apply, Pi.mul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      ODE.prodMatrixCLM_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      A2_00, A2_01, velUV_apply, hQ_sq_th, inv_pow, inv_inv]
    field_simp [hth_pos.ne']
    ring
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, add_apply, sub_apply, Pi.mul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      ODE.prodMatrixCLM_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      A2_10, A2_11, velUV_apply, hQ_sq_th, inv_pow, inv_inv]
    field_simp [hth_pos.ne']
    ring

theorem contDiffOn_F2 (q0 q1 : ℝ) :
    ContDiffOn ℝ 1 (fun p ↦ F2 p q0 q1) (TauCeti.futureCone ℝ) := by
  let Q : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  have hQ_ne : ∀ p ∈ TauCeti.futureCone ℝ, Q p ≠ 0 := fun p hp ↦ by
    dsimp [Q]; rw [← minkowskiNormSq_real]; exact (TauCeti.minkowskiNormSq_pos hp).ne'
  have heq : EqOn (fun p ↦ F2 p q0 q1)
      (fun p ↦ (-((4 / 3 : ℝ) * (p.1 * p.2 * (Q p ^ 3)⁻¹) - q0),
        (4 / 3 : ℝ) * (p.2 ^ 2 * (Q p ^ 3)⁻¹) + (1 / 3 : ℝ) * (Q p ^ 2)⁻¹ - q1))
      (TauCeti.futureCone ℝ) := fun p hp ↦ by
    dsimp only
    rw [F2_def, stressFlux2_rational hp]
    simp only [Q, _root_.zpow_neg, zpow_ofNat]
    ext <;> dsimp <;> ring
  refine ContDiffOn.congr ?_ heq
  have hQ_cd : ContDiffOn ℝ 1 Q (TauCeti.futureCone ℝ) := by
    dsimp [Q]; fun_prop
  have hQm2 : ContDiffOn ℝ 1 (fun p ↦ (Q p ^ 2)⁻¹) (TauCeti.futureCone ℝ) :=
    (hQ_cd.pow 2).inv fun p hp ↦ pow_ne_zero 2 (hQ_ne p hp)
  have hQm3 : ContDiffOn ℝ 1 (fun p ↦ (Q p ^ 3)⁻¹) (TauCeti.futureCone ℝ) :=
    (hQ_cd.pow 3).inv fun p hp ↦ pow_ne_zero 3 (hQ_ne p hp)
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ -((4 / 3 : ℝ) * (p.1 * p.2 * (Q p ^ 3)⁻¹) - q0))
      (TauCeti.futureCone ℝ) :=
    (((contDiffOn_const.mul ((contDiff_fst.contDiffOn.mul
      contDiff_snd.contDiffOn).mul hQm3))).sub contDiffOn_const).neg
  have h2 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ (4 / 3 : ℝ) * (p.2 ^ 2 * (Q p ^ 3)⁻¹) + (1 / 3 : ℝ) * (Q p ^ 2)⁻¹ - q1)
      (TauCeti.futureCone ℝ) :=
    ((contDiffOn_const.mul ((contDiff_snd.contDiffOn.pow 2).mul hQm3)).add
      (contDiffOn_const.mul hQm2)).sub contDiffOn_const
  exact h1.prodMk h2

theorem contDiffOn_B2_entry (η μ ν : ℝ) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun ψ ↦ B2 η μ ν ψ i j) (TauCeti.futureCone ℝ) := by
  let Q : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  have hQ_ne : ∀ p ∈ TauCeti.futureCone ℝ, Q p ≠ 0 := fun p hp ↦ by
    dsimp [Q]; rw [← minkowskiNormSq_real]; exact (TauCeti.minkowskiNormSq_pos hp).ne'
  have hQ_cd : ContDiffOn ℝ 1 Q (TauCeti.futureCone ℝ) := by dsimp [Q]; fun_prop
  have hQi : ContDiffOn ℝ 1 (fun p ↦ (Q p)⁻¹) (TauCeti.futureCone ℝ) := hQ_cd.inv hQ_ne
  have hQ2i : ContDiffOn ℝ 1 (fun p ↦ (Q p ^ 2)⁻¹) (TauCeti.futureCone ℝ) :=
    (hQ_cd.pow 2).inv fun p hp ↦ pow_ne_zero 2 (hQ_ne p hp)
  have hsq : ∀ ψ ∈ TauCeti.futureCone ℝ, theta2 ψ ^ 2 = (Q ψ)⁻¹ := fun ψ hψ ↦ by
    rw [theta2_sq hψ, minkowskiNormSq_real]
  have h4 : ∀ ψ ∈ TauCeti.futureCone ℝ, theta2 ψ ^ 4 = (Q ψ ^ 2)⁻¹ := fun ψ hψ ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq ψ hψ, inv_pow]
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1) (TauCeti.futureCone ℝ) :=
    contDiff_fst.contDiffOn
  have hf2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2) (TauCeti.futureCone ℝ) :=
    contDiff_snd.contDiffOn
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h00 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        etaTilde η * (p.1 ^ 2 * p.2 ^ 2 * (Q p ^ 2)⁻¹) -
          16 * μ * (p.1 ^ 2 * p.2 ^ 2 * (Q p ^ 2)⁻¹) -
          ν * ((p.1 ^ 2 + p.2 ^ 2) ^ 2 * (Q p ^ 2)⁻¹)) (TauCeti.futureCone ℝ) :=
      ((contDiffOn_const.mul (((hf1.pow 2).mul (hf2.pow 2)).mul hQ2i)).sub
        (contDiffOn_const.mul (((hf1.pow 2).mul (hf2.pow 2)).mul hQ2i))).sub
        (contDiffOn_const.mul ((((hf1.pow 2).add (hf2.pow 2)).pow 2).mul hQ2i))
    refine h00.congr fun ψ hψ ↦ ?_
    rw [B2_00, velUV_apply]
    calc etaTilde η * (theta2 ψ * ψ.1) ^ 2 * (theta2 ψ * ψ.2) ^ 2 -
          16 * μ * (theta2 ψ * ψ.1) ^ 2 * (theta2 ψ * ψ.2) ^ 2 -
          ν * ((theta2 ψ * ψ.1) ^ 2 + (theta2 ψ * ψ.2) ^ 2) ^ 2
        = etaTilde η * (ψ.1 ^ 2 * ψ.2 ^ 2 * theta2 ψ ^ 4) -
            16 * μ * (ψ.1 ^ 2 * ψ.2 ^ 2 * theta2 ψ ^ 4) -
            ν * ((ψ.1 ^ 2 + ψ.2 ^ 2) ^ 2 * theta2 ψ ^ 4) := by ring
      _ = _ := by rw [h4 ψ hψ]
  · have h01 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        -(p.1 * p.2 * (Q p)⁻¹) * (etaTilde η * (p.1 ^ 2 * (Q p)⁻¹) -
          4 * μ * (4 * (p.2 ^ 2 * (Q p)⁻¹) + 1) -
          2 * ν * ((p.1 ^ 2 + p.2 ^ 2) * (Q p)⁻¹))) (TauCeti.futureCone ℝ) :=
      ((hf1.mul hf2).mul hQi).neg.mul
        (((contDiffOn_const.mul ((hf1.pow 2).mul hQi)).sub
          (contDiffOn_const.mul ((contDiffOn_const.mul ((hf2.pow 2).mul hQi)).add
            contDiffOn_const))).sub
          (contDiffOn_const.mul (((hf1.pow 2).add (hf2.pow 2)).mul hQi)))
    refine h01.congr fun ψ hψ ↦ ?_
    rw [B2_01, velUV_apply]
    calc -((theta2 ψ * ψ.1) * (theta2 ψ * ψ.2)) *
          (etaTilde η * (theta2 ψ * ψ.1) ^ 2 -
            4 * μ * (4 * (theta2 ψ * ψ.2) ^ 2 + 1) -
            2 * ν * ((theta2 ψ * ψ.1) ^ 2 + (theta2 ψ * ψ.2) ^ 2))
        = -(ψ.1 * ψ.2 * theta2 ψ ^ 2) *
            (etaTilde η * (ψ.1 ^ 2 * theta2 ψ ^ 2) -
              4 * μ * (4 * (ψ.2 ^ 2 * theta2 ψ ^ 2) + 1) -
              2 * ν * ((ψ.1 ^ 2 + ψ.2 ^ 2) * theta2 ψ ^ 2)) := by ring
      _ = _ := by rw [hsq ψ hψ]
  · have h10 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        -(p.1 * p.2 * (Q p)⁻¹) * (etaTilde η * (p.1 ^ 2 * (Q p)⁻¹) -
          4 * μ * (4 * (p.2 ^ 2 * (Q p)⁻¹) + 1) -
          2 * ν * ((p.1 ^ 2 + p.2 ^ 2) * (Q p)⁻¹))) (TauCeti.futureCone ℝ) :=
      ((hf1.mul hf2).mul hQi).neg.mul
        (((contDiffOn_const.mul ((hf1.pow 2).mul hQi)).sub
          (contDiffOn_const.mul ((contDiffOn_const.mul ((hf2.pow 2).mul hQi)).add
            contDiffOn_const))).sub
          (contDiffOn_const.mul (((hf1.pow 2).add (hf2.pow 2)).mul hQi)))
    refine h10.congr fun ψ hψ ↦ ?_
    rw [B2_10, B2_01, velUV_apply]
    calc -((theta2 ψ * ψ.1) * (theta2 ψ * ψ.2)) *
          (etaTilde η * (theta2 ψ * ψ.1) ^ 2 -
            4 * μ * (4 * (theta2 ψ * ψ.2) ^ 2 + 1) -
            2 * ν * ((theta2 ψ * ψ.1) ^ 2 + (theta2 ψ * ψ.2) ^ 2))
        = -(ψ.1 * ψ.2 * theta2 ψ ^ 2) *
            (etaTilde η * (ψ.1 ^ 2 * theta2 ψ ^ 2) -
              4 * μ * (4 * (ψ.2 ^ 2 * theta2 ψ ^ 2) + 1) -
              2 * ν * ((ψ.1 ^ 2 + ψ.2 ^ 2) * theta2 ψ ^ 2)) := by ring
      _ = _ := by rw [hsq ψ hψ]
  · have h11 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        etaTilde η * (p.1 ^ 4 * (Q p ^ 2)⁻¹) -
          μ * (4 * (p.2 ^ 2 * (Q p)⁻¹) + 1) ^ 2 -
          4 * ν * (p.1 ^ 2 * p.2 ^ 2 * (Q p ^ 2)⁻¹)) (TauCeti.futureCone ℝ) :=
      ((contDiffOn_const.mul ((hf1.pow 4).mul hQ2i)).sub
        (contDiffOn_const.mul (((contDiffOn_const.mul ((hf2.pow 2).mul hQi)).add
          contDiffOn_const).pow 2))).sub
        (contDiffOn_const.mul (((hf1.pow 2).mul (hf2.pow 2)).mul hQ2i))
    refine h11.congr fun ψ hψ ↦ ?_
    rw [B2_11, velUV_apply]
    calc etaTilde η * (theta2 ψ * ψ.1) ^ 4 -
          μ * (4 * (theta2 ψ * ψ.2) ^ 2 + 1) ^ 2 -
          4 * ν * (theta2 ψ * ψ.1) ^ 2 * (theta2 ψ * ψ.2) ^ 2
        = etaTilde η * (ψ.1 ^ 4 * theta2 ψ ^ 4) -
            μ * (4 * (ψ.2 ^ 2 * theta2 ψ ^ 2) + 1) ^ 2 -
            4 * ν * (ψ.1 ^ 2 * ψ.2 ^ 2 * theta2 ψ ^ 4) := by ring
      _ = _ := by rw [hsq ψ hψ, h4 ψ hψ]

theorem contDiffOn_B2 (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (fun ψ (i j : Fin 2) ↦ B2 η μ ν ψ i j) (TauCeti.futureCone ℝ) :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ contDiffOn_B2_entry η μ ν i j

end DissipationTensors

/-! ### 4. Causality Predicates (`(1.7)`, `(1.14)`, `(1.15)`) -/

section Causality

/-- Critical velocity regulator value `ν_*(η, μ) = (1/(3η) - 1/(9μ))⁻¹` (`(1.15)`). -/
noncomputable def nuStar (η μ : ℝ) : ℝ := ((1 : ℝ) / (3 * η) - (1 : ℝ) / (9 * μ))⁻¹

theorem nuStar_def (η μ : ℝ) :
    nuStar η μ = ((1 : ℝ) / (3 * η) - (1 : ℝ) / (9 * μ))⁻¹ := by rfl

theorem nuStar_eq_div {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    nuStar η μ = 9 * η * μ / (3 * μ - η) := by
  have hμpos : 0 < μ := by linarith
  rw [nuStar_def]
  have h1 : (1 : ℝ) / (3 * η) - (1 : ℝ) / (9 * μ) = (3 * μ - η) / (9 * η * μ) := by
    field_simp [hη.ne', hμpos.ne']
    ring
  rw [h1, inv_div]

theorem nuStar_pos {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    0 < nuStar η μ := by
  rw [nuStar_eq_div hη hμ]
  have hμpos : 0 < μ := by linarith
  have hsub : 0 < 3 * μ - η := by linarith
  positivity

theorem three_mul_lt_nuStar {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    3 * η < nuStar η μ := by
  rw [nuStar_eq_div hη hμ]
  have hsub : 0 < 3 * μ - η := by linarith
  rw [lt_div_iff₀ hsub]
  nlinarith

/-- **Repaired general causality condition** (`(1.7)`): `μ ≥ (4/3) η` and `ν ≥ ν_*(η, μ)`. -/
def IsCausal (η μ ν : ℝ) : Prop := (4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ ≤ ν

theorem isCausal_def (η μ ν : ℝ) :
    IsCausal η μ ν = ((4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ ≤ ν) := by rfl

@[simp] theorem isCausal_iff {η μ ν : ℝ} :
    IsCausal η μ ν ↔ (4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ ≤ ν := by rfl

/-- **Repaired strict causality condition** (`(1.14)`): `μ ≥ (4/3) η` and `ν > ν_*(η, μ)`. -/
def IsStrictlyCausal (η μ ν : ℝ) : Prop := (4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ < ν

theorem isStrictlyCausal_def (η μ ν : ℝ) :
    IsStrictlyCausal η μ ν = ((4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ < ν) := by rfl

@[simp] theorem isStrictlyCausal_iff {η μ ν : ℝ} :
    IsStrictlyCausal η μ ν ↔ (4 / 3 : ℝ) * η ≤ μ ∧ nuStar η μ < ν := by rfl

/-- **Sharp causality condition** (`(1.15)`): `μ ≥ (4/3) η` and `ν = ν_*(η, μ)`. -/
def IsSharplyCausal (η μ ν : ℝ) : Prop := (4 / 3 : ℝ) * η ≤ μ ∧ ν = nuStar η μ

theorem isSharplyCausal_def (η μ ν : ℝ) :
    IsSharplyCausal η μ ν = ((4 / 3 : ℝ) * η ≤ μ ∧ ν = nuStar η μ) := by rfl

@[simp] theorem isSharplyCausal_iff {η μ ν : ℝ} :
    IsSharplyCausal η μ ν ↔ (4 / 3 : ℝ) * η ≤ μ ∧ ν = nuStar η μ := by rfl

/-- **Literal compiled `(1.7)`** (with reversed `≤`): `μ ≥ (4/3) η` and `ν ≤ ν_*(η, μ)`. -/
def IsLiteralCausal (η μ ν : ℝ) : Prop := (4 / 3 : ℝ) * η ≤ μ ∧ ν ≤ nuStar η μ

theorem isLiteralCausal_def (η μ ν : ℝ) :
    IsLiteralCausal η μ ν = ((4 / 3 : ℝ) * η ≤ μ ∧ ν ≤ nuStar η μ) := by rfl

@[simp] theorem isLiteralCausal_iff {η μ ν : ℝ} :
    IsLiteralCausal η μ ν ↔ (4 / 3 : ℝ) * η ≤ μ ∧ ν ≤ nuStar η μ := by rfl

/-- **Literal compiled `(1.14)`** (with reversed `<`): `μ ≥ (4/3) η` and `ν < ν_*(η, μ)`. -/
def IsLiteralStrictlyCausal (η μ ν : ℝ) : Prop := (4 / 3 : ℝ) * η ≤ μ ∧ ν < nuStar η μ

theorem isLiteralStrictlyCausal_def (η μ ν : ℝ) :
    IsLiteralStrictlyCausal η μ ν = ((4 / 3 : ℝ) * η ≤ μ ∧ ν < nuStar η μ) := by rfl

@[simp] theorem isLiteralStrictlyCausal_iff {η μ ν : ℝ} :
    IsLiteralStrictlyCausal η μ ν ↔ (4 / 3 : ℝ) * η ≤ μ ∧ ν < nuStar η μ := by rfl

end Causality

/-! ### 5. Shocks, Lax Shocks, Dissipation Profiles, and Symmetries -/

section ShocksAndProfiles

/-- 1+1D standing right-moving Lax 1-shock pair `(ψ_-, ψ_+)` (`q⁰ > 0`, `v_-² > 1/2 > v_+²`). -/
def IsRightMovingLaxShock2 (ψm ψp : ℝ × ℝ) : Prop :=
  ψm ∈ TauCeti.futureCone ℝ ∧ ψp ∈ TauCeti.futureCone ℝ ∧
    stressFlux2 ψm = stressFlux2 ψp ∧ 0 < (stressFlux2 ψm).1 ∧
    (1 / 2 : ℝ) < (velUV ψm).2 ^ 2 ∧ (velUV ψp).2 ^ 2 < (1 / 2 : ℝ)

theorem isRightMovingLaxShock2_def (ψm ψp : ℝ × ℝ) :
    IsRightMovingLaxShock2 ψm ψp =
      (ψm ∈ TauCeti.futureCone ℝ ∧ ψp ∈ TauCeti.futureCone ℝ ∧
        stressFlux2 ψm = stressFlux2 ψp ∧ 0 < (stressFlux2 ψm).1 ∧
        (1 / 2 : ℝ) < (velUV ψm).2 ^ 2 ∧ (velUV ψp).2 ^ 2 < (1 / 2 : ℝ)) := by rfl

@[simp] theorem isRightMovingLaxShock2_iff {ψm ψp : ℝ × ℝ} :
    IsRightMovingLaxShock2 ψm ψp ↔
      ψm ∈ TauCeti.futureCone ℝ ∧ ψp ∈ TauCeti.futureCone ℝ ∧
        stressFlux2 ψm = stressFlux2 ψp ∧ 0 < (stressFlux2 ψm).1 ∧
        (1 / 2 : ℝ) < (velUV ψm).2 ^ 2 ∧ (velUV ψp).2 ^ 2 < (1 / 2 : ℝ) := by rfl

/-- 1+1D standing left-moving Lax shock pair `(ψ_-, ψ_+)` (`q⁰ < 0`, obtained by space-reversing
a right-moving Lax shock: `(ψ_+, ψ_-)` reflected in `ψ¹ ↦ -ψ¹`). -/
def IsLeftMovingLaxShock2 (ψm ψp : ℝ × ℝ) : Prop :=
  IsRightMovingLaxShock2 (ψp.1, -ψp.2) (ψm.1, -ψm.2)

theorem isLeftMovingLaxShock2_def (ψm ψp : ℝ × ℝ) :
    IsLeftMovingLaxShock2 ψm ψp =
      IsRightMovingLaxShock2 (ψp.1, -ψp.2) (ψm.1, -ψm.2) := by rfl

@[simp] theorem isLeftMovingLaxShock2_iff {ψm ψp : ℝ × ℝ} :
    IsLeftMovingLaxShock2 ψm ψp ↔
      IsRightMovingLaxShock2 (ψp.1, -ψp.2) (ψm.1, -ψm.2) := by rfl

/-- General 1+1D standing Lax shock pair `(ψ_-, ψ_+)` (`q⁰ > 0` or `q⁰ < 0`). -/
def IsStandingLaxShock2 (ψm ψp : ℝ × ℝ) : Prop :=
  IsRightMovingLaxShock2 ψm ψp ∨ IsLeftMovingLaxShock2 ψm ψp

theorem isStandingLaxShock2_def (ψm ψp : ℝ × ℝ) :
    IsStandingLaxShock2 ψm ψp =
      (IsRightMovingLaxShock2 ψm ψp ∨ IsLeftMovingLaxShock2 ψm ψp) := by rfl

@[simp] theorem isStandingLaxShock2_iff {ψm ψp : ℝ × ℝ} :
    IsStandingLaxShock2 ψm ψp ↔
      IsRightMovingLaxShock2 ψm ψp ∨ IsLeftMovingLaxShock2 ψm ψp := by rfl

/-- 1+1D `C¹` dissipation profile `ψhat : ℝ → ℝ × ℝ` solving `(3.1)` and `(1.13)`
(`ψhat(-∞) = ψ_-`, `ψhat(+∞) = ψ_+`). -/
def IsDissipationProfile2 (η μ ν : ℝ) (ψm ψp : ℝ × ℝ) (ψhat : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 ψhat ∧
    (∀ s : ℝ, ψhat s ∈ TauCeti.futureCone ℝ) ∧
    (∀ s : ℝ, B2 η μ ν (ψhat s) *ᵥ ![deriv (fun t ↦ (ψhat t).1) s,
        deriv (fun t ↦ (ψhat t).2) s] =
      ![(F2 (ψhat s) (stressFlux2 ψm).1 (stressFlux2 ψm).2).1,
        (F2 (ψhat s) (stressFlux2 ψm).1 (stressFlux2 ψm).2).2]) ∧
    Tendsto ψhat atBot (𝓝 ψm) ∧
    Tendsto ψhat atTop (𝓝 ψp)

theorem isDissipationProfile2_def (η μ ν : ℝ) (ψm ψp : ℝ × ℝ) (ψhat : ℝ → ℝ × ℝ) :
    IsDissipationProfile2 η μ ν ψm ψp ψhat =
      (ContDiff ℝ 1 ψhat ∧
        (∀ s : ℝ, ψhat s ∈ TauCeti.futureCone ℝ) ∧
        (∀ s : ℝ, B2 η μ ν (ψhat s) *ᵥ ![deriv (fun t ↦ (ψhat t).1) s,
            deriv (fun t ↦ (ψhat t).2) s] =
          ![(F2 (ψhat s) (stressFlux2 ψm).1 (stressFlux2 ψm).2).1,
            (F2 (ψhat s) (stressFlux2 ψm).1 (stressFlux2 ψm).2).2]) ∧
        Tendsto ψhat atBot (𝓝 ψm) ∧
        Tendsto ψhat atTop (𝓝 ψp)) := by rfl

/-- Orthochronous Lorentz transformation `Λ ∈ O^+(1, 3)` preserving `PseudoEuclidean.minkowskiInner`
and future time orientation. -/
def IsOrthochronousLorentz4 (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ x y : Fin 4 → ℝ,
    PseudoEuclidean.minkowskiInner (Λ *ᵥ x) (Λ *ᵥ y) = PseudoEuclidean.minkowskiInner x y) ∧
  0 < (Λ *ᵥ ![1, 0, 0, 0]) 0

theorem isOrthochronousLorentz4_def (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    IsOrthochronousLorentz4 Λ =
      ((∀ x y : Fin 4 → ℝ,
        PseudoEuclidean.minkowskiInner (Λ *ᵥ x) (Λ *ᵥ y) = PseudoEuclidean.minkowskiInner x y) ∧
      0 < (Λ *ᵥ ![1, 0, 0, 0]) 0) := by rfl

theorem isOrthochronousLorentz4_one : IsOrthochronousLorentz4 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨fun x y ↦ by simp, by simp⟩

/-- 3+1D Rankine–Hugoniot shock condition with covariant normal `ξ`. -/
def IsRankineHugoniot4 (ξ ψm ψp : Fin 4 → ℝ) : Prop :=
  ψm ∈ stateCone4 ∧ ψp ∈ stateCone4 ∧ ψm ≠ ψp ∧
    ∀ α : Fin 4, (∑ β : Fin 4, ξ β * stressEnergy4 ψm α β) =
      (∑ β : Fin 4, ξ β * stressEnergy4 ψp α β)

theorem isRankineHugoniot4_def (ξ ψm ψp : Fin 4 → ℝ) :
    IsRankineHugoniot4 ξ ψm ψp =
      (ψm ∈ stateCone4 ∧ ψp ∈ stateCone4 ∧ ψm ≠ ψp ∧
        ∀ α : Fin 4, (∑ β : Fin 4, ξ β * stressEnergy4 ψm α β) =
          (∑ β : Fin 4, ξ β * stressEnergy4 ψp α β)) := by rfl

/-- 3+1D Lax shock `(ψ_-, ψ_+)` with covariant normal `ξ` obtained via an orthochronous Lorentz
transformation `Λ` and normal scaling `c > 0` from a standing 1+1D Lax shock `(φ_-, φ_+)`. -/
def IsLaxShock4 (ξ ψm ψp : Fin 4 → ℝ) : Prop :=
  ∃ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (φm φp : ℝ × ℝ),
    IsOrthochronousLorentz4 Λ ∧ 0 < c ∧
      (∀ β : Fin 4, ξ β = c * g4 β * Λ β 1) ∧
      ψm = Λ *ᵥ ![φm.1, φm.2, 0, 0] ∧
      ψp = Λ *ᵥ ![φp.1, φp.2, 0, 0] ∧
      IsRightMovingLaxShock2 φm φp

theorem isLaxShock4_def (ξ ψm ψp : Fin 4 → ℝ) :
    IsLaxShock4 ξ ψm ψp =
      (∃ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (φm φp : ℝ × ℝ),
        IsOrthochronousLorentz4 Λ ∧ 0 < c ∧
          (∀ β : Fin 4, ξ β = c * g4 β * Λ β 1) ∧
          ψm = Λ *ᵥ ![φm.1, φm.2, 0, 0] ∧
          ψp = Λ *ᵥ ![φp.1, φp.2, 0, 0] ∧
          IsRightMovingLaxShock2 φm φp) := by rfl

/-- Lorentz-invariant shock amplitude `⟨u_- - u_+, u_- - u_+⟩_M ≥ 0`. -/
noncomputable def shockVelocityJumpSq (ψm ψp : Fin 4 → ℝ) : ℝ :=
  PseudoEuclidean.minkowskiInner (fourVel4 ψm - fourVel4 ψp) (fourVel4 ψm - fourVel4 ψp)

theorem shockVelocityJumpSq_def (ψm ψp : Fin 4 → ℝ) :
    shockVelocityJumpSq ψm ψp =
      PseudoEuclidean.minkowskiInner (fourVel4 ψm - fourVel4 ψp) (fourVel4 ψm - fourVel4 ψp) := by
  rfl

/-- 3+1D `C¹` dissipation profile `ψhat : ℝ → Fin 4 → ℝ` solving `(1.12)` and `(1.13)`. -/
def IsDissipationProfile4 (η μ ν : ℝ) (ξ ψm ψp : Fin 4 → ℝ) (ψhat : ℝ → Fin 4 → ℝ) : Prop :=
  ContDiff ℝ 1 ψhat ∧
    (∀ s : ℝ, ψhat s ∈ stateCone4) ∧
    (∀ s : ℝ, ∀ α : Fin 4,
      (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ * (g4 γ * deriv (fun t ↦ ψhat t γ) s)) =
      (∑ β : Fin 4, ξ β * stressEnergy4 (ψhat s) α β) -
        (∑ β : Fin 4, ξ β * stressEnergy4 ψm α β)) ∧
    Tendsto ψhat atBot (𝓝 ψm) ∧
    Tendsto ψhat atTop (𝓝 ψp)

theorem isDissipationProfile4_def (η μ ν : ℝ) (ξ ψm ψp : Fin 4 → ℝ) (ψhat : ℝ → Fin 4 → ℝ) :
    IsDissipationProfile4 η μ ν ξ ψm ψp ψhat =
      (ContDiff ℝ 1 ψhat ∧
        (∀ s : ℝ, ψhat s ∈ stateCone4) ∧
        (∀ s : ℝ, ∀ α : Fin 4,
          (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ * (g4 γ * deriv (fun t ↦ ψhat t γ) s)) =
          (∑ β : Fin 4, ξ β * stressEnergy4 (ψhat s) α β) -
            (∑ β : Fin 4, ξ β * stressEnergy4 ψm α β)) ∧
        Tendsto ψhat atBot (𝓝 ψm) ∧
        Tendsto ψhat atTop (𝓝 ψp)) := by rfl

private lemma smul_mem_futureCone {a : ℝ} (ha : 0 < a) {ψ : ℝ × ℝ}
    (hψ : ψ ∈ TauCeti.futureCone ℝ) : a • ψ ∈ TauCeti.futureCone ℝ := by
  rw [TauCeti.mem_futureCone] at hψ ⊢
  change ‖a * ψ.2‖ < a * ψ.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  exact mul_lt_mul_of_pos_left hψ (by simpa [Real.norm_eq_abs] using ha)

theorem theta2_smul {a : ℝ} (ha : 0 < a) (ψ : ℝ × ℝ) :
    theta2 (a • ψ) = a⁻¹ * theta2 ψ := by
  rw [theta2_def, theta2_def, TauCeti.minkowskiNormSq_smul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_inv]

theorem velUV_smul {a : ℝ} (ha : 0 < a) (ψ : ℝ × ℝ) :
    velUV (a • ψ) = velUV ψ := by
  ext <;> simp only [velUV_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, theta2_smul ha] <;>
    field_simp [ha.ne']

theorem B2_smul (η μ ν : ℝ) {a : ℝ} (ha : 0 < a) (ψ : ℝ × ℝ) :
    B2 η μ ν (a • ψ) = B2 η μ ν ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, B2_00, B2_01, B2_10, B2_11, velUV_smul ha]

theorem stressFlux2_smul {a : ℝ} (ha : 0 < a) (ψ : ℝ × ℝ) :
    stressFlux2 (a • ψ) = (a⁻¹ ^ 4) • stressFlux2 ψ := by
  ext <;> simp only [stressFlux2_fst, stressFlux2_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, theta2_smul ha, velUV_smul ha] <;> ring

theorem F2_smul {a : ℝ} (ha : 0 < a) (ψ : ℝ × ℝ) (q0 q1 : ℝ) :
    F2 (a • ψ) (a⁻¹ ^ 4 * q0) (a⁻¹ ^ 4 * q1) = (a⁻¹ ^ 4) • F2 ψ q0 q1 := by
  ext <;> simp only [F2_fst, F2_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    stressFlux2_smul ha] <;> ring

/-- Homothety invariance `(ψ, q) ↦ (a ψ, a⁻⁴ q)` (`a > 0`) for 1+1D dissipation profiles
(correcting L359's `a⁻² q` exponent typo). -/
theorem isDissipationProfile2_smul {η μ ν a : ℝ} (ha : 0 < a) {ψm ψp : ℝ × ℝ}
    {ψhat : ℝ → ℝ × ℝ} (hprof : IsDissipationProfile2 η μ ν ψm ψp ψhat) :
    IsDissipationProfile2 η μ ν (a • ψm) (a • ψp)
      (fun s ↦ a • ψhat (a ^ (-5 : ℝ) * s)) := by
  rcases hprof with ⟨hcd, hcone, hode, hbot, htop⟩
  let c : ℝ := a ^ (-5 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  have hc_eq : a * c = a⁻¹ ^ 4 := by
    dsimp [c]
    calc a * a ^ (-5 : ℝ) = a ^ (1 : ℝ) * a ^ (-5 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((1 : ℝ) + (-5 : ℝ)) := (Real.rpow_add ha _ _).symm
      _ = a ^ (-((4 : ℕ) : ℝ)) := by norm_num
      _ = a⁻¹ ^ 4 := by rw [Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  have hcd_out : ContDiff ℝ 1 (fun s : ℝ ↦ a • ψhat (c * s)) :=
    (hcd.comp (contDiff_const.mul contDiff_id)).const_smul a
  refine ⟨hcd_out, fun s ↦ smul_mem_futureCone ha (hcone (c * s)), fun s ↦ ?_, ?_, ?_⟩
  · have hd1 : deriv (fun t ↦ (a • ψhat (c * t)).1) s =
        a⁻¹ ^ 4 * deriv (fun t ↦ (ψhat t).1) (c * s) := by
      have hfst : HasDerivAt (fun t ↦ (ψhat t).1)
          (deriv (fun t ↦ (ψhat t).1) (c * s)) (c * s) :=
        (((contDiff_fst.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hlin : HasDerivAt (fun t ↦ c * t) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      have hcomp := (hfst.comp s hlin).const_mul a
      have hderiv : deriv (fun t ↦ a * (ψhat (c * t)).1) s =
          a * (deriv (fun t ↦ (ψhat t).1) (c * s) * c) := hcomp.deriv
      calc deriv (fun t ↦ (a • ψhat (c * t)).1) s
          = deriv (fun t ↦ a * (ψhat (c * t)).1) s := rfl
        _ = (a * c) * deriv (fun t ↦ (ψhat t).1) (c * s) := by rw [hderiv]; ring
        _ = a⁻¹ ^ 4 * deriv (fun t ↦ (ψhat t).1) (c * s) := by rw [hc_eq]
    have hd2 : deriv (fun t ↦ (a • ψhat (c * t)).2) s =
        a⁻¹ ^ 4 * deriv (fun t ↦ (ψhat t).2) (c * s) := by
      have hsnd : HasDerivAt (fun t ↦ (ψhat t).2)
          (deriv (fun t ↦ (ψhat t).2) (c * s)) (c * s) :=
        (((contDiff_snd.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hlin : HasDerivAt (fun t ↦ c * t) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      have hcomp := (hsnd.comp s hlin).const_mul a
      have hderiv : deriv (fun t ↦ a * (ψhat (c * t)).2) s =
          a * (deriv (fun t ↦ (ψhat t).2) (c * s) * c) := hcomp.deriv
      calc deriv (fun t ↦ (a • ψhat (c * t)).2) s
          = deriv (fun t ↦ a * (ψhat (c * t)).2) s := rfl
        _ = (a * c) * deriv (fun t ↦ (ψhat t).2) (c * s) := by rw [hderiv]; ring
        _ = a⁻¹ ^ 4 * deriv (fun t ↦ (ψhat t).2) (c * s) := by rw [hc_eq]
    have hvec : ![deriv (fun t ↦ (a • ψhat (c * t)).1) s,
          deriv (fun t ↦ (a • ψhat (c * t)).2) s] =
        a⁻¹ ^ 4 • ![deriv (fun t ↦ (ψhat t).1) (c * s),
          deriv (fun t ↦ (ψhat t).2) (c * s)] := by
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hd1, hd2]
    have hode_s := hode (c * s)
    change B2 η μ ν (a • ψhat (c * s)) *ᵥ
        ![deriv (fun t ↦ (a • ψhat (c * t)).1) s,
          deriv (fun t ↦ (a • ψhat (c * t)).2) s] =
      ![(F2 (a • ψhat (c * s)) (stressFlux2 (a • ψm)).1 (stressFlux2 (a • ψm)).2).1,
        (F2 (a • ψhat (c * s)) (stressFlux2 (a • ψm)).1 (stressFlux2 (a • ψm)).2).2]
    rw [B2_smul η μ ν ha, hvec, Matrix.mulVec_smul, hode_s]
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, F2_fst, F2_snd, stressFlux2_smul ha,
        Prod.smul_fst, Prod.smul_snd] <;> ring
  · have hscale : Tendsto (fun s : ℝ ↦ c * s) atBot atBot :=
      Tendsto.const_mul_atBot hc_pos tendsto_id
    exact (tendsto_const_nhds.smul hbot).comp hscale
  · have hscale : Tendsto (fun s : ℝ ↦ c * s) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_id
    exact (tendsto_const_nhds.smul htop).comp hscale

end ShocksAndProfiles

end Papers.arxiv_2103_16661
