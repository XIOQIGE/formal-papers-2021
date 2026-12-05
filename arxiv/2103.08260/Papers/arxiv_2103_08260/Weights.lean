module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Domains and Interior-Degenerate Weight Functions

This module formalizes the one-dimensional domain setup and weight-function hypotheses from
Section 1 of Peter I. Kogut, Olha P. Kupenko, and Günter Leugering, *"On Boundary Exact
Controllability of One-Dimensional Wave Equations with Weak and Strong Interior Degeneration"*
(`arXiv:2103.08260`, `main.tex`).

## Main declarations

* `Papers.«arxiv-2103.08260».SpatialDomain`: interval endpoints `0 ≤ c < 1 < d ≤ 2` and associated
  subdomains `Ω`, `Ω₀ = Ω \ {1}`, `Ω₁ = [c, 1)`, `Ω₂ = (1, d]`, and `Ω̄ = [c, d]`.
* `Papers.«arxiv-2103.08260».DegenerateWeight`: interior-degenerate weight function `a : ℝ → ℝ`
  satisfying hypotheses `(i)`–`(iii)` and `(0.0a)`–`(0.0b)`.
* `Papers.«arxiv-2103.08260».DegenerateWeight.mu1`, `mu2`, `kappa1`, `kappa2`: degeneracy orders and
  global ratio constants.
* `Papers.«arxiv-2103.08260».DegenerateWeight.ge_boundary_left_rpow`,
  `ge_boundary_right_rpow`, `ge_star_left_rpow`, `ge_star_right_rpow`: polynomial lower bounds
  (`Prop 1.0`, `(1.0.1b)`–`(1.0.1e)`).
* `Papers.«arxiv-2103.08260».DegenerateWeight.mu1_pos`, `mu1_le_two`, `mu2_pos`, `mu2_le_two`:
  sharp degeneracy-order bounds `0 < μ_{i,a} ≤ 2` (`Prop 1.0a`, sharpened).

## Source correspondence

* `main.tex`:
  * Section 1 domain and weight assumptions `(i)`–`(iii)`, `(0.0a)`–`(0.0b)`, `(1.1a)`–`(1.1b)`.
  * Proposition `\label{Prop 1.0}` (`(1.0.1b)`–`(1.0.1e)`).
  * Proposition `\label{Prop 1.0a}` (`(1.0.4a)`).

## Formalization notes

* `Prop 1.0a` (`(1.0.4a)`, lines 218–291 of `main.tex`) claims `0 < μ_{1,a} < 2` and
  `0 < μ_{2,a} < 2` for every weight satisfying `(i)`–`(iii)` and `(0.0a)`–`(0.0b)`. The
  sharp general bound proved here is `0 < μ_{i,a} ≤ 2`; the counterexample achieving
  `μ_{1,a} = μ_{2,a} = 2` is constructed in `WeightExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Domain data -/

/-- Spatial interval endpoints `0 ≤ c < 1 < d ≤ 2` with interior degeneration point `x₀ = 1`. -/
@[ext]
structure SpatialDomain where
  /-- Left boundary endpoint `c` with `0 ≤ c < 1`. -/
  c : ℝ
  /-- Right boundary endpoint `d` with `1 < d ≤ 2`. -/
  d : ℝ
  /-- Nonnegativity of `c`. -/
  hc_nonneg : 0 ≤ c
  /-- Strict left separation from the degeneration point `1`. -/
  hc_lt_one : c < 1
  /-- Strict right separation from the degeneration point `1`. -/
  one_lt_hd : 1 < d
  /-- Upper bound `d ≤ 2`. -/
  hd_le_two : d ≤ 2

namespace SpatialDomain

variable (D : SpatialDomain)

/-- Open domain `Ω = (c, d)`. -/
@[expose] def omega : Set ℝ := Ioo D.c D.d

/-- Closed domain `Ω̄ = [c, d]`. -/
@[expose] def omegaClosure : Set ℝ := Icc D.c D.d

/-- Punctured open domain `Ω₀ = (c, d) \ {1}`. -/
@[expose] def omega0 : Set ℝ := Ioo D.c D.d \ {1}

/-- Left half-open subinterval `Ω₁ = [c, 1)`. -/
@[expose] def omega1 : Set ℝ := Ico D.c 1

/-- Right half-open subinterval `Ω₂ = (1, d]`. -/
@[expose] def omega2 : Set ℝ := Ioc 1 D.d

/-- Open set carrier `Ω = (c, d)` as `TopologicalSpace.Opens ℝ`. -/
@[expose] def omegaOpens : Opens ℝ := ⟨D.omega, isOpen_Ioo⟩

/-- Punctured open set carrier `Ω₀ = (c, d) \ {1}` as `TopologicalSpace.Opens ℝ`. -/
@[expose] def omega0Opens : Opens ℝ := ⟨D.omega0, isOpen_Ioo.sdiff isClosed_singleton⟩

lemma omega_def : D.omega = Ioo D.c D.d := rfl

lemma omegaClosure_def : D.omegaClosure = Icc D.c D.d := rfl

lemma omega0_def : D.omega0 = Ioo D.c D.d \ {1} := rfl

lemma omega1_def : D.omega1 = Ico D.c 1 := rfl

lemma omega2_def : D.omega2 = Ioc 1 D.d := rfl

@[simp]
lemma omegaOpens_coe : (D.omegaOpens : Set ℝ) = D.omega := rfl

@[simp]
lemma omega0Opens_coe : (D.omega0Opens : Set ℝ) = D.omega0 := rfl

lemma c_lt_d : D.c < D.d := D.hc_lt_one.trans D.one_lt_hd

lemma c_le_d : D.c ≤ D.d := D.c_lt_d.le

lemma one_mem_omega : (1 : ℝ) ∈ D.omega := ⟨D.hc_lt_one, D.one_lt_hd⟩

lemma one_mem_omegaClosure : (1 : ℝ) ∈ D.omegaClosure :=
  Ioo_subset_Icc_self D.one_mem_omega

lemma omega0_subset_omega : D.omega0 ⊆ D.omega := sdiff_subset

lemma omega0Opens_le_omegaOpens : D.omega0Opens ≤ D.omegaOpens := sdiff_subset

lemma omega1_subset_omegaClosure : D.omega1 ⊆ D.omegaClosure :=
  fun _ hx ↦ ⟨hx.1, hx.2.le.trans D.one_lt_hd.le⟩

lemma omega2_subset_omegaClosure : D.omega2 ⊆ D.omegaClosure :=
  fun _ hx ↦ ⟨D.hc_lt_one.le.trans hx.1.le, hx.2⟩

/-- Symmetric interval domain `(0, 2)` used in concrete examples. -/
@[expose] def unitSymm : SpatialDomain where
  c := 0
  d := 2
  hc_nonneg := le_rfl
  hc_lt_one := zero_lt_one
  one_lt_hd := one_lt_two
  hd_le_two := le_rfl

@[simp] lemma unitSymm_c : unitSymm.c = 0 := rfl
@[simp] lemma unitSymm_d : unitSymm.d = 2 := rfl

end SpatialDomain

/-! ### Weight ratios and DegenerateWeight structure -/

/-- Derivative of `a` within the closed domain `Ω̄ = [c, d]`, agreeing with `deriv a` on `(c, 1)`
and `(1, d)` while remaining independent of values outside `[c, d]`. -/
@[expose] def weightDeriv (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin a D.omegaClosure x

/-- Left local degeneracy ratio `(1 - x) |a'(x)| / a(x)` on `[c, 1)`. -/
@[expose] def leftWeightRatio (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * |weightDeriv D a x| / a x

/-- Right local degeneracy ratio `(x - 1) |a'(x)| / a(x)` on `(1, d]`. -/
@[expose] def rightWeightRatio (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - 1) * |weightDeriv D a x| / a x

lemma weightDeriv_def (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) :
    weightDeriv D a x = derivWithin a D.omegaClosure x := rfl

lemma leftWeightRatio_def (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) :
    leftWeightRatio D a x = (1 - x) * |weightDeriv D a x| / a x := rfl

lemma rightWeightRatio_def (D : SpatialDomain) (a : ℝ → ℝ) (x : ℝ) :
    rightWeightRatio D a x = (x - 1) * |weightDeriv D a x| / a x := rfl

/-- Interior-degenerate weight function `a : ℝ → ℝ` on `D.omegaClosure = [c, d]` satisfying
hypotheses `(i)`–`(iii)` and `(0.0a)`–`(0.0b)` of `arXiv:2103.08260`. -/
structure DegenerateWeight (D : SpatialDomain) where
  /-- Weight function `a : ℝ → ℝ`. -/
  a : ℝ → ℝ
  /-- Left monotonicity threshold `x₁* ∈ [c, 1)`. -/
  x1Star : ℝ
  /-- Right monotonicity threshold `x₂* ∈ (1, d]`. -/
  x2Star : ℝ
  /-- Bounds `c ≤ x₁* < 1`. -/
  hx1Star : D.c ≤ x1Star ∧ x1Star < 1
  /-- Bounds `1 < x₂* ≤ d`. -/
  hx2Star : 1 < x2Star ∧ x2Star ≤ D.d
  /-- Degeneration `a(1) = 0`. -/
  a_one : a 1 = 0
  /-- Strict positivity away from `x = 1` on `[c, d]`. -/
  a_pos : ∀ x ∈ D.omegaClosure, x ≠ 1 → 0 < a x
  /-- Monotonicity: decreasing on `[x₁*, 1]`. -/
  a_antitone : AntitoneOn a (Icc x1Star 1)
  /-- Monotonicity: increasing on `[1, x₂*]`. -/
  a_monotone : MonotoneOn a (Icc 1 x2Star)
  /-- Continuity on `[c, d]`. -/
  a_continuousOn : ContinuousOn a D.omegaClosure
  /-- `C¹` regularity on `[c, 1)`. -/
  a_contDiff_left : ContDiffOn ℝ 1 a D.omega1
  /-- `C¹` regularity on `(1, d]`. -/
  a_contDiff_right : ContDiffOn ℝ 1 a D.omega2
  /-- Left `(0.0a)`: positive limit as `x ↗ 1` equal to the supremum on `[x₁*, 1)`. -/
  leftRatio_bdd : BddAbove (leftWeightRatio D a '' Ico x1Star 1)
  /-- Left `(0.0a)`: convergence of `(1 - x) |a'(x)| / a(x)` to its positive supremum as
  `x ↗ 1`. -/
  leftRatio_tendsto :
    Tendsto (leftWeightRatio D a) (𝓝[<] 1) (𝓝 (sSup (leftWeightRatio D a '' Ico x1Star 1)))
  /-- Left `(0.0a)`: strict positivity of the left limit/supremum. -/
  leftRatio_pos : 0 < sSup (leftWeightRatio D a '' Ico x1Star 1)
  /-- Right `(0.0b)`: boundedness of the right ratio on `(1, x₂*]`. -/
  rightRatio_bdd : BddAbove (rightWeightRatio D a '' Ioc 1 x2Star)
  /-- Right `(0.0b)`: convergence of `(x - 1) |a'(x)| / a(x)` to its positive supremum as
  `x ↘ 1`. -/
  rightRatio_tendsto :
    Tendsto (rightWeightRatio D a) (𝓝[>] 1) (𝓝 (sSup (rightWeightRatio D a '' Ioc 1 x2Star)))
  /-- Right `(0.0b)`: strict positivity of the right limit/supremum. -/
  rightRatio_pos : 0 < sSup (rightWeightRatio D a '' Ioc 1 x2Star)
  /-- Hypothesis `(iii)` part 1: `(√a)_x ∉ L^∞(Ω)`. -/
  sqrt_deriv_not_memLp_top :
    ¬ MemLp (fun x ↦ deriv (fun y ↦ Real.sqrt (a y)) x) ⊤ (volume.restrict D.omega)
  /-- Hypothesis `(iii)` part 2: `(√a)_x ≠ 0` a.e. on `Ω` (ruling out totalized `0⁻¹ = 0`). -/
  sqrt_deriv_ae_ne_zero :
    ∀ᵐ x ∂volume.restrict D.omega, deriv (fun y ↦ Real.sqrt (a y)) x ≠ 0
  /-- Hypothesis `(iii)` part 3: `(√a)_x⁻¹ ∈ L^∞(Ω)`. -/
  sqrt_deriv_inv_memLp_top :
    MemLp (fun x ↦ (deriv (fun y ↦ Real.sqrt (a y)) x)⁻¹) ⊤ (volume.restrict D.omega)

namespace DegenerateWeight

variable {D : SpatialDomain} (W : DegenerateWeight D)

/-- Left local degeneracy order `μ_{1,a}` from `(1.1a)`. -/
@[expose] def mu1 : ℝ := sSup (leftWeightRatio D W.a '' Ico W.x1Star 1)

/-- Right local degeneracy order `μ_{2,a}` from `(1.1a)`. -/
@[expose] def mu2 : ℝ := sSup (rightWeightRatio D W.a '' Ioc 1 W.x2Star)

lemma mu1_def : W.mu1 = sSup (leftWeightRatio D W.a '' Ico W.x1Star 1) := rfl

lemma mu2_def : W.mu2 = sSup (rightWeightRatio D W.a '' Ioc 1 W.x2Star) := rfl

lemma mu1_pos : 0 < W.mu1 := W.leftRatio_pos

lemma mu2_pos : 0 < W.mu2 := W.rightRatio_pos

lemma weightDeriv_eq_deriv_left {x : ℝ} (hx : x ∈ Ioo D.c 1) :
    weightDeriv D W.a x = deriv W.a x := by
  have hmem : D.omegaClosure ∈ 𝓝 x := by
    rw [SpatialDomain.omegaClosure_def]
    exact Icc_mem_nhds (D.hc_lt_one.trans D.one_lt_hd |> fun _ ↦ hx.1)
      (hx.2.trans D.one_lt_hd)
  exact derivWithin_of_mem_nhds hmem

lemma weightDeriv_eq_deriv_right {x : ℝ} (hx : x ∈ Ioo 1 D.d) :
    weightDeriv D W.a x = deriv W.a x := by
  have hmem : D.omegaClosure ∈ 𝓝 x := by
    rw [SpatialDomain.omegaClosure_def]
    exact Icc_mem_nhds (D.hc_lt_one.trans hx.1) hx.2
  exact derivWithin_of_mem_nhds hmem

lemma differentiableWithinAt_left {x : ℝ} (hx : x ∈ D.omega1) :
    DifferentiableWithinAt ℝ W.a D.omega1 x :=
  (W.a_contDiff_left x hx).differentiableWithinAt one_ne_zero

lemma differentiableWithinAt_right {x : ℝ} (hx : x ∈ D.omega2) :
    DifferentiableWithinAt ℝ W.a D.omega2 x :=
  (W.a_contDiff_right x hx).differentiableWithinAt one_ne_zero

lemma differentiableAt_left {x : ℝ} (hx : x ∈ Ioo D.c 1) :
    DifferentiableAt ℝ W.a x := by
  have hmem : D.omega1 ∈ 𝓝 x := by
    rw [SpatialDomain.omega1_def]
    exact Ico_mem_nhds hx.1 hx.2
  exact (W.differentiableWithinAt_left ⟨hx.1.le, hx.2⟩).differentiableAt hmem

lemma differentiableAt_right {x : ℝ} (hx : x ∈ Ioo 1 D.d) :
    DifferentiableAt ℝ W.a x := by
  have hmem : D.omega2 ∈ 𝓝 x := by
    rw [SpatialDomain.omega2_def]
    exact Ioc_mem_nhds hx.1 hx.2
  exact (W.differentiableWithinAt_right ⟨hx.1, hx.2.le⟩).differentiableAt hmem

lemma hasDerivWithinAt_left {x : ℝ} (hx : x ∈ D.omega1) :
    HasDerivWithinAt W.a (weightDeriv D W.a x) D.omega1 x := by
  have hset : D.omega1 =ᶠ[𝓝 x] D.omegaClosure := by
    have hlt : ∀ᶠ y in 𝓝 x, y < 1 := (continuous_id.tendsto x).eventually (gt_mem_nhds hx.2)
    filter_upwards [hlt] with y hy
    rw [SpatialDomain.omega1_def, SpatialDomain.omegaClosure_def]
    exact ⟨fun h ↦ ⟨h.1, h.2.le.trans D.one_lt_hd.le⟩, fun h ↦ ⟨h.1, hy⟩⟩
  rw [weightDeriv_def, ← derivWithin_congr_set hset]
  exact (W.differentiableWithinAt_left hx).hasDerivWithinAt

lemma hasDerivWithinAt_right {x : ℝ} (hx : x ∈ D.omega2) :
    HasDerivWithinAt W.a (weightDeriv D W.a x) D.omega2 x := by
  have hset : D.omega2 =ᶠ[𝓝 x] D.omegaClosure := by
    have hgt : ∀ᶠ y in 𝓝 x, 1 < y := (continuous_id.tendsto x).eventually (lt_mem_nhds hx.1)
    filter_upwards [hgt] with y hy
    rw [SpatialDomain.omega2_def, SpatialDomain.omegaClosure_def]
    exact ⟨fun h ↦ ⟨D.hc_lt_one.le.trans h.1.le, h.2⟩, fun h ↦ ⟨hy, h.2⟩⟩
  rw [weightDeriv_def, ← derivWithin_congr_set hset]
  exact (W.differentiableWithinAt_right hx).hasDerivWithinAt

lemma hasDerivAt_left {x : ℝ} (hx : x ∈ Ioo D.c 1) :
    HasDerivAt W.a (deriv W.a x) x :=
  (W.differentiableAt_left hx).hasDerivAt

lemma hasDerivAt_right {x : ℝ} (hx : x ∈ Ioo 1 D.d) :
    HasDerivAt W.a (deriv W.a x) x :=
  (W.differentiableAt_right hx).hasDerivAt

lemma continuousOn_weightDeriv_left : ContinuousOn (weightDeriv D W.a) D.omega1 := by
  have hu : UniqueDiffOn ℝ D.omega1 := uniqueDiffOn_Ico D.c 1
  have hc := W.a_contDiff_left.continuousOn_derivWithin hu le_rfl
  refine hc.congr fun x hx ↦ ?_
  exact (W.hasDerivWithinAt_left hx).derivWithin (hu x hx) |>.symm

lemma continuousOn_weightDeriv_right : ContinuousOn (weightDeriv D W.a) D.omega2 := by
  have hu : UniqueDiffOn ℝ D.omega2 := uniqueDiffOn_Ioc 1 D.d
  have hc := W.a_contDiff_right.continuousOn_derivWithin hu le_rfl
  refine hc.congr fun x hx ↦ ?_
  exact (W.hasDerivWithinAt_right hx).derivWithin (hu x hx) |>.symm

lemma continuousOn_leftWeightRatio : ContinuousOn (leftWeightRatio D W.a) D.omega1 := by
  refine ((continuousOn_const.sub continuousOn_id).mul
    W.continuousOn_weightDeriv_left.abs).div
    (W.a_continuousOn.mono D.omega1_subset_omegaClosure) fun x hx ↦ ?_
  exact (W.a_pos x (D.omega1_subset_omegaClosure hx) hx.2.ne).ne'

lemma continuousOn_rightWeightRatio : ContinuousOn (rightWeightRatio D W.a) D.omega2 := by
  refine ((continuousOn_id.sub continuousOn_const).mul
    W.continuousOn_weightDeriv_right.abs).div
    (W.a_continuousOn.mono D.omega2_subset_omegaClosure) fun x hx ↦ ?_
  exact (W.a_pos x (D.omega2_subset_omegaClosure hx) hx.1.ne').ne'

lemma leftWeightRatio_bddAbove_omega1 :
    BddAbove (leftWeightRatio D W.a '' D.omega1) := by
  have hcpct : IsCompact (Icc D.c W.x1Star) := isCompact_Icc
  have hsub : Icc D.c W.x1Star ⊆ D.omega1 :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_lt W.hx1Star.2⟩
  have h1 : BddAbove (leftWeightRatio D W.a '' Icc D.c W.x1Star) :=
    (hcpct.image_of_continuousOn (W.continuousOn_leftWeightRatio.mono hsub)).bddAbove
  have hunion : D.omega1 ⊆ Icc D.c W.x1Star ∪ Ico W.x1Star 1 := fun x hx ↦ by
    rcases le_total x W.x1Star with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩
  refine (h1.union W.leftRatio_bdd).mono ?_
  rintro y ⟨x, hx, rfl⟩
  rcases hunion hx with hx' | hx'
  · exact Or.inl ⟨x, hx', rfl⟩
  · exact Or.inr ⟨x, hx', rfl⟩

lemma rightWeightRatio_bddAbove_omega2 :
    BddAbove (rightWeightRatio D W.a '' D.omega2) := by
  have hcpct : IsCompact (Icc W.x2Star D.d) := isCompact_Icc
  have hsub : Icc W.x2Star D.d ⊆ D.omega2 :=
    fun _ hx ↦ ⟨W.hx2Star.1.trans_le hx.1, hx.2⟩
  have h1 : BddAbove (rightWeightRatio D W.a '' Icc W.x2Star D.d) :=
    (hcpct.image_of_continuousOn (W.continuousOn_rightWeightRatio.mono hsub)).bddAbove
  have hunion : D.omega2 ⊆ Ioc 1 W.x2Star ∪ Icc W.x2Star D.d := fun x hx ↦ by
    rcases le_total x W.x2Star with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩
  refine (W.rightRatio_bdd.union h1).mono ?_
  rintro y ⟨x, hx, rfl⟩
  rcases hunion hx with hx' | hx'
  · exact Or.inl ⟨x, hx', rfl⟩
  · exact Or.inr ⟨x, hx', rfl⟩

/-- Left global ratio multiplier `κ_{1,a} ≥ 1` satisfying `sup_{Ω₁} = κ_{1,a} μ_{1,a}`
from `(1.1b)`. -/
@[expose] def kappa1 : ℝ := sSup (leftWeightRatio D W.a '' D.omega1) / W.mu1

/-- Right global ratio multiplier `κ_{2,a} ≥ 1` satisfying `sup_{Ω₂} = κ_{2,a} μ_{2,a}`
from `(1.1b)`. -/
@[expose] def kappa2 : ℝ := sSup (rightWeightRatio D W.a '' D.omega2) / W.mu2

lemma kappa1_def : W.kappa1 = sSup (leftWeightRatio D W.a '' D.omega1) / W.mu1 := rfl

lemma kappa2_def : W.kappa2 = sSup (rightWeightRatio D W.a '' D.omega2) / W.mu2 := rfl

lemma one_le_kappa1 : 1 ≤ W.kappa1 := by
  rw [kappa1_def, le_div_iff₀ W.mu1_pos, one_mul]
  exact csSup_le_csSup W.leftWeightRatio_bddAbove_omega1
    (image_nonempty.mpr ⟨W.x1Star, le_rfl, W.hx1Star.2⟩)
    (image_mono (Ico_subset_Ico_left W.hx1Star.1))

lemma one_le_kappa2 : 1 ≤ W.kappa2 := by
  rw [kappa2_def, le_div_iff₀ W.mu2_pos, one_mul]
  exact csSup_le_csSup W.rightWeightRatio_bddAbove_omega2
    (image_nonempty.mpr ⟨W.x2Star, W.hx2Star.1, le_rfl⟩)
    (image_mono (Ioc_subset_Ioc_right W.hx2Star.2))

lemma sSup_leftWeightRatio_omega1 :
    sSup (leftWeightRatio D W.a '' D.omega1) = W.kappa1 * W.mu1 := by
  rw [kappa1_def, div_mul_cancel₀ _ W.mu1_pos.ne']

lemma sSup_rightWeightRatio_omega2 :
    sSup (rightWeightRatio D W.a '' D.omega2) = W.kappa2 * W.mu2 := by
  rw [kappa2_def, div_mul_cancel₀ _ W.mu2_pos.ne']

lemma leftWeightRatio_le_mu1 {x : ℝ} (hx : x ∈ Ico W.x1Star 1) :
    leftWeightRatio D W.a x ≤ W.mu1 :=
  le_csSup W.leftRatio_bdd ⟨x, hx, rfl⟩

lemma rightWeightRatio_le_mu2 {x : ℝ} (hx : x ∈ Ioc 1 W.x2Star) :
    rightWeightRatio D W.a x ≤ W.mu2 :=
  le_csSup W.rightRatio_bdd ⟨x, hx, rfl⟩

lemma leftWeightRatio_le_kappa1_mul_mu1 {x : ℝ} (hx : x ∈ D.omega1) :
    leftWeightRatio D W.a x ≤ W.kappa1 * W.mu1 := by
  rw [← W.sSup_leftWeightRatio_omega1]
  exact le_csSup W.leftWeightRatio_bddAbove_omega1 ⟨x, hx, rfl⟩

lemma rightWeightRatio_le_kappa2_mul_mu2 {x : ℝ} (hx : x ∈ D.omega2) :
    rightWeightRatio D W.a x ≤ W.kappa2 * W.mu2 := by
  rw [← W.sSup_rightWeightRatio_omega2]
  exact le_csSup W.rightWeightRatio_bddAbove_omega2 ⟨x, hx, rfl⟩

/-! ### Proposition 1.0: polynomial lower bounds (`(1.0.1b)`–`(1.0.1e)`) -/

private lemma hasDerivAt_one_sub_rpow {s p : ℝ} (hs : 0 < 1 - s) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - s) ^ (p - 1)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
  have hp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).comp s hlin
  refine hp.congr_deriv ?_
  ring

private lemma hasDerivAt_sub_one_rpow {s p : ℝ} (hs : 0 < s - 1) :
    HasDerivAt (fun t : ℝ ↦ (t - 1) ^ p) (p * (s - 1) ^ (p - 1)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).comp s hlin
  refine hp.congr_deriv ?_
  ring

/-- Monotone scaling helper on `[x₀, x₁] ⊆ [c, 1)` for `(1 - s) |a'(s)| / a(s) ≤ M`. -/
private lemma ge_rpow_of_left_ratio_le {x₀ M : ℝ} (hx₀ : D.c ≤ x₀) (hx₀1 : x₀ < 1) (hMpos : 0 < M)
    (hM : ∀ s ∈ Ico x₀ 1, leftWeightRatio D W.a s ≤ M) {x : ℝ} (hx : x ∈ Icc x₀ 1) :
    W.a x₀ * ((1 - x) / (1 - x₀)) ^ M ≤ W.a x := by
  have hx0_pos : 0 < 1 - x₀ := sub_pos.2 hx₀1
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [sub_self, zero_div, Real.zero_rpow hMpos.ne', mul_zero, W.a_one]
  · let g : ℝ → ℝ := fun s ↦ W.a s * (1 - s) ^ (-M)
    have hsub : Icc x₀ x ⊆ D.omegaClosure := fun s hs ↦
      ⟨hx₀.trans hs.1, (hs.2.trans_lt hx1).le.trans D.one_lt_hd.le⟩
    have hg_cont : ContinuousOn g (Icc x₀ x) := by
      refine (W.a_continuousOn.mono hsub).mul ?_
      refine ContinuousOn.rpow (continuousOn_const.sub continuousOn_id) continuousOn_const ?_
      intro s hs
      exact Or.inl (sub_pos.2 (hs.2.trans_lt hx1)).ne'
    have hg_diff : DifferentiableOn ℝ g (interior (Icc x₀ x)) := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo D.c 1 := ⟨hx₀.trans_lt hs.1, hs.2.trans hx1⟩
      have hd : DifferentiableAt ℝ (fun t ↦ W.a t * (1 - t) ^ (-M)) s :=
        ((W.hasDerivAt_left hsI).mul
          (hasDerivAt_one_sub_rpow (p := -M) (sub_pos.2 hsI.2))).differentiableAt
      exact hd.differentiableWithinAt
    have hg_deriv_nn : ∀ s ∈ interior (Icc x₀ x), 0 ≤ deriv g s := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo D.c 1 := ⟨hx₀.trans_lt hs.1, hs.2.trans hx1⟩
      have h1s : 0 < 1 - s := sub_pos.2 hsI.2
      have hdg := ((W.hasDerivAt_left hsI).mul (hasDerivAt_one_sub_rpow (p := -M) h1s)).deriv
      change deriv g s = deriv W.a s * (1 - s) ^ (-M) + W.a s * (-(-M) * (1 - s) ^ (-M - 1)) at hdg
      have hpow : (1 - s) ^ (-M) = (1 - s) * (1 - s) ^ (-M - 1) := by
        rw [← Real.rpow_one_add' h1s.le (by linarith)]
        congr 1; ring
      have ha_pos : 0 < W.a s :=
        W.a_pos s ⟨hsI.1.le, hsI.2.le.trans D.one_lt_hd.le⟩ hsI.2.ne
      have hrat := hM s ⟨hs.1.le, hsI.2⟩
      rw [leftWeightRatio_def, W.weightDeriv_eq_deriv_left hsI, div_le_iff₀ ha_pos] at hrat
      have hmain : 0 ≤ (1 - s) * deriv W.a s + M * W.a s := by
        linarith [neg_abs_le (deriv W.a s),
          mul_le_mul_of_nonneg_left (neg_abs_le (deriv W.a s)) h1s.le]
      rw [hdg, hpow]
      have hfac : deriv W.a s * ((1 - s) * (1 - s) ^ (-M - 1)) +
          W.a s * (-(-M) * (1 - s) ^ (-M - 1)) =
          ((1 - s) * deriv W.a s + M * W.a s) * (1 - s) ^ (-M - 1) := by ring
      rw [hfac]
      exact mul_nonneg hmain (Real.rpow_nonneg h1s.le _)
    have hmono : MonotoneOn g (Icc x₀ x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc x₀ x) hg_cont hg_diff hg_deriv_nn
    have hle : g x₀ ≤ g x := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    have h1x : 0 < 1 - x := sub_pos.2 hx1
    have hpow_pos : 0 < (1 - x) ^ M := Real.rpow_pos_of_pos h1x M
    have hdiv : ((1 - x) / (1 - x₀)) ^ M = (1 - x) ^ M * (1 - x₀) ^ (-M) := by
      rw [Real.div_rpow h1x.le hx0_pos.le, div_eq_mul_inv, Real.rpow_neg hx0_pos.le]
    rw [hdiv]
    have hcalc : W.a x₀ * ((1 - x) ^ M * (1 - x₀) ^ (-M)) =
        (W.a x₀ * (1 - x₀) ^ (-M)) * (1 - x) ^ M := by ring
    rw [hcalc]
    have hx_eq : W.a x = g x * (1 - x) ^ M := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hx_eq]
    exact mul_le_mul_of_nonneg_right hle hpow_pos.le

/-- Antitone scaling helper on `(1, x₀] ⊆ (1, d]` for `(s - 1) |a'(s)| / a(s) ≤ M`. -/
private lemma ge_rpow_of_right_ratio_le {x₀ M : ℝ} (hx₀1 : 1 < x₀) (hx₀ : x₀ ≤ D.d)
    (hMpos : 0 < M) (hM : ∀ s ∈ Ioc 1 x₀, rightWeightRatio D W.a s ≤ M)
    {x : ℝ} (hx : x ∈ Icc 1 x₀) :
    W.a x₀ * ((x - 1) / (x₀ - 1)) ^ M ≤ W.a x := by
  have hx0_pos : 0 < x₀ - 1 := sub_pos.2 hx₀1
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [sub_self, zero_div, Real.zero_rpow hMpos.ne', mul_zero, W.a_one]
  · let g : ℝ → ℝ := fun s ↦ W.a s * (s - 1) ^ (-M)
    have hsub : Icc x x₀ ⊆ D.omegaClosure := fun s hs ↦
      ⟨D.hc_lt_one.le.trans (hx1.le.trans hs.1), hs.2.trans hx₀⟩
    have hg_cont : ContinuousOn g (Icc x x₀) := by
      refine (W.a_continuousOn.mono hsub).mul ?_
      refine ContinuousOn.rpow (continuousOn_id.sub continuousOn_const) continuousOn_const ?_
      intro s hs
      exact Or.inl (sub_pos.2 (hx1.trans_le hs.1)).ne'
    have hg_diff : DifferentiableOn ℝ g (interior (Icc x x₀)) := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo 1 D.d := ⟨hx1.trans hs.1, hs.2.trans_le hx₀⟩
      have hd : DifferentiableAt ℝ (fun t ↦ W.a t * (t - 1) ^ (-M)) s :=
        ((W.hasDerivAt_right hsI).mul
          (hasDerivAt_sub_one_rpow (p := -M) (sub_pos.2 hsI.1))).differentiableAt
      exact hd.differentiableWithinAt
    have hg_deriv_np : ∀ s ∈ interior (Icc x x₀), deriv g s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo 1 D.d := ⟨hx1.trans hs.1, hs.2.trans_le hx₀⟩
      have h1s : 0 < s - 1 := sub_pos.2 hsI.1
      have hdg := ((W.hasDerivAt_right hsI).mul (hasDerivAt_sub_one_rpow (p := -M) h1s)).deriv
      change deriv g s = deriv W.a s * (s - 1) ^ (-M) + W.a s * (-M * (s - 1) ^ (-M - 1)) at hdg
      have hpow : (s - 1) ^ (-M) = (s - 1) * (s - 1) ^ (-M - 1) := by
        rw [← Real.rpow_one_add' h1s.le (by linarith)]
        congr 1; ring
      have ha_pos : 0 < W.a s :=
        W.a_pos s ⟨D.hc_lt_one.le.trans hsI.1.le, hsI.2.le⟩ hsI.1.ne'
      have hrat := hM s ⟨hsI.1, hs.2.le⟩
      rw [rightWeightRatio_def, W.weightDeriv_eq_deriv_right hsI, div_le_iff₀ ha_pos] at hrat
      have hmain : (s - 1) * deriv W.a s - M * W.a s ≤ 0 := by
        linarith [le_abs_self (deriv W.a s),
          mul_le_mul_of_nonneg_left (le_abs_self (deriv W.a s)) h1s.le]
      rw [hdg, hpow]
      have hfac : deriv W.a s * ((s - 1) * (s - 1) ^ (-M - 1)) +
          W.a s * (-M * (s - 1) ^ (-M - 1)) =
          ((s - 1) * deriv W.a s - M * W.a s) * (s - 1) ^ (-M - 1) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg hmain (Real.rpow_nonneg h1s.le _)
    have hanti : AntitoneOn g (Icc x x₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc x x₀) hg_cont hg_diff hg_deriv_np
    have hle : g x₀ ≤ g x := hanti ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2
    have h1x : 0 < x - 1 := sub_pos.2 hx1
    have hpow_pos : 0 < (x - 1) ^ M := Real.rpow_pos_of_pos h1x M
    have hdiv : ((x - 1) / (x₀ - 1)) ^ M = (x - 1) ^ M * (x₀ - 1) ^ (-M) := by
      rw [Real.div_rpow h1x.le hx0_pos.le, div_eq_mul_inv, Real.rpow_neg hx0_pos.le]
    rw [hdiv]
    have hcalc : W.a x₀ * ((x - 1) ^ M * (x₀ - 1) ^ (-M)) =
        (W.a x₀ * (x₀ - 1) ^ (-M)) * (x - 1) ^ M := by ring
    rw [hcalc]
    have hx_eq : W.a x = g x * (x - 1) ^ M := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hx_eq]
    exact mul_le_mul_of_nonneg_right hle hpow_pos.le

/-- Left global polynomial lower bound `(1.0.1b)` (`Prop 1.0`):
`a(x) ≥ a(c) ((1 - x) / (1 - c))^(κ₁ μ₁)` for all `x ∈ [c, 1]`. -/
theorem ge_boundary_left_rpow {x : ℝ} (hx : x ∈ Icc D.c 1) :
    W.a D.c * ((1 - x) / (1 - D.c)) ^ (W.kappa1 * W.mu1) ≤ W.a x :=
  W.ge_rpow_of_left_ratio_le le_rfl D.hc_lt_one (mul_pos (by linarith [W.one_le_kappa1]) W.mu1_pos)
    (fun _ hs ↦ W.leftWeightRatio_le_kappa1_mul_mu1 hs) hx

/-- Right global polynomial lower bound `(1.0.1c)` (`Prop 1.0`):
`a(x) ≥ a(d) ((x - 1) / (d - 1))^(κ₂ μ₂)` for all `x ∈ [1, d]`. -/
theorem ge_boundary_right_rpow {x : ℝ} (hx : x ∈ Icc 1 D.d) :
    W.a D.d * ((x - 1) / (D.d - 1)) ^ (W.kappa2 * W.mu2) ≤ W.a x :=
  W.ge_rpow_of_right_ratio_le D.one_lt_hd le_rfl
    (mul_pos (by linarith [W.one_le_kappa2]) W.mu2_pos)
    (fun _ hs ↦ W.rightWeightRatio_le_kappa2_mul_mu2 hs) hx

/-- Left local polynomial lower bound `(1.0.1d)`:
`a(x) ≥ a(x₁*) ((1 - x) / (1 - x₁*))^μ₁` for all `x ∈ [x₁*, 1]`. -/
theorem ge_star_left_rpow {x : ℝ} (hx : x ∈ Icc W.x1Star 1) :
    W.a W.x1Star * ((1 - x) / (1 - W.x1Star)) ^ W.mu1 ≤ W.a x :=
  W.ge_rpow_of_left_ratio_le W.hx1Star.1 W.hx1Star.2 W.mu1_pos
    (fun _ hs ↦ W.leftWeightRatio_le_mu1 hs) hx

/-- Right local polynomial lower bound `(1.0.1e)`:
`a(x) ≥ a(x₂*) ((x - 1) / (x₂* - 1))^μ₂` for all `x ∈ [1, x₂*]`. -/
theorem ge_star_right_rpow {x : ℝ} (hx : x ∈ Icc 1 W.x2Star) :
    W.a W.x2Star * ((x - 1) / (W.x2Star - 1)) ^ W.mu2 ≤ W.a x :=
  W.ge_rpow_of_right_ratio_le W.hx2Star.1 W.hx2Star.2 W.mu2_pos
    (fun _ hs ↦ W.rightWeightRatio_le_mu2 hs) hx

/-! ### Proposition 1.0a (sharpened): `0 < μ_{1,a} ≤ 2` and `0 < μ_{2,a} ≤ 2` -/

private lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall Real.sqrt_eq_rpow)
  refine h.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

/-- Helper: a continuous function on an open interval `Ioo a b` that is `≥ 1` almost everywhere
is `≥ 1` everywhere on `Ioo a b`. -/
private lemma one_le_of_continuousOn_of_ae {a b : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Ioo a b))
    (hae : ∀ᵐ x ∂volume.restrict (Ioo a b), 1 ≤ F x) : ∀ x ∈ Ioo a b, 1 ≤ F x := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  let U : Set ℝ := Ioo a b ∩ F ⁻¹' Iio 1
  have hUopen : IsOpen U := hF.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hUne : U.Nonempty := ⟨x, hx, hlt⟩
  have hpos : 0 < volume U := hUopen.measure_pos volume hUne
  have hzero : volume U = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
    have hsub : U ⊆ {y | ¬ (y ∈ Ioo a b → 1 ≤ F y)} := fun y hy ↦ by
      simp only [mem_ofPred_eq, not_forall, not_le]
      exact ⟨hy.1, hy.2⟩
    exact measure_mono_null hsub hae
  exact hpos.ne' hzero

/-- From `(√a)_x⁻¹ ∈ L^∞(Ω)`, there exists `K > 0` such that `1 ≤ K * |deriv (√ ∘ a) x|`
for every `x ∈ (c, 1) ∪ (1, d)`. -/
private lemma exists_sqrt_deriv_lower_bound :
    ∃ K > 0, (∀ x ∈ Ioo D.c 1, 1 ≤ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x|) ∧
      (∀ x ∈ Ioo 1 D.d, 1 ≤ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x|) := by
  have hmem : MemLp (fun x ↦ (deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹) ⊤
      (volume.restrict D.omega) := W.sqrt_deriv_inv_memLp_top
  have hlt : eLpNormEssSup (fun x ↦ (deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹)
      (volume.restrict D.omega) < ⊤ := by
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
    exact hmem.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup (fun x ↦ (deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹)
    (volume.restrict D.omega)).toReal
  let K : ℝ := max M 1
  have hK : 0 < K := by positivity
  have hae : ∀ᵐ x ∂volume.restrict D.omega,
      1 ≤ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x| := by
    have hle_sup : ∀ᵐ x ∂volume.restrict D.omega,
        ‖(deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹‖ₑ ≤
          eLpNormEssSup (fun x ↦ (deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹)
            (volume.restrict D.omega) :=
      ae_le_eLpNormEssSup
    filter_upwards [hle_sup, W.sqrt_deriv_ae_ne_zero] with x hx hne
    have hnorm : |(deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹| ≤ K := by
      have h1 : ‖(deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹‖ ≤ M := by
        have h2 := ENNReal.toReal_mono hlt.ne hx
        rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at h2
      simpa only [Real.norm_eq_abs] using h1.trans (le_max_left M 1)
    rw [abs_inv] at hnorm
    have habs : 0 < |deriv (fun y ↦ Real.sqrt (W.a y)) x| := abs_pos.2 hne
    calc
      1 = |deriv (fun y ↦ Real.sqrt (W.a y)) x|⁻¹ *
          |deriv (fun y ↦ Real.sqrt (W.a y)) x| := (inv_mul_cancel₀ habs.ne').symm
      _ ≤ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x| :=
        mul_le_mul_of_nonneg_right hnorm habs.le
  have hcont_left :
      ContinuousOn (fun x ↦ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x|) (Ioo D.c 1) := by
    have hsq : ContinuousOn (fun x ↦ deriv (fun y ↦ Real.sqrt (W.a y)) x) (Ioo D.c 1) := by
      refine ContinuousOn.congr
          (f := fun x ↦ weightDeriv D W.a x / (2 * Real.sqrt (W.a x))) ?_ ?_
      · refine (W.continuousOn_weightDeriv_left.mono Ioo_subset_Ico_self).div ?_ ?_
        · exact continuousOn_const.mul ((W.a_continuousOn.mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right D.one_lt_hd.le))).sqrt)
        · intro x hx
          have ha : 0 < W.a x := W.a_pos x ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne
          positivity
      · intro x hx
        have ha : 0 < W.a x := W.a_pos x ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne
        have hsd := ((hasDerivAt_sqrt_of_pos ha).comp x (W.hasDerivAt_left hx)).deriv
        dsimp only
        change deriv (fun y ↦ Real.sqrt (W.a y)) x = _ at hsd
        rw [hsd, W.weightDeriv_eq_deriv_left hx, one_div, inv_mul_eq_div]
    exact continuousOn_const.mul hsq.abs
  have hcont_right :
      ContinuousOn (fun x ↦ K * |deriv (fun y ↦ Real.sqrt (W.a y)) x|) (Ioo 1 D.d) := by
    have hsq : ContinuousOn (fun x ↦ deriv (fun y ↦ Real.sqrt (W.a y)) x) (Ioo 1 D.d) := by
      refine ContinuousOn.congr
          (f := fun x ↦ weightDeriv D W.a x / (2 * Real.sqrt (W.a x))) ?_ ?_
      · refine (W.continuousOn_weightDeriv_right.mono Ioo_subset_Ioc_self).div ?_ ?_
        · exact continuousOn_const.mul ((W.a_continuousOn.mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left D.hc_lt_one.le))).sqrt)
        · intro x hx
          have ha : 0 < W.a x := W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩ hx.1.ne'
          positivity
      · intro x hx
        have ha : 0 < W.a x := W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩ hx.1.ne'
        have hsd := ((hasDerivAt_sqrt_of_pos ha).comp x (W.hasDerivAt_right hx)).deriv
        dsimp only
        change deriv (fun y ↦ Real.sqrt (W.a y)) x = _ at hsd
        rw [hsd, W.weightDeriv_eq_deriv_right hx, one_div, inv_mul_eq_div]
    exact continuousOn_const.mul hsq.abs
  refine ⟨K, hK, ?_, ?_⟩
  · exact one_le_of_continuousOn_of_ae hcont_left
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right D.one_lt_hd.le) le_rfl) hae)
  · exact one_le_of_continuousOn_of_ae hcont_right
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left D.hc_lt_one.le) le_rfl) hae)

/-- Quadratic lower bound near `x = 1` from `(iii)`: there exists `C > 0` such that
`C * (1 - x)^2 ≤ a(x)` on `[x₁*, 1]` and `C * (x - 1)^2 ≤ a(x)` on `[1, x₂*]`. -/
lemma exists_quadratic_lower_bound :
    ∃ C > 0, (∀ x ∈ Icc W.x1Star 1, C * (1 - x) ^ 2 ≤ W.a x) ∧
      (∀ x ∈ Icc 1 W.x2Star, C * (x - 1) ^ 2 ≤ W.a x) := by
  obtain ⟨K, hK, hleft, hright⟩ := W.exists_sqrt_deriv_lower_bound
  refine ⟨K⁻¹ ^ 2, by positivity, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [W.a_one]
    have hsqrt_le : K⁻¹ * (1 - x) ≤ Real.sqrt (W.a x) := by
      let f : ℝ → ℝ := fun s ↦ Real.sqrt (W.a s) + K⁻¹ * s
      have hsub : Icc x 1 ⊆ D.omegaClosure := fun s hs ↦
        ⟨W.hx1Star.1.trans (hx.1.trans hs.1), hs.2.trans D.one_lt_hd.le⟩
      have hf_cont : ContinuousOn f (Icc x 1) :=
        ((W.a_continuousOn.mono hsub).sqrt).add (continuousOn_const.mul continuousOn_id)
      have hf_diff : DifferentiableOn ℝ f (interior (Icc x 1)) := by
        rw [interior_Icc]
        intro s hs
        have hsI : s ∈ Ioo D.c 1 := ⟨W.hx1Star.1.trans_lt (hx.1.trans_lt hs.1), hs.2⟩
        have ha : 0 < W.a s := W.a_pos s ⟨hsI.1.le, hsI.2.le.trans D.one_lt_hd.le⟩ hsI.2.ne
        exact (((hasDerivAt_sqrt_of_pos ha).comp s (W.hasDerivAt_left hsI)).add
          ((hasDerivAt_id s).const_mul K⁻¹)).differentiableAt.differentiableWithinAt
      have hf_anti : ∀ s ∈ interior (Icc x 1), deriv f s ≤ 0 := by
        rw [interior_Icc]
        intro s hs
        have hsI : s ∈ Ioo D.c 1 := ⟨W.hx1Star.1.trans_lt (hx.1.trans_lt hs.1), hs.2⟩
        have ha : 0 < W.a s := W.a_pos s ⟨hsI.1.le, hsI.2.le.trans D.one_lt_hd.le⟩ hsI.2.ne
        have hsq_d : HasDerivAt (fun y ↦ Real.sqrt (W.a y))
            (1 / (2 * Real.sqrt (W.a s)) * deriv W.a s) s :=
          (hasDerivAt_sqrt_of_pos ha).comp s (W.hasDerivAt_left hsI)
        have hsum := hsq_d.add ((hasDerivAt_id s).const_mul K⁻¹)
        have ha_np : deriv W.a s ≤ 0 := by
          have hdw := W.a_antitone.derivWithin_nonpos
            (s := Icc W.x1Star 1) (x := s)
          have hmem : Icc W.x1Star 1 ∈ 𝓝 s :=
            Icc_mem_nhds (hx.1.trans_lt hs.1) hs.2
          rwa [derivWithin_of_mem_nhds hmem] at hdw
        have hsq_np : deriv (fun y ↦ Real.sqrt (W.a y)) s ≤ 0 := by
          rw [hsq_d.deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ha_np
        have hbd := hleft s hsI
        rw [abs_of_nonpos hsq_np, ← div_le_iff₀' hK, one_div] at hbd
        have hlin : deriv (fun y ↦ Real.sqrt (W.a y)) s ≤ -K⁻¹ := by linarith
        change deriv ((fun y ↦ Real.sqrt (W.a y)) + fun y ↦ K⁻¹ * id y) s ≤ 0
        rw [hsum.deriv, ← hsq_d.deriv]
        linarith
      have hanti : AntitoneOn f (Icc x 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x 1) hf_cont hf_diff hf_anti
      have hle := hanti ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1.le
      dsimp only [f] at hle
      rw [W.a_one, Real.sqrt_zero, zero_add, mul_one] at hle
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt_le 2
    have ha_nn : 0 ≤ W.a x := (W.a_pos x ⟨W.hx1Star.1.trans hx.1,
      hx1.le.trans D.one_lt_hd.le⟩ hx1.ne).le
    rw [mul_pow, Real.sq_sqrt ha_nn] at hsq
    exact hsq
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · simp [W.a_one]
    have hsqrt_le : K⁻¹ * (x - 1) ≤ Real.sqrt (W.a x) := by
      let f : ℝ → ℝ := fun s ↦ Real.sqrt (W.a s) - K⁻¹ * s
      have hsub : Icc 1 x ⊆ D.omegaClosure := fun s hs ↦
        ⟨D.hc_lt_one.le.trans hs.1, hs.2.trans (hx.2.trans W.hx2Star.2)⟩
      have hf_cont : ContinuousOn f (Icc 1 x) :=
        ((W.a_continuousOn.mono hsub).sqrt).sub (continuousOn_const.mul continuousOn_id)
      have hf_diff : DifferentiableOn ℝ f (interior (Icc 1 x)) := by
        rw [interior_Icc]
        intro s hs
        have hsI : s ∈ Ioo 1 D.d := ⟨hs.1, hs.2.trans_le (hx.2.trans W.hx2Star.2)⟩
        have ha : 0 < W.a s := W.a_pos s ⟨D.hc_lt_one.le.trans hsI.1.le, hsI.2.le⟩ hsI.1.ne'
        exact (((hasDerivAt_sqrt_of_pos ha).comp s (W.hasDerivAt_right hsI)).sub
          ((hasDerivAt_id s).const_mul K⁻¹)).differentiableAt.differentiableWithinAt
      have hf_mono : ∀ s ∈ interior (Icc 1 x), 0 ≤ deriv f s := by
        rw [interior_Icc]
        intro s hs
        have hsI : s ∈ Ioo 1 D.d := ⟨hs.1, hs.2.trans_le (hx.2.trans W.hx2Star.2)⟩
        have ha : 0 < W.a s := W.a_pos s ⟨D.hc_lt_one.le.trans hsI.1.le, hsI.2.le⟩ hsI.1.ne'
        have hsq_d : HasDerivAt (fun y ↦ Real.sqrt (W.a y))
            (1 / (2 * Real.sqrt (W.a s)) * deriv W.a s) s :=
          (hasDerivAt_sqrt_of_pos ha).comp s (W.hasDerivAt_right hsI)
        have hsubd := hsq_d.sub ((hasDerivAt_id s).const_mul K⁻¹)
        have ha_nn : 0 ≤ deriv W.a s := by
          have hdw := W.a_monotone.derivWithin_nonneg (s := Icc 1 W.x2Star) (x := s)
          have hmem : Icc 1 W.x2Star ∈ 𝓝 s :=
            Icc_mem_nhds hs.1 (hs.2.trans_le hx.2)
          rwa [derivWithin_of_mem_nhds hmem] at hdw
        have hsq_nn : 0 ≤ deriv (fun y ↦ Real.sqrt (W.a y)) s := by
          rw [hsq_d.deriv]
          exact mul_nonneg (by positivity) ha_nn
        have hbd := hright s hsI
        rw [abs_of_nonneg hsq_nn, ← div_le_iff₀' hK, one_div] at hbd
        have hlin : K⁻¹ ≤ deriv (fun y ↦ Real.sqrt (W.a y)) s := by linarith
        change 0 ≤ deriv ((fun y ↦ Real.sqrt (W.a y)) - fun y ↦ K⁻¹ * id y) s
        rw [hsubd.deriv, ← hsq_d.deriv]
        linarith
      have hmono : MonotoneOn f (Icc 1 x) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 1 x) hf_cont hf_diff hf_mono
      have hle := hmono ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1.le
      dsimp only [f] at hle
      rw [W.a_one, Real.sqrt_zero, zero_sub, mul_one] at hle
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt_le 2
    have ha_nn : 0 ≤ W.a x := (W.a_pos x ⟨D.hc_lt_one.le.trans hx1.le,
      hx.2.trans W.hx2Star.2⟩ hx1.ne').le
    rw [mul_pow, Real.sq_sqrt ha_nn] at hsq
    exact hsq

/-- Sharpened `Prop 1.0a` (left): `μ_{1,a} ≤ 2` (`0 < μ_{1,a} ≤ 2` together with `mu1_pos`). -/
theorem mu1_le_two : W.mu1 ≤ 2 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨C, hC, hquad, _⟩ := W.exists_quadratic_lower_bound
  let M : ℝ := (W.mu1 + 2) / 2
  have hM2 : 2 < M := by dsimp [M]; linarith
  have hMmu : M < W.mu1 := by dsimp [M]; linarith
  have hlt_sup : M < sSup (leftWeightRatio D W.a '' Ico W.x1Star 1) := hMmu
  have hev := W.leftRatio_tendsto.eventually (le_mem_nhds hlt_sup)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let x₀ : ℝ := max W.x1Star (1 - δ / 2)
  have hx₀1 : x₀ < 1 := max_lt W.hx1Star.2 (by linarith)
  have hx₀_star : W.x1Star ≤ x₀ := le_max_left _ _
  have hratio_ge : ∀ s ∈ Ico x₀ 1, M ≤ leftWeightRatio D W.a s := by
    intro s hs
    have hlt1 : s < 1 := hs.2
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hlt1)]
      linarith [le_max_right W.x1Star (1 - δ / 2), hs.1]
    exact hδ_prop hdist hlt1
  have ha_x0_pos : 0 < W.a x₀ := W.a_pos x₀
    ⟨W.hx1Star.1.trans hx₀_star, hx₀1.le.trans D.one_lt_hd.le⟩ hx₀1.ne
  let g : ℝ → ℝ := fun s ↦ W.a s * (1 - s) ^ (-M)
  have hg_anti : ∀ x ∈ Ico x₀ 1, g x ≤ g x₀ := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0x
    · exact le_rfl
    have hsub : Icc x₀ x ⊆ D.omegaClosure := fun s hs ↦
      ⟨W.hx1Star.1.trans (hx₀_star.trans hs.1), (hs.2.trans_lt hx.2).le.trans D.one_lt_hd.le⟩
    have hg_cont : ContinuousOn g (Icc x₀ x) := by
      refine (W.a_continuousOn.mono hsub).mul ?_
      refine ContinuousOn.rpow (continuousOn_const.sub continuousOn_id) continuousOn_const ?_
      intro s hs
      exact Or.inl (sub_pos.2 (hs.2.trans_lt hx.2)).ne'
    have hg_diff : DifferentiableOn ℝ g (interior (Icc x₀ x)) := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo D.c 1 := ⟨W.hx1Star.1.trans_lt (hx₀_star.trans_lt hs.1), hs.2.trans hx.2⟩
      have hd : DifferentiableAt ℝ (fun t ↦ W.a t * (1 - t) ^ (-M)) s :=
        ((W.hasDerivAt_left hsI).mul
          (hasDerivAt_one_sub_rpow (p := -M) (sub_pos.2 hsI.2))).differentiableAt
      exact hd.differentiableWithinAt
    have hg_np : ∀ s ∈ interior (Icc x₀ x), deriv g s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo D.c 1 := ⟨W.hx1Star.1.trans_lt (hx₀_star.trans_lt hs.1), hs.2.trans hx.2⟩
      have h1s : 0 < 1 - s := sub_pos.2 hsI.2
      have hdg := ((W.hasDerivAt_left hsI).mul (hasDerivAt_one_sub_rpow (p := -M) h1s)).deriv
      change deriv g s = deriv W.a s * (1 - s) ^ (-M) + W.a s * (-(-M) * (1 - s) ^ (-M - 1)) at hdg
      have hpow : (1 - s) ^ (-M) = (1 - s) * (1 - s) ^ (-M - 1) := by
        rw [← Real.rpow_one_add' h1s.le (by linarith)]
        congr 1; ring
      have ha_pos : 0 < W.a s :=
        W.a_pos s ⟨hsI.1.le, hsI.2.le.trans D.one_lt_hd.le⟩ hsI.2.ne
      have ha_np : deriv W.a s ≤ 0 := by
        have hdw := W.a_antitone.derivWithin_nonpos (s := Icc W.x1Star 1) (x := s)
        have hmem : Icc W.x1Star 1 ∈ 𝓝 s :=
          Icc_mem_nhds (hx₀_star.trans_lt hs.1) hsI.2
        rwa [derivWithin_of_mem_nhds hmem] at hdw
      have hrat := hratio_ge s ⟨hs.1.le, hsI.2⟩
      rw [leftWeightRatio_def, W.weightDeriv_eq_deriv_left hsI, abs_of_nonpos ha_np,
        le_div_iff₀ ha_pos] at hrat
      have hmain : (1 - s) * deriv W.a s + M * W.a s ≤ 0 := by linarith
      rw [hdg, hpow]
      have hfac : deriv W.a s * ((1 - s) * (1 - s) ^ (-M - 1)) +
          W.a s * (-(-M) * (1 - s) ^ (-M - 1)) =
          ((1 - s) * deriv W.a s + M * W.a s) * (1 - s) ^ (-M - 1) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg hmain (Real.rpow_nonneg h1s.le _)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x₀ x) hg_cont hg_diff hg_np
    exact hanti ⟨le_rfl, hx0x.le⟩ ⟨hx0x.le, le_rfl⟩ hx0x.le
  have hupper : ∀ x ∈ Ico x₀ 1, W.a x ≤ g x₀ * (1 - x) ^ M := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have hgx := hg_anti x hx
    have hmul := mul_le_mul_of_nonneg_right hgx (Real.rpow_nonneg h1x.le M)
    have hleft_eq : g x * (1 - x) ^ M = W.a x := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, mul_one]
    rwa [hleft_eq] at hmul
  have hpow_bd : ∀ x ∈ Ico x₀ 1, C ≤ g x₀ * (1 - x) ^ (M - 2) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have hq := hquad x ⟨hx₀_star.trans hx.1, hx.2.le⟩
    have hu := hupper x hx
    have hcomb := hq.trans hu
    have hsplit : (1 - x) ^ M = (1 - x) ^ (2 : ℝ) * (1 - x) ^ (M - 2) := by
      rw [← Real.rpow_add h1x]
      congr 1; ring
    have h2 : (1 - x) ^ (2 : ℕ) = (1 - x) ^ (2 : ℝ) := by norm_num
    rw [hsplit, h2] at hcomb
    have hsq_pos : 0 < (1 - x) ^ (2 : ℝ) := Real.rpow_pos_of_pos h1x 2
    have hrearr : C * (1 - x) ^ (2 : ℝ) ≤ (g x₀ * (1 - x) ^ (M - 2)) * (1 - x) ^ (2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hrearr hsq_pos
  have htend : Tendsto (fun x : ℝ ↦ g x₀ * (1 - x) ^ (M - 2)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 0) := by
        simpa only [sub_self, id_eq] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
      exact hsub.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (M - 2)) (𝓝[<] 1) (𝓝 ((0 : ℝ) ^ (M - 2))) :=
      (Real.continuousAt_rpow_const 0 (M - 2) (Or.inr (sub_pos.2 hM2).le)).tendsto.comp h1
    rw [Real.zero_rpow (sub_pos.2 hM2).ne'] at h2
    simpa only [mul_zero] using tendsto_const_nhds.mul h2
  have hev_C : ∀ᶠ x in 𝓝[<] 1, C ≤ g x₀ * (1 - x) ^ (M - 2) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 - x₀, sub_pos.2 hx₀1, fun x hdist hx1 ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx1)] at hdist
    exact hpow_bd x ⟨by linarith, hx1⟩
  have hC0 : C ≤ 0 := ge_of_tendsto htend hev_C
  linarith

/-- Sharpened `Prop 1.0a` (right): `μ_{2,a} ≤ 2` (`0 < μ_{2,a} ≤ 2` together with `mu2_pos`). -/
theorem mu2_le_two : W.mu2 ≤ 2 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨C, hC, _, hquad⟩ := W.exists_quadratic_lower_bound
  let M : ℝ := (W.mu2 + 2) / 2
  have hM2 : 2 < M := by dsimp [M]; linarith
  have hMmu : M < W.mu2 := by dsimp [M]; linarith
  have hlt_sup : M < sSup (rightWeightRatio D W.a '' Ioc 1 W.x2Star) := hMmu
  have hev := W.rightRatio_tendsto.eventually (le_mem_nhds hlt_sup)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let x₀ : ℝ := min W.x2Star (1 + δ / 2)
  have hx₀1 : 1 < x₀ := lt_min W.hx2Star.1 (by linarith)
  have hx₀_star : x₀ ≤ W.x2Star := min_le_left _ _
  have hratio_ge : ∀ s ∈ Ioc 1 x₀, M ≤ rightWeightRatio D W.a s := by
    intro s hs
    have hgt1 : 1 < s := hs.1
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt1)]
      linarith [min_le_right W.x2Star (1 + δ / 2), hs.2]
    exact hδ_prop hdist hgt1
  let g : ℝ → ℝ := fun s ↦ W.a s * (s - 1) ^ (-M)
  have hg_mono : ∀ x ∈ Ioc 1 x₀, g x ≤ g x₀ := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxx0
    · exact le_rfl
    have hsub : Icc x x₀ ⊆ D.omegaClosure := fun s hs ↦
      ⟨D.hc_lt_one.le.trans (hx.1.le.trans hs.1), hs.2.trans (hx₀_star.trans W.hx2Star.2)⟩
    have hg_cont : ContinuousOn g (Icc x x₀) := by
      refine (W.a_continuousOn.mono hsub).mul ?_
      refine ContinuousOn.rpow (continuousOn_id.sub continuousOn_const) continuousOn_const ?_
      intro s hs
      exact Or.inl (sub_pos.2 (hx.1.trans_le hs.1)).ne'
    have hg_diff : DifferentiableOn ℝ g (interior (Icc x x₀)) := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo 1 D.d :=
        ⟨hx.1.trans hs.1, hs.2.trans_le (hx₀_star.trans W.hx2Star.2)⟩
      have hd : DifferentiableAt ℝ (fun t ↦ W.a t * (t - 1) ^ (-M)) s :=
        ((W.hasDerivAt_right hsI).mul
          (hasDerivAt_sub_one_rpow (p := -M) (sub_pos.2 hsI.1))).differentiableAt
      exact hd.differentiableWithinAt
    have hg_nn : ∀ s ∈ interior (Icc x x₀), 0 ≤ deriv g s := by
      rw [interior_Icc]
      intro s hs
      have hsI : s ∈ Ioo 1 D.d :=
        ⟨hx.1.trans hs.1, hs.2.trans_le (hx₀_star.trans W.hx2Star.2)⟩
      have h1s : 0 < s - 1 := sub_pos.2 hsI.1
      have hdg := ((W.hasDerivAt_right hsI).mul (hasDerivAt_sub_one_rpow (p := -M) h1s)).deriv
      change deriv g s = deriv W.a s * (s - 1) ^ (-M) + W.a s * (-M * (s - 1) ^ (-M - 1)) at hdg
      have hpow : (s - 1) ^ (-M) = (s - 1) * (s - 1) ^ (-M - 1) := by
        rw [← Real.rpow_one_add' h1s.le (by linarith)]
        congr 1; ring
      have ha_pos : 0 < W.a s :=
        W.a_pos s ⟨D.hc_lt_one.le.trans hsI.1.le, hsI.2.le⟩ hsI.1.ne'
      have ha_nn : 0 ≤ deriv W.a s := by
        have hdw := W.a_monotone.derivWithin_nonneg (s := Icc 1 W.x2Star) (x := s)
        have hmem : Icc 1 W.x2Star ∈ 𝓝 s :=
          Icc_mem_nhds hsI.1 (hs.2.trans_le hx₀_star)
        rwa [derivWithin_of_mem_nhds hmem] at hdw
      have hrat := hratio_ge s ⟨hsI.1, hs.2.le⟩
      rw [rightWeightRatio_def, W.weightDeriv_eq_deriv_right hsI, abs_of_nonneg ha_nn,
        le_div_iff₀ ha_pos] at hrat
      have hmain : 0 ≤ (s - 1) * deriv W.a s - M * W.a s := by linarith
      rw [hdg, hpow]
      have hfac : deriv W.a s * ((s - 1) * (s - 1) ^ (-M - 1)) +
          W.a s * (-M * (s - 1) ^ (-M - 1)) =
          ((s - 1) * deriv W.a s - M * W.a s) * (s - 1) ^ (-M - 1) := by ring
      rw [hfac]
      exact mul_nonneg hmain (Real.rpow_nonneg h1s.le _)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x x₀) hg_cont hg_diff hg_nn
    exact hmono ⟨le_rfl, hxx0.le⟩ ⟨hxx0.le, le_rfl⟩ hxx0.le
  have hupper : ∀ x ∈ Ioc 1 x₀, W.a x ≤ g x₀ * (x - 1) ^ M := by
    intro x hx
    have h1x : 0 < x - 1 := sub_pos.2 hx.1
    have hgx := hg_mono x hx
    have hmul := mul_le_mul_of_nonneg_right hgx (Real.rpow_nonneg h1x.le M)
    have hleft_eq : g x * (x - 1) ^ M = W.a x := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, mul_one]
    rwa [hleft_eq] at hmul
  have hpow_bd : ∀ x ∈ Ioc 1 x₀, C ≤ g x₀ * (x - 1) ^ (M - 2) := by
    intro x hx
    have h1x : 0 < x - 1 := sub_pos.2 hx.1
    have hq := hquad x ⟨hx.1.le, hx.2.trans hx₀_star⟩
    have hu := hupper x hx
    have hcomb := hq.trans hu
    have hsplit : (x - 1) ^ M = (x - 1) ^ (2 : ℝ) * (x - 1) ^ (M - 2) := by
      rw [← Real.rpow_add h1x]
      congr 1; ring
    have h2 : (x - 1) ^ (2 : ℕ) = (x - 1) ^ (2 : ℝ) := by norm_num
    rw [hsplit, h2] at hcomb
    have hsq_pos : 0 < (x - 1) ^ (2 : ℝ) := Real.rpow_pos_of_pos h1x 2
    have hrearr : C * (x - 1) ^ (2 : ℝ) ≤ (g x₀ * (x - 1) ^ (M - 2)) * (x - 1) ^ (2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hrearr hsq_pos
  have htend : Tendsto (fun x : ℝ ↦ g x₀ * (x - 1) ^ (M - 2)) (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x - 1) (𝓝[>] 1) (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - 1) (𝓝 1) (𝓝 0) := by
        simpa only [sub_self, id_eq] using
          (tendsto_id (x := 𝓝 (1 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))
      exact hsub.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (x - 1) ^ (M - 2)) (𝓝[>] 1) (𝓝 ((0 : ℝ) ^ (M - 2))) :=
      (Real.continuousAt_rpow_const 0 (M - 2) (Or.inr (sub_pos.2 hM2).le)).tendsto.comp h1
    rw [Real.zero_rpow (sub_pos.2 hM2).ne'] at h2
    simpa only [mul_zero] using tendsto_const_nhds.mul h2
  have hev_C : ∀ᶠ x in 𝓝[>] 1, C ≤ g x₀ * (x - 1) ^ (M - 2) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨x₀ - 1, sub_pos.2 hx₀1, fun x hdist hx1 ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx1)] at hdist
    exact hpow_bd x ⟨hx1, by linarith⟩
  have hC0 : C ≤ 0 := ge_of_tendsto htend hev_C
  linarith

end DegenerateWeight

end Papers.arxiv_2103_08260
