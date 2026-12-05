module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Interval

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Beam-Shaker Parameters and Simply Supported Deflection Space

This module formalizes the physical parameters and the simply supported Sobolev deflection space
`\overset{\circ}{H}^2(0, l) = H^2(0, l) ∩ H_0^1(0, l)` for the Euler--Bernoulli beam with an
attached spring-mass shaker and `k` distributed piezoelectric actuators (`arXiv:2105.08439`).

## Main declarations

* `Papers.arxiv_2105_08439.BeamShaker`: mechanical and feedback parameters `(l, l₀, E, I, ρ, m,
  ϰ, α₀, α, ψ)` with positivity, `ψⱼ ∈ C⁴[0, l]`, support avoiding `{0, l₀, l}`, `secondDeriv`,
  `continuousOn_secondDeriv`, `secondDerivLp`, and the concrete witness `unitBeamShaker`.
* `Papers.arxiv_2105_08439.L2Interval`, `Papers.arxiv_2105_08439.beamInterval`,
  `Papers.arxiv_2105_08439.h2ZeroOneSubmodule`, `Papers.arxiv_2105_08439.BeamDeflection`: the
  simply supported Sobolev space `\overset{\circ}{H}^2(0, l)` equipped with the `L^2`
  second-derivative Hilbert structure, isometric isomorphism `secondDerivEquiv` onto `L2Interval l`
  for `0 < l`, and infinite-dimensionality (`BeamDeflection.not_finiteDimensional`).

## Source correspondence

* `Asymptotic.tex`:
  * Section 1 (`lines 74–96, 210–216, 228`): `BeamShaker`, `BeamShaker.secondDeriv`,
    `BeamShaker.continuousOn_secondDeriv`, `BeamShaker.secondDerivLp`, `unitBeamShaker`.
  * Section 3 (`lines 153–171`): `BeamDeflection`, `BeamDeflection.secondDerivEquiv`.

## Formalization Notes

None for the deflection space definition; see `StateSpace.lean` for the ambient space compatibility
constraint.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

/-! ### Section 1: Physical beam-shaker parameters -/

section BeamShakerParams

@[expose] public section

/-- Physical and feedback parameters of a simply supported Euler--Bernoulli beam of length `l`
with an attached spring-mass shaker at `l₀ ∈ (0, l)` and `k` distributed piezoelectric
actuators. -/
structure BeamShaker (k : ℕ) where
  /-- Beam length `l`. -/
  l : ℝ
  /-- Coordinate `l₀ ∈ (0, l)` of the attached shaker. -/
  l₀ : ℝ
  /-- Young's modulus `E`. -/
  E : ℝ
  /-- Cross-sectional moment of inertia `I`. -/
  I : ℝ
  /-- Mass per unit length `ρ`. -/
  rho : ℝ
  /-- Moving mass `m` of the shaker. -/
  m : ℝ
  /-- Spring stiffness `ϰ` of the shaker. -/
  kappa : ℝ
  /-- Lumped velocity feedback gain `α₀`. -/
  alpha0 : ℝ
  /-- Distributed actuator feedback gains `αⱼ`. -/
  alpha : Fin k → ℝ
  /-- Actuator shape functions `ψⱼ`. -/
  psi : Fin k → ℝ → ℝ
  /-- Positivity of the beam length. -/
  l_pos : 0 < l
  /-- Positivity of the shaker position. -/
  l₀_pos : 0 < l₀
  /-- The shaker lies strictly inside `(0, l)`. -/
  l₀_lt_l : l₀ < l
  /-- Positivity of Young's modulus. -/
  E_pos : 0 < E
  /-- Positivity of the moment of inertia. -/
  I_pos : 0 < I
  /-- Positivity of the linear mass density. -/
  rho_pos : 0 < rho
  /-- Positivity of the shaker mass. -/
  m_pos : 0 < m
  /-- Positivity of the shaker stiffness. -/
  kappa_pos : 0 < kappa
  /-- Positivity of the lumped feedback gain. -/
  alpha0_pos : 0 < alpha0
  /-- Positivity of the distributed feedback gains. -/
  alpha_pos : ∀ j, 0 < alpha j
  /-- Each shape function is `C⁴` on `[0, l]` (so `ψⱼ'' ∈ C²[0, l]`). -/
  psi_contDiff : ∀ j, ContDiffOn ℝ 4 (psi j) (Icc 0 l)
  /-- Each shape function's topological support avoids `{0, l₀, l}`. -/
  psi_support : ∀ j, 0 ∉ tsupport (psi j) ∧ l₀ ∉ tsupport (psi j) ∧ l ∉ tsupport (psi j)

/-- Second classical spatial derivative `ψⱼ''` of the `j`-th actuator shape function. -/
def BeamShaker.secondDeriv {k : ℕ} (P : BeamShaker k) (j : Fin k) : ℝ → ℝ :=
  iteratedDeriv 2 (P.psi j)

end

public section

/-- Definitional formula for `BeamShaker.secondDeriv`. -/
theorem BeamShaker.secondDeriv_def {k : ℕ} (P : BeamShaker k) (j : Fin k) :
    P.secondDeriv j = iteratedDeriv 2 (P.psi j) := (rfl)

/-- On `[0, l]`, `BeamShaker.secondDeriv` agrees with `iteratedDerivWithin 2` and is `C²`. -/
theorem BeamShaker.contDiffOn_secondDeriv {k : ℕ} (P : BeamShaker k) (j : Fin k) :
    ContDiffOn ℝ 2 (P.secondDeriv j) (Icc 0 P.l) := by
  have hud : UniqueDiffOn ℝ (Icc 0 P.l) := uniqueDiffOn_Icc P.l_pos
  have h1 : ContDiffOn ℝ (3 : ℕ∞ω) (derivWithin (P.psi j) (Icc 0 P.l)) (Icc 0 P.l) :=
    (P.psi_contDiff j).derivWithin hud (by norm_num)
  have hwithin : ContDiffOn ℝ 2 (iteratedDerivWithin 2 (P.psi j) (Icc 0 P.l)) (Icc 0 P.l) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact h1.derivWithin hud (by norm_num)
  have hca : ∀ x ∈ Icc 0 P.l, ContDiffAt ℝ 2 (P.psi j) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · have hnhds : P.psi j =ᶠ[𝓝 0] 0 := by
        filter_upwards [(isClosed_tsupport (P.psi j)).isOpen_compl.mem_nhds
          (P.psi_support j).1] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hnhds
    · rcases eq_or_lt_of_le hx.2 with rfl | hxl
      · have hnhds : P.psi j =ᶠ[𝓝 P.l] 0 := by
          filter_upwards [(isClosed_tsupport (P.psi j)).isOpen_compl.mem_nhds
            (P.psi_support j).2.2] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hnhds
      · exact ((P.psi_contDiff j x hx).contDiffAt (Icc_mem_nhds hx0 hxl)).of_le (by norm_num)
  refine hwithin.congr fun x hx ↦ ?_
  rw [BeamShaker.secondDeriv_def]
  exact (iteratedDerivWithin_eq_iteratedDeriv hud (hca x hx) hx).symm

/-- `BeamShaker.secondDeriv` is continuous on `[0, l]`. -/
theorem BeamShaker.continuousOn_secondDeriv {k : ℕ} (P : BeamShaker k) (j : Fin k) :
    ContinuousOn (P.secondDeriv j) (Icc 0 P.l) :=
  (P.contDiffOn_secondDeriv j).continuousOn

/-- The `L^2(0, l)` class of `ψⱼ''` for the `j`-th actuator. -/
def BeamShaker.secondDerivLp {k : ℕ} (P : BeamShaker k) (j : Fin k) :
    Lp ℝ 2 (volume.restrict (Ioo 0 P.l)) :=
  ((P.continuousOn_secondDeriv j).memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2).toLp (P.secondDeriv j)

/-- Almost everywhere on `(0, l)`, `BeamShaker.secondDerivLp` agrees with `P.secondDeriv j`. -/
theorem BeamShaker.secondDerivLp_ae {k : ℕ} (P : BeamShaker k) (j : Fin k) :
    (P.secondDerivLp j : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] P.secondDeriv j :=
  ((P.continuousOn_secondDeriv j).memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp

private def unitBump : ContDiffBump (1 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- Concrete non-degenerate `BeamShaker 1` instance on `(0, 1)` with shaker at `l₀ = 1 / 2` and a
smooth actuator bump supported on `[1 / 8, 3 / 8]`. -/
def unitBeamShaker : BeamShaker 1 where
  l := 1
  l₀ := 1 / 2
  E := 1
  I := 1
  rho := 1
  m := 1
  kappa := 1
  alpha0 := 1
  alpha _ := 1
  psi _ := unitBump
  l_pos := zero_lt_one
  l₀_pos := by norm_num
  l₀_lt_l := by norm_num
  E_pos := zero_lt_one
  I_pos := zero_lt_one
  rho_pos := zero_lt_one
  m_pos := zero_lt_one
  kappa_pos := zero_lt_one
  alpha0_pos := zero_lt_one
  alpha_pos _ := zero_lt_one
  psi_contDiff _ := unitBump.contDiff.contDiffOn
  psi_support _ := by
    rw [unitBump.tsupport_eq]
    refine ⟨?_, ?_, ?_⟩ <;> simp [unitBump, Metric.mem_closedBall, Real.dist_eq] <;> norm_num

/-- The actuator shape function of `unitBeamShaker` takes the value `1` at `1 / 4`. -/
theorem unitBeamShaker_psi_quarter : unitBeamShaker.psi 0 (1 / 4) = 1 :=
  unitBump.one_of_mem_closedBall (by simp [unitBump])

@[simp] theorem unitBeamShaker_l : unitBeamShaker.l = 1 := (rfl)
@[simp] theorem unitBeamShaker_l0 : unitBeamShaker.l₀ = 1 / 2 := (rfl)
@[simp] theorem unitBeamShaker_E : unitBeamShaker.E = 1 := (rfl)
@[simp] theorem unitBeamShaker_I : unitBeamShaker.I = 1 := (rfl)
@[simp] theorem unitBeamShaker_rho : unitBeamShaker.rho = 1 := (rfl)
@[simp] theorem unitBeamShaker_m : unitBeamShaker.m = 1 := (rfl)
@[simp] theorem unitBeamShaker_kappa : unitBeamShaker.kappa = 1 := (rfl)

end

end BeamShakerParams

/-! ### Section 2: Simply supported Sobolev deflection space and Poincaré inequalities -/

section DeflectionSpace

@[expose] public section

/-- The real Hilbert space `L^2(0, l)` with Lebesgue measure restricted to `(0, l)`. -/
abbrev L2Interval (l : ℝ) := Lp ℝ 2 (volume.restrict (Ioo 0 l))

/-- The open interval `(0, l)` as an `Opens ℝ`. -/
abbrev beamInterval (l : ℝ) : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩

/-- The closed submodule `\overset{\circ}{H}^2(0, l) = H^2(0, l) ∩ H_0^1(0, l)` inside
`W^{2,2}(0, l)`. -/
def h2ZeroOneSubmodule (l : ℝ) : Submodule ℝ (Wkp volume (beamInterval l) 2 2) :=
  (w1p0Submodule volume (beamInterval l) 2).toSubmodule.comap (Wkp.firstOrderL 1).toLinearMap

/-- The simply supported Euler--Bernoulli beam deflection space
`\overset{\circ}{H}^2(0, l) = H^2(0, l) ∩ H_0^1(0, l)`, consisting of `W^{2,2}(0, l)`
functions whose first-order part lies in `W^{1,2}_0(0, l)`. -/
@[ext]
structure BeamDeflection (l : ℝ) where
  /-- The underlying `W^{2,2}(0, l)` Sobolev function. -/
  toWkp : Wkp volume (beamInterval l) 2 2
  /-- The homogeneous Dirichlet boundary condition `u ∈ H_0^1(0, l)`. -/
  mem : Wkp.lowerOrder 1 toWkp ∈ w1p0Submodule volume (beamInterval l) 2

end

public section

/-- Membership in `h2ZeroOneSubmodule l` is `Wkp.lowerOrder 1 u ∈ w1p0Submodule ...`. -/
theorem mem_h2ZeroOneSubmodule_iff {l : ℝ} (u : Wkp volume (beamInterval l) 2 2) :
    u ∈ h2ZeroOneSubmodule l ↔ Wkp.lowerOrder 1 u ∈ w1p0Submodule volume (beamInterval l) 2 := by
  rw [h2ZeroOneSubmodule, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    Wkp.firstOrderL_apply, Wkp.firstOrder_one]
  rfl

private lemma BeamDeflection.mem_firstOrderL {l : ℝ} (u : BeamDeflection l) :
    Wkp.firstOrderL 1 u.toWkp ∈ (w1p0Submodule volume (beamInterval l) 2).toSubmodule := by
  rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
  exact u.mem

instance (l : ℝ) : Zero (BeamDeflection l) := ⟨⟨0, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_zero]
  exact Submodule.zero_mem _⟩⟩

instance (l : ℝ) : Add (BeamDeflection l) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_add]
  exact Submodule.add_mem _ u.mem_firstOrderL v.mem_firstOrderL⟩⟩

instance (l : ℝ) : Neg (BeamDeflection l) := ⟨fun u ↦ ⟨-u.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_neg]
  exact Submodule.neg_mem _ u.mem_firstOrderL⟩⟩

instance (l : ℝ) : Sub (BeamDeflection l) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_sub]
  exact Submodule.sub_mem _ u.mem_firstOrderL v.mem_firstOrderL⟩⟩

instance (l : ℝ) : SMul ℕ (BeamDeflection l) := ⟨fun n u ↦ ⟨n • u.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ n (Wkp.firstOrderL 1 u.toWkp)]
  exact Submodule.smul_mem _ (n : ℝ) u.mem_firstOrderL⟩⟩

instance (l : ℝ) : SMul ℤ (BeamDeflection l) := ⟨fun z u ↦ ⟨z • u.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℝ z (Wkp.firstOrderL 1 u.toWkp)]
  exact Submodule.smul_mem _ (z : ℝ) u.mem_firstOrderL⟩⟩

instance (l : ℝ) : SMul ℝ (BeamDeflection l) := ⟨fun c u ↦ ⟨c • u.toWkp, by
  rw [← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply, map_smul]
  exact Submodule.smul_mem _ c u.mem_firstOrderL⟩⟩

instance (l : ℝ) : AddCommGroup (BeamDeflection l) :=
  Function.Injective.addCommGroup BeamDeflection.toWkp
    (fun _ _ h ↦ BeamDeflection.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (l : ℝ) : Module ℝ (BeamDeflection l) :=
  Function.Injective.module ℝ
    { toFun := BeamDeflection.toWkp
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BeamDeflection.ext h)
    (fun _ _ ↦ rfl)

@[simp] theorem BeamDeflection.toWkp_zero (l : ℝ) : (0 : BeamDeflection l).toWkp = 0 := rfl
@[simp] theorem BeamDeflection.toWkp_add {l : ℝ} (u v : BeamDeflection l) :
    (u + v).toWkp = u.toWkp + v.toWkp := rfl
@[simp] theorem BeamDeflection.toWkp_neg {l : ℝ} (u : BeamDeflection l) :
    (-u).toWkp = -u.toWkp := rfl
@[simp] theorem BeamDeflection.toWkp_sub {l : ℝ} (u v : BeamDeflection l) :
    (u - v).toWkp = u.toWkp - v.toWkp := rfl
@[simp] theorem BeamDeflection.toWkp_smul {l : ℝ} (c : ℝ) (u : BeamDeflection l) :
    (c • u).toWkp = c • u.toWkp := rfl

/-- Linear equivalence identifying `BeamDeflection l` with the submodule `h2ZeroOneSubmodule l`. -/
def BeamDeflection.toSubmoduleEquiv (l : ℝ) :
    BeamDeflection l ≃ₗ[ℝ] ↥(h2ZeroOneSubmodule l) where
  toFun u := ⟨u.toWkp, (mem_h2ZeroOneSubmodule_iff u.toWkp).2 u.mem⟩
  invFun w := ⟨w.1, (mem_h2ZeroOneSubmodule_iff w.1).1 w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma norm_apply_one_eq_norm (A : ℝ →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · simpa only [ContinuousLinearMap.apply_apply, norm_one, mul_one] using A.le_opNorm (1 : ℝ)
  · refine A.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    have hv : A v = v • A 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
    rw [hv, norm_smul, ContinuousLinearMap.apply_apply, mul_comm]

/-- The weak second derivative `u'' ∈ L^2(0, l)` of a simply supported beam deflection
`u ∈ \overset{\circ}{H}^2(0, l)`. -/
def BeamDeflection.secondDeriv {l : ℝ} (u : BeamDeflection l) : L2Interval l :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 l))
    (Wkp.iteratedGradient 1 u.toWkp)

/-- Definitional formula for `BeamDeflection.secondDeriv`. -/
theorem BeamDeflection.secondDeriv_def {l : ℝ} (u : BeamDeflection l) :
    u.secondDeriv =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo 0 l))
        (Wkp.iteratedGradient 1 u.toWkp) := (rfl)

/-- Almost everywhere on `(0, l)`, `u.secondDeriv x = Wkp.iteratedGradient 1 u.toWkp x 1`. -/
theorem BeamDeflection.secondDeriv_ae {l : ℝ} (u : BeamDeflection l) :
    (u.secondDeriv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun x ↦ Wkp.iteratedGradient 1 u.toWkp x 1 := by
  rw [BeamDeflection.secondDeriv_def]
  simpa only [ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
      (μ := volume.restrict (Ioo 0 l)) (p := 2) (Wkp.iteratedGradient 1 u.toWkp)

@[simp]
theorem BeamDeflection.secondDeriv_zero (l : ℝ) :
    (0 : BeamDeflection l).secondDeriv = 0 := by
  simp only [BeamDeflection.secondDeriv, BeamDeflection.toWkp_zero, ← Wkp.iteratedGradientL_apply,
    map_zero]

@[simp]
theorem BeamDeflection.secondDeriv_add {l : ℝ} (u v : BeamDeflection l) :
    (u + v).secondDeriv = u.secondDeriv + v.secondDeriv := by
  simp only [BeamDeflection.secondDeriv, BeamDeflection.toWkp_add, ← Wkp.iteratedGradientL_apply,
    map_add]

@[simp]
theorem BeamDeflection.secondDeriv_neg {l : ℝ} (u : BeamDeflection l) :
    (-u).secondDeriv = -u.secondDeriv := by
  simp only [BeamDeflection.secondDeriv, BeamDeflection.toWkp_neg, ← Wkp.iteratedGradientL_apply,
    map_neg]

@[simp]
theorem BeamDeflection.secondDeriv_sub {l : ℝ} (u v : BeamDeflection l) :
    (u - v).secondDeriv = u.secondDeriv - v.secondDeriv := by
  simp only [BeamDeflection.secondDeriv, BeamDeflection.toWkp_sub, ← Wkp.iteratedGradientL_apply,
    map_sub]

@[simp]
theorem BeamDeflection.secondDeriv_smul {l : ℝ} (c : ℝ) (u : BeamDeflection l) :
    (c • u).secondDeriv = c • u.secondDeriv := by
  simp only [BeamDeflection.secondDeriv, BeamDeflection.toWkp_smul, ← Wkp.iteratedGradientL_apply,
    map_smul]

/-- The `L^2` norm of `u.secondDeriv` equals the `L^2` norm of `Wkp.iteratedGradient 1 u.toWkp`. -/
theorem BeamDeflection.norm_secondDeriv_eq_norm_iteratedGradient {l : ℝ}
    (u : BeamDeflection l) :
    ‖u.secondDeriv‖ = ‖Wkp.iteratedGradient 1 u.toWkp‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable u.secondDeriv)
    (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u.toWkp)) ?_)
  filter_upwards [u.secondDeriv_ae] with x hx
  rw [hx]
  exact norm_apply_one_eq_norm (Wkp.iteratedGradient 1 u.toWkp x)

/-- Taking the second derivative `u ↦ u''` is injective on `BeamDeflection l` for every `l : ℝ`. -/
theorem BeamDeflection.secondDeriv_injective (l : ℝ) :
    Function.Injective (BeamDeflection.secondDeriv (l := l)) := by
  intro u v h
  have hsub : (u - v).secondDeriv = 0 := by rw [BeamDeflection.secondDeriv_sub, h, sub_self]
  rcases lt_or_ge 0 l with hl | hnl
  · have hgrad : Wkp.iteratedGradient 1 (u - v).toWkp = 0 := by
      rw [← norm_eq_zero, ← BeamDeflection.norm_secondDeriv_eq_norm_iteratedGradient, hsub,
        norm_zero]
    have hlow : ‖Wkp.lowerOrder 1 (u - v).toWkp‖ ≤ 0 := by
      have hbd := Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule hl (u - v).toWkp (u - v).mem
      rw [hgrad, norm_zero, mul_zero] at hbd
      exact hbd
    have h0 : (u - v).toWkp = 0 := by
      apply Wkp.ext_lowerOrder 1
      rw [norm_le_zero_iff.mp hlow, ← Wkp.lowerOrderL_apply, map_zero]
    exact sub_eq_zero.mp (BeamDeflection.ext h0)
  · apply BeamDeflection.ext
    apply Wkp.ext 2
    apply Lp.ext
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact False.elim ((not_lt.mpr hnl) (hx.1.trans hx.2))

@[no_expose] instance (l : ℝ) : InnerProductSpace.Core ℝ (BeamDeflection l) where
  inner u v := ⟪u.secondDeriv, v.secondDeriv⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  add_left u v w := by simp [inner_add_left]
  smul_left u v c := by simp [real_inner_smul_left]
  definite u h := by
    apply BeamDeflection.secondDeriv_injective l
    exact ((inner_self_eq_zero (E := L2Interval l)).mp h).trans
      (BeamDeflection.secondDeriv_zero l).symm

instance (l : ℝ) : NormedAddCommGroup (BeamDeflection l) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance (l : ℝ) : InnerProductSpace ℝ (BeamDeflection l) :=
  InnerProductSpace.ofCore _

/-- Definitional formula for the inner product on `BeamDeflection l`. -/
theorem BeamDeflection.inner_def {l : ℝ} (u v : BeamDeflection l) :
    ⟪u, v⟫_ℝ = ⟪u.secondDeriv, v.secondDeriv⟫_ℝ := (rfl)

/-- Norm formula on `BeamDeflection l`. -/
theorem BeamDeflection.norm_def {l : ℝ} (u : BeamDeflection l) :
    ‖u‖ = ‖u.secondDeriv‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), RCLike.re_to_real, BeamDeflection.inner_def,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Integral formula for the inner product on `BeamDeflection l`. -/
theorem BeamDeflection.inner_eq_setIntegral {l : ℝ} (u v : BeamDeflection l) :
    ⟪u, v⟫_ℝ = ∫ x in Ioo 0 l, u.secondDeriv x * v.secondDeriv x := by
  rw [BeamDeflection.inner_def, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- Integral formula for the squared norm on `BeamDeflection l`. -/
theorem BeamDeflection.norm_sq_eq_setIntegral {l : ℝ} (u : BeamDeflection l) :
    ‖u‖ ^ 2 = ∫ x in Ioo 0 l, ‖u.secondDeriv x‖ ^ 2 := by
  rw [BeamDeflection.norm_def, Lp.integral_norm_sq_eq_norm_sq u.secondDeriv]

/-- The second-derivative map as a linear isometry `BeamDeflection l →ₗᵢ[ℝ] L2Interval l`. -/
def BeamDeflection.secondDerivLI (l : ℝ) : BeamDeflection l →ₗᵢ[ℝ] L2Interval l where
  toFun := BeamDeflection.secondDeriv
  map_add' := BeamDeflection.secondDeriv_add
  map_smul' := BeamDeflection.secondDeriv_smul
  norm_map' u := (BeamDeflection.norm_def u).symm

@[simp]
theorem BeamDeflection.secondDerivLI_apply {l : ℝ} (u : BeamDeflection l) :
    BeamDeflection.secondDerivLI l u = u.secondDeriv := (rfl)

/-- For `0 < l`, taking the weak second derivative defines an isometric isomorphism
`\overset{\circ}{H}^2(0, l) ≃ₗᵢ[ℝ] L^2(0, l)`. -/
def BeamDeflection.secondDerivEquiv {l : ℝ} (hl : 0 < l) :
    BeamDeflection l ≃ₗᵢ[ℝ] L2Interval l :=
  { LinearEquiv.ofBijective (BeamDeflection.secondDerivLI l).toLinearMap
      ⟨BeamDeflection.secondDeriv_injective l, fun g ↦ by
        obtain ⟨u, hu_mem, hu_ae⟩ :=
          Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
            (a := 0) (b := l) (p := 2) (by norm_num) hl (Lp.memLp g)
        rw [Wkp.firstOrder_one] at hu_mem
        refine ⟨⟨u, hu_mem⟩, ?_⟩
        apply Lp.ext
        exact (BeamDeflection.secondDeriv_ae ⟨u, hu_mem⟩).trans hu_ae⟩ with
    norm_map' u := (BeamDeflection.norm_def u).symm }

@[simp]
theorem BeamDeflection.secondDerivEquiv_apply {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    BeamDeflection.secondDerivEquiv hl u = u.secondDeriv := (rfl)

@[simp]
theorem BeamDeflection.secondDeriv_secondDerivEquiv_symm {l : ℝ} (hl : 0 < l)
    (g : L2Interval l) :
    ((BeamDeflection.secondDerivEquiv hl).symm g).secondDeriv = g :=
  (BeamDeflection.secondDerivEquiv hl).apply_symm_apply g

instance (l : ℝ) : SecondCountableTopology (BeamDeflection l) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (BeamDeflection.secondDerivLI l).isometry.isEmbedding.secondCountableTopology

instance (l : ℝ) : CompleteSpace (BeamDeflection l) := by
  rcases lt_or_ge 0 l with hl | hnl
  · exact (BeamDeflection.secondDerivEquiv hl).toIsometryEquiv.completeSpace
  · have hsub : Subsingleton (BeamDeflection l) := ⟨fun u v ↦ by
      apply BeamDeflection.secondDeriv_injective l
      apply Lp.ext
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact False.elim ((not_lt.mpr hnl) (hx.1.trans hx.2))⟩
    infer_instance

/-- For `0 < l`, `L2Interval l` is infinite-dimensional. -/
theorem L2Interval.not_finiteDimensional {l : ℝ} (hl : 0 < l) :
    ¬ FiniteDimensional ℝ (L2Interval l) := by
  intro hfin
  let n : ℕ := Module.finrank ℝ (L2Interval l) + 1
  let δ : ℝ := l / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ_pos : 0 < δ := div_pos hl hn_pos
  let S : Fin n → Set ℝ := fun i ↦ Ioo (i.1 * δ) ((i.1 + 1) * δ)
  have hS_meas (i : Fin n) : MeasurableSet (S i) := measurableSet_Ioo
  have hS_sub (i : Fin n) : S i ⊆ Ioo 0 l := fun x hx ↦ by
    have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    have hi1 : (i.1 + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hmul0 : 0 ≤ (i.1 : ℝ) * δ := mul_nonneg hi0 hδ_pos.le
    have hmul1 : (i.1 + 1 : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hi1 hδ_pos.le
    have hnd : (n : ℝ) * δ = l := by dsimp [δ]; exact mul_div_cancel₀ l hn_pos.ne'
    exact ⟨lt_of_le_of_lt hmul0 hx.1, lt_of_lt_of_le hx.2 (hmul1.trans_eq hnd)⟩
  have hS_fin (i : Fin n) : (volume.restrict (Ioo 0 l)) (S i) ≠ ⊤ := by
    rw [Measure.restrict_apply (hS_meas i), inter_eq_self_of_subset_left (hS_sub i),
      Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hS_pos (i : Fin n) : 0 < (volume.restrict (Ioo 0 l)) (S i) := by
    rw [Measure.restrict_apply (hS_meas i), inter_eq_self_of_subset_left (hS_sub i),
      Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  let v : Fin n → L2Interval l := fun i ↦ indicatorConstLp 2 (hS_meas i) (hS_fin i) (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : ⇑(∑ j : Fin n, c j • v j) =ᵐ[volume.restrict (Ioo 0 l)] 0 :=
      hc ▸ Lp.coeFn_zero ℝ 2 _
    have hae : ∀ j : Fin n, (v j : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        (S j).indicator (fun _ ↦ (1 : ℝ)) := fun j ↦ indicatorConstLp_coeFn
    have hsum_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 l),
        ∑ j : Fin n, c j * (S j).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ c j • v j),
        ae_all_iff.2 fun j ↦ Lp.coeFn_smul (c j) (v j),
        ae_all_iff.2 hae, hzero] with x hsum hsmul hvs hx0
      simp only [Pi.zero_apply] at hx0
      rw [hsum] at hx0
      rw [← hx0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsmul j, Pi.smul_apply, hvs j, smul_eq_mul]
    have hdisj : ∀ j : Fin n, j ≠ i → Disjoint (S j) (S i) := fun j hij ↦ by
      rw [Set.disjoint_left]
      intro x hxj hxi
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (j.1 + 1 : ℝ) ≤ i.1 := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        have hm : (j.1 + 1 : ℝ) * δ ≤ i.1 * δ := mul_le_mul_of_nonneg_right hle hδ_pos.le
        linarith [hxj.2, hxi.1]
      · have hle : (i.1 + 1 : ℝ) ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
        have hm : (i.1 + 1 : ℝ) * δ ≤ j.1 * δ := mul_le_mul_of_nonneg_right hle hδ_pos.le
        linarith [hxi.2, hxj.1]
    have hSi_pos' : volume (S i) ≠ 0 := by
      have h1 := hS_pos i
      rwa [Measure.restrict_apply (hS_meas i), inter_eq_self_of_subset_left (hS_sub i),
        pos_iff_ne_zero] at h1
    have hSi_ae : (ae (volume.restrict (S i))).NeBot :=
      ae_neBot.mpr (by simpa [Measure.restrict_restrict (hS_meas i)] using hSi_pos')
    have hrest := ae_restrict_of_ae_restrict_of_subset (hS_sub i) hsum_ae
    obtain ⟨x, hxsum, hxmem⟩ := (hrest.and (ae_restrict_mem (hS_meas i))).exists
    have hterm : ∑ j : Fin n, c j * (S j).indicator (fun _ ↦ (1 : ℝ)) x = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hxmem]
      · intro j _ hij
        simp [Set.disjoint_right.mp (hdisj j hij) hxmem]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hterm ▸ hxsum
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, n] at hcard
  omega

/-- For `0 < l`, `BeamDeflection l` is infinite-dimensional. -/
theorem BeamDeflection.not_finiteDimensional {l : ℝ} (hl : 0 < l) :
    ¬ FiniteDimensional ℝ (BeamDeflection l) := by
  intro hfin
  exact L2Interval.not_finiteDimensional hl
    ((BeamDeflection.secondDerivEquiv hl).toLinearEquiv.finiteDimensional)


end

end DeflectionSpace

end Papers.arxiv_2105_08439

end
