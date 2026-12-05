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

public import Papers.arxiv_2110_15920.AtmosphericEuler

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Atmospheric Euler Entropy Variables, Strict Convexity, and State Recovery (`arXiv:2110.15920v2`)

Convex mathematical entropy, geopotential-shifted Tadmor bridge, strict convexity, Fréchet
gradient identity for the entropy variables, and explicit bijective state recovery from Section 3.2
of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 554–601).

## Main declarations

- `Papers.arxiv_2110_15920`: `atmosEntropy`, `atmosEntropyFlux`, `atmosInvTemp`,
  `atmosEntropyVars`, `atmosConsToEulerShift`, `isOpen_atmosAdmissibleSet`,
  `convex_atmosAdmissibleSet`, `atmosEntropy_eq_tadmorEntropy`, `strictConvexOn_atmosEntropy`,
  `isEntropyVarsAt_atmos`, `atmosConsOfEntropyVars`, `atmosConsOfEntropyVars_mem_admissible`,
  `atmosEntropyVars_atmosConsOfEntropyVars`, `atmosEntropyVars_four_neg`,
  `atmosConsOfEntropyVars_atmosEntropyVars`, `atmosEntropyVarsEquiv`,
  `notMem_range_atmosEntropyVars_of_nonneg`.

## Source correspondence (`blesdg.tex`, ll. 554–601)

- Eqs. (16)–(17), (18a–e), (19a–e) (Sec. 3.2): `atmosEntropy`, `atmosEntropyFlux`,
  `strictConvexOn_atmosEntropy`, `atmosInvTemp`, `atmosEntropyVars`, `isEntropyVarsAt_atmos`,
  `atmosConsOfEntropyVars`, `atmosEntropyVarsEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology
open scoped Matrix

noncomputable section

/-! ### 4. Convex Mathematical Entropy, Shifted Tadmor Bridge, and Entropy Variables -/

section EntropyAndVariables

/-- Convex mathematical entropy `η(q, x) = -ρ s / (γ - 1)` for atmospheric Euler. -/
def atmosEntropy (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -q 0 * atmosSpecificEntropy γ (φ x) q / (γ - 1)

theorem atmosEntropy_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropy γ φ q x = -q 0 * atmosSpecificEntropy γ (φ x) q / (γ - 1) := rfl

/-- Mathematical entropy flux `ζ_j(q, x) = u_j η(q, x)` in direction `j : Fin 3`. -/
def atmosEntropyFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (q : Fin 5 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  atmosVelocity q j * atmosEntropy γ φ q x

theorem atmosEntropyFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (q : Fin 5 → ℝ)
    (x : Fin 3 → ℝ) :
    atmosEntropyFlux γ φ j q x = atmosVelocity q j * atmosEntropy γ φ q x := rfl

/-- Inverse temperature `b = ρ / (2 p)`. -/
def atmosInvTemp (γ φx : ℝ) (q : Fin 5 → ℝ) : ℝ := q 0 / (2 * atmosPressure γ φx q)

theorem atmosInvTemp_def (γ φx : ℝ) (q : Fin 5 → ℝ) :
    atmosInvTemp γ φx q = q 0 / (2 * atmosPressure γ φx q) := rfl

/-- Positivity of `atmosInvTemp` on `atmosAdmissibleSet φx` for `1 < γ`. -/
theorem atmosInvTemp_pos {γ φx : ℝ} (hγ : 1 < γ) {q : Fin 5 → ℝ}
    (hq : q ∈ atmosAdmissibleSet φx) : 0 < atmosInvTemp γ φx q :=
  div_pos (mem_atmosAdmissibleSet_iff.mp hq).1 (mul_pos two_pos (atmosPressure_pos hγ hq))

/-- Explicit entropy variables `β(q, x) = ∂η/∂q` for the atmospheric Euler equations. -/
def atmosEntropyVars (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    Fin 5 → ℝ :=
  let φx := φ x
  let s := atmosSpecificEntropy γ φx q
  let u := atmosVelocity q
  let b := atmosInvTemp γ φx q
  ![(γ - s) / (γ - 1) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 2 * φx) * b,
    2 * b * u 0, 2 * b * u 1, 2 * b * u 2, -2 * b]

theorem atmosEntropyVars_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ φ q x =
      let φx := φ x
      let s := atmosSpecificEntropy γ φx q
      let u := atmosVelocity q
      let b := atmosInvTemp γ φx q
      ![(γ - s) / (γ - 1) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 2 * φx) * b,
        2 * b * u 0, 2 * b * u 1, 2 * b * u 2, -2 * b] := rfl

@[simp, grind =]
theorem atmosEntropyVars_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ φ q x 0 =
      (γ - atmosSpecificEntropy γ (φ x) q) / (γ - 1) -
        ((∑ i : Fin 3, atmosVelocity q i ^ 2) - 2 * φ x) * atmosInvTemp γ (φ x) q := by
  rw [atmosEntropyVars_def]; simp [Fin.sum_univ_three, add_assoc]

@[simp, grind =]
theorem atmosEntropyVars_momIdx (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    atmosEntropyVars γ φ q x (momIdx i) = 2 * atmosInvTemp γ (φ x) q * atmosVelocity q i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem atmosEntropyVars_four (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ φ q x 4 = -2 * atmosInvTemp γ (φ x) q := rfl

/-- Linear equivalence `q ↦ (ρ, m, E - ρ φx)` shifting out the geopotential energy. -/
def atmosConsToEulerShift (φx : ℝ) :
    (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun q := (q 0, WithLp.toLp 2 (fun i : Fin 3 ↦ q (momIdx i)), q 4 - q 0 * φx)
  map_add' q₁ q₂ := Prod.ext rfl (Prod.ext (by ext i; simp) (by simp; ring))
  map_smul' c q := Prod.ext rfl (Prod.ext (by ext i; simp) (by simp; ring))
  invFun U := Fin.cons U.1 (Fin.snoc (fun i : Fin 3 ↦ U.2.1 i) (U.2.2 + U.1 * φx))
  left_inv q := by
    ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · dsimp only; rw [show (4 : Fin 5) = (Fin.last 3).succ by rfl, Fin.cons_succ, Fin.snoc_last]
      ring
    · dsimp only; rw [Fin.cons_succ, Fin.snoc_castSucc, ← momIdx_eq_castSucc_succ]
  right_inv U := by
    rcases U with ⟨ρ, m, E⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i; dsimp only; rw [momIdx_eq_castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
    · dsimp only; rw [show (4 : Fin 5) = (Fin.last 3).succ by rfl, Fin.cons_succ, Fin.snoc_last]
      simp

theorem atmosConsToEulerShift_def (φx : ℝ) (q : Fin 5 → ℝ) :
    atmosConsToEulerShift φx q =
      (q 0, WithLp.toLp 2 (fun i : Fin 3 ↦ q (momIdx i)), q 4 - q 0 * φx) := rfl

@[simp, grind =]
theorem atmosConsToEulerShift_fst (φx : ℝ) (q : Fin 5 → ℝ) :
    (atmosConsToEulerShift φx q).1 = q 0 := rfl

@[simp, grind =]
theorem atmosConsToEulerShift_momentum (φx : ℝ) (q : Fin 5 → ℝ) (i : Fin 3) :
    (atmosConsToEulerShift φx q).2.1 i = q (momIdx i) := rfl

@[simp, grind =]
theorem atmosConsToEulerShift_energy (φx : ℝ) (q : Fin 5 → ℝ) :
    (atmosConsToEulerShift φx q).2.2 = q 4 - q 0 * φx := rfl

@[simp, grind =]
theorem atmosConsToEulerShift_symm_apply (φx : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    (atmosConsToEulerShift φx).symm U =
      Fin.cons U.1 (Fin.snoc (fun i : Fin 3 ↦ U.2.1 i) (U.2.2 + U.1 * φx)) := rfl

private lemma norm_sq_toLp_three (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Exact pressure bridge across `atmosConsToEulerShift`. -/
theorem eulerPressureOfCons_atmosConsToEulerShift (γ φx : ℝ) (q : Fin 5 → ℝ) :
    CompressibleEuler.eulerPressureOfCons γ (atmosConsToEulerShift φx q) =
      atmosPressure γ φx q := by
  rw [CompressibleEuler.eulerPressureOfCons_def, atmosPressure_def, atmosConsToEulerShift_def,
    norm_sq_toLp_three]
  ring

/-- Exact admissibility bridge across `atmosConsToEulerShift`. -/
theorem mem_eulerAdmissibleSet_atmosConsToEulerShift (φx : ℝ) (q : Fin 5 → ℝ) :
    atmosConsToEulerShift φx q ∈ CompressibleEuler.eulerAdmissibleSet 3 ↔
      q ∈ atmosAdmissibleSet φx := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, mem_atmosAdmissibleSet_iff,
    atmosConsToEulerShift_def, norm_sq_toLp_three]

/-- Continuity of the linear shift `atmosConsToEulerShift φx`. -/
theorem continuous_atmosConsToEulerShift (φx : ℝ) : Continuous (atmosConsToEulerShift φx) :=
  LinearMap.continuous_of_finiteDimensional (atmosConsToEulerShift φx).toLinearMap

/-- `atmosAdmissibleSet φx` is an open subset of `Fin 5 → ℝ`. -/
theorem isOpen_atmosAdmissibleSet (φx : ℝ) : IsOpen (atmosAdmissibleSet φx) := by
  rw [show atmosAdmissibleSet φx =
      (atmosConsToEulerShift φx) ⁻¹' CompressibleEuler.eulerAdmissibleSet 3 from
    Set.ext fun q ↦ (mem_eulerAdmissibleSet_atmosConsToEulerShift φx q).symm]
  exact (CompressibleEuler.isOpen_eulerAdmissibleSet 3).preimage
    (continuous_atmosConsToEulerShift φx)

/-- `atmosAdmissibleSet φx` is a convex subset of `Fin 5 → ℝ`. -/
theorem convex_atmosAdmissibleSet (φx : ℝ) : Convex ℝ (atmosAdmissibleSet φx) := by
  rw [show atmosAdmissibleSet φx = (atmosConsToEulerShift φx : (Fin 5 → ℝ) →ₗ[ℝ] _) ⁻¹'
      CompressibleEuler.eulerAdmissibleSet 3 from
    Set.ext fun q ↦ (mem_eulerAdmissibleSet_atmosConsToEulerShift φx q).symm]
  exact (CompressibleEuler.convex_eulerAdmissibleSet 3).linear_preimage _

/-- On `atmosAdmissibleSet (φ x)` with `1 < γ`, `atmosEntropy` coincides with
`CompressibleEuler.tadmorEntropy γ 1 1` evaluated on `atmosConsToEulerShift (φ x) q`. -/
theorem atmosEntropy_eq_tadmorEntropy {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosEntropy γ φ q x =
      CompressibleEuler.tadmorEntropy γ 1 1 (atmosConsToEulerShift (φ x) q) := by
  rw [atmosEntropy_def, CompressibleEuler.tadmorEntropy_def, atmosConsToEulerShift_fst,
    eulerPressureOfCons_atmosConsToEulerShift, atmosSpecificEntropy_eq_thermoEntropy hγ hq]

/-- **Strict Convexity of Atmospheric Euler Entropy**: for `1 < γ`, `q ↦ atmosEntropy γ φ q x`
is strictly convex on the open convex set `atmosAdmissibleSet (φ x)`. -/
theorem strictConvexOn_atmosEntropy {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    StrictConvexOn ℝ (atmosAdmissibleSet (φ x)) (fun q ↦ atmosEntropy γ φ q x) := by
  refine ⟨convex_atmosAdmissibleSet (φ x), fun q₁ hq₁ q₂ hq₂ hne a b ha hb hab ↦ ?_⟩
  have hcomb : a • q₁ + b • q₂ ∈ atmosAdmissibleSet (φ x) :=
    convex_atmosAdmissibleSet (φ x) hq₁ hq₂ ha.le hb.le hab
  dsimp only
  rw [atmosEntropy_eq_tadmorEntropy hγ φ hcomb, atmosEntropy_eq_tadmorEntropy hγ φ hq₁,
    atmosEntropy_eq_tadmorEntropy hγ φ hq₂, map_add, map_smul, map_smul]
  exact (CompressibleEuler.strictConvexOn_tadmorEntropy (d := 3) (γ := γ) (ρRef := 1)
    (pRef := 1) hγ zero_lt_one zero_lt_one).2
    ((mem_eulerAdmissibleSet_atmosConsToEulerShift (φ x) q₁).mpr hq₁)
    ((mem_eulerAdmissibleSet_atmosConsToEulerShift (φ x) q₂).mpr hq₂)
    (fun h ↦ hne ((atmosConsToEulerShift (φ x)).injective h)) ha hb hab

/-- Continuous linear equivalence form of `atmosConsToEulerShift`. -/
def atmosConsToEulerShiftCLM (φx : ℝ) :
    (Fin 5 → ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :=
  { toLinearMap := (atmosConsToEulerShift φx).toLinearMap
    cont := continuous_atmosConsToEulerShift φx }

@[simp, grind =]
theorem atmosConsToEulerShiftCLM_apply (φx : ℝ) (q : Fin 5 → ℝ) :
    atmosConsToEulerShiftCLM φx q = atmosConsToEulerShift φx q := rfl

/-- Geopotential-shifted Tadmor entropy variables pair identically with `atmosEntropyVars`. -/
theorem consInner_tadmorEntropyVar_shift_eq_dotProduct {γ : ℝ} (hγ : 1 < γ)
    (φ : (Fin 3 → ℝ) → ℝ) {q : Fin 5 → ℝ} {x : Fin 3 → ℝ}
    (hq : q ∈ atmosAdmissibleSet (φ x)) (v : Fin 5 → ℝ) :
    CompressibleEuler.consInner
        (CompressibleEuler.tadmorEntropyVar γ 1 1 (atmosConsToEulerShift (φ x) q))
        (atmosConsToEulerShift (φ x) v) =
      atmosEntropyVars γ φ q x ⬝ᵥ v := by
  have hρ : q 0 ≠ 0 := (mem_atmosAdmissibleSet_iff.mp hq).1.ne'
  have hp : atmosPressure γ (φ x) q ≠ 0 := (atmosPressure_pos hγ hq).ne'
  have hs := atmosSpecificEntropy_eq_thermoEntropy hγ hq
  rw [CompressibleEuler.consInner_def, CompressibleEuler.tadmorEntropyVar_fst,
    CompressibleEuler.tadmorEntropyVar_momentum, CompressibleEuler.tadmorEntropyVar_energy,
    atmosConsToEulerShift_fst, atmosConsToEulerShift_energy,
    eulerPressureOfCons_atmosConsToEulerShift, ← hs, PiLp.inner_apply, dotProduct_fin5,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [atmosConsToEulerShift_momentum, CompressibleEuler.velocityOfCons_apply,
    atmosConsToEulerShift_fst, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    atmosEntropyVars_zero, atmosEntropyVars_momIdx, atmosEntropyVars_four, atmosVelocity_apply,
    atmosInvTemp_def, Fin.sum_univ_three]
  field_simp [hp, hρ]; ring

/-- On `atmosAdmissibleSet (φ x)` for
`1 < γ`, `atmosEntropyVars γ φ q x` is the Fréchet gradient of `q' ↦ atmosEntropy γ φ q' x`. -/
theorem isEntropyVarsAt_atmos {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ) {q : Fin 5 → ℝ}
    {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    IsEntropyVarsAt (atmosEntropy γ φ) (atmosEntropyVars γ φ) q x := by
  rw [isEntropyVarsAt_iff]
  have hU := (mem_eulerAdmissibleSet_atmosConsToEulerShift (φ x) q).mpr hq
  have hcomp := (CompressibleEuler.hasFDerivAt_tadmorEntropy (d := 3) (γ := γ) (ρRef := 1)
    (pRef := 1) hγ zero_lt_one zero_lt_one hU).comp q (atmosConsToEulerShiftCLM (φ x)).hasFDerivAt
  have hev : (fun q' ↦ CompressibleEuler.tadmorEntropy γ 1 1
      (atmosConsToEulerShiftCLM (φ x) q')) =ᶠ[𝓝 q] (fun q' ↦ atmosEntropy γ φ q' x) := by
    filter_upwards [(isOpen_atmosAdmissibleSet (φ x)).mem_nhds hq] with q' hq'
    rw [atmosConsToEulerShiftCLM_apply, atmosEntropy_eq_tadmorEntropy hγ φ hq']
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, CompressibleEuler.consInnerCLM_apply,
    dotProductCLM_apply, atmosConsToEulerShiftCLM_apply]
  exact consInner_tadmorEntropyVar_shift_eq_dotProduct hγ φ hq v

end EntropyAndVariables

/-! ### 5. Inverse Recovery and Entropy-Variable Equivalence -/

section InverseRecovery

/-- Inverse mapping recovering conservative state `q = (ρ, ρ u₁, ρ u₂, ρ u₃, ρ e)ᵀ` from
entropy variables `β` with `β 4 < 0`, using inverse temperature `b = -β 4 / 2`. -/
def atmosConsOfEntropyVars (γ φx : ℝ) (β : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let b := -β 4 / 2
  let u : Fin 3 → ℝ := fun i ↦ β (momIdx i) / (2 * b)
  let uSq := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
  let e := 1 / ((γ - 1) * (2 * b)) + uSq / 2 + φx
  let ρ := (2 * b * Real.exp ((γ - 1) * (-β 0 + (2 * φx - uSq) * b) + γ)) ^ (-1 / (γ - 1))
  ![ρ, ρ * u 0, ρ * u 1, ρ * u 2, ρ * e]

theorem atmosConsOfEntropyVars_def (γ φx : ℝ) (β : Fin 5 → ℝ) :
    atmosConsOfEntropyVars γ φx β =
      let b := -β 4 / 2
      let u : Fin 3 → ℝ := fun i ↦ β (momIdx i) / (2 * b)
      let uSq := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
      let e := 1 / ((γ - 1) * (2 * b)) + uSq / 2 + φx
      let ρ := (2 * b * Real.exp ((γ - 1) * (-β 0 + (2 * φx - uSq) * b) + γ)) ^ (-1 / (γ - 1))
      ![ρ, ρ * u 0, ρ * u 1, ρ * u 2, ρ * e] := rfl

@[simp, grind =]
theorem atmosConsOfEntropyVars_zero (γ φx : ℝ) (β : Fin 5 → ℝ) :
    atmosConsOfEntropyVars γ φx β 0 =
      ((-β 4) * Real.exp ((γ - 1) * (-β 0 + (2 * φx -
        ((β 1 / (-β 4)) ^ 2 + (β 2 / (-β 4)) ^ 2 + (β 3 / (-β 4)) ^ 2)) * (-β 4 / 2)) + γ)) ^
        (-1 / (γ - 1)) := by
  rw [atmosConsOfEntropyVars_def]; simp [show 2 * (-β 4 / 2) = -β 4 by ring]

@[simp, grind =]
theorem atmosConsOfEntropyVars_momIdx (γ φx : ℝ) (β : Fin 5 → ℝ) (i : Fin 3) :
    atmosConsOfEntropyVars γ φx β (momIdx i) =
      atmosConsOfEntropyVars γ φx β 0 * (β (momIdx i) / (-β 4)) := by
  fin_cases i <;> simp [atmosConsOfEntropyVars_def, show 2 * (-β 4 / 2) = -β 4 by ring]

@[simp, grind =]
theorem atmosConsOfEntropyVars_four (γ φx : ℝ) (β : Fin 5 → ℝ) :
    atmosConsOfEntropyVars γ φx β 4 =
      atmosConsOfEntropyVars γ φx β 0 *
        (1 / ((γ - 1) * (-β 4)) +
          ((β 1 / (-β 4)) ^ 2 + (β 2 / (-β 4)) ^ 2 + (β 3 / (-β 4)) ^ 2) / 2 + φx) := by
  simp [atmosConsOfEntropyVars_def, show 2 * (-β 4 / 2) = -β 4 by ring]

private lemma atmosConsOfEntropyVars_density_pos (γ φx : ℝ) {β : Fin 5 → ℝ} (hβ : β 4 < 0) :
    0 < atmosConsOfEntropyVars γ φx β 0 := by
  rw [atmosConsOfEntropyVars_zero]
  exact Real.rpow_pos_of_pos (mul_pos (neg_pos.mpr hβ) (Real.exp_pos _)) _

private lemma atmosConsOfEntropyVars_internalEnergy {γ φx : ℝ} (hγ : 1 < γ) {β : Fin 5 → ℝ}
    (hβ : β 4 < 0) :
    atmosConsOfEntropyVars γ φx β 4 - atmosConsOfEntropyVars γ φx β 0 * φx -
        (∑ i : Fin 3, atmosConsOfEntropyVars γ φx β (momIdx i) ^ 2) /
          (2 * atmosConsOfEntropyVars γ φx β 0) =
      atmosConsOfEntropyVars γ φx β 0 / ((γ - 1) * (-β 4)) := by
  have hρ := atmosConsOfEntropyVars_density_pos γ φx hβ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  simp_rw [atmosConsOfEntropyVars_momIdx]
  rw [atmosConsOfEntropyVars_four, Fin.sum_univ_three]
  simp only [momIdx_zero, momIdx_one, momIdx_two]
  field_simp [hρ.ne', hβ.ne, hγ1.ne']; ring

/-- Recovered conservative states from `β 4 < 0` belong to `atmosAdmissibleSet φx` for `1 < γ`. -/
theorem atmosConsOfEntropyVars_mem_admissible {γ φx : ℝ} (hγ : 1 < γ) {β : Fin 5 → ℝ}
    (hβ : β 4 < 0) : atmosConsOfEntropyVars γ φx β ∈ atmosAdmissibleSet φx := by
  have hρ := atmosConsOfEntropyVars_density_pos γ φx hβ
  rw [mem_atmosAdmissibleSet_iff, atmosConsOfEntropyVars_internalEnergy hγ hβ]
  exact ⟨hρ, div_pos hρ (mul_pos (sub_pos.mpr hγ) (neg_pos.mpr hβ))⟩

private lemma atmosPressure_atmosConsOfEntropyVars {γ φx : ℝ} (hγ : 1 < γ) {β : Fin 5 → ℝ}
    (hβ : β 4 < 0) :
    atmosPressure γ φx (atmosConsOfEntropyVars γ φx β) =
      atmosConsOfEntropyVars γ φx β 0 / (-β 4) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [atmosPressure_def,
    show 2⁻¹ * (∑ i : Fin 3, atmosConsOfEntropyVars γ φx β (momIdx i) ^ 2) /
        atmosConsOfEntropyVars γ φx β 0 =
      (∑ i : Fin 3, atmosConsOfEntropyVars γ φx β (momIdx i) ^ 2) /
        (2 * atmosConsOfEntropyVars γ φx β 0) by ring,
    atmosConsOfEntropyVars_internalEnergy hγ hβ]
  field_simp [hγ1.ne']

/-- Right inverse: for `1 < γ` and `β 4 < 0`, `atmosEntropyVars` recovers `β`. -/
theorem atmosEntropyVars_atmosConsOfEntropyVars {γ : ℝ} (hγ : 1 < γ) (φx : ℝ)
    {β : Fin 5 → ℝ} (hβ : β 4 < 0) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ (fun _ ↦ φx) (atmosConsOfEntropyVars γ φx β) x = β := by
  have hρ := atmosConsOfEntropyVars_density_pos γ φx hβ
  have h2b : 0 < -β 4 := neg_pos.mpr hβ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hp := atmosPressure_atmosConsOfEntropyVars (φx := φx) hγ hβ
  have hb : atmosInvTemp γ φx (atmosConsOfEntropyVars γ φx β) = -β 4 / 2 := by
    rw [atmosInvTemp_def, hp]; field_simp [hρ.ne', h2b.ne']
  have hu : ∀ i : Fin 3, atmosVelocity (atmosConsOfEntropyVars γ φx β) i = β (momIdx i) / (-β 4) :=
    fun i ↦ by rw [atmosVelocity_apply, atmosConsOfEntropyVars_momIdx]; field_simp [hρ.ne']
  have hpow : atmosConsOfEntropyVars γ φx β 0 ^ (1 - γ) =
      (-β 4) * Real.exp ((γ - 1) * (-β 0 + (2 * φx -
        ((β 1 / (-β 4)) ^ 2 + (β 2 / (-β 4)) ^ 2 + (β 3 / (-β 4)) ^ 2)) * (-β 4 / 2)) + γ) := by
    have hA : 0 < (-β 4) * Real.exp ((γ - 1) * (-β 0 + (2 * φx -
        ((β 1 / (-β 4)) ^ 2 + (β 2 / (-β 4)) ^ 2 + (β 3 / (-β 4)) ^ 2)) * (-β 4 / 2)) + γ) :=
      mul_pos h2b (Real.exp_pos _)
    rw [atmosConsOfEntropyVars_zero, ← Real.rpow_mul hA.le,
      show (-1 / (γ - 1)) * (1 - γ) = 1 by field_simp [hγ1.ne']; ring, Real.rpow_one]
  have hs : atmosSpecificEntropy γ φx (atmosConsOfEntropyVars γ φx β) =
      (γ - 1) * (-β 0 + (2 * φx -
        ((β 1 / (-β 4)) ^ 2 + (β 2 / (-β 4)) ^ 2 + (β 3 / (-β 4)) ^ 2)) * (-β 4 / 2)) + γ := by
    rw [atmosSpecificEntropy_def, hp,
      show (atmosConsOfEntropyVars γ φx β 0 / (-β 4)) /
            (atmosConsOfEntropyVars γ φx β 0 ^ γ) =
          atmosConsOfEntropyVars γ φx β 0 ^ (1 - γ) / (-β 4) by
        rw [Real.rpow_sub hρ, Real.rpow_one]; ring,
      hpow, mul_div_cancel_left₀ _ h2b.ne', Real.log_exp]
  refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · rw [atmosEntropyVars_zero, Fin.sum_univ_three, hu 0, hu 1, hu 2, hb, hs]
    simp only [momIdx_zero, momIdx_one, momIdx_two]; field_simp [hγ1.ne']; ring
  · rw [atmosEntropyVars_momIdx, hu i, hb]; field_simp [hβ.ne]
  · rw [atmosEntropyVars_four, hb]; ring

/-- Every admissible state has strictly negative fifth entropy variable `β 4 < 0` when `1 < γ`. -/
theorem atmosEntropyVars_four_neg {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosEntropyVars γ φ q x 4 < 0 := by
  rw [atmosEntropyVars_four]; linarith [atmosInvTemp_pos hγ hq]

/-- Left inverse: for `1 < γ` and `q ∈ atmosAdmissibleSet φx`, `atmosConsOfEntropyVars` recovers
`q` from `atmosEntropyVars`. -/
theorem atmosConsOfEntropyVars_atmosEntropyVars {γ φx : ℝ} (hγ : 1 < γ) {q : Fin 5 → ℝ}
    (hq : q ∈ atmosAdmissibleSet φx) (x : Fin 3 → ℝ) :
    atmosConsOfEntropyVars γ φx (atmosEntropyVars γ (fun _ ↦ φx) q x) = q := by
  have hρ : 0 < q 0 := (mem_atmosAdmissibleSet_iff.mp hq).1
  have hp : 0 < atmosPressure γ φx q := atmosPressure_pos hγ hq
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hneg4 : -(atmosEntropyVars γ (fun _ ↦ φx) q x 4) = q 0 / atmosPressure γ φx q := by
    rw [atmosEntropyVars_four, atmosInvTemp_def]; ring
  have hu : ∀ i : Fin 3,
      atmosEntropyVars γ (fun _ ↦ φx) q x (momIdx i) /
        (-(atmosEntropyVars γ (fun _ ↦ φx) q x 4)) = q (momIdx i) / q 0 := fun i ↦ by
    rw [atmosEntropyVars_momIdx, hneg4, atmosVelocity_apply, atmosInvTemp_def]
    field_simp [hρ.ne', hp.ne']
  have hrec0 : atmosConsOfEntropyVars γ φx (atmosEntropyVars γ (fun _ ↦ φx) q x) 0 = q 0 := by
    rw [atmosConsOfEntropyVars_zero, ← momIdx_zero, ← momIdx_one, ← momIdx_two, hneg4]
    simp_rw [← hneg4, hu, atmosEntropyVars_zero, Fin.sum_univ_three]
    simp only [atmosVelocity_apply, momIdx_zero, momIdx_one, momIdx_two, atmosInvTemp_def]
    have hexp_arg : (γ - 1) * (-((γ - atmosSpecificEntropy γ φx q) / (γ - 1) -
          ((q 1 / q 0) ^ 2 + (q 2 / q 0) ^ 2 + (q 3 / q 0) ^ 2 - 2 * φx) *
            (q 0 / (2 * atmosPressure γ φx q))) +
          (2 * φx - ((q 1 / q 0) ^ 2 + (q 2 / q 0) ^ 2 + (q 3 / q 0) ^ 2)) *
            (q 0 / atmosPressure γ φx q / 2)) + γ =
        atmosSpecificEntropy γ φx q := by field_simp [hγ1.ne', hρ.ne', hp.ne']; ring
    rw [hneg4, hexp_arg, atmosSpecificEntropy_def,
      Real.exp_log (div_pos hp (Real.rpow_pos_of_pos hρ γ)),
      show (q 0 / atmosPressure γ φx q) * (atmosPressure γ φx q / q 0 ^ γ) = q 0 ^ (1 - γ) by
        rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp [hρ.ne', hp.ne'],
      ← Real.rpow_mul hρ.le,
      show (1 - γ) * (-1 / (γ - 1)) = 1 by field_simp [hγ1.ne']; ring, Real.rpow_one]
  refine fin5_ext hrec0 (fun i ↦ ?_) ?_
  · rw [atmosConsOfEntropyVars_momIdx, hrec0, hu i, mul_div_cancel₀ _ hρ.ne']
  · rw [atmosConsOfEntropyVars_four, hrec0, ← momIdx_zero, ← momIdx_one, ← momIdx_two]
    simp_rw [hu]
    rw [hneg4, atmosPressure_def, Fin.sum_univ_three]
    simp only [momIdx_zero, momIdx_one, momIdx_two]
    field_simp [hγ1.ne', hρ.ne', hp.ne']; ring

/-- Explicit bijection between `atmosAdmissibleSet φx` and `{β : Fin 5 → ℝ // β 4 < 0}` for
`1 < γ`. -/
def atmosEntropyVarsEquiv {γ : ℝ} (hγ : 1 < γ) (φx : ℝ) (x : Fin 3 → ℝ) :
    {q : Fin 5 → ℝ // q ∈ atmosAdmissibleSet φx} ≃ {β : Fin 5 → ℝ // β 4 < 0} where
  toFun q := ⟨atmosEntropyVars γ (fun _ ↦ φx) q.1 x, atmosEntropyVars_four_neg hγ _ q.2⟩
  invFun β := ⟨atmosConsOfEntropyVars γ φx β.1, atmosConsOfEntropyVars_mem_admissible hγ β.2⟩
  left_inv q := Subtype.ext (atmosConsOfEntropyVars_atmosEntropyVars hγ q.2 x)
  right_inv β := Subtype.ext (atmosEntropyVars_atmosConsOfEntropyVars hγ φx β.2 x)

@[simp, grind =]
theorem atmosEntropyVarsEquiv_apply {γ : ℝ} (hγ : 1 < γ) (φx : ℝ) (x : Fin 3 → ℝ)
    (q : {q : Fin 5 → ℝ // q ∈ atmosAdmissibleSet φx}) :
    (atmosEntropyVarsEquiv hγ φx x q).1 = atmosEntropyVars γ (fun _ ↦ φx) q.1 x := rfl

@[simp, grind =]
theorem atmosEntropyVarsEquiv_symm_apply {γ : ℝ} (hγ : 1 < γ) (φx : ℝ) (x : Fin 3 → ℝ)
    (β : {β : Fin 5 → ℝ // β 4 < 0}) :
    ((atmosEntropyVarsEquiv hγ φx x).symm β).1 = atmosConsOfEntropyVars γ φx β.1 := rfl

/-- Any `β` with `0 ≤ β 4` lies outside the image of `atmosAdmissibleSet (φ x)`. -/
theorem notMem_range_atmosEntropyVars_of_nonneg {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) {β : Fin 5 → ℝ} (hβ : 0 ≤ β 4) :
    ∀ q ∈ atmosAdmissibleSet (φ x), atmosEntropyVars γ φ q x ≠ β := fun q hq heq ↦ by
  have hneg := atmosEntropyVars_four_neg hγ φ hq; rw [heq] at hneg; linarith

end InverseRecovery

end

end Papers.arxiv_2110_15920
