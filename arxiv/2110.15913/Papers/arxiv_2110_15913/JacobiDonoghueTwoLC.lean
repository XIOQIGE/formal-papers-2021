module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.DonoghueTwoLC
public import Papers.arxiv_2110_15913.JacobiFriedrichsSpectrum
public import Papers.arxiv_2110_15913.JacobiNormalizedSol
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Papers.arxiv_2110_15913.JacobiRightLimits
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Donoghue $m$-Functions for the Jacobi Operator: Regular and Two-Limit-Circle Case

This module formalizes Subsection 5.1 (`main.tex` lines 1185–1243) of Gesztesy, Piorkowski, and
Stanfill (`arXiv:2110.15913v1`) under standard Lean axioms, covering the regular and
two-limit-circle parameter regime `α, β ∈ (-1, 1)`:

1. **Canonical `dom(jacobiMaxOp α β)` lifts of `φ_{0,α,β}(z, ·)` and `θ_{0,α,β}(z, ·)`** and
   nonvanishing `\wti φ_{0,α,β}(z, 1) ≠ 0` for all `z ∈ ρ(T_{0,0,α,β})`.
2. **Explicit Hypothesis 3.1 basis solutions `(6.16)`** (`jacobiU1`, `jacobiU2`), their piecewise
   Frobenius forms across `β ∈ (-1, 0)`, `β = 0`, `β ∈ (0, 1)`, identification with `slTwoLCU1` and
   `slTwoLCU2`, closed-form endpoint derivatives `\wti u_j'(z, ∓1)`, and Theorem 3.2 instantiation
   for all separated and coupled Jacobi self-adjoint extensions `T_{A,B,α,β}`.
3. **Krein–von Neumann extensions `(6.18)`** across all five strictly positive parameter regimes:
   explicit `SL(2, ℝ)` matrix `jacobiKreinMat α β` (`1 / Γ(0) = 0`), identification
   `IsKreinVonNeumannExtension`, `0 ∈ σ(T_{0, R_{K,α,β}})`, `(3.25)` formula for `K_{0, R_K}(z)`,
   Theorem 3.2 `(ii)` Donoghue $m$-operator formula, and Nevanlinna–Herglotz property.
4. **Remaining four nonnegative cases `α, β ∈ [0, 1)`** (`main.tex` lines 1239–1242):
   `0 ∈ σ(T_{F,α,β})` and non-strict-positivity of `jacobiMinOp α β`.

## Formalization notes

All five Krein–von Neumann matrices in `(5.17)` (`\lb{6.18}`, `main.tex` lines
1219–1235) and all piecewise branches of `(5.15)` (`\lb{6.16}`, `main.tex` lines 1193–1206) are
exact.
-/

public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap MatrixGroups NNReal
  Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Lifting `φ_{0,α,β}(z)` and `θ_{0,α,β}(z)` to `dom(jacobiMaxOp α β)` -/

/-- For `α, β ∈ (-1, 1)` and every `z ∈ ℂ`, `jacobiPhi0 α β z` belongs to
`L²((-1, 1); r_{α,β} dx)`. -/
theorem memLp_jacobiPhi0_twoLC {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    MemLp (jacobiPhi0 α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe (-1) 1
  have hLC_L := (isLimitCircleAtLeft_jacobi_iff α β).mpr hβ
  have hLC_R := (isLimitCircleAtRight_jacobi_iff α β).mpr hα
  have hsol := isSLQuasiSol_jacobiPhi0 α β z
  exact (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight (jacobiHyp2_1 α β)
    (hoo ▸ (contDiffOn_jacobiPhi0 α β z).continuousOn)).mpr
      ⟨hLC_L z _ _ hsol, hLC_R z _ _ hsol⟩

/-- For `α, β ∈ (-1, 1)` and every `z ∈ ℂ`, `jacobiTheta0 α β z` belongs to
`L²((-1, 1); r_{α,β} dx)`. -/
theorem memLp_jacobiTheta0_twoLC {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    MemLp (jacobiTheta0 α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe (-1) 1
  have hLC_L := (isLimitCircleAtLeft_jacobi_iff α β).mpr hβ
  have hLC_R := (isLimitCircleAtRight_jacobi_iff α β).mpr hα
  have hsol := isSLQuasiSol_jacobiTheta0 α hβ z
  exact (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight (jacobiHyp2_1 α β)
    (hoo ▸ (contDiffOn_jacobiTheta0 α β z).continuousOn)).mpr
      ⟨hLC_L z _ _ hsol, hLC_R z _ _ hsol⟩

private lemma mem_jacobiMaxOp_of_quasiSol {α β : ℝ} (z : ℂ) {u : ℝ → ℂ}
    (hmem : MemLp u 2 (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)))
    (hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
      (jacobiR α β) u (fun x ↦ (jacobiP α β x : ℂ) * deriv u x) (fun x ↦ z * u x)) :
    ∃ hdom : hmem.toLp u ∈ (jacobiMaxOp α β).domain,
      jacobiMaxOp α β ⟨hmem.toLp u, hdom⟩ = z • hmem.toLp u := by
  let U : jacobiHilbert α β := hmem.toLp u
  have hsol' : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
      (jacobiR α β) u (fun x ↦ (jacobiP α β x : ℂ) * deriv u x)
      ((z • U : jacobiHilbert α β) : ℝ → ℂ) :=
    hsol.congr_rhs (jacobiHyp2_1 α β) (by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul z U] with t ht1 ht2
      rw [ht2, Pi.smul_apply, smul_eq_mul, ht1])
  have hdom : U ∈ (jacobiMaxOp α β).domain :=
    (mem_slMaxOp_domain_iff (jacobiHyp2_1 α β) U).mpr
      ⟨u, fun x ↦ (jacobiP α β x : ℂ) * deriv u x, z • U, hsol', hmem.coeFn_toLp.symm⟩
  exact ⟨hdom, slMaxOp_apply_eq_of_isSLQuasiSol (jacobiHyp2_1 α β)
    (g := (⟨U, hdom⟩ : (slMaxOp (jacobiHyp2_1 α β)).domain)) hsol' hmem.coeFn_toLp.symm⟩

/-- Canonical lift of `jacobiPhi0 α β z` into `(slMaxOp (jacobiHyp2_1 α β)).domain` for
`α, β ∈ (-1, 1)`. -/
def jacobiPhi0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    (slMaxOp (jacobiHyp2_1 α β)).domain :=
  ⟨(memLp_jacobiPhi0_twoLC hα hβ z).toLp (jacobiPhi0 α β z),
    (mem_jacobiMaxOp_of_quasiSol z (memLp_jacobiPhi0_twoLC hα hβ z)
      (isSLQuasiSol_jacobiPhi0 α β z)).choose⟩

/-- Canonical lift of `jacobiTheta0 α β z` into `(slMaxOp (jacobiHyp2_1 α β)).domain` for
`α, β ∈ (-1, 1)`. -/
def jacobiTheta0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    (slMaxOp (jacobiHyp2_1 α β)).domain :=
  ⟨(memLp_jacobiTheta0_twoLC hα hβ z).toLp (jacobiTheta0 α β z),
    (mem_jacobiMaxOp_of_quasiSol z (memLp_jacobiTheta0_twoLC hα hβ z)
      (isSLQuasiSol_jacobiTheta0 α hβ z)).choose⟩

/-- Pointwise a.e. equality `(jacobiPhi0Dom hα hβ z : ℝ → ℂ) =ᵐ jacobiPhi0 α β z`. -/
theorem coeFn_jacobiPhi0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    ((jacobiPhi0Dom hα hβ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiPhi0 α β z :=
  (memLp_jacobiPhi0_twoLC hα hβ z).coeFn_toLp

/-- Pointwise a.e. equality `(jacobiTheta0Dom hα hβ z : ℝ → ℂ) =ᵐ jacobiTheta0 α β z`. -/
theorem coeFn_jacobiTheta0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    ((jacobiTheta0Dom hα hβ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiTheta0 α β z :=
  (memLp_jacobiTheta0_twoLC hα hβ z).coeFn_toLp

/-- Eigenvalue action and all four generalized endpoint boundary values of `jacobiPhi0Dom`. -/
theorem slMaxOp_and_bcVal_jacobiPhi0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
    let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
    slMaxOp h (jacobiPhi0Dom hα hβ z) = z • (jacobiPhi0Dom hα hβ z : jacobiHilbert α β) ∧
    bcVal1Left h v₂ (jacobiPhi0Dom hα hβ z) = 0 ∧
    bcVal2Left h v₁ (jacobiPhi0Dom hα hβ z) = 1 ∧
    bcVal1Right h v₂ (jacobiPhi0Dom hα hβ z) = jacobiWronskTildePos α β (jacobiPhi0 α β z) ∧
    bcVal2Right h v₁ (jacobiPhi0Dom hα hβ z) =
      jacobiWronskTildePrimePos α β (jacobiPhi0 α β z) := by
  intro h v₁ v₂
  have hc1 : ContDiffOn ℝ 1 (jacobiPhi0 α β z) (Set.Ioo (-1) 1) :=
    (contDiffOn_jacobiPhi0 α β z).of_le le_top
  have hae := (coeFn_jacobiPhi0Dom hα hβ z).symm
  obtain ⟨hL1, hL2⟩ :=
    (bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ (jacobiPhi0Dom hα hβ z)).1 hc1 hae
  obtain ⟨hR1, hR2⟩ :=
    (bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ (jacobiPhi0Dom hα hβ z)).1 hc1 hae
  exact ⟨(mem_jacobiMaxOp_of_quasiSol z (memLp_jacobiPhi0_twoLC hα hβ z)
      (isSLQuasiSol_jacobiPhi0 α β z)).choose_spec,
    hL1.trans (jacobiWronskTildeNeg_jacobiPhi0 α hβ z),
    hL2.trans (jacobiWronskTildePrimeNeg_jacobiPhi0 α hβ z), hR1, hR2⟩

/-- Eigenvalue action and all four generalized endpoint boundary values of `jacobiTheta0Dom`. -/
theorem slMaxOp_and_bcVal_jacobiTheta0Dom {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
    let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
    slMaxOp h (jacobiTheta0Dom hα hβ z) = z • (jacobiTheta0Dom hα hβ z : jacobiHilbert α β) ∧
    bcVal1Left h v₂ (jacobiTheta0Dom hα hβ z) = 1 ∧
    bcVal2Left h v₁ (jacobiTheta0Dom hα hβ z) = 0 ∧
    bcVal1Right h v₂ (jacobiTheta0Dom hα hβ z) = jacobiWronskTildePos α β (jacobiTheta0 α β z) ∧
    bcVal2Right h v₁ (jacobiTheta0Dom hα hβ z) =
      jacobiWronskTildePrimePos α β (jacobiTheta0 α β z) := by
  intro h v₁ v₂
  have hc1 : ContDiffOn ℝ 1 (jacobiTheta0 α β z) (Set.Ioo (-1) 1) :=
    (contDiffOn_jacobiTheta0 α β z).of_le le_top
  have hae := (coeFn_jacobiTheta0Dom hα hβ z).symm
  obtain ⟨hL1, hL2⟩ :=
    (bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ (jacobiTheta0Dom hα hβ z)).1 hc1 hae
  obtain ⟨hR1, hR2⟩ :=
    (bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ (jacobiTheta0Dom hα hβ z)).1 hc1 hae
  exact ⟨(mem_jacobiMaxOp_of_quasiSol z (memLp_jacobiTheta0_twoLC hα hβ z)
      (isSLQuasiSol_jacobiTheta0 α hβ z)).choose_spec,
    hL1.trans (jacobiWronskTildeNeg_jacobiTheta0 α hβ z),
    hL2.trans (jacobiWronskTildePrimeNeg_jacobiTheta0 α hβ z), hR1, hR2⟩

/-- For every `z ∈ ρ(T_{0,0,α,β})`, `\wti φ_{0,α,β}(z, 1) ≠ 0` (otherwise `φ_{0,α,β}(z, ·)` would
be a nonzero eigenfunction of `T_{0,0,α,β}` at eigenvalue `z`). -/
theorem jacobiWronskTildePos_jacobiPhi0_ne_zero {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) {z : ℂ}
    (hz : z ∈ (slSepExt (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ)
      (jacobiTwoLCFrame2 hα hβ) 0 0).resolventSet) :
    jacobiWronskTildePos α β (jacobiPhi0 α β z) ≠ 0 := by
  intro h0
  let h := jacobiHyp2_1 α β
  let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
  let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
  let T₀ := slSepExt h v₁ v₂ 0 0
  let φ : (slMaxOp h).domain := jacobiPhi0Dom hα hβ z
  obtain ⟨hop, hL1, hL2, hR1, _⟩ := slMaxOp_and_bcVal_jacobiPhi0Dom hα hβ z
  have hmem_T₀ : (φ : jacobiHilbert α β) ∈ T₀.domain :=
    (mem_slSepExt_zero_domain_of_mem h v₁ v₂ φ).mpr ⟨hL1, hR1.trans h0⟩
  have hT₀_op : T₀ ⟨φ.1, hmem_T₀⟩ = z • (φ : jacobiHilbert α β) :=
    (slSepExt_apply_eq h v₁ v₂ 0 0 ⟨φ.1, hmem_T₀⟩).trans hop
  have hφ_val : (φ : jacobiHilbert α β) = 0 :=
    congrArg Subtype.val (T₀.eq_zero_of_apply_eq_smul hz ⟨φ.1, hmem_T₀⟩ hT₀_op)
  have hφ_zero : φ = 0 := Subtype.ext hφ_val
  change bcVal2Left h v₁ φ = 1 at hL2
  rw [hφ_zero, bcVal2Left_zero] at hL2
  exact zero_ne_one hL2

/-! ### 2. Hypothesis 3.1 Basis Solutions `(6.16)` and Theorem 3.2 Instantiation -/

/-- Explicit pointwise Jacobi solution `u_{1,α,β}(z, x) = φ_{0,α,β}(z, x) / \wti φ_{0,α,β}(z, 1)`
from `(6.16)`. -/
@[expose] def jacobiU1 (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  jacobiPhi0 α β z x / jacobiWronskTildePos α β (jacobiPhi0 α β z)

/-- Definitional unfolding of `jacobiU1`. -/
theorem jacobiU1_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiU1 α β z x = jacobiPhi0 α β z x / jacobiWronskTildePos α β (jacobiPhi0 α β z) := rfl

/-- Explicit pointwise Jacobi solution
`u_{2,α,β}(z, x) = θ_{0,α,β}(z, x) - (\wti θ_{0,α,β}(z, 1) / \wti φ_{0,α,β}(z, 1)) φ_{0,α,β}(z, x)`
from `(6.16)`. -/
@[expose] def jacobiU2 (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  jacobiTheta0 α β z x -
    (jacobiWronskTildePos α β (jacobiTheta0 α β z) /
      jacobiWronskTildePos α β (jacobiPhi0 α β z)) * jacobiPhi0 α β z x

/-- Definitional unfolding of `jacobiU2`. -/
theorem jacobiU2_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiU2 α β z x =
      jacobiTheta0 α β z x -
        (jacobiWronskTildePos α β (jacobiTheta0 α β z) /
          jacobiWronskTildePos α β (jacobiPhi0 α β z)) * jacobiPhi0 α β z x := rfl

/-- **Piecewise Frobenius formulas `(6.16)`** (`main.tex` lines 1193–1207) for `jacobiU1` and
`jacobiU2` across `β ∈ (-1, 0)`, `β = 0`, and `β ∈ (0, 1)`. -/
theorem jacobiU1_and_U2_piecewise {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) (x : ℝ) :
    (β < 0 →
      jacobiU1 α β z x =
        jacobiY2Neg α β z x / jacobiWronskTildePos α β (jacobiY2Neg α β z) ∧
      jacobiU2 α β z x =
        jacobiY1Neg α β z x -
          (jacobiWronskTildePos α β (jacobiY1Neg α β z) /
            jacobiWronskTildePos α β (jacobiY2Neg α β z)) * jacobiY2Neg α β z x) ∧
    (0 ≤ β →
      jacobiU1 α β z x =
        jacobiY1Neg α β z x / jacobiWronskTildePos α β (jacobiY1Neg α β z)) ∧
    (β = 0 →
      jacobiU2 α 0 z x =
        -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
          (jacobiY2ZeroNeg α z x -
            (jacobiWronskTildePos α 0 (jacobiY2ZeroNeg α z) /
              jacobiWronskTildePos α 0 (jacobiY1Neg α 0 z)) * jacobiY1Neg α 0 z x)) ∧
    (0 < β →
      jacobiU2 α β z x =
        (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          (jacobiY2Neg α β z x -
            (jacobiWronskTildePos α β (jacobiY2Neg α β z) /
              jacobiWronskTildePos α β (jacobiY1Neg α β z)) * jacobiY1Neg α β z x)) := by
  have h2_inv : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have h2_ne : (2 : ℂ) ^ (-((α : ℂ) + 1)) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at h2_inv; exact h2_inv.symm)
  refine ⟨fun hβ_neg ↦ ?_, fun hβ0 ↦ ?_, fun hβ_zero ↦ ?_, fun hβ_pos ↦ ?_⟩
  · set c : ℂ := -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)
    have hc : c ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero h2_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ_neg.ne)))
    rw [jacobiU1_def, jacobiU2_def, jacobiPhi0_of_neg α hβ_neg, jacobiTheta0_of_neg α hβ_neg,
      jacobiWronskTildePos_jacobiPhi0 hα hβ z, jacobiWronskTildePos_jacobiTheta0 hα hβ z,
      ite_eq_left_iff.mpr fun h ↦ absurd hβ_neg h, ite_eq_left_iff.mpr fun h ↦ absurd hβ_neg h]
    change (c * jacobiY2Neg α β z x) / (c * jacobiWronskTildePos α β (jacobiY2Neg α β z)) = _ ∧
      jacobiY1Neg α β z x -
        (jacobiWronskTildePos α β (jacobiY1Neg α β z) /
          (c * jacobiWronskTildePos α β (jacobiY2Neg α β z))) * (c * jacobiY2Neg α β z x) = _
    refine ⟨mul_div_mul_left _ _ hc, ?_⟩
    by_cases hw : jacobiWronskTildePos α β (jacobiY2Neg α β z) = 0
    · simp [hw]
    · field_simp [hc, hw]
  · rw [jacobiU1_def, jacobiPhi0_of_nonneg α hβ0, jacobiWronskTildePos_jacobiPhi0 hα hβ z,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ0.not_gt]
  · subst hβ_zero
    rw [jacobiU2_def, jacobiTheta0_zero α z, jacobiPhi0_of_nonneg α le_rfl z,
      jacobiWronskTildePos_jacobiTheta0 hα hβ z, jacobiWronskTildePos_jacobiPhi0 hα hβ z]
    simp only [lt_irrefl, ↓reduceIte]
    ring
  · rw [jacobiU2_def, jacobiTheta0_of_pos α hβ_pos z, jacobiPhi0_of_nonneg α hβ_pos.le z,
      jacobiWronskTildePos_jacobiTheta0 hα hβ z, jacobiWronskTildePos_jacobiPhi0 hα hβ z,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ_pos.not_gt,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hβ_pos.ne',
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ_pos.not_gt]
    ring

/-- **Identification of `slTwoLCU1` and `slTwoLCU2` with `(6.16)` and closed-form endpoint
derivatives** (`α, β ∈ (-1, 1)`, `z ∈ ρ(T_{0,0,α,β})`). -/
theorem slTwoLCU1_U2_and_primes_jacobi {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) {z : ℂ}
    (hz : z ∈ (slSepExt (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ)
      (jacobiTwoLCFrame2 hα hβ) 0 0).resolventSet) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
    let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
    let wφ := jacobiWronskTildePos α β (jacobiPhi0 α β z)
    let wφ' := jacobiWronskTildePrimePos α β (jacobiPhi0 α β z)
    let wθ := jacobiWronskTildePos α β (jacobiTheta0 α β z)
    let wθ' := jacobiWronskTildePrimePos α β (jacobiTheta0 α β z)
    slTwoLCU1 h v₁ v₂ z = wφ⁻¹ • jacobiPhi0Dom hα hβ z ∧
    slTwoLCU2 h v₁ v₂ z = jacobiTheta0Dom hα hβ z - (wθ / wφ) • jacobiPhi0Dom hα hβ z ∧
    ((slTwoLCU1 h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiU1 α β z ∧
    ((slTwoLCU2 h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiU2 α β z ∧
    slTwoLCU1PrimeA h v₁ v₂ z = wφ⁻¹ ∧
    slTwoLCU1PrimeB h v₁ v₂ z = wφ' / wφ ∧
    slTwoLCU2PrimeA h v₁ v₂ z = -(wθ / wφ) ∧
    slTwoLCU2PrimeB h v₁ v₂ z = wθ' - (wθ / wφ) * wφ' := by
  intro h v₁ v₂ wφ wφ' wθ wθ'
  have hv : IsRealSLBoundaryFrame h v₁ v₂ := isRealSLBoundaryFrame_jacobiTwoLCFrame hα hβ
  have hwφ : wφ ≠ 0 := jacobiWronskTildePos_jacobiPhi0_ne_zero hα hβ hz
  obtain ⟨hopφ, hL1φ, hL2φ, hR1φ, hR2φ⟩ := slMaxOp_and_bcVal_jacobiPhi0Dom hα hβ z
  obtain ⟨hopθ, hL1θ, hL2θ, hR1θ, hR2θ⟩ := slMaxOp_and_bcVal_jacobiTheta0Dom hα hβ z
  change bcVal1Left h v₂ _ = _ at hL1φ hL1θ
  change bcVal2Left h v₁ _ = _ at hL2φ hL2θ
  change bcVal1Right h v₂ _ = _ at hR1φ hR1θ
  change bcVal2Right h v₁ _ = _ at hR2φ hR2θ
  have hu1_eq : slTwoLCU1 h v₁ v₂ z = wφ⁻¹ • jacobiPhi0Dom hα hβ z := by
    symm
    refine eq_slTwoLCU1_of_slMaxOp_eq hv.1 hz ?_ ?_ ?_
    · rw [LinearPMap.map_smul, hopφ, Submodule.coe_smul, smul_comm]
    · rw [bcVal1Left_smul, hL1φ, mul_zero]
    · rw [bcVal1Right_smul, hR1φ]; exact inv_mul_cancel₀ hwφ
  have hu2_eq : slTwoLCU2 h v₁ v₂ z =
      jacobiTheta0Dom hα hβ z - (wθ / wφ) • jacobiPhi0Dom hα hβ z := by
    symm
    refine eq_slTwoLCU2_of_slMaxOp_eq hv.1 hz ?_ ?_ ?_
    · rw [LinearPMap.map_sub, LinearPMap.map_smul, hopθ, hopφ, Submodule.coe_sub,
        Submodule.coe_smul, smul_sub, smul_comm z (wθ / wφ)]
    · rw [bcVal1Left_sub, bcVal1Left_smul, hL1θ, hL1φ, mul_zero, sub_zero]
    · rw [bcVal1Right_sub, bcVal1Right_smul, hR1θ, hR1φ]
      change wθ - (wθ / wφ) * wφ = 0
      rw [div_mul_cancel₀ _ hwφ, sub_self]
  have hu1_ae : ((slTwoLCU1 h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiU1 α β z := by
    rw [hu1_eq]
    let φ_lp : jacobiHilbert α β := jacobiPhi0Dom hα hβ z
    filter_upwards [Lp.coeFn_smul wφ⁻¹ φ_lp, coeFn_jacobiPhi0Dom hα hβ z] with x h1 h2
    change (wφ⁻¹ • φ_lp : jacobiHilbert α β) x = _
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, jacobiU1_def, div_eq_inv_mul]
  have hu2_ae : ((slTwoLCU2 h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiU2 α β z := by
    rw [hu2_eq]
    let φ_lp : jacobiHilbert α β := jacobiPhi0Dom hα hβ z
    let θ_lp : jacobiHilbert α β := jacobiTheta0Dom hα hβ z
    filter_upwards [Lp.coeFn_sub θ_lp ((wθ / wφ) • φ_lp), Lp.coeFn_smul (wθ / wφ) φ_lp,
      coeFn_jacobiTheta0Dom hα hβ z, coeFn_jacobiPhi0Dom hα hβ z] with x h1 h2 h3 h4
    change (θ_lp - (wθ / wφ) • φ_lp : jacobiHilbert α β) x = _
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, jacobiU2_def]
  refine ⟨hu1_eq, hu2_eq, hu1_ae, hu2_ae, ?_, ?_, ?_, ?_⟩
  · rw [slTwoLCU1PrimeA_def, hu1_eq, bcVal2Left_smul, hL2φ, mul_one]
  · rw [slTwoLCU1PrimeB_def, hu1_eq, bcVal2Right_smul, hR2φ]; change wφ⁻¹ * wφ' = wφ' / wφ; ring
  · rw [slTwoLCU2PrimeA_def, hu2_eq, bcVal2Left_sub, bcVal2Left_smul, hL2θ, hL2φ, zero_sub,
      mul_one]
  · rw [slTwoLCU2PrimeB_def, hu2_eq, bcVal2Right_sub, bcVal2Right_smul, hR2θ, hR2φ]

/-- **Theorem 3.2 instantiated for all Jacobi self-adjoint extensions** (`α, β ∈ (-1, 1)`):
for every separated extension `T_{γ,δ,α,β}` and coupled extension `T_{φ,R,α,β}`, the Donoghue
$m$-operator `M_{T, 𝒩_i}^{Do}(z)` is analytic on `ℂ \ ℝ`, satisfies the strict Nevanlinna–Herglotz
lower bound `(1.4)`, and is given explicitly by Theorem 3.2 `(i)`–`(v)` via `(6.16)`. -/
theorem donoghueM_jacobiTwoLC_extensions {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
    let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
    let hv : IsRealSLBoundaryFrame h v₁ v₂ := isRealSLBoundaryFrame_jacobiTwoLCFrame hα hβ
    let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
      completeSpace_deficiencyPlus (dense_slMinOp_domain h)
    (∀ γ δ : ℝ, AnalyticOnNhd ℂ
        (donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h) (dense_slMinOp_domain h))
        {z : ℂ | z.im ≠ 0} ∧
      ∀ {z : ℂ}, 0 < z.im → ∀ ξ : (slMinOp h).deficiencyPlus,
        0 ≤ (⟪ξ, opIm (donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h)
          (dense_slMinOp_domain h) z) ξ⟫_ℂ).re) ∧
    (∀ φ : ℝ, ∀ R : SL(2, ℝ), AnalyticOnNhd ℂ
        (donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h))
        {z : ℂ | z.im ≠ 0} ∧
      ∀ {z : ℂ}, 0 < z.im → ∀ ξ : (slMinOp h).deficiencyPlus,
        0 ≤ (⟪ξ, opIm (donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h)
          (dense_slMinOp_domain h) z) ξ⟫_ℂ).re) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z =
        (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus -
          ∑ j : Fin 2, ∑ k : Fin 2,
            slTwoLCWMat h v₁ v₂ z j k •
              slDeficiencyRankOne h (slTwoLCBasisPlus hv k : jacobiHilbert α β)
                (slTwoLCBasisPlus hv j)) ∧
    (∀ {γ δ : ℝ}, γ ∈ Set.Ioo 0 Real.pi → δ ∈ Set.Ioo 0 Real.pi → ∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
          (I - z) • ∑ j : Fin 2, ∑ k : Fin 2, ∑ ℓ : Fin 2,
            ((slTwoLCKSepMat h v₁ v₂ γ δ z)⁻¹ j k * slTwoLCWKrMat h v₁ v₂ z ℓ k) •
              slDeficiencyRankOne h (slTwoLCUVec h v₁ v₂ (conj z) j : jacobiHilbert α β)
                (slTwoLCBasisPlus hv ℓ)) ∧
    (∀ φ : ℝ, ∀ {R : SL(2, ℝ)}, R 0 1 ≠ 0 → ∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
          (I - z) • ∑ j : Fin 2, ∑ k : Fin 2, ∑ ℓ : Fin 2,
            ((slTwoLCKCoupledMat h v₁ v₂ φ R z)⁻¹ j k * slTwoLCWKrMat h v₁ v₂ z ℓ k) •
              slDeficiencyRankOne h (slTwoLCUVec h v₁ v₂ (conj z) j : jacobiHilbert α β)
                (slTwoLCBasisPlus hv ℓ)) ∧
    (∀ {γ : ℝ}, γ ∈ Set.Ioo 0 Real.pi → ∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slSepExt h v₁ v₂ γ 0) (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
          ((z - I) / ((Real.cot γ : ℂ) + slTwoLCU2PrimeA h v₁ v₂ z)) •
            slDeficiencyRankOne h (slTwoLCU2 h v₁ v₂ (conj z) : jacobiHilbert α β)
              (∑ ℓ : Fin 2, slTwoLCWKrMat h v₁ v₂ z ℓ 1 • slTwoLCBasisPlus hv ℓ)) ∧
    (∀ {δ : ℝ}, δ ∈ Set.Ioo 0 Real.pi → ∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 δ) (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z -
          ((z - I) / ((Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z)) •
            slDeficiencyRankOne h (slTwoLCU1 h v₁ v₂ (conj z) : jacobiHilbert α β)
              (∑ ℓ : Fin 2, slTwoLCWKrMat h v₁ v₂ z ℓ 0 • slTwoLCBasisPlus hv ℓ)) ∧
    (∀ φ : ℝ, ∀ {R : SL(2, ℝ)}, R 0 1 = 0 → ∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z -
          ((z - I) / slTwoLCkPhiR h v₁ v₂ φ R z) •
            slDeficiencyRankOne h (slTwoLCUPhiR h v₁ v₂ φ R (conj z) : jacobiHilbert α β)
              (∑ ℓ : Fin 2,
                (Complex.exp (-I * φ) * (R 1 1 : ℂ) * slTwoLCWKrMat h v₁ v₂ z ℓ 1 +
                  slTwoLCWKrMat h v₁ v₂ z ℓ 0) • slTwoLCBasisPlus hv ℓ)) := by
  intro h v₁ v₂ hv _
  have hherg {A : jacobiHilbert α β →ₗ.[ℂ] jacobiHilbert α β} (hA : IsSelfAdjoint A)
      {z : ℂ} (hz : 0 < z.im) (ξ : (slMinOp h).deficiencyPlus) :
      0 ≤ (⟪ξ, opIm (donoghueMDeficiency A (slMinOp h)
        (dense_slMinOp_domain h) z) ξ⟫_ℂ).re := by
    have hge := im_donoghueM_div_im_ge hA (slMinOp h).deficiencyPlus hz.ne' ξ
    have hpos : 0 ≤ 2 * (‖z‖ ^ 2 + 1 + Real.sqrt ((‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2))⁻¹ *
        ‖ξ‖ ^ 2 := by positivity
    have hmul : 0 ≤ z.im⁻¹ * (⟪ξ, opIm (donoghueM A _ z) ξ⟫_ℂ).re := hpos.trans hge
    exact nonneg_of_mul_nonneg_right hmul (inv_pos.mpr hz)
  refine ⟨fun γ δ ↦ ⟨analyticOnNhd_donoghueM (isSelfAdjoint_slSepExt hv.1 γ δ) _,
      fun {z} hz ξ ↦ hherg (isSelfAdjoint_slSepExt hv.1 γ δ) hz ξ⟩,
    fun φ R ↦ ⟨analyticOnNhd_donoghueM (isSelfAdjoint_slCoupledExt hv.1 φ R) _,
      fun {z} hz ξ ↦ hherg (isSelfAdjoint_slCoupledExt hv.1 φ R) hz ξ⟩,
    fun {z} hz ↦ (donoghueMDeficiency_slSepExt_zero hv hz).2,
    fun {γ δ} hγ hδ {z} hz ↦ donoghueMDeficiency_slSepExt hv hγ hδ hz,
    fun φ {R} hR01 {z} hz ↦ donoghueMDeficiency_slCoupledExt_of_ne_zero hv φ hR01 hz,
    fun {γ} hγ {z} hz ↦ donoghueMDeficiency_slSepExt_right_zero hv hγ hz,
    fun {δ} hδ {z} hz ↦ donoghueMDeficiency_slSepExt_left_zero hv hδ hz,
    fun φ {R} hR01 {z} hz ↦ donoghueMDeficiency_slCoupledExt_of_eq_zero hv φ hR01 hz⟩

/-! ### 3. Krein–von Neumann Extensions `(6.18)` and Remaining Four Cases `α, β ∈ [0, 1)` -/

/-- The five strictly positive two-limit-circle Jacobi parameter regimes in `(6.18)`:
1. `α, β ∈ (-1, 0)`,
2. `α ∈ (-1, 0), β ∈ (0, 1)`,
3. `α ∈ (0, 1), β ∈ (-1, 0)`,
4. `α = 0, β ∈ (-1, 0)`,
5. `α ∈ (-1, 0), β = 0`. -/
@[expose] def IsStrictlyPositiveJacobiTwoLC (α β : ℝ) : Prop :=
  (α ∈ Set.Ioo (-1) 0 ∧ β ∈ Set.Ioo (-1) 0) ∨
  (α ∈ Set.Ioo (-1) 0 ∧ β ∈ Set.Ioo 0 1) ∨
  (α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo (-1) 0) ∨
  (α = 0 ∧ β ∈ Set.Ioo (-1) 0) ∨
  (α ∈ Set.Ioo (-1) 0 ∧ β = 0)

/-- Equivalence between `IsStrictlyPositiveJacobiTwoLC α β` and `α, β ∈ (-1, 1) ∧ (α < 0 ∨ β < 0)`.
-/
theorem isStrictlyPositiveJacobiTwoLC_iff (α β : ℝ) :
    IsStrictlyPositiveJacobiTwoLC α β ↔
      α ∈ Set.Ioo (-1) 1 ∧ β ∈ Set.Ioo (-1) 1 ∧ (α < 0 ∨ β < 0) := by
  unfold IsStrictlyPositiveJacobiTwoLC
  constructor
  · rintro (⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨rfl, hβ⟩ | ⟨hα, rfl⟩)
    · exact ⟨⟨hα.1, hα.2.trans zero_lt_one⟩, ⟨hβ.1, hβ.2.trans zero_lt_one⟩, Or.inl hα.2⟩
    · exact ⟨⟨hα.1, hα.2.trans zero_lt_one⟩, ⟨(by norm_num : (-1 : ℝ) < 0).trans hβ.1, hβ.2⟩,
        Or.inl hα.2⟩
    · exact ⟨⟨(by norm_num : (-1 : ℝ) < 0).trans hα.1, hα.2⟩, ⟨hβ.1, hβ.2.trans zero_lt_one⟩,
        Or.inr hβ.2⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨hβ.1, hβ.2.trans zero_lt_one⟩, Or.inr hβ.2⟩
    · exact ⟨⟨hα.1, hα.2.trans zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, Or.inl hα.2⟩
  · rintro ⟨hα, hβ, hneg⟩
    rcases lt_trichotomy α 0 with hα_lt | rfl | hα_gt
    · rcases lt_trichotomy β 0 with hβ_lt | rfl | hβ_gt
      · exact Or.inl ⟨⟨hα.1, hα_lt⟩, ⟨hβ.1, hβ_lt⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hα.1, hα_lt⟩, rfl⟩)))
      · exact Or.inr (Or.inl ⟨⟨hα.1, hα_lt⟩, ⟨hβ_gt, hβ.2⟩⟩)
    · rcases hneg with h0 | hβ_lt
      · exact absurd h0 (lt_irrefl 0)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hβ.1, hβ_lt⟩⟩)))
    · rcases hneg with hα_lt | hβ_lt
      · exact absurd hα_lt hα_gt.not_gt
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hα_gt, hα.2⟩, ⟨hβ.1, hβ_lt⟩⟩))

/-- Explicit `2 × 2` Krein–von Neumann coupling matrix `R_{K,α,β}` across all five parameter
regimes of `(6.18)` (`main.tex` lines 1219–1235), with `1 / Real.Gamma 0 = 0` natively in Lean. -/
@[expose] def jacobiKreinMat (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if α < 0 ∧ β < 0 then
    !![1, (2 : ℝ) ^ (-α - β - 1) * (Real.Gamma (-α) * Real.Gamma (-β) / Real.Gamma (-α - β));
       0, 1]
  else if α < 0 ∧ 0 < β then
    !![-(2 : ℝ) ^ (-α - β - 1) * (Real.Gamma (-α) * Real.Gamma (-β) / Real.Gamma (-α - β)), 1;
       -1, 0]
  else if 0 < α ∧ β < 0 then
    !![0, -1;
       1, (2 : ℝ) ^ (-α - β - 1) * (Real.Gamma (-α) * Real.Gamma (-β) / Real.Gamma (-α - β))]
  else if α = 0 ∧ β < 0 then
    !![0, -1;
       1, -(2 : ℝ) ^ (-β - 1) * (Real.eulerMascheroniConstant + Real.digamma (-β))]
  else
    !![(2 : ℝ) ^ (-α - 1) * (Real.eulerMascheroniConstant + Real.digamma (-α)), 1;
       -1, 0]

/-- `det(R_{K,α,β}) = 1` across all branches of `(6.18)`. -/
theorem det_jacobiKreinMat (α β : ℝ) : (jacobiKreinMat α β).det = 1 := by
  unfold jacobiKreinMat
  split_ifs <;> simp [Matrix.det_fin_two]

/-- `jacobiKreinMat α β` packaged as an element of `SL(2, ℝ)`. -/
@[expose] def jacobiKreinSL (α β : ℝ) : SL(2, ℝ) :=
  ⟨jacobiKreinMat α β, det_jacobiKreinMat α β⟩

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- In all five regimes of `(6.18)`, `R_{K,α,β}(0, 1) ≠ 0` (`R_{1,2} ≠ 0`). -/
theorem jacobiKreinMat_zero_one_ne_zero {α β : ℝ} (h : IsStrictlyPositiveJacobiTwoLC α β) :
    jacobiKreinMat α β 0 1 ≠ 0 := by
  unfold jacobiKreinMat
  rcases h with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨rfl, hβ⟩ | ⟨hα, rfl⟩
  · rw [ite_pos ⟨hα.2, hβ.2⟩]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [hα.2]))
        (Real.Gamma_pos_of_pos (by linarith [hβ.2])))
        (Real.Gamma_pos_of_pos (by linarith [hα.2, hβ.2])))).ne'
  · rw [ite_neg (by intro h; linarith [h.2, hβ.1]), ite_pos ⟨hα.2, hβ.1⟩]; norm_num
  · rw [ite_neg (by intro h; linarith [h.1, hα.1]), ite_neg (by intro h; linarith [h.1, hα.1]),
      ite_pos ⟨hα.1, hβ.2⟩]; norm_num
  · rw [ite_neg (by intro h; exact lt_irrefl 0 h.1), ite_neg (by intro h; exact lt_irrefl 0 h.1),
      ite_neg (by intro h; exact lt_irrefl 0 h.1), ite_pos ⟨rfl, hβ.2⟩]; norm_num
  · rw [ite_neg (by intro h; exact lt_irrefl 0 h.2), ite_neg (by intro h; exact lt_irrefl 0 h.2),
      ite_neg (by intro h; linarith [h.1, hα.2]), ite_neg (by intro h; linarith [h.1, hα.2])]
    norm_num

private lemma deriv_inv_Gamma_zero : deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) 0 = 1 := by
  have hfun : (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) =
      fun w : ℂ ↦ w * (Complex.Gamma (w + 1))⁻¹ := funext fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [Complex.Gamma_zero]
    · rw [Complex.Gamma_add_one w hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have hd1 := HasDerivAt.comp (0 : ℂ)
    (Complex.differentiable_one_div_Gamma (id (0 : ℂ) + 1)).hasDerivAt
    ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))
  have hd := (hasDerivAt_id (0 : ℂ)).mul hd1
  have hd' : HasDerivAt (fun w : ℂ ↦ w * (Complex.Gamma (w + 1))⁻¹) _ (0 : ℂ) := hd
  rw [hfun, hd'.deriv]
  simp [Complex.Gamma_one]

private lemma digammaPairDivGamma_zero_right (a : ℂ) :
    digammaPairDivGamma a 0 = -(Complex.Gamma a)⁻¹ := by
  rw [digammaPairDivGamma_apply, Complex.Gamma_zero, _root_.inv_zero, deriv_inv_Gamma_zero]
  ring

private lemma jacobiSigma_zero_eq_or_neg (α β : ℝ) :
    jacobiSigma α β 0 = ((1 + α + β : ℝ) : ℂ) ∨ jacobiSigma α β 0 = -((1 + α + β : ℝ) : ℂ) := by
  have hsq := jacobiSigma_sq α β 0
  rw [mul_zero, add_zero] at hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma gamma_prod_jacobiParamA_zero (α β μ ν : ℝ) :
    Complex.Gamma (jacobiParamA (μ : ℂ) (ν : ℂ) (jacobiSigma α β 0)) *
        Complex.Gamma (jacobiParamA (μ : ℂ) (ν : ℂ) (-jacobiSigma α β 0)) =
      Complex.Gamma (((1 + μ + ν + (1 + α + β)) / 2 : ℝ)) *
        Complex.Gamma (((1 + μ + ν - (1 + α + β)) / 2 : ℝ)) := by
  rcases jacobiSigma_zero_eq_or_neg α β with h | h
  · rw [h]; congr 2 <;> (simp only [jacobiParamA_apply]; push_cast; ring)
  · rw [h, neg_neg, mul_comm]; congr 2 <;> (simp only [jacobiParamA_apply]; push_cast; ring)

private lemma digammaPairDivGamma_jacobiParamA_zero (α β μ ν : ℝ) :
    digammaPairDivGamma (jacobiParamA (μ : ℂ) (ν : ℂ) (jacobiSigma α β 0))
        (jacobiParamA (μ : ℂ) (ν : ℂ) (-jacobiSigma α β 0)) =
      digammaPairDivGamma (((1 + μ + ν + (1 + α + β)) / 2 : ℝ))
        (((1 + μ + ν - (1 + α + β)) / 2 : ℝ)) := by
  rcases jacobiSigma_zero_eq_or_neg α β with h | h
  · rw [h]; congr 1 <;> (simp only [jacobiParamA_apply]; push_cast; ring)
  · rw [h, neg_neg, digammaPairDivGamma_symm]
    congr 1 <;> (simp only [jacobiParamA_apply]; push_cast; ring)

private lemma gamma_one_sub_eq_neg_mul {t : ℝ} (ht : t ≠ 0) :
    Complex.Gamma (1 - (t : ℂ)) = -(t : ℂ) * Complex.Gamma (-(t : ℂ)) := by
  have hne : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)
  simpa [show -(t : ℂ) + 1 = 1 - (t : ℂ) by ring] using Complex.Gamma_add_one (-(t : ℂ)) hne

private lemma two_cpow_ofReal_eq (q : ℝ) : (((2 : ℝ) ^ q : ℝ) : ℂ) = (2 : ℂ) ^ (q : ℂ) := by
  rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]

/-- **Evaluation of the right-endpoint fundamental matrix of `(θ_{0,α,β}(0), φ_{0,α,β}(0))` at
`x = +1`**: across all five regimes of `(6.18)`,
`[[\wti θ_0(0, 1), \wti φ_0(0, 1)], [\wti θ_0'(0, 1), \wti φ_0'(0, 1)]] = jacobiKreinMat α β`. -/
theorem jacobiRightFundMat_zero {α β : ℝ} (h : IsStrictlyPositiveJacobiTwoLC α β) :
    jacobiWronskTildePos α β (jacobiTheta0 α β 0) = (jacobiKreinMat α β 0 0 : ℂ) ∧
    jacobiWronskTildePos α β (jacobiPhi0 α β 0) = (jacobiKreinMat α β 0 1 : ℂ) ∧
    jacobiWronskTildePrimePos α β (jacobiTheta0 α β 0) = (jacobiKreinMat α β 1 0 : ℂ) ∧
    jacobiWronskTildePrimePos α β (jacobiPhi0 α β 0) = (jacobiKreinMat α β 1 1 : ℂ) := by
  obtain ⟨hα, hβ, _⟩ := (isStrictlyPositiveJacobiTwoLC_iff α β).mp h
  have hG1α : Complex.Gamma (1 + (α : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hr : 1 + α = -(m : ℝ) := by exact_mod_cast hm
      linarith [hα.1, Nat.cast_nonneg (α := ℝ) m]
  have hG1β : Complex.Gamma (1 + (β : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hr : 1 + β = -(m : ℝ) := by exact_mod_cast hm
      linarith [hβ.1, Nat.cast_nonneg (α := ℝ) m]
  have hGmα (hα0 : α ≠ 0) : Complex.Gamma (-(α : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hr : -α = -(m : ℝ) := by exact_mod_cast hm
      rcases eq_or_ne m 0 with rfl | hm0
      · push_cast at hr; exact hα0 (by linarith)
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        linarith [hα.2]
  have hGmβ (hβ0 : β ≠ 0) : Complex.Gamma (-(β : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hr : -β = -(m : ℝ) := by exact_mod_cast hm
      rcases eq_or_ne m 0 with rfl | hm0
      · push_cast at hr; exact hβ0 (by linarith)
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        linarith [hβ.2]
  have h2_cancel : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  have h2_comb : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ (-(β : ℂ)) =
      (((2 : ℝ) ^ (-α - β - 1) : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ two_ne_zero, two_cpow_ofReal_eq]
    congr 1; push_cast; ring
  have hgp_pos := gamma_prod_jacobiParamA_zero α β α β
  have hgp_mα := gamma_prod_jacobiParamA_zero α β (-α) β
  have hgp_mβ := gamma_prod_jacobiParamA_zero α β α (-β)
  have hgp_both := gamma_prod_jacobiParamA_zero α β (-α) (-β)
  rw [show (1 + α + β - (1 + α + β)) / 2 = (0 : ℝ) by ring, Complex.ofReal_zero,
    Complex.Gamma_zero, mul_zero] at hgp_pos
  rw [show (1 + -α + β + (1 + α + β)) / 2 = 1 + β by ring,
    show (1 + -α + β - (1 + α + β)) / 2 = -α by ring, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_neg] at hgp_mα
  rw [show (1 + α + -β + (1 + α + β)) / 2 = 1 + α by ring,
    show (1 + α + -β - (1 + α + β)) / 2 = -β by ring, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_neg] at hgp_mβ
  rw [show (1 + -α + -β + (1 + α + β)) / 2 = (1 : ℝ) by ring,
    show (1 + -α + -β - (1 + α + β)) / 2 = -α - β by ring, Complex.ofReal_one, Complex.Gamma_one,
    one_mul, Complex.ofReal_neg, Complex.ofReal_neg] at hgp_both
  unfold jacobiKreinMat
  rcases h with ⟨hαn, hβn⟩ | ⟨hαn, hβp⟩ | ⟨hαp, hβn⟩ | ⟨rfl, hβn⟩ | ⟨hαn, rfl⟩
  · rw [ite_pos ⟨hαn.2, hβn.2⟩]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [jacobiWronskTildePos_jacobiTheta0 hα hβ 0, jacobiWronskTildePos_jacobiPhi0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiTheta0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiPhi0 hα hβ 0]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβn.2.ne
    simp only [hβn.2, ↓reduceIte, jacobiWronskTildePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePos_jacobiY2Neg hα hβ hβn.2.ne 0,
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβn.2.ne 0, hαn.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgp_mα, div_self (mul_ne_zero hG1β (hGmα hαn.2.ne)), Complex.ofReal_one]
    · rw [hgp_both, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_mul, ← h2_comb, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
        ← Complex.Gamma_ofReal, Complex.ofReal_neg, Complex.ofReal_neg]
      by_cases hG : Complex.Gamma ((-α - β : ℝ) : ℂ) = 0
      · rw [hG]; simp
      · field_simp [hβc, hG]
    · rw [hgp_pos, div_zero, Complex.ofReal_zero]
    · rw [hgp_mβ, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_one]
      calc -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            ((2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              (-(β : ℂ) * Complex.Gamma (-(β : ℂ))) /
              (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))))
          = ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) *
              ((Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))) /
                (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ)))) := by ring
        _ = 1 := by rw [h2_cancel, inv_mul_cancel₀ hβc,
            div_self (mul_ne_zero hG1α (hGmβ hβn.2.ne)), mul_one, mul_one]
  · rw [ite_neg (by intro hc; linarith [hc.2, hβp.1]), ite_pos ⟨hαn.2, hβp.1⟩]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [jacobiWronskTildePos_jacobiTheta0 hα hβ 0, jacobiWronskTildePos_jacobiPhi0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiTheta0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiPhi0 hα hβ 0]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβp.1.ne'
    simp only [not_lt.mpr hβp.1.le, hβp.1.ne', ↓reduceIte,
      jacobiWronskTildePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePos_jacobiY2Neg hα hβ hβp.1.ne' 0,
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβp.1.ne' 0, hαn.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgp_both, gamma_one_sub_eq_neg_mul hβp.1.ne', Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_mul, ← h2_comb, ← Complex.Gamma_ofReal,
        ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_neg, Complex.ofReal_neg]
      by_cases hG : Complex.Gamma ((-α - β : ℝ) : ℂ) = 0
      · rw [hG]; simp
      · field_simp [hβc, hG]
    · rw [hgp_mα, div_self (mul_ne_zero hG1β (hGmα hαn.2.ne)), Complex.ofReal_one]
    · rw [hgp_mβ, gamma_one_sub_eq_neg_mul hβp.1.ne', Complex.ofReal_neg, Complex.ofReal_one]
      calc (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
            ((2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              (-(β : ℂ) * Complex.Gamma (-(β : ℂ))) /
              (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))))
          = -(((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) *
              ((Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))) /
                (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))))) := by ring
        _ = -1 := by rw [h2_cancel, inv_mul_cancel₀ hβc,
            div_self (mul_ne_zero hG1α (hGmβ hβp.1.ne')), mul_one, mul_one]
    · rw [hgp_pos, div_zero, Complex.ofReal_zero]
  · rw [ite_neg (by intro hc; linarith [hc.1, hαp.1]),
      ite_neg (by intro hc; linarith [hc.1, hαp.1]), ite_pos ⟨hαp.1, hβn.2⟩]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [jacobiWronskTildePos_jacobiTheta0 hα hβ 0, jacobiWronskTildePos_jacobiPhi0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiTheta0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiPhi0 hα hβ 0]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβn.2.ne
    simp only [hβn.2, not_lt.mpr hαp.1.le, hαp.1.ne', ↓reduceIte,
      jacobiWronskTildePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePos_jacobiY2Neg hα hβ hβn.2.ne 0,
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβn.2.ne 0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgp_pos, div_zero, Complex.ofReal_zero]
    · rw [hgp_mβ, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_neg, Complex.ofReal_one]
      calc -((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            (-(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              (-(β : ℂ) * Complex.Gamma (-(β : ℂ))) /
              (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))))
          = -(((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) *
              ((Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))) /
                (Complex.Gamma (1 + (α : ℂ)) * Complex.Gamma (-(β : ℂ))))) := by ring
        _ = -1 := by rw [h2_cancel, inv_mul_cancel₀ hβc,
            div_self (mul_ne_zero hG1α (hGmβ hβn.2.ne)), mul_one, mul_one]
    · rw [hgp_mα, div_self (mul_ne_zero hG1β (hGmα hαp.1.ne')), Complex.ofReal_one]
    · rw [hgp_both, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_mul, ← h2_comb, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
        ← Complex.Gamma_ofReal, Complex.ofReal_neg, Complex.ofReal_neg]
      by_cases hG : Complex.Gamma ((-α - β : ℝ) : ℂ) = 0
      · rw [hG]; simp
      · field_simp [hβc, hG]
  · rw [ite_neg (by intro hc; exact lt_irrefl 0 hc.1),
      ite_neg (by intro hc; exact lt_irrefl 0 hc.1),
      ite_neg (by intro hc; exact lt_irrefl 0 hc.1), ite_pos ⟨rfl, hβn.2⟩]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [jacobiWronskTildePos_jacobiTheta0 hα hβ 0, jacobiWronskTildePos_jacobiPhi0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiTheta0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiPhi0 hα hβ 0]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβn.2.ne
    have hdp1 := digammaPairDivGamma_jacobiParamA_zero 0 β 0 β
    rw [show (1 + 0 + β + (1 + 0 + β)) / 2 = 1 + β by ring,
      show (1 + 0 + β - (1 + 0 + β)) / 2 = (0 : ℝ) by ring, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_zero, digammaPairDivGamma_zero_right] at hdp1
    have hdp2 : digammaPairDivGamma (jacobiParamA 0 (-(β : ℂ)) (jacobiSigma 0 β 0))
        (jacobiParamA 0 (-(β : ℂ)) (-jacobiSigma 0 β 0)) =
        ((Real.eulerMascheroniConstant : ℂ) + (Real.digamma (-β) : ℂ)) /
          Complex.Gamma (-(β : ℂ)) := by
      have h1 := digammaPairDivGamma_jacobiParamA_zero 0 β 0 (-β)
      rw [show (1 + 0 + -β + (1 + 0 + β)) / 2 = (1 : ℝ) by ring,
        show (1 + 0 + -β - (1 + 0 + β)) / 2 = -β by ring,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg] at h1
      rw [h1, ← Complex.ofReal_neg, digammaPairDivGamma_eq_digamma
        (fun m hm ↦ by have hr : (1 : ℝ) = -(m : ℝ) := by exact_mod_cast hm
                       linarith [Nat.cast_nonneg (α := ℝ) m])
        (fun m hm ↦ by have hr : -β = -(m : ℝ) := by exact_mod_cast hm
                       linarith [hβn.2, Nat.cast_nonneg (α := ℝ) m]),
        Complex.Gamma_one, one_mul, Complex.digamma_one, Complex.digamma_ofReal,
        Complex.ofReal_neg]
      ring
    simp only [hβn.2, lt_irrefl, ↓reduceIte,
      jacobiWronskTildePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePos_jacobiY2Neg hα hβ hβn.2.ne 0,
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePrimePos_jacobiY2Neg hα hβ hβn.2.ne 0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgp_pos, div_zero, Complex.ofReal_zero]
    · rw [hgp_mβ, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_neg, Complex.ofReal_one]
      calc -((2 : ℂ) ^ (-(((0 : ℝ) : ℂ) + 1)) * (β : ℂ)⁻¹) *
            (-(2 : ℂ) ^ (((0 : ℝ) : ℂ) + 1) * Complex.Gamma (1 + ((0 : ℝ) : ℂ)) *
              (-(β : ℂ) * Complex.Gamma (-(β : ℂ))) /
              (Complex.Gamma (1 + ((0 : ℝ) : ℂ)) * Complex.Gamma (-(β : ℂ))))
          = -(((2 : ℂ) ^ (-(((0 : ℝ) : ℂ) + 1)) * (2 : ℂ) ^ (((0 : ℝ) : ℂ) + 1)) *
              ((β : ℂ)⁻¹ * (β : ℂ)) *
              ((Complex.Gamma (1 + ((0 : ℝ) : ℂ)) * Complex.Gamma (-(β : ℂ))) /
                (Complex.Gamma (1 + ((0 : ℝ) : ℂ)) * Complex.Gamma (-(β : ℂ))))) := by ring
        _ = -1 := by rw [h2_cancel, inv_mul_cancel₀ hβc,
            div_self (mul_ne_zero hG1α (hGmβ hβn.2.ne)), mul_one, mul_one]
    · rw [hdp1, Complex.ofReal_one, neg_mul_neg, mul_inv_cancel₀ hG1β]
    · have h2_0β : (2 : ℂ) ^ ((-β - 1 : ℝ) : ℂ) =
          (2 : ℂ) ^ (-(((0 : ℝ) : ℂ) + 1)) * (2 : ℂ) ^ (-(β : ℂ)) := by
        rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; push_cast; ring
      rw [hdp2, gamma_one_sub_eq_neg_mul hβn.2.ne, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_add, two_cpow_ofReal_eq, h2_0β]
      have hGmβ' := hGmβ hβn.2.ne
      field_simp [hβc, hGmβ']
  · rw [ite_neg (by intro hc; exact lt_irrefl 0 hc.2),
      ite_neg (by intro hc; exact lt_irrefl 0 hc.2),
      ite_neg (by intro hc; linarith [hc.1, hαn.2]),
      ite_neg (by intro hc; linarith [hc.1, hαn.2])]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [jacobiWronskTildePos_jacobiTheta0 hα hβ 0, jacobiWronskTildePos_jacobiPhi0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiTheta0 hα hβ 0,
      jacobiWronskTildePrimePos_jacobiPhi0 hα hβ 0]
    have hdp1 : digammaPairDivGamma (jacobiParamA (-(α : ℂ)) 0 (jacobiSigma α 0 0))
        (jacobiParamA (-(α : ℂ)) 0 (-jacobiSigma α 0 0)) =
        ((Real.eulerMascheroniConstant : ℂ) + (Real.digamma (-α) : ℂ)) /
          Complex.Gamma (-(α : ℂ)) := by
      have h1 := digammaPairDivGamma_jacobiParamA_zero α 0 (-α) 0
      rw [show (1 + -α + 0 + (1 + α + 0)) / 2 = (1 : ℝ) by ring,
        show (1 + -α + 0 - (1 + α + 0)) / 2 = -α by ring,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg] at h1
      rw [h1, ← Complex.ofReal_neg, digammaPairDivGamma_eq_digamma
        (fun m hm ↦ by have hr : (1 : ℝ) = -(m : ℝ) := by exact_mod_cast hm
                       linarith [Nat.cast_nonneg (α := ℝ) m])
        (fun m hm ↦ by have hr : -α = -(m : ℝ) := by exact_mod_cast hm
                       linarith [hαn.2, Nat.cast_nonneg (α := ℝ) m]),
        Complex.Gamma_one, one_mul, Complex.digamma_one, Complex.digamma_ofReal,
        Complex.ofReal_neg]
      ring
    have hdp2 := digammaPairDivGamma_jacobiParamA_zero α 0 α 0
    rw [show (1 + α + 0 + (1 + α + 0)) / 2 = 1 + α by ring,
      show (1 + α + 0 - (1 + α + 0)) / 2 = (0 : ℝ) by ring, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_zero, digammaPairDivGamma_zero_right] at hdp2
    simp only [lt_irrefl, hαn.2, ↓reduceIte,
      jacobiWronskTildePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePos_jacobiY2ZeroNeg hα 0,
      jacobiWronskTildePrimePos_jacobiY1Neg hα hβ 0,
      jacobiWronskTildePrimePos_jacobiY2ZeroNeg hα 0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdp1, Complex.ofReal_mul, Complex.ofReal_add, two_cpow_ofReal_eq,
        show ((-α - 1 : ℝ) : ℂ) = -((α : ℂ) + 1) by push_cast; ring]
      have hGmα' := hGmα hαn.2.ne
      field_simp [hGmα']
    · rw [hgp_mα, div_self (mul_ne_zero hG1β (hGmα hαn.2.ne)), Complex.ofReal_one]
    · rw [hdp2, Complex.ofReal_neg, Complex.ofReal_one]
      calc -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
            (-(2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) *
              -(Complex.Gamma (1 + (α : ℂ)))⁻¹)
          = -(((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
              (Complex.Gamma (1 + (α : ℂ)) * (Complex.Gamma (1 + (α : ℂ)))⁻¹)) := by ring
        _ = -1 := by rw [h2_cancel, mul_inv_cancel₀ hG1α, mul_one]
    · rw [hgp_pos, div_zero, Complex.ofReal_zero]

/-- **Krein–von Neumann extension theorem `(6.18)`** (`main.tex` lines 1212–1238): across all five
regimes of `IsStrictlyPositiveJacobiTwoLC α β`, `jacobiMinOp α β` is strictly positive,
`T_{0, R_{K,α,β}} = slCoupledExt ... 0 (jacobiKreinSL α β)` is its Krein–von Neumann extension,
`0 ∈ σ(T_{0, R_{K,α,β}})`, `K_{0, R_{K,α,β}}(z)` satisfies `(3.25)` and is invertible on
`ρ(T_{0,0,α,β}) ∩ ρ(T_{0, R_{K,α,β}})`, and `M_{T_{0, R_{K,α,β}}, 𝒩_i}^{Do}` is a
Nevanlinna–Herglotz operator function given by Theorem 3.2 `(ii)`. -/
theorem kreinExtension_jacobiTwoLC {α β : ℝ} (hsp : IsStrictlyPositiveJacobiTwoLC α β) :
    let hα := ((isStrictlyPositiveJacobiTwoLC_iff α β).mp hsp).1
    let hβ := ((isStrictlyPositiveJacobiTwoLC_iff α β).mp hsp).2.1
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiTwoLCFrame1 hα hβ
    let v₂ : (slMaxOp h).domain := jacobiTwoLCFrame2 hα hβ
    let hv := isRealSLBoundaryFrame_jacobiTwoLCFrame hα hβ
    let R_K := jacobiKreinSL α β
    let T_K := slCoupledExt h v₁ v₂ 0 R_K
    let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
      completeSpace_deficiencyPlus (dense_slMinOp_domain h)
    (∃ ε : ℝ, 0 < ε ∧ (jacobiMinOp α β).HasLowerBound ε) ∧
    R_K 0 1 ≠ 0 ∧
    (jacobiMinOp α β).IsKreinVonNeumannExtension T_K ∧
    (0 : ℂ) ∈ T_K.spectrum ∧
    (∀ z : ℂ, slTwoLCKCoupledMat h v₁ v₂ 0 R_K z =
      !![slTwoLCU1PrimeB h v₁ v₂ z - slTwoLCU1PrimeB h v₁ v₂ 0,
          slTwoLCU1PrimeA h v₁ v₂ 0 - slTwoLCU1PrimeA h v₁ v₂ z;
         slTwoLCU2PrimeB h v₁ v₂ z - slTwoLCU2PrimeB h v₁ v₂ 0,
          slTwoLCU2PrimeA h v₁ v₂ 0 - slTwoLCU2PrimeA h v₁ v₂ z]) ∧
    (∀ z : ℂ, z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet → z ∈ T_K.resolventSet →
      IsUnit (slTwoLCKCoupledMat h v₁ v₂ 0 R_K z)) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency T_K (slMinOp h) (dense_slMinOp_domain h) z =
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
          (I - z) • ∑ j : Fin 2, ∑ k : Fin 2, ∑ ℓ : Fin 2,
            ((slTwoLCKCoupledMat h v₁ v₂ 0 R_K z)⁻¹ j k * slTwoLCWKrMat h v₁ v₂ z ℓ k) •
              slDeficiencyRankOne h (slTwoLCUVec h v₁ v₂ (conj z) j : jacobiHilbert α β)
                (slTwoLCBasisPlus hv ℓ)) ∧
    AnalyticOnNhd ℂ (donoghueMDeficiency T_K (slMinOp h) (dense_slMinOp_domain h))
      {z : ℂ | z.im ≠ 0} ∧
    (∀ {z : ℂ}, 0 < z.im → ∀ ξ : (slMinOp h).deficiencyPlus,
      0 ≤ (⟪ξ, opIm (donoghueMDeficiency T_K (slMinOp h)
        (dense_slMinOp_domain h) z) ξ⟫_ℂ).re) := by
  intro hα hβ h v₁ v₂ hv R_K T_K _
  obtain ⟨_, _, hneg⟩ := (isStrictlyPositiveJacobiTwoLC_iff α β).mp hsp
  have hspec_pos := jacobiTwoLC_friedrichs_spectrum_and_positivity hα hβ
  have hlb_and_res : (∃ ε : ℝ, 0 < ε ∧ (jacobiMinOp α β).HasLowerBound ε) ∧
      (0 : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet := by
    rcases lt_or_ge α 0 with hα_lt | hα_ge
    · rcases lt_or_ge β 0 with hβ_lt | hβ_ge
      · obtain ⟨_, hp, hlb, hr⟩ := hspec_pos.2.2.2 ⟨hα_lt, hβ_lt⟩
        exact ⟨⟨_, hp, hlb⟩, hr⟩
      · obtain ⟨_, hp, hlb, hr⟩ := hspec_pos.2.1 ⟨hα_lt, hβ_ge⟩
        exact ⟨⟨_, hp, hlb⟩, hr⟩
    · rcases hneg with hα_lt | hβ_lt
      · exact absurd hα_lt hα_ge.not_gt
      · obtain ⟨_, hp, hlb, hr⟩ := hspec_pos.2.2.1 ⟨hα_ge, hβ_lt⟩
        exact ⟨⟨_, hp, hlb⟩, hr⟩
  obtain ⟨⟨ε, hε, hmin_ε⟩, h0_res⟩ := hlb_and_res
  have hmin_nn : (slMinOp h).IsNonnegative := isNonnegative_jacobiMinOp α β
  obtain ⟨_, _, _, _, hu1a, hu1b, hu2a, hu2b⟩ := slTwoLCU1_U2_and_primes_jacobi hα hβ h0_res
  obtain ⟨hwθ, hwφ, hwθ', hwφ'⟩ := jacobiRightFundMat_zero hsp
  have hM01_ne : jacobiKreinMat α β 0 1 ≠ 0 := jacobiKreinMat_zero_one_ne_zero hsp
  have hRK01_ne : R_K 0 1 ≠ 0 := hM01_ne
  have hu1a_ne : slTwoLCU1PrimeA h v₁ v₂ 0 ≠ 0 := by
    rw [hu1a, hwφ]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hM01_ne)
  obtain ⟨R₀, _, hR₀_mat, hKrein₀, h0_spec₀, hK_form₀, hK_unit₀⟩ :=
    kreinExtension_slCoupledExt_and_KMat hv hmin_nn h0_res hu1a_ne
  have hR₀_eq : R₀ = R_K := by
    apply Subtype.ext
    rw [hR₀_mat]
    have hre1a : (slTwoLCU1PrimeA h v₁ v₂ 0).re = (jacobiKreinMat α β 0 1)⁻¹ := by
      rw [hu1a, hwφ, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hre1b : (slTwoLCU1PrimeB h v₁ v₂ 0).re =
        jacobiKreinMat α β 1 1 / jacobiKreinMat α β 0 1 := by
      rw [hu1b, hwφ', hwφ, ← Complex.ofReal_div, Complex.ofReal_re]
    have hre2a : (slTwoLCU2PrimeA h v₁ v₂ 0).re =
        -(jacobiKreinMat α β 0 0 / jacobiKreinMat α β 0 1) := by
      rw [hu2a, hwθ, hwφ, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
    have hre2b : (slTwoLCU2PrimeB h v₁ v₂ 0).re =
        jacobiKreinMat α β 1 0 -
          (jacobiKreinMat α β 0 0 / jacobiKreinMat α β 0 1) * jacobiKreinMat α β 1 1 := by
      rw [hu2b, hwθ', hwθ, hwφ, hwφ', ← Complex.ofReal_div, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hre1a, hre1b, hre2a, hre2b]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, R_K, jacobiKreinSL, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · field_simp [hM01_ne]
    · field_simp [hM01_ne]
    · field_simp [hM01_ne]; ring
    · field_simp [hM01_ne]
  subst hR₀_eq
  have hdon := donoghueM_jacobiTwoLC_extensions hα hβ
  exact ⟨⟨ε, hε, hmin_ε⟩, hRK01_ne, hKrein₀, h0_spec₀, hK_form₀, hK_unit₀,
    fun {z} hz ↦ hdon.2.2.2.2.1 0 hRK01_ne hz, (hdon.2.1 0 R_K).1, (hdon.2.1 0 R_K).2⟩

/-- **Remaining four nonnegative two-limit-circle cases `α, β ∈ [0, 1)`** (`main.tex` lines
1239–1242): `0 ∈ σ(T_{F,α,β})`, `jacobiMinOp α β ≥ 0` is nonnegative, and `jacobiMinOp α β` is NOT
strictly positive (`∀ ε > 0, ¬ (jacobiMinOp α β).HasLowerBound ε`). -/
theorem jacobiTwoLC_nonneg_not_strictlyPositive {α β : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hβ : β ∈ Set.Ico 0 1) :
    let T_F := (jacobiMinOp α β).friedrichsExtension
      (slMinOp_isFormalAdjoint (jacobiHyp2_1 α β)) (isNonnegative_jacobiMinOp α β)
    (0 : ℂ) ∈ T_F.spectrum ∧
    (jacobiMinOp α β).IsNonnegative ∧
    ∀ ε : ℝ, 0 < ε → ¬ (jacobiMinOp α β).HasLowerBound ε := by
  intro T_F
  have hα_oo : α ∈ Set.Ioo (-1) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hβ_oo : β ∈ Set.Ioo (-1) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  have hTF_eq : T_F = slSepExt (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα_oo hβ_oo)
      (jacobiTwoLCFrame2 hα_oo hβ_oo) 0 0 :=
    jacobiMinOp_friedrichsExtension_eq_slSepExt_zero hα_oo hβ_oo
      (isNonnegative_jacobiMinOp α β) le_rfl
  obtain ⟨_, h0_mem, hnot_pos⟩ :=
    (jacobiTwoLC_friedrichs_spectrum_and_positivity hα_oo hβ_oo).1 ⟨hα.1, hβ.1⟩
  exact ⟨hTF_eq.symm ▸ h0_mem, isNonnegative_jacobiMinOp α β, hnot_pos⟩

end Papers.arxiv_2110_15913

end
