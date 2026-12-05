module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2109_06512.HypergeometricCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Integral PDE, Partial Derivatives, and Conservation Along Trajectories

This module proves that `suleimanovFirstIntegral` satisfies the first-order invariance PDE
associated with Kudashev's ODE Eq. (2.5) and Abel's equation Eq. (2.6) from Section 2 of
B. I. Suleimanov and A. M. Shavlukov, *Integrable Abel equation and asymptotics of symmetry
solutions of Korteweg-de Vries equation* (`arXiv:2109.06512v1`), computes its explicit partial
derivative with respect to `z` (for the Implicit Function Theorem), and deduces constancy along
complex and real solutions of Eq. (2.6) and Eq. (2.5) under standard Lean axioms:

1. **Reduced differential operators and partial derivatives**:
   - `partialZCoeffPoly`, `coreL1`, `coreL2`, `coreL2_ne_zero_of_mem_abDomainℂ`,
     `suleimanovFirstIntegral_pde_of_mem_abDomainℂ`, `deriv_snd_suleimanovFirstIntegral_eq`, and
     `deriv_snd_suleimanovFirstIntegral_ne_zero_iff`.
2. **Conservation of `suleimanovFirstIntegral` along solutions of Eq. (2.6) and Eq. (2.5)**:
   - Complex trajectories: `isAbelODESolℂ_firstIntegral_hasDerivAt_zero`,
     `isAbelODESolℂ_firstIntegral_is_const`, `isKudashevODESolℂ_firstIntegral_hasDerivAt_zero`,
     `isKudashevODESolℂ_firstIntegral_is_const`.
   - Real trajectories: `isAbelODESol_firstIntegral_hasDerivAt_zero`,
     `isAbelODESol_firstIntegral_is_const`, `isKudashevODESol_firstIntegral_hasDerivAt_zero`,
     `isKudashevODESol_firstIntegral_is_const`.

## Main declarations

* `partialZCoeffPoly`, `coreL1`, `coreL2`, `coreL2_ne_zero_of_mem_abDomainℂ`,
  `suleimanovFirstIntegral_pde_of_mem_abDomainℂ`, `deriv_snd_suleimanovFirstIntegral_eq`,
  `deriv_snd_suleimanovFirstIntegral_ne_zero_iff`.
* `isAbelODESolℂ_firstIntegral_hasDerivAt_zero`, `isAbelODESolℂ_firstIntegral_is_const`,
  `isKudashevODESolℂ_firstIntegral_hasDerivAt_zero`, `isKudashevODESolℂ_firstIntegral_is_const`.
* `isAbelODESol_firstIntegral_hasDerivAt_zero`, `isAbelODESol_firstIntegral_is_const`,
  `isKudashevODESol_firstIntegral_hasDerivAt_zero`, `isKudashevODESol_firstIntegral_is_const`.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2109.06512v1`):
  - First integral `I` of Kudashev's Abel equation Eq. (2.6) and ODE Eq. (2.5):
    `suleimanovFirstIntegral_pde_of_mem_abDomainℂ`, `deriv_snd_suleimanovFirstIntegral_eq`,
    `isAbelODESolℂ_firstIntegral_is_const`, `isAbelODESol_firstIntegral_is_const`,
    `isKudashevODESol_firstIntegral_is_const`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped Topology

/-! ### 1. Partial Derivatives and First-Integral PDE on `abDomainℂ` -/

/-- Polynomial factor governing the `z`-partial derivative of `suleimanovFirstIntegral`. -/
def partialZCoeffPoly (R z T : ℂ) : ℂ :=
  4 * coreCDenT R z T ^ 2 * (coreCDenT R z T - coreCNumT R T) * coreB0 R * (45 * R ^ 2 - 3 * T) -
    R * (7 * coreB0 R ^ 2 * coreCDenT R z T ^ 2 -
      36 * coreA0T R z T ^ 2 * coreCNumT R T * (coreCDenT R z T - coreCNumT R T) +
      12 * coreA0T R z T * coreB0 R * coreCDenT R z T * (2 * coreCDenT R z T + coreCNumT R T))

lemma partialZCoeffPoly_def (R z T : ℂ) :
    partialZCoeffPoly R z T =
      4 * coreCDenT R z T ^ 2 * (coreCDenT R z T - coreCNumT R T) * coreB0 R *
          (45 * R ^ 2 - 3 * T) -
        R * (7 * coreB0 R ^ 2 * coreCDenT R z T ^ 2 -
          36 * coreA0T R z T ^ 2 * coreCNumT R T * (coreCDenT R z T - coreCNumT R T) +
          12 * coreA0T R z T * coreB0 R * coreCDenT R z T *
            (2 * coreCDenT R z T + coreCNumT R T)) := rfl

/-- Reduced numerator operator `abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol1 c₁`. -/
def coreL1 (R z : ℂ) : ℂ :=
  abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol1 (coeffC1 R z (branchSqrt R))

lemma coreL1_def (R z : ℂ) :
    coreL1 R z =
      abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol1 (coeffC1 R z (branchSqrt R)) := rfl

/-- Reduced denominator operator `abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2 c₁`. -/
def coreL2 (R z : ℂ) : ℂ :=
  abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2 (coeffC1 R z (branchSqrt R))

lemma coreL2_def (R z : ℂ) :
    coreL2 R z =
      abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2 (coeffC1 R z (branchSqrt R)) := rfl

/-- On `abDomainℂ`, `coreL2 p.1 p.2 ≠ 0`. -/
theorem coreL2_ne_zero_of_mem_abDomainℂ {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    coreL2 p.1 p.2 ≠ 0 := by
  rw [mem_abDomainℂ_iff] at hp
  have hden := suleimanovDen_eq_core (branchSqrt_sq p.1) hp.2.1 hp.2.2.1 hp.2.2.2.1
    hp.2.2.2.2.1 hp.2.2.2.2.2.1
  intro h0
  apply hp.2.2.2.2.2.2.2
  rw [hden, ← coreL2_def, h0, mul_zero]

private lemma hasDerivAt_abelOp_quotient {A B cN cD : ℂ → ℂ} {t₀ dA dB dcN dcD : ℂ}
    (hA : HasDerivAt A dA t₀) (hB : HasDerivAt B dB t₀)
    (hcN : HasDerivAt cN dcN t₀) (hcD : HasDerivAt cD dcD t₀)
    (hcD₀ : cD t₀ ≠ 0) (hcN₀ : cN t₀ ≠ 0) (hsub₀ : cD t₀ - cN t₀ ≠ 0)
    (hc₁_slit : cN t₀ / cD t₀ ∈ Complex.slitPlane) (hc₁_norm : ‖cN t₀ / cD t₀‖ < 1)
    (hL₂ : abelOp (A t₀) (B t₀) hgSol2 (cN t₀ / cD t₀) ≠ 0) :
    HasDerivAt
      (fun t ↦ (1 / 2 : ℂ) * abelOp (A t) (B t) hgSol1 (cN t / cD t) /
        abelOp (A t) (B t) hgSol2 (cN t / cD t))
      (((1 / 72 : ℂ) *
        (36 * cN t₀ * cD t₀ ^ 2 * (cD t₀ - cN t₀) * (B t₀ * dA - A t₀ * dB) +
          (dcN * cD t₀ - cN t₀ * dcD) *
            (7 * B t₀ ^ 2 * cD t₀ ^ 2 - 36 * A t₀ ^ 2 * cN t₀ * (cD t₀ - cN t₀) +
              12 * A t₀ * B t₀ * cD t₀ * (2 * cD t₀ + cN t₀))) *
        (hgSol1 (cN t₀ / cD t₀) * deriv hgSol2 (cN t₀ / cD t₀) -
          deriv hgSol1 (cN t₀ / cD t₀) * hgSol2 (cN t₀ / cD t₀))) /
        (cN t₀ * cD t₀ ^ 2 * (cD t₀ - cN t₀) *
          abelOp (A t₀) (B t₀) hgSol2 (cN t₀ / cD t₀) ^ 2))
      t₀ := by
  set c₁ : ℂ := cN t₀ / cD t₀
  set A₀ : ℂ := A t₀
  set B₀ : ℂ := B t₀
  set cN₀ : ℂ := cN t₀
  set cD₀ : ℂ := cD t₀
  set dc₁ : ℂ := (dcN * cD₀ - cN₀ * dcD) / cD₀ ^ 2
  have hc₁_deriv : HasDerivAt (fun t ↦ cN t / cD t) dc₁ t₀ := hcN.div hcD hcD₀
  have hana₁ : AnalyticAt ℂ hgSol1 c₁ := analyticAt_hgSol1 hc₁_norm
  have hana₂ : AnalyticAt ℂ hgSol2 c₁ := analyticAt_hgSol2 hc₁_slit hc₁_norm
  have hode₁ := hgSol1_cleared_ode hcD₀ rfl hc₁_norm
  have hode₂ := hgSol2_cleared_ode hcD₀ rfl hc₁_slit hc₁_norm
  set K : ℂ := 36 * cN₀ * cD₀ ^ 2 * (cD₀ - cN₀)
  have hK_ne : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcN₀) (pow_ne_zero 2 hcD₀)) hsub₀
  set α : ℂ := dA + B₀ * dc₁ * (7 * cD₀ ^ 2) / (36 * cN₀ * (cD₀ - cN₀))
  set β : ℂ := A₀ * dc₁ + dB - B₀ * dc₁ * (12 * cD₀ * (2 * cD₀ + cN₀)) / (36 * cN₀ * (cD₀ - cN₀))
  have hL_deriv : ∀ (y : ℂ → ℂ), AnalyticAt ℂ y c₁ →
      36 * cN₀ * (cD₀ - cN₀) * deriv (deriv y) c₁ =
        7 * cD₀ ^ 2 * y c₁ - 12 * cD₀ * (2 * cD₀ + cN₀) * deriv y c₁ →
      HasDerivAt (fun t ↦ abelOp (A t) (B t) y (cN t / cD t)) (α * y c₁ + β * deriv y c₁) t₀ := by
    intro y hy_ana hy_ode
    have hy1 := (hy_ana.differentiableAt.hasDerivAt).comp t₀ hc₁_deriv
    have hy2 := (hy_ana.deriv.differentiableAt.hasDerivAt).comp t₀ hc₁_deriv
    have hsum := (hA.mul hy1).add (hB.mul hy2)
    have hfun : (fun t ↦ abelOp (A t) (B t) y (cN t / cD t)) =
        fun t ↦ A t * y (cN t / cD t) + B t * deriv y (cN t / cD t) :=
      funext fun t ↦ abelOp_apply _ _ _ _
    rw [hfun]
    refine hsum.congr_deriv ?_
    have h36 : 36 * cN₀ * (cD₀ - cN₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hcN₀) hsub₀
    have hy_dd : deriv (deriv y) c₁ =
        (7 * cD₀ ^ 2 * y c₁ - 12 * cD₀ * (2 * cD₀ + cN₀) * deriv y c₁) /
          (36 * cN₀ * (cD₀ - cN₀)) :=
      (eq_div_iff h36).mpr (by rw [mul_comm]; exact hy_ode)
    change dA * y c₁ + A₀ * (deriv y c₁ * dc₁) +
      (dB * deriv y c₁ + B₀ * (deriv (deriv y) c₁ * dc₁)) = α * y c₁ + β * deriv y c₁
    rw [hy_dd]
    dsimp only [α, β]
    ring
  have hL₁_d := hL_deriv hgSol1 hana₁ hode₁
  have hL₂_d := hL_deriv hgSol2 hana₂ hode₂
  have hquot := (hL₁_d.const_mul (1 / 2 : ℂ)).div hL₂_d hL₂
  refine hquot.congr_deriv ?_
  have hαβ : K * (α * B₀ - A₀ * β) =
      36 * cN₀ * cD₀ ^ 2 * (cD₀ - cN₀) * (B₀ * dA - A₀ * dB) +
        (dcN * cD₀ - cN₀ * dcD) *
          (7 * B₀ ^ 2 * cD₀ ^ 2 - 36 * A₀ ^ 2 * cN₀ * (cD₀ - cN₀) +
            12 * A₀ * B₀ * cD₀ * (2 * cD₀ + cN₀)) := by
    have h36 : 36 * cN₀ * (cD₀ - cN₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hcN₀) hsub₀
    dsimp only [K, α, β, dc₁]
    field_simp [hcD₀, h36]
    ring
  have hnum_eq :
      ((1 / 2 : ℂ) * (α * hgSol1 c₁ + β * deriv hgSol1 c₁) * abelOp A₀ B₀ hgSol2 c₁ -
        (1 / 2 : ℂ) * abelOp A₀ B₀ hgSol1 c₁ * (α * hgSol2 c₁ + β * deriv hgSol2 c₁)) =
        (1 / 2 : ℂ) * (α * B₀ - A₀ * β) *
          (hgSol1 c₁ * deriv hgSol2 c₁ - deriv hgSol1 c₁ * hgSol2 c₁) := by
    rw [abelOp_apply, abelOp_apply]
    ring
  dsimp only [A₀, B₀, c₁] at hnum_eq hαβ ⊢
  rw [hnum_eq]
  have hK_inv : (1 / 2 : ℂ) * (α * B₀ - A₀ * β) =
      (1 / 72 : ℂ) * (K * (α * B₀ - A₀ * β)) / (cN₀ * cD₀ ^ 2 * (cD₀ - cN₀)) := by
    dsimp only [K]
    field_simp [hcN₀, hcD₀, hsub₀]
    ring
  dsimp only [K] at hK_inv hαβ
  rw [hK_inv, hαβ]
  dsimp only [cN₀, cD₀, A₀, B₀]
  field_simp [hcN₀, hcD₀, hsub₀, hL₂]
  ring

/-- Invariance PDE of `suleimanovFirstIntegral` along `(kudashevNum, abelRHS)` on `abDomainℂ`. -/
theorem suleimanovFirstIntegral_pde_of_mem_abDomainℂ {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    kudashevNum p.1 p.2 * deriv (fun R ↦ suleimanovFirstIntegral R p.2) p.1 +
      abelRHS p.1 p.2 * deriv (fun z ↦ suleimanovFirstIntegral p.1 z) p.2 = 0 := by
  obtain ⟨hs_ne, hp1_ne, h3p1_ne, hcD_ne, hcN_ne, hsub_ne, hc1_eq⟩ :=
    core_nondegenerate_of_mem_abDomainℂ hp
  have hL₂_ne : coreL2 p.1 p.2 ≠ 0 := coreL2_ne_zero_of_mem_abDomainℂ hp
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry hp
  have hp_fderiv := hp_ana.differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) p
  have hR_line : HasDerivAt (fun R : ℂ ↦ (R, p.2)) ((1 : ℂ), (0 : ℂ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hz_line : HasDerivAt (fun z : ℂ ↦ (p.1, z)) ((0 : ℂ), (1 : ℂ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hR_deriv : deriv (fun R ↦ suleimanovFirstIntegral R p.2) p.1 = L (1, 0) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt p.1 hR_line).deriv
  have hz_deriv : deriv (fun z ↦ suleimanovFirstIntegral p.1 z) p.2 = L (0, 1) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt p.2 hz_line).deriv
  set vR : ℂ := kudashevNum p.1 p.2
  set vz : ℂ := abelRHS p.1 p.2
  let γ : ℂ → ℂ × ℂ := fun t ↦ (p.1 + vR * t, p.2 + vz * t)
  have hγ_deriv : HasDerivAt γ (vR, vz) 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ p.1 + vR * t) vR 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul vR).const_add p.1
    have h2 : HasDerivAt (fun t : ℂ ↦ p.2 + vz * t) vz 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul vz).const_add p.2
    exact h1.prodMk h2
  have hγ_zero : γ 0 = p := by simp [γ]
  have hcomp_lhs : HasDerivAt (fun t ↦ suleimanovFirstIntegral (γ t).1 (γ t).2)
      (vR * deriv (fun R ↦ suleimanovFirstIntegral R p.2) p.1 +
        vz * deriv (fun z ↦ suleimanovFirstIntegral p.1 z) p.2) 0 := by
    have h := hp_fderiv.comp_hasDerivAt_of_eq 0 hγ_deriv hγ_zero.symm
    dsimp only [Function.comp_def] at h
    have hvec : (vR, vz) = vR • ((1 : ℂ), (0 : ℂ)) + vz • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rwa [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hR_deriv, ← hz_deriv] at h
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hev_dom : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ abDomainℂ :=
    hγ_cont (isOpen_abDomainℂ.mem_nhds (by simpa [hγ_zero] using hp))
  have hev_core : (fun t ↦ suleimanovFirstIntegral (γ t).1 (γ t).2) =ᶠ[𝓝 (0 : ℂ)]
      fun t ↦ (1 / 2 : ℂ) *
        abelOp (coreA0 (γ t).1 (γ t).2 (branchSqrt (γ t).1)) (coreB0 (γ t).1) hgSol1
          (coreCNum (γ t).1 (branchSqrt (γ t).1) /
            coreCDen (γ t).1 (γ t).2 (branchSqrt (γ t).1)) /
        abelOp (coreA0 (γ t).1 (γ t).2 (branchSqrt (γ t).1)) (coreB0 (γ t).1) hgSol2
          (coreCNum (γ t).1 (branchSqrt (γ t).1) /
            coreCDen (γ t).1 (γ t).2 (branchSqrt (γ t).1)) := by
    filter_upwards [hev_dom] with t ht
    rw [mem_abDomainℂ_iff] at ht
    rw [suleimanovFirstIntegral_eq_core ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1
      ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1,
      coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq (γ t).1) ht.2.1 ht.2.2.1]
  have hR_t : HasDerivAt (fun t ↦ (γ t).1) vR 0 := by
    change HasDerivAt (fun t : ℂ ↦ p.1 + vR * t) vR 0
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul vR).const_add p.1
  have hz_t : HasDerivAt (fun t ↦ (γ t).2) vz 0 := by
    change HasDerivAt (fun t : ℂ ↦ p.2 + vz * t) vz 0
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul vz).const_add p.2
  have hs_t : HasDerivAt (fun t ↦ branchSqrt (γ t).1)
      (p.1 * (6 * p.1 ^ 2 - 1) / branchSqrt p.1 * vR) 0 :=
    (hasDerivAt_branchSqrt_of_mem_slitPlane hp.1).comp_of_eq 0 hR_t (by simp [γ])
  set T₀ : ℂ := Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt p.1
  set dT : ℂ := Complex.I * (Real.sqrt 15 : ℂ) * (p.1 * (6 * p.1 ^ 2 - 1) / branchSqrt p.1 * vR)
  have hT_t : HasDerivAt (fun t ↦ Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (γ t).1) dT 0 :=
    hs_t.const_mul (Complex.I * (Real.sqrt 15 : ℂ))
  have hT_scaled : p.1 * (3 * p.1 ^ 2 - 1) * dT = (6 * p.1 ^ 2 - 1) * vR * T₀ := by
    have hs2 := branchSqrt_sq p.1
    dsimp only [dT, T₀]
    field_simp [hs_ne]
    rw [hs2]
    ring
  have hcN_t : HasDerivAt (fun t ↦ coreCNum (γ t).1 (branchSqrt (γ t).1))
      (24 * p.1 * T₀ * vR + 4 * (3 * p.1 ^ 2 - 1) * dT) 0 := by
    have hfun : (fun t ↦ coreCNum (γ t).1 (branchSqrt (γ t).1)) =
        fun t ↦ 4 * (3 * (γ t).1 ^ 2 - 1) *
          (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (γ t).1) :=
      funext fun t ↦ by rw [coreCNum_def]
    rw [hfun]
    have h1 := ((hR_t.pow 2).const_mul (3 : ℂ)).sub_const 1 |>.const_mul (4 : ℂ)
    refine (h1.mul hT_t).congr_deriv ?_
    simp [γ]; dsimp only [T₀]; ring
  have hcD_t : HasDerivAt (fun t ↦ coreCDen (γ t).1 (γ t).2 (branchSqrt (γ t).1))
      ((12 * p.1 * T₀ + 504 * p.1 ^ 3 + 9 * p.2 - 72 * p.1) * vR + 9 * p.1 * vz +
        2 * (3 * p.1 ^ 2 - 1) * dT) 0 := by
    have hfun : (fun t ↦ coreCDen (γ t).1 (γ t).2 (branchSqrt (γ t).1)) =
        fun t ↦ (2 * (3 * (γ t).1 ^ 2 - 1) *
            (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (γ t).1)) +
          (126 * (γ t).1 ^ 4 + 9 * ((γ t).2 * (γ t).1) - 36 * (γ t).1 ^ 2) :=
      funext fun t ↦ by rw [coreCDen_def, coeffB1_def]; ring
    rw [hfun]
    have h1 := (((hR_t.fun_pow 2).const_mul (3 : ℂ)).sub_const 1).const_mul (2 : ℂ) |>.fun_mul hT_t
    have h2 := (((hR_t.fun_pow 4).const_mul (126 : ℂ)).fun_add
      ((hz_t.fun_mul hR_t).const_mul (9 : ℂ))).fun_sub ((hR_t.fun_pow 2).const_mul (36 : ℂ))
    refine (h1.fun_add h2).congr_deriv ?_
    simp [γ]; dsimp only [T₀]; ring
  have hA_t : HasDerivAt (fun t ↦ coreA0 (γ t).1 (γ t).2 (branchSqrt (γ t).1))
      ((3600 * p.1 ^ 4 - 720 * p.1 ^ 2 + 10 + 90 * p.1 * p.2 + (2 - 36 * p.1 ^ 2) * T₀) * vR +
        (45 * p.1 ^ 2 - 3 * T₀) * vz + (2 * p.1 * (1 - 6 * p.1 ^ 2) - 3 * p.2) * dT) 0 := by
    have hfun : (fun t ↦ coreA0 (γ t).1 (γ t).2 (branchSqrt (γ t).1)) =
        fun t ↦ 10 * (γ t).1 * (72 * (γ t).1 ^ 4 - 24 * (γ t).1 ^ 2 + 1) +
          45 * (γ t).1 ^ 2 * (γ t).2 +
          (2 * (γ t).1 * (1 - 6 * (γ t).1 ^ 2) - 3 * (γ t).2) *
            (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (γ t).1) :=
      funext fun t ↦ by rw [coreA0_def]
    rw [hfun]
    have h1 := (hR_t.const_mul (10 : ℂ)).mul
      (((hR_t.pow 4).const_mul (72 : ℂ)).sub ((hR_t.pow 2).const_mul (24 : ℂ)) |>.add_const 1)
    have h2 := ((hR_t.pow 2).const_mul (45 : ℂ)).mul hz_t
    have h3 := ((hR_t.const_mul (2 : ℂ)).mul
      ((hasDerivAt_const 0 (1 : ℂ)).sub ((hR_t.pow 2).const_mul (6 : ℂ))) |>.sub
      (hz_t.const_mul (3 : ℂ))).mul hT_t
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp [γ]; dsimp only [T₀]; ring
  have hB_t : HasDerivAt (fun t ↦ coreB0 (γ t).1)
      ((-16200 * p.1 ^ 4 + 3780 * p.1 ^ 2 - 60) * vR) 0 := by
    have hfun : (fun t ↦ coreB0 (γ t).1) =
        fun t ↦ -60 * (γ t).1 * (54 * (γ t).1 ^ 4 - 21 * (γ t).1 ^ 2 + 1) :=
      funext fun t ↦ by rw [coreB0_def]
    rw [hfun]
    have h1 := (hR_t.const_mul (-60 : ℂ)).mul
      (((hR_t.pow 4).const_mul (54 : ℂ)).sub ((hR_t.pow 2).const_mul (21 : ℂ)) |>.add_const 1)
    refine h1.congr_deriv ?_
    simp [γ]; ring
  have hL₂_0 : abelOp (coreA0 (γ 0).1 (γ 0).2 (branchSqrt (γ 0).1)) (coreB0 (γ 0).1) hgSol2
      (coreCNum (γ 0).1 (branchSqrt (γ 0).1) /
        coreCDen (γ 0).1 (γ 0).2 (branchSqrt (γ 0).1)) ≠ 0 := by
    rw [coreL2_def] at hL₂_ne
    simpa only [hγ_zero, ← hc1_eq] using hL₂_ne
  have hquot := hasDerivAt_abelOp_quotient hA_t hB_t hcN_t hcD_t
    (by simpa [hγ_zero] using hcD_ne) (by simpa [hγ_zero] using hcN_ne)
    (by simpa [hγ_zero] using hsub_ne)
    (by simpa [hγ_zero, ← hc1_eq] using hp.2.2.2.1)
    (by simpa [hγ_zero, ← hc1_eq] using hp.2.2.2.2.1) hL₂_0
  have hquot0 := hquot.congr_of_eventuallyEq hev_core
  have hric := riccati_poly_identity_of_sq (R := p.1) (z := p.2) (branchSqrt_sq p.1)
  set dA := (3600 * p.1 ^ 4 - 720 * p.1 ^ 2 + 10 + 90 * p.1 * p.2 + (2 - 36 * p.1 ^ 2) * T₀) *
      vR + (45 * p.1 ^ 2 - 3 * T₀) * vz + (2 * p.1 * (1 - 6 * p.1 ^ 2) - 3 * p.2) * dT
  set dB := (-16200 * p.1 ^ 4 + 3780 * p.1 ^ 2 - 60) * vR
  set dcN := 24 * p.1 * T₀ * vR + 4 * (3 * p.1 ^ 2 - 1) * dT
  set dcD := (12 * p.1 * T₀ + 504 * p.1 ^ 3 + 9 * p.2 - 72 * p.1) * vR + 9 * p.1 * vz +
      2 * (3 * p.1 ^ 2 - 1) * dT
  have hpoly_zero :
      36 * coreCNum p.1 (branchSqrt p.1) * coreCDen p.1 p.2 (branchSqrt p.1) ^ 2 *
          (coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1)) *
          (coreB0 p.1 * dA - coreA0 p.1 p.2 (branchSqrt p.1) * dB) +
        (dcN * coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1) * dcD) *
          (7 * coreB0 p.1 ^ 2 * coreCDen p.1 p.2 (branchSqrt p.1) ^ 2 -
            36 * coreA0 p.1 p.2 (branchSqrt p.1) ^ 2 * coreCNum p.1 (branchSqrt p.1) *
              (coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1)) +
            12 * coreA0 p.1 p.2 (branchSqrt p.1) * coreB0 p.1 *
              coreCDen p.1 p.2 (branchSqrt p.1) *
              (2 * coreCDen p.1 p.2 (branchSqrt p.1) + coreCNum p.1 (branchSqrt p.1))) = 0 := by
    have hfac : p.1 * (3 * p.1 ^ 2 - 1) ≠ 0 := mul_ne_zero hp1_ne h3p1_ne
    apply mul_left_cancel₀ hfac
    rw [mul_zero, ← hric]
    have h1 : p.1 * (3 * p.1 ^ 2 - 1) * dA = coreA0Deriv p.1 p.2 T₀ := by
      rw [coreA0Deriv_def]
      dsimp only [dA, vR, vz]
      linear_combination (2 * p.1 * (1 - 6 * p.1 ^ 2) - 3 * p.2) * hT_scaled
    have h2 : p.1 * (3 * p.1 ^ 2 - 1) * dB = coreB0Deriv p.1 p.2 := by
      rw [coreB0Deriv_def]; dsimp only [dB, vR]; ring
    have h3 : p.1 * (3 * p.1 ^ 2 - 1) * dcN = coreCNumDeriv p.1 p.2 T₀ := by
      rw [coreCNumDeriv_def]
      dsimp only [dcN, vR]
      linear_combination 4 * (3 * p.1 ^ 2 - 1) * hT_scaled
    have h4 : p.1 * (3 * p.1 ^ 2 - 1) * dcD = coreCDenDeriv p.1 p.2 T₀ := by
      rw [coreCDenDeriv_def]
      dsimp only [dcD, vR, vz]
      linear_combination 2 * (3 * p.1 ^ 2 - 1) * hT_scaled
    linear_combination
      36 * coreCNum p.1 (branchSqrt p.1) * coreCDen p.1 p.2 (branchSqrt p.1) ^ 2 *
        (coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1)) *
        (coreB0 p.1 * h1 - coreA0 p.1 p.2 (branchSqrt p.1) * h2) +
      (7 * coreB0 p.1 ^ 2 * coreCDen p.1 p.2 (branchSqrt p.1) ^ 2 -
        36 * coreA0 p.1 p.2 (branchSqrt p.1) ^ 2 * coreCNum p.1 (branchSqrt p.1) *
          (coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1)) +
        12 * coreA0 p.1 p.2 (branchSqrt p.1) * coreB0 p.1 * coreCDen p.1 p.2 (branchSqrt p.1) *
          (2 * coreCDen p.1 p.2 (branchSqrt p.1) + coreCNum p.1 (branchSqrt p.1))) *
        (coreCDen p.1 p.2 (branchSqrt p.1) * h3 - coreCNum p.1 (branchSqrt p.1) * h4)
  have hderiv_eq := hcomp_lhs.unique hquot0
  rw [hderiv_eq]
  simp only [hγ_zero]
  change ((1 / 72 : ℂ) * _ * _) / _ = 0
  rw [hpoly_zero, mul_zero, zero_mul, zero_div]

/-- Explicit `z`-partial derivative of `suleimanovFirstIntegral` on `abDomainℂ`. -/
theorem deriv_snd_suleimanovFirstIntegral_eq {R z : ℂ} (hp : (R, z) ∈ abDomainℂ) :
    deriv (fun w ↦ suleimanovFirstIntegral R w) z =
      (1 / 8 : ℂ) * partialZCoeffPoly R z (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt R) *
        (hgSol1 (coeffC1 R z (branchSqrt R)) * deriv hgSol2 (coeffC1 R z (branchSqrt R)) -
          deriv hgSol1 (coeffC1 R z (branchSqrt R)) * hgSol2 (coeffC1 R z (branchSqrt R))) /
        (coreCDen R z (branchSqrt R) ^ 2 *
          (coreCDen R z (branchSqrt R) - coreCNum R (branchSqrt R)) * coreL2 R z ^ 2) := by
  obtain ⟨_, _, _, hcD_ne, hcN_ne, hsub_ne, hc1_eq⟩ := core_nondegenerate_of_mem_abDomainℂ hp
  have hL₂_ne : coreL2 R z ≠ 0 := coreL2_ne_zero_of_mem_abDomainℂ hp
  have hline_cont : ContinuousAt (fun w : ℂ ↦ (R, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  have hev_dom : ∀ᶠ w in 𝓝 z, (R, w) ∈ abDomainℂ :=
    hline_cont (isOpen_abDomainℂ.mem_nhds hp)
  have hev_core : (fun w ↦ suleimanovFirstIntegral R w) =ᶠ[𝓝 z]
      fun w ↦ (1 / 2 : ℂ) *
        abelOp (coreA0 R w (branchSqrt R)) (coreB0 R) hgSol1
          (coreCNum R (branchSqrt R) / coreCDen R w (branchSqrt R)) /
        abelOp (coreA0 R w (branchSqrt R)) (coreB0 R) hgSol2
          (coreCNum R (branchSqrt R) / coreCDen R w (branchSqrt R)) := by
    filter_upwards [hev_dom] with w hw
    rw [mem_abDomainℂ_iff] at hw
    rw [suleimanovFirstIntegral_eq_core hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
      hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1,
      coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq R) hw.2.1 hw.2.2.1]
  set T₀ : ℂ := Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt R
  have hA_d : HasDerivAt (fun w ↦ coreA0 R w (branchSqrt R)) (45 * R ^ 2 - 3 * T₀) z := by
    have hfun : (fun w ↦ coreA0 R w (branchSqrt R)) =
        fun w ↦ 10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1) + 45 * R ^ 2 * w +
          (2 * R * (1 - 6 * R ^ 2) - 3 * w) * T₀ :=
      funext fun w ↦ by rw [coreA0_def]
    rw [hfun]
    have h1 := ((hasDerivAt_id z).const_mul (45 * R ^ 2)).const_add
      (10 * R * (72 * R ^ 4 - 24 * R ^ 2 + 1))
    have h2 := (((hasDerivAt_id z).const_mul (3 : ℂ)).const_sub
      (2 * R * (1 - 6 * R ^ 2))).mul_const T₀
    exact (h1.add h2).congr_deriv (by ring)
  have hB_d : HasDerivAt (fun _ : ℂ ↦ coreB0 R) 0 z := hasDerivAt_const z _
  have hcN_d : HasDerivAt (fun _ : ℂ ↦ coreCNum R (branchSqrt R)) 0 z := hasDerivAt_const z _
  have hcD_d : HasDerivAt (fun w ↦ coreCDen R w (branchSqrt R)) (9 * R) z := by
    have hfun : (fun w ↦ coreCDen R w (branchSqrt R)) =
        fun w ↦ 2 * T₀ * (3 * R ^ 2 - 1) + 126 * R ^ 4 + 9 * w * R - 36 * R ^ 2 :=
      funext fun w ↦ by rw [coreCDen_def, coeffB1_def]; dsimp only [T₀]; ring
    rw [hfun]
    have h1 := (hasDerivAt_const z (2 * T₀ * (3 * R ^ 2 - 1) + 126 * R ^ 4)).add
      (((hasDerivAt_id z).const_mul (9 : ℂ)).mul_const R) |>.sub_const (36 * R ^ 2)
    exact h1.congr_deriv (by ring)
  have hL₂_0 : abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2
      (coreCNum R (branchSqrt R) / coreCDen R z (branchSqrt R)) ≠ 0 := by
    rw [coreL2_def] at hL₂_ne
    simpa only [← hc1_eq] using hL₂_ne
  have hquot := (hasDerivAt_abelOp_quotient hA_d hB_d hcN_d hcD_d hcD_ne hcN_ne hsub_ne
    (by simpa [← hc1_eq] using hp.2.2.2.1)
    (by simpa [← hc1_eq] using hp.2.2.2.2.1) hL₂_0).congr_of_eventuallyEq hev_core
  rw [hquot.deriv, ← hc1_eq, ← coreL2_def]
  have hpoly :
      36 * coreCNum R (branchSqrt R) * coreCDen R z (branchSqrt R) ^ 2 *
          (coreCDen R z (branchSqrt R) - coreCNum R (branchSqrt R)) *
          (coreB0 R * (45 * R ^ 2 - 3 * T₀) - coreA0 R z (branchSqrt R) * 0) +
        (0 * coreCDen R z (branchSqrt R) - coreCNum R (branchSqrt R) * (9 * R)) *
          (7 * coreB0 R ^ 2 * coreCDen R z (branchSqrt R) ^ 2 -
            36 * coreA0 R z (branchSqrt R) ^ 2 * coreCNum R (branchSqrt R) *
              (coreCDen R z (branchSqrt R) - coreCNum R (branchSqrt R)) +
            12 * coreA0 R z (branchSqrt R) * coreB0 R * coreCDen R z (branchSqrt R) *
              (2 * coreCDen R z (branchSqrt R) + coreCNum R (branchSqrt R))) =
      9 * coreCNum R (branchSqrt R) * partialZCoeffPoly R z T₀ := by
    rw [partialZCoeffPoly_def, coreCDenT_def, coreCNumT_def, coreA0T_def, coreCNum_def,
      coreCDen_def, coeffB1_def, coreA0_def]
    dsimp only [T₀]
    ring
  rw [hpoly]
  field_simp [hcN_ne, hcD_ne, hsub_ne, hL₂_ne]
  ring

/-- Nonvanishing characterization of `∂_z suleimanovFirstIntegral` on `abDomainℂ`. -/
theorem deriv_snd_suleimanovFirstIntegral_ne_zero_iff {R z : ℂ} (hp : (R, z) ∈ abDomainℂ) :
    deriv (fun w ↦ suleimanovFirstIntegral R w) z ≠ 0 ↔
      partialZCoeffPoly R z (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt R) ≠ 0 := by
  obtain ⟨_, _, _, hcD_ne, _, hsub_ne, _⟩ := core_nondegenerate_of_mem_abDomainℂ hp
  have hL₂_ne : coreL2 R z ≠ 0 := coreL2_ne_zero_of_mem_abDomainℂ hp
  have hW_ne := wronskian_hgSol1_hgSol2_ne_zero hp.2.2.2.1 hp.2.2.2.2.1
  rw [deriv_snd_suleimanovFirstIntegral_eq hp]
  have hden_ne : coreCDen R z (branchSqrt R) ^ 2 *
      (coreCDen R z (branchSqrt R) - coreCNum R (branchSqrt R)) * coreL2 R z ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcD_ne) hsub_ne) (pow_ne_zero 2 hL₂_ne)
  rw [Ne, div_eq_zero_iff, or_iff_left hden_ne, mul_eq_zero, or_iff_left hW_ne,
    mul_eq_zero, or_iff_right (by norm_num : (1 / 8 : ℂ) ≠ 0)]

/-! ### 2. Conservation of `suleimanovFirstIntegral` Along Abel and Kudashev Trajectories -/

/-- Along a complex-analytic solution `z` of Abel's equation Eq. (2.6) inside `abDomainℂ` where
`kudashevNum R (z R) ≠ 0`, `R ↦ suleimanovFirstIntegral R (z R)` has derivative `0`. -/
theorem isAbelODESolℂ_firstIntegral_hasDerivAt_zero {z : ℂ → ℂ} {U : Set ℂ}
    (hz : IsAbelODESolℂ z U) (hdom : ∀ R ∈ U, (R, z R) ∈ abDomainℂ)
    {R₀ : ℂ} (hR₀ : R₀ ∈ U) (hNum : kudashevNum R₀ (z R₀) ≠ 0) :
    HasDerivAt (fun R ↦ suleimanovFirstIntegral R (z R)) 0 R₀ := by
  rw [IsAbelODESolℂ_def] at hz
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry (hdom R₀ hR₀)
  have hp_fderiv := hp_ana.differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) (R₀, z R₀)
  have hR_line : HasDerivAt (fun R : ℂ ↦ (R, z R₀)) ((1 : ℂ), (0 : ℂ)) R₀ :=
    (hasDerivAt_id R₀).prodMk (hasDerivAt_const R₀ (z R₀))
  have hz_line : HasDerivAt (fun w : ℂ ↦ (R₀, w)) ((0 : ℂ), (1 : ℂ)) (z R₀) :=
    (hasDerivAt_const (z R₀) R₀).prodMk (hasDerivAt_id (z R₀))
  have hR_deriv : deriv (fun R ↦ suleimanovFirstIntegral R (z R₀)) R₀ = L (1, 0) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt R₀ hR_line).deriv
  have hz_deriv : deriv (fun w ↦ suleimanovFirstIntegral R₀ w) (z R₀) = L (0, 1) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt (z R₀) hz_line).deriv
  have hz_d := (hz.2 R₀ hR₀).1.hasDerivAt
  have hcurve : HasDerivAt (fun R : ℂ ↦ (R, z R)) ((1 : ℂ), deriv z R₀) R₀ :=
    (hasDerivAt_id R₀).prodMk hz_d
  have hcomp := hp_fderiv.comp_hasDerivAt R₀ hcurve
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ (hdom R₀ hR₀)
  have heq : L ((1 : ℂ), deriv z R₀) = 0 := by
    have hvec : ((1 : ℂ), deriv z R₀) = (1 : ℂ) • ((1 : ℂ), (0 : ℂ)) +
        deriv z R₀ • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← hR_deriv, ← hz_deriv]
    apply mul_left_cancel₀ hNum
    rw [mul_zero, mul_add, ← mul_assoc, (hz.2 R₀ hR₀).2]
    exact hpde
  simpa [Function.comp_def, heq] using hcomp

/-- On any preconnected open set `U`, `suleimanovFirstIntegral R (z R)` is constant along any
complex solution `z` of Abel's equation Eq. (2.6) inside `abDomainℂ` with nonvanishing
`kudashevNum`. -/
theorem isAbelODESolℂ_firstIntegral_is_const {z : ℂ → ℂ} {U : Set ℂ}
    (hconn : IsPreconnected U) (hz : IsAbelODESolℂ z U) (hdom : ∀ R ∈ U, (R, z R) ∈ abDomainℂ)
    (hNum : ∀ R ∈ U, kudashevNum R (z R) ≠ 0) :
    ∃ C : ℂ, ∀ R ∈ U, suleimanovFirstIntegral R (z R) = C := by
  have hU : IsOpen U := (IsAbelODESolℂ_def z U).mp hz |>.1
  exact hU.exists_is_const_of_deriv_eq_zero hconn
    (fun R hR ↦ (isAbelODESolℂ_firstIntegral_hasDerivAt_zero hz hdom hR
      (hNum R hR)).differentiableAt.differentiableWithinAt)
    (fun R hR ↦ (isAbelODESolℂ_firstIntegral_hasDerivAt_zero hz hdom hR (hNum R hR)).deriv)

/-- Along a real solution `z : ℝ → ℝ` of Abel's equation Eq. (2.6) inside `abDomainℝ` where
`kudashevNum (R : ℂ) (z R : ℂ) ≠ 0`, `R ↦ suleimanovFirstIntegral (R : ℂ) (z R : ℂ)` has
derivative `0`. -/
theorem isAbelODESol_firstIntegral_hasDerivAt_zero {z : ℝ → ℝ} {U : Set ℝ}
    (hz : IsAbelODESol z U) (hdom : ∀ R ∈ U, (R, z R) ∈ abDomainℝ)
    {R₀ : ℝ} (hR₀ : R₀ ∈ U) (hNum : kudashevNum (R₀ : ℂ) (z R₀ : ℂ) ≠ 0) :
    HasDerivAt (fun R : ℝ ↦ suleimanovFirstIntegral (R : ℂ) (z R : ℂ)) 0 R₀ := by
  rw [IsAbelODESol_def] at hz
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ (hdom R₀ hR₀)
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry hpC
  have hp_fderivC := hp_ana.differentiableAt.hasFDerivAt
  have hp_fderivR := hp_fderivC.restrictScalars ℝ
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) ((R₀ : ℂ), (z R₀ : ℂ))
  have hR_line : HasDerivAt (fun R : ℂ ↦ (R, (z R₀ : ℂ))) ((1 : ℂ), (0 : ℂ)) (R₀ : ℂ) :=
    (hasDerivAt_id (R₀ : ℂ)).prodMk (hasDerivAt_const (R₀ : ℂ) (z R₀ : ℂ))
  have hz_line : HasDerivAt (fun w : ℂ ↦ ((R₀ : ℂ), w)) ((0 : ℂ), (1 : ℂ)) (z R₀ : ℂ) :=
    (hasDerivAt_const (z R₀ : ℂ) (R₀ : ℂ)).prodMk (hasDerivAt_id (z R₀ : ℂ))
  have hR_deriv : deriv (fun R : ℂ ↦ suleimanovFirstIntegral R (z R₀ : ℂ)) (R₀ : ℂ) = L (1, 0) := by
    simpa [Function.comp_def] using (hp_fderivC.comp_hasDerivAt (R₀ : ℂ) hR_line).deriv
  have hz_deriv : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z R₀ : ℂ) = L (0, 1) := by
    simpa [Function.comp_def] using (hp_fderivC.comp_hasDerivAt (z R₀ : ℂ) hz_line).deriv
  have hz_d : HasDerivAt (fun R : ℝ ↦ (z R : ℂ)) ((deriv z R₀ : ℝ) : ℂ) R₀ :=
    (hz.2 R₀ hR₀).1.hasDerivAt.ofReal_comp
  have hcurve : HasDerivAt (fun R : ℝ ↦ ((R : ℂ), (z R : ℂ)))
      ((1 : ℂ), ((deriv z R₀ : ℝ) : ℂ)) R₀ :=
    (Complex.ofRealCLM.hasDerivAt).prodMk hz_d
  have hcomp := hp_fderivR.comp_hasDerivAt R₀ hcurve
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ hpC
  have habelC : kudashevNum (R₀ : ℂ) (z R₀ : ℂ) * ((deriv z R₀ : ℝ) : ℂ) =
      abelRHS (R₀ : ℂ) (z R₀ : ℂ) := by
    have hreal : ((kudashevNum R₀ (z R₀) * deriv z R₀ : ℝ) : ℂ) = ((abelRHS R₀ (z R₀) : ℝ) : ℂ) :=
      congrArg Complex.ofReal (hz.2 R₀ hR₀).2
    simpa [kudashevNum_def, abelRHS_def] using hreal
  have heq : L ((1 : ℂ), ((deriv z R₀ : ℝ) : ℂ)) = 0 := by
    have hvec : ((1 : ℂ), ((deriv z R₀ : ℝ) : ℂ)) = (1 : ℂ) • ((1 : ℂ), (0 : ℂ)) +
        ((deriv z R₀ : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← hR_deriv, ← hz_deriv]
    apply mul_left_cancel₀ hNum
    rw [mul_zero, mul_add, ← mul_assoc, habelC]
    exact hpde
  simpa [Function.comp_def, heq] using hcomp

/-- On any preconnected open set `U`, `suleimanovFirstIntegral (R : ℂ) (z R : ℂ)` is constant along
any real solution `z` of Abel's equation Eq. (2.6) inside `abDomainℝ` with nonvanishing
`kudashevNum`. -/
theorem isAbelODESol_firstIntegral_is_const {z : ℝ → ℝ} {U : Set ℝ}
    (hconn : IsPreconnected U) (hz : IsAbelODESol z U) (hdom : ∀ R ∈ U, (R, z R) ∈ abDomainℝ)
    (hNum : ∀ R ∈ U, kudashevNum (R : ℂ) (z R : ℂ) ≠ 0) :
    ∃ C : ℂ, ∀ R ∈ U, suleimanovFirstIntegral (R : ℂ) (z R : ℂ) = C := by
  have hU : IsOpen U := (IsAbelODESol_def z U).mp hz |>.1
  exact hU.exists_is_const_of_deriv_eq_zero hconn
    (fun R hR ↦ (isAbelODESol_firstIntegral_hasDerivAt_zero hz hdom hR
      (hNum R hR)).differentiableAt.differentiableWithinAt)
    (fun R hR ↦ (isAbelODESol_firstIntegral_hasDerivAt_zero hz hdom hR (hNum R hR)).deriv)

/-- Along a complex-analytic solution `R` of Kudashev's ODE Eq. (2.5) inside `abDomainℂ`,
`z ↦ suleimanovFirstIntegral (R z) z` has derivative `0`. -/
theorem isKudashevODESolℂ_firstIntegral_hasDerivAt_zero {R : ℂ → ℂ} {V : Set ℂ}
    (hR : IsKudashevODESolℂ R V) (hdom : ∀ z ∈ V, (R z, z) ∈ abDomainℂ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    HasDerivAt (fun z ↦ suleimanovFirstIntegral (R z) z) 0 z₀ := by
  rw [IsKudashevODESolℂ_def] at hR
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry (hdom z₀ hz₀)
  have hp_fderiv := hp_ana.differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) (R z₀, z₀)
  have hR_line : HasDerivAt (fun r : ℂ ↦ (r, z₀)) ((1 : ℂ), (0 : ℂ)) (R z₀) :=
    (hasDerivAt_id (R z₀)).prodMk (hasDerivAt_const (R z₀) z₀)
  have hz_line : HasDerivAt (fun w : ℂ ↦ (R z₀, w)) ((0 : ℂ), (1 : ℂ)) z₀ :=
    (hasDerivAt_const z₀ (R z₀)).prodMk (hasDerivAt_id z₀)
  have hR_deriv : deriv (fun r ↦ suleimanovFirstIntegral r z₀) (R z₀) = L (1, 0) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt (R z₀) hR_line).deriv
  have hz_deriv : deriv (fun w ↦ suleimanovFirstIntegral (R z₀) w) z₀ = L (0, 1) := by
    simpa [Function.comp_def] using (hp_fderiv.comp_hasDerivAt z₀ hz_line).deriv
  obtain ⟨hRd, hden_ne⟩ := hR.2 z₀ hz₀
  have hcurve : HasDerivAt (fun z : ℂ ↦ (R z, z))
      (kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀, (1 : ℂ)) z₀ :=
    hRd.prodMk (hasDerivAt_id z₀)
  have hcomp := hp_fderiv.comp_hasDerivAt (f := fun z : ℂ ↦ (R z, z)) z₀ hcurve
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ (hdom z₀ hz₀)
  dsimp only at hpde
  have heq : L (kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀, (1 : ℂ)) = 0 := by
    have hvec : (kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀, (1 : ℂ)) =
        (kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀) • ((1 : ℂ), (0 : ℂ)) +
          (1 : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← hR_deriv, ← hz_deriv, kudashevDen_eq_abelRHS]
    have habel_ne : abelRHS (R z₀) z₀ ≠ 0 := by rwa [← kudashevDen_eq_abelRHS]
    apply mul_left_cancel₀ habel_ne
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ habel_ne]
    exact hpde
  simpa [Function.comp_def, heq] using hcomp

/-- On any preconnected open set `V`, `suleimanovFirstIntegral (R z) z` is constant along any
complex solution `R` of Kudashev's ODE Eq. (2.5) inside `abDomainℂ`. -/
theorem isKudashevODESolℂ_firstIntegral_is_const {R : ℂ → ℂ} {V : Set ℂ}
    (hconn : IsPreconnected V) (hR : IsKudashevODESolℂ R V) (hdom : ∀ z ∈ V, (R z, z) ∈ abDomainℂ) :
    ∃ C : ℂ, ∀ z ∈ V, suleimanovFirstIntegral (R z) z = C := by
  have hV : IsOpen V := (IsKudashevODESolℂ_def R V).mp hR |>.1
  exact hV.exists_is_const_of_deriv_eq_zero hconn
    (fun z hz ↦ (isKudashevODESolℂ_firstIntegral_hasDerivAt_zero hR hdom
      hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (isKudashevODESolℂ_firstIntegral_hasDerivAt_zero hR hdom hz).deriv)

/-- Along a real solution `R : ℝ → ℝ` of Kudashev's ODE Eq. (2.5) inside `abDomainℝ`,
`z ↦ suleimanovFirstIntegral (R z : ℂ) (z : ℂ)` has derivative `0`. -/
theorem isKudashevODESol_firstIntegral_hasDerivAt_zero {R : ℝ → ℝ} {V : Set ℝ}
    (hR : IsKudashevODESol R V) (hdom : ∀ z ∈ V, (R z, z) ∈ abDomainℝ)
    {z₀ : ℝ} (hz₀ : z₀ ∈ V) :
    HasDerivAt (fun z : ℝ ↦ suleimanovFirstIntegral (R z : ℂ) (z : ℂ)) 0 z₀ := by
  rw [IsKudashevODESol_def] at hR
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ (hdom z₀ hz₀)
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry hpC
  have hp_fderivC := hp_ana.differentiableAt.hasFDerivAt
  have hp_fderivR := hp_fderivC.restrictScalars ℝ
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) ((R z₀ : ℂ), (z₀ : ℂ))
  have hR_line : HasDerivAt (fun r : ℂ ↦ (r, (z₀ : ℂ))) ((1 : ℂ), (0 : ℂ)) (R z₀ : ℂ) :=
    (hasDerivAt_id (R z₀ : ℂ)).prodMk (hasDerivAt_const (R z₀ : ℂ) (z₀ : ℂ))
  have hz_line : HasDerivAt (fun w : ℂ ↦ ((R z₀ : ℂ), w)) ((0 : ℂ), (1 : ℂ)) (z₀ : ℂ) :=
    (hasDerivAt_const (z₀ : ℂ) (R z₀ : ℂ)).prodMk (hasDerivAt_id (z₀ : ℂ))
  have hR_deriv : deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R z₀ : ℂ) = L (1, 0) := by
    simpa [Function.comp_def] using (hp_fderivC.comp_hasDerivAt (R z₀ : ℂ) hR_line).deriv
  have hz_deriv : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R z₀ : ℂ) w) (z₀ : ℂ) = L (0, 1) := by
    simpa [Function.comp_def] using (hp_fderivC.comp_hasDerivAt (z₀ : ℂ) hz_line).deriv
  obtain ⟨hRd, hden_ne⟩ := hR.2 z₀ hz₀
  have hcurve : HasDerivAt (fun z : ℝ ↦ ((R z : ℂ), (z : ℂ)))
      (((kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀ : ℝ) : ℂ), (1 : ℂ)) z₀ :=
    hRd.ofReal_comp.prodMk Complex.ofRealCLM.hasDerivAt
  have hcomp := hp_fderivR.comp_hasDerivAt (f := fun z : ℝ ↦ ((R z : ℂ), (z : ℂ))) z₀ hcurve
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ hpC
  have hratioC : ((kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀ : ℝ) : ℂ) =
      kudashevNum (R z₀ : ℂ) (z₀ : ℂ) / abelRHS (R z₀ : ℂ) (z₀ : ℂ) := by
    rw [kudashevDen_eq_abelRHS]
    simp [kudashevNum_def, abelRHS_def]
  have habel_ne : abelRHS (R z₀ : ℂ) (z₀ : ℂ) ≠ 0 := by
    rw [← kudashevDen_eq_abelRHS]
    have hcast : ((kudashevDen (R z₀) z₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
    simpa [kudashevDen_def] using hcast
  have heq : L (((kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀ : ℝ) : ℂ), (1 : ℂ)) = 0 := by
    have hvec : (((kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀ : ℝ) : ℂ), (1 : ℂ)) =
        ((kudashevNum (R z₀) z₀ / kudashevDen (R z₀) z₀ : ℝ) : ℂ) • ((1 : ℂ), (0 : ℂ)) +
          (1 : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← hR_deriv, ← hz_deriv, hratioC]
    apply mul_left_cancel₀ habel_ne
    rw [mul_zero, mul_add, ← mul_assoc, mul_comm (abelRHS _ _), div_mul_cancel₀ _ habel_ne]
    exact hpde
  dsimp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] at hcomp
  rwa [heq] at hcomp

/-- On any preconnected open set `V`, `suleimanovFirstIntegral (R z : ℂ) (z : ℂ)` is constant along
any real solution `R` of Kudashev's ODE Eq. (2.5) inside `abDomainℝ`. -/
theorem isKudashevODESol_firstIntegral_is_const {R : ℝ → ℝ} {V : Set ℝ}
    (hconn : IsPreconnected V) (hR : IsKudashevODESol R V) (hdom : ∀ z ∈ V, (R z, z) ∈ abDomainℝ) :
    ∃ C : ℂ, ∀ z ∈ V, suleimanovFirstIntegral (R z : ℂ) (z : ℂ) = C := by
  have hV : IsOpen V := (IsKudashevODESol_def R V).mp hR |>.1
  exact hV.exists_is_const_of_deriv_eq_zero hconn
    (fun z hz ↦ (isKudashevODESol_firstIntegral_hasDerivAt_zero hR hdom
      hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (isKudashevODESol_firstIntegral_hasDerivAt_zero hR hdom hz).deriv)

end Papers.arxiv_2109_06512
