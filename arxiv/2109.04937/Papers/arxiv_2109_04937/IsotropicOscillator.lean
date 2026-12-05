module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2109_04937.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Conformally Euclidean Isotropic Oscillator with Linear Terms

Formalization under standard Lean axioms of Sections 2.1 and 6 of J. F. Carinena, M. F. Ranada,
and M. Santander, *Superintegrability of 3-dimensional Hamiltonian systems with conformally
Euclidean metrics. Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`), covering
the conformally Euclidean 3-dimensional isotropic oscillator with linear potential terms
`k₂ x + k₃ y + k₄ z` and conformal factor `μ(q) = (1 - λ ‖q‖²)⁻¹`. Five-integral functional
independence, Proposition 1, and the free-particle rank bound are proved in
`Papers.«arxiv-2109.04937».IsotropicOscillatorSuperint`.

## Main declarations

- **Phase-space domain & Hamiltonians**: `isotropicPhaseDomain`, `convex_isotropicPhaseDomain`,
  `isConnected_isotropicPhaseDomain`, `isotropicMu`, `ham111`, `ham111Mu`, `ham111MuOn`,
  `tendsto_ham111Mu_zero`.
- **Linear and quadratic first integrals**: `linearIntegralI`, `isFirstIntegral_linearIntegralI`,
  `diagQuad`, `kxxLam`, `kyyLam`, `kzzLam`, `offDiagQuad`, `kxyLam`, `kyzLam`, `kzxLam`,
  `fradkinMatrix`, `kxxLam_add_kyyLam_add_kzzLam`, `isFirstIntegral_diagQuad`,
  `isFirstIntegral_offDiagQuad`, `isFirstIntegral_fradkinMatrix`, `poissonBracket_diagQuad`.
- **Complete integrability & analyticity**: `contDiffOn_ham111Mu`, `contDiffOn_offDiagQuad`,
  `contDiffOn_diagQuad`, `fderiv_offDiagQuad_apply`, `fderiv_diagQuad_apply`,
  `dense_setOf_isRegularPoint_diagQuad`, `wedge_diagQuad_ne_zero`, `isIntegrableSystem_diagQuad`.
- **Fradkin matrix identities**: `fradkinMatrix_trace`, `fradkinMatrix_mulVec_angMom`,
  `fradkinMatrix_mulVec_angMom_zero`, `fradkin_quad_xy`, `fradkin_quad_yz`, `fradkin_quad_zx`,
  `fradkin_minor_xy`, `fradkin_minor_yz`, `fradkin_contract_pos_pos`, `fradkin_contract_pos_mom`,
  `fradkin_contract_mom_mom`.

## Source correspondence

- Section 2.1 of `main.tex` (Equations (4)–(9)): conformal
  Hamiltonian `H_μ`, Euclidean limit `λ → 0`, angular-momentum linear integral `I`, six quadratic
  integrals `K_{abλ}`, involution, and three-integral functional independence.
- Section 6 Appendix of `main.tex`: trace, angular-momentum
  eigenvector identity, quadratic/minor relations, and position/momentum contractions of
  `[K_{ij}]`.

-/

public section

namespace Papers.arxiv_2109_04937

open Filter Function Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

/-! ### Phase-space domain and conformal Hamiltonian -/

/-- Open phase-space domain `{z : Phase3 | 0 < 1 - lam * ‖z.1‖ ^ 2}` on which the conformal
multiplier `μ(q) = (1 - λ ‖q‖²)⁻¹` is positive and regular. -/
def isotropicPhaseDomain (lam : ℝ) : TopologicalSpace.Opens Phase3 where
  carrier := {z : Phase3 | 0 < 1 - lam * ‖z.1‖ ^ 2}
  is_open' := isOpen_lt continuous_const
    (continuous_const.sub (continuous_const.mul (continuous_fst.norm.pow 2)))

/-- Definitional membership characterization for `isotropicPhaseDomain`. -/
@[simp]
theorem mem_isotropicPhaseDomain_iff (lam : ℝ) (z : Phase3) :
    z ∈ isotropicPhaseDomain lam ↔ 0 < 1 - lam * ‖z.1‖ ^ 2 := by
  rfl

/-- The origin `(0, 0)` lies in `isotropicPhaseDomain lam` for every parameter `lam : ℝ`. -/
theorem zero_mem_isotropicPhaseDomain (lam : ℝ) : (0 : Phase3) ∈ isotropicPhaseDomain lam := by
  simp

/-- The conformal denominator `1 - lam * ‖z.1‖ ^ 2` is strictly positive on
`isotropicPhaseDomain lam`. -/
theorem one_sub_mul_norm_sq_pos {lam : ℝ} {z : Phase3} (hz : z ∈ isotropicPhaseDomain lam) :
    0 < 1 - lam * ‖z.1‖ ^ 2 :=
  hz

/-- The conformal denominator `1 - lam * ‖z.1‖ ^ 2` is nonzero on `isotropicPhaseDomain lam`. -/
theorem one_sub_mul_norm_sq_ne_zero {lam : ℝ} {z : Phase3} (hz : z ∈ isotropicPhaseDomain lam) :
    1 - lam * ‖z.1‖ ^ 2 ≠ 0 :=
  (one_sub_mul_norm_sq_pos hz).ne'

/-- When `lam ≤ 0`, `isotropicPhaseDomain lam` is the entire phase space. -/
theorem isotropicPhaseDomain_eq_top_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    isotropicPhaseDomain lam = ⊤ := by
  ext z
  simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
  change 0 < 1 - lam * ‖z.1‖ ^ 2
  have h1 : lam * ‖z.1‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
  linarith

/-- The phase-space domain `isotropicPhaseDomain lam` is convex for every `lam : ℝ`. -/
theorem convex_isotropicPhaseDomain (lam : ℝ) :
    Convex ℝ (isotropicPhaseDomain lam : Set Phase3) := by
  intro x hx y hy a b ha hb hab
  change 0 < 1 - lam * ‖(a • x + b • y).1‖ ^ 2
  have hx' : 0 < 1 - lam * ‖x.1‖ ^ 2 := hx
  have hy' : 0 < 1 - lam * ‖y.1‖ ^ 2 := hy
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
  rcases le_or_gt lam 0 with hlam | hlam
  · have hnonpos : lam * ‖a • x.1 + b • y.1‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
    linarith
  · have hconv : ‖a • x.1 + b • y.1‖ ^ 2 ≤ a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2 := by
      have hdiff : a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2 - ‖a • x.1 + b • y.1‖ ^ 2 =
          a * b * ‖x.1 - y.1‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
        rw [real_inner_comm y.1 x.1]
        calc a * ⟪x.1, x.1⟫_ℝ + b * ⟪y.1, y.1⟫_ℝ -
              (a * (a * ⟪x.1, x.1⟫_ℝ + b * ⟪y.1, x.1⟫_ℝ) +
                b * (a * ⟪y.1, x.1⟫_ℝ + b * ⟪y.1, y.1⟫_ℝ))
            = (a + b) * (a * ⟪x.1, x.1⟫_ℝ + b * ⟪y.1, y.1⟫_ℝ) -
                (a * (a * ⟪x.1, x.1⟫_ℝ + b * ⟪y.1, x.1⟫_ℝ) +
                  b * (a * ⟪y.1, x.1⟫_ℝ + b * ⟪y.1, y.1⟫_ℝ)) := by rw [hab, one_mul]
          _ = a * b * (⟪x.1, x.1⟫_ℝ - ⟪y.1, x.1⟫_ℝ - (⟪y.1, x.1⟫_ℝ - ⟪y.1, y.1⟫_ℝ)) := by ring
      have hnonneg : 0 ≤ a * b * ‖x.1 - y.1‖ ^ 2 := by positivity
      linarith
    have hmul : lam * ‖a • x.1 + b • y.1‖ ^ 2 ≤ lam * (a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hconv hlam.le
    have hcomb : 1 - lam * (a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2) =
        a * (1 - lam * ‖x.1‖ ^ 2) + b * (1 - lam * ‖y.1‖ ^ 2) := by
      calc 1 - lam * (a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2)
          = (a + b) - lam * (a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2) := by rw [hab]
        _ = a * (1 - lam * ‖x.1‖ ^ 2) + b * (1 - lam * ‖y.1‖ ^ 2) := by ring
    have hpos : 0 < a * (1 - lam * ‖x.1‖ ^ 2) + b * (1 - lam * ‖y.1‖ ^ 2) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        rw [hab, one_mul, zero_mul, zero_add]
        exact hy'
      · have h1 : 0 < a * (1 - lam * ‖x.1‖ ^ 2) := mul_pos ha_pos hx'
        have h2 : 0 ≤ b * (1 - lam * ‖y.1‖ ^ 2) := mul_nonneg hb hy'.le
        linarith
    linarith

/-- The phase-space domain `isotropicPhaseDomain lam` is preconnected for every `lam : ℝ`. -/
theorem isPreconnected_isotropicPhaseDomain (lam : ℝ) :
    IsPreconnected (isotropicPhaseDomain lam : Set Phase3) :=
  (convex_isotropicPhaseDomain lam).isPreconnected

/-- The phase-space domain `isotropicPhaseDomain lam` is connected for every `lam : ℝ`. -/
theorem isConnected_isotropicPhaseDomain (lam : ℝ) :
    IsConnected (isotropicPhaseDomain lam : Set Phase3) :=
  ⟨⟨0, zero_mem_isotropicPhaseDomain lam⟩, isPreconnected_isotropicPhaseDomain lam⟩

/-- Sundman conformal multiplier `μ(q) = (1 - λ ‖q‖²)⁻¹`. -/
def isotropicMu (lam : ℝ) (z : Phase3) : ℝ :=
  (1 - lam * ‖z.1‖ ^ 2)⁻¹

/-- Definitional equation for `isotropicMu`. -/
theorem isotropicMu_def (lam : ℝ) (z : Phase3) :
    isotropicMu lam z = (1 - lam * ‖z.1‖ ^ 2)⁻¹ := by
  rfl

/-- Euclidean isotropic oscillator Hamiltonian with linear terms `k₂ x + k₃ y + k₄ z`. -/
def ham111 (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (k₁ * ‖z.1‖ ^ 2 + k₂ * z.1 0 + k₃ * z.1 1 + k₄ * z.1 2)

/-- Definitional equation for `ham111`. -/
theorem ham111_def (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    ham111 k₁ k₂ k₃ k₄ z =
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (k₁ * ‖z.1‖ ^ 2 + k₂ * z.1 0 + k₃ * z.1 1 + k₄ * z.1 2) := by
  rfl

/-- Conformally Euclidean isotropic oscillator Hamiltonian `H_μ = μ H_{111}`. -/
def ham111Mu (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  isotropicMu lam z * ham111 k₁ k₂ k₃ k₄ z

/-- Definitional equation for `ham111Mu`. -/
theorem ham111Mu_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    ham111Mu k₁ k₂ k₃ k₄ lam z = isotropicMu lam z * ham111 k₁ k₂ k₃ k₄ z := by
  rfl

/-- Restriction of the conformal Hamiltonian `ham111Mu` to `isotropicPhaseDomain lam`. -/
def ham111MuOn (k₁ k₂ k₃ k₄ lam : ℝ) (z : isotropicPhaseDomain lam) : ℝ :=
  ham111Mu k₁ k₂ k₃ k₄ lam z.1

/-- Definitional equation for `ham111MuOn`. -/
theorem ham111MuOn_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : isotropicPhaseDomain lam) :
    ham111MuOn k₁ k₂ k₃ k₄ lam z = ham111Mu k₁ k₂ k₃ k₄ lam z.1 := by
  rfl

/-- Euclidean limit `lim_{λ → 0} H_μ(q, p) = H_{111}(q, p)` at every phase-space point. -/
theorem tendsto_ham111Mu_zero (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    Filter.Tendsto (fun lam ↦ ham111Mu k₁ k₂ k₃ k₄ lam z) (nhds 0)
      (nhds (ham111 k₁ k₂ k₃ k₄ z)) := by
  have hden : Filter.Tendsto (fun lam : ℝ ↦ 1 - lam * ‖z.1‖ ^ 2) (nhds 0) (nhds 1) := by
    have hc : Continuous (fun lam : ℝ ↦ 1 - lam * ‖z.1‖ ^ 2) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa using hc.tendsto 0
  have hinv : Filter.Tendsto (fun lam : ℝ ↦ isotropicMu lam z) (nhds 0) (nhds 1) := by
    simpa [isotropicMu] using hden.inv₀ one_ne_zero
  simpa [ham111Mu] using hinv.mul_const (ham111 k₁ k₂ k₃ k₄ z)

/-! ### Linear and quadratic first integrals -/

/-- Linear first integral `I = k₂ J₁ + k₃ J₂ + k₄ J₃` associated with rotational symmetry about
the linear force vector `(k₂, k₃, k₄)`. -/
def linearIntegralI (k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  k₂ * angMom 0 z + k₃ * angMom 1 z + k₄ * angMom 2 z

/-- Definitional equation for `linearIntegralI`. -/
theorem linearIntegralI_def (k₂ k₃ k₄ : ℝ) (z : Phase3) :
    linearIntegralI k₂ k₃ k₄ z = k₂ * angMom 0 z + k₃ * angMom 1 z + k₄ * angMom 2 z := by
  rfl

/-- Diagonal quadratic integral `K_{aaλ}` associated with coordinate axis `a : Fin 3`. -/
def diagQuad (a : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) : ℝ :=
  z.2 a ^ 2 + 2 * (k₁ * z.1 a ^ 2 + lin a * z.1 a) + 2 * lam * z.1 a ^ 2 * Hμ z

/-- Definitional equation for `diagQuad`. -/
theorem diagQuad_def (a : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) :
    diagQuad a k₁ lin lam Hμ z =
      z.2 a ^ 2 + 2 * (k₁ * z.1 a ^ 2 + lin a * z.1 a) + 2 * lam * z.1 a ^ 2 * Hμ z := by
  rfl

/-- First diagonal quadratic integral `K_{xxλ}`. -/
def kxxLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  diagQuad 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kxxLam`. -/
theorem kxxLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kxxLam k₁ k₂ k₃ k₄ lam z =
      diagQuad 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Second diagonal quadratic integral `K_{yyλ}`. -/
def kyyLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  diagQuad 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kyyLam`. -/
theorem kyyLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kyyLam k₁ k₂ k₃ k₄ lam z =
      diagQuad 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Third diagonal quadratic integral `K_{zzλ}`. -/
def kzzLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  diagQuad 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kzzLam`. -/
theorem kzzLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kzzLam k₁ k₂ k₃ k₄ lam z =
      diagQuad 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Off-diagonal quadratic integral `K_{abλ}` associated with coordinate axes `a, b : Fin 3`. -/
def offDiagQuad (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) : ℝ :=
  z.2 a * z.2 b + (2 * k₁ * z.1 a * z.1 b + lin b * z.1 a + lin a * z.1 b) +
    2 * lam * z.1 a * z.1 b * Hμ z

/-- Definitional equation for `offDiagQuad`. -/
theorem offDiagQuad_def (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) :
    offDiagQuad a b k₁ lin lam Hμ z =
      z.2 a * z.2 b + (2 * k₁ * z.1 a * z.1 b + lin b * z.1 a + lin a * z.1 b) +
        2 * lam * z.1 a * z.1 b * Hμ z := by
  rfl

/-- Diagonal specialization of `offDiagQuad` equals `diagQuad`. -/
theorem offDiagQuad_self (a : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) :
    offDiagQuad a a k₁ lin lam Hμ z = diagQuad a k₁ lin lam Hμ z := by
  simp only [offDiagQuad, diagQuad]
  ring

/-- Symmetry of `offDiagQuad` in its two coordinate indices. -/
theorem offDiagQuad_comm (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ) (Hμ : Phase3 → ℝ)
    (z : Phase3) :
    offDiagQuad a b k₁ lin lam Hμ z = offDiagQuad b a k₁ lin lam Hμ z := by
  simp only [offDiagQuad]
  ring

/-- First off-diagonal quadratic integral `K_{xyλ}`. -/
def kxyLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  offDiagQuad 0 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kxyLam`. -/
theorem kxyLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kxyLam k₁ k₂ k₃ k₄ lam z =
      offDiagQuad 0 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Second off-diagonal quadratic integral `K_{yzλ}`. -/
def kyzLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  offDiagQuad 1 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kyzLam`. -/
theorem kyzLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kyzLam k₁ k₂ k₃ k₄ lam z =
      offDiagQuad 1 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Third off-diagonal quadratic integral `K_{zxλ}`. -/
def kzxLam (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ :=
  offDiagQuad 2 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Definitional equation for `kzxLam`. -/
theorem kzxLam_def (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kzxLam k₁ k₂ k₃ k₄ lam z =
      offDiagQuad 2 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Symmetric `3 × 3` Fradkin matrix `[K_{abλ}]` of quadratic first integrals. -/
def fradkinMatrix (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- Entry formula for `fradkinMatrix`. -/
@[simp]
theorem fradkinMatrix_apply (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) (a b : Fin 3) :
    fradkinMatrix k₁ k₂ k₃ k₄ lam z a b =
      offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z := by
  rfl

/-- Symmetry of `fradkinMatrix`. -/
theorem fradkinMatrix_isSymm (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    (fradkinMatrix k₁ k₂ k₃ k₄ lam z).IsSymm := by
  ext a b
  exact offDiagQuad_comm b a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z

/-- The sum of the three diagonal quadratic integrals equals `2 H_μ` on
`isotropicPhaseDomain lam`. -/
theorem kxxLam_add_kyyLam_add_kzzLam (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    kxxLam k₁ k₂ k₃ k₄ lam z + kyyLam k₁ k₂ k₃ k₄ lam z + kzzLam k₁ k₂ k₃ k₄ lam z =
      2 * ham111Mu k₁ k₂ k₃ k₄ lam z := by
  have hden : 1 - lam * (z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2) ≠ 0 := by
    simpa [norm_sq_eq_coords] using one_sub_mul_norm_sq_ne_zero hz
  simp only [kxxLam, kyyLam, kzzLam, diagQuad, ham111Mu, isotropicMu, ham111, norm_sq_eq_coords,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-! ### Partial gradients, analyticity, and Poisson-bracket conservation -/

/-- Position gradient of the Euclidean isotropic oscillator Hamiltonian `ham111`. -/
def ham111GradQ (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : E3 :=
  (2 * k₁) • z.1 + k₂ • e3 0 + k₃ • e3 1 + k₄ • e3 2

/-- Definitional equation for `ham111GradQ`. -/
theorem ham111GradQ_def (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    ham111GradQ k₁ k₂ k₃ k₄ z =
      (2 * k₁) • z.1 + k₂ • e3 0 + k₃ • e3 1 + k₄ • e3 2 := by
  rfl

/-- Inner product of `ham111GradQ` with the `i`-th standard basis vector `e3 i`. -/
theorem inner_ham111GradQ_e3 (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) (i : Fin 3) :
    ⟪ham111GradQ k₁ k₂ k₃ k₄ z, e3 i⟫_ℝ = 2 * k₁ * z.1 i + ![k₂, k₃, k₄] i := by
  simp only [ham111GradQ, inner_add_left, inner_smul_left, inner_e3_right, e3_apply, conj_trivial]
  fin_cases i <;> simp

private lemma hasFDerivAt_isotropicMu {lam : ℝ} {z : Phase3} (hz : z ∈ isotropicPhaseDomain lam) :
    HasFDerivAt (isotropicMu lam)
      ((innerSL ℝ ((2 * lam * isotropicMu lam z ^ 2) • z.1)).coprod 0) z := by
  have hden : HasFDerivAt (fun y : Phase3 ↦ 1 - lam * ‖y.1‖ ^ 2)
      ((innerSL ℝ ((-2 * lam) • z.1)).coprod 0) z := by
    refine (((hasFDerivAt_qNormSq z).const_mul lam).const_sub (1 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [neg_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      zero_apply, inner_zero_left, add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  refine ((hasFDerivAt_inv (one_sub_mul_norm_sq_ne_zero hz)).comp z hden).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, zero_apply, add_zero,
    smul_eq_mul, inner_smul_left, conj_trivial, isotropicMu, inv_pow]
  ring

private lemma hasFDerivAt_ham111 (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    HasFDerivAt (ham111 k₁ k₂ k₃ k₄)
      ((innerSL ℝ (ham111GradQ k₁ k₂ k₃ k₄ z)).coprod (innerSL ℝ z.2)) z := by
  have h1 : HasFDerivAt (fun y : Phase3 ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2)
      ((innerSL ℝ (0 : E3)).coprod (innerSL ℝ z.2)) z := by
    refine ((hasFDerivAt_pNormSq z).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.coprod_apply, smul_apply, innerSL_apply_apply, inner_zero_left,
      zero_add, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  have h2 : HasFDerivAt (fun y : Phase3 ↦ k₁ * ‖y.1‖ ^ 2)
      ((innerSL ℝ ((2 * k₁) • z.1)).coprod 0) z := by
    refine ((hasFDerivAt_qNormSq z).const_mul k₁).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.coprod_apply, smul_apply, innerSL_apply_apply, zero_apply,
      inner_zero_left, add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  have h3 := (hasFDerivAt_qCoord 0 z).const_mul k₂
  have h4 := (hasFDerivAt_qCoord 1 z).const_mul k₃
  have h5 := (hasFDerivAt_qCoord 2 z).const_mul k₄
  have hsum : (fun y : Phase3 ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2 +
      (k₁ * ‖y.1‖ ^ 2 + k₂ * y.1 0 + k₃ * y.1 1 + k₄ * y.1 2)) = ham111 k₁ k₂ k₃ k₄ := rfl
  rw [← hsum]
  refine (h1.add (((h2.add h3).add h4).add h5)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ham111GradQ, add_apply, ContinuousLinearMap.coprod_apply, smul_apply,
    innerSL_apply_apply, zero_apply, inner_zero_left, zero_add, add_zero, smul_eq_mul,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

private lemma hasFDerivAt_ham111Mu (k₁ k₂ k₃ k₄ : ℝ) {lam : ℝ} {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    HasFDerivAt (ham111Mu k₁ k₂ k₃ k₄ lam)
      ((innerSL ℝ (isotropicMu lam z • ham111GradQ k₁ k₂ k₃ k₄ z +
        ham111 k₁ k₂ k₃ k₄ z • ((2 * lam * isotropicMu lam z ^ 2) • z.1))).coprod
        (innerSL ℝ (isotropicMu lam z • z.2))) z := by
  refine ((hasFDerivAt_isotropicMu hz).mul (hasFDerivAt_ham111 k₁ k₂ k₃ k₄ z)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]
  ring

private lemma hasFDerivAt_linearIntegralI (k₂ k₃ k₄ : ℝ) (z : Phase3) :
    HasFDerivAt (linearIntegralI k₂ k₃ k₄)
      ((innerSL ℝ ((k₄ * z.2 1 - k₃ * z.2 2) • e3 0 +
          (k₂ * z.2 2 - k₄ * z.2 0) • e3 1 +
          (k₃ * z.2 0 - k₂ * z.2 1) • e3 2)).coprod
        (innerSL ℝ ((k₃ * z.1 2 - k₄ * z.1 1) • e3 0 +
          (k₄ * z.1 0 - k₂ * z.1 2) • e3 1 +
          (k₂ * z.1 1 - k₃ * z.1 0) • e3 2))) z := by
  have hJ0 := ((hasFDerivAt_qCoord 1 z).mul (hasFDerivAt_pCoord 2 z)).sub
    ((hasFDerivAt_qCoord 2 z).mul (hasFDerivAt_pCoord 1 z))
  have hJ1 := ((hasFDerivAt_qCoord 2 z).mul (hasFDerivAt_pCoord 0 z)).sub
    ((hasFDerivAt_qCoord 0 z).mul (hasFDerivAt_pCoord 2 z))
  have hJ2 := ((hasFDerivAt_qCoord 0 z).mul (hasFDerivAt_pCoord 1 z)).sub
    ((hasFDerivAt_qCoord 1 z).mul (hasFDerivAt_pCoord 0 z))
  have hI : (fun y : Phase3 ↦
      k₂ * (y.1 1 * y.2 2 - y.1 2 * y.2 1) +
      k₃ * (y.1 2 * y.2 0 - y.1 0 * y.2 2) +
      k₄ * (y.1 0 * y.2 1 - y.1 1 * y.2 0)) = linearIntegralI k₂ k₃ k₄ := by
    ext y
    simp only [linearIntegralI, angMom_zero, angMom_one, angMom_two]
  rw [← hI]
  refine (((hJ0.const_mul k₂).add (hJ1.const_mul k₃)).add (hJ2.const_mul k₄)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, inner_zero_left, zero_add, add_zero, smul_eq_mul,
    inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

private lemma hasFDerivAt_zero_coprod (z : Phase3) :
    HasFDerivAt (fun _ : Phase3 ↦ (0 : ℝ)) ((innerSL ℝ (0 : E3)).coprod 0) z := by
  refine (hasFDerivAt_const (0 : ℝ) z).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- The linear angular-momentum combination `I = k₂ J₁ + k₃ J₂ + k₄ J₃` is a first integral of
`H_μ` on `isotropicPhaseDomain lam`. -/
theorem isFirstIntegral_linearIntegralI (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (isotropicPhaseDomain lam) (linearIntegralI k₂ k₃ k₄)) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  have hz : z.1 ∈ isotropicPhaseDomain lam := z.2
  have hI_diff : DifferentiableAt ℝ (linearIntegralI k₂ k₃ k₄) z.1 :=
    (hasFDerivAt_linearIntegralI k₂ k₃ k₄ z.1).differentiableAt
  have hH_diff : DifferentiableAt ℝ (ham111Mu k₁ k₂ k₃ k₄ lam) z.1 :=
    (hasFDerivAt_ham111Mu k₁ k₂ k₃ k₄ hz).differentiableAt
  have hH_eq : ham111MuOn k₁ k₂ k₃ k₄ lam =
      Set.domRestrict (isotropicPhaseDomain lam) (ham111Mu k₁ k₂ k₃ k₄ lam) := rfl
  rw [hH_eq, stdSymplecticFormOn_poissonBracket_eq hI_diff hH_diff]
  have hcon := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_ham111 k₁ k₂ k₃ k₄ z.1)
    (hasFDerivAt_linearIntegralI k₂ k₃ k₄ z.1)
    (hasFDerivAt_isotropicMu hz)
    (hasFDerivAt_zero_coprod z.1)
  have hrew : (fun y : Phase3 ↦ linearIntegralI k₂ k₃ k₄ y +
      (0 : ℝ) * (isotropicMu lam y * ham111 k₁ k₂ k₃ k₄ y)) = linearIntegralI k₂ k₃ k₄ := by
    ext y
    ring
  rw [hrew] at hcon
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket (linearIntegralI k₂ k₃ k₄)
    (fun y ↦ isotropicMu lam y * ham111 k₁ k₂ k₃ k₄ y) z.1 = 0
  rw [hcon]
  simp only [ham111GradQ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_zero_left, mul_zero, zero_sub, inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  simp
  ring

private def offDiagBase (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (z : Phase3) : ℝ :=
  z.2 a * z.2 b + (2 * k₁ * z.1 a * z.1 b + lin b * z.1 a + lin a * z.1 b)

private def offDiagShift (a b : Fin 3) (lam : ℝ) (z : Phase3) : ℝ :=
  2 * lam * z.1 a * z.1 b

private lemma hasFDerivAt_offDiagBase (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (z : Phase3) :
    HasFDerivAt (offDiagBase a b k₁ lin)
      ((innerSL ℝ ((2 * k₁ * z.1 b + lin b) • e3 a +
          (2 * k₁ * z.1 a + lin a) • e3 b)).coprod
        (innerSL ℝ (z.2 b • e3 a + z.2 a • e3 b))) z := by
  have hp := (hasFDerivAt_pCoord a z).mul (hasFDerivAt_pCoord b z)
  have hq := ((hasFDerivAt_qCoord a z).mul (hasFDerivAt_qCoord b z)).const_mul (2 * k₁)
  have hla := (hasFDerivAt_qCoord a z).const_mul (lin b)
  have hlb := (hasFDerivAt_qCoord b z).const_mul (lin a)
  have heq : (fun y : Phase3 ↦ y.2 a * y.2 b +
      (2 * k₁ * (y.1 a * y.1 b) + lin b * y.1 a + lin a * y.1 b)) = offDiagBase a b k₁ lin := by
    ext y
    simp only [offDiagBase]
    ring
  rw [← heq]
  refine (hp.add ((hq.add hla).add hlb)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, inner_zero_left, zero_add, add_zero, smul_eq_mul, inner_add_left, inner_smul_left,
    inner_e3_left, conj_trivial]
  ring

private lemma hasFDerivAt_offDiagShift (a b : Fin 3) (lam : ℝ) (z : Phase3) :
    HasFDerivAt (offDiagShift a b lam)
      ((innerSL ℝ ((2 * lam * z.1 b) • e3 a + (2 * lam * z.1 a) • e3 b)).coprod 0) z := by
  have heq : (fun y : Phase3 ↦ 2 * lam * (y.1 a * y.1 b)) = offDiagShift a b lam := by
    ext y
    simp only [offDiagShift]
    ring
  rw [← heq]
  refine (((hasFDerivAt_qCoord a z).mul (hasFDerivAt_qCoord b z)).const_mul
    (2 * lam)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial]
  ring

private lemma offDiagQuad_eq_add_mul (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ)
    (Hμ : Phase3 → ℝ) (z : Phase3) :
    offDiagQuad a b k₁ lin lam Hμ z =
      offDiagBase a b k₁ lin z + offDiagShift a b lam z * Hμ z := by
  simp only [offDiagQuad, offDiagBase, offDiagShift]

private lemma poissonBracket_offDiagQuad_ham (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))
      (ham111Mu k₁ k₂ k₃ k₄ lam) z = 0 := by
  have hcon := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_ham111 k₁ k₂ k₃ k₄ z)
    (hasFDerivAt_offDiagBase a b k₁ ![k₂, k₃, k₄] z)
    (hasFDerivAt_isotropicMu hz)
    (hasFDerivAt_offDiagShift a b lam z)
  have heq1 : (fun y : Phase3 ↦ offDiagBase a b k₁ ![k₂, k₃, k₄] y +
      offDiagShift a b lam y * (isotropicMu lam y * ham111 k₁ k₂ k₃ k₄ y)) =
      offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) := by
    ext y
    exact (offDiagQuad_eq_add_mul a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) y).symm
  have heq2 : (fun y : Phase3 ↦ isotropicMu lam y * ham111 k₁ k₂ k₃ k₄ y) =
      ham111Mu k₁ k₂ k₃ k₄ lam := rfl
  rw [heq1, heq2] at hcon
  rw [hcon]
  simp only [ham111GradQ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma differentiableAt_offDiagQuad (a b : Fin 3) (k₁ : ℝ) (lin : Fin 3 → ℝ) (lam : ℝ)
    {Hμ : Phase3 → ℝ} {z : Phase3} (hHμ : DifferentiableAt ℝ Hμ z) :
    DifferentiableAt ℝ (offDiagQuad a b k₁ lin lam Hμ) z := by
  have heq : offDiagQuad a b k₁ lin lam Hμ =
      fun y ↦ offDiagBase a b k₁ lin y + offDiagShift a b lam y * Hμ y :=
    funext (offDiagQuad_eq_add_mul a b k₁ lin lam Hμ)
  rw [heq]
  exact (hasFDerivAt_offDiagBase a b k₁ lin z).differentiableAt.add
    ((hasFDerivAt_offDiagShift a b lam z).differentiableAt.mul hHμ)

/-- Every quadratic integral `K_{abλ}` (`a, b : Fin 3`) is a first integral of `H_μ` on
`isotropicPhaseDomain lam`. -/
theorem isFirstIntegral_offDiagQuad (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (isotropicPhaseDomain lam)
        (offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  have hz : z.1 ∈ isotropicPhaseDomain lam := z.2
  have hH_diff : DifferentiableAt ℝ (ham111Mu k₁ k₂ k₃ k₄ lam) z.1 :=
    (hasFDerivAt_ham111Mu k₁ k₂ k₃ k₄ hz).differentiableAt
  have hK_diff : DifferentiableAt ℝ
      (offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) z.1 :=
    differentiableAt_offDiagQuad a b k₁ ![k₂, k₃, k₄] lam hH_diff
  have hH_eq : ham111MuOn k₁ k₂ k₃ k₄ lam =
      Set.domRestrict (isotropicPhaseDomain lam) (ham111Mu k₁ k₂ k₃ k₄ lam) := rfl
  rw [hH_eq, stdSymplecticFormOn_poissonBracket_eq hK_diff hH_diff]
  exact poissonBracket_offDiagQuad_ham a b k₁ k₂ k₃ k₄ lam hz

/-- Every diagonal quadratic integral `K_{aaλ}` (`a : Fin 3`) is a first integral of `H_μ` on
`isotropicPhaseDomain lam`. -/
theorem isFirstIntegral_diagQuad (a : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (isotropicPhaseDomain lam)
        (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))) := by
  have heq : Set.domRestrict (isotropicPhaseDomain lam)
      (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) =
      Set.domRestrict (isotropicPhaseDomain lam)
        (offDiagQuad a a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) :=
    funext fun z ↦ (offDiagQuad_self a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1).symm
  rw [heq]
  exact isFirstIntegral_offDiagQuad a a k₁ k₂ k₃ k₄ lam

/-- Every entry `K_{abλ}` of `fradkinMatrix` is a first integral of `H_μ` on
`isotropicPhaseDomain lam`. -/
theorem isFirstIntegral_fradkinMatrix (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (isotropicPhaseDomain lam) fun z ↦ fradkinMatrix k₁ k₂ k₃ k₄ lam z a b) :=
  isFirstIntegral_offDiagQuad a b k₁ k₂ k₃ k₄ lam

/-- The three diagonal quadratic integrals `K_{xxλ}, K_{yyλ}, K_{zzλ}` pairwise Poisson-commute
on `isotropicPhaseDomain lam`. -/
theorem poissonBracket_diagQuad (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ)
    (z : isotropicPhaseDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).poissonBracket
      (Set.domRestrict (isotropicPhaseDomain lam)
        (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)))
      (Set.domRestrict (isotropicPhaseDomain lam)
        (diagQuad b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))) z = 0 := by
  have hz : z.1 ∈ isotropicPhaseDomain lam := z.2
  have hH_diff : DifferentiableAt ℝ (ham111Mu k₁ k₂ k₃ k₄ lam) z.1 :=
    (hasFDerivAt_ham111Mu k₁ k₂ k₃ k₄ hz).differentiableAt
  have heqa : Set.domRestrict (isotropicPhaseDomain lam)
      (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) =
      Set.domRestrict (isotropicPhaseDomain lam)
        (offDiagQuad a a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) :=
    funext fun y ↦ (offDiagQuad_self a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) y.1).symm
  have heqb : Set.domRestrict (isotropicPhaseDomain lam)
      (diagQuad b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) =
      Set.domRestrict (isotropicPhaseDomain lam)
        (offDiagQuad b b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) :=
    funext fun y ↦ (offDiagQuad_self b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) y.1).symm
  rw [heqa, heqb]
  have hKa_diff := differentiableAt_offDiagQuad a a k₁ ![k₂, k₃, k₄] lam hH_diff
  have hKb_diff := differentiableAt_offDiagQuad b b k₁ ![k₂, k₃, k₄] lam hH_diff
  rw [stdSymplecticFormOn_poissonBracket_eq hKa_diff hKb_diff]
  have hpair := Dynamics.stdSymplecticForm_poissonBracket_conformal_pair
    (hasFDerivAt_ham111Mu k₁ k₂ k₃ k₄ hz)
    (hasFDerivAt_offDiagBase a a k₁ ![k₂, k₃, k₄] z.1)
    (hasFDerivAt_offDiagBase b b k₁ ![k₂, k₃, k₄] z.1)
    (hasFDerivAt_offDiagShift a a lam z.1)
    (hasFDerivAt_offDiagShift b b lam z.1)
  have hfa : (fun y : Phase3 ↦ offDiagBase a a k₁ ![k₂, k₃, k₄] y +
      offDiagShift a a lam y * ham111Mu k₁ k₂ k₃ k₄ lam y) =
      offDiagQuad a a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) :=
    funext fun y ↦ (offDiagQuad_eq_add_mul a a k₁ ![k₂, k₃, k₄] lam
      (ham111Mu k₁ k₂ k₃ k₄ lam) y).symm
  have hfb : (fun y : Phase3 ↦ offDiagBase b b k₁ ![k₂, k₃, k₄] y +
      offDiagShift b b lam y * ham111Mu k₁ k₂ k₃ k₄ lam y) =
      offDiagQuad b b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) :=
    funext fun y ↦ (offDiagQuad_eq_add_mul b b k₁ ![k₂, k₃, k₄] lam
      (ham111Mu k₁ k₂ k₃ k₄ lam) y).symm
  rw [hfa, hfb, poissonBracket_offDiagQuad_ham a a k₁ k₂ k₃ k₄ lam hz,
    poissonBracket_offDiagQuad_ham b b k₁ k₂ k₃ k₄ lam hz] at hpair
  rw [hpair]
  simp only [mul_zero, add_zero, sub_zero, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_e3_left, e3_apply, conj_trivial]
  by_cases hab : a = b
  · subst hab
    simp
    ring
  · simp [hab]

/-! ### Real-analyticity, derivatives, and complete integrability -/

private lemma contDiff_coord_fst (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.1 i) := by
  have heq : (fun z : Phase3 ↦ z.1 i) = qProj i := funext fun z ↦ (qProj_apply i z).symm
  rw [heq]
  exact (qProj i).contDiff

private lemma contDiff_coord_snd (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.2 i) := by
  have heq : (fun z : Phase3 ↦ z.2 i) = pProj i := funext fun z ↦ (pProj_apply i z).symm
  rw [heq]
  exact (pProj i).contDiff

private lemma contDiff_norm_sq_fst : ContDiff ℝ ω (fun z : Phase3 ↦ ‖z.1‖ ^ 2) :=
  contDiff_norm_sq_e3.comp (ContinuousLinearMap.fst ℝ E3 E3).contDiff

private lemma contDiff_norm_sq_snd : ContDiff ℝ ω (fun z : Phase3 ↦ ‖z.2‖ ^ 2) :=
  contDiff_norm_sq_e3.comp (ContinuousLinearMap.snd ℝ E3 E3).contDiff

private lemma contDiffOn_isotropicMu (lam : ℝ) :
    ContDiffOn ℝ ω (isotropicMu lam) (isotropicPhaseDomain lam) := by
  have hden : ContDiff ℝ ω (fun z : Phase3 ↦ 1 - lam * ‖z.1‖ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul contDiff_norm_sq_fst)
  exact hden.contDiffOn.inv fun z hz ↦ one_sub_mul_norm_sq_ne_zero hz

private lemma contDiff_ham111 (k₁ k₂ k₃ k₄ : ℝ) :
    ContDiff ℝ ω (ham111 k₁ k₂ k₃ k₄) := by
  have heq : ham111 k₁ k₂ k₃ k₄ = fun z : Phase3 ↦
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 +
        (k₁ * ‖z.1‖ ^ 2 + k₂ * z.1 0 + k₃ * z.1 1 + k₄ * z.1 2) := rfl
  rw [heq]
  exact (contDiff_const.mul contDiff_norm_sq_snd).add
    ((((contDiff_const.mul contDiff_norm_sq_fst).add
      (contDiff_const.mul (contDiff_coord_fst 0))).add
      (contDiff_const.mul (contDiff_coord_fst 1))).add
      (contDiff_const.mul (contDiff_coord_fst 2)))

/-- The conformal Hamiltonian `ham111Mu` is real-analytic on `isotropicPhaseDomain lam`. -/
theorem contDiffOn_ham111Mu (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContDiffOn ℝ ω (ham111Mu k₁ k₂ k₃ k₄ lam) (isotropicPhaseDomain lam) :=
  (contDiffOn_isotropicMu lam).mul (contDiff_ham111 k₁ k₂ k₃ k₄).contDiffOn

/-- Each off-diagonal quadratic integral `K_{abλ}` is real-analytic on
`isotropicPhaseDomain lam`. -/
theorem contDiffOn_offDiagQuad (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContDiffOn ℝ ω (offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))
      (isotropicPhaseDomain lam) := by
  have heq : offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) =
      fun z : Phase3 ↦ offDiagBase a b k₁ ![k₂, k₃, k₄] z +
        offDiagShift a b lam z * ham111Mu k₁ k₂ k₃ k₄ lam z :=
    funext fun z ↦ offDiagQuad_eq_add_mul a b k₁ ![k₂, k₃, k₄] lam
      (ham111Mu k₁ k₂ k₃ k₄ lam) z
  rw [heq]
  have hbase : ContDiff ℝ ω (offDiagBase a b k₁ ![k₂, k₃, k₄]) := by
    unfold offDiagBase
    exact ((contDiff_coord_snd a).mul (contDiff_coord_snd b)).add
      ((((contDiff_const (c := 2 * k₁).mul (contDiff_coord_fst a)).mul
        (contDiff_coord_fst b)).add
        (contDiff_const.mul (contDiff_coord_fst a))).add
        (contDiff_const.mul (contDiff_coord_fst b)))
  have hshift : ContDiff ℝ ω (offDiagShift a b lam) := by
    unfold offDiagShift
    exact (contDiff_const (c := 2 * lam).mul (contDiff_coord_fst a)).mul (contDiff_coord_fst b)
  exact hbase.contDiffOn.add (hshift.contDiffOn.mul (contDiffOn_ham111Mu k₁ k₂ k₃ k₄ lam))

/-- Each diagonal quadratic integral `K_{aaλ}` is real-analytic on `isotropicPhaseDomain lam`. -/
theorem contDiffOn_diagQuad (a : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContDiffOn ℝ ω (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam))
      (isotropicPhaseDomain lam) := by
  have heq : diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) =
      offDiagQuad a a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) :=
    funext fun z ↦ (offDiagQuad_self a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z).symm
  rw [heq]
  exact contDiffOn_offDiagQuad a a k₁ k₂ k₃ k₄ lam

/-- Explicit Fréchet derivative of `offDiagQuad` at `z ∈ isotropicPhaseDomain lam`. -/
theorem fderiv_offDiagQuad_apply (a b : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) (dq dp : E3) :
    fderiv ℝ (offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) z (dq, dp) =
      (2 * k₁ * z.1 b + ![k₂, k₃, k₄] b + 2 * lam * z.1 b * ham111Mu k₁ k₂ k₃ k₄ lam z) *
        dq a +
      (2 * k₁ * z.1 a + ![k₂, k₃, k₄] a + 2 * lam * z.1 a * ham111Mu k₁ k₂ k₃ k₄ lam z) *
        dq b +
      2 * lam * z.1 a * z.1 b *
        ⟪isotropicMu lam z • ham111GradQ k₁ k₂ k₃ k₄ z +
          ham111 k₁ k₂ k₃ k₄ z • ((2 * lam * isotropicMu lam z ^ 2) • z.1), dq⟫_ℝ +
      z.2 b * dp a + z.2 a * dp b +
      2 * lam * z.1 a * z.1 b * ⟪isotropicMu lam z • z.2, dp⟫_ℝ := by
  have heq : offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) =
      offDiagBase a b k₁ ![k₂, k₃, k₄] +
        offDiagShift a b lam * ham111Mu k₁ k₂ k₃ k₄ lam :=
    funext fun y ↦ offDiagQuad_eq_add_mul a b k₁ ![k₂, k₃, k₄] lam
      (ham111Mu k₁ k₂ k₃ k₄ lam) y
  rw [heq]
  have hfd := (hasFDerivAt_offDiagBase a b k₁ ![k₂, k₃, k₄] z).add
    ((hasFDerivAt_offDiagShift a b lam z).mul (hasFDerivAt_ham111Mu k₁ k₂ k₃ k₄ hz))
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial, offDiagShift]
  ring

/-- Explicit Fréchet derivative of `diagQuad` at `z ∈ isotropicPhaseDomain lam`. -/
theorem fderiv_diagQuad_apply (a : Fin 3) (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) (dq dp : E3) :
    fderiv ℝ (diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) z (dq, dp) =
      2 * (2 * k₁ * z.1 a + ![k₂, k₃, k₄] a + 2 * lam * z.1 a * ham111Mu k₁ k₂ k₃ k₄ lam z) *
        dq a +
      2 * lam * z.1 a ^ 2 *
        ⟪isotropicMu lam z • ham111GradQ k₁ k₂ k₃ k₄ z +
          ham111 k₁ k₂ k₃ k₄ z • ((2 * lam * isotropicMu lam z ^ 2) • z.1), dq⟫_ℝ +
      2 * z.2 a * dp a +
      2 * lam * z.1 a ^ 2 * ⟪isotropicMu lam z • z.2, dp⟫_ℝ := by
  have heq : diagQuad a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) =
      offDiagQuad a a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) :=
    funext fun y ↦ (offDiagQuad_self a k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) y).symm
  rw [heq, fderiv_offDiagQuad_apply a a k₁ k₂ k₃ k₄ lam hz dq dp]
  ring

/-- The three diagonal quadratic first integrals `K_{xxλ}, K_{yyλ}, K_{zzλ}` have dense regular
locus on `isotropicPhaseDomain lam` for every parameter tuple `(k₁, k₂, k₃, k₄, lam)`. -/
theorem dense_setOf_isRegularPoint_diagQuad (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dense {z : isotropicPhaseDomain lam | TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 → ℝ)
      (fun z (i : Fin 3) ↦ diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1)
      z} := by
  let F₀ : Phase3 → Fin 3 → ℝ :=
    fun z i ↦ diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z
  let F : isotropicPhaseDomain lam → Fin 3 → ℝ := fun z i ↦ F₀ z.1 i
  have hF₀_an : ContDiffOn ℝ ω F₀ (isotropicPhaseDomain lam) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_diagQuad i k₁ k₂ k₃ k₄ lam
  let w : Fin 3 → Phase3 := fun j ↦ (0, e3 j)
  let C : Unit → Set Phase3 := fun _ ↦ (isotropicPhaseDomain lam : Set Phase3)
  refine Dynamics.dense_setOf_isRegularPoint_of_analytic (isotropicPhaseDomain lam) F₀ hF₀_an F
    (fun _ ↦ rfl) w C (fun _ ↦ (isotropicPhaseDomain lam).isOpen)
    (fun _ ↦ isPreconnected_isotropicPhaseDomain lam) (fun _ ↦ Subset.rfl)
    (fun _ hz ↦ Set.mem_iUnion.2 ⟨(), hz⟩) fun _ ↦ ?_
  let z₀ : Phase3 := (0, WithLp.toLp 2 ![1, 1, 1])
  have hz₀ : z₀ ∈ isotropicPhaseDomain lam := by
    simp [z₀]
  refine ⟨z₀, hz₀, ?_⟩
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Phase3 ↦ F₀ y i) z₀ := fun i ↦
    ((contDiffOn_diagQuad i k₁ k₂ k₃ k₄ lam).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
      ((isotropicPhaseDomain lam).isOpen.mem_nhds hz₀) |>.differentiableAt (by simp)
  have hmat : (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) =
      Matrix.diagonal (fun _ : Fin 3 ↦ (2 : ℝ)) := by
    ext i j
    rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    change fderiv ℝ (diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) z₀ (0, e3 j) = _
    rw [fderiv_diagQuad_apply i k₁ k₂ k₃ k₄ lam hz₀]
    simp only [z₀, PiLp.zero_apply, e3_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hmat, Matrix.det_diagonal]
  norm_num

/-- The exterior product `dK_{xxλ} ∧ dK_{yyλ} ∧ dK_{zzλ}` is nonzero on
`isotropicPhaseDomain lam` for all `(k₁, k₂, k₃, k₄, lam)`. -/
theorem wedge_diagQuad_ne_zero (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dynamics.wedgeOneForms 3 (fun i : Fin 3 ↦ TauCeti.mextDeriv
      (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3) (fun z : isotropicPhaseDomain lam ↦
        diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1))) ≠ 0 := by
  let F : isotropicPhaseDomain lam → Fin 3 → ℝ :=
    fun z i ↦ diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1
  have hF_smooth : ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F :=
    contMDiff_pi_module_iff.2 fun i ↦
      contMDiff_on_open (contDiffOn_diagQuad i k₁ k₂ k₃ k₄ lam)
  have hne_dom : Nonempty (isotropicPhaseDomain lam) := ⟨⟨0, zero_mem_isotropicPhaseDomain lam⟩⟩
  obtain ⟨z₀, hz₀⟩ := (dense_setOf_isRegularPoint_diagQuad k₁ k₂ k₃ k₄ lam).nonempty
  have hne := (Dynamics.isRegularPoint_iff_wedgeOneForms_ne_zero
    ((hF_smooth z₀).mdifferentiableAt (by simp))).1 hz₀
  intro hzero
  exact hne (congrFun hzero z₀)

/-- The three diagonal quadratic integrals `(K_{xxλ}, K_{yyλ}, K_{zzλ})` form a completely
integrable system on `isotropicPhaseDomain lam`. -/
theorem isIntegrableSystem_diagQuad (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsIntegrableSystem
      (fun z (i : Fin 3) ↦
        diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1) where
  contMDiff := contMDiff_pi_module_iff.2 fun i ↦
    contMDiff_on_open (contDiffOn_diagQuad i k₁ k₂ k₃ k₄ lam)
  poissonBracket_eq_zero := fun i j z ↦ poissonBracket_diagQuad i j k₁ k₂ k₃ k₄ lam z
  dense_setOf_isRegularPoint := dense_setOf_isRegularPoint_diagQuad k₁ k₂ k₃ k₄ lam
  two_mul_card_eq_finrank := by simp

/-! ### Appendix (Section 6): Algebraic properties of the Fradkin matrix `[K_{ij}]` -/

/-- Trace of the Fradkin matrix: on `isotropicPhaseDomain lam`, `tr [K_{ij}] = 2 H_μ`. -/
theorem fradkinMatrix_trace (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    (fradkinMatrix k₁ k₂ k₃ k₄ lam z).trace = 2 * ham111Mu k₁ k₂ k₃ k₄ lam z := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simpa [kxxLam, kyyLam, kzzLam, offDiagQuad_self] using
    kxxLam_add_kyyLam_add_kzzLam k₁ k₂ k₃ k₄ lam hz

/-- Eigenvector-type relation with angular momentum: multiplying `[K_{ij}]` by
`(J₁, J₂, J₃)ᵀ = (J_{yz}, J_{zx}, J_{xy})ᵀ` yields `I (x, y, z)ᵀ`. -/
theorem fradkinMatrix_mulVec_angMom (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    (fradkinMatrix k₁ k₂ k₃ k₄ lam z) *ᵥ ![angMom 0 z, angMom 1 z, angMom 2 z] =
      linearIntegralI k₂ k₃ k₄ z • ![z.1 0, z.1 1, z.1 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, offDiagQuad, linearIntegralI] <;>
    ring

/-- Fradkin null-vector corollary: when `k₂ = k₃ = k₄ = 0`, the angular momentum vector
`(J₁, J₂, J₃)ᵀ` lies in the kernel of `[K_{ij}]`. -/
theorem fradkinMatrix_mulVec_angMom_zero (k₁ lam : ℝ) (z : Phase3) :
    (fradkinMatrix k₁ 0 0 0 lam z) *ᵥ ![angMom 0 z, angMom 1 z, angMom 2 z] = 0 := by
  rw [fradkinMatrix_mulVec_angMom]
  simp [linearIntegralI]

/-- Planar quadratic relation in `(x, y)`: `x² K_{yy} - 2 x y K_{xy} + y² K_{xx} = J_{xy}²`. -/
theorem fradkin_quad_xy (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    z.1 0 ^ 2 * kyyLam k₁ k₂ k₃ k₄ lam z -
      2 * z.1 0 * z.1 1 * kxyLam k₁ k₂ k₃ k₄ lam z +
      z.1 1 ^ 2 * kxxLam k₁ k₂ k₃ k₄ lam z = angMom 2 z ^ 2 := by
  simp only [kxxLam, kyyLam, kxyLam, diagQuad, offDiagQuad, angMom_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Planar quadratic relation in `(y, z)`: `y² K_{zz} - 2 y z K_{yz} + z² K_{yy} = J_{yz}²`. -/
theorem fradkin_quad_yz (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    z.1 1 ^ 2 * kzzLam k₁ k₂ k₃ k₄ lam z -
      2 * z.1 1 * z.1 2 * kyzLam k₁ k₂ k₃ k₄ lam z +
      z.1 2 ^ 2 * kyyLam k₁ k₂ k₃ k₄ lam z = angMom 0 z ^ 2 := by
  simp only [kyyLam, kzzLam, kyzLam, diagQuad, offDiagQuad, angMom_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Planar quadratic relation in `(z, x)`: `z² K_{xx} - 2 z x K_{zx} + x² K_{zz} = J_{zx}²`. -/
theorem fradkin_quad_zx (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    z.1 2 ^ 2 * kxxLam k₁ k₂ k₃ k₄ lam z -
      2 * z.1 2 * z.1 0 * kzxLam k₁ k₂ k₃ k₄ lam z +
      z.1 0 ^ 2 * kzzLam k₁ k₂ k₃ k₄ lam z = angMom 1 z ^ 2 := by
  simp only [kzzLam, kxxLam, kzxLam, diagQuad, offDiagQuad, angMom_one,
    Matrix.cons_val_zero, Matrix.cons_val]
  ring

/-- Principal `2 × 2` minor relation in `(x, y)`:
`K_{xx} K_{yy} - K_{xy}² = 2 J_{xy}² (λ H_μ + k₁) - 2 (k₃ p_x - k₂ p_y) J_{xy} - (k₃ x - k₂ y)²`.
-/
theorem fradkin_minor_xy (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kxxLam k₁ k₂ k₃ k₄ lam z * kyyLam k₁ k₂ k₃ k₄ lam z -
      kxyLam k₁ k₂ k₃ k₄ lam z ^ 2 =
      2 * angMom 2 z ^ 2 * (lam * ham111Mu k₁ k₂ k₃ k₄ lam z + k₁) -
        2 * (k₃ * z.2 0 - k₂ * z.2 1) * angMom 2 z -
        (k₃ * z.1 0 - k₂ * z.1 1) ^ 2 := by
  simp only [kxxLam, kyyLam, kxyLam, diagQuad, offDiagQuad, angMom_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Principal `2 × 2` minor relation in `(y, z)`:
`K_{yy} K_{zz} - K_{yz}² = 2 J_{yz}² (λ H_μ + k₁) - 2 (k₄ p_y - k₃ p_z) J_{yz} - (k₄ y - k₃ z)²`.
-/
theorem fradkin_minor_yz (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    kyyLam k₁ k₂ k₃ k₄ lam z * kzzLam k₁ k₂ k₃ k₄ lam z -
      kyzLam k₁ k₂ k₃ k₄ lam z ^ 2 =
      2 * angMom 0 z ^ 2 * (lam * ham111Mu k₁ k₂ k₃ k₄ lam z + k₁) -
        2 * (k₄ * z.2 1 - k₃ * z.2 2) * angMom 0 z -
        (k₄ * z.1 1 - k₃ * z.1 2) ^ 2 := by
  simp only [kyyLam, kzzLam, kyzLam, diagQuad, offDiagQuad, angMom_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Position–position contraction of `[K_{ij}]`:
`∑ i j, K_{ij} x_i x_j = 2 (x² + y² + z²) H_μ - (J_{xy}² + J_{yz}² + J_{zx}²)`. -/
theorem fradkin_contract_pos_pos (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    (∑ i : Fin 3, ∑ j : Fin 3, fradkinMatrix k₁ k₂ k₃ k₄ lam z i j * z.1 i * z.1 j) =
      2 * (z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2) * ham111Mu k₁ k₂ k₃ k₄ lam z -
        (angMom 2 z ^ 2 + angMom 0 z ^ 2 + angMom 1 z ^ 2) := by
  have hden : 1 - lam * (z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2) ≠ 0 := by
    simpa [norm_sq_eq_coords] using one_sub_mul_norm_sq_ne_zero hz
  simp only [Fin.sum_univ_three, fradkinMatrix_apply, offDiagQuad, ham111Mu, isotropicMu,
    ham111, norm_sq_eq_coords, angMom_zero, angMom_one, angMom_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Position–momentum contraction of `[K_{ij}]`:
`∑ i j, K_{ij} x_i p_j = 2 (x p_x + y p_y + z p_z) H_μ + (k₃ x - k₂ y) J_{xy}`
`+ (k₄ y - k₃ z) J_{yz} + (k₂ z - k₄ x) J_{zx}`. -/
theorem fradkin_contract_pos_mom (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ isotropicPhaseDomain lam) :
    (∑ i : Fin 3, ∑ j : Fin 3, fradkinMatrix k₁ k₂ k₃ k₄ lam z i j * z.1 i * z.2 j) =
      2 * (z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 2 * z.2 2) * ham111Mu k₁ k₂ k₃ k₄ lam z +
        ((k₃ * z.1 0 - k₂ * z.1 1) * angMom 2 z +
          (k₄ * z.1 1 - k₃ * z.1 2) * angMom 0 z +
          (k₂ * z.1 2 - k₄ * z.1 0) * angMom 1 z) := by
  have hden : 1 - lam * (z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2) ≠ 0 := by
    simpa [norm_sq_eq_coords] using one_sub_mul_norm_sq_ne_zero hz
  simp only [Fin.sum_univ_three, fradkinMatrix_apply, offDiagQuad, ham111Mu, isotropicMu,
    ham111, norm_sq_eq_coords, angMom_zero, angMom_one, angMom_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Momentum–momentum contraction of `[K_{ij}]`:
`∑ i j, K_{ij} p_i p_j = (p_x² + p_y² + p_z²)² + 2 (x p_x + y p_y + z p_z)² (λ H_μ + k₁)`
`+ 2 (k₂ p_x + k₃ p_y + k₄ p_z) (x p_x + y p_y + z p_z)`. -/
theorem fradkin_contract_mom_mom (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    (∑ i : Fin 3, ∑ j : Fin 3, fradkinMatrix k₁ k₂ k₃ k₄ lam z i j * z.2 i * z.2 j) =
      (z.2 0 ^ 2 + z.2 1 ^ 2 + z.2 2 ^ 2) ^ 2 +
        2 * (z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 2 * z.2 2) ^ 2 *
          (lam * ham111Mu k₁ k₂ k₃ k₄ lam z + k₁) +
        2 * (k₂ * z.2 0 + k₃ * z.2 1 + k₄ * z.2 2) *
          (z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 2 * z.2 2) := by
  simp only [Fin.sum_univ_three, fradkinMatrix_apply, offDiagQuad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end

end Papers.arxiv_2109_04937
