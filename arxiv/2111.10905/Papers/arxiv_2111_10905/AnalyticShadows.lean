module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaDependence
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2111_10905.AnalyticFormulae
public import Papers.arxiv_2111_10905.Defs
public import Papers.arxiv_2111_10905.LinearDifference

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import PaperLib.Analysis.SpecialFunctions.WeierstrassZetaAddition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Fourth Analytic Shadow Solution and Linear Independence

Formalizes the modular implicit curve `(g₂(J), g₃(J), z(J))` (`eq (abjsys)`), the fourth analytic
shadow solution `shadowIV` (`eq (y4)`), the weighted homogeneity PDE (`main.tex:545`), and
**Lemma `\label{lin}`** (`main.tex:498-555`) proving linear independence of all four shadow
solutions `(y^(i), y^(ii), y^(iii), y^(iv))`.

## Main declarations

- `lamCurve`, `g₂Curve`, `g₃Curve`, `zCurve`, `zCurve_apply_self`
- `shadowIV`, `shadowIV_eq_dualSigmaSeq`, `shadowIV_eq_logDeriv`,
  `weierstrassSigma_homogeneity_pde`
- `isHomogShadow_shadowIV`, `j1Invariant_shadowIV`, `shadow_linearIndependent`

## Source correspondence

`eq (abjsys)` (`main.tex:533-535`), `eq (y4)` (`502-505`), weighted homogeneity PDE (`545`), and
`Lemma \label{lin}` (`498-555`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

open Complex Filter Topology
open scoped PeriodPair

section AnalyticShadows

/-- Elliptic `℘(z)` parameter curve `λ(J) = (J^2 / 4 - β₀) / (3 α₀)`. -/
def lamCurve {K : Type*} [Field K] (α₀ β₀ J : K) : K :=
  (J ^ 2 / 4 - β₀) / (3 * α₀)

/-- Definitional unfolding of `lamCurve`. -/
theorem lamCurve_def {K : Type*} [Field K] (α₀ β₀ J : K) :
    lamCurve α₀ β₀ J = (J ^ 2 / 4 - β₀) / (3 * α₀) := (rfl)

/-- Weierstrass invariant curve `g₂(J) = 12 λ(J)^2 - 2 J` along fixed `(α₀, β₀)`. -/
def g₂Curve {K : Type*} [Field K] (α₀ β₀ J : K) : K :=
  12 * lamCurve α₀ β₀ J ^ 2 - 2 * J

/-- Definitional unfolding of `g₂Curve`. -/
theorem g₂Curve_def {K : Type*} [Field K] (α₀ β₀ J : K) :
    g₂Curve α₀ β₀ J = 12 * lamCurve α₀ β₀ J ^ 2 - 2 * J := (rfl)

/-- Weierstrass invariant curve `g₃(J) = 4 λ(J)^3 - g₂(J) λ(J) - α₀` along fixed `(α₀, β₀)`. -/
def g₃Curve {K : Type*} [Field K] (α₀ β₀ J : K) : K :=
  4 * lamCurve α₀ β₀ J ^ 3 - g₂Curve α₀ β₀ J * lamCurve α₀ β₀ J - α₀

/-- Definitional unfolding of `g₃Curve`. -/
theorem g₃Curve_def {K : Type*} [Field K] (α₀ β₀ J : K) :
    g₃Curve α₀ β₀ J = 4 * lamCurve α₀ β₀ J ^ 3 - g₂Curve α₀ β₀ J * lamCurve α₀ β₀ J - α₀ :=
  (rfl)

private lemma notMem_two_mul_aux (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    z ∉ L.lattice :=
  fun hz ↦ h2z (by simpa [two_mul] using L.lattice.add_mem hz hz)

private lemma sigmaSeq_ne_zero_aux (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) (hne : ∀ k : ℤ, z₀ + (k : ℂ) * z ∉ L.lattice)
    (k : ℤ) : sigmaSeq L A B z₀ z k ≠ 0 := by
  simp only [sigmaSeq_apply]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hB))
    (mt (L.weierstrassSigma_eq_zero_iff _).mp (hne k)))
    (pow_ne_zero _ (mt (L.weierstrassSigma_eq_zero_iff z).mp hz))

private lemma g₂Curve_base (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    ℘[L] z = lamCurve α₀ β₀ J₀ ∧
      L.g₂ = g₂Curve α₀ β₀ J₀ ∧ L.g₃ = g₃Curve α₀ β₀ J₀ := by
  intro α₀ β₀ J₀
  obtain ⟨hlam, hg2, hg3⟩ := weierstrass_g2_g3_eq L z h2z
  have hg2' : L.g₂ = g₂Curve α₀ β₀ J₀ := hg2
  refine ⟨hlam, hg2', ?_⟩
  change L.g₃ = 4 * lamCurve α₀ β₀ J₀ ^ 3 - g₂Curve α₀ β₀ J₀ * lamCurve α₀ β₀ J₀ - α₀
  rw [← hg2']
  exact hg3

private lemma hasDerivAt_weierstrassPInv_sub_lam_slice (L : PeriodPair) {z : ℂ}
    (h2z : 2 * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    HasDerivAt
      (fun w : ℂ ↦
        Complex.weierstrassPInv (g₂Curve α₀ β₀ J₀) (g₃Curve α₀ β₀ J₀) w - lamCurve α₀ β₀ J₀)
      (℘'[L] z) z := by
  intro α₀ β₀ J₀
  have hz := notMem_two_mul_aux L h2z
  obtain ⟨_, hg2, hg3⟩ := g₂Curve_base L h2z
  have hfn : (fun w : ℂ ↦
      Complex.weierstrassPInv (g₂Curve α₀ β₀ J₀) (g₃Curve α₀ β₀ J₀) w - lamCurve α₀ β₀ J₀) =
      fun w ↦ ℘[L] w - lamCurve α₀ β₀ J₀ := by
    ext w
    rw [Complex.weierstrassPInv_eq_of_eq hg2 hg3 w]
  rw [hfn]
  exact (L.hasDerivAt_weierstrassP hz).sub_const _

private noncomputable def zCurveIFT (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let F : ℂ × ℂ → ℂ := fun p ↦
      Complex.weierstrassPInv (g₂Curve α₀ β₀ p.1) (g₃Curve α₀ β₀ p.1) p.2 - lamCurve α₀ β₀ p.1
    Σ' (f' : ℂ × ℂ →L[ℂ] ℂ) (_dfu : HasStrictFDerivAt F f' (J₀, z)),
      (f' ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  intro α₀ β₀ J₀ F
  have hz := notMem_two_mul_aux L h2z
  obtain ⟨_, hg2, hg3⟩ := g₂Curve_base L h2z
  have hΔ : g₂Curve α₀ β₀ J₀ ^ 3 - 27 * g₃Curve α₀ β₀ J₀ ^ 2 ≠ 0 := by
    rw [← hg2, ← hg3]; exact L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  have hσ : Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J₀) (g₃Curve α₀ β₀ J₀) z ≠ 0 := by
    rw [← hg2, ← hg3, Complex.weierstrassSigmaInv_eq_periodPair]
    exact mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hPcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞)
      (fun q : ℂ × ℂ × ℂ ↦ Complex.weierstrassPInv q.1 q.2.1 q.2.2)
      (g₂Curve α₀ β₀ J₀, g₃Curve α₀ β₀ J₀, z) :=
    Complex.contDiffAt_weierstrassPInv hΔ hσ
  have hq_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞)
      (fun p : ℂ × ℂ ↦ (g₂Curve α₀ β₀ p.1, g₃Curve α₀ β₀ p.1, p.2)) (J₀, z) := by
    simp only [g₂Curve, g₃Curve, lamCurve]; fun_prop
  have hlam_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun p : ℂ × ℂ ↦ lamCurve α₀ β₀ p.1) (J₀, z) := by
    simp only [lamCurve]; fun_prop
  have hF_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) F (J₀, z) := by
    simpa only [F, Function.comp_def] using (hPcd.comp (J₀, z) hq_cd).sub hlam_cd
  have dfu : HasStrictFDerivAt F (fderiv ℂ F (J₀, z)) (J₀, z) :=
    hF_cd.hasStrictFDerivAt_fderiv (by simp)
  have hslice : HasDerivAt (fun w : ℂ ↦ F (J₀, w)) (℘'[L] z) z :=
    hasDerivAt_weierstrassPInv_sub_lam_slice L h2z
  have hinr : HasDerivAt (fun w : ℂ ↦ (J₀, w)) (0, 1) z :=
    (hasDerivAt_const z J₀).prodMk (hasDerivAt_id z)
  have hchain : HasDerivAt (fun w : ℂ ↦ F (J₀, w))
      (((fderiv ℂ F (J₀, z)) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using dfu.hasFDerivAt.comp_hasDerivAt z hinr
  have hval : ((fderiv ℂ F (J₀, z)) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 = ℘'[L] z :=
    hchain.unique hslice
  have h℘' : ℘'[L] z ≠ 0 := mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z
  let T : ℂ →L[ℂ] ℂ := (fderiv ℂ F (J₀, z)) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  let Tinv : ℂ →L[ℂ] ℂ := (℘'[L] z)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hT_apply (t : ℂ) : T t = t * ℘'[L] z := by
    calc T t = T (t • 1) := by simp
      _ = t • T 1 := T.map_smul t 1
      _ = t * ℘'[L] z := by rw [hval, smul_eq_mul]
  have h1 : T ∘L Tinv = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext; intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Tinv,
      smul_apply, smul_eq_mul, hT_apply]
    field_simp [h℘']
  have h2 : Tinv ∘L T = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext; intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Tinv,
      smul_apply, smul_eq_mul, hT_apply]
    field_simp [h℘']
  exact ⟨fderiv ℂ F (J₀, z), dfu, ContinuousLinearMap.IsInvertible.of_inverse h1 h2⟩

/-- Implicit curve `zCurve L z h2z : ℂ → ℂ` parameterized by `J` near `J₀ = ℘''_L(z)`, defined
via `HasStrictFDerivAt.implicitFunctionOfProdDomain` solving
`℘(z(J); g₂(J), g₃(J)) = λ(J)`. -/
def zCurve (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) : ℂ → ℂ :=
  let d := zCurveIFT L z h2z
  d.2.1.implicitFunctionOfProdDomain d.2.2

/-- Evaluation of `zCurve` at the base value `J₀ = deriv ℘'[L] z` returns `z`. -/
@[simp, grind =] theorem zCurve_apply_self (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    zCurve L z h2z (deriv ℘'[L] z) = z := by
  let d := zCurveIFT L z h2z
  rw [zCurve]
  exact ((d.2.1.eventually_apply_eq_iff_implicitFunctionOfProdDomain d.2.2).self_of_nhds).mp rfl

private lemma differentiableAt_zCurve (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    DifferentiableAt ℂ (zCurve L z h2z) (deriv ℘'[L] z) := by
  let d := zCurveIFT L z h2z
  rw [zCurve]
  exact (d.2.1.hasStrictFDerivAt_implicitFunctionOfProdDomain d.2.2).hasFDerivAt.differentiableAt

private lemma eventually_weierstrassPInv_zCurve (L : PeriodPair) (z : ℂ)
    (h2z : 2 * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    ∀ᶠ J in 𝓝 (deriv ℘'[L] z),
      Complex.weierstrassPInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (zCurve L z h2z J) =
        lamCurve α₀ β₀ J := by
  intro α₀ β₀
  let d := zCurveIFT L z h2z
  obtain ⟨hlam, hg2, hg3⟩ := g₂Curve_base L h2z
  have hbase : Complex.weierstrassPInv (g₂Curve α₀ β₀ (deriv ℘'[L] z))
      (g₃Curve α₀ β₀ (deriv ℘'[L] z)) z - lamCurve α₀ β₀ (deriv ℘'[L] z) = 0 := by
    rw [Complex.weierstrassPInv_eq_of_eq hg2 hg3 z, hlam, sub_self]
  filter_upwards [d.2.1.eventually_apply_implicitFunctionOfProdDomain d.2.2] with J hJ
  have hJ' : Complex.weierstrassPInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J)
      (zCurve L z h2z J) - lamCurve α₀ β₀ J = 0 := by
    rw [zCurve]
    exact hJ.trans hbase
  exact sub_eq_zero.mp hJ'

private lemma qrt_poly_rel {p α β J d₀ d₁ v q : ℂ}
    (hg : v ^ 2 = 4 * (p - d₀) ^ 3 - (12 * p ^ 2 - 2 * J) * (p - d₀) -
      (4 * p ^ 3 - (12 * p ^ 2 - 2 * J) * p - α))
    (hq : q ^ 2 = α) (hlam : 3 * α * p = J ^ 2 / 4 - β) :
    let A := (v ^ 2 + q ^ 2) + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p)
    let B := 2 * v * q
    A ^ 2 - B ^ 2 = 16 * d₀ ^ 2 * (d₁ ^ 2 * d₀ ^ 2 + α * (d₀ + d₁) + β - J * d₀ * d₁) := by
  intro A B
  have hA : A = 2 * α - 2 * J * d₀ + 4 * d₀ ^ 2 * d₁ := by
    dsimp only [A]; linear_combination hg + hq
  have hB : B ^ 2 = 4 * α * (-4 * d₀ ^ 3 + 12 * p * d₀ ^ 2 - 2 * J * d₀ + α) := by
    dsimp only [B]; rw [show (2 * v * q) ^ 2 = 4 * q ^ 2 * v ^ 2 by ring, hq, hg]; ring
  rw [hA, hB]; linear_combination -16 * d₀ ^ 2 * hlam

private lemma ratioSeq_sigmaSeq_aux (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) {n : ℤ} (hzn : z₀ + (n : ℂ) * z ∉ L.lattice) :
    ratioSeq (sigmaSeq L A B z₀ z) n = ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) := by
  rw [ratioSeq_def, sigmaSeq_apply, sigmaSeq_apply, sigmaSeq_apply,
    show z₀ + ((n + 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) + z by push_cast; ring,
    show z₀ + ((n - 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) - z by push_cast; ring,
    show ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) = -(℘[L] (z₀ + (n : ℂ) * z) - ℘[L] z) by ring,
    L.weierstrassP_sub_eq_weierstrassSigma hzn hz]
  set σ := L.weierstrassSigma
  have hσz : σ z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσn : σ (z₀ + (n : ℂ) * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  simp only [show ∀ k : ℤ, σ z ^ (k.natAbs ^ 2) = σ z ^ (k ^ 2) from
    fun k ↦ by rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]]
  have hBmul : B ^ (n + 1) * B ^ (n - 1) = (B ^ n) ^ 2 := by
    rw [sq, ← zpow_add₀ hB, ← zpow_add₀ hB]; congr 1; ring
  have hsmul : σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2) = (σ z ^ (n ^ 2)) ^ 2 * σ z ^ 2 := by
    rw [sq (σ z ^ (n ^ 2)), ← zpow_natCast (σ z) 2, ← zpow_add₀ hσz, ← zpow_add₀ hσz,
      ← zpow_add₀ hσz]; congr 1; ring
  set sp := σ (z₀ + (n : ℂ) * z + z); set sm := σ (z₀ + (n : ℂ) * z - z)
  set sn := σ (z₀ + (n : ℂ) * z)
  rw [show (A * B ^ (n + 1) * sp / σ z ^ ((n + 1) ^ 2)) *
        (A * B ^ (n - 1) * sm / σ z ^ ((n - 1) ^ 2)) / (A * B ^ n * sn / σ z ^ (n ^ 2)) ^ 2 =
      (A ^ 2 * (B ^ (n + 1) * B ^ (n - 1)) * (sp * sm) * (σ z ^ (n ^ 2)) ^ 2) /
      ((A ^ 2 * (B ^ n) ^ 2 * sn ^ 2) * (σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2))) by
      simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_pow]; ring, hBmul, hsmul]
  field_simp [hA, zpow_ne_zero _ hB, hσz, hσn, zpow_ne_zero _ hσz]

private lemma somos4Invariant_sigmaSeq_zero (L : PeriodPair) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice)
    (h0 : z₀ ∉ L.lattice) (h1 : z₀ + z ∉ L.lattice)
    (h2 : z₀ + (2 : ℤ) * z ∉ L.lattice) (h3 : z₀ + (3 : ℤ) * z ∉ L.lattice) :
    somos4Invariant (L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8)
      (-(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)) (sigmaSeq L A B z₀ z) 0 =
      deriv ℘'[L] z := by
  set α := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
  set β := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
  set x := sigmaSeq L A B z₀ z
  have hz := notMem_two_mul_aux L h2z
  have hxne (k : ℤ) (hk : z₀ + (k : ℂ) * z ∉ L.lattice) : x k ≠ 0 := by
    simp only [x, sigmaSeq_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hB))
      (mt (L.weierstrassSigma_eq_zero_iff _).mp hk))
      (pow_ne_zero _ (mt (L.weierstrassSigma_eq_zero_iff z).mp hz))
  have hx0 := hxne 0 (by simpa using h0)
  have hx1 := hxne 1 (by simpa using h1)
  have hx2 := hxne 2 h2
  have hx3 := hxne 3 h3
  have hsq_qrt : somos4Invariant α β x 0 = qrtInvariant α β (ratioSeq x 1) (ratioSeq x 2) := by
    simp only [somos4Invariant_def, qrtInvariant_def, ratioSeq_def, zero_add,
      show (1 : ℤ) + 1 = 2 by omega, show (1 : ℤ) - 1 = 0 by omega,
      show (2 : ℤ) + 1 = 3 by omega, show (2 : ℤ) - 1 = 1 by omega]
    field_simp [hx0, hx1, hx2, hx3]; ring
  rw [hsq_qrt]
  have hd1 := ratioSeq_sigmaSeq_aux L hA hB z₀ z hz (n := 1) (by simpa using h1)
  have hd2 := ratioSeq_sigmaSeq_aux L hA hB z₀ z hz (n := 2) h2
  set w := z₀ + (1 : ℤ) * z
  set d₀ := ratioSeq x 1; set d₁ := ratioSeq x 2
  have hd₀ : d₀ ≠ 0 := by
    dsimp only [d₀]; rw [ratioSeq_def]
    exact div_ne_zero (mul_ne_zero hx2 hx0) (pow_ne_zero 2 hx1)
  have hd₁ : d₁ ≠ 0 := by
    dsimp only [d₁]; rw [ratioSeq_def]
    exact div_ne_zero (mul_ne_zero hx3 hx1) (pow_ne_zero 2 hx2)
  set J := deriv ℘'[L] z; set p := ℘[L] z
  have hu : ℘[L] w = p - d₀ := by rw [hd1]; ring
  have hwd : ℘[L] (w + z) = p - d₁ := by
    rw [hd2, show w + z = z₀ + ((2 : ℤ) : ℂ) * z by dsimp only [w]; push_cast; ring]; ring
  have hw_not : w ∉ L.lattice := by simpa [w] using h1
  have hadd := L.weierstrassP_add hw_not hz (fun heq ↦ hd₀ (by rw [hd1, heq, sub_self]))
  obtain ⟨hα_eq, _, _⟩ := somos4_ab_eq_weierstrassP L z h2z
  obtain ⟨hlam, hg2, hg3⟩ := weierstrass_g2_g3_eq L z h2z
  have hlin : ℘'[L] w ^ 2 + ℘'[L] z ^ 2 + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p) =
      2 * ℘'[L] w * ℘'[L] z := by
    change ℘[L] (w + z) = ((℘'[L] w - ℘'[L] z) / (℘[L] w - p)) ^ 2 / 4 - ℘[L] w - p at hadd
    rw [hwd, hu, show p - d₀ - p = -d₀ by ring] at hadd
    field_simp [neg_ne_zero.mpr hd₀] at hadd; linear_combination -hadd
  have hvw : ℘'[L] w ^ 2 = 4 * (p - d₀) ^ 3 - (12 * p ^ 2 - 2 * J) * (p - d₀) -
      (4 * p ^ 3 - (12 * p ^ 2 - 2 * J) * p - α) := by
    have hsq := L.derivWeierstrassP_sq w hw_not
    have hg2' : L.g₂ = 12 * p ^ 2 - 2 * J := by rw [← hlam] at hg2; exact hg2
    have hg3' : L.g₃ = 4 * p ^ 3 - L.g₂ * p - α := by rw [← hlam] at hg3; exact hg3
    rw [hsq, hu, hg3', hg2']
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) (by
    dsimp only [α]; rw [hα_eq]
    exact pow_ne_zero 2 (mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z))
  have hlam3 : 3 * α * p = J ^ 2 / 4 - β := by
    have hp' : p = (J ^ 2 / 4 - β) / (3 * α) := hlam
    rw [hp']; field_simp [h3α, right_ne_zero_of_mul h3α]
  have hrel := qrt_poly_rel (d₁ := d₁) hvw hα_eq.symm hlam3
  dsimp only at hrel
  rw [show (℘'[L] w ^ 2 + ℘'[L] z ^ 2 + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p)) ^ 2 -
    (2 * ℘'[L] w * ℘'[L] z) ^ 2 = 0 by rw [hlin]; ring] at hrel
  have hzero : d₁ ^ 2 * d₀ ^ 2 + α * (d₀ + d₁) + β - J * d₀ * d₁ = 0 := mul_left_cancel₀
    (mul_ne_zero (by norm_num : (16 : ℂ) ≠ 0) (pow_ne_zero 2 hd₀)) (by rw [mul_zero, ← hrel])
  rw [qrtInvariant_def]; field_simp [hd₀, hd₁]; linear_combination hzero

private lemma abjsys_curve_eventually (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let zC := zCurve L z h2z
    ∀ᶠ J in 𝓝 J₀,
      ∃ hΔ : g₂Curve α₀ β₀ J ^ 3 - 27 * g₃Curve α₀ β₀ J ^ 2 ≠ 0,
        zC J ∉ (PeriodPair.ofInvariants (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) hΔ).lattice ∧
        2 * zC J ∉ (PeriodPair.ofInvariants (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) hΔ).lattice ∧
        Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (2 * zC J) ^ 2 /
          Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (zC J) ^ 8 = α₀ ∧
        -(Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (3 * zC J) /
          Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (zC J) ^ 9) = β₀ ∧
        somos4Invariant α₀ β₀ (fun n : ℤ ↦
          A * B ^ n *
            Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J)
              (z₀ + (n : ℂ) * zC J) /
            Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J)
              (zC J) ^ (n.natAbs ^ 2)) 0 = J := by
  intro α₀ β₀ J₀ zC
  have hz := notMem_two_mul_aux L h2z
  obtain ⟨_, hg2, hg3⟩ := g₂Curve_base L h2z
  have hcont_zC : ContinuousAt zC J₀ := (differentiableAt_zCurve L z h2z).continuousAt
  have hcont_g₂ : Continuous (g₂Curve α₀ β₀) := by
    unfold g₂Curve lamCurve; fun_prop
  have hcont_g₃ : Continuous (g₃Curve α₀ β₀) := by
    unfold g₃Curve g₂Curve lamCurve; fun_prop
  have hmem_sigma (c d : ℂ) (hcd : d + c * z ∉ L.lattice) :
      ∀ᶠ J in 𝓝 J₀,
        (g₂Curve α₀ β₀ J) ^ 3 - 27 * (g₃Curve α₀ β₀ J) ^ 2 ≠ 0 ∧
        Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) (d + c * zC J) ≠ 0 := by
    have hcont : ContinuousAt (fun J ↦ (g₂Curve α₀ β₀ J, g₃Curve α₀ β₀ J, d + c * zC J)) J₀ :=
      (hcont_g₂.continuousAt).prodMk
        ((hcont_g₃.continuousAt).prodMk (continuousAt_const.add (continuousAt_const.mul hcont_zC)))
    have hpt : (g₂Curve α₀ β₀ J₀, g₃Curve α₀ β₀ J₀, d + c * zC J₀) ∈
        {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
          Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} := by
      dsimp only [zC, J₀]
      rw [zCurve_apply_self, ← hg2, ← hg3]
      change L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧
        Complex.weierstrassSigmaInv L.g₂ L.g₃ (d + c * z) ≠ 0
      rw [Complex.weierstrassSigmaInv_eq_periodPair]
      exact ⟨L.g₂_cube_sub_27_mul_g₃_sq_ne_zero, mt (L.weierstrassSigma_eq_zero_iff _).mp hcd⟩
    exact hcont.tendsto.eventually (Complex.isOpen_weierstrassSigmaInv_ne_zero.mem_nhds hpt)
  have hα_ne : α₀ ≠ 0 := by
    have ⟨hα_eq, _, _⟩ := somos4_ab_eq_weierstrassP L z h2z
    dsimp only [α₀]
    rw [hα_eq]
    exact pow_ne_zero 2 (mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z)
  filter_upwards [eventually_weierstrassPInv_zCurve L z h2z,
    hmem_sigma 1 0 (by simpa using hz),
    hmem_sigma 2 0 (by simpa using h2z),
    hmem_sigma 0 z₀ (by simpa using hne 0),
    hmem_sigma 1 z₀ (by simpa using hne 1),
    hmem_sigma 2 z₀ (by simpa using hne 2),
    hmem_sigma 3 z₀ (by simpa using hne 3)] with
    J hPJ ⟨hΔ, hσ1⟩ ⟨_, hσ2⟩ ⟨_, hσn0⟩ ⟨_, hσn1⟩ ⟨_, hσn2⟩ ⟨_, hσn3⟩
  let LJ := PeriodPair.ofInvariants (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) hΔ
  have hLJ_g2 : LJ.g₂ = g₂Curve α₀ β₀ J := PeriodPair.ofInvariants_g₂ _ _ hΔ
  have hLJ_g3 : LJ.g₃ = g₃Curve α₀ β₀ J := PeriodPair.ofInvariants_g₃ _ _ hΔ
  have hσ_eq (w : ℂ) : Complex.weierstrassSigmaInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) w =
      LJ.weierstrassSigma w := by
    rw [Complex.weierstrassSigmaInv_def, dite_eq_left hΔ]
  have hP_eq (w : ℂ) : Complex.weierstrassPInv (g₂Curve α₀ β₀ J) (g₃Curve α₀ β₀ J) w =
      ℘[LJ] w := by
    rw [Complex.weierstrassPInv_def, dite_eq_left hΔ]
  have hzJ : zC J ∉ LJ.lattice := mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
    (by simpa using hσ1)
  have h2zJ : 2 * zC J ∉ LJ.lattice := mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
    (by simpa using hσ2)
  have h0J : z₀ ∉ LJ.lattice := mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
    (by simpa using hσn0)
  have h1J : z₀ + zC J ∉ LJ.lattice := mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
    (by simpa [add_comm] using hσn1)
  have h2J : z₀ + (2 : ℤ) * zC J ∉ LJ.lattice :=
    mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
      (by simpa [add_comm] using hσn2)
  have h3J : z₀ + (3 : ℤ) * zC J ∉ LJ.lattice :=
    mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ _).mpr
      (by simpa [add_comm] using hσn3)
  have h℘J : ℘[LJ] (zC J) = lamCurve α₀ β₀ J := by rwa [← hP_eq]
  have h℘'sq : ℘'[LJ] (zC J) ^ 2 = α₀ := by
    rw [LJ.derivWeierstrassP_sq (zC J) hzJ, h℘J, hLJ_g2, hLJ_g3, g₃Curve_def]; ring
  obtain ⟨hα_ab, hβ_ab, hJ_ab⟩ := somos4_ab_eq_weierstrassP LJ (zC J) h2zJ
  have hαJ : LJ.weierstrassSigma (2 * zC J) ^ 2 / LJ.weierstrassSigma (zC J) ^ 8 = α₀ :=
    hα_ab.trans h℘'sq
  have hβ_div : -(LJ.weierstrassSigma (3 * zC J) / LJ.weierstrassSigma (zC J) ^ 9) / α₀ =
      β₀ / α₀ := by
    have hL : -(LJ.weierstrassSigma (3 * zC J) / LJ.weierstrassSigma (zC J) ^ 9) / α₀ =
        ℘[LJ] (2 * zC J) - ℘[LJ] (zC J) := by
      rw [← hαJ, hβ_ab]
    rw [hL, LJ.weierstrassP_two_mul h2zJ, h℘J, hLJ_g2, g₂Curve_def]
    have hnum : 6 * lamCurve α₀ β₀ J ^ 2 - (12 * lamCurve α₀ β₀ J ^ 2 - 2 * J) / 2 = J := by ring
    rw [hnum, div_pow, mul_pow, pow_two (2 : ℂ), h℘'sq, lamCurve_def]
    field_simp [hα_ne]; ring
  have hβJ : -(LJ.weierstrassSigma (3 * zC J) / LJ.weierstrassSigma (zC J) ^ 9) = β₀ :=
    (div_left_inj₀ hα_ne).mp hβ_div
  have hJ_val : deriv ℘'[LJ] (zC J) = J := by
    rw [hJ_ab, h℘J, hLJ_g2, g₂Curve_def]; ring
  have hsom := somos4Invariant_sigmaSeq_zero LJ A B hA hB z₀ (zC J) h2zJ h0J h1J h2J h3J
  rw [hαJ, hβJ, hJ_val] at hsom
  refine ⟨hΔ, hzJ, h2zJ, ?_, ?_, ?_⟩
  · simp only [hσ_eq]; exact hαJ
  · simp only [hσ_eq]; exact hβJ
  · convert hsom using 2
    ext n; simp only [sigmaSeq_apply, hσ_eq]

/-- Weighted homogeneity PDE `(4 g₂ ∂_{g₂} + 6 g₃ ∂_{g₃} - z ∂_z + 1) σ(z; g₂, g₃) = 0`
(`main.tex:545`). -/
theorem weierstrassSigma_homogeneity_pde (L : PeriodPair) (z : ℂ) :
    4 * L.g₂ * deriv (fun x : ℂ ↦ Complex.weierstrassSigmaInv x L.g₃ z) L.g₂ +
        6 * L.g₃ * deriv (fun y : ℂ ↦ Complex.weierstrassSigmaInv L.g₂ y z) L.g₃ -
        z * deriv (fun w : ℂ ↦ L.weierstrassSigma w) z + L.weierstrassSigma z = 0 := by
  have h := Complex.weierstrassSigmaInv_homogeneity_pde L.g₂_cube_sub_27_mul_g₃_sq_ne_zero (z := z)
  simpa only [Complex.weierstrassSigmaInv_eq_periodPair] using h

private noncomputable def shadowG₂ (L : PeriodPair) (z : ℂ) : DualNumber ℂ :=
  let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
  let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
  (L.g₂, deriv (g₂Curve α₀ β₀) (deriv ℘'[L] z))

private noncomputable def shadowG₃ (L : PeriodPair) (z : ℂ) : DualNumber ℂ :=
  let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
  let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
  (L.g₃, deriv (g₃Curve α₀ β₀) (deriv ℘'[L] z))

private noncomputable def shadowZ (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    DualNumber ℂ :=
  (z, deriv (zCurve L z h2z) (deriv ℘'[L] z))

/-- Fourth analytic shadow solution `shadowIV` constructed from the dual-number sigma sequence
along the implicit curve `(g₂(J), g₃(J), z(J))`. -/
def shadowIV (L : PeriodPair) (A B z₀ z : ℂ) (n : ℤ) : ℂ := by
  classical
  exact if h : A ≠ 0 ∧ B ≠ 0 ∧ 2 * z ∉ L.lattice then
    (dualSigmaSeq
      ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [h.1])).unit
      ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [h.2.1])).unit
      (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀) (shadowZ L z h.2.2) n).snd
  else 0

/-- Evaluates `shadowIV` directly as the odd component of `dualSigmaSeq`. -/
theorem shadowIV_eq_dualSigmaSeq (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (n : ℤ) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let Ad : (DualNumber ℂ)ˣ :=
      ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [hA])).unit
    let Bd : (DualNumber ℂ)ˣ :=
      ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [hB])).unit
    let G₂ : DualNumber ℂ := (L.g₂, deriv (g₂Curve α₀ β₀) J₀)
    let G₃ : DualNumber ℂ := (L.g₃, deriv (g₃Curve α₀ β₀) J₀)
    let Z₀ : DualNumber ℂ := TrivSqZeroExt.inl z₀
    let Z : DualNumber ℂ := (z, deriv (zCurve L z h2z) J₀)
    shadowIV L A B z₀ z n = (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd := by
  classical
  rw [shadowIV, dite_eq_left ⟨hA, hB, h2z⟩]
  rfl

private lemma periodPair_sigma_data (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    z ∉ L.lattice ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ L.weierstrassSigma z ≠ 0 ∧
      Complex.weierstrassSigmaInv L.g₂ L.g₃ z ≠ 0 ∧
      (PeriodPair.ofInvariants L.g₂ L.g₃
        L.g₂_cube_sub_27_mul_g₃_sq_ne_zero).lattice = L.lattice := by
  have hz := notMem_two_mul_aux L h2z
  have hΔ := L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσZ : Complex.weierstrassSigmaInv L.g₂ L.g₃ z ≠ 0 := by
    rw [Complex.weierstrassSigmaInv_eq_periodPair]; exact hσz
  exact ⟨hz, hΔ, hσz, hσZ, PeriodPair.ofInvariants_lattice_eq hΔ rfl rfl⟩

private lemma shadowDual_even_odd (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let xFun := fun g₂ g₃ w : ℂ ↦
      A * B ^ n * Complex.weierstrassSigmaInv g₂ g₃ (z₀ + (n : ℂ) * w) /
        Complex.weierstrassSigmaInv g₂ g₃ w ^ (n.natAbs ^ 2)
    let xn := sigmaSeq L A B z₀ z n
    (dualSigmaSeq
        ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [hA])).unit
        ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [hB])).unit
        (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀) (shadowZ L z h2z) n).fst = xn ∧
      shadowIV L A B z₀ z n =
        xn * (deriv (zCurve L z h2z) J₀ * (deriv (fun w ↦ xFun L.g₂ L.g₃ w) z / xn) +
          deriv (g₂Curve α₀ β₀) J₀ * (deriv (fun u ↦ xFun u L.g₃ z) L.g₂ / xn) +
          deriv (g₃Curve α₀ β₀) J₀ * (deriv (fun v ↦ xFun L.g₂ v z) L.g₃ / xn)) := by
  intro α₀ β₀ J₀ xFun xn
  obtain ⟨hz, hΔ, _, _, hlat⟩ := periodPair_sigma_data L z h2z
  have hσ_eq : (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ).weierstrassSigma = L.weierstrassSigma :=
    PeriodPair.weierstrassSigma_eq_of_lattice_eq hlat
  let Ad : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [hA])).unit
  let Bd : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [hB])).unit
  have hev := dual_sigma_formula_even_odd Ad Bd
    (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀) (shadowZ L z h2z) n hΔ
    (by simpa [shadowG₂, shadowG₃, shadowZ, hlat] using hz)
    (by simpa [shadowG₂, shadowG₃, shadowZ, hlat] using hne n)
  have hA1 : Ad.1.fst = A := by rw [IsUnit.unit_spec]; simp
  have hA2 : Ad.1.snd = 0 := by rw [IsUnit.unit_spec]; simp
  have hB1 : Bd.1.fst = B := by rw [IsUnit.unit_spec]; simp
  have hB2 : Bd.1.snd = 0 := by rw [IsUnit.unit_spec]; simp
  have hG2f : (shadowG₂ L z).fst = L.g₂ := rfl
  have hG3f : (shadowG₃ L z).fst = L.g₃ := rfl
  have hG2s : (shadowG₂ L z).snd = deriv (g₂Curve α₀ β₀) J₀ := rfl
  have hG3s : (shadowG₃ L z).snd = deriv (g₃Curve α₀ β₀) J₀ := rfl
  have hZf : (shadowZ L z h2z).fst = z := rfl
  have hZs : (shadowZ L z h2z).snd = deriv (zCurve L z h2z) J₀ := rfl
  have hZ0f : (TrivSqZeroExt.inl z₀ : DualNumber ℂ).fst = z₀ := by simp
  have hZ0s : (TrivSqZeroExt.inl z₀ : DualNumber ℂ).snd = 0 := by simp
  refine ⟨?_, ?_⟩
  · have h1 := hev.1
    change (dualSigmaSeq Ad Bd (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀)
        (shadowZ L z h2z) n).fst =
      sigmaSeq (PeriodPair.ofInvariants L.g₂ L.g₃ hΔ)
        Ad.1.fst Bd.1.fst (TrivSqZeroExt.inl z₀).fst (shadowZ L z h2z).fst n at h1
    rw [sigmaSeq_apply, hσ_eq, hA1, hB1, hZ0f, hZf, ← sigmaSeq_apply] at h1
    exact h1
  · rw [shadowIV_eq_dualSigmaSeq L hA hB z₀ z h2z n]
    have h2 := hev.2
    dsimp only at h2
    simp only [hG2f, hG3f, hZf, hZ0f, hG2s, hG3s, hZs, hZ0s, hA1, hA2, hB1, hB2,
      zero_div, zero_mul, zero_add] at h2
    rw [sigmaSeq_apply, hσ_eq, ← sigmaSeq_apply] at h2
    change (dualSigmaSeq Ad Bd (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀)
        (shadowZ L z h2z) n).snd = _ at h2
    change (dualSigmaSeq Ad Bd (shadowG₂ L z) (shadowG₃ L z) (TrivSqZeroExt.inl z₀)
        (shadowZ L z h2z) n).snd = _
    rw [h2]

private lemma hasDerivAt_shadowCurve (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let γ : ℂ → ℂ × ℂ × ℂ := fun J ↦ (g₂Curve α₀ β₀ J, g₃Curve α₀ β₀ J, zCurve L z h2z J)
    γ J₀ = (L.g₂, L.g₃, z) ∧
      HasDerivAt γ (deriv (g₂Curve α₀ β₀) J₀, deriv (g₃Curve α₀ β₀) J₀,
        deriv (zCurve L z h2z) J₀) J₀ := by
  intro α₀ β₀ J₀ γ
  obtain ⟨_, hg2, hg3⟩ := g₂Curve_base L h2z
  have hγ_at : γ J₀ = (L.g₂, L.g₃, z) := by
    dsimp only [γ, α₀, β₀, J₀]
    rw [← hg2, ← hg3, zCurve_apply_self]
  have hg₂_diff : DifferentiableAt ℂ (g₂Curve α₀ β₀) J₀ := by
    unfold g₂Curve lamCurve; fun_prop
  have hg₃_diff : DifferentiableAt ℂ (g₃Curve α₀ β₀) J₀ := by
    unfold g₃Curve g₂Curve lamCurve; fun_prop
  exact ⟨hγ_at, hg₂_diff.hasDerivAt.prodMk
    (hg₃_diff.hasDerivAt.prodMk (differentiableAt_zCurve L z h2z).hasDerivAt)⟩

/-- Logarithmic-derivative formula `eq (y4)` (`main.tex:502-505`) for `shadowIV`. -/
theorem shadowIV_eq_logDeriv (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J₀ := deriv ℘'[L] z
    let xFun := fun g₂ g₃ w : ℂ ↦
      A * B ^ n * Complex.weierstrassSigmaInv g₂ g₃ (z₀ + (n : ℂ) * w) /
        Complex.weierstrassSigmaInv g₂ g₃ w ^ (n.natAbs ^ 2)
    let xn := sigmaSeq L A B z₀ z n
    shadowIV L A B z₀ z n =
      xn * (deriv (zCurve L z h2z) J₀ * (deriv (fun w ↦ xFun L.g₂ L.g₃ w) z / xn) +
        deriv (g₂Curve α₀ β₀) J₀ * (deriv (fun u ↦ xFun u L.g₃ z) L.g₂ / xn) +
        deriv (g₃Curve α₀ β₀) J₀ * (deriv (fun v ↦ xFun L.g₂ v z) L.g₃ / xn)) :=
  (shadowDual_even_odd L hA hB z₀ z h2z hne n).2

private lemma dualEval₃_neg {f : ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ : DualNumber ℂ} :
    dualEval₃ (fun p ↦ -f p) X₁ X₂ X₃ = -dualEval₃ f X₁ X₂ X₃ := by
  ext <;> simp [dualEval₃_fst, dualEval₃_snd, fderiv_fun_neg]

private lemma dualEval₃_mul {f g : ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ : DualNumber ℂ}
    (hf : DifferentiableAt ℂ f (X₁.fst, X₂.fst, X₃.fst))
    (hg : DifferentiableAt ℂ g (X₁.fst, X₂.fst, X₃.fst)) :
    dualEval₃ (fun p ↦ f p * g p) X₁ X₂ X₃ = dualEval₃ f X₁ X₂ X₃ * dualEval₃ g X₁ X₂ X₃ := by
  ext <;> simp [dualEval₃_fst, dualEval₃_snd, fderiv_fun_mul hf hg, mul_comm]

private lemma dualEval₃_pow {f : ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ : DualNumber ℂ}
    (hf : DifferentiableAt ℂ f (X₁.fst, X₂.fst, X₃.fst)) (k : ℕ) :
    dualEval₃ (fun p ↦ f p ^ k) X₁ X₂ X₃ = dualEval₃ f X₁ X₂ X₃ ^ k := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    simp_rw [pow_succ]
    rw [dualEval₃_mul (hf.fun_pow k) hf, ih]

private lemma dualEval₃_inv {g : ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ : DualNumber ℂ}
    (hg : DifferentiableAt ℂ g (X₁.fst, X₂.fst, X₃.fst)) (hg0 : g (X₁.fst, X₂.fst, X₃.fst) ≠ 0) :
    dualEval₃ (fun p ↦ (g p)⁻¹) X₁ X₂ X₃ = (dualEval₃ g X₁ X₂ X₃)⁻¹ := by
  let u : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (dualEval₃ g X₁ X₂ X₃)).mpr (by simpa using hg0)).unit
  have hu : (u : DualNumber ℂ) = dualEval₃ g X₁ X₂ X₃ := IsUnit.unit_spec _
  have hinv : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) = (u : DualNumber ℂ)⁻¹ := by
    have hmul : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) * (u : DualNumber ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← one_mul (u : DualNumber ℂ)⁻¹, ← hmul, mul_assoc,
      TrivSqZeroExt.mul_inv_cancel (by simpa [hu] using hg0), mul_one]
  rw [← hu, ← hinv]
  ext
  · simp [dualNumber_inv_fst, hu]
  · simp only [dualEval₃_snd, dualNumber_inv_snd, hu, dualEval₃_fst]
    have hinv_fd : fderiv ℂ (fun p ↦ (g p)⁻¹) (X₁.fst, X₂.fst, X₃.fst) =
        -(g (X₁.fst, X₂.fst, X₃.fst) ^ 2)⁻¹ •
          fderiv ℂ g (X₁.fst, X₂.fst, X₃.fst) := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_inv hg0).comp_hasFDerivAt (X₁.fst, X₂.fst, X₃.fst) hg.hasFDerivAt).fderiv
    rw [hinv_fd]
    simp only [smul_apply, smul_eq_mul]
    field_simp [hg0]

private lemma dualEval₃_sigma_mul_z (k : ℕ) (G₂ G₃ Z : DualNumber ℂ)
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0) :
    dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 ((k : ℂ) * p.2.2))
        G₂ G₃ Z =
      dualWeierstrassSigma G₂ G₃ ((k : DualNumber ℂ) * Z) := by
  have hk_snd : ((k : DualNumber ℂ) * Z).snd = (k : ℂ) * Z.snd := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [add_mul, TrivSqZeroExt.snd_add, ih, one_mul]; ring
  have hk_fst : ((k : DualNumber ℂ) * Z).fst = (k : ℂ) * Z.fst := by
    clear hk_snd
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [add_mul, TrivSqZeroExt.fst_add, ih, one_mul]; ring
  let Llin : (ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).prod
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).prod
        ((k : ℂ) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))))
  have hL (p : ℂ × ℂ × ℂ) : Llin p = (p.1, p.2.1, (k : ℂ) * p.2.2) := by
    ext <;> simp [Llin, smul_eq_mul]
  have hF : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2)
      (G₂.fst, G₃.fst, (k : ℂ) * Z.fst) :=
    Complex.differentiableAt_weierstrassSigmaInv hΔ
  have hcomp : HasFDerivAt
      (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 ((k : ℂ) * p.2.2))
      ((fderiv ℂ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2)
        (G₂.fst, G₃.fst, (k : ℂ) * Z.fst)).comp Llin)
      (G₂.fst, G₃.fst, Z.fst) := by
    have hcomp' := (by rw [hL]; exact hF :
      DifferentiableAt ℂ _ (Llin (G₂.fst, G₃.fst, Z.fst))).hasFDerivAt.comp
      (G₂.fst, G₃.fst, Z.fst) Llin.hasFDerivAt
    simpa only [Function.comp_def, hL] using hcomp'
  ext
  · simp [dualWeierstrassSigma_fst, hk_fst]
  · rw [dualWeierstrassSigma_def, dualEval₃_snd, dualEval₃_snd, hk_fst, hk_snd,
      hcomp.fderiv, ContinuousLinearMap.comp_apply, hL]

/-- The fourth shadow solution `shadowIV` satisfies the homogeneous shadow Somos-4 equation
`IsHomogShadow` (derived from `dual_sigma_formula_isDualSomos4`). -/
theorem isHomogShadow_shadowIV (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    IsHomogShadow α₀ β₀ (sigmaSeq L A B z₀ z) (shadowIV L A B z₀ z) := by
  intro α₀ β₀
  obtain ⟨_, hΔ, _, hσZ, _⟩ := periodPair_sigma_data L z h2z
  let Ad : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl A : DualNumber ℂ)).mpr (by simp [hA])).unit
  let Bd : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (TrivSqZeroExt.inl B : DualNumber ℂ)).mpr (by simp [hB])).unit
  let G₂ : DualNumber ℂ := shadowG₂ L z
  let G₃ : DualNumber ℂ := shadowG₃ L z
  let Z₀ : DualNumber ℂ := TrivSqZeroExt.inl z₀
  let Z : DualNumber ℂ := shadowZ L z h2z
  have hds := dual_sigma_formula_isDualSomos4 Ad Bd G₂ G₃ Z₀ Z hΔ hσZ
  dsimp only at hds
  let αFun : ℂ × ℂ × ℂ → ℂ := fun p ↦
    Complex.weierstrassSigmaInv p.1 p.2.1 (2 * p.2.2) ^ 2 *
      (Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ^ 8)⁻¹
  let βFun : ℂ × ℂ × ℂ → ℂ := fun p ↦
    -(Complex.weierstrassSigmaInv p.1 p.2.1 (3 * p.2.2) *
      (Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ^ 9)⁻¹)
  have hd_sig (k : ℕ) : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 ((k : ℂ) * p.2.2))
      (L.g₂, L.g₃, z) := by
    change DifferentiableAt ℂ ((fun q : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv q.1 q.2.1 q.2.2) ∘
        fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.1, (k : ℂ) * p.2.2)) (L.g₂, L.g₃, z)
    exact (Complex.differentiableAt_weierstrassSigmaInv (z := (k : ℂ) * z) hΔ).comp
      (L.g₂, L.g₃, z) (by fun_prop)
  have hd_sig1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) (L.g₂, L.g₃, z) :=
    Complex.differentiableAt_weierstrassSigmaInv (z := z) hΔ
  have hpow8_ne : Complex.weierstrassSigmaInv L.g₂ L.g₃ z ^ 8 ≠ 0 := pow_ne_zero 8 hσZ
  have hpow9_ne : Complex.weierstrassSigmaInv L.g₂ L.g₃ z ^ 9 ≠ 0 := pow_ne_zero 9 hσZ
  have hαFun_diff : DifferentiableAt ℂ αFun (L.g₂, L.g₃, z) :=
    ((hd_sig 2).fun_pow 2).fun_mul ((hd_sig1.fun_pow 8).fun_inv hpow8_ne)
  have hβFun_diff : DifferentiableAt ℂ βFun (L.g₂, L.g₃, z) :=
    ((hd_sig 3).fun_mul ((hd_sig1.fun_pow 9).fun_inv hpow9_ne)).fun_neg
  have hα_dual : dualWeierstrassSigma G₂ G₃ (2 * Z) ^ 2 *
      (dualWeierstrassSigma G₂ G₃ Z ^ 8)⁻¹ = dualEval₃ αFun G₂ G₃ Z := by
    have h2 : dualWeierstrassSigma G₂ G₃ (2 * Z) =
        dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 (2 * p.2.2))
          G₂ G₃ Z := by
      simpa using (dualEval₃_sigma_mul_z 2 G₂ G₃ Z hΔ).symm
    have h1 : dualWeierstrassSigma G₂ G₃ Z =
        dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2)
          G₂ G₃ Z := by
      rw [dualWeierstrassSigma_def]
    rw [h2, h1, ← dualEval₃_pow (hd_sig 2) 2, ← dualEval₃_pow hd_sig1 8,
      ← dualEval₃_inv (hd_sig1.fun_pow 8) hpow8_ne,
      ← dualEval₃_mul ((hd_sig 2).fun_pow 2) ((hd_sig1.fun_pow 8).fun_inv hpow8_ne)]
  have hβ_dual : -(dualWeierstrassSigma G₂ G₃ (3 * Z) *
      (dualWeierstrassSigma G₂ G₃ Z ^ 9)⁻¹) = dualEval₃ βFun G₂ G₃ Z := by
    have h3 : dualWeierstrassSigma G₂ G₃ (3 * Z) =
        dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 (3 * p.2.2))
          G₂ G₃ Z := by
      simpa using (dualEval₃_sigma_mul_z 3 G₂ G₃ Z hΔ).symm
    have h1 : dualWeierstrassSigma G₂ G₃ Z =
        dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2)
          G₂ G₃ Z := by
      rw [dualWeierstrassSigma_def]
    rw [h3, h1, ← dualEval₃_pow hd_sig1 9, ← dualEval₃_inv (hd_sig1.fun_pow 9) hpow9_ne,
      ← dualEval₃_mul (hd_sig 3) ((hd_sig1.fun_pow 9).fun_inv hpow9_ne), ← dualEval₃_neg]
  let γ : ℂ → ℂ × ℂ × ℂ := fun J ↦ (g₂Curve α₀ β₀ J, g₃Curve α₀ β₀ J, zCurve L z h2z J)
  obtain ⟨hγ_at, hγ_deriv⟩ := hasDerivAt_shadowCurve L z h2z
  have hcurve_ev := abjsys_curve_eventually L hA hB z₀ z h2z hne
  have hα_deriv : HasDerivAt (fun J ↦ αFun (γ J)) 0 (deriv ℘'[L] z) := by
    refine (hasDerivAt_const (deriv ℘'[L] z) α₀).congr_of_eventuallyEq ?_
    filter_upwards [hcurve_ev] with J ⟨_, _, _, hαJ, _, _⟩
    dsimp only [αFun, γ]
    rw [← div_eq_mul_inv]
    exact hαJ
  have hβ_deriv : HasDerivAt (fun J ↦ βFun (γ J)) 0 (deriv ℘'[L] z) := by
    refine (hasDerivAt_const (deriv ℘'[L] z) β₀).congr_of_eventuallyEq ?_
    filter_upwards [hcurve_ev] with J ⟨_, _, _, _, hβJ, _⟩
    dsimp only [βFun, γ]
    rw [← div_eq_mul_inv]
    exact hβJ
  have hα_snd : fderiv ℂ αFun (L.g₂, L.g₃, z) (G₂.snd, G₃.snd, Z.snd) = 0 := by
    have hc := (hγ_at ▸ hαFun_diff.hasFDerivAt).comp_hasDerivAt (deriv ℘'[L] z) hγ_deriv
    rw [hγ_at] at hc
    exact hc.unique hα_deriv
  have hβ_snd : fderiv ℂ βFun (L.g₂, L.g₃, z) (G₂.snd, G₃.snd, Z.snd) = 0 := by
    have hc := (hγ_at ▸ hβFun_diff.hasFDerivAt).comp_hasDerivAt (deriv ℘'[L] z) hγ_deriv
    rw [hγ_at] at hc
    exact hc.unique hβ_deriv
  have hG2f : G₂.fst = L.g₂ := rfl
  have hG3f : G₃.fst = L.g₃ := rfl
  have hZf : Z.fst = z := rfl
  have hα_eq : dualEval₃ αFun G₂ G₃ Z = TrivSqZeroExt.inl α₀ := by
    ext
    · rw [dualEval₃_fst, hG2f, hG3f, hZf]
      dsimp only [αFun]
      rw [Complex.weierstrassSigmaInv_eq_periodPair, Complex.weierstrassSigmaInv_eq_periodPair]
      simp only [α₀, div_eq_mul_inv, TrivSqZeroExt.fst_inl]
    · rw [dualEval₃_snd]; exact hα_snd
  have hβ_eq : dualEval₃ βFun G₂ G₃ Z = TrivSqZeroExt.inl β₀ := by
    ext
    · rw [dualEval₃_fst, hG2f, hG3f, hZf]
      dsimp only [βFun]
      rw [Complex.weierstrassSigmaInv_eq_periodPair, Complex.weierstrassSigmaInv_eq_periodPair]
      simp only [β₀, div_eq_mul_inv, TrivSqZeroExt.fst_inl]
    · rw [dualEval₃_snd]; exact hβ_snd
  rw [hα_dual, hα_eq, hβ_dual, hβ_eq, isSomos4_dualNumber_iff] at hds
  have heo (n : ℤ) : (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).fst = sigmaSeq L A B z₀ z n ∧
      (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd = shadowIV L A B z₀ z n := by
    refine ⟨(shadowDual_even_odd L hA hB z₀ z h2z hne n).1, ?_⟩
    exact (shadowIV_eq_dualSigmaSeq L hA hB z₀ z h2z n).symm
  have hodd := hds.2
  rw [show (fun n ↦ (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).fst) = sigmaSeq L A B z₀ z from
      funext fun n ↦ (heo n).1,
    show (fun n ↦ (dualSigmaSeq Ad Bd G₂ G₃ Z₀ Z n).snd) = shadowIV L A B z₀ z from
      funext fun n ↦ (heo n).2] at hodd
  simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] at hodd
  rw [isOddSomos4_def] at hodd
  rw [isHomogShadow_iff]
  intro n
  have hn := hodd n
  simp only [zero_mul, add_zero] at hn
  exact hn

private lemma j1Invariant_alg_helper (a b : ℂ) (x y : ℤ → ℂ)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (hder : (((2 * x 0 ^ 1 * y 0) * x 3 ^ 2 + x 0 ^ 2 * (2 * x 3 ^ 1 * y 3) +
        a * ((3 * x 1 ^ 2 * y 1) * x 3 + x 1 ^ 3 * y 3 +
          (y 0 * x 2 ^ 3 + x 0 * (3 * x 2 ^ 2 * y 2))) +
        (b * (2 * x 1 ^ 1 * y 1) * x 2 ^ 2 + b * x 1 ^ 2 * (2 * x 2 ^ 1 * y 2))) *
          (x 0 * x 1 * x 2 * x 3) -
        (x 0 ^ 2 * x 3 ^ 2 + a * (x 1 ^ 3 * x 3 + x 0 * x 2 ^ 3) + b * x 1 ^ 2 * x 2 ^ 2) *
          (((y 0 * x 1 + x 0 * y 1) * x 2 + x 0 * x 1 * y 2) * x 3 +
            x 0 * x 1 * x 2 * y 3)) /
        (x 0 * x 1 * x 2 * x 3) ^ 2 = 1) :
    j1Invariant a 0 b 0 x y 0 = 1 := by
  rw [j1Invariant_def, linInhomD_def, diffOpL_def, linCoeffC0_def, linCoeffC1_def, linCoeffC2_def,
    linCoeffC3_def]
  simp only [zero_mul, add_zero, zero_add]
  field_simp [hx0, hx1, hx2, hx3] at hder ⊢
  linear_combination hder

/-- The second rational invariant `J^(1)` at `n = 0` takes value `1` on `shadowIV`, showing that
`shadowIV` does not lie in the kernel of `diffOpL`. -/
theorem j1Invariant_shadowIV (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) :
    let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    j1Invariant α₀ 0 β₀ 0 (sigmaSeq L A B z₀ z) (shadowIV L A B z₀ z) 0 = 1 := by
  intro α₀ β₀
  obtain ⟨hz, hΔ, _, hσZ, _⟩ := periodPair_sigma_data L z h2z
  let J₀ := deriv ℘'[L] z
  let zC := zCurve L z h2z
  let x := sigmaSeq L A B z₀ z
  let y := shadowIV L A B z₀ z
  have hxne := sigmaSeq_ne_zero_aux L hA hB z₀ z hz hne
  let γ : ℂ → ℂ × ℂ × ℂ := fun J ↦ (g₂Curve α₀ β₀ J, g₃Curve α₀ β₀ J, zC J)
  obtain ⟨hγ_at, hγ_deriv⟩ := hasDerivAt_shadowCurve L z h2z
  let xFun : ℤ → ℂ × ℂ × ℂ → ℂ := fun n p ↦
    A * B ^ n * Complex.weierstrassSigmaInv p.1 p.2.1 (z₀ + (n : ℂ) * p.2.2) /
      Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ^ (n.natAbs ^ 2)
  have hxFun_at (n : ℤ) : xFun n (L.g₂, L.g₃, z) = x n := by
    simp only [xFun, x, sigmaSeq_apply, Complex.weierstrassSigmaInv_eq_periodPair]
  have hxJ_deriv (n : ℤ) : HasDerivAt (fun J ↦ xFun n (γ J)) (y n) J₀ := by
    have hd_num : DifferentiableAt ℂ
        (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 (z₀ + (n : ℂ) * p.2.2))
        (L.g₂, L.g₃, z) := by
      change DifferentiableAt ℂ
        ((fun q : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv q.1 q.2.1 q.2.2) ∘
          fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.1, z₀ + (n : ℂ) * p.2.2)) (L.g₂, L.g₃, z)
      exact (Complex.differentiableAt_weierstrassSigmaInv (z := z₀ + (n : ℂ) * z) hΔ).comp
        (L.g₂, L.g₃, z) (by fun_prop)
    have hd_den : DifferentiableAt ℂ
        (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ^ (n.natAbs ^ 2))
        (L.g₂, L.g₃, z) :=
      (Complex.differentiableAt_weierstrassSigmaInv (z := z) hΔ).fun_pow (n.natAbs ^ 2)
    have hd_xFun : DifferentiableAt ℂ (xFun n) (L.g₂, L.g₃, z) := by
      have hxf : xFun n = fun p : ℂ × ℂ × ℂ ↦
          A * B ^ n * Complex.weierstrassSigmaInv p.1 p.2.1 (z₀ + (n : ℂ) * p.2.2) *
            (Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2 ^ (n.natAbs ^ 2))⁻¹ :=
        funext fun p ↦ div_eq_mul_inv _ _
      rw [hxf]
      exact (hd_num.const_mul (A * B ^ n)).fun_mul (hd_den.fun_inv (pow_ne_zero _ hσZ))
    have hcomp := (hγ_at ▸ hd_xFun.hasFDerivAt).comp_hasDerivAt J₀ hγ_deriv
    let F := xFun n
    let Lf := fderiv ℂ F (L.g₂, L.g₃, z)
    have hd_s {g : ℂ → ℂ × ℂ × ℂ} {t : ℂ} {v : ℂ × ℂ × ℂ}
        (hgt : g t = (L.g₂, L.g₃, z)) (hg : HasDerivAt g v t) :
        deriv (fun s ↦ F (g s)) t = Lf v := by
      have hc := (hgt ▸ hd_xFun.hasFDerivAt).comp_hasDerivAt t hg
      rw [hgt] at hc
      exact hc.deriv
    have h1 : deriv (fun u ↦ xFun n (u, L.g₃, z)) L.g₂ = Lf (1, 0, 0) :=
      hd_s rfl ((hasDerivAt_id L.g₂).prodMk
        ((hasDerivAt_const L.g₂ L.g₃).prodMk (hasDerivAt_const L.g₂ z)))
    have h2 : deriv (fun v ↦ xFun n (L.g₂, v, z)) L.g₃ = Lf (0, 1, 0) :=
      hd_s rfl ((hasDerivAt_const L.g₃ L.g₂).prodMk
        ((hasDerivAt_id L.g₃).prodMk (hasDerivAt_const L.g₃ z)))
    have h3 : deriv (fun w ↦ xFun n (L.g₂, L.g₃, w)) z = Lf (0, 0, 1) :=
      hd_s rfl ((hasDerivAt_const z L.g₂).prodMk
        ((hasDerivAt_const z L.g₃).prodMk (hasDerivAt_id z)))
    have hvec : (deriv (g₂Curve α₀ β₀) J₀, deriv (g₃Curve α₀ β₀) J₀, deriv zC J₀) =
        deriv (g₂Curve α₀ β₀) J₀ • (1, 0, 0) +
          deriv (g₃Curve α₀ β₀) J₀ • (0, 1, 0) + deriv zC J₀ • (0, 0, 1) := by
      ext <;> simp
    have hlin : Lf (deriv (g₂Curve α₀ β₀) J₀, deriv (g₃Curve α₀ β₀) J₀, deriv zC J₀) =
        y n := by
      rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, ← h1, ← h2, ← h3]
      dsimp only [y]
      rw [shadowIV_eq_logDeriv L hA hB z₀ z h2z hne n]
      dsimp only [xFun, zC, J₀, α₀, β₀]
      have hmul (c d : ℂ) :
          sigmaSeq L A B z₀ z n * (c * (d / sigmaSeq L A B z₀ z n)) = c * d := by
        rw [mul_left_comm, mul_div_cancel₀ _ (hxne n)]
      rw [mul_add, mul_add, hmul, hmul, hmul]
      ring
    rw [hγ_at] at hcomp
    change HasDerivAt (fun J ↦ xFun n (γ J))
      (Lf (deriv (g₂Curve α₀ β₀) J₀, deriv (g₃Curve α₀ β₀) J₀, deriv zC J₀)) J₀ at hcomp
    rwa [hlin] at hcomp
  let x0 := fun J ↦ xFun 0 (γ J); let x1 := fun J ↦ xFun 1 (γ J)
  let x2 := fun J ↦ xFun 2 (γ J); let x3 := fun J ↦ xFun 3 (γ J)
  have d0 := hxJ_deriv 0; have d1 := hxJ_deriv 1
  have d2 := hxJ_deriv 2; have d3 := hxJ_deriv 3
  have e0 : x0 J₀ = x 0 := by
    dsimp only [x0]; rw [show γ J₀ = (L.g₂, L.g₃, z) from hγ_at]; exact hxFun_at 0
  have e1 : x1 J₀ = x 1 := by
    dsimp only [x1]; rw [show γ J₀ = (L.g₂, L.g₃, z) from hγ_at]; exact hxFun_at 1
  have e2 : x2 J₀ = x 2 := by
    dsimp only [x2]; rw [show γ J₀ = (L.g₂, L.g₃, z) from hγ_at]; exact hxFun_at 2
  have e3 : x3 J₀ = x 3 := by
    dsimp only [x3]; rw [show γ J₀ = (L.g₂, L.g₃, z) from hγ_at]; exact hxFun_at 3
  let num : ℂ → ℂ := fun J ↦
    x0 J ^ 2 * x3 J ^ 2 + α₀ * (x1 J ^ 3 * x3 J + x0 J * x2 J ^ 3) + β₀ * x1 J ^ 2 * x2 J ^ 2
  let den : ℂ → ℂ := fun J ↦ x0 J * x1 J * x2 J * x3 J
  have hnum_d : HasDerivAt num
      ((2 * x0 J₀ ^ 1 * y 0) * x3 J₀ ^ 2 + x0 J₀ ^ 2 * (2 * x3 J₀ ^ 1 * y 3) +
        α₀ * ((3 * x1 J₀ ^ 2 * y 1) * x3 J₀ + x1 J₀ ^ 3 * y 3 +
          (y 0 * x2 J₀ ^ 3 + x0 J₀ * (3 * x2 J₀ ^ 2 * y 2))) +
        (β₀ * (2 * x1 J₀ ^ 1 * y 1) * x2 J₀ ^ 2 +
          β₀ * x1 J₀ ^ 2 * (2 * x2 J₀ ^ 1 * y 2))) J₀ :=
    (((d0.pow 2).mul (d3.pow 2)).add
      ((((d1.pow 3).mul d3).add (d0.mul (d2.pow 3))).const_mul α₀)).add
      (((d1.pow 2).const_mul β₀).mul (d2.pow 2))
  have hden_d : HasDerivAt den
      (((y 0 * x1 J₀ + x0 J₀ * y 1) * x2 J₀ + x0 J₀ * x1 J₀ * y 2) * x3 J₀ +
        x0 J₀ * x1 J₀ * x2 J₀ * y 3) J₀ :=
    ((d0.mul d1).mul d2).mul d3
  have hden_ne : den J₀ ≠ 0 := by
    dsimp only [den]; rw [e0, e1, e2, e3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hxne 0) (hxne 1)) (hxne 2)) (hxne 3)
  have hdiv := hnum_d.div hden_d hden_ne
  have hid_d : HasDerivAt (fun J ↦ num J / den J) 1 J₀ := by
    refine (hasDerivAt_id J₀).congr_of_eventuallyEq ?_
    filter_upwards [abjsys_curve_eventually L hA hB z₀ z h2z hne] with J ⟨_, _, _, _, _, hsom⟩
    dsimp only [num, den, x0, x1, x2, x3, xFun, γ, zC, α₀, β₀]
    simpa [somos4Invariant_def] using hsom
  have hder := hdiv.unique hid_d
  dsimp only [num, den] at hder
  rw [e0, e1, e2, e3] at hder
  exact j1Invariant_alg_helper α₀ β₀ x y (hxne 0) (hxne 1) (hxne 2) (hxne 3) hder

/-- **Lemma `\label{lin}` (`main.tex:498-555`)**: the four analytic shadow solutions
`y^(i) = x_n`, `y^(ii) = n x_n`, `y^(iii) = x_n ζ(z₀ + n z)`, and `y^(iv) = shadowIV` are
linearly independent over `ℂ`. -/
theorem shadow_linearIndependent (L : PeriodPair) {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) :
    LinearIndependent ℂ
      ![sigmaSeq L A B z₀ z, fun n : ℤ ↦ (n : ℂ) * sigmaSeq L A B z₀ z n,
        shadowIII L A B z₀ z, shadowIV L A B z₀ z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x := sigmaSeq L A B z₀ z
  let y₀ := x; let y₁ := fun n : ℤ ↦ (n : ℂ) * x n
  let y₂ := shadowIII L A B z₀ z; let y₃ := shadowIV L A B z₀ z
  let α₀ := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
  let β₀ := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
  have hz := notMem_two_mul_aux L h2z
  have hx := sigmaSeq_ne_zero_aux L hA hB z₀ z hz hne
  have hlin (n : ℤ) : c 0 * y₀ n + c 1 * y₁ n + c 2 * y₂ n + c 3 * y₃ n = 0 := by
    have hn := congrFun hc n
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.smul_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, smul_eq_mul] at hn
    change c 0 * y₀ n + (c 1 * y₁ n + (c 2 * y₂ n + c 3 * y₃ n)) = 0 at hn
    linear_combination hn
  have hc3 : c 3 = 0 := by
    have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2; have h3 := hlin 3
    have hL0 := diffOpL_self α₀ β₀ hx 0
    have hL1 := diffOpL_id_mul α₀ β₀ hx 0
    have hL2 := diffOpL_shadowIII L hA hB z₀ z h2z hne 0
    have hJ3 := j1Invariant_shadowIV L hA hB z₀ z h2z hne
    dsimp only at hJ3
    rw [j1Invariant_def, linInhomD_def] at hJ3
    simp only [zero_mul, add_zero, zero_add, zero_sub] at hJ3
    have hx0123 : x 0 * x 1 * x 2 * x 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2)) (hx 3)
    have hL3 : diffOpL α₀ β₀ x y₃ 0 = -(x 0 * x 1 * x 2 * x 3) := by
      rw [div_eq_one_iff_eq hx0123] at hJ3
      linear_combination -hJ3
    have hsum : c 0 * diffOpL α₀ β₀ x y₀ 0 + c 1 * diffOpL α₀ β₀ x y₁ 0 +
        c 2 * diffOpL α₀ β₀ x y₂ 0 + c 3 * diffOpL α₀ β₀ x y₃ 0 = 0 := by
      rw [diffOpL_def, diffOpL_def, diffOpL_def, diffOpL_def]
      simp only [zero_add]
      linear_combination
        linCoeffC0 α₀ β₀ x 0 * (x 0)⁻¹ * h0 +
        linCoeffC1 α₀ β₀ x 0 * (x 1)⁻¹ * h1 +
        linCoeffC2 α₀ β₀ x 0 * (x 2)⁻¹ * h2 +
        linCoeffC3 α₀ β₀ x 0 * (x 3)⁻¹ * h3
    rw [hL0, hL1, hL2, hL3] at hsum
    simp only [mul_zero, zero_add] at hsum
    exact mul_right_cancel₀ (neg_ne_zero.mpr hx0123) (by simpa using hsum)
  have hrel (n : ℤ) : c 0 + c 1 * (n : ℂ) + c 2 * L.weierstrassZeta (z₀ + (n : ℂ) * z) = 0 := by
    have hn := hlin n
    change c 0 * x n + c 1 * ((n : ℂ) * x n) + c 2 * shadowIII L A B z₀ z n + c 3 * y₃ n = 0
      at hn
    rw [hc3, zero_mul, add_zero, shadowIII_apply] at hn
    apply mul_right_cancel₀ (hx n)
    linear_combination hn
  have hc2 : c 2 = 0 := by
    by_contra hc2_ne
    have hs1 : L.weierstrassZeta (z₀ + 2 * z) - 2 * L.weierstrassZeta (z₀ + z) +
        L.weierstrassZeta z₀ = 0 := by
      have h0 := hrel 0; have h1 := hrel 1; have h2 := hrel 2
      simp only [Int.cast_zero, zero_mul, mul_zero, add_zero, Int.cast_one, one_mul,
        Int.cast_ofNat] at h0 h1 h2
      apply mul_left_cancel₀ hc2_ne
      rw [mul_zero]; linear_combination h2 - 2 * h1 + h0
    have hs2 : L.weierstrassZeta (z₀ + 3 * z) - 2 * L.weierstrassZeta (z₀ + 2 * z) +
        L.weierstrassZeta (z₀ + z) = 0 := by
      have h1 := hrel 1; have h2 := hrel 2; have h3 := hrel 3
      simp only [Int.cast_one, one_mul, Int.cast_ofNat] at h1 h2 h3
      apply mul_left_cancel₀ hc2_ne
      rw [mul_zero]; linear_combination h3 - 2 * h2 + h1
    have h℘1 : ℘[L] (z₀ + z) ≠ ℘[L] z := by
      intro heq
      have hd := ratioSeq_sigmaSeq_aux L hA hB z₀ z hz (hne 1)
      simp only [Int.cast_one, one_mul] at hd
      rw [heq, sub_self, ratioSeq_def] at hd
      exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (pow_ne_zero 2 (hx _)) hd
    have h℘2 : ℘[L] (z₀ + 2 * z) ≠ ℘[L] z := by
      intro heq
      have hd := ratioSeq_sigmaSeq_aux L hA hB z₀ z hz (hne 2)
      simp only [Int.cast_ofNat] at hd
      rw [heq, sub_self, ratioSeq_def] at hd
      exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (pow_ne_zero 2 (hx _)) hd
    have hadd1 := L.weierstrassZeta_add_sub_two_mul (by simpa using hne 1) hz h℘1
    rw [show z₀ + z + z = z₀ + 2 * z by ring, show z₀ + z - z = z₀ by ring, hs1] at hadd1
    have hadd2 := L.weierstrassZeta_add_sub_two_mul (by simpa using hne 2) hz h℘2
    rw [show z₀ + 2 * z + z = z₀ + 3 * z by ring, show z₀ + 2 * z - z = z₀ + z by ring,
      hs2] at hadd2
    have hwp1 : ℘'[L] (z₀ + z) = 0 :=
      (div_eq_zero_iff.mp hadd1.symm).resolve_right (sub_ne_zero.mpr h℘1)
    have hwp2 : ℘'[L] (z₀ + 2 * z) = 0 :=
      (div_eq_zero_iff.mp hadd2.symm).resolve_right (sub_ne_zero.mpr h℘2)
    have hm1 := (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice (by simpa using hne 1)).mp hwp1
    have hm2 := (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice (by simpa using hne 2)).mp hwp2
    have hbad : 2 * z ∈ L.lattice := by
      rw [show 2 * z = 2 * (z₀ + 2 * z) - 2 * (z₀ + z) by ring]
      exact L.lattice.sub_mem hm2 hm1
    exact h2z hbad
  have hc0 : c 0 = 0 := by
    have h0 := hrel 0
    rw [hc2, Int.cast_zero, zero_mul, mul_zero, add_zero, add_zero] at h0
    exact h0
  have hc1 : c 1 = 0 := by
    have h1 := hrel 1
    rw [hc0, hc2, Int.cast_one, mul_one, zero_mul, add_zero, zero_add] at h1
    exact h1
  intro i
  fin_cases i <;> assumption

end AnalyticShadows

end

end Papers.arxiv_2111_10905
