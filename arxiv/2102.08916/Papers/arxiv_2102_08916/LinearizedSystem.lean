module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Trakhinin, "On weak stability of shock
   waves in 2D compressible elastodynamics", arXiv:2102.08916v1,
   https://arxiv.org/abs/2102.08916v1.
   Original paper copyright (c) 2021 Yuri Trakhinin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HyperbolicDispersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2102_08916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.HermitianSignature.Basic

/-!
# Linearized Elastodynamics System, Matrix Form, and 1-Shock Signature

Standing non-degeneracy properties (`𝔐 > 0` from Lax 1-shock conditions and `det ℱ ≠ 0`),
the constant-coefficient linearized problem `(16)–(19)` and `(20)–(23)` (`§2`), front
elimination `(30)`, perturbation scaling `(x', t', p, v, F, φ)`, symmetric hyperbolic matrix
system `(29)` and boundary system `(31)` (`§3`), and verification of Hersh's 1-shock hypotheses
for `(𝒜₀, 𝒜₁, ξ 𝒜₀ + ω 𝒜₂)`.

## Main declarations

* `mFluxCoeff_pos_of_lax`, `mFluxCoeff_ne_zero_of_lax`, `det_fcalMat_ne_zero_of_admissible`.
* `SatisfiesLinearizedPDE`, `SatisfiesLinearizedBC`, `SatisfiesLinearizedBCNoFront`,
  `linearizedBC_elim_front`, `scaledPerturbation`, `scaledFrontPerturbation`.
* `linA₀`, `linA₀_def`, `linA₀_isSymm`, `linA₁`, `linA₁_def`, `linA₁_isSymm`, `linA₂`,
  `linA₂_def`, `linA₂_isSymm`, `linA₀C`, `linA₀C_def`, `linA₀C_isSymm`, `linA₀C_isHermitian`,
  `linA₁C`, `linA₁C_def`, `linA₁C_isSymm`, `linA₁C_isHermitian`, `linA₂C`, `linA₂C_def`,
  `linA₂C_isSymm`, `linA₂C_isHermitian`, `linDispB`, `linB₀`, `linB₀_def`, `linB₂`, `linB₃`,
  `linBMat`, `satisfiesLinearizedPDE_iff_matrix71`, `satisfiesLinearizedBCNoFront_iff_matrix72`.
* `linA₀C_posDef`, `linDispB_isHermitian`, `linA₁C_isOneShockSignature`, `linA₁C_det_eq`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §§1–3).
-/

public section

namespace Papers.arxiv_2102_08916

open Matrix Set
open scoped ComplexOrder

/-! ### 1. Standing Non-Degeneracy Properties (§§1–2) -/

/-- Lax 1-shock conditions imply `𝔐 = 𝔪² - ρ² (F₁ₙ² + F₂ₙ²) > 0` behind the shock
when `ρ(p⁺) ≠ 0`. -/
theorem mFluxCoeff_pos_of_lax {ρ : ℝ → ℝ} {φ_t φ_x₂ : ℝ}
    {UPlus UMinus : ElastodynamicsState} (hρ : ρ UPlus.p ≠ 0)
    (hLax : SatisfiesLaxOneShock ρ φ_t φ_x₂ UPlus UMinus) :
    0 < mFluxCoeff ρ φ_t φ_x₂ UPlus := by
  have hlt := (satisfiesLaxOneShock_iff ρ φ_t φ_x₂ UPlus UMinus).mp hLax |>.2.1
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
  rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
  have hρ2 : 0 < ρ UPlus.p ^ 2 := sq_pos_of_ne_zero hρ
  rw [mFluxCoeff_apply, massFlux_apply]
  nlinarith

/-- Lax 1-shock conditions imply `𝔐 ≠ 0` behind the shock when `ρ(p⁺) ≠ 0`. -/
theorem mFluxCoeff_ne_zero_of_lax {ρ : ℝ → ℝ} {φ_t φ_x₂ : ℝ}
    {UPlus UMinus : ElastodynamicsState} (hρ : ρ UPlus.p ≠ 0)
    (hLax : SatisfiesLaxOneShock ρ φ_t φ_x₂ UPlus UMinus) :
    mFluxCoeff ρ φ_t φ_x₂ UPlus ≠ 0 :=
  (mFluxCoeff_pos_of_lax hρ hLax).ne'

/-- An admissible rectilinear shock background has invertible scaled deformation gradient `ℱ`. -/
theorem det_fcalMat_ne_zero_of_admissible {P : RectilinearShockParams}
    (hAdm : IsAdmissibleRectilinearShock P) : (fcalMat P).det ≠ 0 := by
  rcases (isAdmissibleRectilinearShock_iff P).mp hAdm with ⟨_, hHypP, _, _, _, _, hdetP, _⟩
  have hc2 : 0 < soundSpeedSq P.ρ P.pPlus := by
    rw [soundSpeedSq_apply]
    exact inv_pos.mpr (by simpa using ((isHyperbolicState_iff _ _).mp hHypP).2)
  have hc : Real.sqrt (soundSpeedSq P.ρ P.pPlus) ≠ 0 := (Real.sqrt_pos.mpr hc2).ne'
  have hF : P.FPlus.det ≠ 0 := fun h ↦ by
    rw [rhoDetF_apply, RectilinearShockParams.statePlus_p,
      RectilinearShockParams.statePlus_F, h, mul_zero] at hdetP
    exact zero_ne_one hdetP
  rw [fcalMat_def, det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hc)) hF

/-! ### 2. Linearized Problem `(16)–(19)`, `(20)–(23)` and Scaling (§2) -/

/-- Pointwise satisfaction of the scaled constant-coefficient linearized PDE `(16)–(19)`. -/
noncomputable def SatisfiesLinearizedPDE (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  let dt := stateDt U t x; let dx₁ := stateDx₁ U t x; let dx₂ := stateDx₂ U t x
  (dt 0 + dx₁ 0 + dx₁ 1 + dx₂ 2 = 0) ∧
  (M ^ 2 * (dt 1 + dx₁ 1) + dx₁ 0 - (ℱ 0 0 * dx₁ 3 + ℱ 1 0 * dx₂ 3) -
    (ℱ 0 1 * dx₁ 5 + ℱ 1 1 * dx₂ 5) = 0) ∧
  (M ^ 2 * (dt 2 + dx₁ 2) + dx₂ 0 - (ℱ 0 0 * dx₁ 4 + ℱ 1 0 * dx₂ 4) -
    (ℱ 0 1 * dx₁ 6 + ℱ 1 1 * dx₂ 6) = 0) ∧
  (dt 3 + dx₁ 3 - (ℱ 0 0 * dx₁ 1 + ℱ 1 0 * dx₂ 1) = 0) ∧
  (dt 4 + dx₁ 4 - (ℱ 0 0 * dx₁ 2 + ℱ 1 0 * dx₂ 2) = 0) ∧
  (dt 5 + dx₁ 5 - (ℱ 0 1 * dx₁ 1 + ℱ 1 1 * dx₂ 1) = 0) ∧
  (dt 6 + dx₁ 6 - (ℱ 0 1 * dx₁ 2 + ℱ 1 1 * dx₂ 2) = 0)

@[simp] theorem satisfiesLinearizedPDE_iff (M ℱ U t x) : SatisfiesLinearizedPDE M ℱ U t x ↔
    (stateDt U t x 0 + stateDx₁ U t x 0 + stateDx₁ U t x 1 + stateDx₂ U t x 2 = 0) ∧
    (M ^ 2 * (stateDt U t x 1 + stateDx₁ U t x 1) + stateDx₁ U t x 0 -
      (ℱ 0 0 * stateDx₁ U t x 3 + ℱ 1 0 * stateDx₂ U t x 3) -
      (ℱ 0 1 * stateDx₁ U t x 5 + ℱ 1 1 * stateDx₂ U t x 5) = 0) ∧
    (M ^ 2 * (stateDt U t x 2 + stateDx₁ U t x 2) + stateDx₂ U t x 0 -
      (ℱ 0 0 * stateDx₁ U t x 4 + ℱ 1 0 * stateDx₂ U t x 4) -
      (ℱ 0 1 * stateDx₁ U t x 6 + ℱ 1 1 * stateDx₂ U t x 6) = 0) ∧
    (stateDt U t x 3 + stateDx₁ U t x 3 -
      (ℱ 0 0 * stateDx₁ U t x 1 + ℱ 1 0 * stateDx₂ U t x 1) = 0) ∧
    (stateDt U t x 4 + stateDx₁ U t x 4 -
      (ℱ 0 0 * stateDx₁ U t x 2 + ℱ 1 0 * stateDx₂ U t x 2) = 0) ∧
    (stateDt U t x 5 + stateDx₁ U t x 5 -
      (ℱ 0 1 * stateDx₁ U t x 1 + ℱ 1 1 * stateDx₂ U t x 1) = 0) ∧
    (stateDt U t x 6 + stateDx₁ U t x 6 -
      (ℱ 0 1 * stateDx₁ U t x 2 + ℱ 1 1 * stateDx₂ U t x 2) = 0) := by rfl

/-- Pointwise satisfaction of the linearized shock boundary conditions `(20)–(23)` on
`x₁ = 0` at `(t, x₂)`. -/
noncomputable def SatisfiesLinearizedBC (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (φ : ℝ × ℝ → ℝ) (t x₂ : ℝ) : Prop :=
  let u := U t ![0, x₂]
  (u.v 0 + d0Param M ℱ * u.p - ell0 ℱ / (M ^ 2 * R) * u.v 1 = 0) ∧
  (a0Param M R ℱ * u.p + (1 - R) * (phiDt φ t x₂ - ell0 ℱ / M ^ 2 * phiDx₂ φ t x₂) = 0 ∧
    u.v 1 + (1 - R) * phiDx₂ φ t x₂ = 0) ∧
  (u.F 0 0 + ℱ 0 0 * u.p - ℱ 1 0 / R * u.v 1 = 0 ∧
    u.F 0 1 + ℱ 0 1 * u.p - ℱ 1 1 / R * u.v 1 = 0) ∧
  (u.F 1 0 - ℱ 0 0 * u.v 1 = 0 ∧ u.F 1 1 - ℱ 0 1 * u.v 1 = 0)

@[simp] theorem satisfiesLinearizedBC_iff (M R ℱ U φ t x₂) :
    SatisfiesLinearizedBC M R ℱ U φ t x₂ ↔
      ((U t ![0, x₂]).v 0 + d0Param M ℱ * (U t ![0, x₂]).p -
        ell0 ℱ / (M ^ 2 * R) * (U t ![0, x₂]).v 1 = 0) ∧
      (a0Param M R ℱ * (U t ![0, x₂]).p +
          (1 - R) * (phiDt φ t x₂ - ell0 ℱ / M ^ 2 * phiDx₂ φ t x₂) = 0 ∧
        (U t ![0, x₂]).v 1 + (1 - R) * phiDx₂ φ t x₂ = 0) ∧
      ((U t ![0, x₂]).F 0 0 + ℱ 0 0 * (U t ![0, x₂]).p - ℱ 1 0 / R * (U t ![0, x₂]).v 1 = 0 ∧
        (U t ![0, x₂]).F 0 1 + ℱ 0 1 * (U t ![0, x₂]).p - ℱ 1 1 / R * (U t ![0, x₂]).v 1 = 0) ∧
      ((U t ![0, x₂]).F 1 0 - ℱ 0 0 * (U t ![0, x₂]).v 1 = 0 ∧
        (U t ![0, x₂]).F 1 1 - ℱ 0 1 * (U t ![0, x₂]).v 1 = 0) := by rfl

/-- Pointwise satisfaction of the front-eliminated boundary conditions `(20), (30),
(22)–(23)` on `x₁ = 0`, where `(30)` is `∂ₜ v₂ - (ℓ₀/M²) ∂₂ v₂ = a₀ ∂₂ p`. -/
noncomputable def SatisfiesLinearizedBCNoFront (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t x₂ : ℝ) : Prop :=
  let u := U t ![0, x₂]
  (u.v 0 + d0Param M ℱ * u.p - ell0 ℱ / (M ^ 2 * R) * u.v 1 = 0) ∧
  (stateDt U t ![0, x₂] 2 - ell0 ℱ / M ^ 2 * stateDx₂ U t ![0, x₂] 2 =
    a0Param M R ℱ * stateDx₂ U t ![0, x₂] 0) ∧
  (u.F 0 0 + ℱ 0 0 * u.p - ℱ 1 0 / R * u.v 1 = 0 ∧
    u.F 0 1 + ℱ 0 1 * u.p - ℱ 1 1 / R * u.v 1 = 0) ∧
  (u.F 1 0 - ℱ 0 0 * u.v 1 = 0 ∧ u.F 1 1 - ℱ 0 1 * u.v 1 = 0)

@[simp] theorem satisfiesLinearizedBCNoFront_iff (M R ℱ U t x₂) :
    SatisfiesLinearizedBCNoFront M R ℱ U t x₂ ↔
      ((U t ![0, x₂]).v 0 + d0Param M ℱ * (U t ![0, x₂]).p -
        ell0 ℱ / (M ^ 2 * R) * (U t ![0, x₂]).v 1 = 0) ∧
      (stateDt U t ![0, x₂] 2 - ell0 ℱ / M ^ 2 * stateDx₂ U t ![0, x₂] 2 =
        a0Param M R ℱ * stateDx₂ U t ![0, x₂] 0) ∧
      ((U t ![0, x₂]).F 0 0 + ℱ 0 0 * (U t ![0, x₂]).p - ℱ 1 0 / R * (U t ![0, x₂]).v 1 = 0 ∧
        (U t ![0, x₂]).F 0 1 + ℱ 0 1 * (U t ![0, x₂]).p - ℱ 1 1 / R * (U t ![0, x₂]).v 1 = 0) ∧
      ((U t ![0, x₂]).F 1 0 - ℱ 0 0 * (U t ![0, x₂]).v 1 = 0 ∧
        (U t ![0, x₂]).F 1 1 - ℱ 0 1 * (U t ![0, x₂]).v 1 = 0) := by rfl

section FrontElimination

private noncomputable def dirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) (q : E) : ℝ := fderiv ℝ f q v

private lemma dirD_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {q : E} (hq : q ∈ V) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f V) (v w : E) : dirD v (dirD w f) q = dirD w (dirD v f) q := by
  have hfc := hf.contDiffAt (hV.mem_nhds hq)
  have hfd := (hfc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hvw : ∀ u z, dirD u (dirD z f) q = fderiv ℝ (fderiv ℝ f) q u z := fun u z ↦ by
    have h := ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp q hfd.hasFDerivAt).fderiv
    change fderiv ℝ (dirD z f) q = _ at h; rw [dirD, h]; rfl
  rw [hvw v w, hvw w v]; exact (hfc.isSymmSndFDerivAt (by simp)).eq v w

private lemma hasDerivAt_dirD_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f V)
    {q v w : E} (hq : q ∈ V) {s₀ : ℝ} :
    HasDerivAt (fun s ↦ dirD w f (q + (s - s₀) • v)) (dirD v (dirD w f) q) s₀ := by
  have hfc := hf.contDiffAt (hV.mem_nhds hq)
  have hfd : DifferentiableAt ℝ (dirD w f) q :=
    (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp q
      ((hfc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  exact hfd.hasFDerivAt.comp_hasDerivAt_of_eq s₀
    (by simpa using (((hasDerivAt_id s₀).sub_const s₀).smul_const v).const_add q) (by simp)

private lemma phiDt_eq_dirD {V : Set (ℝ × ℝ)} (hV : IsOpen V) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ V) {q : ℝ × ℝ} (hq : q ∈ V) : phiDt φ q.1 q.2 = dirD (1, 0) φ q := by
  rw [phiDt_apply, show (fun s ↦ φ (s, q.2)) =
    fun s ↦ φ (q + (s - q.1) • ((1 : ℝ), (0 : ℝ))) by
      funext s; congr 1; ext <;> simp]
  have hf := (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hl := (((hasDerivAt_id q.1).sub_const q.1).smul_const ((1 : ℝ), (0 : ℝ))).const_add q
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq q.1 (by simpa using hl) (by simp)).deriv

private lemma phiDx₂_eq_dirD {V : Set (ℝ × ℝ)} (hV : IsOpen V) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ V) {q : ℝ × ℝ} (hq : q ∈ V) : phiDx₂ φ q.1 q.2 = dirD (0, 1) φ q := by
  rw [phiDx₂_apply, show (fun s ↦ φ (q.1, s)) =
    fun s ↦ φ (q + (s - q.2) • ((0 : ℝ), (1 : ℝ))) by
      funext s; congr 1; ext <;> simp]
  have hf := (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hl := (((hasDerivAt_id q.2).sub_const q.2).smul_const ((0 : ℝ), (1 : ℝ))).const_add q
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq q.2 (by simpa using hl) (by simp)).deriv

private lemma zero_eq_of_eventually_zero {f : ℝ → ℝ} {d s₀ : ℝ}
    (hf : HasDerivAt f d s₀) (h0 : ∀ᶠ s in nhds s₀, f s = 0) : d = 0 :=
  hf.unique ((hasDerivAt_const s₀ 0).congr_of_eventuallyEq h0)

/-- Cross-differentiation elimination of the front perturbation `φ` from `(21)`: for `C²`
`(U, φ)` satisfying `(20)–(23)` on an open neighborhood of `(t, x₂)` along `x₁ = 0`, the
eliminated boundary condition `(30)` holds at `(t, x₂)`. -/
theorem linearizedBC_elim_front {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    {U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {φ : ℝ × ℝ → ℝ}
    {W : Set (ℝ × (Fin 2 → ℝ))} {V : Set (ℝ × ℝ)} {t x₂ : ℝ}
    (hV : IsOpen V) (htx : (t, x₂) ∈ V) (hVW : ∀ q ∈ V, (q.1, ![0, q.2]) ∈ W)
    (hU : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (U q.1 q.2)) W)
    (hφ : ContDiffOn ℝ 2 φ V) (hBC : ∀ q ∈ V, SatisfiesLinearizedBC M R ℱ U φ q.1 q.2) :
    SatisfiesLinearizedBCNoFront M R ℱ U t x₂ := by
  have hBC0 := (satisfiesLinearizedBC_iff M R ℱ U φ t x₂).mp (hBC (t, x₂) htx)
  refine ⟨hBC0.1, ?_, hBC0.2.2.1, hBC0.2.2.2⟩
  let g : ℝ × ℝ → Fin 7 → ℝ := fun q ↦ toVec7 (U q.1 ![0, q.2])
  have hg_cont : ContDiffOn ℝ 2 g V :=
    hU.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiff_const; exact contDiff_snd])).contDiffOn hVW
  have hgd : DifferentiableAt ℝ g (t, x₂) :=
    (hg_cont.contDiffAt (hV.mem_nhds htx)).differentiableAt (by simp)
  have hgd_y : DifferentiableAt ℝ (fun y ↦ g (t, y)) x₂ :=
    hgd.comp x₂ ((differentiableAt_const (𝕜 := ℝ) (x := x₂) t).prodMk differentiableAt_id)
  have hgd_t : DifferentiableAt ℝ (g ∘ fun s ↦ (s, x₂)) t :=
    hgd.comp t (differentiableAt_id.prodMk (differentiableAt_const (𝕜 := ℝ) (x := t) x₂))
  have hgp : DifferentiableAt ℝ (fun y ↦ g (t, y) 0) x₂ := differentiableAt_pi.mp hgd_y 0
  have hgv_t : DifferentiableAt ℝ (fun s ↦ g (s, x₂) 2) t := differentiableAt_pi.mp hgd_t 2
  have hgv_y : DifferentiableAt ℝ (fun y ↦ g (t, y) 2) x₂ := differentiableAt_pi.mp hgd_y 2
  have hN_t : ∀ᶠ s in nhds t, (s, x₂) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hV.mem_nhds htx)
  have hN_y : ∀ᶠ y in nhds x₂, (t, y) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds htx)
  have h_phiDt_dy : HasDerivAt (fun y ↦ phiDt φ t y) (dirD (0, 1) (dirD (1, 0) φ) (t, x₂)) x₂ :=
    (hasDerivAt_dirD_comp hV hφ htx (v := (0, 1)) (w := (1, 0)) (s₀ := x₂)).congr_of_eventuallyEq
      (hN_y.mono fun y hy ↦ by simpa [add_assoc] using phiDt_eq_dirD hV hφ hy)
  have h_phiDx₂_dt :
      HasDerivAt (fun s ↦ phiDx₂ φ s x₂) (dirD (1, 0) (dirD (0, 1) φ) (t, x₂)) t :=
    (hasDerivAt_dirD_comp hV hφ htx (v := (1, 0)) (w := (0, 1)) (s₀ := t)).congr_of_eventuallyEq
      (hN_t.mono fun s hs ↦ by simpa [add_assoc] using phiDx₂_eq_dirD hV hφ hs)
  have h_phiDx₂_dy :
      HasDerivAt (fun y ↦ phiDx₂ φ t y) (dirD (0, 1) (dirD (0, 1) φ) (t, x₂)) x₂ :=
    (hasDerivAt_dirD_comp hV hφ htx (v := (0, 1)) (w := (0, 1)) (s₀ := x₂)).congr_of_eventuallyEq
      (hN_y.mono fun y hy ↦ by simpa [add_assoc] using phiDx₂_eq_dirD hV hφ hy)
  have gp_eq : ∀ y, g (t, y) 0 = (U t ![0, y]).p := fun y ↦ by simp [g, toVec7_apply]
  have gv_eq : ∀ s y, g (s, y) 2 = (U s ![0, y]).v 1 := fun s y ↦ by simp [g, toVec7_apply]
  have h1 := zero_eq_of_eventually_zero ((hgp.hasDerivAt.const_mul (a0Param M R ℱ)).add
      ((h_phiDt_dy.sub (h_phiDx₂_dy.const_mul (ell0 ℱ / M ^ 2))).const_mul (1 - R)))
    (hN_y.mono fun y hy ↦ by simpa [gp_eq] using (hBC (t, y) hy).2.1.1)
  have h2 := zero_eq_of_eventually_zero (hgv_t.hasDerivAt.add (h_phiDx₂_dt.const_mul (1 - R)))
    (hN_t.mono fun s hs ↦ by simpa [gv_eq] using (hBC (s, x₂) hs).2.1.2)
  have h3 := zero_eq_of_eventually_zero (hgv_y.hasDerivAt.add (h_phiDx₂_dy.const_mul (1 - R)))
    (hN_y.mono fun y hy ↦ by simpa [gv_eq] using (hBC (t, y) hy).2.1.2)
  have hschwarz := dirD_comm hV htx hφ (1, 0) (0, 1)
  have hdt_eq : stateDt U t ![0, x₂] 2 = deriv (fun s ↦ g (s, x₂) 2) t := by
    simp [stateDt_apply, g]
  have hdy_v : stateDx₂ U t ![0, x₂] 2 = deriv (fun y ↦ g (t, y) 2) x₂ := by
    simp [stateDx₂_apply, g]
  have hdy_p : stateDx₂ U t ![0, x₂] 0 = deriv (fun y ↦ g (t, y) 0) x₂ := by
    simp [stateDx₂_apply, g]
  rw [hdt_eq, hdy_v, hdy_p]
  linear_combination h2 - (ell0 ℱ / M ^ 2) * h3 - h1 - (1 - R) * hschwarz

end FrontElimination

/-- Dimensionless scaling transformation of a dimensional state perturbation `δU` behind the
shock (`x' = x / l`, `t' = v̂₁⁺ t / l`, `p = δp⁺ / (ρ̂⁺ (ĉ⁺)²)`, `v = δv⁺ / v̂₁⁺`,
`F = δF⁺ / ĉ⁺`). -/
noncomputable def scaledPerturbation (P : RectilinearShockParams) (l : ℝ)
    (δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t' : ℝ) (x' : Fin 2 → ℝ) :
    ElastodynamicsState :=
  let u := δU (l / P.v1Plus * t') (l • x')
  ⟨u.p / (P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus), (P.v1Plus)⁻¹ • u.v,
    (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ • u.F⟩

theorem scaledPerturbation_def (P l δU t' x') : scaledPerturbation P l δU t' x' =
    ⟨(δU (l / P.v1Plus * t') (l • x')).p / (P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus),
      (P.v1Plus)⁻¹ • (δU (l / P.v1Plus * t') (l • x')).v,
      (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ •
        (δU (l / P.v1Plus * t') (l • x')).F⟩ := by rfl

@[simp] theorem scaledPerturbation_p (P l δU t' x') :
    (scaledPerturbation P l δU t' x').p =
      (δU (l / P.v1Plus * t') (l • x')).p / (P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus) := by rfl

@[simp] theorem scaledPerturbation_v (P l δU t' x') : (scaledPerturbation P l δU t' x').v =
    (P.v1Plus)⁻¹ • (δU (l / P.v1Plus * t') (l • x')).v := by rfl

@[simp] theorem scaledPerturbation_F (P l δU t' x') : (scaledPerturbation P l δU t' x').F =
    (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ • (δU (l / P.v1Plus * t') (l • x')).F := by rfl

/-- Dimensionless scaling transformation `φ(t', x'₂) = δφ(t, x₂) / l` of the front
perturbation. -/
noncomputable def scaledFrontPerturbation (P : RectilinearShockParams) (l : ℝ)
    (δφ : ℝ × ℝ → ℝ) (t' x'₂ : ℝ) : ℝ :=
  δφ (l / P.v1Plus * t', l * x'₂) / l

theorem scaledFrontPerturbation_def (P l δφ) : scaledFrontPerturbation P l δφ =
    fun t' x'₂ ↦ δφ (l / P.v1Plus * t', l * x'₂) / l := by rfl

@[simp] theorem scaledFrontPerturbation_apply (P l δφ t' x'₂) :
    scaledFrontPerturbation P l δφ t' x'₂ = δφ (l / P.v1Plus * t', l * x'₂) / l := by rfl

/-- Componentwise scaling multipliers `((ρ̂⁺ (ĉ⁺)²)⁻¹, (v̂₁⁺)⁻¹, (v̂₁⁺)⁻¹, ĉ⁺⁻¹, ...)`
for `toVec7`. -/
noncomputable def scaleVec (P : RectilinearShockParams) : Fin 7 → ℝ :=
  let cInv := (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹
  ![(P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus)⁻¹, (P.v1Plus)⁻¹, (P.v1Plus)⁻¹,
    cInv, cInv, cInv, cInv]

theorem scaleVec_def (P) : scaleVec P =
    let cInv := (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹
    ![(P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus)⁻¹, (P.v1Plus)⁻¹, (P.v1Plus)⁻¹,
      cInv, cInv, cInv, cInv] := by rfl

@[simp] theorem scaleVec_apply (P i) : scaleVec P i =
    let cInv := (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹
    ![(P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus)⁻¹, (P.v1Plus)⁻¹, (P.v1Plus)⁻¹,
      cInv, cInv, cInv, cInv] i := by rfl

private lemma toVec7_scaledPerturbation_eq (P : RectilinearShockParams) (l : ℝ)
    (δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t' : ℝ) (x' : Fin 2 → ℝ) (i : Fin 7) :
    toVec7 (scaledPerturbation P l δU t' x') i =
      scaleVec P i * toVec7 (δU (l / P.v1Plus * t') (l • x')) i := by
  fin_cases i <;> simp [scaleVec_apply, div_eq_mul_inv, mul_comm]

private lemma deriv_scaled_mul {f : ℝ → ℝ} {c a x₀ : ℝ}
    (hf : DifferentiableAt ℝ f (a * x₀)) :
    deriv (fun s ↦ c * f (a * s)) x₀ = c * a * deriv f (a * x₀) := by
  have hc := (hf.hasDerivAt.comp x₀ (by simpa using (hasDerivAt_id x₀).const_mul a)).const_mul c
  dsimp only [Function.comp_def] at hc; rw [hc.deriv]; ring

/-- Time derivative chain rule for `scaledPerturbation`. -/
theorem stateDt_scaledPerturbation {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t' : ℝ} {x' : Fin 2 → ℝ}
    (hdiff : ∀ i : Fin 7,
      DifferentiableAt ℝ (fun s ↦ toVec7 (δU s (l • x')) i) (l / P.v1Plus * t'))
    (i : Fin 7) :
    stateDt (scaledPerturbation P l δU) t' x' i =
      scaleVec P i * (l / P.v1Plus) * stateDt δU (l / P.v1Plus * t') (l • x') i := by
  rw [stateDt_apply, stateDt_apply]
  have hfun : (fun s ↦ toVec7 (scaledPerturbation P l δU s x') i) =
      fun s ↦ scaleVec P i * toVec7 (δU (l / P.v1Plus * s) (l • x')) i :=
    funext fun s ↦ toVec7_scaledPerturbation_eq P l δU s x' i
  rw [hfun, deriv_scaled_mul (hdiff i)]

/-- First spatial derivative chain rule for `scaledPerturbation`. -/
theorem stateDx₁_scaledPerturbation {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t' : ℝ} {x' : Fin 2 → ℝ}
    (hdiff : ∀ i : Fin 7, DifferentiableAt ℝ
      (fun s ↦ toVec7 (δU (l / P.v1Plus * t') ![s, (l • x') 1]) i) ((l • x') 0))
    (i : Fin 7) :
    stateDx₁ (scaledPerturbation P l δU) t' x' i =
      scaleVec P i * l * stateDx₁ δU (l / P.v1Plus * t') (l • x') i := by
  rw [stateDx₁_apply, stateDx₁_apply]
  have hfun : (fun s ↦ toVec7 (scaledPerturbation P l δU t' ![s, x' 1]) i) =
      fun s ↦ scaleVec P i * toVec7 (δU (l / P.v1Plus * t') ![l * s, (l • x') 1]) i := by
    ext s; rw [toVec7_scaledPerturbation_eq, show l • ![s, x' 1] = ![l * s, (l • x') 1] by
      ext j; fin_cases j <;> simp]
  rw [hfun, deriv_scaled_mul (f := fun s ↦ toVec7 (δU (l / P.v1Plus * t') ![s, (l • x') 1]) i)
    (by simpa using hdiff i)]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Second spatial derivative chain rule for `scaledPerturbation`. -/
theorem stateDx₂_scaledPerturbation {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t' : ℝ} {x' : Fin 2 → ℝ}
    (hdiff : ∀ i : Fin 7, DifferentiableAt ℝ
      (fun s ↦ toVec7 (δU (l / P.v1Plus * t') ![(l • x') 0, s]) i) ((l • x') 1))
    (i : Fin 7) :
    stateDx₂ (scaledPerturbation P l δU) t' x' i =
      scaleVec P i * l * stateDx₂ δU (l / P.v1Plus * t') (l • x') i := by
  rw [stateDx₂_apply, stateDx₂_apply]
  have hfun : (fun s ↦ toVec7 (scaledPerturbation P l δU t' ![x' 0, s]) i) =
      fun s ↦ scaleVec P i * toVec7 (δU (l / P.v1Plus * t') ![(l • x') 0, l * s]) i := by
    ext s; rw [toVec7_scaledPerturbation_eq, show l • ![x' 0, s] = ![(l • x') 0, l * s] by
      ext j; fin_cases j <;> simp]
  rw [hfun, deriv_scaled_mul (f := fun s ↦ toVec7 (δU (l / P.v1Plus * t') ![(l • x') 0, s]) i)
    (by simpa using hdiff i)]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Time derivative chain rule for the scaled front perturbation `φ(t', x'₂) = δφ(t, x₂) / l`. -/
theorem phiDt_scaledFrontPerturbation {P : RectilinearShockParams} {l : ℝ} (hl : l ≠ 0)
    {δφ : ℝ × ℝ → ℝ} {t' x'₂ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ δφ (s, l * x'₂)) (l / P.v1Plus * t')) :
    phiDt (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂ =
      (P.v1Plus)⁻¹ * phiDt δφ (l / P.v1Plus * t') (l * x'₂) := by
  rw [phiDt_apply, phiDt_apply]
  have hfun : (fun s ↦ scaledFrontPerturbation P l δφ s x'₂) =
      fun s ↦ l⁻¹ * δφ (l / P.v1Plus * s, l * x'₂) := by
    ext s; simp only [scaledFrontPerturbation_apply, div_eq_inv_mul]
  change deriv (fun s ↦ scaledFrontPerturbation P l δφ s x'₂) t' = _
  rw [hfun, deriv_scaled_mul (f := fun s ↦ δφ (s, l * x'₂)) hdiff]; field_simp

/-- Spatial derivative chain rule for `scaledFrontPerturbation`. -/
theorem phiDx₂_scaledFrontPerturbation {P : RectilinearShockParams} {l : ℝ} (hl : l ≠ 0)
    {δφ : ℝ × ℝ → ℝ} {t' x'₂ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun y ↦ δφ (l / P.v1Plus * t', y)) (l * x'₂)) :
    phiDx₂ (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂ =
      phiDx₂ δφ (l / P.v1Plus * t') (l * x'₂) := by
  rw [phiDx₂_apply, phiDx₂_apply]
  have hfun : (fun y ↦ scaledFrontPerturbation P l δφ t' y) =
      fun y ↦ l⁻¹ * δφ (l / P.v1Plus * t', l * y) := by
    ext y; simp only [scaledFrontPerturbation_apply, div_eq_inv_mul]
  change deriv (fun y ↦ scaledFrontPerturbation P l δφ t' y) x'₂ = _
  rw [hfun, deriv_scaled_mul (f := fun y ↦ δφ (l / P.v1Plus * t', y)) hdiff]; field_simp

/-! ### 3. Symmetric Hyperbolic Matrix System `(29)` and Boundary System `(31)` (§3) -/

/-- Scaled symmetric temporal matrix `𝒜₀ = diag(1, M² I₂, I₄)` in `(29)`. -/
def linA₀ (M : ℝ) : Matrix (Fin 7) (Fin 7) ℝ := diagonal ![1, M ^ 2, M ^ 2, 1, 1, 1, 1]
theorem linA₀_def (M) : linA₀ M = diagonal ![1, M ^ 2, M ^ 2, 1, 1, 1, 1] := by rfl
@[simp] theorem linA₀_apply (M i j) :
    linA₀ M i j = if i = j then ![1, M ^ 2, M ^ 2, 1, 1, 1, 1] i else 0 := by
  rw [linA₀_def, diagonal_apply]
/-- Symmetry of `linA₀`. -/
theorem linA₀_isSymm (M : ℝ) : (linA₀ M).IsSymm := by
  rw [linA₀_def]; exact isSymm_diagonal _

/-- Scaled symmetric `x₁`-flux matrix `𝒜₁` in `(29)`. -/
def linA₁ (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 1 ∨ i = 2 then M ^ 2 else 1)
    else match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 0 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 0 1 | _, _ => 0
theorem linA₁_def (M ℱ) : linA₁ M ℱ = Matrix.of fun i j ↦
    if i = j then (if i = 1 ∨ i = 2 then M ^ 2 else 1)
    else match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 0 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 0 1 | _, _ => 0 := by rfl
@[simp] theorem linA₁_apply (M ℱ i j) : linA₁ M ℱ i j =
    if i = j then (if i = 1 ∨ i = 2 then M ^ 2 else 1)
    else match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 0 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 0 1 | _, _ => 0 := by rfl
/-- Symmetry of `linA₁`. -/
theorem linA₁_isSymm (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₁ M ℱ).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

/-- Scaled symmetric `x₂`-flux matrix `𝒜₂` in `(29)`. -/
def linA₂ (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 1 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 1 1 | _, _ => 0
theorem linA₂_def (ℱ) : linA₂ ℱ = Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 1 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 1 1 | _, _ => 0 := by rfl
@[simp] theorem linA₂_apply (ℱ i j) : linA₂ ℱ i j = match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -ℱ 1 0
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -ℱ 1 1 | _, _ => 0 := by rfl
/-- Symmetry of `linA₂`. -/
theorem linA₂_isSymm (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₂ ℱ).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

/-- Complex lift of `linA₀`. -/
def linA₀C (M : ℝ) : Matrix (Fin 7) (Fin 7) ℂ := (linA₀ M).map ((↑) : ℝ → ℂ)
theorem linA₀C_def (M) : linA₀C M = (linA₀ M).map ((↑) : ℝ → ℂ) := by rfl
@[simp] theorem linA₀C_apply (M i j) : linA₀C M i j = (linA₀ M i j : ℂ) := by rfl
/-- Complex symmetry of `linA₀C`. -/
theorem linA₀C_isSymm (M : ℝ) : (linA₀C M).IsSymm := by
  rw [linA₀C_def]; exact (linA₀_isSymm M).map _
/-- Hermiticity of `linA₀C`. -/
theorem linA₀C_isHermitian (M : ℝ) : (linA₀C M).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, linA₀C_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg ((↑) : ℝ → ℂ) ((linA₀_isSymm M).apply i j)

/-- Complex lift of `linA₁`. -/
def linA₁C (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (linA₁ M ℱ).map ((↑) : ℝ → ℂ)
theorem linA₁C_def (M ℱ) : linA₁C M ℱ = (linA₁ M ℱ).map ((↑) : ℝ → ℂ) := by rfl
@[simp] theorem linA₁C_apply (M ℱ i j) : linA₁C M ℱ i j = (linA₁ M ℱ i j : ℂ) := by rfl
/-- Complex symmetry of `linA₁C`. -/
theorem linA₁C_isSymm (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₁C M ℱ).IsSymm := by
  rw [linA₁C_def]; exact (linA₁_isSymm M ℱ).map _
/-- Hermiticity of `linA₁C`. -/
theorem linA₁C_isHermitian (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₁C M ℱ).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, linA₁C_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg ((↑) : ℝ → ℂ) ((linA₁_isSymm M ℱ).apply i j)

/-- Complex lift of `linA₂`. -/
def linA₂C (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (linA₂ ℱ).map ((↑) : ℝ → ℂ)
theorem linA₂C_def (ℱ) : linA₂C ℱ = (linA₂ ℱ).map ((↑) : ℝ → ℂ) := by rfl
@[simp] theorem linA₂C_apply (ℱ i j) : linA₂C ℱ i j = (linA₂ ℱ i j : ℂ) := by rfl
/-- Complex symmetry of `linA₂C`. -/
theorem linA₂C_isSymm (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₂C ℱ).IsSymm := by
  rw [linA₂C_def]; exact (linA₂_isSymm ℱ).map _
/-- Hermiticity of `linA₂C`. -/
theorem linA₂C_isHermitian (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (linA₂C ℱ).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, linA₂C_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg ((↑) : ℝ → ℂ) ((linA₂_isSymm ℱ).apply i j)

/-- Hermitian tangential dispersion matrix `B(ξ, ω) = ξ 𝒜₀ + ω 𝒜₂` appearing in
`s 𝒜₀ + λ 𝒜₁ + i ω 𝒜₂ = η 𝒜₀ + λ 𝒜₁ + i B(ξ, ω)` for `s = η + i ξ`. -/
def linDispB (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ ω : ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (ξ : ℂ) • linA₀C M + (ω : ℂ) • linA₂C ℱ
theorem linDispB_def (M ℱ ξ ω) :
    linDispB M ℱ ξ ω = (ξ : ℂ) • linA₀C M + (ω : ℂ) • linA₂C ℱ := by rfl
@[simp] theorem linDispB_apply (M ℱ ξ ω i j) :
    linDispB M ℱ ξ ω i j = (ξ : ℂ) * linA₀C M i j + (ω : ℂ) * linA₂C ℱ i j := by rfl
/-- Complex symmetry of `linDispB`. -/
theorem linDispB_isSymm (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ ω : ℝ) :
    (linDispB M ℱ ξ ω).IsSymm := by
  rw [linDispB_def]; exact ((linA₀C_isSymm M).smul _).add ((linA₂C_isSymm ℱ).smul _)

/-- Boundary time-derivative matrix `𝔅₀` of size `6 × 7` in `(31)`. -/
def linB₀ : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 2 then 1 else 0
theorem linB₀_def : linB₀ = Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 2 then 1 else 0 := by rfl
@[simp] theorem linB₀_apply (i j) :
    linB₀ i j = if i.val = 1 ∧ j.val = 2 then 1 else 0 := by rfl

/-- Boundary `x₂`-derivative matrix `𝔅₂` of size `6 × 7` in `(31)`. -/
noncomputable def linB₂ (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 1, 0 => -a0Param M R ℱ | 1, 2 => -(ell0 ℱ / M ^ 2) | _, _ => 0
theorem linB₂_def (M R ℱ) : linB₂ M R ℱ = Matrix.of fun i j ↦ match i.val, j.val with
    | 1, 0 => -a0Param M R ℱ | 1, 2 => -(ell0 ℱ / M ^ 2) | _, _ => 0 := by rfl
@[simp] theorem linB₂_apply (M R ℱ i j) : linB₂ M R ℱ i j = match i.val, j.val with
    | 1, 0 => -a0Param M R ℱ | 1, 2 => -(ell0 ℱ / M ^ 2) | _, _ => 0 := by rfl

/-- Boundary zero-order matrix `𝔅₃` of size `6 × 7` in `(31)`. -/
noncomputable def linB₃ (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => d0Param M ℱ | 0, 1 => 1 | 0, 2 => -(ell0 ℱ / (M ^ 2 * R))
    | 2, 0 => ℱ 0 0 | 2, 2 => -(ℱ 1 0 / R) | 2, 3 => 1
    | 3, 0 => ℱ 0 1 | 3, 2 => -(ℱ 1 1 / R) | 3, 5 => 1
    | 4, 2 => -ℱ 0 0 | 4, 4 => 1 | 5, 2 => -ℱ 0 1 | 5, 6 => 1 | _, _ => 0
theorem linB₃_def (M R ℱ) : linB₃ M R ℱ = Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => d0Param M ℱ | 0, 1 => 1 | 0, 2 => -(ell0 ℱ / (M ^ 2 * R))
    | 2, 0 => ℱ 0 0 | 2, 2 => -(ℱ 1 0 / R) | 2, 3 => 1
    | 3, 0 => ℱ 0 1 | 3, 2 => -(ℱ 1 1 / R) | 3, 5 => 1
    | 4, 2 => -ℱ 0 0 | 4, 4 => 1 | 5, 2 => -ℱ 0 1 | 5, 6 => 1 | _, _ => 0 := by rfl
@[simp] theorem linB₃_apply (M R ℱ i j) : linB₃ M R ℱ i j = match i.val, j.val with
    | 0, 0 => d0Param M ℱ | 0, 1 => 1 | 0, 2 => -(ell0 ℱ / (M ^ 2 * R))
    | 2, 0 => ℱ 0 0 | 2, 2 => -(ℱ 1 0 / R) | 2, 3 => 1
    | 3, 0 => ℱ 0 1 | 3, 2 => -(ℱ 1 1 / R) | 3, 5 => 1
    | 4, 2 => -ℱ 0 0 | 4, 4 => 1 | 5, 2 => -ℱ 0 1 | 5, 6 => 1 | _, _ => 0 := by rfl

/-- Boundary symbol matrix `s 𝔅₀ + i ω 𝔅₂ + 𝔅₃` of size `6 × 7` over `ℂ` from `(34)`. -/
noncomputable def linBMat (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (ω : ℝ) :
    Matrix (Fin 6) (Fin 7) ℂ :=
  s • linB₀.map ((↑) : ℝ → ℂ) + (Complex.I * (ω : ℂ)) • (linB₂ M R ℱ).map ((↑) : ℝ → ℂ) +
    (linB₃ M R ℱ).map ((↑) : ℝ → ℂ)
theorem linBMat_def (M R ℱ s ω) : linBMat M R ℱ s ω =
    s • linB₀.map ((↑) : ℝ → ℂ) + (Complex.I * (ω : ℂ)) • (linB₂ M R ℱ).map ((↑) : ℝ → ℂ) +
      (linB₃ M R ℱ).map ((↑) : ℝ → ℂ) := by rfl
@[simp] theorem linBMat_apply (M R ℱ s ω i j) : linBMat M R ℱ s ω i j = s * (linB₀ i j : ℂ) +
    Complex.I * (ω : ℂ) * (linB₂ M R ℱ i j : ℂ) + (linB₃ M R ℱ i j : ℂ) := by
  simp [linBMat_def, mul_assoc]

/-- Equivalence between the scalar system `(16)–(19)` and the matrix form `(29)`. -/
theorem satisfiesLinearizedPDE_iff_matrix71 (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) :
    SatisfiesLinearizedPDE M ℱ U t x ↔
      linA₀ M *ᵥ stateDt U t x + linA₁ M ℱ *ᵥ stateDx₁ U t x +
        linA₂ ℱ *ᵥ stateDx₂ U t x = 0 := by
  rw [satisfiesLinearizedPDE_iff, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Pi.add_apply, Pi.zero_apply, mulVec,
    dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, linA₀_apply, linA₁_apply,
    linA₂_apply]
  norm_num
  repeat' refine and_congr (iff_of_eq (congrArg (· = 0) (by ring))) ?_
  exact iff_of_eq (congrArg (· = 0) (by ring))

/-- Equivalence between the front-eliminated boundary conditions `(20), (30), (22)–(23)`
and the matrix boundary system `(31)`. -/
theorem satisfiesLinearizedBCNoFront_iff_matrix72 (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t x₂ : ℝ) :
    SatisfiesLinearizedBCNoFront M R ℱ U t x₂ ↔
      linB₀ *ᵥ stateDt U t ![0, x₂] + linB₂ M R ℱ *ᵥ stateDx₂ U t ![0, x₂] +
        linB₃ M R ℱ *ᵥ toVec7 (U t ![0, x₂]) = 0 := by
  rw [satisfiesLinearizedBCNoFront_iff, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Pi.add_apply, Pi.zero_apply, mulVec,
    dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, linB₀_apply, linB₂_apply,
    linB₃_apply, toVec7_apply, Matrix.cons_val_zero, and_assoc]
  norm_num
  refine and_congr (iff_of_eq (congrArg (· = 0) (by ring))) ?_
  refine and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ ?_
  repeat' refine and_congr (iff_of_eq (congrArg (· = 0) (by ring))) ?_
  exact iff_of_eq (congrArg (· = 0) (by ring))

/-- Identification of the dispersion matrix `s 𝒜₀ + λ 𝒜₁ + i ω 𝒜₂` (`s = η + i ξ`) with
`SymmetricHyperbolic.dispersionMatrix (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ ω) η lam`. -/
theorem dispersionMatrix_linSystem_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (η ξ ω : ℝ) (lam : ℂ) :
    SymmetricHyperbolic.dispersionMatrix (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ ω) η lam =
      ((η : ℂ) + Complex.I * (ξ : ℂ)) • linA₀C M + lam • linA₁C M ℱ +
        (Complex.I * (ω : ℂ)) • linA₂C ℱ := by
  ext i j; simp [SymmetricHyperbolic.dispersionMatrix_apply, linDispB_apply]; ring

/-! ### 4. 1-Shock Signature and Hersh Hypotheses -/

/-- Positive definiteness of `linA₀C M` whenever `M ≠ 0`. -/
theorem linA₀C_posDef {M : ℝ} (hM : M ≠ 0) : (linA₀C M).PosDef := by
  have hdiag : linA₀C M = diagonal fun i : Fin 7 ↦
      ((if i = 1 ∨ i = 2 then M ^ 2 else 1 : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [linA₀C_apply, linA₀_apply]
  rw [hdiag]
  refine PosDef.diagonal fun i ↦ ?_
  have hr : 0 < (if i = 1 ∨ i = 2 then M ^ 2 else (1 : ℝ)) := by
    split_ifs
    · exact sq_pos_of_ne_zero hM
    · exact one_pos
  exact_mod_cast hr

/-- Hermiticity of the tangential dispersion matrix `linDispB M ℱ ξ ω` for all `ξ, ω : ℝ`. -/
theorem linDispB_isHermitian (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ ω : ℝ) :
    (linDispB M ℱ ξ ω).IsHermitian := by
  rw [linDispB_def, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    (linA₀C_isHermitian M).eq, (linA₂C_isHermitian ℱ).eq]

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private def congrQ₀ (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of
    ![ ![1, 0, 0, 0, 0, 0, 0],
       ![1, 1, 0, -ℱ 0 0, 0, -ℱ 0 1, 0],
       ![0, 0, 1, 0, -ℱ 0 0, 0, -ℱ 0 1],
       ![0, 0, 0, 1, 0, 0, 0],
       ![0, 0, 0, 0, 1, 0, 0],
       ![0, 0, 0, 0, 0, 1, 0],
       ![0, 0, 0, 0, 0, 0, 1] ]

private def congrQ (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (congrQ₀ ℱ).map ((↑) : ℝ → ℂ)

private lemma congrQ₀_det (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (congrQ₀ ℱ).det = 1 := by
  rw [det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ ↦ by fin_cases j <;> simp [congrQ₀], add_zero]
  have h00 : congrQ₀ ℱ 0 0 = 1 := by simp [congrQ₀]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero]
  have hup : ((congrQ₀ ℱ).submatrix Fin.succ Fin.succ).IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [congrQ₀]
  rw [det_of_isUpperTriangular hup]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  fin_cases i <;> simp [congrQ₀]

private lemma congrQ_det (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : (congrQ ℱ).det = 1 := by
  rw [congrQ, show ((↑) : ℝ → ℂ) = ⇑Complex.ofRealHom from rfl,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, congrQ₀_det, map_one]

private lemma linA₁_congr_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    linA₁ M ℱ = congrQ₀ ℱ *
      diagonal ![1, -(betaSq M ℱ), M ^ 2 - m1Sq ℱ, 1, 1, 1, 1] *
      (congrQ₀ ℱ)ᵀ := by
  ext i j
  rw [mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [sum_fin7, linA₁_apply, betaSq_apply, mStarSq_apply, m1Sq_apply]
  fin_cases i <;> fin_cases j <;> simp [congrQ₀] <;> ring

private lemma linA₁C_congr_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    linA₁C M ℱ = congrQ ℱ *
      diagonal (fun i : Fin 7 ↦
        ((![1, -(betaSq M ℱ), M ^ 2 - m1Sq ℱ, 1, 1, 1, 1] i : ℝ) : ℂ)) *
      (congrQ ℱ)ᴴ := by
  have hmap := congrArg (Complex.ofRealHom.mapMatrix) (linA₁_congr_eq M ℱ)
  have hQconj : (congrQ ℱ)ᴴ = (congrQ₀ ℱ)ᵀ.map ((↑) : ℝ → ℂ) := by
    ext i j; simp [congrQ]
  have hdiag : (diagonal ![1, -(betaSq M ℱ), M ^ 2 - m1Sq ℱ, 1, 1, 1, 1]).map
      ((↑) : ℝ → ℂ) = diagonal (fun i : Fin 7 ↦
        ((![1, -(betaSq M ℱ), M ^ 2 - m1Sq ℱ, 1, 1, 1, 1] i : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [linA₁C_def, hQconj, congrQ, ← hdiag]
  have hcoe : (⇑Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) := rfl
  simpa only [RingHom.mapMatrix_apply, map_mul, hcoe] using hmap

/-- Determinant formula `det 𝒜₁ = -β² (M² - M₁²)`. -/
theorem linA₁C_det_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    (linA₁C M ℱ).det = -(betaSq M ℱ : ℂ) * ((M ^ 2 - m1Sq ℱ : ℝ) : ℂ) := by
  rw [linA₁C_congr_eq, det_mul, det_mul, det_conjTranspose, congrQ_det, det_diagonal]
  simp [Fin.prod_univ_succ, star_one]

/-- Under the Lax bounds `M₁ < M < M_*`, `linA₁C M ℱ` satisfies `IsOneShockSignature`: it is
invertible Hermitian of dimension `7` with signature `5 = 7 - 2`. -/
theorem linA₁C_isOneShockSignature {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM1 : Real.sqrt (m1Sq ℱ) < M) (hMstar : M < Real.sqrt (mStarSq ℱ)) :
    SymmetricHyperbolic.IsOneShockSignature (linA₁C M ℱ) := by
  have hm1_nn : 0 ≤ m1Sq ℱ := by rw [m1Sq_apply]; positivity
  have hm1_lt : m1Sq ℱ < M ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hM1
    rwa [Real.mul_self_sqrt hm1_nn, ← sq] at hsq
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM1
  have hmStar_nn : 0 ≤ mStarSq ℱ := by rw [mStarSq_apply]; linarith
  have hM_lt : M ^ 2 < mStarSq ℱ := by
    have hsq := mul_self_lt_mul_self hM_pos.le hMstar
    rwa [← sq, Real.mul_self_sqrt hmStar_nn] at hsq
  have hbeta_pos : 0 < betaSq M ℱ := by rw [betaSq_apply]; linarith
  have hdiff_pos : 0 < M ^ 2 - m1Sq ℱ := sub_pos.mpr hm1_lt
  let d : Fin 7 → ℝ := ![1, -(betaSq M ℱ), M ^ 2 - m1Sq ℱ, 1, 1, 1, 1]
  have hd_ne : ∀ i : Fin 7, d i ≠ 0 := fun i ↦ by fin_cases i <;> dsimp [d] <;> linarith
  let D : Matrix (Fin 7) (Fin 7) ℂ := diagonal fun i ↦ (d i : ℂ)
  have hD_herm : D.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : ℂ)) (by ext i; simp)
  have hD_unit : IsUnit D.det := by
    rw [det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (hd_ne i))
  have hD_sig : hD_herm.signature = (7 : ℤ) - 2 := by
    rw [Matrix.IsHermitian.signature_diagonal (d := d)]
    have hd1 : d 1 < 0 := neg_lt_zero.mpr hbeta_pos
    have hd2 : (0 : ℝ) < d 2 := hdiff_pos
    have hitem (i : Fin 7) : (if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0) =
        if i = 1 then -1 else 1 := by
      fin_cases i
      · simp [d]
      · simp [hd1, hd1.not_gt]
      · simp [hd2]
      all_goals simp [d]
    simp_rw [hitem]
    decide
  have hD_one : SymmetricHyperbolic.IsOneShockSignature D :=
    (SymmetricHyperbolic.isOneShockSignature_iff_of_isHermitian hD_herm).mpr ⟨hD_unit, hD_sig⟩
  have hQ_unit : IsUnit (congrQ ℱ).det := by rw [congrQ_det]; exact isUnit_one
  rw [linA₁C_congr_eq]
  exact hD_one.congr hQ_unit

/-- Nonvanishing of `det 𝒜₁` under the Lax bounds `M₁ < M < M_*`. -/
theorem linA₁C_det_ne_zero {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM1 : Real.sqrt (m1Sq ℱ) < M) (hMstar : M < Real.sqrt (mStarSq ℱ)) :
    (linA₁C M ℱ).det ≠ 0 :=
  (linA₁C_isOneShockSignature hM1 hMstar).isUnit_det.ne_zero

end Papers.arxiv_2102_08916
