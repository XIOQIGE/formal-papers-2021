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

public import Papers.arxiv_2102_08916.Defs
public import Papers.arxiv_2102_08916.LinearizedSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2102_08916.ConstraintPreservation

/-!
# Linearization and Scaling Bridge `(8), (7) ⇝ (16)–(19), (20)–(23)`

First-variation linearization of the nonlinear elastodynamics PDE `(8)` and Rankine-Hugoniot
jump conditions `(7)` about a constant rectilinear shock background `P : RectilinearShockParams`
(with upstream perturbation `δU⁻ ≡ 0`), composed with the dimensionless scaling `scaledPerturbation`
and `scaledFrontPerturbation`, establishing exact equivalences with `SatisfiesLinearizedPDE` and
`SatisfiesLinearizedBC` under standard Lean axioms.

## Main declarations

* `perturbState`, `nonlinearPDEResidual`, `satisfiesElastodynamicsPDE_iff_residual_eq_zero`,
  `rhResidual`, `satisfiesRankineHugoniotBC_iff_rhResidual_eq_zero`.
* `deriv_nonlinearPDEResidual_perturbState`, `linearizedPDE_from_nonlinear_and_scaling`.
* `rhFirstVar`, `linearizedBC_from_rh_and_scaling`.
* Non-vacuity checks and `linearizedSystem_of_admissibleRectilinearShock`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §2).
-/

public section

namespace Papers.arxiv_2102_08916

open Matrix

/-! ### 1. Perturbed States and Nonlinear Residuals -/

/-- Linearly perturbed elastodynamics state `U₀ + ε δU` in 7-vector coordinates. -/
def perturbState (U₀ δU : ElastodynamicsState) (ε : ℝ) : ElastodynamicsState :=
  ofVec7 (toVec7 U₀ + ε • toVec7 δU)

theorem perturbState_def (U₀ δU : ElastodynamicsState) (ε : ℝ) :
    perturbState U₀ δU ε = ofVec7 (toVec7 U₀ + ε • toVec7 δU) := by rfl

@[simp] theorem perturbState_p (U₀ δU : ElastodynamicsState) (ε : ℝ) :
    (perturbState U₀ δU ε).p = U₀.p + ε * δU.p := by simp [perturbState_def]

@[simp] theorem perturbState_v (U₀ δU : ElastodynamicsState) (ε : ℝ) :
    (perturbState U₀ δU ε).v = U₀.v + ε • δU.v := by
  ext i; fin_cases i <;> simp [perturbState_def]

@[simp] theorem perturbState_F (U₀ δU : ElastodynamicsState) (ε : ℝ) :
    (perturbState U₀ δU ε).F = U₀.F + ε • δU.F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perturbState_def]

@[simp] theorem toVec7_perturbState (U₀ δU : ElastodynamicsState) (ε : ℝ) :
    toVec7 (perturbState U₀ δU ε) = toVec7 U₀ + ε • toVec7 δU := by
  rw [perturbState_def]; exact toVec7_ofVec7 _

@[simp] theorem perturbState_zero (U₀ δU : ElastodynamicsState) :
    perturbState U₀ δU 0 = U₀ := by
  rw [perturbState_def, zero_smul, add_zero, ofVec7_toVec7]

/-- Residual vector `A₀(U) ∂ₜU + A₁(U) ∂₁U + A₂(U) ∂₂U` of the nonlinear system `(8)`. -/
noncomputable def nonlinearPDEResidual (ρ : ℝ → ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) : Fin 7 → ℝ :=
  A₀Mat ρ (U t x) *ᵥ stateDt U t x + A₁Mat ρ (U t x) *ᵥ stateDx₁ U t x +
    A₂Mat ρ (U t x) *ᵥ stateDx₂ U t x

theorem nonlinearPDEResidual_def : nonlinearPDEResidual = fun ρ U t x ↦
    A₀Mat ρ (U t x) *ᵥ stateDt U t x + A₁Mat ρ (U t x) *ᵥ stateDx₁ U t x +
      A₂Mat ρ (U t x) *ᵥ stateDx₂ U t x := by rfl

@[simp] theorem nonlinearPDEResidual_apply (ρ U t x i) :
    nonlinearPDEResidual ρ U t x i = (A₀Mat ρ (U t x) *ᵥ stateDt U t x +
      A₁Mat ρ (U t x) *ᵥ stateDx₁ U t x + A₂Mat ρ (U t x) *ᵥ stateDx₂ U t x) i := by rfl

/-- Pointwise PDE satisfaction is equivalent to vanishing of `nonlinearPDEResidual`. -/
theorem satisfiesElastodynamicsPDE_iff_residual_eq_zero (ρ : ℝ → ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) :
    SatisfiesElastodynamicsPDE ρ U t x ↔ nonlinearPDEResidual ρ U t x = 0 := by
  rw [satisfiesElastodynamicsPDE_iff, nonlinearPDEResidual_def]

/-- Residual vector of the seven Rankine-Hugoniot boundary conditions `(7)`. -/
noncomputable def rhResidual (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ)
    (UPlus UMinus : ElastodynamicsState) : Fin 7 → ℝ :=
  ![massFlux ρ φ_t φ_x₂ UPlus - massFlux ρ φ_t φ_x₂ UMinus,
    mFluxCoeff ρ φ_t φ_x₂ UPlus * ((ρ UPlus.p)⁻¹ - (ρ UMinus.p)⁻¹) +
      (1 + φ_x₂ ^ 2) * (UPlus.p - UMinus.p),
    vTangent φ_x₂ UPlus.v - vTangent φ_x₂ UMinus.v,
    fTangent φ_x₂ UPlus.F 0 - fTangent φ_x₂ UMinus.F 0,
    fTangent φ_x₂ UPlus.F 1 - fTangent φ_x₂ UMinus.F 1,
    ρ UPlus.p * fNormal φ_x₂ UPlus.F 0 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 0,
    ρ UPlus.p * fNormal φ_x₂ UPlus.F 1 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 1]

theorem rhResidual_def : rhResidual = fun ρ φ_t φ_x₂ UPlus UMinus ↦
    ![massFlux ρ φ_t φ_x₂ UPlus - massFlux ρ φ_t φ_x₂ UMinus,
      mFluxCoeff ρ φ_t φ_x₂ UPlus * ((ρ UPlus.p)⁻¹ - (ρ UMinus.p)⁻¹) +
        (1 + φ_x₂ ^ 2) * (UPlus.p - UMinus.p),
      vTangent φ_x₂ UPlus.v - vTangent φ_x₂ UMinus.v,
      fTangent φ_x₂ UPlus.F 0 - fTangent φ_x₂ UMinus.F 0,
      fTangent φ_x₂ UPlus.F 1 - fTangent φ_x₂ UMinus.F 1,
      ρ UPlus.p * fNormal φ_x₂ UPlus.F 0 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 0,
      ρ UPlus.p * fNormal φ_x₂ UPlus.F 1 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 1] := by rfl

@[simp] theorem rhResidual_apply (ρ φ_t φ_x₂ UPlus UMinus i) :
    rhResidual ρ φ_t φ_x₂ UPlus UMinus i =
      ![massFlux ρ φ_t φ_x₂ UPlus - massFlux ρ φ_t φ_x₂ UMinus,
        mFluxCoeff ρ φ_t φ_x₂ UPlus * ((ρ UPlus.p)⁻¹ - (ρ UMinus.p)⁻¹) +
          (1 + φ_x₂ ^ 2) * (UPlus.p - UMinus.p),
        vTangent φ_x₂ UPlus.v - vTangent φ_x₂ UMinus.v,
        fTangent φ_x₂ UPlus.F 0 - fTangent φ_x₂ UMinus.F 0,
        fTangent φ_x₂ UPlus.F 1 - fTangent φ_x₂ UMinus.F 1,
        ρ UPlus.p * fNormal φ_x₂ UPlus.F 0 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 0,
        ρ UPlus.p * fNormal φ_x₂ UPlus.F 1 - ρ UMinus.p * fNormal φ_x₂ UMinus.F 1] i := by rfl

/-- Rankine-Hugoniot conditions hold if and only if `rhResidual` vanishes. -/
theorem satisfiesRankineHugoniotBC_iff_rhResidual_eq_zero (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ)
    (UPlus UMinus : ElastodynamicsState) :
    SatisfiesRankineHugoniotBC ρ φ_t φ_x₂ UPlus UMinus ↔
      rhResidual ρ φ_t φ_x₂ UPlus UMinus = 0 := by
  rw [satisfiesRankineHugoniotBC_iff, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, rhResidual_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply, sub_eq_zero, and_true, and_assoc]

/-! ### 2. PDE Linearization and Scaling `(8) ⇝ (16)–(19)` -/

private lemma hasDerivAt_id_mul_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun ε ↦ ε * g ε) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  simp [slope_def_field, hε]

private lemma partial_diffs_of_differentiableAt
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t : ℝ} {x : Fin 2 → ℝ}
    (hδU : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2)) (t, x)) :
    (∀ k, DifferentiableAt ℝ (fun s ↦ toVec7 (δU s x) k) t) ∧
    (∀ k, DifferentiableAt ℝ (fun s ↦ toVec7 (δU t ![s, x 1]) k) (x 0)) ∧
    (∀ k, DifferentiableAt ℝ (fun s ↦ toVec7 (δU t ![x 0, s]) k) (x 1)) := by
  have hx : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext j; fin_cases j <;> rfl
  have hδU' : DifferentiableAt ℝ
      (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2)) (t, ![x 0, x 1]) := by rwa [hx]
  have htp : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have ht : DifferentiableAt ℝ (fun s ↦ toVec7 (δU s x)) t :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2))
      (f := fun s : ℝ ↦ (s, x)) t hδU htp
  have hx1p : DifferentiableAt ℝ (fun s : ℝ ↦ (t, ![s, x 1])) (x 0) :=
    (differentiableAt_const t).prodMk (differentiableAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact differentiableAt_id
      · exact differentiableAt_const _)
  have hx1 : DifferentiableAt ℝ (fun s ↦ toVec7 (δU t ![s, x 1])) (x 0) :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2))
      (f := fun s : ℝ ↦ (t, ![s, x 1])) (x 0) hδU' hx1p
  have hx2p : DifferentiableAt ℝ (fun s : ℝ ↦ (t, ![x 0, s])) (x 1) :=
    (differentiableAt_const t).prodMk (differentiableAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact differentiableAt_const _
      · exact differentiableAt_id)
  have hx2 : DifferentiableAt ℝ (fun s ↦ toVec7 (δU t ![x 0, s])) (x 1) :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2))
      (f := fun s : ℝ ↦ (t, ![x 0, s])) (x 1) hδU' hx2p
  exact ⟨fun k ↦ differentiableAt_pi.mp ht k, fun k ↦ differentiableAt_pi.mp hx1 k,
    fun k ↦ differentiableAt_pi.mp hx2 k⟩

private lemma stateD_perturbState_eq (U₀ : ElastodynamicsState)
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t : ℝ} {x : Fin 2 → ℝ}
    (hδU : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2)) (t, x))
    (ε : ℝ) (k : Fin 7) :
    stateDt (fun τ y ↦ perturbState U₀ (δU τ y) ε) t x k = ε * stateDt δU t x k ∧
    stateDx₁ (fun τ y ↦ perturbState U₀ (δU τ y) ε) t x k = ε * stateDx₁ δU t x k ∧
    stateDx₂ (fun τ y ↦ perturbState U₀ (δU τ y) ε) t x k = ε * stateDx₂ δU t x k := by
  rcases partial_diffs_of_differentiableAt hδU with ⟨ht, hx1, hx2⟩
  simp only [stateDt_apply, stateDx₁_apply, stateDx₂_apply, toVec7_perturbState, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact ⟨by rw [deriv_const_add, deriv_const_mul _ (ht k)],
    by rw [deriv_const_add, deriv_const_mul _ (hx1 k)],
    by rw [deriv_const_add, deriv_const_mul _ (hx2 k)]⟩

private lemma continuousAt_A_entries {ρ : ℝ → ℝ} {U₀ δU : ElastodynamicsState}
    (hρ : ContDiff ℝ 2 ρ) (hHyp : IsHyperbolicState ρ U₀) (i k : Fin 7) :
    ContinuousAt (fun ε ↦ A₀Mat ρ (perturbState U₀ δU ε) i k) 0 ∧
    ContinuousAt (fun ε ↦ A₁Mat ρ (perturbState U₀ δU ε) i k) 0 ∧
    ContinuousAt (fun ε ↦ A₂Mat ρ (perturbState U₀ δU ε) i k) 0 := by
  rcases (isHyperbolicState_iff ρ U₀).mp hHyp with ⟨hρpos, _⟩
  have hp : Continuous (fun ε : ℝ ↦ U₀.p + ε * δU.p) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hρc : ContinuousAt (fun ε ↦ ρ (U₀.p + ε * δU.p)) 0 :=
    (hρ.continuous.comp hp).continuousAt
  have hdρc : ContinuousAt (fun ε ↦ deriv ρ (U₀.p + ε * δU.p)) 0 :=
    ((hρ.continuous_deriv (by simp)).comp hp).continuousAt
  have hρdρ : ContinuousAt (fun ε ↦ deriv ρ (U₀.p + ε * δU.p) * (ρ (U₀.p + ε * δU.p))⁻¹) 0 :=
    hdρc.fun_mul (hρc.inv₀ (by simpa using hρpos.ne'))
  have hv : ∀ r : Fin 2, ContinuousAt (fun ε ↦ U₀.v r + ε * δU.v r) 0 := fun r ↦
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hF : ∀ a b : Fin 2, ContinuousAt (fun ε ↦ U₀.F a b + ε * δU.F a b) 0 := fun a b ↦
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hneg : ∀ {f : ℝ → ℝ}, ContinuousAt f 0 → ContinuousAt (fun ε ↦ -f ε) 0 := fun hf ↦ hf.neg
  refine ⟨?_, ?_, ?_⟩
  · simp only [A₀Mat_apply, perturbState_p, soundSpeedSq_apply, _root_.mul_inv_rev, inv_inv]
    split_ifs <;> [exact hρdρ; exact hρc; exact continuousAt_const]
  · simp only [A₁Mat_apply, perturbState_p, perturbState_v, perturbState_F, soundSpeedSq_apply,
      div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact (hv 0).fun_mul hρdρ
    · exact hρc.fun_mul (hv 0)
    · rcases i with ⟨iv, hiv⟩; rcases k with ⟨kv, hkv⟩
      interval_cases iv <;> interval_cases kv <;>
        first
        | exact continuousAt_const
        | exact hneg (hρc.fun_mul (hF 0 0))
        | exact hneg (hρc.fun_mul (hF 0 1))
  · simp only [A₂Mat_apply, perturbState_p, perturbState_v, perturbState_F, soundSpeedSq_apply,
      div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact (hv 1).fun_mul hρdρ
    · exact hρc.fun_mul (hv 1)
    · rcases i with ⟨iv, hiv⟩; rcases k with ⟨kv, hkv⟩
      interval_cases iv <;> interval_cases kv <;>
        first
        | exact continuousAt_const
        | exact hneg (hρc.fun_mul (hF 1 0))
        | exact hneg (hρc.fun_mul (hF 1 1))

private lemma continuousAt_fin7_sum {f : Fin 7 → ℝ → ℝ}
    (hf : ∀ k, ContinuousAt (f k) 0) : ContinuousAt (fun ε ↦ ∑ k : Fin 7, f k ε) 0 := by
  simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (hf 0).fun_add ((hf 1).fun_add ((hf 2).fun_add
    ((hf 3).fun_add ((hf 4).fun_add ((hf 5).fun_add (hf 6))))))

private lemma sum_mul_const_mul (f g : Fin 7 → ℝ) (ε : ℝ) :
    (∑ k : Fin 7, f k * (ε * g k)) = ε * ∑ k : Fin 7, f k * g k := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact first variation of the nonlinear PDE residual `(8)` about a constant rectilinear
background `P.statePlus`. -/
theorem deriv_nonlinearPDEResidual_perturbState {P : RectilinearShockParams}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t : ℝ} {x : Fin 2 → ℝ}
    (hρ : ContDiff ℝ 2 P.ρ) (hHyp : IsHyperbolicState P.ρ P.statePlus)
    (hδU : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2)) (t, x))
    (i : Fin 7) :
    deriv (fun ε ↦ nonlinearPDEResidual P.ρ
      (fun τ y ↦ perturbState P.statePlus (δU τ y) ε) t x i) 0 =
      (A₀Mat P.ρ P.statePlus *ᵥ stateDt δU t x +
        A₁Mat P.ρ P.statePlus *ᵥ stateDx₁ δU t x +
        A₂Mat P.ρ P.statePlus *ᵥ stateDx₂ δU t x) i := by
  let Uε : ℝ → ℝ → (Fin 2 → ℝ) → ElastodynamicsState :=
    fun ε τ y ↦ perturbState P.statePlus (δU τ y) ε
  let g : ℝ → ℝ := fun ε ↦ (A₀Mat P.ρ (Uε ε t x) *ᵥ stateDt δU t x +
    A₁Mat P.ρ (Uε ε t x) *ᵥ stateDx₁ δU t x + A₂Mat P.ρ (Uε ε t x) *ᵥ stateDx₂ δU t x) i
  have hfun : (fun ε ↦ nonlinearPDEResidual P.ρ (Uε ε) t x i) = fun ε ↦ ε * g ε := by
    ext ε
    simp only [nonlinearPDEResidual_apply, Pi.add_apply, mulVec, dotProduct, g]
    have hs : ∀ k, stateDt (Uε ε) t x k = ε * stateDt δU t x k ∧
        stateDx₁ (Uε ε) t x k = ε * stateDx₁ δU t x k ∧
        stateDx₂ (Uε ε) t x k = ε * stateDx₂ δU t x k :=
      fun k ↦ stateD_perturbState_eq P.statePlus hδU ε k
    simp_rw [fun k ↦ (hs k).1, fun k ↦ (hs k).2.1, fun k ↦ (hs k).2.2, sum_mul_const_mul]
    ring
  have hcont : ContinuousAt g 0 := by
    simp only [g, Pi.add_apply, mulVec, dotProduct]
    refine ((continuousAt_fin7_sum fun k ↦
        (continuousAt_A_entries (δU := δU t x) hρ hHyp i k).1.fun_mul
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ stateDt δU t x k) 0)).fun_add
      (continuousAt_fin7_sum fun k ↦
        (continuousAt_A_entries (δU := δU t x) hρ hHyp i k).2.1.fun_mul
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ stateDx₁ δU t x k) 0))).fun_add
      (continuousAt_fin7_sum fun k ↦
        (continuousAt_A_entries (δU := δU t x) hρ hHyp i k).2.2.fun_mul
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ stateDx₂ δU t x k) 0))
  rw [hfun, (hasDerivAt_id_mul_of_continuousAt hcont).deriv]
  simp [g, Uε]

private lemma scaleVec_ne_zero {P : RectilinearShockParams}
    (hρ : 0 < P.ρ P.pPlus) (hd : 0 < deriv P.ρ P.pPlus) (hv : 0 < P.v1Plus) (k : Fin 7) :
    scaleVec P k ≠ 0 := by
  have hc2 : 0 < soundSpeedSq P.ρ P.pPlus := by rw [soundSpeedSq_apply]; positivity
  have h0 : (P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus)⁻¹ ≠ 0 := by positivity
  have h1 : (P.v1Plus)⁻¹ ≠ 0 := by positivity
  have h2 : (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ ≠ 0 := by positivity
  rw [scaleVec_apply]; fin_cases k <;> first | exact h0 | exact h1 | exact h2

private lemma forall_fin7_iff (P : Fin 7 → Prop) :
    (∀ i : Fin 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma scaleVec_inv_eval (P : RectilinearShockParams) :
    (scaleVec P 0)⁻¹ = P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus ∧
    (scaleVec P 1)⁻¹ = P.v1Plus ∧ (scaleVec P 2)⁻¹ = P.v1Plus ∧
    (scaleVec P 3)⁻¹ = Real.sqrt (soundSpeedSq P.ρ P.pPlus) ∧
    (scaleVec P 4)⁻¹ = Real.sqrt (soundSpeedSq P.ρ P.pPlus) ∧
    (scaleVec P 5)⁻¹ = Real.sqrt (soundSpeedSq P.ρ P.pPlus) ∧
    (scaleVec P 6)⁻¹ = Real.sqrt (soundSpeedSq P.ρ P.pPlus) := by
  simp [scaleVec_apply]

private lemma linearOp_statePlus_eval (ρ : ℝ → ℝ) (P : RectilinearShockParams)
    (dt dx₁ dx₂ : Fin 7 → ℝ) :
    let v := A₀Mat ρ P.statePlus *ᵥ dt + A₁Mat ρ P.statePlus *ᵥ dx₁ +
      A₂Mat ρ P.statePlus *ᵥ dx₂
    let r := ρ P.pPlus
    let c₂ := soundSpeedSq ρ P.pPlus
    let v₁ := P.v1Plus
    let F := P.FPlus
    (v 0 = (r * c₂)⁻¹ * (dt 0 + v₁ * dx₁ 0) + (dx₁ 1 + dx₂ 2)) ∧
    (v 1 = r * (dt 1 + v₁ * dx₁ 1) + dx₁ 0 - r * (F 0 0 * dx₁ 3 + F 1 0 * dx₂ 3 +
      F 0 1 * dx₁ 5 + F 1 1 * dx₂ 5)) ∧
    (v 2 = r * (dt 2 + v₁ * dx₁ 2) + dx₂ 0 - r * (F 0 0 * dx₁ 4 + F 1 0 * dx₂ 4 +
      F 0 1 * dx₁ 6 + F 1 1 * dx₂ 6)) ∧
    (v 3 = r * (dt 3 + v₁ * dx₁ 3 - (F 0 0 * dx₁ 1 + F 1 0 * dx₂ 1))) ∧
    (v 4 = r * (dt 4 + v₁ * dx₁ 4 - (F 0 0 * dx₁ 2 + F 1 0 * dx₂ 2))) ∧
    (v 5 = r * (dt 5 + v₁ * dx₁ 5 - (F 0 1 * dx₁ 1 + F 1 1 * dx₂ 1))) ∧
    (v 6 = r * (dt 6 + v₁ * dx₁ 6 - (F 0 1 * dx₁ 2 + F 1 1 * dx₂ 2))) := by
  simp only [Pi.add_apply, mulVec, dotProduct, sum_fin7, A₀Mat_apply, A₁Mat_apply, A₂Mat_apply,
    RectilinearShockParams.statePlus_p, RectilinearShockParams.statePlus_v,
    RectilinearShockParams.statePlus_F, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
  norm_num
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Equivalence between vanishing of the first variation of the nonlinear PDE `(8)` under
scaling and the constant-coefficient dimensionless linearized system `(16)–(19)`. -/
theorem linearizedPDE_from_nonlinear_and_scaling {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t' : ℝ} {x' : Fin 2 → ℝ}
    (hρ : ContDiff ℝ 2 P.ρ) (hHyp : IsHyperbolicState P.ρ P.statePlus)
    (hvPlus : 0 < P.v1Plus) (hl : 0 < l)
    (hδU : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2))
      (l / P.v1Plus * t', l • x')) :
    (∀ i : Fin 7, deriv (fun ε ↦ nonlinearPDEResidual P.ρ
      (fun τ y ↦ perturbState P.statePlus (δU τ y) ε)
      (l / P.v1Plus * t') (l • x') i) 0 = 0) ↔
      SatisfiesLinearizedPDE (machPlus P) (fcalMat P) (scaledPerturbation P l δU) t' x' := by
  rcases partial_diffs_of_differentiableAt hδU with ⟨hdt, hdx1, hdx2⟩
  rcases (isHyperbolicState_iff P.ρ P.statePlus).mp hHyp with ⟨hρpos, hdpos⟩
  simp only [RectilinearShockParams.statePlus_p] at hρpos hdpos
  have hc₂pos : 0 < soundSpeedSq P.ρ P.pPlus := by rw [soundSpeedSq_apply]; exact inv_pos.mpr hdpos
  have hc₀pos : 0 < Real.sqrt (soundSpeedSq P.ρ P.pPlus) := Real.sqrt_pos.mpr hc₂pos
  have hcsq : Real.sqrt (soundSpeedSq P.ρ P.pPlus) ^ 2 = soundSpeedSq P.ρ P.pPlus :=
    Real.sq_sqrt hc₂pos.le
  have hρne := hρpos.ne'; have hc₀ne := hc₀pos.ne'
  have hvne := hvPlus.ne'; have hlne := hl.ne'; have hc₂ne := hc₂pos.ne'
  have hsv := scaleVec_ne_zero hρpos hdpos hvPlus
  have hscale_dt : ∀ k : Fin 7, stateDt δU (l / P.v1Plus * t') (l • x') k =
      (P.v1Plus / l) * (scaleVec P k)⁻¹ * stateDt (scaledPerturbation P l δU) t' x' k := by
    intro k; have hsvk := hsv k
    rw [stateDt_scaledPerturbation hdt k]; field_simp
  have hscale_dx1 : ∀ k : Fin 7, stateDx₁ δU (l / P.v1Plus * t') (l • x') k =
      l⁻¹ * (scaleVec P k)⁻¹ * stateDx₁ (scaledPerturbation P l δU) t' x' k := by
    intro k; have hsvk := hsv k
    rw [stateDx₁_scaledPerturbation hdx1 k]; field_simp
  have hscale_dx2 : ∀ k : Fin 7, stateDx₂ δU (l / P.v1Plus * t') (l • x') k =
      l⁻¹ * (scaleVec P k)⁻¹ * stateDx₂ (scaledPerturbation P l δU) t' x' k := by
    intro k; have hsvk := hsv k
    rw [stateDx₂_scaledPerturbation hdx2 k]; field_simp
  simp_rw [deriv_nonlinearPDEResidual_perturbState hρ hHyp hδU]
  rw [forall_fin7_iff, satisfiesLinearizedPDE_iff]
  rcases linearOp_statePlus_eval P.ρ P (stateDt δU (l / P.v1Plus * t') (l • x'))
    (stateDx₁ δU (l / P.v1Plus * t') (l • x')) (stateDx₂ δU (l / P.v1Plus * t') (l • x'))
    with ⟨he0, he1, he2, he3, he4, he5, he6⟩
  rcases scaleVec_inv_eval P with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩
  rw [he0, he1, he2, he3, he4, he5, he6]
  simp only [hscale_dt, hscale_dx1, hscale_dx2, hs0, hs1, hs2, hs3, hs4, hs5, hs6,
    machPlus_apply, fcalMat_apply]
  have h0 : ∀ a : ℝ, (P.v1Plus / l) * a = 0 ↔ a = 0 :=
    fun a ↦ mul_eq_zero.trans (or_iff_right (div_pos hvPlus hl).ne')
  have h12 : ∀ a : ℝ, (P.ρ P.pPlus * soundSpeedSq P.ρ P.pPlus / l) * a = 0 ↔ a = 0 :=
    fun a ↦ mul_eq_zero.trans (or_iff_right (div_pos (mul_pos hρpos hc₂pos) hl).ne')
  have h36 : ∀ a : ℝ,
      (P.ρ P.pPlus * P.v1Plus * Real.sqrt (soundSpeedSq P.ρ P.pPlus) / l) * a = 0 ↔ a = 0 :=
    fun a ↦ mul_eq_zero.trans
      (or_iff_right (div_pos (mul_pos (mul_pos hρpos hvPlus) hc₀pos) hl).ne')
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h0 _); field_simp; ring
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h12 _)
    field_simp; simp only [hcsq]; ring
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h12 _)
    field_simp; simp only [hcsq]; ring
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h36 _); field_simp
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h36 _); field_simp
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h36 _); field_simp
  · refine (iff_of_eq (congrArg (· = 0) ?_)).trans (h36 _); field_simp

/-! ### 3. Rankine-Hugoniot Linearization and Scaling `(7) ⇝ (20)–(23)` -/

/-- First variation at `ε = 0` of the seven Rankine-Hugoniot boundary residuals `(7)` about
`(P.statePlus, P.stateMinus, 0)` with `δU⁻ ≡ 0`. -/
noncomputable def rhFirstVar (P : RectilinearShockParams)
    (δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (δφ : ℝ × ℝ → ℝ)
    (t x₂ : ℝ) (i : Fin 7) : ℝ :=
  deriv (fun ε ↦ rhResidual P.ρ (ε * phiDt δφ t x₂) (ε * phiDx₂ δφ t x₂)
    (perturbState P.statePlus (δU t ![0, x₂]) ε) P.stateMinus i) 0

theorem rhFirstVar_def : rhFirstVar = fun P δU δφ t x₂ i ↦
    deriv (fun ε ↦ rhResidual P.ρ (ε * phiDt δφ t x₂) (ε * phiDx₂ δφ t x₂)
      (perturbState P.statePlus (δU t ![0, x₂]) ε) P.stateMinus i) 0 := by rfl

@[simp] theorem rhFirstVar_apply (P δU δφ t x₂ i) :
    rhFirstVar P δU δφ t x₂ i = deriv (fun ε ↦ rhResidual P.ρ (ε * phiDt δφ t x₂)
      (ε * phiDx₂ δφ t x₂) (perturbState P.statePlus (δU t ![0, x₂]) ε) P.stateMinus i) 0 := by
  rfl

private lemma deriv_const_mul_comp_const_mul {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (f : ℝ → ℝ) (x₀ : ℝ) :
    deriv (fun s ↦ c * f (a * s)) x₀ = c * a * deriv f (a * x₀) := by
  by_cases hf : DifferentiableAt ℝ f (a * x₀)
  · have hd := ((hf.hasDerivAt.comp x₀
      (by simpa using (hasDerivAt_id x₀).const_mul a)).const_mul c).deriv
    dsimp only [Function.comp_def] at hd; rw [hd]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ c * f (a * s)) x₀ := fun hg ↦ by
      have hlin : DifferentiableAt ℝ (fun y : ℝ ↦ a⁻¹ * y) (a * x₀) :=
        differentiableAt_id.const_mul a⁻¹
      have heq : f = fun y ↦ c⁻¹ * (fun s ↦ c * f (a * s)) (a⁻¹ * y) := by
        ext y; simp [hc, ha]
      have hg' : DifferentiableAt ℝ (fun s ↦ c * f (a * s)) (a⁻¹ * (a * x₀)) := by
        simpa [ha] using hg
      have hfa : DifferentiableAt ℝ f (a * x₀) := by
        rw [heq]; exact (hg'.comp (a * x₀) hlin).const_mul c⁻¹
      exact hf hfa
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private lemma phiDt_scaledFrontPerturbation_eq {P : RectilinearShockParams} {l : ℝ}
    (hv : P.v1Plus ≠ 0) (hl : l ≠ 0) (δφ : ℝ × ℝ → ℝ) (t' x'₂ : ℝ) :
    phiDt (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂ =
      (P.v1Plus)⁻¹ * phiDt δφ (l / P.v1Plus * t') (l * x'₂) := by
  rw [phiDt_apply, phiDt_apply]
  have hfun : (fun s ↦ scaledFrontPerturbation P l δφ s x'₂) =
      fun s ↦ l⁻¹ * δφ (l / P.v1Plus * s, l * x'₂) := by
    ext s; simp [scaledFrontPerturbation_apply, div_eq_inv_mul]
  change deriv (fun s ↦ scaledFrontPerturbation P l δφ s x'₂) t' = _
  rw [hfun, deriv_const_mul_comp_const_mul (inv_ne_zero hl) (div_ne_zero hl hv)
    (fun s ↦ δφ (s, l * x'₂)) t']
  field_simp

private lemma phiDx₂_scaledFrontPerturbation_eq {P : RectilinearShockParams} {l : ℝ}
    (hl : l ≠ 0) (δφ : ℝ × ℝ → ℝ) (t' x'₂ : ℝ) :
    phiDx₂ (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂ =
      phiDx₂ δφ (l / P.v1Plus * t') (l * x'₂) := by
  rw [phiDx₂_apply, phiDx₂_apply]
  have hfun : (fun y ↦ scaledFrontPerturbation P l δφ t' y) =
      fun y ↦ l⁻¹ * δφ (l / P.v1Plus * t', l * y) := by
    ext y; simp [scaledFrontPerturbation_apply, div_eq_inv_mul]
  change deriv (fun y ↦ scaledFrontPerturbation P l δφ t' y) x'₂ = _
  rw [hfun, deriv_const_mul_comp_const_mul (inv_ne_zero hl) hl
    (fun y ↦ δφ (l / P.v1Plus * t', y)) x'₂]
  field_simp

private lemma rhFirstVar_eval {P : RectilinearShockParams}
    (hρ : ContDiff ℝ 2 P.ρ) (hHypPlus : IsHyperbolicState P.ρ P.statePlus)
    (δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (δφ : ℝ × ℝ → ℝ) (t x₂ : ℝ) :
    let u := δU t ![0, x₂]; let φt := phiDt δφ t x₂; let φx := phiDx₂ δφ t x₂
    let ρP := P.ρ P.pPlus; let ρ'P := deriv P.ρ P.pPlus; let ρM := P.ρ P.pMinus
    let vP := P.v1Plus; let vM := P.v1Minus; let FP := P.FPlus; let FM := P.FMinus
    (rhFirstVar P δU δφ t x₂ 0 =
      ρ'P * u.p * vP + ρP * u.v 0 - (ρP - ρM) * φt) ∧
    (rhFirstVar P δU δφ t x₂ 1 =
      (2 * (ρP * vP) * (ρ'P * u.p * vP + ρP * (u.v 0 - φt)) -
        (2 * ρP * (ρ'P * u.p) * (FP 0 0 ^ 2 + FP 0 1 ^ 2) +
          ρP ^ 2 * (2 * FP 0 0 * (u.F 0 0 - FP 1 0 * φx) +
            2 * FP 0 1 * (u.F 0 1 - FP 1 1 * φx)))) * (ρP⁻¹ - ρM⁻¹) +
      ((ρP * vP) ^ 2 - ρP ^ 2 * (FP 0 0 ^ 2 + FP 0 1 ^ 2)) *
        (-(ρ'P * u.p) / ρP ^ 2) + u.p) ∧
    (rhFirstVar P δU δφ t x₂ 2 = u.v 1 + (vP - vM) * φx) ∧
    (rhFirstVar P δU δφ t x₂ 3 = u.F 1 0 + (FP 0 0 - FM 0 0) * φx) ∧
    (rhFirstVar P δU δφ t x₂ 4 = u.F 1 1 + (FP 0 1 - FM 0 1) * φx) ∧
    (rhFirstVar P δU δφ t x₂ 5 =
      ρ'P * u.p * FP 0 0 + ρP * u.F 0 0 - (ρP * FP 1 0 - ρM * FM 1 0) * φx) ∧
    (rhFirstVar P δU δφ t x₂ 6 =
      ρ'P * u.p * FP 0 1 + ρP * u.F 0 1 - (ρP * FP 1 1 - ρM * FM 1 1) * φx) := by
  set u := δU t ![0, x₂]; set φt := phiDt δφ t x₂; set φx := phiDx₂ δφ t x₂
  have hρne : P.ρ P.pPlus ≠ 0 := by
    simpa using ((isHyperbolicState_iff P.ρ P.statePlus).mp hHypPlus).1.ne'
  have hp : HasDerivAt (fun ε ↦ P.pPlus + ε * u.p) u.p 0 := by
    simpa using ((hasDerivAt_id 0).mul_const u.p).const_add P.pPlus
  have hρp : HasDerivAt (fun ε ↦ P.ρ (P.pPlus + ε * u.p)) (deriv P.ρ P.pPlus * u.p) 0 := by
    have hd := (hρ.differentiable (by simp) P.pPlus).hasDerivAt
    simpa [Function.comp_def] using hd.comp_of_eq 0 hp (by simp)
  have hρinv : HasDerivAt (fun ε ↦ (P.ρ (P.pPlus + ε * u.p))⁻¹)
      (-(deriv P.ρ P.pPlus * u.p) / P.ρ P.pPlus ^ 2) 0 := by
    convert hρp.inv (by simpa using hρne) using 2; simp
  have hv0 : HasDerivAt (fun ε ↦ P.v1Plus + ε * u.v 0) (u.v 0) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const (u.v 0)).const_add P.v1Plus
  have hv1 : HasDerivAt (fun ε ↦ ε * u.v 1) (u.v 1) 0 := by
    simpa using (hasDerivAt_id 0).mul_const (u.v 1)
  have hφt : HasDerivAt (fun ε ↦ ε * φt) φt 0 := by simpa using (hasDerivAt_id 0).mul_const φt
  have hφx : HasDerivAt (fun ε ↦ ε * φx) φx 0 := by simpa using (hasDerivAt_id 0).mul_const φx
  have hF : ∀ a b : Fin 2, HasDerivAt (fun ε ↦ P.FPlus a b + ε * u.F a b) (u.F a b) 0 :=
    fun a b ↦ by simpa using ((hasDerivAt_id 0).mul_const (u.F a b)).const_add (P.FPlus a b)
  have hvN : HasDerivAt (fun ε ↦ (P.v1Plus + ε * u.v 0) - (ε * u.v 1) * (ε * φx)) (u.v 0) 0 := by
    convert hv0.sub (hv1.mul hφx) using 1; simp
  have hmP : HasDerivAt
      (fun ε ↦ P.ρ (P.pPlus + ε * u.p) *
        ((P.v1Plus + ε * u.v 0) - (ε * u.v 1) * (ε * φx) - ε * φt))
      (deriv P.ρ P.pPlus * u.p * P.v1Plus + P.ρ P.pPlus * (u.v 0 - φt)) 0 := by
    convert hρp.mul (hvN.sub hφt) using 1; simp
  have hmM : HasDerivAt (fun ε ↦ P.ρ P.pMinus * (P.v1Minus - ε * φt)) (-(P.ρ P.pMinus * φt)) 0 := by
    convert (hasDerivAt_const 0 (P.ρ P.pMinus)).mul ((hasDerivAt_const 0 P.v1Minus).sub hφt) using 1
    ring
  have hfN : ∀ j : Fin 2, HasDerivAt
      (fun ε ↦ (P.FPlus 0 j + ε * u.F 0 j) - (P.FPlus 1 j + ε * u.F 1 j) * (ε * φx))
      (u.F 0 j - P.FPlus 1 j * φx) 0 := fun j ↦ by
    convert (hF 0 j).sub ((hF 1 j).mul hφx) using 1; simp
  have hmC : HasDerivAt
      (fun ε ↦ (P.ρ (P.pPlus + ε * u.p) *
          ((P.v1Plus + ε * u.v 0) - (ε * u.v 1) * (ε * φx) - ε * φt)) ^ 2 -
        P.ρ (P.pPlus + ε * u.p) ^ 2 *
          (((P.FPlus 0 0 + ε * u.F 0 0) - (P.FPlus 1 0 + ε * u.F 1 0) * (ε * φx)) ^ 2 +
            ((P.FPlus 0 1 + ε * u.F 0 1) - (P.FPlus 1 1 + ε * u.F 1 1) * (ε * φx)) ^ 2))
      (2 * (P.ρ P.pPlus * P.v1Plus) *
          (deriv P.ρ P.pPlus * u.p * P.v1Plus + P.ρ P.pPlus * (u.v 0 - φt)) -
        (2 * P.ρ P.pPlus * (deriv P.ρ P.pPlus * u.p) * (P.FPlus 0 0 ^ 2 + P.FPlus 0 1 ^ 2) +
          P.ρ P.pPlus ^ 2 * (2 * P.FPlus 0 0 * (u.F 0 0 - P.FPlus 1 0 * φx) +
            2 * P.FPlus 0 1 * (u.F 0 1 - P.FPlus 1 1 * φx)))) 0 := by
    convert (hmP.pow 2).sub ((hρp.pow 2).mul (((hfN 0).pow 2).add ((hfN 1).pow 2))) using 1
    simp
  have h1_rhs : HasDerivAt
      (fun ε ↦ (1 + (ε * φx) ^ 2) * (P.pPlus + ε * u.p - P.pMinus)) u.p 0 := by
    convert ((hasDerivAt_const 0 (1 : ℝ)).add (hφx.pow 2)).mul
      (hp.sub (hasDerivAt_const 0 P.pMinus)) using 1; simp
  have hvT : HasDerivAt (fun ε ↦ ((P.v1Plus + ε * u.v 0) * (ε * φx) + ε * u.v 1) -
      (P.v1Minus * (ε * φx))) (u.v 1 + (P.v1Plus - P.v1Minus) * φx) 0 := by
    convert ((hv0.mul hφx).add hv1).sub ((hasDerivAt_const 0 P.v1Minus).mul hφx) using 1
    simp; ring
  have hFtan : ∀ j : Fin 2, HasDerivAt
      (fun ε ↦ ((P.FPlus 0 j + ε * u.F 0 j) * (ε * φx) + (P.FPlus 1 j + ε * u.F 1 j)) -
        (P.FMinus 0 j * (ε * φx) + P.FMinus 1 j))
      (u.F 1 j + (P.FPlus 0 j - P.FMinus 0 j) * φx) 0 := fun j ↦ by
    convert (((hF 0 j).mul hφx).add (hF 1 j)).sub
      (((hasDerivAt_const 0 (P.FMinus 0 j)).mul hφx).add
        (hasDerivAt_const 0 (P.FMinus 1 j))) using 1; simp; ring
  have hrFN : ∀ j : Fin 2, HasDerivAt
      (fun ε ↦ P.ρ (P.pPlus + ε * u.p) *
          ((P.FPlus 0 j + ε * u.F 0 j) - (P.FPlus 1 j + ε * u.F 1 j) * (ε * φx)) -
        P.ρ P.pMinus * (P.FMinus 0 j - P.FMinus 1 j * (ε * φx)))
      (deriv P.ρ P.pPlus * u.p * P.FPlus 0 j + P.ρ P.pPlus * u.F 0 j -
        (P.ρ P.pPlus * P.FPlus 1 j - P.ρ P.pMinus * P.FMinus 1 j) * φx) 0 := fun j ↦ by
    have hR := (hasDerivAt_const 0 (P.ρ P.pMinus)).mul
      ((hasDerivAt_const 0 (P.FMinus 0 j)).sub ((hasDerivAt_const 0 (P.FMinus 1 j)).mul hφx))
    convert (hρp.mul (hfN j)).sub hR using 1; simp; ring
  have htot := (hmC.mul (hρinv.sub (hasDerivAt_const 0 (P.ρ P.pMinus)⁻¹))).add h1_rhs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rhFirstVar_apply, ((hmP.sub hmM).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, massFlux_apply, vNormal_apply,
          Matrix.vecHead, Matrix.vecTail])).deriv]
    ring
  · rw [rhFirstVar_apply, (htot.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, mFluxCoeff_apply, massFlux_apply, vNormal_apply,
          fNormal_apply, Matrix.vecHead, Matrix.vecTail])).deriv]
    simp
  · rw [rhFirstVar_apply, (hvT.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, vTangent_apply, Matrix.vecHead, Matrix.vecTail])).deriv]
  · rw [rhFirstVar_apply, ((hFtan 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, fTangent_apply])).deriv]
  · rw [rhFirstVar_apply, ((hFtan 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, fTangent_apply])).deriv]
  · rw [rhFirstVar_apply, ((hrFN 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, fNormal_apply])).deriv]
  · rw [rhFirstVar_apply, ((hrFN 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [u, φt, φx]
        simp [rhResidual_apply, fNormal_apply])).deriv]

/-- Equivalence between vanishing of the first variation of the Rankine-Hugoniot boundary
conditions `(7)` under scaling and the linearized boundary system `(20)–(23)`. -/
theorem linearizedBC_from_rh_and_scaling {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {δφ : ℝ × ℝ → ℝ} {t' x'₂ : ℝ}
    (hρ : ContDiff ℝ 2 P.ρ) (hHypPlus : IsHyperbolicState P.ρ P.statePlus)
    (hHypMinus : IsHyperbolicState P.ρ P.stateMinus)
    (hvPlus : 0 < P.v1Plus) (hl : 0 < l) (hRH : SatisfiesSteadyRH P) :
    (∀ i : Fin 7, rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) i = 0) ↔
      SatisfiesLinearizedBC (machPlus P) (densityRatio P) (fcalMat P)
        (scaledPerturbation P l δU)
        (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂ := by
  rcases (isHyperbolicState_iff P.ρ P.statePlus).mp hHypPlus with ⟨hρPpos, hdPpos⟩
  rcases (isHyperbolicState_iff P.ρ P.stateMinus).mp hHypMinus with ⟨hρMpos, _⟩
  simp only [RectilinearShockParams.statePlus_p, RectilinearShockParams.stateMinus_p]
    at hρPpos hρMpos hdPpos
  rcases (satisfiesSteadyRH_iff P).mp hRH with ⟨hmass, _, hF2, hF1⟩
  have hc₂pos : 0 < soundSpeedSq P.ρ P.pPlus := by rw [soundSpeedSq_apply]; exact inv_pos.mpr hdPpos
  set c₀ := Real.sqrt (soundSpeedSq P.ρ P.pPlus)
  have hc₀pos : 0 < c₀ := Real.sqrt_pos.mpr hc₂pos
  have hcsq : soundSpeedSq P.ρ P.pPlus = c₀ ^ 2 := (Real.sq_sqrt hc₂pos.le).symm
  have hdP_eq : deriv P.ρ P.pPlus = c₀⁻¹ ^ 2 := by
    rw [soundSpeedSq_apply] at hcsq; rw [← inv_inv (deriv P.ρ P.pPlus), hcsq, inv_pow]
  have hRpos : 0 < densityRatio P := by rw [densityRatio_apply]; exact div_pos hρPpos hρMpos
  have hMpos : 0 < machPlus P := by rw [machPlus_apply]; exact div_pos hvPlus hc₀pos
  have hρPne := hρPpos.ne'; have hρMne := hρMpos.ne'; have hvne := hvPlus.ne'
  have hc₀ne := hc₀pos.ne'; have hRne := hRpos.ne'; have hMne := hMpos.ne'
  have hvM_eq : P.v1Minus = densityRatio P * P.v1Plus := by
    rw [densityRatio_apply, hmass]; field_simp
  have hFM0_eq : ∀ j : Fin 2, P.FMinus 0 j = densityRatio P * P.FPlus 0 j := fun j ↦ by
    have := hF1 j; rw [densityRatio_apply]; field_simp; linarith
  have hFM1_eq : ∀ j : Fin 2, P.FMinus 1 j = P.FPlus 1 j := fun j ↦ (hF2 j).symm
  have hpt : (l • ![0, x'₂] : Fin 2 → ℝ) = ![0, l * x'₂] := by ext j; fin_cases j <;> simp
  let u' := scaledPerturbation P l δU t' ![0, x'₂]
  let φ't := phiDt (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂
  let φ'x := phiDx₂ (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' x'₂
  have hup : (δU (l / P.v1Plus * t') ![0, l * x'₂]).p = P.ρ P.pPlus * c₀ ^ 2 * u'.p := by
    simp only [u', scaledPerturbation_p, hpt, hcsq]; field_simp
  have huv0 : (δU (l / P.v1Plus * t') ![0, l * x'₂]).v 0 = P.v1Plus * u'.v 0 := by
    simp only [u', scaledPerturbation_v, Pi.smul_apply, smul_eq_mul, hpt]; field_simp
  have huv1 : (δU (l / P.v1Plus * t') ![0, l * x'₂]).v 1 = P.v1Plus * u'.v 1 := by
    simp only [u', scaledPerturbation_v, Pi.smul_apply, smul_eq_mul, hpt]; field_simp
  have huF : ∀ a b : Fin 2, (δU (l / P.v1Plus * t') ![0, l * x'₂]).F a b = c₀ * u'.F a b :=
    fun a b ↦ by
      simp only [u', scaledPerturbation_F, Matrix.smul_apply, smul_eq_mul, hpt]
      dsimp only [c₀]; field_simp
  have hφt : phiDt δφ (l / P.v1Plus * t') (l * x'₂) = P.v1Plus * φ't := by
    dsimp only [φ't]; rw [phiDt_scaledFrontPerturbation_eq hvne hl.ne']; field_simp
  have hφx : phiDx₂ δφ (l / P.v1Plus * t') (l * x'₂) = φ'x :=
    (phiDx₂_scaledFrontPerturbation_eq hl.ne' δφ t' x'₂).symm
  have hFP : ∀ a b : Fin 2, P.FPlus a b = c₀ * fcalMat P a b := fun a b ↦ by
    simp only [fcalMat_apply]; change P.FPlus a b = c₀ * (c₀⁻¹ * P.FPlus a b); field_simp
  rcases rhFirstVar_eval hρ hHypPlus δU δφ (l / P.v1Plus * t') (l * x'₂) with
    ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩
  set M := machPlus P; set R := densityRatio P; set ℱ := fcalMat P
  let E₀ := u'.p + u'.v 0 + (1 - R) / R * φ't
  let E₁ := 2 * (1 - R) * (M ^ 2 * (u'.p + u'.v 0 - φ't) - m1Sq ℱ * u'.p -
    (ℱ 0 0 * u'.F 0 0 + ℱ 0 1 * u'.F 0 1) + ell0 ℱ * φ'x) + betaSq M ℱ * u'.p
  let L₂ := u'.v 1 + (1 - R) * φ'x
  let L₃₀ := u'.F 0 0 + ℱ 0 0 * u'.p - ℱ 1 0 / R * u'.v 1
  let L₃₁ := u'.F 0 1 + ℱ 0 1 * u'.p - ℱ 1 1 / R * u'.v 1
  let L₄₀ := u'.F 1 0 - ℱ 0 0 * u'.v 1
  let L₄₁ := u'.F 1 1 - ℱ 0 1 * u'.v 1
  let L₁ := u'.v 0 + d0Param M ℱ * u'.p - ell0 ℱ / (M ^ 2 * R) * u'.v 1
  let L₂ₐ := a0Param M R ℱ * u'.p + (1 - R) * (φ't - ell0 ℱ / M ^ 2 * φ'x)
  have heq0 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 0 =
      (P.ρ P.pPlus * P.v1Plus) * E₀ := by
    rw [hr0, hup, huv0, hφt, hdP_eq]
    simp only [E₀, show R = P.ρ P.pPlus / P.ρ P.pMinus from densityRatio_apply P]
    field_simp; ring
  have heq1 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 1 = (P.ρ P.pPlus * c₀ ^ 2) * E₁ := by
    rw [hr1, hup, huv0, huF 0 0, huF 0 1, hφt, hφx, hFP 0 0, hFP 0 1, hFP 1 0, hFP 1 1, hdP_eq]
    simp only [E₁, show M = P.v1Plus / c₀ from machPlus_apply P,
      show R = P.ρ P.pPlus / P.ρ P.pMinus from densityRatio_apply P, betaSq_apply, mStarSq_apply,
      m1Sq_apply, ell0_apply]
    field_simp; ring
  have heq2 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 2 = P.v1Plus * L₂ := by
    rw [hr2, huv1, hφx, hvM_eq]; dsimp only [L₂, R]; ring
  have heq3 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 3 = c₀ * (L₄₀ + ℱ 0 0 * L₂) := by
    rw [hr3, huF 1 0, hφx, hFM0_eq 0, hFP 0 0]; dsimp only [L₄₀, L₂]; ring
  have heq4 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 4 = c₀ * (L₄₁ + ℱ 0 1 * L₂) := by
    rw [hr4, huF 1 1, hφx, hFM0_eq 1, hFP 0 1]; dsimp only [L₄₁, L₂]; ring
  have heq5 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 5 =
      (P.ρ P.pPlus * c₀) * (L₃₀ + (ℱ 1 0 / R) * L₂) := by
    rw [hr5, hup, huF 0 0, hφx, hdP_eq, hFM1_eq 0, hFP 0 0, hFP 1 0]
    simp only [L₃₀, L₂, show R = P.ρ P.pPlus / P.ρ P.pMinus from densityRatio_apply P]
    field_simp; ring
  have heq6 : rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 6 =
      (P.ρ P.pPlus * c₀) * (L₃₁ + (ℱ 1 1 / R) * L₂) := by
    rw [hr6, hup, huF 0 1, hφx, hdP_eq, hFM1_eq 1, hFP 0 1, hFP 1 1]
    simp only [L₃₁, L₂, show R = P.ρ P.pPlus / P.ρ P.pMinus from densityRatio_apply P]
    field_simp; ring
  have hidE₀ : E₀ = L₁ + L₂ₐ / R + ell0 ℱ / (M ^ 2 * R) * L₂ := by
    simp only [E₀, L₁, L₂ₐ, L₂, d0Param_apply, a0Param_apply, betaSq_apply, mStarSq_apply,
      m1Sq_apply]
    field_simp [hRne, hMne]; ring
  have hidE₁ : E₁ = 2 * M ^ 2 * L₁ - 2 * M ^ 2 * R * E₀ -
      2 * (1 - R) * (ℱ 0 0 * L₃₀ + ℱ 0 1 * L₃₁) + 2 * ell0 ℱ * L₂ := by
    simp only [E₁, E₀, L₁, L₃₀, L₃₁, L₂, d0Param_apply, betaSq_apply, mStarSq_apply, m1Sq_apply,
      ell0_apply]
    field_simp [hRne, hMne]; ring
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero,
    satisfiesLinearizedBC_iff]
  change (rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 0 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 1 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 2 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 3 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 4 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 5 = 0 ∧
    rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x'₂) 6 = 0 ∧ True) ↔
    L₁ = 0 ∧ (L₂ₐ = 0 ∧ L₂ = 0) ∧ (L₃₀ = 0 ∧ L₃₁ = 0) ∧ (L₄₀ = 0 ∧ L₄₁ = 0)
  rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6]
  simp only [mul_eq_zero, (mul_pos hρPpos hvPlus).ne', (mul_pos hρPpos (sq_pos_of_pos hc₀pos)).ne',
    hvne, hc₀ne, (mul_pos hρPpos hc₀pos).ne', false_or, and_true]
  constructor
  · rintro ⟨hE0, hE1, hL2, h3, h4, h5, h6⟩
    have hL40 : L₄₀ = 0 := by rw [hL2, mul_zero, add_zero] at h3; exact h3
    have hL41 : L₄₁ = 0 := by rw [hL2, mul_zero, add_zero] at h4; exact h4
    have hL30 : L₃₀ = 0 := by rw [hL2, mul_zero, add_zero] at h5; exact h5
    have hL31 : L₃₁ = 0 := by rw [hL2, mul_zero, add_zero] at h6; exact h6
    have hL1 : L₁ = 0 := by
      rw [hE0, hL30, hL31, hL2] at hidE₁
      have hm : 2 * M ^ 2 * L₁ = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (by positivity)
    have hL2a : L₂ₐ = 0 := by
      rw [hE0, hL1, hL2] at hidE₀
      have hm : L₂ₐ / R = 0 := by linarith
      exact (div_eq_zero_iff.mp hm).resolve_right hRne
    exact ⟨hL1, ⟨hL2a, hL2⟩, ⟨hL30, hL31⟩, ⟨hL40, hL41⟩⟩
  · rintro ⟨hL1, ⟨hL2a, hL2⟩, ⟨hL30, hL31⟩, ⟨hL40, hL41⟩⟩
    have hE0 : E₀ = 0 := by rw [hidE₀, hL1, hL2a, hL2]; ring
    have hE1 : E₁ = 0 := by rw [hidE₁, hL1, hE0, hL30, hL31, hL2]; ring
    refine ⟨hE0, hE1, hL2, ?_, ?_, ?_, ?_⟩ <;> simp [hL40, hL41, hL30, hL31, hL2]

/-! ### 4. Concrete Non-Vacuity Witnesses and Admissibility Corollary -/

/-- Non-constant characteristic-wave perturbation used for non-vacuity on `sampleShockParams`. -/
noncomputable def sampleWavePerturb (t : ℝ) (x : Fin 2 → ℝ) : ElastodynamicsState :=
  ⟨2 * (x 0 - (Real.sqrt 3 / 2) * t), ![0, 0],
    !![2 * (x 0 - (Real.sqrt 3 / 2) * t), 0; 0, 0]⟩

theorem sampleWavePerturb_def : sampleWavePerturb = fun t x ↦
    ⟨2 * (x 0 - (Real.sqrt 3 / 2) * t), ![0, 0],
      !![2 * (x 0 - (Real.sqrt 3 / 2) * t), 0; 0, 0]⟩ := by rfl

@[simp] theorem sampleWavePerturb_p (t x) :
    (sampleWavePerturb t x).p = 2 * (x 0 - (Real.sqrt 3 / 2) * t) := by rfl

@[simp] theorem sampleWavePerturb_v (t x) : (sampleWavePerturb t x).v = ![0, 0] := by rfl

@[simp] theorem sampleWavePerturb_F (t x) :
    (sampleWavePerturb t x).F = !![2 * (x 0 - (Real.sqrt 3 / 2) * t), 0; 0, 0] := by rfl

/-- Non-vacuity check: on `sampleShockParams` (`l = 1`), the non-constant characteristic wave
`sampleWavePerturb` satisfies both sides of `linearizedPDE_from_nonlinear_and_scaling`. -/
theorem linearizedPDE_sample_nonvacuous (t' : ℝ) (x' : Fin 2 → ℝ) :
    (∀ i : Fin 7, deriv (fun ε ↦ nonlinearPDEResidual sampleShockParams.ρ
      (fun τ y ↦ perturbState sampleShockParams.statePlus (sampleWavePerturb τ y) ε)
      (1 / sampleShockParams.v1Plus * t') ((1 : ℝ) • x') i) 0 = 0) ∧
    SatisfiesLinearizedPDE (machPlus sampleShockParams) (fcalMat sampleShockParams)
      (scaledPerturbation sampleShockParams 1 sampleWavePerturb) t' x' := by
  rcases (isAdmissibleRectilinearShock_iff _).mp isAdmissibleRectilinearShock_sample with
    ⟨hρ, hHyp, _, hvPlus, _⟩
  let q₀ : ℝ × (Fin 2 → ℝ) := (1 / sampleShockParams.v1Plus * t', (1 : ℝ) • x')
  let φ : ℝ × (Fin 2 → ℝ) → ℝ := fun q ↦ q.2 0 - (Real.sqrt 3 / 2) * q.1
  have hφ : Differentiable ℝ φ :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).differentiable.comp
      differentiable_snd).sub (differentiable_fst.const_mul (Real.sqrt 3 / 2))
  have hδU : DifferentiableAt ℝ
      (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (sampleWavePerturb q.1 q.2)) q₀ := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> simp only [toVec7_apply, sampleWavePerturb_p, sampleWavePerturb_v,
      sampleWavePerturb_F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    · exact (hφ q₀).const_mul 2
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (hφ q₀).const_mul 2
    all_goals exact differentiableAt_const _
  have hc1 : soundSpeedSq sampleShockParams.ρ sampleShockParams.pPlus = 1 := by
    simp [soundSpeedSq_apply, deriv_const_add_id]
  have hvne : Real.sqrt 3 ≠ 0 := by positivity
  have hsp : scaledPerturbation sampleShockParams 1 sampleWavePerturb =
      fun τ y ↦ ⟨y 0 - τ, ![0, 0], !![2 * (y 0 - τ), 0; 0, 0]⟩ := by
    funext τ y
    refine ElastodynamicsState.ext ?_ ?_ ?_
    · rw [scaledPerturbation_p, hc1]
      simp only [sampleWavePerturb_p, sampleShockParams_rho, sampleShockParams_pPlus,
        sampleShockParams_v1Plus, one_smul]
      field_simp; ring
    · simp only [scaledPerturbation_v, sampleWavePerturb_v]
      ext i; fin_cases i <;> simp
    · rw [scaledPerturbation_F, hc1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      field_simp
  have hlin : SatisfiesLinearizedPDE (machPlus sampleShockParams) (fcalMat sampleShockParams)
      (scaledPerturbation sampleShockParams 1 sampleWavePerturb) t' x' := by
    rw [hsp, satisfiesLinearizedPDE_iff]
    have hdt0 : stateDt (fun τ y ↦ ⟨y 0 - τ, ![0, 0], !![2 * (y 0 - τ), 0; 0, 0]⟩) t' x' 0 =
        -1 := by
      rw [stateDt_apply]; simp [toVec7_apply]
    have hdx0 : stateDx₁ (fun τ y ↦ ⟨y 0 - τ, ![0, 0], !![2 * (y 0 - τ), 0; 0, 0]⟩) t' x' 0 =
        1 := by
      rw [stateDx₁_apply]; simp [toVec7_apply]
    simp only [stateDt_apply, stateDx₁_apply, stateDx₂_apply, toVec7_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, deriv_const, fcalMat_apply, hc1, Real.sqrt_one,
      inv_one, one_mul, sampleShockParams_FPlus, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero] at hdt0 hdx0 ⊢
    simp [hdt0, hdx0]
  exact ⟨(linearizedPDE_from_nonlinear_and_scaling hρ hHyp hvPlus one_pos hδU).mpr hlin, hlin⟩

/-- Nonzero boundary perturbation witness used for non-vacuity on `sampleShockParams`. -/
noncomputable def sampleBCPerturb (_ : ℝ) (_ : Fin 2 → ℝ) : ElastodynamicsState :=
  ⟨0, ![0, Real.sqrt 3 / 2], !![0, 1 / 2; 1 / 2, 0]⟩

theorem sampleBCPerturb_def : sampleBCPerturb =
    fun _ _ ↦ ⟨0, ![0, Real.sqrt 3 / 2], !![0, 1 / 2; 1 / 2, 0]⟩ := by rfl

@[simp] theorem sampleBCPerturb_p (t x) : (sampleBCPerturb t x).p = 0 := by rfl

@[simp] theorem sampleBCPerturb_v (t x) :
    (sampleBCPerturb t x).v = ![0, Real.sqrt 3 / 2] := by rfl

@[simp] theorem sampleBCPerturb_F (t x) :
    (sampleBCPerturb t x).F = !![0, 1 / 2; 1 / 2, 0] := by rfl

/-- Non-vacuity check: on `sampleShockParams` (`l = 1`), `sampleBCPerturb` and linear front
perturbation `fun q ↦ q.2` satisfy both sides of `linearizedBC_from_rh_and_scaling`. -/
theorem linearizedBC_sample_nonvacuous (t' x'₂ : ℝ) :
    (∀ i : Fin 7, rhFirstVar sampleShockParams sampleBCPerturb (fun q ↦ q.2)
      (1 / sampleShockParams.v1Plus * t') (1 * x'₂) i = 0) ∧
    SatisfiesLinearizedBC (machPlus sampleShockParams) (densityRatio sampleShockParams)
      (fcalMat sampleShockParams) (scaledPerturbation sampleShockParams 1 sampleBCPerturb)
      (fun q ↦ scaledFrontPerturbation sampleShockParams 1 (fun r ↦ r.2) q.1 q.2) t' x'₂ := by
  rcases (isAdmissibleRectilinearShock_iff _).mp isAdmissibleRectilinearShock_sample with
    ⟨hρ, hHypP, hHypM, hvPlus, _, _, _, _, hRH, _⟩
  have hiff := linearizedBC_from_rh_and_scaling hρ hHypP hHypM hvPlus one_pos hRH
    (δU := sampleBCPerturb) (δφ := fun r ↦ r.2) (t' := t') (x'₂ := x'₂)
  have hlin : SatisfiesLinearizedBC (machPlus sampleShockParams) (densityRatio sampleShockParams)
      (fcalMat sampleShockParams) (scaledPerturbation sampleShockParams 1 sampleBCPerturb)
      (fun q ↦ scaledFrontPerturbation sampleShockParams 1 (fun r ↦ r.2) q.1 q.2) t' x'₂ := by
    have hc1 : soundSpeedSq sampleShockParams.ρ sampleShockParams.pPlus = 1 := by
      simp [soundSpeedSq_apply, deriv_const_add_id]
    have hvne : Real.sqrt 3 ≠ 0 := by positivity
    have hsp : scaledPerturbation sampleShockParams 1 sampleBCPerturb t' ![0, x'₂] =
        ⟨0, ![0, 1], !![0, 1 / 2; 1 / 2, 0]⟩ := by
      ext i j
      · simp
      · fin_cases i <;> simp [hvne]
      · rw [scaledPerturbation_F, hc1]; fin_cases i <;> fin_cases j <;> simp
    have hφ : (fun q : ℝ × ℝ ↦
        scaledFrontPerturbation sampleShockParams 1 (fun r ↦ r.2) q.1 q.2) =
        fun q : ℝ × ℝ ↦ q.2 := by
      ext q; simp [scaledFrontPerturbation_apply]
    rw [satisfiesLinearizedBC_iff, hsp, hφ]
    simp [phiDt_apply, phiDx₂_apply, fcalMat_apply, ell0_apply, deriv_const, deriv_id'']
    norm_num
  exact ⟨hiff.mpr hlin, hlin⟩

/-- Combined admissibility bridge: for any admissible rectilinear shock `P`, the first-variation
equations of `(8)` and `(7)` agree equivalently with `SatisfiesLinearizedPDE` and
`SatisfiesLinearizedBC`, and `betaSq (machPlus P) (fcalMat P) > 0` holds. -/
theorem linearizedSystem_of_admissibleRectilinearShock {P : RectilinearShockParams} {l : ℝ}
    {δU : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {δφ : ℝ × ℝ → ℝ} {t' : ℝ} {x' : Fin 2 → ℝ}
    (hAdm : IsAdmissibleRectilinearShock P) (hl : 0 < l)
    (hδU : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ toVec7 (δU q.1 q.2))
      (l / P.v1Plus * t', l • x')) :
    0 < betaSq (machPlus P) (fcalMat P) ∧
    ((∀ i : Fin 7, deriv (fun ε ↦ nonlinearPDEResidual P.ρ
        (fun τ y ↦ perturbState P.statePlus (δU τ y) ε)
        (l / P.v1Plus * t') (l • x') i) 0 = 0) ↔
      SatisfiesLinearizedPDE (machPlus P) (fcalMat P) (scaledPerturbation P l δU) t' x') ∧
    ((∀ i : Fin 7, rhFirstVar P δU δφ (l / P.v1Plus * t') (l * x' 1) i = 0) ↔
      SatisfiesLinearizedBC (machPlus P) (densityRatio P) (fcalMat P)
        (scaledPerturbation P l δU)
        (fun q ↦ scaledFrontPerturbation P l δφ q.1 q.2) t' (x' 1)) := by
  rcases (isAdmissibleRectilinearShock_iff P).mp hAdm with
    ⟨hρ, hHypP, hHypM, hvPlus, hvMinus, _, _, _, hRH, hLax⟩
  have hDimLax := satisfiesDimensionlessLax_of_rectilinearShock
    hHypP hHypM hvPlus hvMinus hRH hLax
  exact ⟨betaSq_pos_of_lax hDimLax,
    linearizedPDE_from_nonlinear_and_scaling hρ hHypP hvPlus hl hδU,
    linearizedBC_from_rh_and_scaling hρ hHypP hHypM hvPlus hl hRH⟩

end Papers.arxiv_2102_08916
