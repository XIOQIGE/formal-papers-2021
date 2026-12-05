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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constraint Preservation and Background Reductions for 2D Elastodynamics Shocks

Symmetric system equivalence `(4) <-> (5)`, Lax condition reduction `(12) + (13) => (14) ∧ (15)`,
dimensionless parameter positivity and identities, and Proposition 1.1 on preservation of
`div(ρ F_j) = 0` `(2), (10)` and `ρ det F = 1` `(3), (11)` across smooth shock solutions.

## Main declarations

* `satisfiesElastodynamicsPDE_iff_system9`, `satisfiesElastodynamicsPDE_system9_dtRho`,
  `satisfiesElastodynamicsPDE_system9_dtF`
* `betaSq_pos_of_lax`, `tildeMSq_pos_of_lax`, `satisfiesDimensionlessLax_of_rectilinearShock`
* `proposition_1_1_constraint_preservation`

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §§1–2).
-/

public section

namespace Papers.arxiv_2102_08916

open Matrix Set
open scoped Topology NNReal

/-! ### 1. Symmetric System Equivalence `(4) <-> (5)` -/

/-- Componentwise equivalence between the symmetric matrix PDE `A₀ ∂ₜU + A₁ ∂₁U + A₂ ∂₂U = 0`
and the seven explicit scalar evolution equations of the elastodynamics system. -/
theorem satisfiesElastodynamicsPDE_iff_system9 (ρ : ℝ → ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) :
    SatisfiesElastodynamicsPDE ρ U t x ↔
      let dt := stateDt U t x; let dx₁ := stateDx₁ U t x; let dx₂ := stateDx₂ U t x
      let p := (U t x).p; let v₁ := (U t x).v 0; let v₂ := (U t x).v 1; let F := (U t x).F
      let r := ρ p; let c₂ := soundSpeedSq ρ p
      (1 / (r * c₂) * (dt 0 + v₁ * dx₁ 0 + v₂ * dx₂ 0) + (dx₁ 1 + dx₂ 2) = 0) ∧
      (r * (dt 1 + v₁ * dx₁ 1 + v₂ * dx₂ 1) + dx₁ 0 -
        r * (F 0 0 * dx₁ 3 + F 1 0 * dx₂ 3 + F 0 1 * dx₁ 5 + F 1 1 * dx₂ 5) = 0) ∧
      (r * (dt 2 + v₁ * dx₁ 2 + v₂ * dx₂ 2) + dx₂ 0 -
        r * (F 0 0 * dx₁ 4 + F 1 0 * dx₂ 4 + F 0 1 * dx₁ 6 + F 1 1 * dx₂ 6) = 0) ∧
      (r * (dt 3 + v₁ * dx₁ 3 + v₂ * dx₂ 3 - (F 0 0 * dx₁ 1 + F 1 0 * dx₂ 1)) = 0) ∧
      (r * (dt 4 + v₁ * dx₁ 4 + v₂ * dx₂ 4 - (F 0 0 * dx₁ 2 + F 1 0 * dx₂ 2)) = 0) ∧
      (r * (dt 5 + v₁ * dx₁ 5 + v₂ * dx₂ 5 - (F 0 1 * dx₁ 1 + F 1 1 * dx₂ 1)) = 0) ∧
      (r * (dt 6 + v₁ * dx₁ 6 + v₂ * dx₂ 6 - (F 0 1 * dx₁ 2 + F 1 1 * dx₂ 2)) = 0) := by
  rw [satisfiesElastodynamicsPDE_iff, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Pi.add_apply, Pi.zero_apply, mulVec,
    dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A₀Mat_apply, A₁Mat_apply,
    A₂Mat_apply]
  norm_num [← mul_eq_zero]
  refine and_congr (iff_of_eq (congrArg (· = 0) (by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]; ring))) ?_
  repeat' refine and_congr (iff_of_eq (congrArg (· = 0) (by ring))) ?_
  exact iff_of_eq (congrArg (· = 0) (by ring))

/-- Under hyperbolicity `ρ(p) > 0` and `ρ'(p) > 0`, the first equation of the symmetric system
yields the continuity-form identity `ρ'(p) Dₜ p + ρ(p) (∂₁ v₁ + ∂₂ v₂) = 0`. -/
theorem satisfiesElastodynamicsPDE_system9_dtRho {ρ : ℝ → ℝ}
    {U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t : ℝ} {x : Fin 2 → ℝ}
    (hHyp : IsHyperbolicState ρ (U t x)) (hPDE : SatisfiesElastodynamicsPDE ρ U t x) :
    deriv ρ (U t x).p * (stateDt U t x 0 + (U t x).v 0 * stateDx₁ U t x 0 +
      (U t x).v 1 * stateDx₂ U t x 0) +
      ρ (U t x).p * (stateDx₁ U t x 1 + stateDx₂ U t x 2) = 0 := by
  have h0 := ((satisfiesElastodynamicsPDE_iff_system9 ρ U t x).mp hPDE).1
  rcases (isHyperbolicState_iff ρ (U t x)).mp hHyp with ⟨hρ_pos, hd_pos⟩
  have hρ := hρ_pos.ne'; have hd := hd_pos.ne'; simp only [soundSpeedSq_apply] at h0
  have hmul := congrArg (ρ (U t x).p * ·) h0; rw [mul_zero] at hmul; rw [← hmul]; field_simp

/-- Under hyperbolicity `ρ(p) > 0`, the last four equations of the symmetric system yield the
material transport identities `Dₜ Fᵢⱼ = F₁ⱼ ∂₁ vᵢ + F₂ⱼ ∂₂ vᵢ`. -/
theorem satisfiesElastodynamicsPDE_system9_dtF {ρ : ℝ → ℝ}
    {U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {t : ℝ} {x : Fin 2 → ℝ}
    (hHyp : IsHyperbolicState ρ (U t x)) (hPDE : SatisfiesElastodynamicsPDE ρ U t x) :
    let dt := stateDt U t x; let dx₁ := stateDx₁ U t x; let dx₂ := stateDx₂ U t x
    let v₁ := (U t x).v 0; let v₂ := (U t x).v 1; let F := (U t x).F
    (dt 3 + v₁ * dx₁ 3 + v₂ * dx₂ 3 = F 0 0 * dx₁ 1 + F 1 0 * dx₂ 1) ∧
    (dt 4 + v₁ * dx₁ 4 + v₂ * dx₂ 4 = F 0 0 * dx₁ 2 + F 1 0 * dx₂ 2) ∧
    (dt 5 + v₁ * dx₁ 5 + v₂ * dx₂ 5 = F 0 1 * dx₁ 1 + F 1 1 * dx₂ 1) ∧
    (dt 6 + v₁ * dx₁ 6 + v₂ * dx₂ 6 = F 0 1 * dx₁ 2 + F 1 1 * dx₂ 2) := by
  rcases (satisfiesElastodynamicsPDE_iff_system9 ρ U t x).mp hPDE with ⟨_, _, _, h3, h4, h5, h6⟩
  have hρ : ρ (U t x).p ≠ 0 := ((isHyperbolicState_iff ρ (U t x)).mp hHyp).1.ne'
  have s := fun {a b : ℝ} (h : ρ _ * (a - b) = 0) ↦
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hρ)
  exact ⟨s h3, s h4, s h5, s h6⟩

/-! ### 2. Lax Condition Reduction and Dimensionless Parameters -/

/-- Under the dimensionless Lax 1-shock conditions, the squared subsonic parameter `β²` is
strictly positive. -/
theorem betaSq_pos_of_lax {M M_minus : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hLax : SatisfiesDimensionlessLax M M_minus ℱ) : 0 < betaSq M ℱ := by
  rcases (satisfiesDimensionlessLax_iff M M_minus ℱ).mp hLax with ⟨h1, h2, _⟩
  have hlt := mul_self_lt_mul_self (le_trans (Real.sqrt_nonneg _) h1.le) h2
  rw [← sq, Real.mul_self_sqrt (by rw [mStarSq_apply, m1Sq_apply]; positivity)] at hlt
  rw [betaSq_apply]; linarith

/-- Under the dimensionless Lax 1-shock conditions, the squared elastic Mach number `M̃²` is
strictly positive. -/
theorem tildeMSq_pos_of_lax {M M_minus : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hLax : SatisfiesDimensionlessLax M M_minus ℱ) : 0 < tildeMSq M ℱ := by
  rcases (satisfiesDimensionlessLax_iff M M_minus ℱ).mp hLax with ⟨h1, _, _⟩
  have hlt := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
  rw [Real.mul_self_sqrt (by rw [m1Sq_apply]; positivity), ← sq] at hlt
  rw [tildeMSq_apply]; linarith

/-- Reduction of the dimensional Lax 1-shock conditions `(12)` and steady Rankine-Hugoniot
relations `(13)` to the dimensionless Lax inequalities `(14)` and `(15)`. -/
theorem satisfiesDimensionlessLax_of_rectilinearShock {P : RectilinearShockParams}
    (hHypPlus : IsHyperbolicState P.ρ P.statePlus)
    (hHypMinus : IsHyperbolicState P.ρ P.stateMinus)
    (hvPlus : 0 < P.v1Plus) (hvMinus : 0 < P.v1Minus) (hRH : SatisfiesSteadyRH P)
    (hLax : SatisfiesLaxOneShock P.ρ 0 0 P.statePlus P.stateMinus) :
    SatisfiesDimensionlessLax (machPlus P) (machMinus P) (fcalMat P) := by
  simp only [isHyperbolicState_iff, RectilinearShockParams.statePlus_p,
    RectilinearShockParams.stateMinus_p] at hHypPlus hHypMinus
  rcases hHypPlus with ⟨_, hdP⟩; rcases hHypMinus with ⟨hρM, hdM⟩
  have hcP_sq : 0 < soundSpeedSq P.ρ P.pPlus := soundSpeedSq_apply P.ρ P.pPlus ▸ inv_pos.mpr hdP
  have hcM_sq : 0 < soundSpeedSq P.ρ P.pMinus := soundSpeedSq_apply P.ρ P.pMinus ▸ inv_pos.mpr hdM
  set cP := Real.sqrt (soundSpeedSq P.ρ P.pPlus); set cM := Real.sqrt (soundSpeedSq P.ρ P.pMinus)
  have hcP : 0 < cP := Real.sqrt_pos.mpr hcP_sq; have hcM : 0 < cM := Real.sqrt_pos.mpr hcM_sq
  rcases (satisfiesLaxOneShock_iff P.ρ 0 0 P.statePlus P.stateMinus).mp hLax with
    ⟨hlaxM, hlaxP1, hlaxP2⟩
  simp only [RectilinearShockParams.statePlus_p, RectilinearShockParams.statePlus_v,
    RectilinearShockParams.statePlus_F, RectilinearShockParams.stateMinus_p,
    RectilinearShockParams.stateMinus_v, RectilinearShockParams.stateMinus_F, vNormal_apply,
    fNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one] at hlaxM hlaxP1 hlaxP2
  set S := P.FPlus 0 0 ^ 2 + P.FPlus 0 1 ^ 2; set d := P.v1Plus ^ 2 - S
  have hFsq_lt : S < P.v1Plus ^ 2 := by
    have hlt := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlaxP1
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at hlt
  have hdiff : 0 < d := sub_pos.mpr hFsq_lt
  have hm1_eq : m1Sq (fcalMat P) = S / cP ^ 2 := by
    rw [m1Sq_apply, fcalMat_apply, fcalMat_apply]
    change (cP⁻¹ * P.FPlus 0 0) ^ 2 + (cP⁻¹ * P.FPlus 0 1) ^ 2 = S / cP ^ 2
    dsimp only [S]; field_simp
  have hmStar_eq : mStarSq (fcalMat P) = (cP ^ 2 + S) / cP ^ 2 := by
    rw [mStarSq_apply, hm1_eq]; field_simp
  rw [satisfiesDimensionlessLax_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [machPlus_apply, hm1_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hcP.le]
    exact div_lt_div_of_pos_right hlaxP1 hcP
  · rw [machPlus_apply, hmStar_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hcP.le]
    change P.v1Plus / cP < Real.sqrt (cP ^ 2 + S) / cP
    exact div_lt_div_of_pos_right (by rwa [Real.sq_sqrt hcP_sq.le, ← add_assoc]) hcP
  · rcases (satisfiesSteadyRH_iff P).mp hRH with ⟨hmass, _, _, hF1⟩
    have hF_eq : ∀ j : Fin 2, P.FMinus 0 j = (P.v1Minus / P.v1Plus) * P.FPlus 0 j := fun j ↦ by
      have := hF1 j; rw [← hmass]; field_simp [hρM.ne']; linarith
    have hlaxM_sq : cM ^ 2 + P.FMinus 0 0 ^ 2 + P.FMinus 0 1 ^ 2 < P.v1Minus ^ 2 := by
      have hlt := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlaxM
      rw [Real.mul_self_sqrt (by positivity), ← sq] at hlt; linarith [Real.sq_sqrt hcM_sq.le]
    rw [hF_eq 0, hF_eq 1] at hlaxM_sq
    have hlaxM_alg : cM ^ 2 < (P.v1Minus / P.v1Plus) ^ 2 * d := by
      have : (P.v1Minus / P.v1Plus) ^ 2 * d = P.v1Minus ^ 2 -
          (((P.v1Minus / P.v1Plus) * P.FPlus 0 0) ^ 2 +
          ((P.v1Minus / P.v1Plus) * P.FPlus 0 1) ^ 2) := by
        dsimp only [d, S]; field_simp [hvPlus.ne']
      linarith
    have hsq_lt : P.v1Plus ^ 2 / d < (P.v1Minus / cM) ^ 2 := by
      rw [div_lt_iff₀ hdiff]
      calc P.v1Plus ^ 2 = (P.v1Plus ^ 2 / cM ^ 2) * cM ^ 2 := by field_simp [hcM.ne']
        _ < (P.v1Plus ^ 2 / cM ^ 2) * ((P.v1Minus / P.v1Plus) ^ 2 * d) :=
          mul_lt_mul_of_pos_left hlaxM_alg (by positivity)
        _ = (P.v1Minus / cM) ^ 2 * d := by field_simp [hvPlus.ne', hcM.ne']
    have hsqrt_lt : P.v1Plus / Real.sqrt d < machMinus P := by
      rw [← show (P.v1Plus / Real.sqrt d) ^ 2 = P.v1Plus ^ 2 / d by
        rw [div_pow, Real.sq_sqrt hdiff.le]] at hsq_lt
      exact machMinus_apply P ▸ lt_of_pow_lt_pow_left₀ 2 (div_nonneg hvMinus.le hcM.le) hsq_lt
    rwa [show machPlus P / Real.sqrt (machPlus P ^ 2 - m1Sq (fcalMat P)) =
        P.v1Plus / Real.sqrt d by
      rw [machPlus_apply, hm1_eq]
      change (P.v1Plus / cP) / Real.sqrt ((P.v1Plus / cP) ^ 2 - S / cP ^ 2) = _
      rw [show (P.v1Plus / cP) ^ 2 - S / cP ^ 2 = d / cP ^ 2 by dsimp only [d]; ring,
        Real.sqrt_div hdiff.le, Real.sqrt_sq hcP.le]; field_simp [hcP.ne']]

/-! ### 3. Directional Derivatives and Schwarz Mixed-Partial Infrastructure -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def dDir (v : E) (f : E → ℝ) (q : E) : ℝ := fderiv ℝ f q v
private def eT : ℝ × (Fin 2 → ℝ) := (1, 0)
private def e₁ : ℝ × (Fin 2 → ℝ) := (0, ![1, 0])
private def e₂ : ℝ × (Fin 2 → ℝ) := (0, ![0, 1])

private lemma decomp_vec (a b c : ℝ) : (a, ![b, c]) = a • eT + b • e₁ + c • e₂ := by
  ext i <;> [simp [eT, e₁, e₂]; fin_cases i <;> simp [eT, e₁, e₂]]

private lemma dDir_add {f g : E → ℝ} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (v : E) :
    dDir v (fun y ↦ f y + g y) q = dDir v f q + dDir v g q := congrArg (· v) (fderiv_add hf hg)

private lemma dDir_sub {f g : E → ℝ} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (v : E) :
    dDir v (fun y ↦ f y - g y) q = dDir v f q - dDir v g q := congrArg (· v) (fderiv_sub hf hg)

private lemma dDir_mul {f g : E → ℝ} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (v : E) :
    dDir v (fun y ↦ f y * g y) q = dDir v f q * g q + f q * dDir v g q := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ f y * g y) q = _ at h; rw [dDir, h]; simp [dDir]; ring

private lemma dDir_comp_real {ρ : ℝ → ℝ} {f : E → ℝ} {q : E} (hρ : DifferentiableAt ℝ ρ (f q))
    (hf : DifferentiableAt ℝ f q) (v : E) :
    dDir v (fun y ↦ ρ (f y)) q = deriv ρ (f q) * dDir v f q := by
  have h := (hρ.hasDerivAt.comp_hasFDerivAt q hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ ρ (f y)) q = _ at h; rw [dDir, h]; simp [dDir]

private lemma dDir_contDiffOn {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (v : E) : ContDiffOn ℝ 1 (dDir v f) W :=
  ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderivWithin hW.uniqueDiffOn le_rfl)).congr fun _ hq ↦ by
      simp [dDir, fderivWithin_of_isOpen hW hq]

private lemma dDir_continuousOn {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W)
    (v : E) : ContinuousOn (dDir v f) W :=
  ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl)).congr fun _ hq ↦ by
      simp [dDir, fderivWithin_of_isOpen hW hq]

private lemma dDir_comm {W : Set E} (hW : IsOpen W) {q : E} (hq : q ∈ W) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f W) (v w : E) : dDir v (dDir w f) q = dDir w (dDir v f) q := by
  have hfc := hf.contDiffAt (hW.mem_nhds hq)
  have hfd := (hfc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hvw : ∀ u z, dDir u (dDir z f) q = fderiv ℝ (fderiv ℝ f) q u z := fun u z ↦ by
    have h := ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp q hfd.hasFDerivAt).fderiv
    change fderiv ℝ (dDir z f) q = _ at h; rw [dDir, h]; rfl
  rw [hvw v w, hvw w v]; exact (hfc.isSymmSndFDerivAt (by simp)).eq v w

private lemma deriv_add_smul_eq_dDir {f : E → ℝ} {q v : E} {s₀ : ℝ}
    (hf : DifferentiableAt ℝ f q) : deriv (fun s ↦ f (q + (s - s₀) • v)) s₀ = dDir v f q :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq s₀
    (by simpa using ((hasDerivAt_id s₀).sub_const s₀).smul_const v |>.const_add q)
    (by simp)).deriv

end

private lemma deriv_t_eq_dDir {f : ℝ × (Fin 2 → ℝ) → ℝ} {t : ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, x)) : deriv (fun s ↦ f (s, x)) t = dDir eT f (t, x) := by
  rw [show (fun s ↦ f (s, x)) = fun s ↦ f ((t, x) + (s - t) • eT) by ext s; simp [eT]]
  exact deriv_add_smul_eq_dDir hf

private lemma deriv_x₁_eq_dDir {f : ℝ × (Fin 2 → ℝ) → ℝ} {t : ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, x)) :
    deriv (fun s ↦ f (t, ![s, x 1])) (x 0) = dDir e₁ f (t, x) := by
  rw [show (fun s ↦ f (t, ![s, x 1])) = fun s ↦ f ((t, x) + (s - x 0) • e₁) from funext fun s ↦
    congrArg f (Prod.ext (by simp [e₁]) (funext (Fin.forall_fin_two.mpr
      ⟨by change s = x 0 + (s - x 0) * 1; ring, by change x 1 = x 1 + (s - x 0) * 0; ring⟩)))]
  exact deriv_add_smul_eq_dDir hf

private lemma deriv_x₂_eq_dDir {f : ℝ × (Fin 2 → ℝ) → ℝ} {t : ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, x)) :
    deriv (fun s ↦ f (t, ![x 0, s])) (x 1) = dDir e₂ f (t, x) := by
  rw [show (fun s ↦ f (t, ![x 0, s])) = fun s ↦ f ((t, x) + (s - x 1) • e₂) from funext fun s ↦
    congrArg f (Prod.ext (by simp [e₂]) (funext (Fin.forall_fin_two.mpr
      ⟨by change x 0 = x 0 + (s - x 1) * 0; ring, by change s = x 1 + (s - x 1) * 1; ring⟩)))]
  exact deriv_add_smul_eq_dDir hf

private lemma phiDt_eq_dDir {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t y : ℝ) :
    phiDt φ t y = dDir (1, 0) φ (t, y) := by
  rw [phiDt_apply, show (fun s ↦ φ (s, y)) =
    fun s ↦ φ ((t, y) + (s - t) • ((1 : ℝ), (0 : ℝ))) by ext s; simp]
  exact deriv_add_smul_eq_dDir ((hφ.differentiable (by simp)) (t, y))

private lemma phiDx₂_eq_dDir {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t y : ℝ) :
    phiDx₂ φ t y = dDir (0, 1) φ (t, y) := by
  rw [phiDx₂_apply, show (fun s ↦ φ (t, s)) =
    fun s ↦ φ ((t, y) + (s - y) • ((0 : ℝ), (1 : ℝ))) by ext s; simp]
  exact deriv_add_smul_eq_dDir ((hφ.differentiable (by simp)) (t, y))

private lemma phiDt_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ phiDt φ z.1 z.2) :=
  contDiffOn_univ.mp ((dDir_contDiffOn isOpen_univ hφ.contDiffOn (1, 0)).congr
    fun z _ ↦ phiDt_eq_dDir hφ z.1 z.2)

private lemma phiDx₂_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ phiDx₂ φ z.1 z.2) :=
  contDiffOn_univ.mp ((dDir_contDiffOn isOpen_univ hφ.contDiffOn (0, 1)).congr
    fun z _ ↦ phiDx₂_eq_dDir hφ z.1 z.2)

private lemma hasDerivWithinAt_fin2 {f g : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} {s₀ : ℝ}
    (hf : HasDerivWithinAt f a S s₀) (hg : HasDerivWithinAt g b S s₀) :
    HasDerivWithinAt (fun s ↦ ![f s, g s]) ![a, b] S s₀ := by
  convert (hf.smul_const (![1, 0] : Fin 2 → ℝ)).add (hg.smul_const ![0, 1]) using 1
  · ext s i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma hasDerivAt_fin2 {f g : ℝ → ℝ} {a b s₀ : ℝ}
    (hf : HasDerivAt f a s₀) (hg : HasDerivAt g b s₀) :
    HasDerivAt (fun s ↦ ![f s, g s]) ![a, b] s₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_fin2 hf.hasDerivWithinAt hg.hasDerivWithinAt)

private lemma hasDerivAt_comp_path {f : ℝ × (Fin 2 → ℝ) → ℝ}
    {γ : ℝ → ℝ × (Fin 2 → ℝ)} {a b c s₀ : ℝ}
    (hf : DifferentiableAt ℝ f (γ s₀)) (hγ : HasDerivAt γ (a, ![b, c]) s₀) :
    HasDerivAt (fun s ↦ f (γ s))
      (a * dDir eT f (γ s₀) + b * dDir e₁ f (γ s₀) + c * dDir e₂ f (γ s₀)) s₀ := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt s₀ hγ
  rwa [show fderiv ℝ f (γ s₀) (a, ![b, c]) =
      a * dDir eT f (γ s₀) + b * dDir e₁ f (γ s₀) + c * dDir e₂ f (γ s₀) by
    rw [decomp_vec a b c, map_add, map_add, map_smul, map_smul, map_smul]
    simp [dDir, smul_eq_mul, add_assoc]] at hc

private lemma hasDerivAt_comp_shock_t {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {f : ℝ × (Fin 2 → ℝ) → ℝ} {τ y : ℝ} (hf : DifferentiableAt ℝ f (τ, ![φ (τ, y), y])) :
    HasDerivAt (fun s ↦ f (s, ![φ (s, y), y]))
      (dDir eT f (τ, ![φ (τ, y), y]) + phiDt φ τ y * dDir e₁ f (τ, ![φ (τ, y), y])) τ := by
  have hφt : HasDerivAt (fun s ↦ φ (s, y)) (phiDt φ τ y) τ := phiDt_apply φ τ y ▸
    ((hφ.differentiable (by simp) (τ, y)).comp τ
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const y))).hasDerivAt
  simpa using hasDerivAt_comp_path hf
    ((hasDerivAt_id τ).prodMk (hasDerivAt_fin2 hφt (hasDerivAt_const τ y)))

private lemma hasDerivAt_comp_shock_y {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {f : ℝ × (Fin 2 → ℝ) → ℝ} {τ y : ℝ} (hf : DifferentiableAt ℝ f (τ, ![φ (τ, y), y])) :
    HasDerivAt (fun z ↦ f (τ, ![φ (τ, z), z]))
      (phiDx₂ φ τ y * dDir e₁ f (τ, ![φ (τ, y), y]) + dDir e₂ f (τ, ![φ (τ, y), y])) y := by
  have hφy : HasDerivAt (fun z ↦ φ (τ, z)) (phiDx₂ φ τ y) y := phiDx₂_apply φ τ y ▸
    ((hφ.differentiable (by simp) (τ, y)).comp y
      ((differentiableAt_const τ).prodMk (differentiableAt_id (𝕜 := ℝ)))).hasDerivAt
  simpa using hasDerivAt_comp_path hf
    ((hasDerivAt_const y τ).prodMk (hasDerivAt_fin2 hφy (hasDerivAt_id y)))

private lemma hasDerivWithinAt_comp_curve {f : ℝ × (Fin 2 → ℝ) → ℝ}
    {x : ℝ → Fin 2 → ℝ} {a b : ℝ} {S : Set ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f (τ, x τ)) (hx : HasDerivWithinAt x ![a, b] S τ) :
    HasDerivWithinAt (fun s ↦ f (s, x s))
      (dDir eT f (τ, x τ) + a * dDir e₁ f (τ, x τ) + b * dDir e₂ f (τ, x τ)) S τ := by
  have hγ : HasDerivWithinAt (fun s ↦ (s, x s)) (1, ![a, b]) S τ :=
    (hasDerivWithinAt_id τ S).prodMk hx
  have hc := hf.hasFDerivAt.comp_hasDerivWithinAt τ hγ
  rwa [show fderiv ℝ f (τ, x τ) (1, ![a, b]) =
      dDir eT f (τ, x τ) + a * dDir e₁ f (τ, x τ) + b * dDir e₂ f (τ, x τ) by
    rw [decomp_vec 1 a b, map_add, map_add, map_smul, map_smul, map_smul]
    simp [dDir, smul_eq_mul, add_assoc]] at hc

private lemma hasDerivWithinAt_phi_comp {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {y₂ : ℝ → ℝ} {v₂ : ℝ} {S : Set ℝ} {τ : ℝ} (hy₂ : HasDerivWithinAt y₂ v₂ S τ) :
    HasDerivWithinAt (fun s ↦ φ (s, y₂ s))
      (phiDt φ τ (y₂ τ) + v₂ * phiDx₂ φ τ (y₂ τ)) S τ := by
  have hpair : HasDerivWithinAt (fun s ↦ (s, y₂ s)) (1, v₂) S τ :=
    (hasDerivWithinAt_id τ S).prodMk hy₂
  have hc := (hφ.differentiable (by simp) (τ, y₂ τ)).hasFDerivAt.comp_hasDerivWithinAt τ hpair
  rwa [show fderiv ℝ φ (τ, y₂ τ) (1, v₂) = phiDt φ τ (y₂ τ) + v₂ * phiDx₂ φ τ (y₂ τ) by
    rw [show ((1 : ℝ), v₂) = (1, 0) + v₂ • (0, 1) from Prod.ext (by simp) (by simp), map_add,
      map_smul, smul_eq_mul, ← dDir, ← dDir, ← phiDt_eq_dDir hφ, ← phiDx₂_eq_dDir hφ]] at hc

/-! ### 4. Boundary Closure, Eulerian Transport, and Rankine-Hugoniot Jumps -/

section
variable {ρ : ℝ → ℝ} {T side : ℝ} {φ : ℝ × ℝ → ℝ}
  {U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {W : Set (ℝ × (Fin 2 → ℝ))}

private noncomputable def comp7 (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (k : Fin 7)
    (q : ℝ × (Fin 2 → ℝ)) : ℝ := toVec7 (U q.1 q.2) k

private lemma comp7_eq_p (q) : comp7 U 0 q = (U q.1 q.2).p := by simp [comp7, toVec7_apply]
private lemma comp7_eq_v0 (q) : comp7 U 1 q = (U q.1 q.2).v 0 := by simp [comp7, toVec7_apply]
private lemma comp7_eq_v1 (q) : comp7 U 2 q = (U q.1 q.2).v 1 := by simp [comp7, toVec7_apply]
private lemma comp7_eq_F0 (j : Fin 2) (q) :
    comp7 U (if j = 0 then 3 else 5) q = (U q.1 q.2).F 0 j := by
  fin_cases j <;> simp [comp7, toVec7_apply]
private lemma comp7_eq_F1 (j : Fin 2) (q) :
    comp7 U (if j = 0 then 4 else 6) q = (U q.1 q.2).F 1 j := by
  fin_cases j <;> simp [comp7, toVec7_apply]
private lemma comp7_cd (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) (k : Fin 7) :
    ContDiffOn ℝ 2 (comp7 U k) W := (contDiffOn_pi.mp hU) k

private noncomputable def rF (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (q : ℝ × (Fin 2 → ℝ)) : ℝ := ρ (comp7 U 0 q)
private noncomputable def g₁ (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (j : Fin 2) (q : ℝ × (Fin 2 → ℝ)) : ℝ := rF ρ U q * comp7 U (if j = 0 then 3 else 5) q
private noncomputable def g₂ (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (j : Fin 2) (q : ℝ × (Fin 2 → ℝ)) : ℝ := rF ρ U q * comp7 U (if j = 0 then 4 else 6) q
private noncomputable def fluxH (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (j : Fin 2) (q : ℝ × (Fin 2 → ℝ)) : ℝ :=
  g₁ ρ U j q * comp7 U 2 q - comp7 U 1 q * g₂ ρ U j q
private noncomputable def divRF (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (j : Fin 2) (q : ℝ × (Fin 2 → ℝ)) : ℝ := dDir e₁ (g₁ ρ U j) q + dDir e₂ (g₂ ρ U j) q
private noncomputable def qDet (ρ : ℝ → ℝ) (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState)
    (q : ℝ × (Fin 2 → ℝ)) : ℝ :=
  rF ρ U q * (comp7 U 3 q * comp7 U 6 q - comp7 U 4 q * comp7 U 5 q) - 1

private lemma qDet_eq (q) : qDet ρ U q = rhoDetF ρ (U q.1 q.2) - 1 := by
  rw [qDet, rF, rhoDetF_apply, det_fin_two, comp7_eq_p]
  simp only [comp7, toVec7_apply, Matrix.cons_val]
  ring

private lemma rF_cd (hρ : ContDiff ℝ 2 ρ) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) :
    ContDiffOn ℝ 2 (rF ρ U) W := hρ.comp_contDiffOn (comp7_cd hU 0)
private lemma g₁_cd (hρ : ContDiff ℝ 2 ρ) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (j : Fin 2) : ContDiffOn ℝ 2 (g₁ ρ U j) W := (rF_cd hρ hU).mul (comp7_cd hU _)
private lemma g₂_cd (hρ : ContDiff ℝ 2 ρ) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (j : Fin 2) : ContDiffOn ℝ 2 (g₂ ρ U j) W := (rF_cd hρ hU).mul (comp7_cd hU _)
private lemma fluxH_cd (hρ : ContDiff ℝ 2 ρ) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (j : Fin 2) : ContDiffOn ℝ 2 (fluxH ρ U j) W :=
  ((g₁_cd hρ hU j).mul (comp7_cd hU 2)).sub ((comp7_cd hU 1).mul (g₂_cd hρ hU j))
private lemma divRF_cd (hW : IsOpen W) (hρ : ContDiff ℝ 2 ρ)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) (j : Fin 2) :
    ContDiffOn ℝ 1 (divRF ρ U j) W :=
  (dDir_contDiffOn hW (g₁_cd hρ hU j) e₁).add (dDir_contDiffOn hW (g₂_cd hρ hU j) e₂)
private lemma qDet_cd (hρ : ContDiff ℝ 2 ρ) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) :
    ContDiffOn ℝ 2 (qDet ρ U) W :=
  ((rF_cd hρ hU).mul (((comp7_cd hU 3).mul (comp7_cd hU 6)).sub
    ((comp7_cd hU 4).mul (comp7_cd hU 5)))).sub contDiffOn_const

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W₀ : Set E}

private lemma cd1_diff (hW : IsOpen W₀) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W₀) {q : E}
    (hq : q ∈ W₀) : DifferentiableAt ℝ f q :=
  (hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
private lemma cd2_diff (hW : IsOpen W₀) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f W₀) {q : E}
    (hq : q ∈ W₀) : DifferentiableAt ℝ f q := cd1_diff hW (hf.of_le (by norm_num)) hq
private lemma cd1_cont (hW : IsOpen W₀) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W₀) {q : E}
    (hq : q ∈ W₀) : ContinuousAt f q := (hf.contDiffAt (hW.mem_nhds hq)).continuousAt

end

private lemma stateDt_eq_dDir (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) {t : ℝ} {x : Fin 2 → ℝ}
    (hq : (t, x) ∈ W) (k : Fin 7) : stateDt U t x k = dDir eT (comp7 U k) (t, x) :=
  stateDt_apply U t x k ▸ deriv_t_eq_dDir (cd2_diff hW (comp7_cd hU k) hq)
private lemma stateDx₁_eq_dDir (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) {t : ℝ} {x : Fin 2 → ℝ}
    (hq : (t, x) ∈ W) (k : Fin 7) : stateDx₁ U t x k = dDir e₁ (comp7 U k) (t, x) :=
  stateDx₁_apply U t x k ▸ deriv_x₁_eq_dDir (cd2_diff hW (comp7_cd hU k) hq)
private lemma stateDx₂_eq_dDir (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) {t : ℝ} {x : Fin 2 → ℝ}
    (hq : (t, x) ∈ W) (k : Fin 7) : stateDx₂ U t x k = dDir e₂ (comp7 U k) (t, x) :=
  stateDx₂_apply U t x k ▸ deriv_x₂_eq_dDir (cd2_diff hW (comp7_cd hU k) hq)

private lemma divRhoF_eq_divRF (hW : IsOpen W) (hρ : ContDiff ℝ 2 ρ)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    {t : ℝ} {x : Fin 2 → ℝ} (hq : (t, x) ∈ W) :
    divRhoF1 ρ (U t) x = divRF ρ U 0 (t, x) ∧ divRhoF2 ρ (U t) x = divRF ρ U 1 (t, x) := by
  have key : ∀ (col : ElastodynamicsState → Fin 2 → ℝ) (j : Fin 2),
      (∀ u, col u 0 = u.F 0 j) → (∀ u, col u 1 = u.F 1 j) →
      planarDiv (fun y ↦ ρ (U t y).p • col (U t y)) x = divRF ρ U j (t, x) := fun col j h0 h1 ↦ by
    rw [planarDiv_apply, divRF,
      show (fun s ↦ (ρ (U t ![s, x 1]).p • col (U t ![s, x 1])) 0) =
          fun s ↦ g₁ ρ U j (t, ![s, x 1])
        from funext fun s ↦ by fin_cases j <;> simp [g₁, rF, comp7, toVec7_apply, h0],
      show (fun s ↦ (ρ (U t ![x 0, s]).p • col (U t ![x 0, s])) 1) =
          fun s ↦ g₂ ρ U j (t, ![x 0, s])
        from funext fun s ↦ by fin_cases j <;> simp [g₂, rF, comp7, toVec7_apply, h1],
      deriv_x₁_eq_dDir (cd2_diff hW (g₁_cd hρ hU j) hq),
      deriv_x₂_eq_dDir (cd2_diff hW (g₂_cd hρ hU j) hq)]
  exact ⟨divRhoF1_apply ρ (U t) x ▸ key col1 0 (fun u ↦ col1_apply u 0) (fun u ↦ col1_apply u 1),
    divRhoF2_apply ρ (U t) x ▸ key col2 1 (fun u ↦ col2_apply u 0) (fun u ↦ col2_apply u 1)⟩

private lemma tendsto_div_add_nat (c : ℝ) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n + k : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right Filter.atTop (k : ℝ) tendsto_natCast_atTop_atTop)

private lemma tendsto_Ioo_seq (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ tn : ℕ → ℝ, (∀ n, tn n ∈ Ioo 0 T) ∧ Filter.Tendsto tn Filter.atTop (𝓝 t) := by
  let d (n : ℕ) := (T / 2) / (n + 2 : ℝ)
  refine ⟨fun n ↦ if t ≤ T / 2 then t + d n else t - d n, fun n ↦ ?_, ?_⟩
  · have : 0 < d n := by positivity
    have : d n ≤ T / 2 / 2 := by dsimp [d]; gcongr; linarith
    split_ifs <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · split_ifs <;> [simpa using tendsto_const_nhds.add (tendsto_div_add_nat (T / 2) 2);
      simpa using tendsto_const_nhds.sub (tendsto_div_add_nat (T / 2) 2)]

private lemma eq_on_Icc_of_eq_on_Ioo (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (h0 : ∀ t ∈ Ioo 0 T, f t = 0) :
    ∀ t ∈ Icc 0 T, f t = 0 := fun t ht ↦ by
  obtain ⟨tn, htn_Ioo, htn_lim⟩ := tendsto_Ioo_seq hT ht
  exact tendsto_nhds_unique ((hf.continuousWithinAt ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨htn_lim, Filter.Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (htn_Ioo n)⟩))
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (h0 (tn n) (htn_Ioo n)).symm)

private lemma eq_zero_of_side_pos (hside : side ^ 2 = 1) {t : ℝ} {x : Fin 2 → ℝ}
    (hx : 0 ≤ side * (x 0 - φ (t, x 1))) {F : ℝ × (Fin 2 → ℝ) → ℝ} (hFc : ContinuousAt F (t, x))
    (hF0 : ∀ y, 0 < side * (y 0 - φ (t, y 1)) → F (t, y) = 0) : F (t, x) = 0 := by
  let xn : ℕ → Fin 2 → ℝ := fun n ↦ ![x 0 + side / (n + 1 : ℝ), x 1]
  have hlim : Filter.Tendsto (fun n ↦ (t, xn n)) Filter.atTop (𝓝 (t, x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ by
      fin_cases i
      · simpa [xn] using tendsto_const_nhds.add (tendsto_div_add_nat side 1)
      · simp [xn])
  refine tendsto_nhds_unique (hFc.tendsto.comp hlim) (tendsto_const_nhds.congr fun n ↦ ?_)
  refine (hF0 (xn n) ?_).symm
  have hsq : side * (xn n 0 - φ (t, xn n 1)) =
      side * (x 0 - φ (t, x 1)) + side ^ 2 / (n + 1 : ℝ) := by simp [xn]; ring
  rw [hsq, hside]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

private lemma pde_on_closed_side (hside : side ^ 2 = 1) (hρ : ContDiff ℝ 2 ρ) (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x := fun t ht x hx ↦ by
  have hq : (t, x) ∈ W := hsub ⟨ht, hx⟩
  let c := comp7 U; let dt k := dDir eT (c k); let dx₁ k := dDir e₁ (c k)
  let dx₂ k := dDir e₂ (c k); let rf := rF ρ U; let drf (q : ℝ × (Fin 2 → ℝ)) := deriv ρ (c 0 q)
  let D (k : Fin 7) (q : ℝ × (Fin 2 → ℝ)) := dt k q + c 1 q * dx₁ k q + c 2 q * dx₂ k q
  let e0 (q : ℝ × (Fin 2 → ℝ)) := 1 / (rf q * (drf q)⁻¹) * D 0 q + (dx₁ 1 q + dx₂ 2 q)
  let e1 (q : ℝ × (Fin 2 → ℝ)) := rf q * D 1 q + dx₁ 0 q -
    rf q * (c 3 q * dx₁ 3 q + c 4 q * dx₂ 3 q + c 5 q * dx₁ 5 q + c 6 q * dx₂ 5 q)
  let e2 (q : ℝ × (Fin 2 → ℝ)) := rf q * D 2 q + dx₂ 0 q -
    rf q * (c 3 q * dx₁ 4 q + c 4 q * dx₂ 4 q + c 5 q * dx₁ 6 q + c 6 q * dx₂ 6 q)
  let eF (k₀ k₁ k₂ j₁ j₂ : Fin 7) (q : ℝ × (Fin 2 → ℝ)) :=
    rf q * (D k₀ q - (c k₁ q * dx₁ j₁ q + c k₂ q * dx₂ j₂ q))
  have hsys_eq : ∀ q' ∈ W, SatisfiesElastodynamicsPDE ρ U q'.1 q'.2 ↔
      e0 q' = 0 ∧ e1 q' = 0 ∧ e2 q' = 0 ∧ eF 3 3 4 1 1 q' = 0 ∧ eF 4 3 4 2 2 q' = 0 ∧
      eF 5 5 6 1 1 q' = 0 ∧ eF 6 5 6 2 2 q' = 0 := fun q' hq' ↦ by
    rw [satisfiesElastodynamicsPDE_iff_system9]
    have hc3 : (U q'.1 q'.2).F 0 0 = c 3 q' := by simpa [c] using (comp7_eq_F0 0 q').symm
    have hc4 : (U q'.1 q'.2).F 1 0 = c 4 q' := by simpa [c] using (comp7_eq_F1 0 q').symm
    have hc5 : (U q'.1 q'.2).F 0 1 = c 5 q' := by simpa [c] using (comp7_eq_F0 1 q').symm
    have hc6 : (U q'.1 q'.2).F 1 1 = c 6 q' := by simpa [c] using (comp7_eq_F1 1 q').symm
    simp only [e0, e1, e2, eF, D, dt, dx₁, dx₂, c, rf, drf, rF, stateDt_eq_dDir hW hU hq',
      stateDx₁_eq_dDir hW hU hq', stateDx₂_eq_dDir hW hU hq', soundSpeedSq_apply,
      comp7_eq_p, comp7_eq_v0, comp7_eq_v1, hc3, hc4, hc5, hc6]
  have hcc := fun k ↦ (cd2_diff hW (comp7_cd hU k) hq).continuousAt
  have hcd := fun v k ↦ cd1_cont hW (dDir_contDiffOn hW (comp7_cd hU k) v) hq
  have hD := fun k ↦ (hcd eT k).add ((hcc 1).mul (hcd e₁ k)) |>.add ((hcc 2).mul (hcd e₂ k))
  have hcrf := hρ.continuous.continuousAt.comp (hcc 0)
  have hcdrf := (hρ.continuous_deriv (by simp)).continuousAt.comp (hcc 0)
  have hHyp_tx := (isHyperbolicState_iff ρ (U t x)).mp (hHyp t ht x hx)
  have hrf_ne : rf (t, x) ≠ 0 := by simpa [rf, rF, comp7_eq_p] using hHyp_tx.1.ne'
  have hdrf_ne : drf (t, x) ≠ 0 := by simpa [drf, c, comp7_eq_p] using hHyp_tx.2.ne'
  have hc12 := fun k v j₁ j₂ ↦ ((hcrf.mul (hD k)).add (hcd v 0)).sub (hcrf.mul
    (((hcc 3).mul (hcd e₁ j₁)).add ((hcc 4).mul (hcd e₂ j₁)) |>.add
      ((hcc 5).mul (hcd e₁ j₂)) |>.add ((hcc 6).mul (hcd e₂ j₂))))
  have hce := fun k₀ k₁ k₂ j₁ j₂ ↦
    hcrf.mul ((hD k₀).sub (((hcc k₁).mul (hcd e₁ j₁)).add ((hcc k₂).mul (hcd e₂ j₂))))
  have hpos := fun y hy ↦ (hsys_eq (t, y) (hsub ⟨ht, hy.le⟩)).mp (hPDE t ht y hy)
  exact (hsys_eq (t, x) hq).mpr
    ⟨eq_zero_of_side_pos hside hx (((continuousAt_const.div (hcrf.mul (hcdrf.inv₀ hdrf_ne))
        (mul_ne_zero hrf_ne (inv_ne_zero hdrf_ne))).mul (hD 0)).add
        ((hcd e₁ 1).add (hcd e₂ 2))) fun y hy ↦ (hpos y hy).1,
     eq_zero_of_side_pos hside hx (hc12 1 e₁ 3 5) fun y hy ↦ (hpos y hy).2.1,
     eq_zero_of_side_pos hside hx (hc12 2 e₂ 4 6) fun y hy ↦ (hpos y hy).2.2.1,
     eq_zero_of_side_pos hside hx (hce 3 3 4 1 1) fun y hy ↦ (hpos y hy).2.2.2.1,
     eq_zero_of_side_pos hside hx (hce 4 3 4 2 2) fun y hy ↦ (hpos y hy).2.2.2.2.1,
     eq_zero_of_side_pos hside hx (hce 5 5 6 1 1) fun y hy ↦ (hpos y hy).2.2.2.2.2.1,
     eq_zero_of_side_pos hside hx (hce 6 5 6 2 2) fun y hy ↦ (hpos y hy).2.2.2.2.2.2⟩

private lemma rF_transport_eq (hρ : ContDiff ℝ 2 ρ) (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) {t : ℝ} {x : Fin 2 → ℝ} (hq : (t, x) ∈ W)
    (hHyp : IsHyperbolicState ρ (U t x)) (hPDE : SatisfiesElastodynamicsPDE ρ U t x) :
    dDir eT (rF ρ U) (t, x) + comp7 U 1 (t, x) * dDir e₁ (rF ρ U) (t, x) +
      comp7 U 2 (t, x) * dDir e₂ (rF ρ U) (t, x) =
    -rF ρ U (t, x) * (dDir e₁ (comp7 U 1) (t, x) + dDir e₂ (comp7 U 2) (t, x)) := by
  have hdt := satisfiesElastodynamicsPDE_system9_dtRho hHyp hPDE
  simp only [stateDt_eq_dDir hW hU hq, stateDx₁_eq_dDir hW hU hq, stateDx₂_eq_dDir hW hU hq,
    ← comp7_eq_p (U := U) (t, x), ← comp7_eq_v0 (U := U) (t, x),
    ← comp7_eq_v1 (U := U) (t, x)] at hdt
  have hr_e : ∀ v, dDir v (rF ρ U) (t, x) =
      deriv ρ (comp7 U 0 (t, x)) * dDir v (comp7 U 0) (t, x) :=
    fun v ↦ dDir_comp_real (hρ.differentiable (by simp) _) (cd2_diff hW (comp7_cd hU 0) hq) v
  rw [hr_e eT, hr_e e₁, hr_e e₂]; change _ = -ρ (comp7 U 0 (t, x)) * _; linarith

private lemma eulerian_conservation_ids (hρ : ContDiff ℝ 2 ρ) (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W) {t : ℝ} {x : Fin 2 → ℝ} (hq : (t, x) ∈ W)
    (hHyp : IsHyperbolicState ρ (U t x)) (hPDE : SatisfiesElastodynamicsPDE ρ U t x) (j : Fin 2) :
    (dDir eT (g₁ ρ U j) (t, x) + dDir e₂ (fluxH ρ U j) (t, x) =
      -comp7 U 1 (t, x) * divRF ρ U j (t, x)) ∧
    (dDir eT (g₂ ρ U j) (t, x) - dDir e₁ (fluxH ρ U j) (t, x) =
      -comp7 U 2 (t, x) * divRF ρ U j (t, x)) := by
  have hd : ∀ k : Fin 7, DifferentiableAt ℝ (comp7 U k) (t, x) :=
    fun k ↦ cd2_diff hW (comp7_cd hU k) hq
  have hdr := cd2_diff hW (rF_cd hρ hU) hq
  have hdg1 := cd2_diff hW (g₁_cd hρ hU j) hq; have hdg2 := cd2_diff hW (g₂_cd hρ hU j) hq
  have hr_eq := rF_transport_eq hρ hW hU hq hHyp hPDE
  have hdtF := satisfiesElastodynamicsPDE_system9_dtF hHyp hPDE
  simp only [stateDt_eq_dDir hW hU hq, stateDx₁_eq_dDir hW hU hq, stateDx₂_eq_dDir hW hU hq,
    ← comp7_eq_v0 (U := U) (t, x), ← comp7_eq_v1 (U := U) (t, x)] at hdtF
  have hH_e : ∀ v, dDir v (fluxH ρ U j) (t, x) = (dDir v (g₁ ρ U j) (t, x) * comp7 U 2 (t, x) +
      g₁ ρ U j (t, x) * dDir v (comp7 U 2) (t, x)) - (dDir v (comp7 U 1) (t, x) *
      g₂ ρ U j (t, x) + comp7 U 1 (t, x) * dDir v (g₂ ρ U j) (t, x)) := fun v ↦ by
    change dDir v (fun q ↦ g₁ ρ U j q * comp7 U 2 q - comp7 U 1 q * g₂ ρ U j q) (t, x) = _
    rw [dDir_sub (f := fun q ↦ g₁ ρ U j q * comp7 U 2 q)
        (g := fun q ↦ comp7 U 1 q * g₂ ρ U j q) (hdg1.mul (hd 2)) ((hd 1).mul hdg2),
      dDir_mul hdg1 (hd 2), dDir_mul (hd 1) hdg2]
  let k0 : Fin 7 := if j = 0 then 3 else 5; let k1 : Fin 7 := if j = 0 then 4 else 6
  rcases hdtF with ⟨hf3, hf4, hf5, hf6⟩
  rw [← comp7_eq_F0 (U := U) 0 (t, x), ← comp7_eq_F1 (U := U) 0 (t, x)] at hf3 hf4
  rw [← comp7_eq_F0 (U := U) 1 (t, x), ← comp7_eq_F1 (U := U) 1 (t, x)] at hf5 hf6
  have hf_0 : dDir eT (comp7 U k0) (t, x) + comp7 U 1 (t, x) * dDir e₁ (comp7 U k0) (t, x) +
      comp7 U 2 (t, x) * dDir e₂ (comp7 U k0) (t, x) = comp7 U k0 (t, x) *
      dDir e₁ (comp7 U 1) (t, x) + comp7 U k1 (t, x) * dDir e₂ (comp7 U 1) (t, x) := by
    fin_cases j <;> [simpa [k0, k1] using hf3; simpa [k0, k1] using hf5]
  have hf_1 : dDir eT (comp7 U k1) (t, x) + comp7 U 1 (t, x) * dDir e₁ (comp7 U k1) (t, x) +
      comp7 U 2 (t, x) * dDir e₂ (comp7 U k1) (t, x) = comp7 U k0 (t, x) *
      dDir e₁ (comp7 U 2) (t, x) + comp7 U k1 (t, x) * dDir e₂ (comp7 U 2) (t, x) := by
    fin_cases j <;> [simpa [k0, k1] using hf4; simpa [k0, k1] using hf6]
  have hg1_e : ∀ v, dDir v (g₁ ρ U j) (t, x) =
      dDir v (rF ρ U) (t, x) * comp7 U k0 (t, x) +
      rF ρ U (t, x) * dDir v (comp7 U k0) (t, x) := fun v ↦ dDir_mul hdr (hd k0) v
  have hg2_e : ∀ v, dDir v (g₂ ρ U j) (t, x) =
      dDir v (rF ρ U) (t, x) * comp7 U k1 (t, x) +
      rF ρ U (t, x) * dDir v (comp7 U k1) (t, x) := fun v ↦ dDir_mul hdr (hd k1) v
  refine ⟨?_, ?_⟩
  · rw [hH_e e₂, divRF, hg1_e eT, hg1_e e₂, hg2_e e₂, hg1_e e₁]
    dsimp only [g₁, g₂]
    linear_combination comp7 U k0 (t, x) * hr_eq + rF ρ U (t, x) * hf_0
  · rw [hH_e e₁, divRF, hg2_e eT, hg2_e e₁, hg1_e e₁, hg2_e e₂]
    dsimp only [g₁, g₂]
    linear_combination comp7 U k1 (t, x) * hr_eq + rF ρ U (t, x) * hf_1

private lemma divRF_transport_eq (hT : 0 < T) (hside : side ^ 2 = 1) (hρ : ContDiff ℝ 2 ρ)
    (hφ : ContDiff ℝ 2 φ) (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x) (j : Fin 2) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) →
      dDir eT (divRF ρ U j) (t, x) + comp7 U 1 (t, x) * dDir e₁ (divRF ρ U j) (t, x) +
        comp7 U 2 (t, x) * dDir e₂ (divRF ρ U j) (t, x) =
      -(dDir e₁ (comp7 U 1) (t, x) + dDir e₂ (comp7 U 2) (t, x)) * divRF ρ U j (t, x) := by
  let W_int : Set (ℝ × (Fin 2 → ℝ)) :=
    W ∩ (Prod.fst ⁻¹' Ioo 0 T ∩ {q : ℝ × (Fin 2 → ℝ) | 0 < side * (q.2 0 - φ (q.1, q.2 1))})
  have hW_int : IsOpen W_int := hW.inter ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul ((continuous_apply 0).comp continuous_snd
      |>.sub (hφ.continuous.comp (continuous_fst.prodMk
        ((continuous_apply 1).comp continuous_snd)))))))
  have hint : ∀ q ∈ W_int, dDir eT (divRF ρ U j) q + comp7 U 1 q * dDir e₁ (divRF ρ U j) q +
      comp7 U 2 q * dDir e₂ (divRF ρ U j) q =
      -(dDir e₁ (comp7 U 1) q + dDir e₂ (comp7 U 2) q) * divRF ρ U j q := by
    rintro ⟨t', x'⟩ ⟨hq', ht', hx'⟩
    have heul := Filter.eventually_of_mem (hW_int.mem_nhds ⟨hq', ht', hx'⟩) fun q hq ↦
      eulerian_conservation_ids hρ hW hU hq.1
        (hHyp q.1 (Ioo_subset_Icc_self hq.2.1) q.2 hq.2.2.le)
        (hPDE q.1 (Ioo_subset_Icc_self hq.2.1) q.2 hq.2.2) j
    have hfd1 := congrArg (fun L : (ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ) ↦ L e₁)
      (Filter.EventuallyEq.fderiv_eq (heul.mono fun _ h ↦ h.1 :
        (fun q ↦ dDir eT (g₁ ρ U j) q + dDir e₂ (fluxH ρ U j) q) =ᶠ[𝓝 (t', x')]
        fun q ↦ -comp7 U 1 q * divRF ρ U j q))
    have hfd2 := congrArg (fun L : (ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ) ↦ L e₂)
      (Filter.EventuallyEq.fderiv_eq (heul.mono fun _ h ↦ h.2 :
        (fun q ↦ dDir eT (g₂ ρ U j) q - dDir e₁ (fluxH ρ U j) q) =ᶠ[𝓝 (t', x')]
        fun q ↦ -comp7 U 2 q * divRF ρ U j q))
    change dDir e₁ _ (t', x') = dDir e₁ _ (t', x') at hfd1
    change dDir e₂ _ (t', x') = dDir e₂ _ (t', x') at hfd2
    have hd_dd := fun {f : ℝ × (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f W) v ↦
      cd1_diff hW (dDir_contDiffOn hW hf v) hq'
    have hdw := cd1_diff hW (divRF_cd hW hρ hU j) hq'
    rw [dDir_add (hd_dd (g₁_cd hρ hU j) eT) (hd_dd (fluxH_cd hρ hU j) e₂),
      dDir_mul (f := fun q ↦ -comp7 U 1 q) (cd2_diff hW (comp7_cd hU 1) hq').neg hdw,
      show dDir e₁ (fun q ↦ -comp7 U 1 q) (t', x') = -dDir e₁ (comp7 U 1) (t', x') by simp [dDir]]
      at hfd1
    rw [dDir_sub (hd_dd (g₂_cd hρ hU j) eT) (hd_dd (fluxH_cd hρ hU j) e₁),
      dDir_mul (f := fun q ↦ -comp7 U 2 q) (cd2_diff hW (comp7_cd hU 2) hq').neg hdw,
      show dDir e₂ (fun q ↦ -comp7 U 2 q) (t', x') = -dDir e₂ (comp7 U 2) (t', x') by simp [dDir]]
      at hfd2
    have hdwT : dDir eT (divRF ρ U j) (t', x') =
        dDir eT (dDir e₁ (g₁ ρ U j)) (t', x') + dDir eT (dDir e₂ (g₂ ρ U j)) (t', x') :=
      dDir_add (hd_dd (g₁_cd hρ hU j) e₁) (hd_dd (g₂_cd hρ hU j) e₂) eT
    rw [hdwT, ← dDir_comm hW hq' (g₁_cd hρ hU j) e₁ eT,
      ← dDir_comm hW hq' (g₂_cd hρ hU j) e₂ eT]
    linear_combination hfd1 + hfd2 - dDir_comm hW hq' (fluxH_cd hρ hU j) e₁ e₂
  intro t ht x hx; have hq : (t, x) ∈ W := hsub ⟨ht, hx⟩
  let err q : ℝ := dDir eT (divRF ρ U j) q + comp7 U 1 q * dDir e₁ (divRF ρ U j) q +
    comp7 U 2 q * dDir e₂ (divRF ρ U j) q +
    (dDir e₁ (comp7 U 1) q + dDir e₂ (comp7 U 2) q) * divRF ρ U j q
  have herr_cont : ContinuousAt err (t, x) := by
    have hcW := divRF_cd hW hρ hU j
    have hdwv := fun v ↦ (dDir_continuousOn hW hcW v).continuousAt (hW.mem_nhds hq)
    have hvc := fun k ↦ (cd2_diff hW (comp7_cd hU k) hq).continuousAt
    have hdvc := fun v k ↦ cd1_cont hW (dDir_contDiffOn hW (comp7_cd hU k) v) hq
    exact (((hdwv eT).add ((hvc 1).mul (hdwv e₁))).add ((hvc 2).mul (hdwv e₂))).add
      (((hdvc e₁ 1).add (hdvc e₂ 2)).mul (cd1_cont hW hcW hq))
  obtain ⟨tn, htn_Ioo, htn_lim⟩ := tendsto_Ioo_seq hT ht
  let xn : ℕ → Fin 2 → ℝ :=
    fun n ↦ ![φ (tn n, x 1) + (x 0 - φ (t, x 1)) + side / (n + 2 : ℝ), x 1]
  have hqn_lim : Filter.Tendsto (fun n ↦ (tn n, xn n)) Filter.atTop (𝓝 (t, x)) :=
    htn_lim.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ by
      fin_cases i
      · have hφn := (hφ.continuous.continuousAt (x := (t, x 1))).tendsto.comp
          (htn_lim.prodMk_nhds tendsto_const_nhds)
        simpa [xn] using (hφn.add (tendsto_const_nhds (x := x 0 - φ (t, x 1)))).add
          (tendsto_div_add_nat side 2)
      · simp [xn])
  have hev : ∀ᶠ n in Filter.atTop, (tn n, xn n) ∈ W_int := by
    filter_upwards [hqn_lim (hW.mem_nhds hq)] with n hnW
    refine ⟨hnW, htn_Ioo n, ?_⟩
    have hsq : side * (xn n 0 - φ (tn n, xn n 1)) =
        side * (x 0 - φ (t, x 1)) + side ^ 2 / (n + 2 : ℝ) := by simp [xn]; ring
    change 0 < side * (xn n 0 - φ (tn n, xn n 1))
    rw [hsq, hside]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
  have herr0 : err (t, x) = 0 := tendsto_nhds_unique (herr_cont.tendsto.comp hqn_lim)
    (tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
      have := hint (tn n, xn n) hn; dsimp [err]; linarith))
  dsimp [err] at herr0; linarith

private lemma ode_zero_propagate {a b : ℝ} (hW : IsOpen W) (hle : a ≤ b)
    {x : ℝ → Fin 2 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt x (U τ (x τ)).v (Icc a b) τ)
    (hmem : ∀ τ ∈ Icc a b, (τ, x τ) ∈ W) {F : ℝ × (Fin 2 → ℝ) → ℝ} (hF_cd : ContDiffOn ℝ 1 F W)
    {α : ℝ → ℝ} (hα_cont : ContinuousOn α (Icc a b))
    (hPDE : ∀ τ ∈ Icc a b, dDir eT F (τ, x τ) + (U τ (x τ)).v 0 * dDir e₁ F (τ, x τ) +
      (U τ (x τ)).v 1 * dDir e₂ F (τ, x τ) = α τ * F (τ, x τ)) (ha : F (a, x a) = 0) :
    F (b, x b) = 0 := by
  have hf_cont := hF_cd.continuousOn.comp (continuousOn_id.prodMk hx_cont) hmem
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hα_cont
  have hf' : ∀ τ ∈ Ico a b, HasDerivWithinAt (fun s ↦ F (s, x s)) (α τ * F (τ, x τ)) (Ici τ) τ :=
    fun τ hτ ↦ by
    have hτ_cc := Ico_subset_Icc_self hτ
    have hx_pi : HasDerivWithinAt x ![(U τ (x τ)).v 0, (U τ (x τ)).v 1] (Icc a b) τ := by
      convert hx_deriv τ hτ_cc using 2; exact funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    have hc := hasDerivWithinAt_comp_curve (cd1_diff hW hF_cd (hmem τ hτ_cc)) hx_pi
    rw [hPDE τ hτ_cc] at hc
    exact (hc.mono fun s (hs : s ∈ Icc τ b) ↦ ⟨hτ.1.trans hs.1, hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hτ.2)
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf' ha
    (fun τ hτ ↦ by simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (hK τ (Ico_subset_Icc_self hτ)) (abs_nonneg _)) b ⟨hle, le_rfl⟩

private lemma qDet_transport_eq (hside : side ^ 2 = 1) (hρ : ContDiff ℝ 2 ρ) (hW : IsOpen W)
    (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : Fin 2 → ℝ} (hx : 0 ≤ side * (x 0 - φ (t, x 1))) :
    dDir eT (qDet ρ U) (t, x) + comp7 U 1 (t, x) * dDir e₁ (qDet ρ U) (t, x) +
      comp7 U 2 (t, x) * dDir e₂ (qDet ρ U) (t, x) = 0 := by
  have hq : (t, x) ∈ W := hsub ⟨ht, hx⟩
  have hPDE_tx := pde_on_closed_side hside hρ hW hU hsub hHyp hPDE t ht x hx
  have hd := fun k ↦ cd2_diff hW (comp7_cd hU k) hq
  have hdr := cd2_diff hW (rF_cd hρ hU) hq
  have hr_eq := rF_transport_eq hρ hW hU hq (hHyp t ht x hx) hPDE_tx
  have hdtF := satisfiesElastodynamicsPDE_system9_dtF (hHyp t ht x hx) hPDE_tx
  simp only [stateDt_eq_dDir hW hU hq, stateDx₁_eq_dDir hW hU hq, stateDx₂_eq_dDir hW hU hq,
    ← comp7_eq_v0 (U := U) (t, x), ← comp7_eq_v1 (U := U) (t, x)] at hdtF
  rcases hdtF with ⟨hf3, hf4, hf5, hf6⟩
  rw [← comp7_eq_F0 (U := U) 0 (t, x), ← comp7_eq_F1 (U := U) 0 (t, x)] at hf3 hf4
  rw [← comp7_eq_F0 (U := U) 1 (t, x), ← comp7_eq_F1 (U := U) 1 (t, x)] at hf5 hf6
  simp only [one_ne_zero, ↓reduceIte] at hf3 hf4 hf5 hf6
  have hq_e : ∀ v, dDir v (qDet ρ U) (t, x) = dDir v (rF ρ U) (t, x) * (comp7 U 3 (t, x) *
      comp7 U 6 (t, x) - comp7 U 4 (t, x) * comp7 U 5 (t, x)) + rF ρ U (t, x) *
      ((dDir v (comp7 U 3) (t, x) * comp7 U 6 (t, x) +
        comp7 U 3 (t, x) * dDir v (comp7 U 6) (t, x))
      - (dDir v (comp7 U 4) (t, x) * comp7 U 5 (t, x) + comp7 U 4 (t, x) *
      dDir v (comp7 U 5) (t, x))) := fun v ↦ by
    have hdet_d : DifferentiableAt ℝ
        (fun q ↦ comp7 U 3 q * comp7 U 6 q - comp7 U 4 q * comp7 U 5 q) (t, x) :=
      ((hd 3).mul (hd 6)).sub ((hd 4).mul (hd 5))
    change dDir v (fun q ↦ rF ρ U q *
      (comp7 U 3 q * comp7 U 6 q - comp7 U 4 q * comp7 U 5 q) - 1) (t, x) = _
    rw [dDir_sub (f := fun q ↦ rF ρ U q * (comp7 U 3 q * comp7 U 6 q -
        comp7 U 4 q * comp7 U 5 q)) (g := fun _ ↦ 1) (hdr.mul hdet_d) (differentiableAt_const 1),
      dDir_mul hdr hdet_d, dDir_sub (f := fun q ↦ comp7 U 3 q * comp7 U 6 q)
        (g := fun q ↦ comp7 U 4 q * comp7 U 5 q) ((hd 3).mul (hd 6)) ((hd 4).mul (hd 5)),
      dDir_mul (hd 3) (hd 6), dDir_mul (hd 4) (hd 5)]; simp [dDir]
  rw [hq_e eT, hq_e e₁, hq_e e₂]
  linear_combination (comp7 U 3 (t, x) * comp7 U 6 (t, x) -
      comp7 U 4 (t, x) * comp7 U 5 (t, x)) * hr_eq +
    (rF ρ U (t, x) * comp7 U 6 (t, x)) * hf3 - (rF ρ U (t, x) * comp7 U 5 (t, x)) * hf4 -
    (rF ρ U (t, x) * comp7 U 4 (t, x)) * hf5 + (rF ρ U (t, x) * comp7 U 3 (t, x)) * hf6

private lemma shock_divRF_identity (hside : side ^ 2 = 1) (hρ : ContDiff ℝ 2 ρ)
    (hφ : ContDiff ℝ 2 φ) (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x) (j : Fin 2) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (y : ℝ) :
    deriv (fun s ↦ g₁ ρ U j (s, ![φ (s, y), y]) - phiDx₂ φ s y * g₂ ρ U j (s, ![φ (s, y), y])) τ +
      deriv (fun z ↦ fluxH ρ U j (τ, ![φ (τ, z), z]) +
        phiDt φ τ z * g₂ ρ U j (τ, ![φ (τ, z), z])) y =
    -(vNormal (phiDx₂ φ τ y) (U τ ![φ (τ, y), y]).v - phiDt φ τ y) *
      divRF ρ U j (τ, ![φ (τ, y), y]) := by
  let γ : ℝ × ℝ → ℝ × (Fin 2 → ℝ) := fun z ↦ (z.1, ![φ z, z.2])
  have hmem : γ (τ, y) ∈ W := hsub ⟨hτ, by simp [γ]⟩
  have hdg1 := cd2_diff hW (g₁_cd hρ hU j) hmem; have hdg2 := cd2_diff hW (g₂_cd hρ hU j) hmem
  have hdH := cd2_diff hW (fluxH_cd hρ hU j) hmem
  have hφ_x2_diff : DifferentiableAt ℝ (fun s ↦ phiDx₂ φ s y) τ :=
    (((phiDx₂_contDiff hφ).differentiable (by simp)).comp
      ((differentiable_id (𝕜 := ℝ)).prodMk (differentiable_const y))) τ
  have hφ_t_diff : DifferentiableAt ℝ (fun z ↦ phiDt φ τ z) y :=
    (((phiDt_contDiff hφ).differentiable (by simp)).comp
      ((differentiable_const τ).prodMk (differentiable_id (𝕜 := ℝ)))) y
  have hA : HasDerivAt (fun s ↦ g₁ ρ U j (s, ![φ (s, y), y]) -
      phiDx₂ φ s y * g₂ ρ U j (s, ![φ (s, y), y]))
      ((dDir eT (g₁ ρ U j) (γ (τ, y)) + phiDt φ τ y * dDir e₁ (g₁ ρ U j) (γ (τ, y))) -
        (deriv (fun s ↦ phiDx₂ φ s y) τ * g₂ ρ U j (γ (τ, y)) + phiDx₂ φ τ y *
          (dDir eT (g₂ ρ U j) (γ (τ, y)) + phiDt φ τ y * dDir e₁ (g₂ ρ U j) (γ (τ, y))))) τ :=
    (hasDerivAt_comp_shock_t hφ hdg1).sub
      (hφ_x2_diff.hasDerivAt.mul (hasDerivAt_comp_shock_t hφ hdg2))
  have hB : HasDerivAt (fun z ↦ fluxH ρ U j (τ, ![φ (τ, z), z]) +
      phiDt φ τ z * g₂ ρ U j (τ, ![φ (τ, z), z]))
      ((phiDx₂ φ τ y * dDir e₁ (fluxH ρ U j) (γ (τ, y)) + dDir e₂ (fluxH ρ U j) (γ (τ, y))) +
        (deriv (fun z ↦ phiDt φ τ z) y * g₂ ρ U j (γ (τ, y)) + phiDt φ τ y *
          (phiDx₂ φ τ y * dDir e₁ (g₂ ρ U j) (γ (τ, y)) + dDir e₂ (g₂ ρ U j) (γ (τ, y))))) y :=
    (hasDerivAt_comp_shock_y hφ hdH).add
      (hφ_t_diff.hasDerivAt.mul (hasDerivAt_comp_shock_y hφ hdg2))
  have hcomm_φ : deriv (fun s ↦ phiDx₂ φ s y) τ = deriv (fun z ↦ phiDt φ τ z) y := by
    have h1 : (fun s ↦ phiDx₂ φ s y) = fun s ↦ dDir (0, 1) φ ((τ, y) + (s - τ) • (1, 0)) := by
      ext s; rw [phiDx₂_eq_dDir hφ]; congr 1; ext <;> simp
    have h2 : (fun z ↦ phiDt φ τ z) = fun z ↦ dDir (1, 0) φ ((τ, y) + (z - y) • (0, 1)) := by
      ext z; rw [phiDt_eq_dDir hφ]; congr 1; ext <;> simp
    rw [h1, h2, deriv_add_smul_eq_dDir (cd1_diff isOpen_univ (dDir_contDiffOn isOpen_univ
      hφ.contDiffOn _) (mem_univ _)), deriv_add_smul_eq_dDir (cd1_diff isOpen_univ
      (dDir_contDiffOn isOpen_univ hφ.contDiffOn _) (mem_univ _))]
    exact dDir_comm isOpen_univ (mem_univ (τ, y)) hφ.contDiffOn (1, 0) (0, 1)
  have heul := eulerian_conservation_ids hρ hW hU hmem (hHyp τ hτ _ (by simp))
    (pde_on_closed_side hside hρ hW hU hsub hHyp hPDE τ hτ _ (by simp)) j
  rw [hA.deriv, hB.deriv, hcomm_φ, vNormal_apply, ← comp7_eq_v0 (U := U) (γ (τ, y)),
    ← comp7_eq_v1 (U := U) (γ (τ, y))]
  dsimp only [γ, divRF] at heul ⊢; linear_combination heul.1 - phiDx₂ φ τ y * heul.2

private lemma divRF_boundary_jump {UPlus UMinus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState}
    {WPlus WMinus : Set (ℝ × (Fin 2 → ℝ))} (hT : 0 < T) (hρ : ContDiff ℝ 2 ρ)
    (hφ : ContDiff ℝ 2 φ) (hWP : IsOpen WPlus) (hWM : IsOpen WMinus)
    (hUP : ContDiffOn ℝ 2 (fun q ↦ toVec7 (UPlus q.1 q.2)) WPlus)
    (hUM : ContDiffOn ℝ 2 (fun q ↦ toVec7 (UMinus q.1 q.2)) WMinus)
    (hsubP : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ q.2 0 - φ (q.1, q.2 1)} ⊆ WPlus)
    (hsubM : {q | q.1 ∈ Icc 0 T ∧ q.2 0 - φ (q.1, q.2 1) ≤ 0} ⊆ WMinus)
    (hHypP : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x 0 - φ (t, x 1) → IsHyperbolicState ρ (UPlus t x))
    (hHypM : ∀ t ∈ Icc 0 T, ∀ x, x 0 - φ (t, x 1) ≤ 0 → IsHyperbolicState ρ (UMinus t x))
    (hPDEP : ∀ t ∈ Icc 0 T, ∀ x, 0 < x 0 - φ (t, x 1) → SatisfiesElastodynamicsPDE ρ UPlus t x)
    (hPDEM : ∀ t ∈ Icc 0 T, ∀ x, x 0 - φ (t, x 1) < 0 → SatisfiesElastodynamicsPDE ρ UMinus t x)
    (hBC : ∀ t ∈ Icc 0 T, ∀ y, SatisfiesRankineHugoniotBC ρ (phiDt φ t y) (phiDx₂ φ t y)
      (UPlus t ![φ (t, y), y]) (UMinus t ![φ (t, y), y])) (j : Fin 2) :
    ∀ t ∈ Icc 0 T, ∀ y,
      (vNormal (phiDx₂ φ t y) (UPlus t ![φ (t, y), y]).v - phiDt φ t y) *
        divRF ρ UPlus j (t, ![φ (t, y), y]) =
      (vNormal (phiDx₂ φ t y) (UMinus t ![φ (t, y), y]).v - phiDt φ t y) *
        divRF ρ UMinus j (t, ![φ (t, y), y]) := by
  have hsubP' : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ (1 : ℝ) * (q.2 0 - φ (q.1, q.2 1))} ⊆ WPlus := by
    simpa using hsubP
  have hsubM' : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ (-1 : ℝ) * (q.2 0 - φ (q.1, q.2 1))} ⊆ WMinus := by
    simpa [neg_mul, one_mul, sub_nonneg] using hsubM
  let AP U t y := g₁ ρ U j (t, ![φ (t, y), y]) - phiDx₂ φ t y * g₂ ρ U j (t, ![φ (t, y), y])
  let BP U t y := fluxH ρ U j (t, ![φ (t, y), y]) + phiDt φ t y * g₂ ρ U j (t, ![φ (t, y), y])
  have hA_eq : ∀ t ∈ Icc 0 T, ∀ y, AP UPlus t y = AP UMinus t y := fun t ht y ↦ by
    have hfn := (satisfiesRankineHugoniotBC_iff _ _ _ _ _).mp (hBC t ht y) |>.2.2.2.2 j
    have id_fn : ∀ U, AP U t y =
        ρ (U t ![φ (t, y), y]).p * fNormal (phiDx₂ φ t y) (U t ![φ (t, y), y]).F j := fun U ↦ by
      fin_cases j <;> simp [AP, g₁, g₂, rF, comp7, toVec7_apply, fNormal_apply] <;> ring
    rw [id_fn, id_fn, hfn]
  have hB_eq : ∀ t ∈ Icc 0 T, ∀ y, BP UPlus t y = BP UMinus t y := fun t ht y ↦ by
    rcases (satisfiesRankineHugoniotBC_iff _ _ _ _ _).mp (hBC t ht y) with ⟨hm, _, hvt, hft, hfn⟩
    have id_B : ∀ U, (1 + phiDx₂ φ t y ^ 2) * BP U t y =
        (ρ (U t ![φ (t, y), y]).p * fNormal (phiDx₂ φ t y) (U t ![φ (t, y), y]).F j) *
          vTangent (phiDx₂ φ t y) (U t ![φ (t, y), y]).v -
        massFlux ρ (phiDt φ t y) (phiDx₂ φ t y) (U t ![φ (t, y), y]) *
          fTangent (phiDx₂ φ t y) (U t ![φ (t, y), y]).F j - phiDx₂ φ t y * phiDt φ t y *
          (ρ (U t ![φ (t, y), y]).p * fNormal (phiDx₂ φ t y) (U t ![φ (t, y), y]).F j) :=
      fun U ↦ by fin_cases j <;> simp [BP, fluxH, g₁, g₂, rF, comp7, toVec7_apply,
        fNormal_apply, fTangent_apply, vNormal_apply, vTangent_apply, massFlux_apply] <;> ring
    exact mul_left_cancel₀ (by positivity : (0 : ℝ) < 1 + phiDx₂ φ t y ^ 2).ne'
      (by rw [id_B, id_B, hfn j, hvt, hm, hft j])
  intro t ht y
  have h_Ioo : ∀ s ∈ Ioo 0 T,
      (vNormal (phiDx₂ φ s y) (UPlus s ![φ (s, y), y]).v - phiDt φ s y) *
        divRF ρ UPlus j (s, ![φ (s, y), y]) -
      (vNormal (phiDx₂ φ s y) (UMinus s ![φ (s, y), y]).v - phiDt φ s y) *
        divRF ρ UMinus j (s, ![φ (s, y), y]) = 0 := fun s hs ↦ by
    have hdA : deriv (fun τ ↦ AP UPlus τ y) s = deriv (fun τ ↦ AP UMinus τ y) s :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
        fun τ hτ ↦ hA_eq τ (Ioo_subset_Icc_self hτ) y)
    have hdB : deriv (fun z ↦ BP UPlus s z) y = deriv (fun z ↦ BP UMinus s z) y :=
      congrArg (fun f ↦ deriv f y) (funext fun z ↦ hB_eq s (Ioo_subset_Icc_self hs) z)
    have idP := shock_divRF_identity (one_pow 2) hρ hφ hWP hUP hsubP' (by simpa using hHypP)
      (by simpa using hPDEP) j (Ioo_subset_Icc_self hs) y
    have idM := shock_divRF_identity neg_one_sq hρ hφ hWM hUM hsubM' (by simpa using hHypM)
      (by simpa using hPDEM) j (Ioo_subset_Icc_self hs) y
    change deriv (fun τ ↦ AP UPlus τ y) s + deriv (fun z ↦ BP UPlus s z) y = _ at idP
    change deriv (fun τ ↦ AP UMinus τ y) s + deriv (fun z ↦ BP UMinus s z) y = _ at idM
    linarith
  have hc_side : ∀ (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (W : Set (ℝ × (Fin 2 → ℝ))),
      IsOpen W → ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W →
      (∀ s ∈ Icc 0 T, (s, ![φ (s, y), y]) ∈ W) → ContinuousOn (fun s ↦
        (vNormal (phiDx₂ φ s y) (U s ![φ (s, y), y]).v - phiDt φ s y) *
          divRF ρ U j (s, ![φ (s, y), y])) (Icc 0 T) := fun U W hW hU hmem ↦ by
    have hγ : Continuous (fun s ↦ (s, ![φ (s, y), y])) := continuous_id.prodMk (continuous_pi
      fun i ↦ by fin_cases i <;>
        [exact hφ.continuous.comp (continuous_id.prodMk continuous_const);
         exact continuous_const])
    have hv0 : ContinuousOn (fun s ↦ (U s ![φ (s, y), y]).v 0) (Icc 0 T) := by
      simp_rw [← comp7_eq_v0 (U := U) (_, _)]
      exact (comp7_cd hU 1).continuousOn.comp hγ.continuousOn hmem
    have hv1 : ContinuousOn (fun s ↦ (U s ![φ (s, y), y]).v 1) (Icc 0 T) := by
      simp_rw [← comp7_eq_v1 (U := U) (_, _)]
      exact (comp7_cd hU 2).continuousOn.comp hγ.continuousOn hmem
    simp_rw [vNormal_apply]
    exact (((hv0.sub (hv1.mul ((phiDx₂_contDiff hφ).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)).sub
      ((phiDt_contDiff hφ).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).mul
      ((divRF_cd hW hρ hU j).continuousOn.comp hγ.continuousOn hmem))
  exact sub_eq_zero.mp (eq_on_Icc_of_eq_on_Ioo hT
    ((hc_side UPlus WPlus hWP hUP fun s hs ↦ hsubP ⟨hs, by simp⟩).sub
      (hc_side UMinus WMinus hWM hUM fun s hs ↦ hsubM ⟨hs, by simp⟩)) h_Ioo t ht)

private lemma qDet_boundary_eq {UPlus UMinus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState}
    (hBC : ∀ t ∈ Icc 0 T, ∀ y, SatisfiesRankineHugoniotBC ρ (phiDt φ t y) (phiDx₂ φ t y)
      (UPlus t ![φ (t, y), y]) (UMinus t ![φ (t, y), y]))
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    qDet ρ UPlus (t, ![φ (t, y), y]) = qDet ρ UMinus (t, ![φ (t, y), y]) := by
  rcases (satisfiesRankineHugoniotBC_iff _ _ _ _ _).mp (hBC t ht y) with ⟨_, _, _, hft, hfn⟩
  have id_det : ∀ U : ElastodynamicsState, (1 + phiDx₂ φ t y ^ 2) * rhoDetF ρ U =
      (ρ U.p * fNormal (phiDx₂ φ t y) U.F 0) * fTangent (phiDx₂ φ t y) U.F 1 -
      (ρ U.p * fNormal (phiDx₂ φ t y) U.F 1) * fTangent (phiDx₂ φ t y) U.F 0 := fun U ↦ by
    simp [rhoDetF_apply, det_fin_two, fNormal_apply, fTangent_apply]; ring
  have hmul : (1 + phiDx₂ φ t y ^ 2) * rhoDetF ρ (UPlus t ![φ (t, y), y]) =
      (1 + phiDx₂ φ t y ^ 2) * rhoDetF ρ (UMinus t ![φ (t, y), y]) := by
    rw [id_det, id_det, hfn 0, hfn 1, hft 0, hft 1]
  rw [qDet_eq, qDet_eq,
    mul_left_cancel₀ (by positivity : (0 : ℝ) < 1 + phiDx₂ φ t y ^ 2).ne' hmul]

/-! ### 5. Characteristic Construction and Constraint Propagation -/

private lemma exists_characteristic_to_init_or_shock {C_φ C_v : ℝ}
    (hside : side ^ 2 = 1) (hφ : ContDiff ℝ 2 φ)
    (hC_φ : ∀ t ∈ Icc 0 T, ∀ x₂, |phiDt φ t x₂| ≤ C_φ ∧ |phiDx₂ φ t x₂| ≤ C_φ)
    (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hC_v : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → ‖(U t x).v‖ ≤ C_v)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) {x₀ : Fin 2 → ℝ} (hx₀ : 0 < side * (x₀ 0 - φ (t₀, x₀ 1))) :
    ∃ a ∈ Icc 0 t₀, ∃ x : ℝ → Fin 2 → ℝ,
      x t₀ = x₀ ∧ ContinuousOn x (Icc a t₀) ∧
      (∀ τ ∈ Icc a t₀, HasDerivWithinAt x (U τ (x τ)).v (Icc a t₀) τ) ∧
      (∀ τ ∈ Icc a t₀, 0 ≤ side * (x τ 0 - φ (τ, x τ 1))) ∧
      (a = 0 ∨ (a < t₀ ∧ x a 0 = φ (a, x a 1) ∧
        ∀ τ ∈ Ioc a t₀, 0 < side * (x τ 0 - φ (τ, x τ 1)))) := by
  have ht₀_cc := Ioc_subset_Icc_self ht₀
  have hCφ_nn : 0 ≤ C_φ := (abs_nonneg _).trans (hC_φ t₀ ht₀_cc (x₀ 1)).1
  have hCv_nn : 0 ≤ C_v := (norm_nonneg _).trans (hC_v t₀ ht₀_cc x₀ hx₀.le)
  have habs_side : |side| = 1 := by rcases sq_eq_one_iff.mp hside with rfl | rfl <;> norm_num
  set y₁₀ := side * (x₀ 0 - φ (t₀, x₀ 1)); set M_b := C_v + C_v * C_φ + C_φ + 1
  have hM_b : 0 < M_b := by positivity
  set R₁ := y₁₀ + M_b * t₀ + 1; set R₂ := M_b * t₀ + 1
  have hR₁ : 0 < R₁ := by have := ht₀.1.le; positivity
  have hR₂ : 0 < R₂ := by have := ht₀.1.le; positivity
  let B : Set (ℝ × ℝ) := Icc 0 R₁ ×ˢ Icc (x₀ 1 - R₂) (x₀ 1 + R₂)
  have hB_ud : UniqueDiffOn ℝ B := (uniqueDiffOn_Icc hR₁).prod (uniqueDiffOn_Icc (by linarith))
  have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  let clamp : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (Set.projIcc 0 R₁ hR₁.le y.1, Set.projIcc (x₀ 1 - R₂) (x₀ 1 + R₂) (by linarith) y.2)
  have hclamp_mem : ∀ y, clamp y ∈ B := fun _ ↦ ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
  have hclamp_eq : ∀ {y}, y ∈ B → clamp y = y := fun hy ↦ by
    ext <;> simp [clamp, Set.projIcc_of_mem _ hy.1, Set.projIcc_of_mem _ hy.2]
  have hclamp_lip : LipschitzWith 1 clamp := LipschitzWith.of_dist_le_mul fun y z ↦ by
    simp only [clamp, NNReal.coe_one, one_mul, Prod.dist_eq]
    have h1 := (LipschitzWith.projIcc hR₁.le).dist_le_mul y.1 z.1
    have h2 := (LipschitzWith.projIcc (a := x₀ 1 - R₂) (b := x₀ 1 + R₂)
      (by linarith)).dist_le_mul y.2 z.2
    simp only [NNReal.coe_one, one_mul] at h1 h2; exact max_le_max h1 h2
  let phys : ℝ × (ℝ × ℝ) → ℝ × (Fin 2 → ℝ) :=
    fun q ↦ (q.1, ![side * q.2.1 + φ (q.1, q.2.2), q.2.2])
  have hphys_cd : ContDiff ℝ 2 phys := contDiff_fst.prodMk (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
        (hφ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    · exact contDiff_snd.comp contDiff_snd)
  let W' := phys ⁻¹' W; have hW' : IsOpen W' := hW.preimage hphys_cd.continuous
  have hphys_sq : ∀ τ y, side * ((phys (τ, y)).2 0 - φ (τ, (phys (τ, y)).2 1)) = side ^ 2 * y.1 :=
    fun _ _ ↦ by dsimp [phys]; ring
  have hsubB : Icc 0 t₀ ×ˢ B ⊆ W' := fun ⟨τ, y⟩ ⟨hτ, hy⟩ ↦
    hsub ⟨Icc_subset_Icc_right ht₀.2 hτ, by rw [hphys_sq, hside, one_mul]; exact hy.1.1⟩
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    (side * (comp7 U 1 (phys q) - comp7 U 2 (phys q) * phiDx₂ φ q.1 q.2.2 -
      phiDt φ q.1 q.2.2), comp7 U 2 (phys q))
  have hG_cd : ContDiffOn ℝ 1 G W' := by
    let pr : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1, q.2.2)
    have hpr : ContDiff ℝ 1 pr := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hc : ∀ k, ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ comp7 U k (phys q)) W' := fun k ↦
      ((comp7_cd hU k).comp hphys_cd.contDiffOn fun _ h ↦ h).of_le (by norm_num)
    exact (contDiffOn_const.mul (((hc 1).sub ((hc 2).mul
      ((phiDx₂_contDiff hφ).comp hpr).contDiffOn)).sub
      ((phiDt_contDiff hφ).comp hpr).contDiffOn)).prodMk (hc 2)
  have hG_bound : ∀ τ ∈ Icc 0 t₀, ∀ y ∈ B, ‖G (τ, y)‖ ≤ M_b := fun τ hτ y hy ↦ by
    have hτT := Icc_subset_Icc_right ht₀.2 hτ
    have hv := hC_v τ hτT (phys (τ, y)).2 (by rw [hphys_sq, hside, one_mul]; exact hy.1.1)
    have hv0 : |comp7 U 1 (phys (τ, y))| ≤ C_v :=
      comp7_eq_v0 (U := U) _ ▸ (norm_le_pi_norm (U τ (phys (τ, y)).2).v 0).trans hv
    have hv1 : |comp7 U 2 (phys (τ, y))| ≤ C_v :=
      comp7_eq_v1 (U := U) _ ▸ (norm_le_pi_norm (U τ (phys (τ, y)).2).v 1).trans hv
    have hbd := mul_le_mul hv1 (hC_φ τ hτT y.2).2 (abs_nonneg _) hCv_nn
    have hs1 := abs_sub (comp7 U 1 (phys (τ, y)) - comp7 U 2 (phys (τ, y)) * phiDx₂ φ τ y.2)
      (phiDt φ τ y.2)
    have hs2 := abs_sub (comp7 U 1 (phys (τ, y))) (comp7 U 2 (phys (τ, y)) * phiDx₂ φ τ y.2)
    rw [abs_mul] at hs2; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ (hv1.trans (by dsimp only [M_b]; nlinarith [hCv_nn, hCφ_nn]))
    rw [abs_mul, habs_side, one_mul]; dsimp only [M_b]; linarith [(hC_φ τ hτT y.2).1]
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      ((hG_cd.continuousOn_fderivWithin hW'.uniqueDiffOn le_rfl).mono hsubB)
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩; let L : ℝ≥0 := ⟨M_b, hM_b.le⟩
  let a_rad : ℝ≥0 := ⟨M_b * t₀ + 1, by have := ht₀.1.le; positivity⟩
  let f : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun τ y ↦ G (τ, clamp y)
  have hf_lip : ∀ τ ∈ Icc 0 t₀,
      LipschitzOnWith K (f τ) (Metric.closedBall (y₁₀, x₀ 1) a_rad) := fun τ hτ ↦ by
    let inMap : (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
      (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    have hin_norm : ‖inMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [inMap, Prod.norm_def]
    have hG_lip : LipschitzOnWith K (fun z ↦ G (τ, z)) B := by
      refine hB_conv.lipschitzOnWith_of_nnNorm_fderivWithin_le (𝕜 := ℝ) (f := fun z ↦ G (τ, z))
        (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · have hm : (τ, z) ∈ W' := hsubB ⟨hτ, hz⟩
        have hGd := (hG_cd.contDiffAt (hW'.mem_nhds hm)).differentiableAt (by simp)
        exact (hGd.comp z ((hasFDerivAt_const τ z).prodMk
          (hasFDerivAt_id z)).differentiableAt).differentiableWithinAt
      · have hm : (τ, z) ∈ W' := hsubB ⟨hτ, hz⟩
        have hGd := (hG_cd.contDiffAt (hW'.mem_nhds hm)).differentiableAt (by simp)
        have hin : HasFDerivAt (fun w : ℝ × ℝ ↦ (τ, w)) inMap z :=
          (hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z)
        have hf_eq : fderivWithin ℝ (fun w ↦ G (τ, w)) B z = (fderiv ℝ G (τ, z)).comp inMap :=
          ((hGd.hasFDerivAt.comp z hin).hasFDerivWithinAt).fderivWithin (hB_ud z hz)
        have hKb := hK₀ (τ, z) ⟨hτ, hz⟩
        rw [fderivWithin_of_isOpen hW' hm] at hKb
        rw [← NNReal.coe_le_coe, coe_nnNorm, hf_eq]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hin_norm (norm_nonneg _)).trans
            (by rw [mul_one]; exact hKb.trans (le_max_left K₀ 0)))
    exact LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦
      (hG_lip.dist_le_mul (clamp y) (hclamp_mem y) (clamp z) (hclamp_mem z)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip.dist_le_mul y z) K.coe_nonneg)
  have hPL : IsPicardLindelof f ⟨t₀, ⟨ht₀.1.le, le_rfl⟩⟩ (y₁₀, x₀ 1) a_rad 0 L K :=
    ⟨hf_lip, fun z _ ↦ hG_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun τ hτ ↦ hsubB ⟨hτ, hclamp_mem z⟩, fun τ hτ z _ ↦ hG_bound τ hτ (clamp z) (hclamp_mem z),
      by change M_b * max (t₀ - t₀) (t₀ - 0) ≤ M_b * t₀ + 1 - 0
         rw [sub_self, sub_zero, max_eq_right ht₀.1.le]; linarith⟩
  obtain ⟨y, hy_init, hy_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy_upper : ∀ τ ∈ Icc 0 t₀,
      (y τ).1 ≤ R₁ ∧ (y τ).2 ∈ Icc (x₀ 1 - R₂) (x₀ 1 + R₂) := fun τ hτ ↦ by
    have hb := (norm_image_sub_le_of_norm_deriv_le_segment' (a := τ) (b := t₀) (f := y)
      (f' := fun s ↦ f s (y s)) (C := M_b)
      (fun s hs ↦ (hy_deriv s (Icc_subset_Icc hτ.1 le_rfl hs)).mono (Icc_subset_Icc hτ.1 le_rfl))
      (fun s hs ↦ hG_bound s (Icc_subset_Icc hτ.1 le_rfl (Ico_subset_Icc_self hs))
        (clamp (y s)) (hclamp_mem _)) t₀ ⟨hτ.2, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (show t₀ - τ ≤ t₀ by linarith [hτ.1]) hM_b.le)
    rw [hy_init, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    simp only [Prod.fst_sub, Prod.snd_sub] at hb
    rcases abs_le.mp ((le_max_left _ _).trans hb) with ⟨_, h1u⟩
    rcases abs_le.mp ((le_max_right _ _).trans hb) with ⟨h2l, h2u⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  let S : Set ℝ := {τ ∈ Icc 0 t₀ | (y τ).1 ≤ 0}
  have hy_cont : ContinuousOn y (Icc 0 t₀) := fun τ hτ ↦ (hy_deriv τ hτ).continuousWithinAt
  have hy1_cont : ContinuousOn (fun τ ↦ (y τ).1) (Icc 0 t₀) :=
    continuous_fst.comp_continuousOn hy_cont
  obtain ⟨a, ha_cc, ha_nonneg, ha_end⟩ : ∃ a ∈ Icc 0 t₀, (∀ τ ∈ Icc a t₀, 0 ≤ (y τ).1) ∧
      (a = 0 ∨ (a < t₀ ∧ (y a).1 = 0 ∧ ∀ τ ∈ Ioc a t₀, 0 < (y τ).1)) := by
    by_cases hS : S.Nonempty
    · have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
        (hy1_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun τ hτ ↦ hτ.1
      let a := sSup S; have ha_mem : a ∈ S := hS_comp.sSup_mem hS
      have ha_lt : a < t₀ := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ by
        have : y₁₀ ≤ 0 := by simpa [heq, hy_init] using ha_mem.2
        linarith
      have h_gt : ∀ τ ∈ Ioc a t₀, 0 < (y τ).1 := fun τ hτ ↦ by
        by_contra hle; push Not at hle
        exact not_le.mpr hτ.1 (le_csSup hS_comp.bddAbove ⟨⟨ha_mem.1.1.trans hτ.1.le, hτ.2⟩, hle⟩)
      have ha_zero : (y a).1 = 0 := by
        refine le_antisymm ha_mem.2 ?_
        have hta : 0 < t₀ - a := sub_pos.mpr ha_lt
        let seq : ℕ → ℝ := fun n ↦ a + (t₀ - a) / (n + 1 : ℝ)
        have hseq_Ioc : ∀ n : ℕ, seq n ∈ Ioc a t₀ := fun n ↦
          ⟨lt_add_of_pos_right a (by positivity),
          by have := div_le_self hta.le (by linarith : (1 : ℝ) ≤ n + 1); linarith⟩
        have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 a) := by
          simpa [seq] using tendsto_const_nhds.add (tendsto_div_add_nat (t₀ - a) 1)
        exact ge_of_tendsto ((hy1_cont.continuousWithinAt ha_mem.1).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun n ↦
            ⟨ha_mem.1.1.trans (hseq_Ioc n).1.le, (hseq_Ioc n).2⟩⟩))
          (Filter.Eventually.of_forall fun n ↦ (h_gt (seq n) (hseq_Ioc n)).le)
      exact ⟨a, ha_mem.1, fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim (fun h ↦ h ▸ ha_zero.ge)
        (fun h ↦ (h_gt τ ⟨h, hτ.2⟩).le), Or.inr ⟨ha_lt, ha_zero, h_gt⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, ⟨le_rfl, ht₀.1.le⟩, fun τ hτ ↦ ?_, Or.inl rfl⟩
      by_contra hlt; push Not at hlt; exact (Set.eq_empty_iff_forall_notMem.mp hS τ) ⟨hτ, hlt.le⟩
  let x : ℝ → Fin 2 → ℝ := fun τ ↦ ![side * (y τ).1 + φ (τ, (y τ).2), (y τ).2]
  have hx_mem : ∀ τ ∈ Icc a t₀, side * (x τ 0 - φ (τ, x τ 1)) = (y τ).1 := fun τ _ ↦ by
    have hsq : side * (x τ 0 - φ (τ, x τ 1)) = side ^ 2 * (y τ).1 := by simp [x]; ring
    rw [hsq, hside, one_mul]
  have hx_cont : ContinuousOn x (Icc a t₀) := continuousOn_pi.mpr fun i ↦ by
    have hyc := hy_cont.mono (Icc_subset_Icc ha_cc.1 le_rfl)
    fin_cases i
    · exact (continuousOn_const.mul (continuous_fst.comp_continuousOn hyc)).add
        (hφ.continuous.comp_continuousOn (continuousOn_id.prodMk
          (continuous_snd.comp_continuousOn hyc)))
    · exact continuous_snd.comp_continuousOn hyc
  have hx_deriv : ∀ τ ∈ Icc a t₀, HasDerivWithinAt x (U τ (x τ)).v (Icc a t₀) τ := fun τ hτ ↦ by
    have hτ0 := Icc_subset_Icc ha_cc.1 le_rfl hτ
    have hyB : y τ ∈ B := ⟨⟨ha_nonneg τ hτ, (hy_upper τ hτ0).1⟩, (hy_upper τ hτ0).2⟩
    have hyτ := (hy_deriv τ hτ0).mono (Icc_subset_Icc ha_cc.1 le_rfl)
    have hf_τ : f τ (y τ) = G (τ, y τ) := by dsimp [f]; rw [hclamp_eq hyB]
    have hphys_τ : phys (τ, y τ) = (τ, x τ) := rfl
    have hy1_d : HasDerivWithinAt (fun s ↦ (y s).1) (side * ((U τ (x τ)).v 0 -
        (U τ (x τ)).v 1 * phiDx₂ φ τ (y τ).2 - phiDt φ τ (y τ).2)) (Icc a t₀) τ := by
      have h1 : HasDerivWithinAt (fun s ↦ (y s).1) (f τ (y τ)).1 (Icc a t₀) τ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hyτ
      simpa [hf_τ, G, hphys_τ, comp7_eq_v0, comp7_eq_v1] using h1
    have hy2_d : HasDerivWithinAt (fun s ↦ (y s).2) ((U τ (x τ)).v 1) (Icc a t₀) τ := by
      have h2 : HasDerivWithinAt (fun s ↦ (y s).2) (f τ (y τ)).2 (Icc a t₀) τ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hyτ
      simpa [hf_τ, G, hphys_τ, comp7_eq_v1] using h2
    have hx0_d : HasDerivWithinAt (fun s ↦ side * (y s).1 + φ (s, (y s).2))
        ((U τ (x τ)).v 0) (Icc a t₀) τ := by
      have hsum := (hy1_d.const_mul side).add (hasDerivWithinAt_phi_comp hφ hy2_d)
      rwa [show side * (side * ((U τ (x τ)).v 0 - (U τ (x τ)).v 1 * phiDx₂ φ τ (y τ).2 -
          phiDt φ τ (y τ).2)) + (phiDt φ τ (y τ).2 + (U τ (x τ)).v 1 * phiDx₂ φ τ (y τ).2) =
          (U τ (x τ)).v 0 by linear_combination ((U τ (x τ)).v 0 -
            (U τ (x τ)).v 1 * phiDx₂ φ τ (y τ).2 - phiDt φ τ (y τ).2) * hside] at hsum
    convert hasDerivWithinAt_fin2 hx0_d hy2_d using 1
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  refine ⟨a, ha_cc, x, ?_, hx_cont, hx_deriv,
    fun τ hτ ↦ by rw [hx_mem τ hτ]; exact ha_nonneg τ hτ,
    ha_end.elim Or.inl fun ⟨hlt, hya, hgt⟩ ↦ Or.inr ⟨hlt, by simp [x, hya],
      fun τ hτ ↦ by rw [hx_mem τ (Ioc_subset_Icc_self hτ)]; exact hgt τ hτ⟩⟩
  funext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · simp only [x, hy_init, y₁₀, Matrix.cons_val_zero]
    linear_combination (x₀ 0 - φ (t₀, x₀ 1)) * hside
  · simp [x, hy_init]

private lemma side_constraints_on_closure (hside : side ^ 2 = 1) (hρ : ContDiff ℝ 2 ρ)
    (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hopen : ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      divRF ρ U 0 (t, x) = 0 ∧ divRF ρ U 1 (t, x) = 0 ∧ qDet ρ U (t, x) = 0) :
    ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) →
      divRF ρ U 0 (t, x) = 0 ∧ divRF ρ U 1 (t, x) = 0 ∧ qDet ρ U (t, x) = 0 := fun _ hx ↦
  ⟨eq_zero_of_side_pos hside hx (cd1_cont hW (divRF_cd hW hρ hU 0) (hsub ⟨ht, hx⟩))
      fun y hy ↦ (hopen y hy).1,
   eq_zero_of_side_pos hside hx (cd1_cont hW (divRF_cd hW hρ hU 1) (hsub ⟨ht, hx⟩))
      fun y hy ↦ (hopen y hy).2.1,
   eq_zero_of_side_pos hside hx
      (cd1_cont hW ((qDet_cd hρ hU).of_le (by norm_num)) (hsub ⟨ht, hx⟩))
      fun y hy ↦ (hopen y hy).2.2⟩

private lemma side_vanishes_core {C_φ C_v : ℝ} (hT : 0 < T) (hside : side ^ 2 = 1)
    (hρ : ContDiff ℝ 2 ρ) (hφ : ContDiff ℝ 2 φ)
    (hC_φ : ∀ t ∈ Icc 0 T, ∀ x₂, |phiDt φ t x₂| ≤ C_φ ∧ |phiDx₂ φ t x₂| ≤ C_φ)
    (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hC_v : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → ‖(U t x).v‖ ≤ C_v)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x)
    (hInit : ∀ x, 0 < side * (x 0 - φ (0, x 1)) →
      divRF ρ U 0 (0, x) = 0 ∧ divRF ρ U 1 (0, x) = 0 ∧ qDet ρ U (0, x) = 0)
    (hShock : ∀ {t a : ℝ}, t ∈ Ioc 0 T → a ∈ Icc 0 t → a < t → ∀ x : ℝ → Fin 2 → ℝ,
      (∀ τ ∈ Icc a t, HasDerivWithinAt x (U τ (x τ)).v (Icc a t) τ) → x a 0 = φ (a, x a 1) →
      (∀ τ ∈ Ioc a t, 0 < side * (x τ 0 - φ (τ, x τ 1))) →
      divRF ρ U 0 (a, x a) = 0 ∧ divRF ρ U 1 (a, x a) = 0 ∧ qDet ρ U (a, x a) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) →
      divRF ρ U 0 (t, x) = 0 ∧ divRF ρ U 1 (t, x) = 0 ∧ qDet ρ U (t, x) = 0 := by
  have hInit_cl := side_constraints_on_closure hside hρ hW hU hsub ⟨le_rfl, hT.le⟩ hInit
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hInit_cl
  · refine side_constraints_on_closure hside hρ hW hU hsub ht fun x₀ hx₀ ↦ ?_
    obtain ⟨a, ha_cc, x, hx_init, hx_cont, hx_deriv, hx_mem, ha_end⟩ :=
      exists_characteristic_to_init_or_shock hside hφ hC_φ hW hU hsub hC_v ⟨ht_pos, ht.2⟩ hx₀
    have ha0 : divRF ρ U 0 (a, x a) = 0 ∧ divRF ρ U 1 (a, x a) = 0 ∧ qDet ρ U (a, x a) = 0 := by
      rcases ha_end with rfl | ⟨hlt, hxa, hgt⟩
      · exact hInit_cl (x 0) (hx_mem 0 ⟨le_rfl, ht.1⟩)
      · exact hShock ⟨ht_pos, ht.2⟩ ha_cc hlt x hx_deriv hxa hgt
    have hab := Icc_subset_Icc ha_cc.1 ht.2
    have hmem : ∀ τ ∈ Icc a t, (τ, x τ) ∈ W := fun τ hτ ↦ hsub ⟨hab hτ, hx_mem τ hτ⟩
    have propRF : ∀ j, divRF ρ U j (a, x a) = 0 → divRF ρ U j (t, x t) = 0 := fun j hj ↦
      ode_zero_propagate hW ha_cc.2 hx_cont hx_deriv hmem (divRF_cd hW hρ hU j)
        (((dDir_contDiffOn hW (comp7_cd hU 1) e₁).continuousOn.comp
          (continuousOn_id.prodMk hx_cont) hmem).add
          ((dDir_contDiffOn hW (comp7_cd hU 2) e₂).continuousOn.comp
          (continuousOn_id.prodMk hx_cont) hmem)).neg
        (fun τ hτ ↦ by simpa [comp7_eq_v0, comp7_eq_v1] using
          divRF_transport_eq hT hside hρ hφ hW hU hsub hHyp hPDE j τ (hab hτ) (x τ) (hx_mem τ hτ))
        hj
    have propQ : qDet ρ U (t, x t) = 0 := ode_zero_propagate hW ha_cc.2 hx_cont hx_deriv hmem
      ((qDet_cd hρ hU).of_le (by norm_num)) (α := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun τ hτ ↦ by simpa [comp7_eq_v0, comp7_eq_v1] using
        qDet_transport_eq hside hρ hW hU hsub hHyp hPDE (hab hτ) (hx_mem τ hτ)) ha0.2.2
    rw [← hx_init]; exact ⟨propRF 0 ha0.1, propRF 1 ha0.2.1, propQ⟩

private lemma side_vanishes_if_incoming {C_φ C_v : ℝ} (hT : 0 < T) (hside : side ^ 2 = 1)
    (hρ : ContDiff ℝ 2 ρ) (hφ : ContDiff ℝ 2 φ)
    (hC_φ : ∀ t ∈ Icc 0 T, ∀ x₂, |phiDt φ t x₂| ≤ C_φ ∧ |phiDx₂ φ t x₂| ≤ C_φ)
    (hW : IsOpen W) (hU : ContDiffOn ℝ 2 (fun q ↦ toVec7 (U q.1 q.2)) W)
    (hsub : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ side * (q.2 0 - φ (q.1, q.2 1))} ⊆ W)
    (hC_v : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → ‖(U t x).v‖ ≤ C_v)
    (hHyp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) → IsHyperbolicState ρ (U t x))
    (hPDE : ∀ t ∈ Icc 0 T, ∀ x, 0 < side * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ U t x)
    (hInit : ∀ x, 0 < side * (x 0 - φ (0, x 1)) →
      divRF ρ U 0 (0, x) = 0 ∧ divRF ρ U 1 (0, x) = 0 ∧ qDet ρ U (0, x) = 0)
    (hInc : ∀ t ∈ Icc 0 T, ∀ y,
      side * (vNormal (phiDx₂ φ t y) (U t ![φ (t, y), y]).v - phiDt φ t y) < 0) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ side * (x 0 - φ (t, x 1)) →
      divRF ρ U 0 (t, x) = 0 ∧ divRF ρ U 1 (t, x) = 0 ∧ qDet ρ U (t, x) = 0 := by
  refine side_vanishes_core hT hside hρ hφ hC_φ hW hU hsub hC_v hHyp hPDE hInit
    fun {t a} ht ha_cc hlt x hx_deriv hxa hgt ↦ False.elim ?_
  have hx_i : ∀ k : Fin 2, HasDerivWithinAt (fun τ ↦ x τ k) ((U a (x a)).v k) (Icc a t) a :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
      k).hasFDerivAt.comp_hasDerivWithinAt a (hx_deriv a ⟨le_rfl, hlt.le⟩)
  have hy1_d : HasDerivWithinAt (fun τ ↦ side * (x τ 0 - φ (τ, x τ 1)))
      (side * (vNormal (phiDx₂ φ a (x a 1)) (U a (x a)).v - phiDt φ a (x a 1))) (Icc a t) a := by
    convert ((hx_i 0).sub (hasDerivWithinAt_phi_comp hφ (hx_i 1))).const_mul side using 2
    rw [vNormal_apply]; ring
  have hy1_gt := hasDerivWithinAt_iff_tendsto_slope.mp
    (hy1_d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt))
  rw [show (Ici a \ {a} : Set ℝ) = Ioi a from Set.ext fun z ↦
    ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, ne_of_gt h⟩⟩] at hy1_gt
  have hnonneg := ge_of_tendsto hy1_gt (by
    filter_upwards [Ioc_mem_nhdsGT hlt] with τ hτ
    rw [slope_def_field, show side * (x a 0 - φ (a, x a 1)) = 0 by simp [hxa], sub_zero]
    exact div_nonneg (hgt τ hτ).le (sub_pos.mpr hτ.1).le)
  have hneg := hInc a ⟨ha_cc.1, ha_cc.2.trans ht.2⟩ (x a 1)
  rw [← (funext (Fin.forall_fin_two.mpr ⟨hxa, rfl⟩) : x a = ![φ (a, x a 1), x a 1])] at hneg
  linarith

end

/-! ### 6. Proposition 1.1: Preservation of Constraints -/

/-- Preservation of the divergence constraints `div(ρ F₁) = 0`, `div(ρ F₂) = 0` and physical
determinant identity `ρ det F = 1` across `C²` piecewise-smooth shock solutions on `[0, T]` with
uniformly bounded velocity fields `v±` and front derivatives `∂ₜ φ, ∂₂ φ` and non-vanishing mass
transfer flux `𝔪 ≠ 0`. -/
theorem proposition_1_1_constraint_preservation {ρ : ℝ → ℝ} {T : ℝ}
    {UPlus UMinus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState} {φ : ℝ × ℝ → ℝ}
    (hSol : IsSmoothShockSolution ρ T UPlus UMinus φ)
    (hm : ∀ t ∈ Icc 0 T, ∀ x₂,
      massFlux ρ (phiDt φ t x₂) (phiDx₂ φ t x₂) (UPlus t ![φ (t, x₂), x₂]) ≠ 0)
    (hInitDiv1P : ∀ x ∈ omegaPlus φ 0, divRhoF1 ρ (UPlus 0) x = 0)
    (hInitDiv2P : ∀ x ∈ omegaPlus φ 0, divRhoF2 ρ (UPlus 0) x = 0)
    (hInitDiv1M : ∀ x ∈ omegaMinus φ 0, divRhoF1 ρ (UMinus 0) x = 0)
    (hInitDiv2M : ∀ x ∈ omegaMinus φ 0, divRhoF2 ρ (UMinus 0) x = 0)
    (hInitDetP : ∀ x ∈ omegaPlus φ 0, rhoDetF ρ (UPlus 0 x) = 1)
    (hInitDetM : ∀ x ∈ omegaMinus φ 0, rhoDetF ρ (UMinus 0 x) = 1) :
    ∀ t ∈ Icc 0 T,
      (∀ x ∈ omegaPlus φ t, divRhoF1 ρ (UPlus t) x = 0 ∧ divRhoF2 ρ (UPlus t) x = 0) ∧
      (∀ x ∈ omegaMinus φ t, divRhoF1 ρ (UMinus t) x = 0 ∧ divRhoF2 ρ (UMinus t) x = 0) ∧
      (∀ x ∈ omegaPlus φ t, rhoDetF ρ (UPlus t x) = 1) ∧
      (∀ x ∈ omegaMinus φ t, rhoDetF ρ (UMinus t x) = 1) := by
  rcases (isSmoothShockSolution_iff _ _ _ _ _).mp hSol with
    ⟨hT, hρ, ⟨hφ, C_φ, hC_φ⟩, ⟨WPlus, WMinus, hWP, hWM, hsubP, hsubM, hUP, hUM⟩,
      ⟨C_v, hC_v⟩, hHyp, hPDE, hBC⟩
  have hsubP' : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ (1 : ℝ) * (q.2 0 - φ (q.1, q.2 1))} ⊆ WPlus := by
    simpa using hsubP
  have hsubM' : {q | q.1 ∈ Icc 0 T ∧ 0 ≤ (-1 : ℝ) * (q.2 0 - φ (q.1, q.2 1))} ⊆ WMinus := by
    simpa [neg_mul, one_mul, sub_nonneg] using hsubM
  have hInitP : ∀ x, 0 < (1 : ℝ) * (x 0 - φ (0, x 1)) →
      divRF ρ UPlus 0 (0, x) = 0 ∧ divRF ρ UPlus 1 (0, x) = 0 ∧ qDet ρ UPlus (0, x) = 0 := by
    intro x hx; have hxm := (mem_omegaPlus_iff φ 0 x).mpr (by linarith)
    have hdiv := divRhoF_eq_divRF hWP hρ hUP (hsubP ⟨⟨le_rfl, hT.le⟩, by linarith⟩)
    rw [← hdiv.1, ← hdiv.2, qDet_eq]
    exact ⟨hInitDiv1P x hxm, hInitDiv2P x hxm, sub_eq_zero.mpr (hInitDetP x hxm)⟩
  have hInitM : ∀ x, 0 < (-1 : ℝ) * (x 0 - φ (0, x 1)) →
      divRF ρ UMinus 0 (0, x) = 0 ∧ divRF ρ UMinus 1 (0, x) = 0 ∧ qDet ρ UMinus (0, x) = 0 := by
    intro x hx; have hxm := (mem_omegaMinus_iff φ 0 x).mpr (by linarith)
    have hdiv := divRhoF_eq_divRF hWM hρ hUM (hsubM ⟨⟨le_rfl, hT.le⟩, by linarith⟩)
    rw [← hdiv.1, ← hdiv.2, qDet_eq]
    exact ⟨hInitDiv1M x hxm, hInitDiv2M x hxm, sub_eq_zero.mpr (hInitDetM x hxm)⟩
  let m : ℝ × ℝ → ℝ := fun z ↦
    massFlux ρ (phiDt φ z.1 z.2) (phiDx₂ φ z.1 z.2) (UPlus z.1 ![φ z, z.2])
  have hm_cont : ContinuousOn m (Icc 0 T ×ˢ univ) := by
    have hγ : Continuous (fun z : ℝ × ℝ ↦ (z.1, ![φ z, z.2])) := continuous_fst.prodMk
      (continuous_pi fun i ↦ by fin_cases i <;> [exact hφ.continuous; exact continuous_snd])
    have hm_eq : m = fun z ↦ rF ρ UPlus (z.1, ![φ z, z.2]) * (comp7 UPlus 1 (z.1, ![φ z, z.2]) -
        comp7 UPlus 2 (z.1, ![φ z, z.2]) * phiDx₂ φ z.1 z.2 - phiDt φ z.1 z.2) := by
      ext z; simp [m, massFlux_apply, vNormal_apply, rF, comp7_eq_p, comp7_eq_v0, comp7_eq_v1]
    have hmem : ∀ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), (z.1, ![φ z, z.2]) ∈ WPlus :=
      fun z hz ↦ hsubP ⟨hz.1, by simp⟩
    rw [hm_eq]
    exact ((rF_cd hρ hUP).continuousOn.comp hγ.continuousOn hmem).mul
      ((((comp7_cd hUP 1).continuousOn.comp hγ.continuousOn hmem).sub
        (((comp7_cd hUP 2).continuousOn.comp hγ.continuousOn hmem).mul
          (phiDx₂_contDiff hφ).continuous.continuousOn)).sub
        (phiDt_contDiff hφ).continuous.continuousOn)
  have hm_sign : (∀ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), 0 < m z) ∨
      (∀ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), m z < 0) := by
    have hpre := isPreconnected_iff_subset_of_fully_disjoint_closed
      (isClosed_Icc.prod isClosed_univ) |>.mp (isPreconnected_Icc.prod isPreconnected_univ)
      ((Icc 0 T ×ˢ univ) ∩ m ⁻¹' Ici 0) ((Icc 0 T ×ˢ univ) ∩ m ⁻¹' Iic 0)
      (hm_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Ici)
      (hm_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic)
      (fun z hz ↦ (le_total 0 (m z)).elim (fun h0 ↦ Or.inl ⟨hz, h0⟩) fun h0 ↦ Or.inr ⟨hz, h0⟩)
      (Set.disjoint_left.mpr fun z ⟨hz, hz1⟩ ⟨_, hz2⟩ ↦ hm z.1 hz.1 z.2 (le_antisymm hz2 hz1))
    exact hpre.elim
      (fun h ↦ Or.inl fun z hz ↦ lt_of_le_of_ne (h hz).2 (Ne.symm (hm z.1 hz.1 z.2)))
      fun h ↦ Or.inr fun z hz ↦ lt_of_le_of_ne (h hz).2 (hm z.1 hz.1 z.2)
  have hBdryJump := fun j ↦ divRF_boundary_jump hT hρ hφ hWP hWM hUP hUM hsubP hsubM
    (fun s hs z hz ↦ (hHyp s hs z).1 hz) (fun s hs z hz ↦ (hHyp s hs z).2 hz)
    (fun s hs z hz ↦ (hPDE s hs).1 z ((mem_omegaPlus_iff φ s z).mpr hz))
    (fun s hs z hz ↦ (hPDE s hs).2 z ((mem_omegaMinus_iff φ s z).mpr hz)) hBC j
  have hCvP : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (1 : ℝ) * (x 0 - φ (t, x 1)) → ‖(UPlus t x).v‖ ≤ C_v :=
    fun t ht x hx ↦ (hC_v t ht x).1 (by linarith)
  have hCvM : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (-1 : ℝ) * (x 0 - φ (t, x 1)) → ‖(UMinus t x).v‖ ≤ C_v :=
    fun t ht x hx ↦ (hC_v t ht x).2 (by linarith)
  have hHypP : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (1 : ℝ) * (x 0 - φ (t, x 1)) →
      IsHyperbolicState ρ (UPlus t x) := fun t ht x hx ↦ (hHyp t ht x).1 (by linarith)
  have hHypM : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (-1 : ℝ) * (x 0 - φ (t, x 1)) →
      IsHyperbolicState ρ (UMinus t x) := fun t ht x hx ↦ (hHyp t ht x).2 (by linarith)
  have hPDEP : ∀ t ∈ Icc 0 T, ∀ x, 0 < (1 : ℝ) * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ UPlus t x :=
    fun t ht x hx ↦ (hPDE t ht).1 x ((mem_omegaPlus_iff φ t x).mpr (by linarith))
  have hPDEM : ∀ t ∈ Icc 0 T, ∀ x, 0 < (-1 : ℝ) * (x 0 - φ (t, x 1)) →
      SatisfiesElastodynamicsPDE ρ UMinus t x :=
    fun t ht x hx ↦ (hPDE t ht).2 x ((mem_omegaMinus_iff φ t x).mpr (by linarith))
  have hboth : (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x 0 - φ (t, x 1) →
        divRF ρ UPlus 0 (t, x) = 0 ∧ divRF ρ UPlus 1 (t, x) = 0 ∧ qDet ρ UPlus (t, x) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x, x 0 - φ (t, x 1) ≤ 0 →
        divRF ρ UMinus 0 (t, x) = 0 ∧ divRF ρ UMinus 1 (t, x) = 0 ∧
          qDet ρ UMinus (t, x) = 0) := by
    rcases hm_sign with hm_pos | hm_neg
    · have hM := side_vanishes_if_incoming hT neg_one_sq hρ hφ hC_φ hWM hUM hsubM'
        hCvM hHypM hPDEM hInitM fun t ht y ↦ by
          have hmM : 0 < massFlux ρ (phiDt φ t y) (phiDx₂ φ t y) (UMinus t ![φ (t, y), y]) := by
            rw [← (satisfiesRankineHugoniotBC_iff _ _ _ _ _).mp (hBC t ht y) |>.1]
            exact hm_pos (t, y) ⟨ht, trivial⟩
          have hρM := ((isHyperbolicState_iff _ _).mp ((hHyp t ht ![φ (t, y), y]).2 (by simp))).1
          rw [massFlux_apply] at hmM; have := (mul_pos_iff_of_pos_left hρM).mp hmM; linarith
      have hP := side_vanishes_core hT (one_pow 2) hρ hφ hC_φ hWP hUP hsubP'
        hCvP hHypP hPDEP hInitP fun {t a} ht ha _ x _ hxa _ ↦ by
          have ha' : a ∈ Icc 0 T := ⟨ha.1, ha.2.trans ht.2⟩
          have hMa := hM a ha' ![φ (a, x a 1), x a 1] (by simp)
          have hne : vNormal (phiDx₂ φ a (x a 1)) (UPlus a ![φ (a, x a 1), x a 1]).v -
              phiDt φ a (x a 1) ≠ 0 := fun hz ↦ by
            have hmz := hm_pos (a, x a 1) ⟨ha', trivial⟩
            dsimp [m] at hmz; rw [massFlux_apply, hz, mul_zero] at hmz; exact lt_irrefl 0 hmz
          have hj0 := hBdryJump 0 a ha' (x a 1); have hj1 := hBdryJump 1 a ha' (x a 1)
          rw [hMa.1, mul_zero] at hj0; rw [hMa.2.1, mul_zero] at hj1
          rw [show x a = ![φ (a, x a 1), x a 1] from funext (Fin.forall_fin_two.mpr ⟨hxa, rfl⟩)]
          exact ⟨(mul_eq_zero.mp hj0).resolve_left hne, (mul_eq_zero.mp hj1).resolve_left hne,
            (qDet_boundary_eq hBC ha' (x a 1)).trans hMa.2.2⟩
      exact ⟨fun t ht x hx ↦ hP t ht x (by linarith), fun t ht x hx ↦ hM t ht x (by linarith)⟩
    · have hP := side_vanishes_if_incoming hT (one_pow 2) hρ hφ hC_φ hWP hUP hsubP'
        hCvP hHypP hPDEP hInitP fun t ht y ↦ by
          have hneg := hm_neg (t, y) ⟨ht, trivial⟩
          have hρP := ((isHyperbolicState_iff _ _).mp ((hHyp t ht ![φ (t, y), y]).1 (by simp))).1
          dsimp [m] at hneg; rw [massFlux_apply] at hneg; nlinarith
      have hM := side_vanishes_core hT neg_one_sq hρ hφ hC_φ hWM hUM hsubM'
        hCvM hHypM hPDEM hInitM fun {t a} ht ha _ x _ hxa _ ↦ by
          have ha' : a ∈ Icc 0 T := ⟨ha.1, ha.2.trans ht.2⟩
          have hPa := hP a ha' ![φ (a, x a 1), x a 1] (by simp)
          have hne : vNormal (phiDx₂ φ a (x a 1)) (UMinus a ![φ (a, x a 1), x a 1]).v -
              phiDt φ a (x a 1) ≠ 0 := fun hz ↦ by
            have hmz := hm_neg (a, x a 1) ⟨ha', trivial⟩; dsimp [m] at hmz
            rw [(satisfiesRankineHugoniotBC_iff _ _ _ _ _).mp (hBC a ha' (x a 1)) |>.1,
              massFlux_apply, hz, mul_zero] at hmz; exact lt_irrefl 0 hmz
          have hj0 := hBdryJump 0 a ha' (x a 1); have hj1 := hBdryJump 1 a ha' (x a 1)
          rw [hPa.1, mul_zero] at hj0; rw [hPa.2.1, mul_zero] at hj1
          rw [show x a = ![φ (a, x a 1), x a 1] from funext (Fin.forall_fin_two.mpr ⟨hxa, rfl⟩)]
          exact ⟨(mul_eq_zero.mp hj0.symm).resolve_left hne,
            (mul_eq_zero.mp hj1.symm).resolve_left hne,
            (qDet_boundary_eq hBC ha' (x a 1)).symm.trans hPa.2.2⟩
      exact ⟨fun t ht x hx ↦ hP t ht x (by linarith), fun t ht x hx ↦ hM t ht x (by linarith)⟩
  intro t ht
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' := ((mem_omegaPlus_iff φ t x).mp hx).le
    have hdiv := divRhoF_eq_divRF hWP hρ hUP (hsubP ⟨ht, hx'⟩)
    have hres := hboth.1 t ht x hx'; rw [hdiv.1, hdiv.2]; exact ⟨hres.1, hres.2.1⟩
  · have hx' := ((mem_omegaMinus_iff φ t x).mp hx).le
    have hdiv := divRhoF_eq_divRF hWM hρ hUM (hsubM ⟨ht, hx'⟩)
    have hres := hboth.2 t ht x hx'; rw [hdiv.1, hdiv.2]; exact ⟨hres.1, hres.2.1⟩
  · have hres := (hboth.1 t ht x ((mem_omegaPlus_iff φ t x).mp hx).le).2.2
    rwa [qDet_eq, sub_eq_zero] at hres
  · have hres := (hboth.2 t ht x ((mem_omegaMinus_iff φ t x).mp hx).le).2.2
    rwa [qDet_eq, sub_eq_zero] at hres

end Papers.arxiv_2102_08916
