module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mari Dahl Eggen, Kristina Rognlien Dahl,
   Sven Peter Näsholm, Steffen Mæland, "Stochastic modeling of stratospheric temperature",
   arXiv:2107.00825 (v1), https://arxiv.org/abs/2107.00825, DOI:
   https://doi.org/10.1007/s11004-021-09990-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00825.Defs
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.LinearLevyOU
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Time-Dependent Ornstein–Uhlenbeck / CAR(4) Analysis (`arXiv:2107.00825v1`, Section 2.2)

Formalization, commutator obstruction analysis, Dyson-propagator repair, and counterexamples for
Theorem 1 (`thm:vectorial_OU_4`, Eq. (12) `eq:solution_OU_4`) in Section 2.2 of
*Stochastic modeling of stratospheric temperature* (Eggen–Dahl–Näsholm–Mæland,
`arXiv:2107.00825v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Commutator obstruction**: two `p × p` (`p ≥ 2`) CAR companion matrices `carMatrix α` and
  `carMatrix β` commute if and only if `α = β` (`commute_carMatrix_iff`,
  `commute_carMatrix_fin_four_iff`), so a continuous CAR(4) drift `t ↦ carMatrix (α t)` commutes
  pairwise if and only if `α` is constant (`pairwise_commute_carMatrix_iff`).
* **Repaired Theorem 1**: exact variation-of-constants characterization via the Dyson two-parameter
  propagator `TauCeti.linearPropagator` (`theorem_vectorial_OU_4_repaired`,
  `theorem_vectorial_OU_4_repaired_itoLevy`), together with recovery of literal Eq. (12) in the
  commuting and constant-coefficient regimes (`theorem_vectorial_OU_4_commuting_recovery`,
  `theorem_vectorial_OU_4_const_recovery`).
* **Disproofs of literal Eq. (12)**: explicit counterexamples under all standing assumptions of the
  paper (strictly positive Hurwitz-stable CAR(4) coefficients, smooth positive volatility `σ = 1`,
  zero Lévy driver `L = 0`, non-zero `x₀ = carUnitFour`) both for a 2-step piecewise-constant drift
  (`disproof_theorem_vectorial_OU_4_piecewiseConst`) and for a `C^∞` smooth drift
  (`disproof_theorem_vectorial_OU_4_smooth`), plus joint standing-hypothesis non-vacuity
  (`standing_hypotheses_nonvacuous`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_00825

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### 1. Commutator Characterization of CAR(`p`) Companion Matrices -/

section CompanionCommutator

/-- Two `p × p` (`2 ≤ p`) CAR companion matrices commute if and only if their coefficient vectors
coincide. -/
theorem commute_carMatrix_iff {p : ℕ} (hp : 2 ≤ p) (α β : Fin p → ℝ) :
    Commute (carMatrix α) (carMatrix β) ↔ α = β := by
  constructor
  · intro hcomm
    ext k
    have hi : p - 2 < p := by omega
    have hj : p - 1 < p := by omega
    let i₀ : Fin p := ⟨p - 2, hi⟩
    let i₁ : Fin p := ⟨p - 1, hj⟩
    have hrow : ∀ (γ δ : Fin p → ℝ) (c : Fin p),
        (carMatrix γ * carMatrix δ) i₀ c = -δ (Fin.rev c) := by
      intro γ δ c
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · have h1 : carMatrix γ i₀ i₁ = 1 := by
          simp [carMatrix_apply, i₀, i₁, show p - 2 + 1 = p - 1 by omega]
        have h2 : carMatrix δ i₁ c = -δ (Fin.rev c) := by
          rw [carMatrix_apply]
          split_ifs with hlt heq
          · exfalso; dsimp only [i₁] at hlt; omega
          · rfl
          · exfalso; dsimp only [i₁] at heq; omega
        rw [h1, h2, one_mul]
      · intro x _ hxne
        have hx : ¬ (i₀.val + 1 = x.val) := by
          intro h
          apply hxne
          ext
          dsimp only [i₀, i₁] at h ⊢
          omega
        have hlast : ¬ (i₀.val + 1 = p) := by
          dsimp only [i₀]
          omega
        simp [carMatrix_apply, hx, hlast]
      · intro hx
        exact (hx (Finset.mem_univ i₁)).elim
    have hEntry := congr_fun (congr_fun hcomm.eq i₀) (Fin.rev k)
    rw [hrow α β (Fin.rev k), hrow β α (Fin.rev k), Fin.rev_rev] at hEntry
    linarith
  · rintro rfl
    exact Commute.refl _

/-- Two `4 × 4` CAR(4) companion matrices commute if and only if their coefficient vectors
coincide. -/
theorem commute_carMatrix_fin_four_iff (α β : Fin 4 → ℝ) :
    Commute (carMatrix α) (carMatrix β) ↔ α = β :=
  commute_carMatrix_iff (by decide : 2 ≤ 4) α β

/-- A family `t ↦ carMatrix (α t)` commutes pairwise if and only if `α` is constant. -/
theorem pairwise_commute_carMatrix_iff (α : ℝ → Fin 4 → ℝ) :
    (∀ s u, Commute (carMatrix (α s)) (carMatrix (α u))) ↔ ∀ s u, α s = α u := by
  simp only [commute_carMatrix_fin_four_iff]

end CompanionCommutator

/-! ### 2. Repaired Theorem 1 and Commuting / Constant Recovery -/

section RepairedTheorem1

/-- Continuity of `α : ℝ → Fin 4 → ℝ` implies continuity of `s ↦ carMatrix (α s)`. -/
theorem continuous_carMatrix_comp {α : ℝ → Fin 4 → ℝ} (hα : Continuous α) :
    Continuous (fun s ↦ carMatrix (α s)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [carMatrix_apply]
  split_ifs
  · exact continuous_const
  · exact ((continuous_apply (Fin.rev j)).comp hα).neg
  · exact continuous_const

/-- Literal formula from Eq. (12) (`eq:solution_OU_4`) in Theorem 1. -/
def claimedEq12Formula (α : ℝ → Fin 4 → ℝ) (Z : ℝ → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ x₀ +
    NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ
      matrixC1StieltjesIntegral
        (fun s ↦ NormedSpace.exp (-(∫ u in (0 : ℝ)..s, carMatrix (α u)))) Z 0 t

theorem claimedEq12Formula_def (α : ℝ → Fin 4 → ℝ) (Z : ℝ → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (t : ℝ) :
    claimedEq12Formula α Z x₀ t =
      NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ x₀ +
        NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ
          matrixC1StieltjesIntegral
            (fun s ↦ NormedSpace.exp (-(∫ u in (0 : ℝ)..s, carMatrix (α u)))) Z 0 t := by
  rfl

@[simp, grind =]
theorem claimedEq12Formula_apply (α : ℝ → Fin 4 → ℝ) (Z : ℝ → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (t : ℝ) :
    claimedEq12Formula α Z x₀ t =
      NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ x₀ +
        NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ
          matrixC1StieltjesIntegral
            (fun s ↦ NormedSpace.exp (-(∫ u in (0 : ℝ)..s, carMatrix (α u)))) Z 0 t := by
  rfl

theorem claimedEq12Formula_zero_driver (α : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ) (t : ℝ) :
    claimedEq12Formula α 0 x₀ t =
      NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (α s)) *ᵥ x₀ := by
  simp

/-- **Repaired Theorem 1**: for continuous `α : ℝ → Fin 4 → ℝ` and interval-integrable driver
`Z`, the unique interval-integrable solution of Eq. (10) is given by the Dyson two-parameter
propagator variation-of-constants formula. -/
theorem theorem_vectorial_OU_4_repaired {α : ℝ → Fin 4 → ℝ} (hα : Continuous α)
    {Z : ℝ → Fin 4 → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b) (x₀ : Fin 4 → ℝ)
    {X : ℝ → Fin 4 → ℝ} (hXint : ∀ a b, IntervalIntegrable X volume a b) :
    IsLinearLevyOUSol (fun s ↦ carMatrix (α s)) Z x₀ 0 X ↔
      ∀ t, X t =
        TauCeti.linearPropagator (fun s ↦ carMatrix (α s)) t 0 *ᵥ x₀ +
          TauCeti.linearPropagator (fun s ↦ carMatrix (α s)) t 0 *ᵥ
            matrixC1StieltjesIntegral
              (fun s ↦ TauCeti.linearPropagator (fun u ↦ carMatrix (α u)) 0 s) Z 0 t := by
  rw [isLinearLevyOUSol_iff_eq_linearLevyOUSol (continuous_carMatrix_comp hα) hZ hXint,
    funext_iff]
  simp only [linearLevyOUSol_def]

private theorem intervalIntegrable_itoLevyC1Integral_carUnitFour
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {L : ℝ → ℝ}
    (hL : ∀ a b, IntervalIntegrable L volume a b) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) L 0 s)
      volume a b := by
  let F : ℝ → Fin 4 → ℝ := fun u ↦ σ u • carUnitFour
  have hF_cd : ContDiff ℝ 1 F := hσ.smul contDiff_const
  have hF_cont : Continuous F := hF_cd.continuous
  have hF'_int : ∀ u v, IntervalIntegrable (fun s ↦ L s • deriv F s) volume u v :=
    fun u v ↦ intervalIntegrable_smul_deriv_of_contDiffOn hF_cd.contDiffOn (hL u v)
  have hprim : Continuous (fun s ↦ ∫ u in (0 : ℝ)..s, L u • deriv F u) :=
    intervalIntegral.continuous_primitive hF'_int 0
  have hfun : (fun s ↦ itoLevyC1Integral F L 0 s) =
      fun s ↦ L s • F s - (L 0 • F 0 + ∫ u in (0 : ℝ)..s, L u • deriv F u) := by
    ext s i
    simp only [itoLevyC1Integral_def, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hfun]
  exact ((hL a b).smul_continuousOn hF_cont.continuousOn).sub
    (continuous_const.add hprim).continuousOn.intervalIntegrable

/-- **Repaired Theorem 1 ($C^1$-volatility scalar-Lévy specialization)**: when the driver has the
form `Z(s) = ∫₀ˢ σ(u) e₄ dL(u)` with `C¹` volatility `σ` and interval-integrable scalar Lévy
path `L`, the unique interval-integrable solution simplifies to a single `itoLevyC1Integral`. -/
theorem theorem_vectorial_OU_4_repaired_itoLevy {α : ℝ → Fin 4 → ℝ} (hα : Continuous α)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {L : ℝ → ℝ}
    (hL : ∀ a b, IntervalIntegrable L volume a b) (x₀ : Fin 4 → ℝ) {X : ℝ → Fin 4 → ℝ}
    (hXint : ∀ a b, IntervalIntegrable X volume a b) :
    IsLinearLevyOUSol (fun s ↦ carMatrix (α s))
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) L 0 s) x₀ 0 X ↔
      ∀ t, X t =
        TauCeti.linearPropagator (fun s ↦ carMatrix (α s)) t 0 *ᵥ x₀ +
          TauCeti.linearPropagator (fun s ↦ carMatrix (α s)) t 0 *ᵥ
            itoLevyC1Integral
              (fun s ↦ TauCeti.linearPropagator (fun u ↦ carMatrix (α u)) 0 s *ᵥ
                (σ s • carUnitFour))
              L 0 t := by
  have hZ := intervalIntegrable_itoLevyC1Integral_carUnitFour hσ hL
  rw [isLinearLevyOUSol_iff_eq_linearLevyOUSol (continuous_carMatrix_comp hα) hZ hXint,
    funext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [linearLevyOUSol_of_itoLevyC1Integral (continuous_carMatrix_comp hα) hσ.contDiffOn
    carUnitFour (hL 0 t) x₀]

/-- **Commuting-generator recovery**: when `A t` commutes with `∫ s in 0..t, A s` for all `t`,
the Dyson variation-of-constants formula recovers literal Eq. (12). -/
theorem theorem_vectorial_OU_4_commuting_recovery {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Continuous A) (hcomm : ∀ t, Commute (A t) (∫ s in (0 : ℝ)..t, A s))
    (Z : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ) (t : ℝ) :
    linearLevyOUSol A Z x₀ 0 t =
      NormedSpace.exp (∫ u in (0 : ℝ)..t, A u) *ᵥ x₀ +
        NormedSpace.exp (∫ u in (0 : ℝ)..t, A u) *ᵥ
          matrixC1StieltjesIntegral
            (fun s ↦ NormedSpace.exp (-(∫ u in (0 : ℝ)..s, A u))) Z 0 t :=
  linearLevyOUSol_eq_exp_integral_of_commute hA hcomm Z x₀ t

/-- **Constant-coefficient CAR(4) recovery**: for constant `α : Fin 4 → ℝ`, `C¹` volatility `σ`,
and interval-integrable scalar Lévy path `L`, the Dyson solution recovers the classical constant-`A`
CAR(4) Duhamel formula. -/
theorem theorem_vectorial_OU_4_const_recovery (α : Fin 4 → ℝ) {σ : ℝ → ℝ} {t : ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Set.uIcc 0 t)) {L : ℝ → ℝ}
    (hL : IntervalIntegrable L volume 0 t) (x₀ : Fin 4 → ℝ) :
    linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) L 0 s) x₀ 0 t =
      NormedSpace.exp (t • carMatrix α) *ᵥ x₀ +
        itoLevyC1Integral
          (fun s ↦ NormedSpace.exp ((t - s) • carMatrix α) *ᵥ (σ s • carUnitFour)) L 0 t := by
  simpa only [sub_zero] using
    linearLevyOUSol_const_of_itoLevyC1Integral (carMatrix α) hσ carUnitFour hL x₀

end RepairedTheorem1

/-! ### 3. Shared Counterexample Helpers -/

section CounterexampleHelpers

private theorem carUnitFour_ne_zero : carUnitFour ≠ (0 : Fin 4 → ℝ) := by
  intro h
  have h3 := congr_fun h 3
  simp [carUnitFour_apply] at h3

private theorem norm_carUnitFour_le_one : ‖carUnitFour‖ ≤ (1 : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  fin_cases i <;> simp [carUnitFour_apply]

private theorem itoLevyC1Integral_zero_driver (F : ℝ → Fin 4 → ℝ) (t₀ t : ℝ) :
    itoLevyC1Integral F (fun _ ↦ (0 : ℝ)) t₀ t = 0 := by
  simp [itoLevyC1Integral_def]

private theorem isHurwitzStable_carMatrix_perturbed {c : ℝ}
    (hc1 : (195 / 100 : ℝ) ≤ c) (hc2 : c ≤ (350 / 100 : ℝ)) :
    (carMatrix ![c, 210 / 100, 56 / 100, 3 / 100]).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_fin_four_of_routhHurwitz
    (charpoly_carMatrix_fin_four ![c, 210 / 100, 56 / 100, 3 / 100])
    (by simp; linarith) (by norm_num) (by norm_num) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

private theorem norm_exp_sub_sum_le {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖NormedSpace.exp M - ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹ • M ^ i)‖ ≤
      Real.exp ‖M‖ * ‖M‖ ^ k := by
  let _ : CompleteSpace (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.linftyOpCompleteSpace
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • M ^ n)) (NormedSpace.exp M) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have htail : HasSum (fun n : ℕ ↦ (((n + k).factorial : ℝ)⁻¹ • M ^ (n + k)))
      (NormedSpace.exp M - ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹ • M ^ i)) :=
    (hasSum_nat_add_iff' k).mpr hsum
  have hterm : ∀ n : ℕ, ‖(((n + k).factorial : ℝ)⁻¹ • M ^ (n + k))‖ ≤
      (‖M‖ ^ n / (n.factorial : ℝ)) * ‖M‖ ^ k := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac : ((n + k).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n k)))
    have hpow : ‖M ^ (n + k)‖ ≤ ‖M‖ ^ n * ‖M‖ ^ k := by
      rw [← pow_add]
      exact norm_pow_le' M (by omega)
    calc ((n + k).factorial : ℝ)⁻¹ * ‖M ^ (n + k)‖
        ≤ (n.factorial : ℝ)⁻¹ * (‖M‖ ^ n * ‖M‖ ^ k) :=
          mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
      _ = (‖M‖ ^ n / (n.factorial : ℝ)) * ‖M‖ ^ k := by ring
  have hnsum : Summable (fun n : ℕ ↦ ‖(((n + k).factorial : ℝ)⁻¹ • M ^ (n + k))‖) :=
    ((Real.summable_pow_div_factorial ‖M‖).mul_right (‖M‖ ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm
  calc ‖NormedSpace.exp M - ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹ • M ^ i)‖
      = ‖∑' n : ℕ, (((n + k).factorial : ℝ)⁻¹ • M ^ (n + k))‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(((n + k).factorial : ℝ)⁻¹ • M ^ (n + k))‖ := norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' n : ℕ, (‖M‖ ^ n / (n.factorial : ℝ)) * ‖M‖ ^ k :=
        hnsum.tsum_le_tsum hterm ((Real.summable_pow_div_factorial ‖M‖).mul_right (‖M‖ ^ k))
    _ = (∑' n : ℕ, ‖M‖ ^ n / (n.factorial : ℝ)) * ‖M‖ ^ k := tsum_mul_right
    _ = Real.exp ‖M‖ * ‖M‖ ^ k := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem norm_exp_sub_quad_le (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖NormedSpace.exp M - (1 + M + (2⁻¹ : ℝ) • M ^ 2)‖ ≤ Real.exp ‖M‖ * ‖M‖ ^ 3 := by
  have hsum : (∑ i ∈ Finset.range 3, ((i.factorial : ℝ)⁻¹ • M ^ i)) =
      1 + M + (2⁻¹ : ℝ) • M ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [← hsum]
  exact norm_exp_sub_sum_le (by decide : 1 ≤ 3) M

private theorem norm_exp_sub_cubic_le (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖NormedSpace.exp M - (1 + M + (2⁻¹ : ℝ) • M ^ 2 + (6⁻¹ : ℝ) • M ^ 3)‖ ≤
      Real.exp ‖M‖ * ‖M‖ ^ 4 := by
  have hsum : (∑ i ∈ Finset.range 4, ((i.factorial : ℝ)⁻¹ • M ^ i)) =
      1 + M + (2⁻¹ : ℝ) • M ^ 2 + (6⁻¹ : ℝ) • M ^ 3 := by
    simp [Finset.sum_range_succ]
    norm_num
  rw [← hsum]
  exact norm_exp_sub_sum_le (by decide : 1 ≤ 4) M

private theorem mulVec_carUnitFour (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    (M *ᵥ carUnitFour) i = M i 3 := by
  simp [Matrix.mulVec, dotProduct, carUnitFour_apply]

private theorem continuous_matrix_mulVec {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {v : ℝ → Fin 4 → ℝ}
    (hA : Continuous A) (hv : Continuous v) : Continuous (fun s ↦ A s *ᵥ v s) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hterm : ∀ j : Fin 4, Continuous (fun s ↦ A s i j * v s j) := fun j ↦
    ((continuous_apply_apply i j).comp hA).mul ((continuous_apply j).comp hv)
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

private theorem isLevyProcess_zero_punit :
    IsLevyProcess (Measure.dirac PUnit.unit) (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ)) := by
  have h := isLevyProcess_mul_const (P := Measure.dirac PUnit.unit) (0 : ℝ)
  convert h using 1
  ext t w
  simp

end CounterexampleHelpers

/-! ### 4. Disproof of Literal Eq. (12): Piecewise-Constant CAR(4) Drift -/

section PiecewiseConstDisproof

private def pwAlpha2 : Fin 4 → ℝ :=
  ![345 / 100, 210 / 100, 56 / 100, 3 / 100]

private def pwAlpha (h s : ℝ) : Fin 4 → ℝ :=
  if s < h then table3Car4 else pwAlpha2

private def pwSol (h t : ℝ) : Fin 4 → ℝ :=
  if t ≤ h then
    NormedSpace.exp (t • carMatrix table3Car4) *ᵥ carUnitFour
  else
    NormedSpace.exp ((t - h) • carMatrix pwAlpha2) *ᵥ
      (NormedSpace.exp (h • carMatrix table3Car4) *ᵥ carUnitFour)

private theorem const_exp_integral_eq (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (a t : ℝ) :
    NormedSpace.exp ((t - a) • A) *ᵥ v =
      v + ∫ s in a..t, A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ v) := by
  have hsol := isLinearLevyOUSol_linearLevyOUSol (A := fun _ ↦ A) continuous_const
    (Z := (0 : ℝ → Fin 4 → ℝ)) (fun _ _ ↦ intervalIntegrable_const) v a
  rw [isLinearLevyOUSol_def] at hsol
  have ht := hsol t
  have hconst : ∀ s, linearLevyOUSol (fun _ ↦ A) 0 v a s = NormedSpace.exp ((s - a) • A) *ᵥ v := by
    intro s
    rw [linearLevyOUSol_const, matrixC1StieltjesIntegral_zero_right, Matrix.mulVec_zero, add_zero]
  simpa [hconst] using ht

private theorem continuous_exp_smul_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (a : ℝ) : Continuous (fun s : ℝ ↦ A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ v)) := by
  have h1 : Continuous (fun s : ℝ ↦ (s - a) • A) :=
    (continuous_id.sub continuous_const).smul continuous_const
  have h2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((s - a) • A)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp h1
  exact continuous_matrix_mulVec continuous_const (continuous_matrix_mulVec h2 continuous_const)

private theorem ae_ne_point (h : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ h := by
  rw [ae_iff]
  have hset : {s : ℝ | ¬ s ≠ h} = {h} := by ext s; simp
  rw [hset]
  exact Real.volume_singleton

private theorem isLinearLevyOUSol_pwSol {h : ℝ} (hh : 0 < h) :
    IsLinearLevyOUSol (fun s ↦ carMatrix (pwAlpha h s)) 0 carUnitFour 0 (pwSol h) := by
  rw [isLinearLevyOUSol_def]
  intro t
  simp only [Pi.zero_apply, sub_zero, add_zero]
  let A₁ := carMatrix table3Car4
  let A₂ := carMatrix pwAlpha2
  let f₁ : ℝ → Fin 4 → ℝ := fun s ↦ A₁ *ᵥ (NormedSpace.exp (s • A₁) *ᵥ carUnitFour)
  let f₂ : ℝ → Fin 4 → ℝ :=
    fun s ↦ A₂ *ᵥ (NormedSpace.exp ((s - h) • A₂) *ᵥ (NormedSpace.exp (h • A₁) *ᵥ carUnitFour))
  have hf₁_cont : Continuous f₁ := by
    simpa only [sub_zero] using continuous_exp_smul_mulVec A₁ carUnitFour 0
  have hf₂_cont : Continuous f₂ := continuous_exp_smul_mulVec A₂ _ h
  have hpiece1 : ∀ u, u ≤ h →
      (∫ s in (0 : ℝ)..u, carMatrix (pwAlpha h s) *ᵥ pwSol h s) = ∫ s in (0 : ℝ)..u, f₁ s := by
    intro u hu
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_point h] with s hs hmem
    have hslt : s < h := by
      rcases le_or_gt 0 u with h0u | hu0
      · rw [Set.uIoc_of_le h0u] at hmem
        exact lt_of_le_of_ne (hmem.2.trans hu) hs
      · rw [Set.uIoc_of_ge hu0.le] at hmem
        exact hmem.2.trans_lt hh
    simp only [pwAlpha, pwSol, f₁, A₁,
      ite_eq_left_iff.mpr fun hc ↦ absurd hslt hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hslt.le hc]
  by_cases ht : t ≤ h
  · rw [hpiece1 t ht]
    have hEq := const_exp_integral_eq A₁ carUnitFour 0 t
    simp only [sub_zero] at hEq
    rw [show pwSol h t = NormedSpace.exp (t • A₁) *ᵥ carUnitFour by
      simp only [pwSol, A₁, ite_eq_left_iff.mpr fun hc ↦ absurd ht hc]]
    exact hEq
  · have hht : h < t := lt_of_not_ge ht
    have hint1 : IntervalIntegrable (fun s ↦ carMatrix (pwAlpha h s) *ᵥ pwSol h s) volume 0 h := by
      refine hf₁_cont.intervalIntegrable 0 h |>.congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_ne_point h), ae_restrict_mem measurableSet_uIoc]
        with s hs hmem
      rw [Set.uIoc_of_le hh.le] at hmem
      have hslt : s < h := lt_of_le_of_ne hmem.2 hs
      simp only [pwAlpha, pwSol, f₁, A₁,
        ite_eq_left_iff.mpr fun hc ↦ absurd hslt hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hslt.le hc]
    have hint2 : IntervalIntegrable (fun s ↦ carMatrix (pwAlpha h s) *ᵥ pwSol h s) volume h t := by
      refine hf₂_cont.intervalIntegrable h t |>.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hmem
      rw [Set.uIoc_of_le hht.le] at hmem
      have hns1 : ¬ s < h := not_lt.mpr hmem.1.le
      have hns2 : ¬ s ≤ h := not_le.mpr hmem.1
      simp only [pwAlpha, pwSol, f₂, A₁, A₂,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hns1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hns2]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have h2 : (∫ s in h..t, carMatrix (pwAlpha h s) *ᵥ pwSol h s) = ∫ s in h..t, f₂ s := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun s hmem ↦ ?_
      rw [Set.uIoc_of_le hht.le] at hmem
      have hns1 : ¬ s < h := not_lt.mpr hmem.1.le
      have hns2 : ¬ s ≤ h := not_le.mpr hmem.1
      simp only [pwAlpha, pwSol, f₂, A₁, A₂,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hns1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hns2]
    rw [hsplit, hpiece1 h le_rfl, h2]
    have hEq1 := const_exp_integral_eq A₁ carUnitFour 0 h
    simp only [sub_zero] at hEq1
    have hEq2 := const_exp_integral_eq A₂ (NormedSpace.exp (h • A₁) *ᵥ carUnitFour) h t
    rw [show pwSol h t = NormedSpace.exp ((t - h) • A₂) *ᵥ
        (NormedSpace.exp (h • A₁) *ᵥ carUnitFour) by
          simp only [pwSol, A₁, A₂, ite_eq_right_iff.mpr fun hc ↦ absurd hc ht]]
    rw [← add_assoc, ← hEq1]
    exact hEq2

private theorem integral_pwAlpha_two_mul {h : ℝ} (hh : 0 < h) :
    (∫ s in (0 : ℝ)..(2 * h), carMatrix (pwAlpha h s)) =
      h • (carMatrix table3Car4 + carMatrix pwAlpha2) := by
  let _ : ENormedAddMonoid (Matrix (Fin 4) (Fin 4) ℝ) :=
    @NormedAddGroup.toENormedAddMonoid _ Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup
  let A₁ := carMatrix table3Car4
  let A₂ := carMatrix pwAlpha2
  have hint1 : IntervalIntegrable (fun s ↦ carMatrix (pwAlpha h s)) volume 0 h := by
    refine (intervalIntegrable_const (c := A₁)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_point h), ae_restrict_mem measurableSet_uIoc]
      with s hs hmem
    rw [Set.uIoc_of_le hh.le] at hmem
    have hslt : s < h := lt_of_le_of_ne hmem.2 hs
    simp only [pwAlpha, A₁, ite_eq_left_iff.mpr fun hc ↦ absurd hslt hc]
  have hint2 : IntervalIntegrable (fun s ↦ carMatrix (pwAlpha h s)) volume h (2 * h) := by
    refine (intervalIntegrable_const (c := A₂)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hns : ¬ s < h := not_lt.mpr hmem.1.le
    simp only [pwAlpha, A₂, ite_eq_right_iff.mpr fun hc ↦ absurd hc hns]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : (∫ s in (0 : ℝ)..h, carMatrix (pwAlpha h s)) = ∫ _ in (0 : ℝ)..h, A₁ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_point h] with s hs hmem
    rw [Set.uIoc_of_le hh.le] at hmem
    have hslt : s < h := lt_of_le_of_ne hmem.2 hs
    simp only [pwAlpha, A₁, ite_eq_left_iff.mpr fun hc ↦ absurd hslt hc]
  have h2 : (∫ s in h..(2 * h), carMatrix (pwAlpha h s)) = ∫ _ in h..(2 * h), A₂ := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hmem ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hns : ¬ s < h := not_lt.mpr hmem.1.le
    simp only [pwAlpha, A₂, ite_eq_right_iff.mpr fun hc ↦ absurd hc hns]
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, two_mul, add_sub_cancel_right, smul_add]
  rfl

private theorem commutator_pw_entry_two :
    (((carMatrix pwAlpha2 * carMatrix table3Car4 - carMatrix table3Car4 * carMatrix pwAlpha2) *ᵥ
      carUnitFour) 2) = 1 := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, mulVec_carUnitFour, mulVec_carUnitFour,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [carMatrix_apply, table3Car4_apply, pwAlpha2]
  norm_num

private theorem exists_h_pw_ne :
    ∃ h : ℝ, 0 < h ∧
      (NormedSpace.exp (h • carMatrix pwAlpha2) * NormedSpace.exp (h • carMatrix table3Car4)) *ᵥ
        carUnitFour ≠
      NormedSpace.exp (h • (carMatrix table3Car4 + carMatrix pwAlpha2)) *ᵥ carUnitFour := by
  let A₁ := carMatrix table3Car4
  let A₂ := carMatrix pwAlpha2
  let Q : Matrix (Fin 4) (Fin 4) ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun M h ↦ 1 + h • M + (2⁻¹ : ℝ) • (h • M) ^ 2
  let R : Matrix (Fin 4) (Fin 4) ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun M h ↦ NormedSpace.exp (h • M) - Q M h
  have hR_bound : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) {h : ℝ}, 0 ≤ h → h ≤ 1 →
      ‖R M h‖ ≤ (Real.exp ‖M‖ * ‖M‖ ^ 3) * h ^ 3 := by
    intro M h h0 h1
    have hnm : ‖h • M‖ = h * ‖M‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
    have hle : ‖h • M‖ ≤ ‖M‖ := by
      rw [hnm]
      nlinarith [norm_nonneg M]
    calc ‖R M h‖
        ≤ Real.exp ‖h • M‖ * ‖h • M‖ ^ 3 := norm_exp_sub_quad_le (h • M)
      _ ≤ Real.exp ‖M‖ * (h * ‖M‖) ^ 3 := by
          rw [hnm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rw [← hnm]; exact hle))
            (by positivity)
      _ = (Real.exp ‖M‖ * ‖M‖ ^ 3) * h ^ 3 := by ring
  have hQ_bound : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) {h : ℝ}, 0 ≤ h → h ≤ 1 →
      ‖Q M h‖ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ + ‖M‖ + (2⁻¹ : ℝ) * ‖M‖ ^ 2 := by
    intro M h h0 h1
    have hnm : ‖h • M‖ ≤ ‖M‖ := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg M]
    have hsq : ‖(h • M) ^ 2‖ ≤ ‖M‖ ^ 2 :=
      (norm_pow_le' (h • M) (by decide : 0 < 2)).trans (by nlinarith [norm_nonneg (h • M)])
    calc ‖Q M h‖
        ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℝ) + h • M‖ + ‖(2⁻¹ : ℝ) • (h • M) ^ 2‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ + ‖h • M‖ + (2⁻¹ : ℝ) * ‖(h • M) ^ 2‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ + ‖M‖ + (2⁻¹ : ℝ) * ‖M‖ ^ 2 := by linarith
  have hQ_alg : ∀ h : ℝ,
      Q A₂ h * Q A₁ h - Q (A₁ + A₂) h - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂) =
        h ^ 3 • ((2⁻¹ : ℝ) • (A₂ * A₁ * A₁ + A₂ * A₂ * A₁)) +
          h ^ 4 • ((4⁻¹ : ℝ) • (A₂ * A₂ * A₁ * A₁)) := by
    intro h
    simp only [Q, pow_two, mul_add, add_mul, mul_one, one_mul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
    module
  let B₁ := ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ + ‖A₁‖ + (2⁻¹ : ℝ) * ‖A₁‖ ^ 2
  let B₂ := ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ + ‖A₂‖ + (2⁻¹ : ℝ) * ‖A₂‖ ^ 2
  let K₁ := Real.exp ‖A₁‖ * ‖A₁‖ ^ 3
  let K₂ := Real.exp ‖A₂‖ * ‖A₂‖ ^ 3
  let K₁₂ := Real.exp ‖A₁ + A₂‖ * ‖A₁ + A₂‖ ^ 3
  let C : ℝ :=
    ‖(2⁻¹ : ℝ) • (A₂ * A₁ * A₁ + A₂ * A₂ * A₁)‖ +
      ‖(4⁻¹ : ℝ) • (A₂ * A₂ * A₁ * A₁)‖ +
      K₂ * B₁ + B₂ * K₁ + K₂ * K₁ + K₁₂
  have hC0 : 0 ≤ C := by positivity
  let h : ℝ := min 1 (1 / (4 * (C + 1)))
  have hh0 : 0 < h := lt_min zero_lt_one (by positivity)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhC : C * h < 1 / 2 := by
    have hle : h ≤ 1 / (4 * (C + 1)) := min_le_right _ _
    have hmul : C * h ≤ C / (4 * (C + 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hle hC0
    have hlt : C / (4 * (C + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hmul hlt
  refine ⟨h, hh0, fun heq ↦ ?_⟩
  let g := NormedSpace.exp (h • A₂) * NormedSpace.exp (h • A₁) - NormedSpace.exp (h • (A₁ + A₂))
  have hg_zero : g *ᵥ carUnitFour = 0 := by
    rw [Matrix.sub_mulVec, sub_eq_zero]
    exact heq
  have hg_split :
      g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂) =
        (Q A₂ h * Q A₁ h - Q (A₁ + A₂) h - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)) +
          R A₂ h * Q A₁ h + Q A₂ h * R A₁ h + R A₂ h * R A₁ h - R (A₁ + A₂) h := by
    have he1 : NormedSpace.exp (h • A₁) = Q A₁ h + R A₁ h := by dsimp only [R]; abel
    have he2 : NormedSpace.exp (h • A₂) = Q A₂ h + R A₂ h := by dsimp only [R]; abel
    have he12 : NormedSpace.exp (h • (A₁ + A₂)) = Q (A₁ + A₂) h + R (A₁ + A₂) h := by
      dsimp only [R]; abel
    simp only [g, he1, he2, he12, add_mul, mul_add]
    abel
  have hnorm_g : ‖g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)‖ ≤ C * h ^ 3 := by
    rw [hg_split, hQ_alg h]
    have h4le3 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hh0.le 2, pow_nonneg hh0.le 3]
    have h6le3 : h ^ 3 * h ^ 3 ≤ h ^ 3 := by
      nlinarith [pow_nonneg hh0.le 3, pow_le_one₀ hh0.le hh1 (n := 3)]
    have hR1 := hR_bound A₁ hh0.le hh1
    have hR2 := hR_bound A₂ hh0.le hh1
    have hR12 := hR_bound (A₁ + A₂) hh0.le hh1
    have hQ1 := hQ_bound A₁ hh0.le hh1
    have hQ2 := hQ_bound A₂ hh0.le hh1
    let U₁ := h ^ 3 • ((2⁻¹ : ℝ) • (A₂ * A₁ * A₁ + A₂ * A₂ * A₁))
    let U₂ := h ^ 4 • ((4⁻¹ : ℝ) • (A₂ * A₂ * A₁ * A₁))
    have hT1 : ‖U₁‖ = ‖(2⁻¹ : ℝ) • (A₂ * A₁ * A₁ + A₂ * A₂ * A₁)‖ * h ^ 3 := by
      dsimp only [U₁]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh0.le 3), mul_comm]
    have hT2 : ‖U₂‖ ≤ ‖(4⁻¹ : ℝ) • (A₂ * A₂ * A₁ * A₁)‖ * h ^ 3 := by
      dsimp only [U₂]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh0.le 4), mul_comm]
      exact mul_le_mul_of_nonneg_left h4le3 (norm_nonneg _)
    have hT3 : ‖R A₂ h * Q A₁ h‖ ≤ (K₂ * B₁) * h ^ 3 := by
      calc ‖R A₂ h * Q A₁ h‖
          ≤ ‖R A₂ h‖ * ‖Q A₁ h‖ := norm_mul_le _ _
        _ ≤ (K₂ * h ^ 3) * B₁ := mul_le_mul hR2 hQ1 (norm_nonneg _) (by positivity)
        _ = (K₂ * B₁) * h ^ 3 := by ring
    have hT4 : ‖Q A₂ h * R A₁ h‖ ≤ (B₂ * K₁) * h ^ 3 := by
      calc ‖Q A₂ h * R A₁ h‖
          ≤ ‖Q A₂ h‖ * ‖R A₁ h‖ := norm_mul_le _ _
        _ ≤ B₂ * (K₁ * h ^ 3) := mul_le_mul hQ2 hR1 (norm_nonneg _) (by positivity)
        _ = (B₂ * K₁) * h ^ 3 := by ring
    have hT5 : ‖R A₂ h * R A₁ h‖ ≤ (K₂ * K₁) * h ^ 3 := by
      calc ‖R A₂ h * R A₁ h‖
          ≤ ‖R A₂ h‖ * ‖R A₁ h‖ := norm_mul_le _ _
        _ ≤ (K₂ * h ^ 3) * (K₁ * h ^ 3) := mul_le_mul hR2 hR1 (norm_nonneg _) (by positivity)
        _ = (K₂ * K₁) * (h ^ 3 * h ^ 3) := by ring
        _ ≤ (K₂ * K₁) * h ^ 3 := mul_le_mul_of_nonneg_left h6le3 (by positivity)
    have htri : ‖(U₁ + U₂) + R A₂ h * Q A₁ h + Q A₂ h * R A₁ h + R A₂ h * R A₁ h -
          R (A₁ + A₂) h‖ ≤
        ‖U₁‖ + ‖U₂‖ + ‖R A₂ h * Q A₁ h‖ + ‖Q A₂ h * R A₁ h‖ + ‖R A₂ h * R A₁ h‖ +
          ‖R (A₁ + A₂) h‖ := by
      linarith [
        norm_sub_le ((U₁ + U₂) + R A₂ h * Q A₁ h + Q A₂ h * R A₁ h + R A₂ h * R A₁ h)
          (R (A₁ + A₂) h),
        norm_add_le ((U₁ + U₂) + R A₂ h * Q A₁ h + Q A₂ h * R A₁ h) (R A₂ h * R A₁ h),
        norm_add_le ((U₁ + U₂) + R A₂ h * Q A₁ h) (Q A₂ h * R A₁ h),
        norm_add_le (U₁ + U₂) (R A₂ h * Q A₁ h),
        norm_add_le U₁ U₂]
    have hsum : C * h ^ 3 =
        ‖(2⁻¹ : ℝ) • (A₂ * A₁ * A₁ + A₂ * A₂ * A₁)‖ * h ^ 3 +
          ‖(4⁻¹ : ℝ) • (A₂ * A₂ * A₁ * A₁)‖ * h ^ 3 +
          (K₂ * B₁) * h ^ 3 + (B₂ * K₁) * h ^ 3 + (K₂ * K₁) * h ^ 3 + K₁₂ * h ^ 3 := by
      dsimp only [C]; ring
    change ‖(U₁ + U₂) + R A₂ h * Q A₁ h + Q A₂ h * R A₁ h + R A₂ h * R A₁ h -
        R (A₁ + A₂) h‖ ≤ C * h ^ 3
    linarith
  have hvec : ‖((g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)) *ᵥ carUnitFour) 2‖ ≤
      C * h ^ 3 := by
    calc ‖((g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)) *ᵥ carUnitFour) 2‖
        ≤ ‖(g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)) *ᵥ carUnitFour‖ :=
          norm_le_pi_norm _ 2
      _ ≤ ‖g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)‖ * ‖carUnitFour‖ :=
          Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (C * h ^ 3) * 1 := mul_le_mul hnorm_g norm_carUnitFour_le_one (norm_nonneg _)
          (by positivity)
      _ = C * h ^ 3 := mul_one _
  have hentry : ((g - ((1 / 2 : ℝ) * h ^ 2) • (A₂ * A₁ - A₁ * A₂)) *ᵥ carUnitFour) 2 =
      -((1 / 2 : ℝ) * h ^ 2) := by
    rw [Matrix.sub_mulVec, hg_zero, zero_sub, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, commutator_pw_entry_two]
    ring
  rw [hentry, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at hvec
  have hlt : C * h ^ 3 < (1 / 2 : ℝ) * h ^ 2 := by
    have hsq : 0 < h ^ 2 := sq_pos_of_pos hh0
    have : C * h ^ 3 = (C * h) * h ^ 2 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hhC hsq
  linarith

/-- **Disproof of literal Eq. (12) for a piecewise-constant CAR(4) drift**:
under all standing assumptions of Section 2.2 (genuine probability space, Lévy driver `L`,
smooth strictly positive volatility `σ`, strictly positive Hurwitz-stable 2-step
piecewise-constant CAR(4) parameters `α`, and non-zero initial state `x₀`), the unique global
solution `X` of Eq. (10) disagrees with the literal Eq. (12) formula `claimedEq12Formula` at a
positive time `t > 0`. -/
theorem disproof_theorem_vectorial_OU_4_piecewiseConst :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (L : ℝ → Ω → ℝ) (σ : ℝ → ℝ) (α : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ)
      (X : ℝ → Fin 4 → ℝ),
      IsProbabilityMeasure P ∧
      IsLevyProcess P L ∧
      ContDiff ℝ ⊤ σ ∧
      (∀ s, 0 < σ s) ∧
      (∃ h : ℝ, 0 < h ∧ ∀ s, α s =
        if s < h then table3Car4 else ![345 / 100, 210 / 100, 56 / 100, 3 / 100]) ∧
      (∀ s k, 0 < α s k) ∧
      (∀ s, (carMatrix (α s)).IsHurwitzStable) ∧
      x₀ ≠ 0 ∧
      (∀ w, IsLinearLevyOUSol (fun s ↦ carMatrix (α s))
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) (fun u ↦ L u w) 0 s)
        x₀ 0 X) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ w,
        X t ≠ claimedEq12Formula α
          (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) (fun u ↦ L u w) 0 s)
          x₀ t := by
  obtain ⟨h, hh, hne⟩ := exists_h_pw_ne
  refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit,
    fun _ _ ↦ 0, fun _ ↦ 1, pwAlpha h, carUnitFour, pwSol h,
    inferInstance, isLevyProcess_zero_punit, contDiff_const, fun _ ↦ zero_lt_one,
    ⟨h, hh, fun _ ↦ rfl⟩, ?_, ?_, carUnitFour_ne_zero, ?_, 2 * h, by linarith, ?_⟩
  · intro s k
    dsimp only [pwAlpha, pwAlpha2]
    split_ifs <;> fin_cases k <;> norm_num [table3Car4_apply]
  · intro s
    dsimp only [pwAlpha, pwAlpha2]
    split_ifs
    · rw [table3Car4_def]
      exact isHurwitzStable_carMatrix_perturbed (by norm_num) (by norm_num)
    · exact isHurwitzStable_carMatrix_perturbed (by norm_num) (by norm_num)
  · intro _
    have hZ : (fun s ↦ itoLevyC1Integral (fun u ↦ (1 : ℝ) • carUnitFour)
        (fun _ ↦ (0 : ℝ)) 0 s) = 0 := by
      ext s i
      simp [itoLevyC1Integral_zero_driver]
    rw [hZ]
    exact isLinearLevyOUSol_pwSol hh
  · intro _
    have hZ : (fun s ↦ itoLevyC1Integral (fun u ↦ (1 : ℝ) • carUnitFour)
        (fun _ ↦ (0 : ℝ)) 0 s) = 0 := by
      ext s i
      simp [itoLevyC1Integral_zero_driver]
    rw [hZ, claimedEq12Formula_zero_driver, integral_pwAlpha_two_mul hh]
    have hsol2h : pwSol h (2 * h) =
        (NormedSpace.exp (h • carMatrix pwAlpha2) * NormedSpace.exp (h • carMatrix table3Car4)) *ᵥ
          carUnitFour := by
      have hnot : ¬ (2 * h ≤ h) := by linarith
      rw [pwSol, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
        show 2 * h - h = h by ring, Matrix.mulVec_mulVec]
    rw [hsol2h]
    exact hne

end PiecewiseConstDisproof

/-! ### 5. Disproof of Literal Eq. (12): `C^∞` Smooth CAR(4) Drift -/

section SmoothDisproof

private def smoothAlpha (s : ℝ) : Fin 4 → ℝ :=
  ![table3Car4 0 + (1 / 2 : ℝ) * Real.sin s, table3Car4 1, table3Car4 2, table3Car4 3]

private def smoothE : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 3 ∧ j = 3 then -(1 / 2 : ℝ) else 0

private theorem smoothAlpha_contDiff : ContDiff ℝ ⊤ smoothAlpha := by
  refine contDiff_pi.mpr fun k ↦ ?_
  fin_cases k
  · simpa [smoothAlpha] using contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  · simpa [smoothAlpha] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ table3Car4 1))
  · simpa [smoothAlpha] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ table3Car4 2))
  · simpa [smoothAlpha] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ table3Car4 3))

private theorem smoothAlpha_pos (s : ℝ) (k : Fin 4) : 0 < smoothAlpha s k := by
  have hsin := Real.neg_one_le_sin s
  fin_cases k
  · simp only [smoothAlpha, table3Car4_apply, Fin.zero_eta, Matrix.cons_val_zero]
    linarith
  · simp [smoothAlpha, table3Car4_apply]
  · simp [smoothAlpha, table3Car4_apply]
  · simp [smoothAlpha, table3Car4_apply]

private theorem smoothAlpha_isHurwitzStable (s : ℝ) :
    (carMatrix (smoothAlpha s)).IsHurwitzStable := by
  have h1 := Real.neg_one_le_sin s
  have h2 := Real.sin_le_one s
  have heq : smoothAlpha s =
      ![table3Car4 0 + (1 / 2 : ℝ) * Real.sin s, 210 / 100, 56 / 100, 3 / 100] := by
    ext k
    fin_cases k <;> simp [smoothAlpha, table3Car4_apply]
  rw [heq]
  have h0 : table3Car4 0 = (245 / 100 : ℝ) := by simp [table3Car4_apply]
  exact isHurwitzStable_carMatrix_perturbed (by linarith) (by linarith)

private theorem carMatrix_smoothAlpha_eq (s : ℝ) :
    carMatrix (smoothAlpha s) = carMatrix table3Car4 + Real.sin s • smoothE := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smoothAlpha, smoothE, carMatrix_apply, Fin.rev]
  ring

private theorem integral_carMatrix_smoothAlpha (t : ℝ) :
    (∫ s in (0 : ℝ)..t, carMatrix (smoothAlpha s)) =
      t • carMatrix table3Car4 + (1 - Real.cos t) • smoothE := by
  let _ : ENormedAddMonoid (Matrix (Fin 4) (Fin 4) ℝ) :=
    @NormedAddGroup.toENormedAddMonoid _ Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup
  simp_rw [carMatrix_smoothAlpha_eq]
  have hsin_int : IntervalIntegrable (fun s : ℝ ↦ Real.sin s • smoothE) volume 0 t :=
    (Real.continuous_sin.smul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add intervalIntegrable_const hsin_int,
    intervalIntegral.integral_const, sub_zero,
    intervalIntegral.integral_smul_const, integral_sin, Real.cos_zero]

private theorem one_sub_cos_le_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : (∫ s in (0 : ℝ)..t, Real.sin s) ≤ ∫ s in (0 : ℝ)..t, s :=
    intervalIntegral.integral_mono_on ht (Real.continuous_sin.intervalIntegrable 0 t)
      (continuous_id.intervalIntegrable 0 t) fun s hs ↦ Real.sin_le hs.1
  rw [integral_sin, Real.cos_zero] at h1
  have h2 : (∫ s in (0 : ℝ)..t, s) = t ^ 2 / 2 := by
    rw [integral_id]
    ring
  linarith

private theorem sub_sin_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
  have heq : (∫ u in (0 : ℝ)..t, (1 - Real.cos u)) = t - Real.sin t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable 0 t),
      intervalIntegral.integral_const, integral_cos, Real.sin_zero]
    simp
  have hlo : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..t, (1 - Real.cos u) := by
    have h0 := intervalIntegral.integral_mono_on ht
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 t)
      fun u _ ↦ sub_nonneg.mpr (Real.cos_le_one u)
    simpa using h0
  have hhi : (∫ u in (0 : ℝ)..t, (1 - Real.cos u)) ≤ ∫ u in (0 : ℝ)..t, u ^ 2 / 2 :=
    intervalIntegral.integral_mono_on ht
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 t)
      (((continuous_pow 2).div_const 2).intervalIntegrable 0 t)
      fun u hu ↦ one_sub_cos_le_sq_div_two hu.1
  have hrhs : (∫ u in (0 : ℝ)..t, u ^ 2 / 2) = t ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  exact ⟨by linarith, by linarith⟩

private theorem sq_div_two_sub_one_sub_cos_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t ^ 2 / 2 - (1 - Real.cos t) ∧ t ^ 2 / 2 - (1 - Real.cos t) ≤ t ^ 4 / 24 := by
  have hcont_id : Continuous (fun u : ℝ ↦ u) := continuous_id
  have heq : (∫ u in (0 : ℝ)..t, (u - Real.sin u)) = t ^ 2 / 2 - (1 - Real.cos t) := by
    rw [intervalIntegral.integral_sub (hcont_id.intervalIntegrable 0 t)
      (Real.continuous_sin.intervalIntegrable 0 t), integral_sin, Real.cos_zero]
    have hp : (∫ u in (0 : ℝ)..t, u) = t ^ 2 / 2 := by
      rw [integral_id]
      ring
    rw [hp]
  have hlo : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..t, (u - Real.sin u) := by
    have h0 := intervalIntegral.integral_mono_on ht
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      ((hcont_id.sub Real.continuous_sin).intervalIntegrable 0 t)
      fun u hu ↦ (sub_sin_bounds hu.1).1
    simpa using h0
  have hhi : (∫ u in (0 : ℝ)..t, (u - Real.sin u)) ≤ ∫ u in (0 : ℝ)..t, u ^ 3 / 6 :=
    intervalIntegral.integral_mono_on ht
      ((hcont_id.sub Real.continuous_sin).intervalIntegrable 0 t)
      (((continuous_pow 3).div_const 6).intervalIntegrable 0 t)
      fun u hu ↦ (sub_sin_bounds hu.1).2
  have hrhs : (∫ u in (0 : ℝ)..t, u ^ 3 / 6) = t ^ 4 / 24 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  exact ⟨by linarith, by linarith⟩

private def smoothQExp (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A₀ := carMatrix table3Car4
  let E := smoothE
  1 + t • A₀ + (t ^ 2 / 2) • (A₀ * A₀ + E) +
    t ^ 3 • ((6⁻¹ : ℝ) • (A₀ * A₀ * A₀) + (4⁻¹ : ℝ) • (A₀ * E + E * A₀))

private theorem exists_smooth_exp_quartic_bound :
    ∃ C ≥ 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (smoothAlpha s)) - smoothQExp t‖ ≤
        C * t ^ 4 := by
  let A₀ := carMatrix table3Car4
  let E := smoothE
  let M : ℝ := ‖A₀‖ + ‖E‖
  have hM0 : 0 ≤ M := by positivity
  let R₁ := Real.exp M * M ^ 4
  let R₂ := (‖E‖ / 24) * (1 + M + (2⁻¹ : ℝ) * M ^ 2)
  let W₄ := (8⁻¹ : ℝ) • (E * E) + (12⁻¹ : ℝ) • (A₀ * A₀ * E + A₀ * E * A₀ + E * A₀ * A₀)
  let W₅ := (24⁻¹ : ℝ) • (A₀ * E * E + E * A₀ * E + E * E * A₀)
  let W₆ := (48⁻¹ : ℝ) • (E * E * E)
  let C : ℝ := R₁ + R₂ + ‖W₄‖ + ‖W₅‖ + ‖W₆‖
  refine ⟨C, by positivity, fun t ht0 ht1 ↦ ?_⟩
  rw [integral_carMatrix_smoothAlpha t]
  let B := t • A₀ + (1 - Real.cos t) • E
  let B₀ := t • A₀ + (t ^ 2 / 2) • E
  let P3 : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun X ↦ 1 + X + (2⁻¹ : ℝ) • X ^ 2 + (6⁻¹ : ℝ) • X ^ 3
  have hcos_nonneg : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hcos_le : 1 - Real.cos t ≤ t := by
    have := one_sub_cos_le_sq_div_two ht0
    nlinarith
  have hB_norm : ‖B‖ ≤ M * t := by
    calc ‖B‖
        ≤ ‖t • A₀‖ + ‖(1 - Real.cos t) • E‖ := norm_add_le _ _
      _ = t * ‖A₀‖ + (1 - Real.cos t) * ‖E‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg hcos_nonneg]
      _ ≤ t * ‖A₀‖ + t * ‖E‖ := by nlinarith [norm_nonneg E]
      _ = M * t := by dsimp only [M]; ring
  have hB_leM : ‖B‖ ≤ M := hB_norm.trans (by nlinarith)
  have hB0_leM : ‖B₀‖ ≤ M := by
    have hsq : t ^ 2 / 2 ≤ 1 := by nlinarith
    calc ‖B₀‖
        ≤ ‖t • A₀‖ + ‖(t ^ 2 / 2) • E‖ := norm_add_le _ _
      _ = t * ‖A₀‖ + (t ^ 2 / 2) * ‖E‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 * ‖A₀‖ + 1 * ‖E‖ := by nlinarith [norm_nonneg A₀, norm_nonneg E]
      _ = M := by dsimp only [M]; ring
  have hpiece1 : ‖NormedSpace.exp B - P3 B‖ ≤ R₁ * t ^ 4 := by
    calc ‖NormedSpace.exp B - P3 B‖
        ≤ Real.exp ‖B‖ * ‖B‖ ^ 4 := norm_exp_sub_cubic_le B
      _ ≤ Real.exp M * (M * t) ^ 4 :=
          mul_le_mul (Real.exp_le_exp.mpr hB_leM)
            (pow_le_pow_left₀ (norm_nonneg B) hB_norm 4)
            (by positivity) (by positivity)
      _ = R₁ * t ^ 4 := by dsimp only [R₁]; ring
  have hΔ : ‖B - B₀‖ ≤ (‖E‖ / 24) * t ^ 4 := by
    have hdiff : B - B₀ = -((t ^ 2 / 2 - (1 - Real.cos t)) • E) := by
      dsimp only [B, B₀]
      module
    have hb := sq_div_two_sub_one_sub_cos_bounds ht0
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hb.1]
    calc (t ^ 2 / 2 - (1 - Real.cos t)) * ‖E‖
        ≤ (t ^ 4 / 24) * ‖E‖ := mul_le_mul_of_nonneg_right hb.2 (norm_nonneg E)
      _ = (‖E‖ / 24) * t ^ 4 := by ring
  have hpiece2 : ‖P3 B - P3 B₀‖ ≤ R₂ * t ^ 4 := by
    have hsq_id : B ^ 2 - B₀ ^ 2 = (B - B₀) * B + B₀ * (B - B₀) := by
      simp only [pow_two, sub_mul, mul_sub]; abel
    have hcu_id : B ^ 3 - B₀ ^ 3 =
        (B - B₀) * B ^ 2 + B₀ * (B - B₀) * B + B₀ ^ 2 * (B - B₀) := by
      simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, mul_assoc]; abel
    have hsq_n : ‖B ^ 2 - B₀ ^ 2‖ ≤ ‖B - B₀‖ * (2 * M) := by
      rw [hsq_id]
      calc ‖(B - B₀) * B + B₀ * (B - B₀)‖
          ≤ ‖(B - B₀) * B‖ + ‖B₀ * (B - B₀)‖ := norm_add_le _ _
        _ ≤ ‖B - B₀‖ * ‖B‖ + ‖B₀‖ * ‖B - B₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖B - B₀‖ * M + M * ‖B - B₀‖ := by nlinarith [norm_nonneg (B - B₀)]
        _ = ‖B - B₀‖ * (2 * M) := by ring
    have hcu_n : ‖B ^ 3 - B₀ ^ 3‖ ≤ ‖B - B₀‖ * (3 * M ^ 2) := by
      rw [hcu_id]
      have hBsq : ‖B ^ 2‖ ≤ M ^ 2 :=
        (norm_pow_le' B (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg B) hB_leM 2)
      have hB0sq : ‖B₀ ^ 2‖ ≤ M ^ 2 :=
        (norm_pow_le' B₀ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg B₀) hB0_leM 2)
      calc ‖(B - B₀) * B ^ 2 + B₀ * (B - B₀) * B + B₀ ^ 2 * (B - B₀)‖
          ≤ ‖(B - B₀) * B ^ 2‖ + ‖B₀ * (B - B₀) * B‖ + ‖B₀ ^ 2 * (B - B₀)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖B - B₀‖ * ‖B ^ 2‖ + ‖B₀‖ * ‖B - B₀‖ * ‖B‖ + ‖B₀ ^ 2‖ * ‖B - B₀‖ := by
            gcongr
            · exact norm_mul_le _ _
            · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
            · exact norm_mul_le _ _
        _ ≤ ‖B - B₀‖ * M ^ 2 + M * ‖B - B₀‖ * M + M ^ 2 * ‖B - B₀‖ := by
            have hmid : ‖B₀‖ * ‖B - B₀‖ * ‖B‖ ≤ M * ‖B - B₀‖ * M := by
              have h1 : ‖B₀‖ * ‖B - B₀‖ ≤ M * ‖B - B₀‖ :=
                mul_le_mul_of_nonneg_right hB0_leM (norm_nonneg _)
              exact mul_le_mul h1 hB_leM (norm_nonneg _) (by positivity)
            nlinarith [norm_nonneg (B - B₀)]
        _ = ‖B - B₀‖ * (3 * M ^ 2) := by ring
    have hPdiff : P3 B - P3 B₀ =
        (B - B₀) + (2⁻¹ : ℝ) • (B ^ 2 - B₀ ^ 2) + (6⁻¹ : ℝ) • (B ^ 3 - B₀ ^ 3) := by
      dsimp only [P3]; module
    rw [hPdiff]
    calc ‖(B - B₀) + (2⁻¹ : ℝ) • (B ^ 2 - B₀ ^ 2) + (6⁻¹ : ℝ) • (B ^ 3 - B₀ ^ 3)‖
        ≤ ‖B - B₀‖ + ‖(2⁻¹ : ℝ) • (B ^ 2 - B₀ ^ 2)‖ + ‖(6⁻¹ : ℝ) • (B ^ 3 - B₀ ^ 3)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖B - B₀‖ + (2⁻¹ : ℝ) * ‖B ^ 2 - B₀ ^ 2‖ + (6⁻¹ : ℝ) * ‖B ^ 3 - B₀ ^ 3‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
            Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖B - B₀‖ * (1 + M + (2⁻¹ : ℝ) * M ^ 2) := by linarith
      _ ≤ ((‖E‖ / 24) * t ^ 4) * (1 + M + (2⁻¹ : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_right hΔ (by positivity)
      _ = R₂ * t ^ 4 := by dsimp only [R₂]; ring
  have hpiece3 : ‖P3 B₀ - smoothQExp t‖ ≤ (‖W₄‖ + ‖W₅‖ + ‖W₆‖) * t ^ 4 := by
    have halg : P3 B₀ - smoothQExp t = t ^ 4 • W₄ + t ^ 5 • W₅ + t ^ 6 • W₆ := by
      dsimp only [P3, B₀, smoothQExp, W₄, W₅, W₆]
      simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_smul, mul_assoc]
      module
    rw [halg]
    have h5le4 : t ^ 5 ≤ t ^ 4 := by nlinarith [pow_nonneg ht0 4]
    have h6le4 : t ^ 6 ≤ t ^ 4 := by nlinarith [pow_nonneg ht0 4, pow_nonneg ht0 5]
    calc ‖t ^ 4 • W₄ + t ^ 5 • W₅ + t ^ 6 • W₆‖
        ≤ ‖t ^ 4 • W₄‖ + ‖t ^ 5 • W₅‖ + ‖t ^ 6 • W₆‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = t ^ 4 * ‖W₄‖ + t ^ 5 * ‖W₅‖ + t ^ 6 * ‖W₆‖ := by
          rw [norm_smul (t ^ 4) W₄, norm_smul (t ^ 5) W₅, norm_smul (t ^ 6) W₆,
            Real.norm_of_nonneg (pow_nonneg ht0 4),
            Real.norm_of_nonneg (pow_nonneg ht0 5), Real.norm_of_nonneg (pow_nonneg ht0 6)]
      _ ≤ t ^ 4 * ‖W₄‖ + t ^ 4 * ‖W₅‖ + t ^ 4 * ‖W₆‖ := by
          nlinarith [norm_nonneg W₅, norm_nonneg W₆]
      _ = (‖W₄‖ + ‖W₅‖ + ‖W₆‖) * t ^ 4 := by ring
  have hsplit : NormedSpace.exp B - smoothQExp t =
      (NormedSpace.exp B - P3 B) + (P3 B - P3 B₀) + (P3 B₀ - smoothQExp t) := by abel
  rw [hsplit]
  calc ‖(NormedSpace.exp B - P3 B) + (P3 B - P3 B₀) + (P3 B₀ - smoothQExp t)‖
      ≤ ‖NormedSpace.exp B - P3 B‖ + ‖P3 B - P3 B₀‖ + ‖P3 B₀ - smoothQExp t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ R₁ * t ^ 4 + R₂ * t ^ 4 + (‖W₄‖ + ‖W₅‖ + ‖W₆‖) * t ^ 4 := by linarith
    _ = C * t ^ 4 := by dsimp only [C]; ring

private def smoothPX (t : ℝ) : Fin 4 → ℝ :=
  let A₀ := carMatrix table3Car4
  let E := smoothE
  carUnitFour + t • (A₀ *ᵥ carUnitFour) + (t ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ carUnitFour) +
    t ^ 3 • (((6⁻¹ : ℝ) • (A₀ * A₀ * A₀) + (6⁻¹ : ℝ) • (A₀ * E) +
      (3⁻¹ : ℝ) • (E * A₀)) *ᵥ carUnitFour)

private theorem exists_smooth_sol_quartic_bound :
    ∃ C ≥ 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖linearLevyOUSol (fun s ↦ carMatrix (smoothAlpha s)) 0 carUnitFour 0 t - smoothPX t‖ ≤
        C * t ^ 4 := by
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ carMatrix (smoothAlpha s)
  let A₀ := carMatrix table3Car4
  let E := smoothE
  let x₀ := carUnitFour
  let X : ℝ → Fin 4 → ℝ := linearLevyOUSol A 0 x₀ 0
  have hA_cont : Continuous A := continuous_carMatrix_comp smoothAlpha_contDiff.continuous
  have hX_sol : ∀ t, X t = x₀ + ∫ s in (0 : ℝ)..t, A s *ᵥ X s := by
    have hsol := isLinearLevyOUSol_linearLevyOUSol hA_cont
      (Z := (0 : ℝ → Fin 4 → ℝ)) (fun _ _ ↦ intervalIntegrable_const) x₀ 0
    rw [isLinearLevyOUSol_def] at hsol
    intro t
    simpa using hsol t
  have hX_eq_prop : X = fun t ↦ TauCeti.linearPropagator A t 0 *ᵥ x₀ := by
    funext t
    simp [X, linearLevyOUSol_def]
  have hX_cont : Continuous X := by
    rw [hX_eq_prop]
    exact continuous_matrix_mulVec
      ((TauCeti.continuous_linearPropagator hA_cont).comp (continuous_id.prodMk continuous_const))
      continuous_const
  have hAX_int : ∀ a b, IntervalIntegrable (fun s ↦ A s *ᵥ X s) volume a b :=
    fun a b ↦ (continuous_matrix_mulVec hA_cont hX_cont).intervalIntegrable a b
  obtain ⟨MX, hMX_bound⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hX_cont.continuousOn
  let M_X : ℝ := max MX 0
  have hMX0 : 0 ≤ M_X := le_max_right _ _
  have hX_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ M_X := fun s hs ↦
    (hMX_bound s hs).trans (le_max_left _ _)
  let M_A : ℝ := ‖A₀‖ + ‖E‖
  have hMA0 : 0 ≤ M_A := by positivity
  have hA_le : ∀ s : ℝ, ‖A s‖ ≤ M_A := by
    intro s
    rw [show A s = A₀ + Real.sin s • E from carMatrix_smoothAlpha_eq s]
    calc ‖A₀ + Real.sin s • E‖
        ≤ ‖A₀‖ + ‖Real.sin s • E‖ := norm_add_le _ _
      _ = ‖A₀‖ + |Real.sin s| * ‖E‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖A₀‖ + 1 * ‖E‖ := by nlinarith [Real.abs_sin_le_one s, norm_nonneg E]
      _ = M_A := by dsimp only [M_A]; ring
  let P₁ : ℝ → Fin 4 → ℝ := fun t ↦ x₀ + t • (A₀ *ᵥ x₀)
  let P₂ : ℝ → Fin 4 → ℝ := fun t ↦ P₁ t + (t ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀)
  -- Step 0: ‖X t - x₀‖ ≤ C₁ * t
  let C₁ : ℝ := M_A * M_X
  have hC1 : ∀ t, 0 ≤ t → t ≤ 1 → ‖X t - x₀‖ ≤ C₁ * t := by
    intro t ht0 ht1
    rw [hX_sol t, add_sub_cancel_left]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖A s *ᵥ X s‖ ≤ C₁ := by
      intro s hs
      rw [Set.uIoc_of_le ht0] at hs
      calc ‖A s *ᵥ X s‖
          ≤ ‖A s‖ * ‖X s‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ M_A * M_X := mul_le_mul (hA_le s) (hX_le s ⟨hs.1.le, hs.2.trans ht1⟩)
            (norm_nonneg _) hMA0
    simpa [sub_zero, abs_of_nonneg ht0] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  -- Step 1: ‖X t - P₁ t‖ ≤ C₂ * t ^ 2
  let K₂ : ℝ := M_A * C₁ + ‖E‖ * ‖x₀‖
  let C₂ : ℝ := K₂ / 2
  have hC2 : ∀ t, 0 ≤ t → t ≤ 1 → ‖X t - P₁ t‖ ≤ C₂ * t ^ 2 := by
    intro t ht0 ht1
    have hdiff : X t - P₁ t = ∫ s in (0 : ℝ)..t, (A s *ᵥ X s - A₀ *ᵥ x₀) := by
      rw [hX_sol t, intervalIntegral.integral_sub (hAX_int 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
      dsimp only [P₁]
      abel
    rw [hdiff]
    have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖A s *ᵥ X s - A₀ *ᵥ x₀‖ ≤ K₂ * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2.trans ht1
      have hid : A s *ᵥ X s - A₀ *ᵥ x₀ = A s *ᵥ (X s - x₀) + (Real.sin s • E) *ᵥ x₀ := by
        rw [Matrix.mulVec_sub, show A s = A₀ + Real.sin s • E from carMatrix_smoothAlpha_eq s]
        simp only [Matrix.add_mulVec]
        abel
      rw [hid]
      have hsin : |Real.sin s| ≤ s := by
        simpa [abs_of_nonneg hs0] using Real.abs_sin_le_abs (x := s)
      calc ‖A s *ᵥ (X s - x₀) + (Real.sin s • E) *ᵥ x₀‖
          ≤ ‖A s *ᵥ (X s - x₀)‖ + ‖(Real.sin s • E) *ᵥ x₀‖ := norm_add_le _ _
        _ ≤ ‖A s‖ * ‖X s - x₀‖ + ‖Real.sin s • E‖ * ‖x₀‖ :=
            add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _)
        _ ≤ M_A * (C₁ * s) + (s * ‖E‖) * ‖x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul (hA_le s) (hC1 s hs0 hs1) (norm_nonneg _) hMA0)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsin (norm_nonneg E)) (norm_nonneg x₀))
        _ = K₂ * s := by dsimp only [K₂]; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le ht0
      (Filter.Eventually.of_forall hbd)
      ((continuous_const.mul (continuous_id : Continuous fun s : ℝ ↦ s)).intervalIntegrable
        (μ := volume) 0 t)
    have hrhs : (∫ s in (0 : ℝ)..t, K₂ * s) = C₂ * t ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      dsimp only [C₂]
      ring
    linarith
  -- Step 2: ‖X t - P₂ t‖ ≤ C₃ * t ^ 3
  let K₃ : ℝ := M_A * C₂ + ‖E‖ * ‖A₀ *ᵥ x₀‖ + (‖E‖ * ‖x₀‖) / 6
  let C₃ : ℝ := K₃ / 3
  have hC3 : ∀ t, 0 ≤ t → t ≤ 1 → ‖X t - P₂ t‖ ≤ C₃ * t ^ 3 := by
    intro t ht0 ht1
    let g₂ : ℝ → Fin 4 → ℝ := fun s ↦ A₀ *ᵥ x₀ + s • ((A₀ * A₀ + E) *ᵥ x₀)
    have hcont_lin : Continuous (fun s : ℝ ↦ s • ((A₀ * A₀ + E) *ᵥ x₀)) :=
      continuous_id.smul continuous_const
    have hcont_g2 : Continuous g₂ := continuous_const.add hcont_lin
    have hg₂_int : (∫ s in (0 : ℝ)..t, g₂ s) =
        t • (A₀ *ᵥ x₀) + (t ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀) := by
      dsimp only [g₂]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hcont_lin.intervalIntegrable 0 t),
        intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const,
        integral_id]
      have hsq : (t ^ 2 - (0 : ℝ) ^ 2) / 2 = t ^ 2 / 2 := by ring
      rw [hsq]
    have hdiff : X t - P₂ t = ∫ s in (0 : ℝ)..t, (A s *ᵥ X s - g₂ s) := by
      rw [hX_sol t, intervalIntegral.integral_sub (hAX_int 0 t) (hcont_g2.intervalIntegrable 0 t),
        hg₂_int]
      dsimp only [P₂, P₁]
      abel
    rw [hdiff]
    have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖A s *ᵥ X s - g₂ s‖ ≤ K₃ * s ^ 2 := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2.trans ht1
      have hid : A s *ᵥ X s - g₂ s =
          A s *ᵥ (X s - P₁ s) + (Real.sin s • E) *ᵥ (s • (A₀ *ᵥ x₀)) +
            ((Real.sin s - s) • E) *ᵥ x₀ := by
        have hAs : A s = A₀ + Real.sin s • E := carMatrix_smoothAlpha_eq s
        rw [Matrix.mulVec_sub, hAs]
        dsimp only [g₂, P₁]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.smul_mulVec, sub_smul, smul_add, add_mul,
          Algebra.smul_mul_assoc]
        module
      rw [hid]
      have hsin : |Real.sin s| ≤ s := by
        simpa [abs_of_nonneg hs0] using Real.abs_sin_le_abs (x := s)
      have hsub := sub_sin_bounds hs0
      have hsub_abs : |Real.sin s - s| ≤ s ^ 3 / 6 := by
        rw [abs_sub_comm, abs_of_nonneg hsub.1]
        exact hsub.2
      have h3le2 : s ^ 3 ≤ s ^ 2 := by nlinarith
      calc ‖A s *ᵥ (X s - P₁ s) + (Real.sin s • E) *ᵥ (s • (A₀ *ᵥ x₀)) +
              ((Real.sin s - s) • E) *ᵥ x₀‖
          ≤ ‖A s *ᵥ (X s - P₁ s)‖ + ‖(Real.sin s • E) *ᵥ (s • (A₀ *ᵥ x₀))‖ +
              ‖((Real.sin s - s) • E) *ᵥ x₀‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖A s‖ * ‖X s - P₁ s‖ + ‖Real.sin s • E‖ * ‖s • (A₀ *ᵥ x₀)‖ +
              ‖(Real.sin s - s) • E‖ * ‖x₀‖ :=
            add_le_add
              (add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _))
              (Matrix.linfty_opNorm_mulVec _ _)
        _ ≤ M_A * (C₂ * s ^ 2) + (s * ‖E‖) * (s * ‖A₀ *ᵥ x₀‖) +
              ((s ^ 2 / 6) * ‖E‖) * ‖x₀‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs (Real.sin s),
              Real.norm_of_nonneg hs0, Real.norm_eq_abs (Real.sin s - s)]
            have hterm1 : ‖A s‖ * ‖X s - P₁ s‖ ≤ M_A * (C₂ * s ^ 2) :=
              mul_le_mul (hA_le s) (hC2 s hs0 hs1) (norm_nonneg _) hMA0
            have hterm2 : |Real.sin s| * ‖E‖ * (s * ‖A₀ *ᵥ x₀‖) ≤
                (s * ‖E‖) * (s * ‖A₀ *ᵥ x₀‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsin (norm_nonneg E))
                (by positivity)
            have hterm3 : |Real.sin s - s| * ‖E‖ * ‖x₀‖ ≤ ((s ^ 2 / 6) * ‖E‖) * ‖x₀‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hsub_abs.trans (by linarith)) (norm_nonneg E))
                (norm_nonneg x₀)
            linarith
        _ = K₃ * s ^ 2 := by dsimp only [K₃]; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le ht0
      (Filter.Eventually.of_forall hbd)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable (μ := volume) 0 t)
    have hrhs : (∫ s in (0 : ℝ)..t, K₃ * s ^ 2) = C₃ * t ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      dsimp only [C₃]
      ring
    linarith
  -- Step 3: ‖X t - smoothPX t‖ ≤ C₄ * t ^ 4
  let K₄ : ℝ := M_A * C₃ + (‖E‖ * ‖(A₀ * A₀ + E) *ᵥ x₀‖) / 2 +
    (‖E‖ * (‖x₀‖ + ‖A₀ *ᵥ x₀‖)) / 6
  let C₄ : ℝ := K₄ / 4
  refine ⟨C₄, by positivity, fun t ht0 ht1 ↦ ?_⟩
  let g₃ : ℝ → Fin 4 → ℝ := fun s ↦
    A₀ *ᵥ x₀ + s • ((A₀ * A₀ + E) *ᵥ x₀) +
      s ^ 2 • (((2⁻¹ : ℝ) • (A₀ * A₀ * A₀) + (2⁻¹ : ℝ) • (A₀ * E) + E * A₀) *ᵥ x₀)
  have hcont_lin : Continuous (fun s : ℝ ↦ s • ((A₀ * A₀ + E) *ᵥ x₀)) :=
    continuous_id.smul continuous_const
  have hcont12 : Continuous (fun s : ℝ ↦ A₀ *ᵥ x₀ + s • ((A₀ * A₀ + E) *ᵥ x₀)) :=
    continuous_const.add hcont_lin
  have hcont3 : Continuous (fun s : ℝ ↦
      s ^ 2 • (((2⁻¹ : ℝ) • (A₀ * A₀ * A₀) + (2⁻¹ : ℝ) • (A₀ * E) + E * A₀) *ᵥ x₀)) :=
    (continuous_pow 2).smul continuous_const
  have hg₃_int : (∫ s in (0 : ℝ)..t, g₃ s) = smoothPX t - x₀ := by
    dsimp only [g₃, smoothPX]
    rw [intervalIntegral.integral_add (hcont12.intervalIntegrable 0 t)
        (hcont3.intervalIntegrable 0 t),
      intervalIntegral.integral_add intervalIntegrable_const
        (hcont_lin.intervalIntegrable 0 t),
      intervalIntegral.integral_const, sub_zero,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      integral_id, integral_pow]
    have hp1 : (t ^ 2 - (0 : ℝ) ^ 2) / 2 = t ^ 2 / 2 := by ring
    have hp2 : (t ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) = t ^ 3 / 3 := by
      norm_num
    rw [hp1, hp2]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul]
    module
  have hdiff : X t - smoothPX t = ∫ s in (0 : ℝ)..t, (A s *ᵥ X s - g₃ s) := by
    have hcont : Continuous g₃ := hcont12.add hcont3
    rw [hX_sol t, intervalIntegral.integral_sub (hAX_int 0 t) (hcont.intervalIntegrable 0 t),
      hg₃_int]
    abel
  rw [hdiff]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖A s *ᵥ X s - g₃ s‖ ≤ K₄ * s ^ 3 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2.trans ht1
    have hid : A s *ᵥ X s - g₃ s =
        A s *ᵥ (X s - P₂ s) + (Real.sin s • E) *ᵥ ((s ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀)) +
          ((Real.sin s - s) • E) *ᵥ P₁ s := by
      have hAs : A s = A₀ + Real.sin s • E := carMatrix_smoothAlpha_eq s
      rw [Matrix.mulVec_sub, hAs]
      dsimp only [g₃, P₂, P₁]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.smul_mulVec, sub_smul, smul_add, smul_smul,
        add_mul, sub_mul, Algebra.smul_mul_assoc, mul_assoc]
      module
    rw [hid]
    have hsin : |Real.sin s| ≤ s := by
      simpa [abs_of_nonneg hs0] using Real.abs_sin_le_abs (x := s)
    have hsub := sub_sin_bounds hs0
    have hsub_abs : |Real.sin s - s| ≤ s ^ 3 / 6 := by
      rw [abs_sub_comm, abs_of_nonneg hsub.1]
      exact hsub.2
    have hP1_norm : ‖P₁ s‖ ≤ ‖x₀‖ + ‖A₀ *ᵥ x₀‖ := by
      calc ‖x₀ + s • (A₀ *ᵥ x₀)‖
          ≤ ‖x₀‖ + ‖s • (A₀ *ᵥ x₀)‖ := norm_add_le _ _
        _ = ‖x₀‖ + s * ‖A₀ *ᵥ x₀‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
        _ ≤ ‖x₀‖ + 1 * ‖A₀ *ᵥ x₀‖ := by nlinarith [norm_nonneg (A₀ *ᵥ x₀)]
        _ = ‖x₀‖ + ‖A₀ *ᵥ x₀‖ := by ring
    calc ‖A s *ᵥ (X s - P₂ s) + (Real.sin s • E) *ᵥ ((s ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀)) +
            ((Real.sin s - s) • E) *ᵥ P₁ s‖
        ≤ ‖A s *ᵥ (X s - P₂ s)‖ + ‖(Real.sin s • E) *ᵥ ((s ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀))‖ +
            ‖((Real.sin s - s) • E) *ᵥ P₁ s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖A s‖ * ‖X s - P₂ s‖ + ‖Real.sin s • E‖ * ‖(s ^ 2 / 2) • ((A₀ * A₀ + E) *ᵥ x₀)‖ +
            ‖(Real.sin s - s) • E‖ * ‖P₁ s‖ :=
          add_le_add
            (add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _))
            (Matrix.linfty_opNorm_mulVec _ _)
      _ ≤ M_A * (C₃ * s ^ 3) + (s * ‖E‖) * ((s ^ 2 / 2) * ‖(A₀ * A₀ + E) *ᵥ x₀‖) +
            ((s ^ 3 / 6) * ‖E‖) * (‖x₀‖ + ‖A₀ *ᵥ x₀‖) := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs (Real.sin s),
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2),
            Real.norm_eq_abs (Real.sin s - s)]
          have hterm1 : ‖A s‖ * ‖X s - P₂ s‖ ≤ M_A * (C₃ * s ^ 3) :=
            mul_le_mul (hA_le s) (hC3 s hs0 hs1) (norm_nonneg _) hMA0
          have hterm2 : |Real.sin s| * ‖E‖ * ((s ^ 2 / 2) * ‖(A₀ * A₀ + E) *ᵥ x₀‖) ≤
              (s * ‖E‖) * ((s ^ 2 / 2) * ‖(A₀ * A₀ + E) *ᵥ x₀‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsin (norm_nonneg E))
              (by positivity)
          have hterm3 : |Real.sin s - s| * ‖E‖ * ‖P₁ s‖ ≤
              ((s ^ 3 / 6) * ‖E‖) * (‖x₀‖ + ‖A₀ *ᵥ x₀‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsub_abs (norm_nonneg E)) hP1_norm
              (norm_nonneg _) (by positivity)
          linarith
      _ = K₄ * s ^ 3 := by dsimp only [K₄]; ring
  have hint : ‖∫ s in (0 : ℝ)..t, (A s *ᵥ X s - g₃ s)‖ ≤ ∫ s in (0 : ℝ)..t, K₄ * s ^ 3 :=
    intervalIntegral.norm_integral_le_of_norm_le ht0
      (Filter.Eventually.of_forall hbd)
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable (μ := volume) 0 t)
  have hrhs : (∫ s in (0 : ℝ)..t, K₄ * s ^ 3) = C₄ * t ^ 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    dsimp only [C₄]
    ring
  linarith

private theorem smooth_commutator_entry_two :
    (((smoothE * carMatrix table3Car4 - carMatrix table3Car4 * smoothE) *ᵥ carUnitFour) 2) =
      1 / 2 := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, mulVec_carUnitFour, mulVec_carUnitFour,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [carMatrix_apply, smoothE, table3Car4_apply]

/-- **Disproof of literal Eq. (12) for a `C^∞` smooth CAR(4) drift**:
even when the CAR(4) coefficient function `α : ℝ → Fin 4 → ℝ` is `C^∞` smooth (in addition to
being strictly positive and Hurwitz-stable at every time `s`), the unique global solution `X` of
Eq. (10) disagrees with the literal Eq. (12) formula `claimedEq12Formula` at a positive time
`t > 0`. -/
theorem disproof_theorem_vectorial_OU_4_smooth :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (L : ℝ → Ω → ℝ) (σ : ℝ → ℝ) (α : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ)
      (X : ℝ → Fin 4 → ℝ),
      IsProbabilityMeasure P ∧
      IsLevyProcess P L ∧
      ContDiff ℝ ⊤ σ ∧
      (∀ s, 0 < σ s) ∧
      ContDiff ℝ ⊤ α ∧
      (∀ s k, 0 < α s k) ∧
      (∀ s, (carMatrix (α s)).IsHurwitzStable) ∧
      x₀ ≠ 0 ∧
      (∀ w, IsLinearLevyOUSol (fun s ↦ carMatrix (α s))
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) (fun u ↦ L u w) 0 s)
        x₀ 0 X) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ w,
        X t ≠ claimedEq12Formula α
          (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) (fun u ↦ L u w) 0 s)
          x₀ t := by
  let X := linearLevyOUSol (fun s ↦ carMatrix (smoothAlpha s)) 0 carUnitFour 0
  obtain ⟨C_exp, hC_exp0, hC_exp⟩ := exists_smooth_exp_quartic_bound
  obtain ⟨C_sol, hC_sol0, hC_sol⟩ := exists_smooth_sol_quartic_bound
  let C := C_sol + C_exp
  have hC0 : 0 ≤ C := add_nonneg hC_sol0 hC_exp0
  let t : ℝ := min 1 (1 / (48 * (C + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htC : C * t < 1 / 24 := by
    have hle : t ≤ 1 / (48 * (C + 1)) := min_le_right _ _
    have hmul : C * t ≤ C / (48 * (C + 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hle hC0
    have hlt : C / (48 * (C + 1)) < 1 / 24 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hmul hlt
  refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit,
    fun _ _ ↦ 0, fun _ ↦ 1, smoothAlpha, carUnitFour, X,
    inferInstance, isLevyProcess_zero_punit, contDiff_const, fun _ ↦ zero_lt_one,
    smoothAlpha_contDiff, smoothAlpha_pos, smoothAlpha_isHurwitzStable, carUnitFour_ne_zero,
    ?_, t, ht0, ?_⟩
  · intro _
    have hZ : (fun s ↦ itoLevyC1Integral (fun u ↦ (1 : ℝ) • carUnitFour)
        (fun _ ↦ (0 : ℝ)) 0 s) = 0 := by
      ext s i
      simp [itoLevyC1Integral_zero_driver]
    rw [hZ]
    exact isLinearLevyOUSol_linearLevyOUSol
      (continuous_carMatrix_comp smoothAlpha_contDiff.continuous)
      (fun _ _ ↦ intervalIntegrable_const) carUnitFour 0
  · intro _ heq
    have hZ : (fun s ↦ itoLevyC1Integral (fun u ↦ (1 : ℝ) • carUnitFour)
        (fun _ ↦ (0 : ℝ)) 0 s) = 0 := by
      ext s i
      simp [itoLevyC1Integral_zero_driver]
    rw [hZ, claimedEq12Formula_zero_driver] at heq
    let A₀ := carMatrix table3Car4
    let E := smoothE
    let M_exp := NormedSpace.exp (∫ s in (0 : ℝ)..t, carMatrix (smoothAlpha s))
    have hlead : smoothPX t - smoothQExp t *ᵥ carUnitFour =
        t ^ 3 • (((12⁻¹ : ℝ) • (E * A₀ - A₀ * E)) *ᵥ carUnitFour) := by
      dsimp only [smoothPX, smoothQExp]
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
        smul_add, smul_sub, smul_smul]
      module
    have hdiff_norm :
        ‖(X t - M_exp *ᵥ carUnitFour) - (smoothPX t - smoothQExp t *ᵥ carUnitFour)‖ ≤
          C * t ^ 4 := by
      have hre : (X t - M_exp *ᵥ carUnitFour) - (smoothPX t - smoothQExp t *ᵥ carUnitFour) =
          (X t - smoothPX t) - (M_exp - smoothQExp t) *ᵥ carUnitFour := by
        rw [Matrix.sub_mulVec]
        abel
      rw [hre]
      calc ‖(X t - smoothPX t) - (M_exp - smoothQExp t) *ᵥ carUnitFour‖
          ≤ ‖X t - smoothPX t‖ + ‖(M_exp - smoothQExp t) *ᵥ carUnitFour‖ := norm_sub_le _ _
        _ ≤ C_sol * t ^ 4 + ‖M_exp - smoothQExp t‖ * ‖carUnitFour‖ :=
            add_le_add (hC_sol t ht0.le ht1) (Matrix.linfty_opNorm_mulVec _ _)
        _ ≤ C_sol * t ^ 4 + (C_exp * t ^ 4) * 1 :=
            add_le_add le_rfl
              (mul_le_mul (hC_exp t ht0.le ht1) norm_carUnitFour_le_one (norm_nonneg _)
                (by positivity))
        _ = C * t ^ 4 := by dsimp only [C]; ring
    have hentry_norm :
        ‖((X t - M_exp *ᵥ carUnitFour) - (smoothPX t - smoothQExp t *ᵥ carUnitFour)) 2‖ ≤
          C * t ^ 4 :=
      (norm_le_pi_norm _ 2).trans hdiff_norm
    have hzero : X t - M_exp *ᵥ carUnitFour = 0 := sub_eq_zero.mpr heq
    rw [hzero, zero_sub, hlead, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, smooth_commutator_entry_two, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)] at hentry_norm
    have hlt : C * t ^ 4 < t ^ 3 * (12⁻¹ * (1 / 2)) := by
      have hcu : 0 < t ^ 3 := pow_pos ht0 3
      have : C * t ^ 4 = (C * t) * t ^ 3 := by ring
      rw [this]
      nlinarith
    linarith

end SmoothDisproof

/-! ### 6. Standing-Hypothesis Joint Non-Vacuity Witness -/

section NonVacuity

private theorem monotone_unitPoissonProcess (w : Measure (ℝ × ℝ)) :
    Monotone (fun t : ℝ ↦ unitPoissonProcess t w) := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hneg : ∀ {u : ℝ}, u < 0 → unitPoissonProcess u w = 0 := by
    intro u hu
    rw [unitPoissonProcess_def, prmSubordinator_def]
    classical
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.1 (not_le.mpr hu)
  intro s t hst
  dsimp only
  by_cases hs : 0 ≤ s
  · exact hsub.monotoneOn w hs (hs.trans hst) hst
  · rw [hneg (lt_of_not_ge hs)]
    by_cases ht : 0 ≤ t
    · exact hsub.nonneg w ht
    · rw [hneg (lt_of_not_ge ht)]

/-- **Standing-hypothesis joint non-vacuity**: all standing assumptions of the repaired Theorem 1
(genuine probability space, non-trivial scalar Lévy process `L` with interval-integrable sample
paths, `C^∞` strictly positive volatility `σ`, `C^∞` strictly positive Hurwitz-stable CAR(4) drift
`α`, non-zero initial state `x₀`, and global pathwise solution `X` satisfying Eq. (10) for every
sample point `w`) are simultaneously inhabited. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (L : ℝ → Ω → ℝ) (σ : ℝ → ℝ) (α : ℝ → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ)
      (X : Ω → ℝ → Fin 4 → ℝ),
      IsProbabilityMeasure P ∧
      IsLevyProcess P L ∧
      0 < P {w | L (1 / 2) w ≠ 0} ∧
      (∀ w a b, IntervalIntegrable (fun s ↦ L s w) volume a b) ∧
      ContDiff ℝ ⊤ σ ∧
      (∀ s, 0 < σ s) ∧
      ContDiff ℝ ⊤ α ∧
      (∀ s k, 0 < α s k) ∧
      (∀ s, (carMatrix (α s)).IsHurwitzStable) ∧
      x₀ ≠ 0 ∧
      ∀ w, IsLinearLevyOUSol (fun s ↦ carMatrix (α s))
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitFour) (fun u ↦ L u w) 0 s)
        x₀ 0 (X w) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hlevy : IsLevyProcess P unitPoissonProcess := hsub.isLevyProcess
  have hL_int : ∀ w a b, IntervalIntegrable (fun s ↦ unitPoissonProcess s w) volume a b :=
    fun w _ _ ↦ (monotone_unitPoissonProcess w).intervalIntegrable
  refine ⟨Measure (ℝ × ℝ), inferInstance, P, unitPoissonProcess, fun _ ↦ 1, smoothAlpha,
    carUnitFour, fun w ↦ linearLevyOUSol (fun s ↦ carMatrix (smoothAlpha s))
      (fun s ↦ itoLevyC1Integral (fun u ↦ (1 : ℝ) • carUnitFour)
        (fun u ↦ unitPoissonProcess u w) 0 s)
      carUnitFour 0,
    hlevy.isProbabilityMeasure, hlevy, ?_, hL_int,
    contDiff_const, fun _ ↦ zero_lt_one,
    smoothAlpha_contDiff, smoothAlpha_pos, smoothAlpha_isHurwitzStable, carUnitFour_ne_zero, ?_⟩
  · refine lt_of_lt_of_le unitPoissonLaw_half_eq_one_pos
      (measure_mono fun w (hw : unitPoissonProcess (1 / 2) w = 1) ↦ ?_)
    simp only [Set.mem_ofPred_eq, hw]
    norm_num
  · intro w
    exact isLinearLevyOUSol_linearLevyOUSol
      (continuous_carMatrix_comp smoothAlpha_contDiff.continuous)
      (intervalIntegrable_itoLevyC1Integral_carUnitFour contDiff_const (hL_int w))
      carUnitFour 0

end NonVacuity

end Papers.arxiv_2107_00825
