module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.ProblemTransform

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Theorem 1, Appendix `(prob7)`, and Relaxed `(prob6)` (`arXiv:2104.03346v1`)

Formalization of compiled-source discrepancy witnesses and corrected equivalences in Section IV-B
(`Large_IRS_SWIPT.tex:441`), Section IV-C (`Large_IRS_SWIPT.tex:562`), and the Appendix
(`Large_IRS_SWIPT.tex:887-920`) of *Optimal Resource Allocation Design for Large IRS-Assisted
SWIPT Systems: A Scalable Optimization Framework* (`arXiv:2104.03346v1`):

- **Appendix `(prob7)` erratum and repair**: `Prob7PaperFeasible`, `Prob7CorrectedFeasible`,
  `prob7Corrected_iff_prob3Relaxed`, and `prob7Paper_counterexample` (`N_T = 1, K = 1, J = 1,
  S = 1, T = 1`, positive dimensions and `0 < E_{req_0}`).
- **Counterexamples to Theorem 1 and relaxed `(prob6)`**:
  - `theorem1_fixed_binary_counterexample` (`N_T = 2, K = 1, J = 1, S = 1, T = 1`: rank-2
    global optimum of `(prob3)` even with uniquely fixed binary `b`),
  - `theorem1_relaxed_prob3_no_rankOne_optimum` (`N_T = 2, K = 1, J = 1, S = 2, T = 1`:
    continuous-relaxed `(prob3)` attains `1` only via rank-2 `W₀* = (1/2) I₂` with no
    rank-at-most-1 optimum),
  - `prob6_relaxed_rankTwo_counterexample`: the same rank-2 obstruction applies to rank-relaxed
    SCA subproblem `(prob6)` for every penalty `χ : ℝ` when centered at `bPrev ≡ 1/2`.
- **Unboxed `(prob1)` vs. boxed `(prob2)` `P^{max}` divergence**:
  - `prob1_vs_prob2_pMax_divergence` (`N_T = 2, K = 1, J = 1, S = 1, T = 1`, `P.pMax = 1`:
    unboxed `(prob1)` achieves `9 / 8` while every `(prob2)` / `Prob1BoxFeasible` policy has
    `prob1Obj ≥ 3 / 2` and `prob2Obj ≥ 6`).
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Appendix: `(prob7)` Sign-Reversal Erratum and Corrected Equivalence -/

/-- Feasibility predicate for the Appendix problem `(prob7)` as printed in Eq. (38), containing the
sign-reversed constraint `C̃2b: liftedErPower P x j ≤ θ j`. -/
def Prob7PaperFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT)
    (θ : ιE → ℝ) : Prop :=
  C1Hat P x ∧
  (∀ j, Real.exp (-(P.ehCircuit j).sensitivity * θ j) ≤
    (P.ehCircuit j).thresholdConst (P.ehReq j)) ∧
  (∀ j, liftedErPower P x j ≤ θ j) ∧
  x.V.PosSemidef ∧ (∀ k, (x.W k).IsHermitian) ∧
  (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧ (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧
  C6 x.b x.beta ∧ C7 P.pMax x.W x.W_hat x.beta ∧ C8 P.pMax x.V x.V_hat x.beta

lemma prob7PaperFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) (θ : ιE → ℝ) :
    Prob7PaperFeasible P x θ ↔
      C1Hat P x ∧ (∀ j, Real.exp (-(P.ehCircuit j).sensitivity * θ j) ≤
        (P.ehCircuit j).thresholdConst (P.ehReq j)) ∧ (∀ j, liftedErPower P x j ≤ θ j) ∧
      x.V.PosSemidef ∧ (∀ k, (x.W k).IsHermitian) ∧ (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧
      (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧ C6 x.b x.beta ∧
      C7 P.pMax x.W x.W_hat x.beta ∧ C8 P.pMax x.V x.V_hat x.beta := by rfl

/-- Feasibility predicate for the corrected Appendix problem `(prob7)`, replacing `C̃2b` with the
valid epigraph bound `θ j ≤ liftedErPower P x j`. -/
def Prob7CorrectedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT)
    (θ : ιE → ℝ) : Prop :=
  C1Hat P x ∧
  (∀ j, Real.exp (-(P.ehCircuit j).sensitivity * θ j) ≤
    (P.ehCircuit j).thresholdConst (P.ehReq j)) ∧
  (∀ j, θ j ≤ liftedErPower P x j) ∧
  x.V.PosSemidef ∧ (∀ k, (x.W k).IsHermitian) ∧
  (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧ (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧
  C6 x.b x.beta ∧ C7 P.pMax x.W x.W_hat x.beta ∧ C8 P.pMax x.V x.V_hat x.beta

lemma prob7CorrectedFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) (θ : ιE → ℝ) :
    Prob7CorrectedFeasible P x θ ↔
      C1Hat P x ∧ (∀ j, Real.exp (-(P.ehCircuit j).sensitivity * θ j) ≤
        (P.ehCircuit j).thresholdConst (P.ehReq j)) ∧ (∀ j, θ j ≤ liftedErPower P x j) ∧
      x.V.PosSemidef ∧ (∀ k, (x.W k).IsHermitian) ∧ (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧
      (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧ C6 x.b x.beta ∧
      C7 P.pMax x.W x.W_hat x.beta ∧ C8 P.pMax x.V x.V_hat x.beta := by rfl

/-- Corrected `(prob7)` is equivalent to rank-relaxed `(prob3)` whenever `ϱ_j > 0` for all `j`. -/
theorem prob7Corrected_iff_prob3Relaxed {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hSens : ∀ j, 0 < (P.ehCircuit j).sensitivity) :
    (∃ θ, Prob7CorrectedFeasible P x θ) ↔ Prob3RelaxedFeasible P x := by
  rw [prob3RelaxedFeasible_iff]
  constructor
  · rintro ⟨θ, h7⟩
    rw [prob7CorrectedFeasible_iff] at h7
    rcases h7 with ⟨h1, h2a, h2b, hV, hW, hb, hbSum, h6, h7', h8⟩
    refine ⟨h1, ?_, hV, hW, hb, hbSum, h6, h7', h8⟩
    rw [c2Hat_iff]; intro j
    have hle : -(P.ehCircuit j).sensitivity * liftedErPower P x j ≤
        -(P.ehCircuit j).sensitivity * θ j := by nlinarith [hSens j, h2b j]
    exact (Real.exp_le_exp.mpr hle).trans (h2a j)
  · rintro ⟨h1, h2, hV, hW, hb, hbSum, h6, h7', h8⟩
    rw [c2Hat_iff] at h2
    refine ⟨liftedErPower P x, ?_⟩
    rw [prob7CorrectedFeasible_iff]
    exact ⟨h1, h2, fun _ ↦ le_rfl, hV, hW, hb, hbSum, h6, h7', h8⟩

/-- Counterexample refuting the printed Appendix equivalence between `(prob7)` and `(prob3)`:
on a well-posed instance with strictly positive dimensions (`N_T = 1`, `K = 1`, `J = 1`, `S = 1`,
`T = 1`) and `0 < E_{req_0}`, the sign-reversed constraint `C̃2b` (`liftedErPower P x j ≤ θ j`)
admits `(x, θ)` satisfying `Prob7PaperFeasible` while `x` violates `Ĉ2` in
`Prob3RelaxedFeasible`. -/
theorem prob7Paper_counterexample :
    ∃ (P : SwiptProblem (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (x : LiftedAllocation (Fin 1) (Fin 1) (Fin 1) (Fin 1)) (θ : Fin 1 → ℝ),
      P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
      Prob7PaperFeasible P x θ ∧ ¬ Prob3RelaxedFeasible P x := by
  let e : EhCircuit := ⟨2, 1, 0⟩
  let u0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  let P : SwiptProblem (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { hI := fun _ ↦ extChannel u0 (fun _ _ ↦ u0), hE := fun _ ↦ extChannel u0 (fun _ _ ↦ u0)
      sinrReq := fun _ ↦ 1, noiseVar := fun _ ↦ 1
      ehCircuit := fun _ ↦ e, ehReq := fun _ ↦ e.harvestedPower 8, pMax := 10 }
  let x : LiftedAllocation (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { W := fun _ ↦ 1, W_hat := fun _ _ _ _ _ ↦ 1, V := 0, V_hat := fun _ _ _ _ ↦ 0,
      b := fun _ _ ↦ 1, beta := fun _ _ _ _ ↦ 1 }
  let θ : Fin 1 → ℝ := fun _ ↦ 8
  have heWP : 0 < e.maxPower ∧ 0 < e.sensitivity := by dsimp only [e]; norm_num
  have hThresh : e.thresholdConst (e.harvestedPower 8) = Real.exp (-8) := by
    simpa [e] using e.thresholdConst_harvestedPower (by norm_num) 8
  have hEhPos : 0 < e.harvestedPower 8 :=
    e.harvestedPower_zero ▸ e.harvestedPower_strictMono heWP.1 heWP.2 (by norm_num)
  have hWP : P.WellPosed := (SwiptProblem.wellPosed_iff P).mpr
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ heWP.1, fun _ ↦ heWP.2,
      fun _ ↦ ⟨hEhPos.le, e.harvestedPower_lt_maxPower heWP.1 8⟩, by norm_num⟩
  have hu0 : channelTraceTerm u0 u0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [u0, dotProduct]
  have hExtU : ∀ (s : Fin 1) (t : Option (Fin 1)), extChannel u0 (fun _ _ ↦ u0) s t = u0 :=
    fun _ t ↦ by cases t <;> simp
  have hEr : liftedErPower P x 0 = 4 := by
    rw [liftedErPower_def]; simp [P, x, hExtU, hu0]; norm_num
  have h7 : Prob7PaperFeasible P x θ := by
    rw [prob7PaperFeasible_iff]
    refine ⟨?_, ?_, ?_, Matrix.PosSemidef.zero, fun _ ↦ Matrix.isHermitian_one,
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [x], ?_, ?_, ?_⟩
    · rw [c1Hat_iff]; intro k; fin_cases k
      simp [P, x, hExtU, hu0, channelTraceTerm_zero]; norm_num
    · intro j; fin_cases j; simp [P, θ, e, hThresh]
    · intro j; fin_cases j; change liftedErPower P x 0 ≤ θ 0; rw [hEr]; norm_num [θ]
    · rw [c6_iff]; intro _ _ _ _; simp [x, Optimization.isMcCormickBound_iff]
    · rw [c7_iff]; intro _ _ _ _ _
      simp only [x, P, one_mul, sub_self, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      have h9 : (((10 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1) =
          ((9 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp; norm_num
      exact ⟨h9 ▸ posSemidef_ofReal_smul (by norm_num) posSemidef_one,
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, posSemidef_one⟩
    · rw [c8_iff]; intro _ _ _ _
      simp only [x, P, one_mul, sub_self, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      exact ⟨posSemidef_ofReal_smul (by norm_num) posSemidef_one,
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hNot3 : ¬ Prob3RelaxedFeasible P x := by
    intro h3; rw [prob3RelaxedFeasible_iff, c2Hat_iff] at h3
    have h2 := h3.2.1 0; simp only [P, e, hEr, hThresh, Real.exp_le_exp] at h2; linarith
  exact ⟨P, x, θ, hWP, fun _ ↦ hEhPos, h7, hNot3⟩

/-! ## Section IV-B: Counterexamples to Claimed Theorem 1 and Relaxed `(prob6)` -/

/-- Counterexample 1 to Theorem 1 (`arXiv:2104.03346v1`, Section IV-B, L441):
even with positive dimensions `N_T = 2`, `K = 1`, `J = 1`, `S = 1`, `T = 1` (so `b_{s,t} = 1`
is uniquely fixed binary) and `0 < E_{req_0}`, orthogonal IR and ER channels `(e₀, e₁)` in `ℂ²`
force a global minimum of rank-relaxed `(prob3)` to have `rank(W₀*) = 2`, strictly exceeding `1`.
-/
theorem theorem1_fixed_binary_counterexample :
    ∃ (P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : LiftedAllocation (Fin 2) (Fin 1) (Fin 1) (Fin 1)),
      P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
      Prob3RelaxedFeasible P xStar ∧
      (∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y) ∧
      (xStar.W 0).rank = 2 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let circ : EhCircuit := ⟨5, 1, 0⟩
  let P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { hI := fun _ ↦ extChannel e₀ (fun _ _ ↦ e₀), hE := fun _ ↦ extChannel e₁ (fun _ _ ↦ e₁)
      sinrReq := fun _ ↦ 1, noiseVar := fun _ ↦ 4
      ehCircuit := fun _ ↦ circ, ehReq := fun _ ↦ circ.harvestedPower 4, pMax := 10 }
  let xStar : LiftedAllocation (Fin 2) (Fin 1) (Fin 1) (Fin 1) :=
    { W := fun _ ↦ 1, W_hat := fun _ _ _ _ _ ↦ 1, V := 0, V_hat := fun _ _ _ _ ↦ 0,
      b := fun _ _ ↦ 1, beta := fun _ _ _ _ ↦ 1 }
  have hcWP : 0 < circ.maxPower ∧ 0 < circ.sensitivity := by dsimp only [circ]; norm_num
  have hThresh : circ.thresholdConst (circ.harvestedPower 4) = Real.exp (-4) := by
    simpa [circ] using circ.thresholdConst_harvestedPower (by norm_num) 4
  have hEhPos : 0 < circ.harvestedPower 4 :=
    circ.harvestedPower_zero ▸ circ.harvestedPower_strictMono hcWP.1 hcWP.2 (by norm_num)
  have hWP : P.WellPosed := (SwiptProblem.wellPosed_iff P).mpr
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ hcWP.1, fun _ ↦ hcWP.2,
      fun _ ↦ ⟨hEhPos.le, circ.harvestedPower_lt_maxPower hcWP.1 4⟩, by norm_num⟩
  have hExtI : ∀ (s : Fin 1) (t : Option (Fin 1)), extChannel e₀ (fun _ _ ↦ e₀) s t = e₀ :=
    fun _ t ↦ by cases t <;> simp
  have hExtE : ∀ (s : Fin 1) (t : Option (Fin 1)), extChannel e₁ (fun _ _ ↦ e₁) s t = e₁ :=
    fun _ t ↦ by cases t <;> simp
  have he0_re : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, channelTraceTerm e₀ e₀ M = (M 0 0).re := fun _ ↦ by
    rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [e₀, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have he1_re : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, channelTraceTerm e₁ e₁ M = (M 1 1).re := fun _ ↦ by
    rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [e₁, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have hFeas : Prob3RelaxedFeasible P xStar := by
    rw [prob3RelaxedFeasible_iff]
    refine ⟨?_, ?_, Matrix.PosSemidef.zero, fun _ ↦ Matrix.isHermitian_one,
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [xStar], ?_, ?_, ?_⟩
    · rw [c1Hat_iff]; intro k; fin_cases k; simp [P, xStar, hExtI, he0_re]; norm_num
    · rw [c2Hat_iff]; intro j; fin_cases j
      simp [liftedErPower_def, P, xStar, hExtE, he1_re, circ, hThresh]; norm_num
    · rw [c6_iff]; intro _ _ _ _; simp [xStar, Optimization.isMcCormickBound_iff]
    · rw [c7_iff]; intro _ _ _ _ _
      simp only [xStar, P, one_mul, sub_self, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      have h9 : (((10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) =
          ((9 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      exact ⟨h9 ▸ posSemidef_ofReal_smul (by norm_num) posSemidef_one,
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, posSemidef_one⟩
    · rw [c8_iff]; intro _ _ _ _
      simp only [xStar, P, one_mul, sub_self, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      exact ⟨posSemidef_ofReal_smul (by norm_num) posSemidef_one,
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hObjStar : prob2Obj xStar = 8 := by
    rw [prob2Obj_def]; simp_rw [Fin.sum_univ_one, option_fin1_sum]
    simp [xStar, Matrix.trace]; norm_num
  have hOpt : ∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y := by
    intro y hy
    obtain ⟨hWb, _, ⟨hV0, hVp⟩, _⟩ := prob3RelaxedFeasible_bounds hy
    rw [prob3RelaxedFeasible_iff] at hy
    rcases hy with ⟨hy1, hy2, _, _, _, hySum, hy6, hy7, hy8⟩
    have hyBin : ∀ s t, Optimization.IsBinary (y.b s t) := fun s t ↦ by
      have hs := hySum t; rw [Fin.sum_univ_one] at hs; fin_cases s; simp [hs]
    have hbeta_eq : ∀ s t p q, y.beta s t p q = 1 := fun s t p q ↦ by
      have hb1 : ∀ s t, y.b s t = 1 := fun s t ↦ by
        have hs := hySum t; rw [Fin.sum_univ_one] at hs; fin_cases s; exact hs
      rw [(c6_iff_eq_mul_of_isBinary hyBin y.beta).mp hy6 s t p q, hb1, hb1, one_mul]
    have hbetaBin : ∀ s t p q, Optimization.IsBinary (y.beta s t p q) :=
      fun s t p q ↦ (hbeta_eq s t p q).symm ▸ Optimization.isBinary_one
    have hWhat_eq : ∀ k s t p q, y.W_hat k s t p q = y.W k := fun k s t p q ↦ by
      rw [(c7_iff_smul_of_isBinary hbetaBin (fun r ↦ (hWb r).1)
        (fun r ↦ (hWb r).2)).mp hy7 k s t p q, hbeta_eq, Complex.ofReal_one, one_smul]
    have hVhat_eq : ∀ s t p q, y.V_hat s t p q = y.V := fun s t p q ↦ by
      rw [(c8_iff_smul_of_isBinary hbetaBin hV0 hVp).mp hy8 s t p q,
        hbeta_eq, Complex.ofReal_one, one_smul]
    have hc1 : 1 ≤ (y.W 0 0 0).re - (y.V 0 0).re := by
      have hk := (c1Hat_iff P y).mp hy1 0
      simp_rw [fin1_erase_sum, zero_add, Fin.sum_univ_one, option_fin1_sum, P, hExtI,
        hWhat_eq, hVhat_eq, he0_re] at hk; linarith
    have hc2 : 1 ≤ (y.W 0 1 1).re + (y.V 1 1).re := by
      have hj := (c2Hat_iff P y).mp hy2 0; rw [liftedErPower_def] at hj
      simp_rw [Fin.sum_univ_one, option_fin1_sum, P, hExtE, hWhat_eq, hVhat_eq,
        channelTraceTerm_add, he1_re] at hj
      simp only [circ, hThresh, Real.exp_le_exp] at hj; linarith
    have hV00 : 0 ≤ (y.V 0 0).re := (Complex.nonneg_iff.mp (hV0.diag_nonneg (i := 0))).1
    have hObjY : prob2Obj y =
        4 * ((y.W 0 0 0).re + (y.W 0 1 1).re + (y.V 0 0).re + (y.V 1 1).re) := by
      rw [prob2Obj_def]; simp_rw [Fin.sum_univ_one, option_fin1_sum, hWhat_eq, hVhat_eq]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]; ring
    rw [hObjStar, hObjY]; linarith
  have hRank : (xStar.W 0).rank = 2 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2; rw [Matrix.rank_one, Fintype.card_fin]
  exact ⟨P, xStar, hWP, fun _ ↦ hEhPos, hFeas, hOpt, hRank⟩

/-- Concrete 2-antenna, 1-IR, 1-ER, 2-mode, 1-tile SWIPT instance with orthogonal tile
channels `(e₀, e₁)`, zero direct link, `pMax = 1`, and `0 < E_{req_0}` used for the rank-2
relaxed `(prob3)`/`(prob6)` and Algorithm 1 Line 9 counterexamples. -/
noncomputable def rankTwoRelaxedProb :
    SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 2) (Fin 1) :=
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let hChan : Fin 2 → Option (Fin 1) → EuclideanSpace ℂ (Fin 2) :=
    extChannel 0 (fun s _ ↦ if s = 0 then e₀ else e₁)
  let circ : EhCircuit := ⟨2, 1, 0⟩
  { hI := fun _ ↦ hChan, hE := fun _ ↦ hChan, sinrReq := fun _ ↦ 1, noiseVar := fun _ ↦ 1,
    ehCircuit := fun _ ↦ circ, ehReq := fun _ ↦ circ.harvestedPower (1 / 2), pMax := 1 }

lemma rankTwoRelaxedProb_def :
    rankTwoRelaxedProb =
      { hI := fun _ ↦ extChannel 0 (fun s _ ↦
          if s = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1])
        hE := fun _ ↦ extChannel 0 (fun s _ ↦
          if s = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1])
        sinrReq := fun _ ↦ 1, noiseVar := fun _ ↦ 1, ehCircuit := fun _ ↦ ⟨2, 1, 0⟩
        ehReq := fun _ ↦ EhCircuit.harvestedPower ⟨2, 1, 0⟩ (1 / 2), pMax := 1 } := by
  rfl

/-- Uniform fractional `b ≡ 1/2`, rank-2 `(1/2) I₂` optimal allocation for `rankTwoRelaxedProb`. -/
noncomputable def rankTwoRelaxedAlloc :
    LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1) :=
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0]
  let D₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, ((1 / 2 : ℝ) : ℂ)]
  { W := fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    W_hat := fun _ s t p q ↦
      if (s, t, p, q) = (0, some 0, 0, some 0) then D₀
      else if (s, t, p, q) = (1, some 0, 1, some 0) then D₁ else 0
    V := 0, V_hat := fun _ _ _ _ ↦ 0, b := fun _ _ ↦ 1 / 2
    beta := fun s t p q ↦
      if (s, t, p, q) = (0, some 0, 0, some 0) ∨ (s, t, p, q) = (1, some 0, 1, some 0)
      then 1 / 2 else 0 }

lemma rankTwoRelaxedAlloc_def :
    rankTwoRelaxedAlloc =
      { W := fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        W_hat := fun _ s t p q ↦
          if (s, t, p, q) = (0, some 0, 0, some 0)
          then Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0]
          else if (s, t, p, q) = (1, some 0, 1, some 0)
          then Matrix.diagonal ![0, ((1 / 2 : ℝ) : ℂ)] else 0
        V := 0, V_hat := fun _ _ _ _ ↦ 0, b := fun _ _ ↦ 1 / 2
        beta := fun s t p q ↦
          if (s, t, p, q) = (0, some 0, 0, some 0) ∨ (s, t, p, q) = (1, some 0, 1, some 0)
          then 1 / 2 else 0 } := by
  rfl

/-- Specification of `rankTwoRelaxedProb` and `rankTwoRelaxedAlloc`: well-posed with `0 < ehReq`,
feasible for `Prob3RelaxedFeasible`, optimal objective `1`, and no rank-`≤ 1` optimum. -/
theorem rankTwoRelaxedProb_spec :
    let P := rankTwoRelaxedProb
    let xStar := rankTwoRelaxedAlloc
    P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
    Prob3RelaxedFeasible P xStar ∧
    prob2Obj xStar = 1 ∧
    (∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y) ∧
    (∀ y, Prob3RelaxedFeasible P y → prob2Obj y = prob2Obj xStar → ¬ ((y.W 0).rank ≤ 1)) := by
  let P := rankTwoRelaxedProb
  let xStar := rankTwoRelaxedAlloc
  let circ : EhCircuit := ⟨2, 1, 0⟩
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0]
  let D₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, ((1 / 2 : ℝ) : ℂ)]
  have hcWP : 0 < circ.maxPower ∧ 0 < circ.sensitivity := by dsimp only [circ]; norm_num
  have hEhPos : 0 < circ.harvestedPower (1 / 2) :=
    circ.harvestedPower_zero ▸ circ.harvestedPower_strictMono hcWP.1 hcWP.2 (by norm_num)
  have hThresh : circ.thresholdConst (circ.harvestedPower (1 / 2)) = Real.exp (-(1 / 2 : ℝ)) := by
    simpa [circ] using circ.thresholdConst_harvestedPower (by norm_num) (1 / 2)
  have hWP : P.WellPosed := by
    dsimp only [P]; rw [rankTwoRelaxedProb_def, SwiptProblem.wellPosed_iff]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ hcWP.1, fun _ ↦ hcWP.2,
      fun _ ↦ ⟨hEhPos.le, circ.harvestedPower_lt_maxPower hcWP.1 (1 / 2)⟩, by norm_num⟩
  have hEhReq : ∀ j, 0 < P.ehReq j := fun _ ↦ by
    dsimp only [P]; rw [rankTwoRelaxedProb_def]; exact hEhPos
  have hf01 : ((0 : Fin 2) = 1) = False := by decide
  have hf10 : ((1 : Fin 2) = 0) = False := by decide
  have he00 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      channelTraceTerm (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) M = (M 0 0).re :=
    fun _ ↦ by rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have he11 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      channelTraceTerm (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![0, 1]) M = (M 1 1).re :=
    fun _ ↦ by rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have he01 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      channelTraceTerm (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) M = (M 0 1).re :=
    fun _ ↦ by rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have he10 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      channelTraceTerm (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0]) M = (M 1 0).re :=
    fun _ ↦ by rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp [dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have hct0L : ∀ (h : EuclideanSpace ℂ (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ),
      channelTraceTerm 0 h M = 0 := fun _ _ ↦ by
    rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp
  have hct0R : ∀ (h : EuclideanSpace ℂ (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ),
      channelTraceTerm h 0 M = 0 := fun _ _ ↦ by
    rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp
  have hD₀_psd : D₀.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
  have hD₁_psd : D₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
  have hhalf_D₀ : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₀).PosSemidef := by
    have : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₀ = D₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₀, D₁]
    rw [this]; exact hD₁_psd
  have hhalf_D₁ : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₁).PosSemidef := by
    have : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₁ = D₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₀, D₁]
    rw [this]; exact hD₀_psd
  have hFeas : Prob3RelaxedFeasible P xStar := by
    rw [prob3RelaxedFeasible_iff]
    refine ⟨?_, ?_, Matrix.PosSemidef.zero, fun _ ↦ ?_,
      fun _ _ ↦ by simp only [xStar, rankTwoRelaxedAlloc_def]; norm_num,
      fun _ ↦ by simp [xStar, rankTwoRelaxedAlloc_def], ?_, ?_, ?_⟩
    · rw [c1Hat_iff]; intro k; fin_cases k
      simp_rw [fin1_erase_sum, zero_add, Fin.sum_univ_two, option_fin1_sum]
      simp [P, rankTwoRelaxedProb_def, xStar, rankTwoRelaxedAlloc_def, extChannel_none,
        extChannel_some, hct0L, hct0R, channelTraceTerm_zero, he00, he11]; norm_num
    · rw [c2Hat_iff]; intro j; fin_cases j; rw [liftedErPower_def]
      simp_rw [Fin.sum_univ_two, option_fin1_sum, Fin.sum_univ_one]
      simp [P, rankTwoRelaxedProb_def, xStar, rankTwoRelaxedAlloc_def, extChannel_none,
        extChannel_some, hct0L, hct0R, channelTraceTerm_zero, he00, he11, hf01, hf10]
      norm_num [circ, hThresh]
    · simp only [xStar, rankTwoRelaxedAlloc_def]
      exact isHermitian_ofReal_smul Matrix.isHermitian_one
    · rw [c6_iff]; intro s t p q
      simp only [xStar, rankTwoRelaxedAlloc_def, Optimization.isMcCormickBound_iff]
      split_ifs <;> norm_num
    · rw [c7_iff]; intro k s t p q; fin_cases k
      by_cases h0 : (s, t, p, q) = (0, some 0, 0, some 0)
      · simp only [xStar, rankTwoRelaxedAlloc_def, P, rankTwoRelaxedProb_def, h0, ↓reduceIte,
          true_or, mul_one]
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sub_self, sub_zero]
        exact ⟨hhalf_D₀, hD₀_psd, hhalf_D₀, hD₀_psd⟩
      · by_cases h1 : (s, t, p, q) = (1, some 0, 1, some 0)
        · simp only [xStar, rankTwoRelaxedAlloc_def, P, rankTwoRelaxedProb_def, h1, ↓reduceIte,
            or_true, mul_one]
          rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sub_self, sub_zero]
          exact ⟨hhalf_D₁, hD₁_psd, hhalf_D₁, hD₁_psd⟩
        · simp only [xStar, rankTwoRelaxedAlloc_def, P, rankTwoRelaxedProb_def, h0, h1, ↓reduceIte,
            or_self, zero_mul, Complex.ofReal_zero, zero_smul, zero_sub, sub_zero, one_mul]
          have hhalf : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
              ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            push_cast; rw [← sub_smul]; norm_num
          refine ⟨Matrix.PosSemidef.zero, ?_, posSemidef_ofReal_smul (by norm_num) posSemidef_one,
            Matrix.PosSemidef.zero⟩
          rw [neg_sub, hhalf]; exact posSemidef_ofReal_smul (by norm_num) posSemidef_one
    · rw [c8_iff]; intro s t p q
      simp only [xStar, rankTwoRelaxedAlloc_def, P, rankTwoRelaxedProb_def, mul_one, sub_zero,
        zero_sub, sub_self]
      have hβ0 : 0 ≤ xStar.beta s t p q := by
        dsimp only [xStar]; rw [rankTwoRelaxedAlloc_def]; dsimp only; split_ifs <;> norm_num
      have hβ1 : 0 ≤ 1 - xStar.beta s t p q := by
        dsimp only [xStar]; rw [rankTwoRelaxedAlloc_def]; dsimp only; split_ifs <;> norm_num
      refine ⟨posSemidef_ofReal_smul hβ0 posSemidef_one, ?_,
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
      rw [neg_neg]; exact posSemidef_ofReal_smul hβ1 posSemidef_one
  have hObjStar : prob2Obj xStar = 1 := by
    rw [prob2Obj_def]; simp_rw [Fin.sum_univ_two, option_fin1_sum, Fin.sum_univ_one]
    simp [xStar, rankTwoRelaxedAlloc_def, Matrix.trace, hf01, hf10]; norm_num
  have hObjBound : ∀ y, Prob3RelaxedFeasible P y →
      1 ≤ prob2Obj y ∧
        (prob2Obj y = 1 →
          (y.W_hat 0 0 (some 0) 0 (some 0) 1 1).re = 0 ∧
          (y.W_hat 0 1 (some 0) 1 (some 0) 0 0).re = 0 ∧
          (∀ s t p q, (s, t, p, q) ≠ (0, some 0, 0, some 0) →
            (s, t, p, q) ≠ (1, some 0, 1, some 0) → y.W_hat 0 s t p q = 0) ∧
          (∀ s t p q, y.V_hat s t p q = 0)) := by
    intro y hy
    rw [prob3RelaxedFeasible_iff, c1Hat_iff, c7_iff, c8_iff] at hy
    rcases hy with ⟨hy1, _, _, _, _, _, _, hy7, hy8⟩
    have hc1 := hy1 0
    simp_rw [fin1_erase_sum, zero_add, Fin.sum_univ_two, option_fin1_sum] at hc1
    simp only [P, rankTwoRelaxedProb_def, extChannel_none, extChannel_some, div_one, one_mul,
      hf10, ↓reduceIte, hct0L, hct0R, zero_add, add_zero, he00, he11, he01, he10] at hc1
    have hWpsd : ∀ s t p q, (y.W_hat 0 s t p q).PosSemidef := fun s t p q ↦ (hy7 0 s t p q).2.2.2
    have hVpsd : ∀ s t p q, (y.V_hat s t p q).PosSemidef := fun s t p q ↦ (hy8 s t p q).2.2.2
    have htrW : ∀ s t p q, 0 ≤ (y.W_hat 0 s t p q).trace.re :=
      fun s t p q ↦ trace_re_nonneg_of_posSemidef (hWpsd s t p q)
    have htrV : ∀ s t p q, 0 ≤ (y.V_hat s t p q).trace.re :=
      fun s t p q ↦ trace_re_nonneg_of_posSemidef (hVpsd s t p q)
    have h10_re : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian → (M 1 0).re = (M 0 1).re := by
      intro M hM
      have hconj : conj (M 0 1) = M 1 0 := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq 1) 0
      rw [← hconj, Complex.conj_re]
    have hW00 := psd_fin2_offDiag_bound (hWpsd 0 (some 0) 0 (some 0))
    have hW11 := psd_fin2_offDiag_bound (hWpsd 1 (some 0) 1 (some 0))
    have hW01 := psd_fin2_offDiag_bound (hWpsd 0 (some 0) 1 (some 0))
    have hW10 := psd_fin2_offDiag_bound (hWpsd 1 (some 0) 0 (some 0))
    have hV00 := psd_fin2_offDiag_bound (hVpsd 0 (some 0) 0 (some 0))
    have hV11 := psd_fin2_offDiag_bound (hVpsd 1 (some 0) 1 (some 0))
    have hV01 := psd_fin2_offDiag_bound (hVpsd 0 (some 0) 1 (some 0))
    have hV10 := psd_fin2_offDiag_bound (hVpsd 1 (some 0) 0 (some 0))
    have hW10_re := h10_re _ (hWpsd 1 (some 0) 0 (some 0)).isHermitian
    have hV10_re := h10_re _ (hVpsd 1 (some 0) 0 (some 0)).isHermitian
    have htr00 : (y.W_hat 0 0 (some 0) 0 (some 0)).trace.re =
        (y.W_hat 0 0 (some 0) 0 (some 0) 0 0).re + (y.W_hat 0 0 (some 0) 0 (some 0) 1 1).re := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
    have htr11 : (y.W_hat 0 1 (some 0) 1 (some 0)).trace.re =
        (y.W_hat 0 1 (some 0) 1 (some 0) 0 0).re + (y.W_hat 0 1 (some 0) 1 (some 0) 1 1).re := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
    let term : Fin 2 → Option (Fin 1) → Fin 2 → Option (Fin 1) → ℝ := fun s t p q ↦
      if (s, t, p, q) = (0, some 0, 0, some 0) ∨ (s, t, p, q) = (1, some 0, 1, some 0) ∨
          (s, t, p, q) = (0, some 0, 1, some 0) ∨ (s, t, p, q) = (1, some 0, 0, some 0)
      then 0 else (y.W_hat 0 s t p q).trace.re + (y.V_hat s t p q).trace.re
    have hterm0 : ∀ s t p q, 0 ≤ term s t p q := fun s t p q ↦ by
      dsimp only [term]; split_ifs
      · exact le_rfl
      · exact add_nonneg (htrW s t p q) (htrV s t p q)
    set R := ∑ s : Fin 2, ∑ t : Option (Fin 1), ∑ p : Fin 2, ∑ q : Option (Fin 1), term s t p q
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hterm0 s t p q
    have hsum16 : prob2Obj y =
        ((y.W_hat 0 0 (some 0) 0 (some 0)).trace.re + (y.V_hat 0 (some 0) 0 (some 0)).trace.re) +
        ((y.W_hat 0 1 (some 0) 1 (some 0)).trace.re + (y.V_hat 1 (some 0) 1 (some 0)).trace.re) +
        ((y.W_hat 0 0 (some 0) 1 (some 0)).trace.re + (y.V_hat 0 (some 0) 1 (some 0)).trace.re) +
        ((y.W_hat 0 1 (some 0) 0 (some 0)).trace.re + (y.V_hat 1 (some 0) 0 (some 0)).trace.re) +
        R := by
      rw [prob2Obj_def]; dsimp only [R]
      simp_rw [Fin.sum_univ_two, option_fin1_sum, Fin.sum_univ_one, Matrix.trace_add,
        Complex.add_re]
      simp only [term, Prod.mk.injEq, hf01, hf10, reduceCtorEq, and_true, and_false,
        false_or, true_or, ↓reduceIte, add_zero]; ring
    have hgap :
        1 + (y.W_hat 0 0 (some 0) 0 (some 0) 1 1).re + (y.W_hat 0 1 (some 0) 1 (some 0) 0 0).re +
          (1 / 2 : ℝ) * (y.W_hat 0 0 (some 0) 1 (some 0)).trace.re +
          (1 / 2 : ℝ) * (y.W_hat 0 1 (some 0) 0 (some 0)).trace.re +
          (y.V_hat 0 (some 0) 0 (some 0)).trace.re + (y.V_hat 1 (some 0) 1 (some 0)).trace.re +
          (1 / 2 : ℝ) * (y.V_hat 0 (some 0) 1 (some 0)).trace.re +
          (1 / 2 : ℝ) * (y.V_hat 1 (some 0) 0 (some 0)).trace.re + R ≤ prob2Obj y := by
      rw [hsum16]
      linarith [hc1, hW00.1, hW00.2.1, hW11.1, hW11.2.1, hW01.2.2.2.1, hW10.2.2.2.1,
        hV00.1, hV11.2.1, hV01.2.2.2.2, hV10.2.2.2.2, hW10_re, hV10_re, htr00, htr11]
    have hge1 : 1 ≤ prob2Obj y := by
      linarith only [hgap, hR0, hW00.2.1, hW11.1, htrW 0 (some 0) 1 (some 0),
        htrW 1 (some 0) 0 (some 0), htrV 0 (some 0) 0 (some 0), htrV 1 (some 0) 1 (some 0),
        htrV 0 (some 0) 1 (some 0), htrV 1 (some 0) 0 (some 0)]
    refine ⟨hge1, fun hy1eq ↦ ?_⟩
    rw [hy1eq] at hgap
    have htW01 := htrW 0 (some 0) 1 (some 0); have htW10 := htrW 1 (some 0) 0 (some 0)
    have htV00 := htrV 0 (some 0) 0 (some 0); have htV11 := htrV 1 (some 0) 1 (some 0)
    have htV01 := htrV 0 (some 0) 1 (some 0); have htV10 := htrV 1 (some 0) 0 (some 0)
    have hZ :
        (y.W_hat 0 0 (some 0) 0 (some 0) 1 1).re = 0 ∧
        (y.W_hat 0 1 (some 0) 1 (some 0) 0 0).re = 0 ∧
        (y.W_hat 0 0 (some 0) 1 (some 0)).trace.re = 0 ∧
        (y.W_hat 0 1 (some 0) 0 (some 0)).trace.re = 0 ∧
        (y.V_hat 0 (some 0) 0 (some 0)).trace.re = 0 ∧
        (y.V_hat 1 (some 0) 1 (some 0)).trace.re = 0 ∧
        (y.V_hat 0 (some 0) 1 (some 0)).trace.re = 0 ∧
        (y.V_hat 1 (some 0) 0 (some 0)).trace.re = 0 ∧ R = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hgap, hW00.2.1, hW11.1, htW01, htW10, htV00, htV11, htV01, htV10, hR0]
    have hR_term : ∀ s t p q,
        (s, t, p, q) ≠ (0, some 0, 0, some 0) → (s, t, p, q) ≠ (1, some 0, 1, some 0) →
        (s, t, p, q) ≠ (0, some 0, 1, some 0) → (s, t, p, q) ≠ (1, some 0, 0, some 0) →
        (y.W_hat 0 s t p q).trace.re = 0 ∧ (y.V_hat s t p q).trace.re = 0 := by
      have hterm_z : ∀ s t p q, term s t p q = 0 := fun s t p q ↦ by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ Finset.sum_nonneg fun t' _ ↦
          Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ hterm0 s' t' p' q').mp
          hZ.2.2.2.2.2.2.2.2 s (Finset.mem_univ s)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦ Finset.sum_nonneg fun p' _ ↦
          Finset.sum_nonneg fun q' _ ↦ hterm0 s t' p' q').mp h1 t (Finset.mem_univ t)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦
          hterm0 s t p' q').mp h2 p (Finset.mem_univ p)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ hterm0 s t p q').mp h3 q
          (Finset.mem_univ q)
      intro s t p q h00 h11 h01 h10
      have hle0 := hterm_z s t p q; dsimp only [term] at hle0
      rw [ite_eq_right_iff.mpr fun h ↦
        absurd h (not_or.mpr ⟨h00, not_or.mpr ⟨h11, not_or.mpr ⟨h01, h10⟩⟩⟩)] at hle0
      exact ⟨by linarith [htrW s t p q, htrV s t p q], by linarith [htrW s t p q, htrV s t p q]⟩
    refine ⟨hZ.1, hZ.2.1, ?_, ?_⟩
    · intro s t p q h00 h11
      refine psd_fin2_eq_zero_of_trace_re_eq_zero (hWpsd s t p q) ?_
      by_cases h01 : (s, t, p, q) = (0, some 0, 1, some 0)
      · simp only [Prod.mk.injEq] at h01; rcases h01 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.1
      · by_cases h10 : (s, t, p, q) = (1, some 0, 0, some 0)
        · simp only [Prod.mk.injEq] at h10; rcases h10 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.2.1
        · exact (hR_term s t p q h00 h11 h01 h10).1
    · intro s t p q
      refine psd_fin2_eq_zero_of_trace_re_eq_zero (hVpsd s t p q) ?_
      by_cases h00 : (s, t, p, q) = (0, some 0, 0, some 0)
      · simp only [Prod.mk.injEq] at h00; rcases h00 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.2.2.1
      · by_cases h11 : (s, t, p, q) = (1, some 0, 1, some 0)
        · simp only [Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.2.2.2.1
        · by_cases h01 : (s, t, p, q) = (0, some 0, 1, some 0)
          · simp only [Prod.mk.injEq] at h01
            rcases h01 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.2.2.2.2.1
          · by_cases h10 : (s, t, p, q) = (1, some 0, 0, some 0)
            · simp only [Prod.mk.injEq] at h10
              rcases h10 with ⟨rfl, rfl, rfl, rfl⟩; exact hZ.2.2.2.2.2.2.2.1
            · exact (hR_term s t p q h00 h11 h01 h10).2
  have hOpt : ∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y := fun y hy ↦ by
    rw [hObjStar]; exact (hObjBound y hy).1
  have hNoRankOne : ∀ y, Prob3RelaxedFeasible P y → prob2Obj y = prob2Obj xStar →
      ¬ ((y.W 0).rank ≤ 1) := by
    intro y hy hyObj hRank
    rw [hObjStar] at hyObj
    obtain ⟨h00_11, h11_00, hW_zero, hV_zero⟩ := (hObjBound y hy).2 hyObj
    rw [prob3RelaxedFeasible_iff, c1Hat_iff, c6_iff, c7_iff] at hy
    rcases hy with ⟨hy1, _, _, hyW, hyb, hybSum, hy6, hy7, _⟩
    have hW_psd : (y.W 0).PosSemidef := by
      have := (hy7 0 0 (some 0) 0 (some 0)).2.2.1.add (hy7 0 0 (some 0) 0 (some 0)).2.2.2
      simpa using this
    set a : ℝ := (y.W_hat 0 0 (some 0) 0 (some 0) 0 0).re
    set b : ℝ := (y.W_hat 0 1 (some 0) 1 (some 0) 1 1).re
    have ha0 : 0 ≤ a := (psd_fin2_offDiag_bound (hy7 0 0 (some 0) 0 (some 0)).2.2.2).1
    have hb0 : 0 ≤ b := (psd_fin2_offDiag_bound (hy7 0 1 (some 0) 1 (some 0)).2.2.2).2.1
    have hA00_eq : y.W_hat 0 0 (some 0) 0 (some 0) = Matrix.diagonal ![(a : ℂ), 0] := by
      obtain ⟨h01, h10, him0, him1⟩ :=
        psd_fin2_diag_zero_of_entry_zero (hy7 0 0 (some 0) 0 (some 0)).2.2.2 (Or.inr h00_11)
      ext i j; fin_cases i <;> fin_cases j
      · exact Complex.ext rfl him0
      · simp [h01]
      · simp [h10]
      · simp [Complex.ext_iff, h00_11, him1]
    have hA11_eq : y.W_hat 0 1 (some 0) 1 (some 0) = Matrix.diagonal ![0, (b : ℂ)] := by
      obtain ⟨h01, h10, him0, him1⟩ :=
        psd_fin2_diag_zero_of_entry_zero (hy7 0 1 (some 0) 1 (some 0)).2.2.2 (Or.inl h11_00)
      ext i j; fin_cases i <;> fin_cases j
      · simp [Complex.ext_iff, h11_00, him0]
      · simp [h01]
      · simp [h10]
      · exact Complex.ext rfl him1
    have hab_ge : 1 ≤ a + b := by
      have hc1 := hy1 0
      simp_rw [fin1_erase_sum, zero_add, Fin.sum_univ_two, option_fin1_sum] at hc1
      simp only [P, rankTwoRelaxedProb_def, extChannel_none, extChannel_some, div_one, one_mul,
        hf10, ↓reduceIte, hct0L, hct0R, zero_add, add_zero, hV_zero, channelTraceTerm_zero] at hc1
      rw [hW_zero 0 (some 0) 1 (some 0) (by decide) (by decide),
        hW_zero 1 (some 0) 0 (some 0) (by decide) (by decide),
        channelTraceTerm_zero, channelTraceTerm_zero, he00, he11] at hc1; linarith
    have hab_le : a + b ≤ 1 := by
      have hObj' := hyObj; rw [prob2Obj_def] at hObj'
      have htrW : ∀ s t p q, 0 ≤ (y.W_hat 0 s t p q).trace.re :=
        fun s t p q ↦ trace_re_nonneg_of_posSemidef (hy7 0 s t p q).2.2.2
      have hle : ∀ s t₀ p₀ q₀, (y.W_hat 0 s t₀ p₀ q₀).trace.re ≤
          ∑ t : Option (Fin 1), ∑ p : Fin 2, ∑ q : Option (Fin 1),
            (y.W_hat 0 s t p q).trace.re := fun s t₀ p₀ q₀ ↦
        (Finset.single_le_sum (f := fun q : Option (Fin 1) ↦ (y.W_hat 0 s t₀ p₀ q).trace.re)
          (fun _ _ ↦ htrW _ _ _ _) (Finset.mem_univ q₀)).trans
        ((Finset.single_le_sum (f := fun p : Fin 2 ↦ ∑ q : Option (Fin 1),
            (y.W_hat 0 s t₀ p q).trace.re)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ htrW _ _ _ _) (Finset.mem_univ p₀)).trans
        (Finset.single_le_sum (f := fun t : Option (Fin 1) ↦ ∑ p : Fin 2, ∑ q : Option (Fin 1),
            (y.W_hat 0 s t p q).trace.re)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ htrW _ _ _ _)
          (Finset.mem_univ t₀)))
      have ha_tr : (y.W_hat 0 0 (some 0) 0 (some 0)).trace.re = a := by simp [hA00_eq, Matrix.trace]
      have hb_tr : (y.W_hat 0 1 (some 0) 1 (some 0)).trace.re = b := by simp [hA11_eq, Matrix.trace]
      simp_rw [Fin.sum_univ_one, hV_zero, add_zero] at hObj'; rw [Fin.sum_univ_two] at hObj'
      rw [← ha_tr, ← hb_tr, ← hObj']
      exact add_le_add (hle 0 (some 0) 0 (some 0)) (hle 1 (some 0) 1 (some 0))
    have hW_det : (y.W 0).det = 0 := by
      by_contra hdet
      have hRank2 : (y.W 0).rank = 2 :=
        (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 2)
      omega
    have hW_det_re : (y.W 0 0 0).re * (y.W 0 1 1).re = Complex.normSq (y.W 0 0 1) := by
      have hdet0 := hW_det; rw [Matrix.det_fin_two] at hdet0
      have hre0 := congr_arg Complex.re hdet0
      have hconj : y.W 0 1 0 = conj (y.W 0 0 1) := ((hyW 0).apply 1 0).symm
      have h00_im : (y.W 0 0 0).im = 0 :=
        ((Complex.nonneg_iff.mp (hW_psd.diag_nonneg (i := 0))).2).symm
      have h11_im : (y.W 0 1 1).im = 0 :=
        ((Complex.nonneg_iff.mp (hW_psd.diag_nonneg (i := 1))).2).symm
      rw [hconj, Complex.mul_conj] at hre0
      simp only [Complex.sub_re, Complex.mul_re, h00_im, h11_im, mul_zero, sub_zero,
        Complex.ofReal_re, Complex.zero_re] at hre0
      linarith only [hre0]
    have hsub00 := psd_fin2_offDiag_bound (hy7 0 0 (some 0) 0 (some 0)).2.2.1
    have hsub11 := psd_fin2_offDiag_bound (hy7 0 1 (some 0) 1 (some 0)).2.2.1
    have h00_le : a ≤ (y.W 0 0 0).re := by
      have h := hsub00.1
      simp only [hA00_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Complex.sub_re, Complex.ofReal_re] at h; linarith only [h]
    have h11_le : b ≤ (y.W 0 1 1).re := by
      have h := hsub11.2.1
      simp only [hA11_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Complex.sub_re, Complex.ofReal_re] at h; linarith only [h]
    have hcs_sub00 : Complex.normSq (y.W 0 0 1) ≤ ((y.W 0 0 0).re - a) * (y.W 0 1 1).re := by
      have h := hsub00.2.2.1
      simp only [hA00_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Complex.sub_re, Complex.ofReal_re] at h; exact h
    have hab_mul_zero : a * b = 0 := by
      have h1 : a * (y.W 0 1 1).re ≤ 0 := by
        have hle := hW_det_re ▸ hcs_sub00; rw [sub_mul] at hle; linarith only [hle]
      have h2 : a * b ≤ a * (y.W 0 1 1).re := mul_le_mul_of_nonneg_left h11_le ha0
      linarith only [h1, h2, mul_nonneg ha0 hb0]
    have hsplit : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
      rcases mul_eq_zero.mp hab_mul_zero with ha0' | hb0'
      · exact Or.inr ⟨ha0', by linarith only [hab_ge, hab_le, ha0']⟩
      · exact Or.inl ⟨by linarith only [hab_ge, hab_le, hb0'], hb0'⟩
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin 2, 1 / 2 ≤ y.b s₀ none := by
      have hsum := hybSum none; rw [Fin.sum_univ_two] at hsum
      by_cases h0 : 1 / 2 ≤ y.b 0 none
      · exact ⟨0, h0⟩
      · exact ⟨1, by linarith only [hsum, h0]⟩
    have hne : ∀ s' s'' : Fin 2,
        (s', (some 0 : Option (Fin 1)), s₀, (none : Option (Fin 1))) ≠
          (s'', (some 0 : Option (Fin 1)), s'', (some 0 : Option (Fin 1))) :=
      fun _ _ h ↦ by simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
    obtain ⟨s', hs'_eq, hs'_le⟩ : ∃ s' : Fin 2,
        (y.W_hat 0 s' (some 0) s' (some 0) s' s').re = 1 ∧ 1 ≤ (y.W 0 s' s').re := by
      rcases hsplit with ⟨ha1, _⟩ | ⟨_, hb1⟩
      · exact ⟨0, ha1, by linarith only [h00_le, ha1]⟩
      · exact ⟨1, hb1, by linarith only [h11_le, hb1]⟩
    have h7a : (1 : ℝ) ≤ y.beta s' (some 0) s' (some 0) := by
      have hre :=
        (Complex.nonneg_iff.mp ((hy7 0 s' (some 0) s' (some 0)).1.diag_nonneg (i := s'))).1
      simp only [P, rankTwoRelaxedProb_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hre
      linarith only [hre, hs'_eq]
    have h6a := (Optimization.isMcCormickBound_iff _ _ _ _).mp (hy6 s' (some 0) s' (some 0)).1
    have h6b := (Optimization.isMcCormickBound_iff _ _ _ _).mp (hy6 s' (some 0) s₀ none).1
    have hre := (Complex.nonneg_iff.mp ((hy7 0 s' (some 0) s₀ none).2.1.diag_nonneg (i := s'))).1
    rw [hW_zero s' (some 0) s₀ none (hne s' 0) (hne s' 1)] at hre
    simp only [P, rankTwoRelaxedProb_def, Matrix.zero_apply, zero_sub, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.neg_re,
      Complex.sub_re, Complex.ofReal_re] at hre
    linarith only [(hyb s' (some 0)).2, h6a.2.1, h7a, h6b.2.2.1, hs₀, hs'_le, hre]
  exact ⟨hWP, hEhReq, hFeas, hObjStar, hOpt, hNoRankOne⟩

/-- Counterexample 2 to Theorem 1 (`arXiv:2104.03346v1`, Section IV-B, L441):
when continuous relaxation `C̃4` (`0 ≤ b_{s,t} ≤ 1`) is active with positive dimensions
(`N_T = 2`, `K = 1`, `J = 1`, `S = 2`, `T = 1`) and `0 < E_{req_0}`, the unique global minimum
of rank-relaxed `(prob3)` has value `1` and satisfies `rank(W₀*) = 2`, and NO optimal solution
of rank-relaxed `(prob3)` satisfies `rank(W₀) ≤ 1`. -/
theorem theorem1_relaxed_prob3_no_rankOne_optimum :
    ∃ (P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (xStar : LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1)),
      P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
      Prob3RelaxedFeasible P xStar ∧
      prob2Obj xStar = 1 ∧
      (∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y) ∧
      (∀ y, Prob3RelaxedFeasible P y → prob2Obj y = prob2Obj xStar → ¬ ((y.W 0).rank ≤ 1)) :=
  ⟨rankTwoRelaxedProb, rankTwoRelaxedAlloc, rankTwoRelaxedProb_spec⟩

/-- Rank-2 obstruction in the relaxed SCA subproblem `(prob6)` (Section IV-C, L562):
at uniform fractional reference point `bPrev ≡ 1/2`, the rank-relaxed objective `scaSurrogateObj χ
bPrev` shifts `prob2Obj` by the constant `χ`, so for every penalty `χ : ℝ` the global minimum over
`Prob3RelaxedFeasible` still has `rank(W₀*) = 2` and admits no `rank(W₀) ≤ 1` optimum. -/
theorem prob6_relaxed_rankTwo_counterexample :
    ∃ (P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (xStar : LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1)),
      let bPrev : Fin 2 → Option (Fin 1) → ℝ := fun _ _ ↦ 1 / 2
      P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
      Prob3RelaxedFeasible P xStar ∧
      (xStar.W 0).rank = 2 ∧
      ∀ χ : ℝ,
        (∀ y, Prob3RelaxedFeasible P y →
          scaSurrogateObj χ bPrev xStar ≤ scaSurrogateObj χ bPrev y) ∧
        (∀ y, Prob3RelaxedFeasible P y →
          scaSurrogateObj χ bPrev y = scaSurrogateObj χ bPrev xStar → ¬ ((y.W 0).rank ≤ 1)) := by
  let bPrev : Fin 2 → Option (Fin 1) → ℝ := fun _ _ ↦ 1 / 2
  obtain ⟨hWP, hEh, hFeas, hObjStar, hOpt, hNoRank⟩ := rankTwoRelaxedProb_spec
  have hShift : ∀ (χ : ℝ) (y : LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1)),
      scaSurrogateObj χ bPrev y = prob2Obj y + χ := by
    intro χ y; rw [scaSurrogateObj_def]
    have hconst : ∑ s : Fin 2, ∑ t : Option (Fin 1),
        (y.b s t - 2 * y.b s t * bPrev s t + bPrev s t ^ 2) = 1 := by
      have hterm : ∀ s t, y.b s t - 2 * y.b s t * bPrev s t + bPrev s t ^ 2 = (1 / 4 : ℝ) :=
        fun s t ↦ by simp only [bPrev]; ring
      simp_rw [hterm, Fin.sum_univ_two, option_fin1_sum]; norm_num
    rw [hconst, mul_one]
  have hRank2 : (rankTwoRelaxedAlloc.W 0).rank = 2 := by
    have hdiag : rankTwoRelaxedAlloc.W 0 =
        Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rankTwoRelaxedAlloc_def]
    have hdet : (rankTwoRelaxedAlloc.W 0).det ≠ 0 := by rw [hdiag, Matrix.det_diagonal]; simp
    exact (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 2)
  refine ⟨rankTwoRelaxedProb, rankTwoRelaxedAlloc, hWP, hEh, hFeas, hRank2, fun χ ↦ ⟨?_, ?_⟩⟩
  · intro y hy; rw [hShift χ, hShift χ]; linarith [hOpt y hy]
  · intro y hy hyEq; rw [hShift χ, hShift χ] at hyEq; exact hNoRank y hy (by linarith)

/-- Divergence between unboxed `(prob1)` (`Large_IRS_SWIPT.tex:338-344`, no `P^{max}` constraint)
and big-M boxed `(prob2)` (`C7`–`C8`, `L380`) when `P.pMax` excludes lower-cost `(prob1)`
policies: on a well-posed instance with `P.pMax = 1` and `0 < E_{req_0}`, unboxed `(prob1)`
achieves `prob1Obj = 9 / 8` while every `Prob1BoxFeasible` policy satisfies `prob1Obj ≥ 3 / 2`
and every `Prob2Feasible` allocation satisfies `prob2Obj ≥ 6`, attaining `6` at a lifted policy
that is `(prob2)`-optimal yet not `(prob1)`-optimal. -/
theorem prob1_vs_prob2_pMax_divergence :
    ∃ (P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (w₁ wBox : Fin 1 → EuclideanSpace ℂ (Fin 2)) (V₁ VBox : Matrix (Fin 2) (Fin 2) ℂ)
      (b₁ : Fin 1 → Option (Fin 1) → ℝ),
      P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
      Prob1Feasible P w₁ V₁ b₁ ∧ prob1Obj w₁ V₁ = 9 / 8 ∧
      IsProb2Optimal P (liftPolicy wBox VBox b₁) ∧
      prob1Obj wBox VBox = 3 / 2 ∧ prob2Obj (liftPolicy wBox VBox b₁) = 6 ∧
      (∀ w V b, Prob1BoxFeasible P w V b → 3 / 2 ≤ prob1Obj w V) ∧
      (∀ x, Prob2Feasible P x → 6 ≤ prob2Obj x) ∧
      (∀ w V b, Prob1BoxFeasible P w V b → ¬ IsProb1Optimal P w V b) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let hEvec : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • e₀ + e₁
  let circ : EhCircuit := ⟨10, 1, 0⟩
  let P : SwiptProblem (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { hI := fun _ ↦ extChannel 0 (fun _ _ ↦ e₀), hE := fun _ ↦ extChannel 0 (fun _ _ ↦ hEvec)
      sinrReq := fun _ ↦ 1, noiseVar := fun _ ↦ 1
      ehCircuit := fun _ ↦ circ, ehReq := fun _ ↦ circ.harvestedPower (9 / 2), pMax := 1 }
  let w₁ : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ ((Real.sqrt (9 / 8) : ℝ) : ℂ) • e₀
  let wBox : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀
  let VBox : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, ((1 / 2 : ℝ) : ℂ)]
  let b₁ : Fin 1 → Option (Fin 1) → ℝ := fun _ _ ↦ 1
  have hcWP : 0 < circ.maxPower ∧ 0 < circ.sensitivity := by dsimp only [circ]; norm_num
  have hEhPos : 0 < circ.harvestedPower (9 / 2) :=
    circ.harvestedPower_zero ▸ circ.harvestedPower_strictMono hcWP.1 hcWP.2 (by norm_num)
  have hWP : P.WellPosed := (SwiptProblem.wellPosed_iff P).mpr
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ hcWP.1, fun _ ↦ hcWP.2,
      fun _ ↦ ⟨hEhPos.le, circ.harvestedPower_lt_maxPower hcWP.1 (9 / 2)⟩, by norm_num⟩
  have hb1Sos : ∀ t : Option (Fin 1), Optimization.IsSos1 (fun s ↦ b₁ s t) := fun _ ↦
    (Optimization.isSos1_iff _).mpr ⟨fun _ ↦ Or.inr rfl, by simp [b₁]⟩
  have hb1_eq : ∀ b : Fin 1 → Option (Fin 1) → ℝ,
      (∀ t, Optimization.IsSos1 (fun s ↦ b s t)) → ∀ t, b 0 t = 1 := fun b hb t ↦ by
    simpa [Fin.sum_univ_one] using ((Optimization.isSos1_iff _).mp (hb t)).2
  have heffI : ∀ b, (∀ t, Optimization.IsSos1 (fun s ↦ b s t)) →
      effectiveChannel (P.hI 0) b = e₀ := fun b hb ↦ by
    rw [effectiveChannel_def, Fin.sum_univ_one, option_fin1_sum]
    simp [P, extChannel_none, extChannel_some, hb1_eq b hb none, hb1_eq b hb (some 0)]
  have heffE : ∀ b, (∀ t, Optimization.IsSos1 (fun s ↦ b s t)) →
      effectiveChannel (P.hE 0) b = hEvec := fun b hb ↦ by
    rw [effectiveChannel_def, Fin.sum_univ_one, option_fin1_sum]
    simp [P, extChannel_none, extChannel_some, hb1_eq b hb none, hb1_eq b hb (some 0)]
  have hInnerE0 : ∀ v : EuclideanSpace ℂ (Fin 2), inner ℂ e₀ v = v.ofLp 0 := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, dotProduct, Fin.sum_univ_two]
  have hInnerHE : ∀ v : EuclideanSpace ℂ (Fin 2), inner ℂ hEvec v = 2 * v.ofLp 0 + v.ofLp 1 :=
    fun v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [hEvec, e₀, e₁, dotProduct, Fin.sum_univ_two, map_ofNat]; ring
  have hqE0 : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, quadForm e₀ e₀ V = V 0 0 := fun V ↦ by
    rw [quadForm_def]; simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hNormEq : ∀ u : EuclideanSpace ℂ (Fin 2),
      ‖u‖ ^ 2 = Complex.normSq (u.ofLp 0) + Complex.normSq (u.ofLp 1) := fun u ↦ by
    rw [← trace_outerProd_re, outerProd_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Fin.sum_univ_two, Complex.mul_conj, Complex.add_re, Complex.ofReal_re]
  have hsq98 : ‖((Real.sqrt (9 / 8) : ℝ) : ℂ)‖ ^ 2 = 9 / 8 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have h1_feas : Prob1Feasible P w₁ 0 b₁ := (prob1Feasible_iff P w₁ 0 b₁).mpr
    ⟨fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [irSinr_def, fin1_erase_sum, zero_add, heffI b₁ hb1Sos, hInnerE0, hqE0,
        Matrix.zero_apply, Complex.zero_re, zero_add]
      simp only [w₁, P, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₀, Matrix.cons_val_zero,
        mul_one, hsq98, div_one]; norm_num,
     fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have hEr : erReceivedPower P w₁ 0 b₁ 0 = 9 / 2 := by
        rw [erReceivedPower_def, Fin.sum_univ_one, heffE b₁ hb1Sos, hInnerHE, quadForm_def,
          Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, add_zero]
        have h92 : ‖(2 : ℂ) * ((Real.sqrt (9 / 8) : ℝ) : ℂ)‖ ^ 2 = 9 / 2 := by
          rw [show (2 : ℂ) * ((Real.sqrt (9 / 8) : ℝ) : ℂ) =
            ((2 * Real.sqrt (9 / 8) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        simpa [w₁, e₀] using h92
      simp only [P, hEr, le_refl], Matrix.PosSemidef.zero, hb1Sos⟩
  have h1_obj : prob1Obj w₁ 0 = 9 / 8 := by
    rw [prob1Obj_def, Fin.sum_univ_one, Matrix.trace_zero, Complex.zero_re, add_zero, hNormEq]
    simp [w₁, e₀, Complex.normSq_ofReal]
  have hBoxLower : ∀ w V b, Prob1BoxFeasible P w V b → 3 / 2 ≤ prob1Obj w V := by
    intro w V b hB
    obtain ⟨h1, hWp, _⟩ := (prob1BoxFeasible_iff P w V b).mp hB
    obtain ⟨hc1, hc2, hV, hbSos⟩ := (prob1Feasible_iff P w V b).mp h1
    set n₀ := Complex.normSq ((w 0).ofLp 0); set n₁ := Complex.normSq ((w 0).ofLp 1)
    have hn0_nn : 0 ≤ n₀ := Complex.normSq_nonneg _
    have hn1_nn : 0 ≤ n₁ := Complex.normSq_nonneg _
    have hV00_nn : 0 ≤ (V 0 0).re := (Complex.nonneg_iff.mp (hV.diag_nonneg (i := 0))).1
    have hsinr : (V 0 0).re + 1 ≤ n₀ := by
      have hk := hc1 0
      rw [irSinr_def, fin1_erase_sum, zero_add, heffI b hbSos, hInnerE0, hqE0] at hk
      dsimp only [P] at hk
      rw [le_div_iff₀ (by linarith)] at hk
      change (V 0 0).re + 1 ≤ Complex.normSq ((w 0).ofLp 0)
      rw [Complex.normSq_eq_norm_sq]; linarith
    have hw_le1 : n₀ + n₁ ≤ 1 := by
      have hqf := quadForm_self_re_nonneg (w 0) (hWp 0)
      have hsub : quadForm (w 0) (w 0) (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          outerProd (w 0)) = quadForm (w 0) (w 0) 1 - quadForm (w 0) (w 0) (outerProd (w 0)) := by
        rw [quadForm_def, Matrix.sub_mulVec, dotProduct_sub, Complex.ofReal_one, one_smul,
          ← quadForm_def, ← quadForm_def]
      have hq1 : (quadForm (w 0) (w 0) (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = n₀ + n₁ := by
        rw [quadForm_def]
        simp [dotProduct, Fin.sum_univ_two, n₀, n₁, Complex.normSq_apply]
      have hq2 : (quadForm (w 0) (w 0) (outerProd (w 0))).re = (n₀ + n₁) ^ 2 := by
        rw [quadForm_outerProd_re, EuclideanSpace.inner_eq_star_dotProduct]
        have hdot : (w 0).ofLp ⬝ᵥ star (w 0).ofLp = ((n₀ + n₁ : ℝ) : ℂ) := by
          simp [dotProduct, Fin.sum_univ_two, n₀, n₁, Complex.mul_conj]
        rw [hdot, Complex.norm_real, Real.norm_of_nonneg (add_nonneg hn0_nn hn1_nn)]
      rw [hsub, Complex.sub_re, hq1, hq2] at hqf
      have hpos : 0 < n₀ + n₁ := by linarith
      nlinarith
    have hn0_eq : n₀ = 1 := by linarith
    have hn1_eq : n₁ = 0 := by linarith
    have hV00_re : (V 0 0).re = 0 := by linarith
    have hw1_0 : (w 0).ofLp 1 = 0 := Complex.normSq_eq_zero.mp hn1_eq
    obtain ⟨hV01, hV10, hV00_im, _⟩ := psd_fin2_diag_zero_of_entry_zero hV (Or.inl hV00_re)
    have hV00_0 : V 0 0 = 0 := Complex.ext hV00_re hV00_im
    have hqHE_V : (quadForm hEvec hEvec V).re = (V 1 1).re := by
      rw [quadForm_def]
      simp [hEvec, e₀, e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hV00_0, hV01, hV10]
    have hEr_eq : erReceivedPower P w V b 0 = 4 + (V 1 1).re := by
      rw [erReceivedPower_def, Fin.sum_univ_one, heffE b hbSos, hInnerHE, hw1_0, add_zero, hqHE_V,
        show ‖(2 : ℂ) * (w 0).ofLp 0‖ ^ 2 = 4 * n₀ by
          rw [norm_mul, mul_pow, show ‖(2 : ℂ)‖ ^ 2 = 4 by norm_num, ← Complex.normSq_eq_norm_sq]]
      rw [hn0_eq, mul_one]
    have hEh_ge : 9 / 2 ≤ erReceivedPower P w V b 0 := by
      have h0 := hc2 0; simp only [P] at h0
      exact (circ.harvestedPower_strictMono hcWP.1 hcWP.2).le_iff_le.mp h0
    rw [prob1Obj_def, Fin.sum_univ_one, hNormEq]
    change 3 / 2 ≤ n₀ + n₁ + V.trace.re
    rw [hn0_eq, hn1_eq, add_zero]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, hV00_re,
      zero_add]
    linarith [hEh_ge, hEr_eq]
  have h2Lower : ∀ x, Prob2Feasible P x → 6 ≤ prob2Obj x := by
    intro x hx
    obtain ⟨w, hw, h1x, hobj⟩ := prob2_to_prob1 hWP hx
    have hxb := prob3RelaxedFeasible_bounds
      ((prob3Feasible_iff P x).mp ((prob2Feasible_iff P x).mp hx).1).1
    have hBox : Prob1BoxFeasible P w x.V x.b := (prob1BoxFeasible_iff P w x.V x.b).mpr
      ⟨h1x, fun k ↦ by rw [← hw k]; exact (hxb.1 k).2, hxb.2.2.1.2⟩
    have hle := hBoxLower w x.V x.b hBox
    rw [Fintype.card_fin] at hobj; norm_num at hobj; linarith
  have hBox_feas : Prob1BoxFeasible P wBox VBox b₁ := by
    have hVbox0 : VBox.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    have h1box : Prob1Feasible P wBox VBox b₁ := (prob1Feasible_iff P wBox VBox b₁).mpr
      ⟨fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [irSinr_def, fin1_erase_sum, zero_add, heffI b₁ hb1Sos, hInnerE0, hqE0]
        simp [wBox, VBox, P, e₀],
       fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hEr : erReceivedPower P wBox VBox b₁ 0 = 9 / 2 := by
          rw [erReceivedPower_def, Fin.sum_univ_one, heffE b₁ hb1Sos, hInnerHE, quadForm_def]
          simp [wBox, VBox, hEvec, e₀, e₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
        simp only [P, hEr, le_refl], hVbox0, hb1Sos⟩
    have hWp : ∀ k,
        (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - outerProd (wBox k)).PosSemidef :=
      fun _ ↦ by
        have : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - outerProd (wBox 0) =
            Matrix.diagonal ![0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [wBox, e₀, outerProd_apply]
        rw [this]; exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
          fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    have hVp : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - VBox).PosSemidef := by
      have : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - VBox =
          Matrix.diagonal ![1, ((1 / 2 : ℝ) : ℂ)] := by
        ext i j; (fin_cases i <;> fin_cases j <;> simp [VBox]); norm_num
      rw [this]; exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
        fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    exact (prob1BoxFeasible_iff P wBox VBox b₁).mpr ⟨h1box, hWp, hVp⟩
  have hBox_obj : prob1Obj wBox VBox = 3 / 2 := by
    rw [prob1Obj_def, Fin.sum_univ_one, hNormEq]
    simp [wBox, VBox, e₀, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hBox_2 := prob1_to_prob2 hWP
    ((prob1BoxFeasible_iff P wBox VBox b₁).mp hBox_feas).1
    ((prob1BoxFeasible_iff P wBox VBox b₁).mp hBox_feas).2.1
    ((prob1BoxFeasible_iff P wBox VBox b₁).mp hBox_feas).2.2
  have hBox_obj2 : prob2Obj (liftPolicy wBox VBox b₁) = 6 := by
    rw [hBox_2.2, hBox_obj, Fintype.card_fin]; norm_num
  refine ⟨P, w₁, wBox, 0, VBox, b₁, hWP, fun _ ↦ hEhPos, h1_feas, h1_obj,
    (isProb2Optimal_iff P _).mpr ⟨hBox_2.1, fun x hx ↦ hBox_obj2.symm ▸ h2Lower x hx⟩,
    hBox_obj, hBox_obj2, hBoxLower, h2Lower, fun w V b hB hOpt ↦ ?_⟩
  have hle := ((isProb1Optimal_iff P w V b).mp hOpt).2 w₁ 0 b₁ h1_feas
  have hge := hBoxLower w V b hB
  linarith

end Papers.arxiv_2104_03346
