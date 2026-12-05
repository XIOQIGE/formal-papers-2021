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

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-One Semidefinite Relaxation Analysis (`arXiv:2104.03346v1`, Section IV-B)

Formalization of the convexity, lower-bound validity, and sharp repaired fixed-binary rank-one
semidefinite relaxation (SDR) theorem for *Optimal Resource Allocation Design for Large IRS-Assisted
SWIPT Systems: A Scalable Optimization Framework* (`arXiv:2104.03346v1`):

- **Relaxation validity and convexity of rank-relaxed `(prob3)`**:
  `prob3RelaxedFeasible_of_prob2Feasible`, `prob3Relaxed_lower_bound`, `liftedErPower_mix`,
  `prob2Obj_mix`, and `convex_prob3RelaxedFeasible`.
- **Sharp repaired fixed-binary rank-1 SDR theorem**: `FixedBinarySDRFeasible`, `sdrObj`,
  `rankOne_reconstruction_fixed_binary`, `rankOne_optimal_fixed_binary`, and
  `prob2Feasible_of_fixedBinarySDRFeasible`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Section IV-B: Relaxation Validity and Convexity of Rank-Relaxed `(prob3)` -/

/-- Every feasible point of `(prob2)` is feasible for the rank-relaxed problem `(prob3)`. -/
theorem prob3RelaxedFeasible_of_prob2Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob2Feasible P x) : Prob3RelaxedFeasible P x := by
  rw [prob2Feasible_iff, prob3Feasible_iff] at hx
  exact hx.1.1

/-- Any optimal solution `xStar` of the rank-relaxed problem `(prob3)` provides a lower bound on
the objective value of `(prob2)` for every `Prob2Feasible` point `x`. -/
theorem prob3Relaxed_lower_bound {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {xStar x : LiftedAllocation ιA ιI ιS ιT}
    (hOpt : ∀ y, Prob3RelaxedFeasible P y → prob2Obj xStar ≤ prob2Obj y)
    (hx : Prob2Feasible P x) :
    prob2Obj xStar ≤ prob2Obj x :=
  hOpt x (prob3RelaxedFeasible_of_prob2Feasible hx)

/-- Linearity of `liftedErPower` under `LiftedAllocation.mix`. -/
theorem liftedErPower_mix {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (a b : ℝ) (x y : LiftedAllocation ιA ιI ιS ιT) (j : ιE) :
    liftedErPower P (LiftedAllocation.mix a b x y) j =
      a * liftedErPower P x j + b * liftedErPower P y j := by
  simp only [liftedErPower_def, LiftedAllocation.mix_W_hat, LiftedAllocation.mix_V_hat]
  have hsum : ∀ s t p q,
      (∑ k : ιI, ((a : ℂ) • x.W_hat k s t p q + (b : ℂ) • y.W_hat k s t p q)) +
        ((a : ℂ) • x.V_hat s t p q + (b : ℂ) • y.V_hat s t p q) =
      (a : ℂ) • ((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q) +
        (b : ℂ) • ((∑ k : ιI, y.W_hat k s t p q) + y.V_hat s t p q) := by
    intro s t p q; simp [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]; abel
  simp_rw [hsum, channelTraceTerm_mix, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Linearity of the `(prob3)` objective `prob2Obj` under `LiftedAllocation.mix`. -/
theorem prob2Obj_mix {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (a b : ℝ) (x y : LiftedAllocation ιA ιI ιS ιT) :
    prob2Obj (LiftedAllocation.mix a b x y) = a * prob2Obj x + b * prob2Obj y := by
  simp only [prob2Obj_def, LiftedAllocation.mix_W_hat, LiftedAllocation.mix_V_hat]
  have hterm : ∀ s t p q,
      (((∑ k : ιI, ((a : ℂ) • x.W_hat k s t p q + (b : ℂ) • y.W_hat k s t p q)) +
        ((a : ℂ) • x.V_hat s t p q + (b : ℂ) • y.V_hat s t p q)).trace).re =
      a * (((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q).trace).re +
        b * (((∑ k : ιI, y.W_hat k s t p q) + y.V_hat s t p q).trace).re := by
    intro s t p q
    simp [Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.trace_add, Matrix.trace_smul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convexity of the rank-relaxed feasible set of `(prob3)` and affinity of its objective. -/
theorem convex_prob3RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob3RelaxedFeasible P x) (hy : Prob3RelaxedFeasible P y) :
    Prob3RelaxedFeasible P (LiftedAllocation.mix a b x y) ∧
      prob2Obj (LiftedAllocation.mix a b x y) = a * prob2Obj x + b * prob2Obj y := by
  rw [prob3RelaxedFeasible_iff] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hxV, hxW, hxb, hxbSum, hx6, hx7, hx8⟩
  rcases hy with ⟨hy1, hy2, hyV, hyW, hyb, hybSum, hy6, hy7, hy8⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, prob2Obj_mix a b x y⟩
  · rw [c1Hat_iff] at hx1 hy1 ⊢
    intro k
    have hsig :
        (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q)
            ((LiftedAllocation.mix a b x y).W_hat k s t p q)) =
        a * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q) (x.W_hat k s t p q)) +
        b * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q) (y.W_hat k s t p q)) := by
      simp_rw [LiftedAllocation.mix_W_hat, channelTraceTerm_mix, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hterm : ∀ s t p q,
        (∑ r ∈ Finset.univ.erase k, (LiftedAllocation.mix a b x y).W_hat r s t p q) +
          (LiftedAllocation.mix a b x y).V_hat s t p q =
        (a : ℂ) • ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q) +
          (b : ℂ) • ((∑ r ∈ Finset.univ.erase k, y.W_hat r s t p q) + y.V_hat s t p q) := by
      intro s t p q
      simp only [LiftedAllocation.mix_W_hat, LiftedAllocation.mix_V_hat, Finset.sum_add_distrib,
        ← Finset.smul_sum, smul_add]
      abel
    have hint :
        (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q)
            ((∑ r ∈ Finset.univ.erase k, (LiftedAllocation.mix a b x y).W_hat r s t p q) +
              (LiftedAllocation.mix a b x y).V_hat s t p q)) =
        a * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q)
            ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q)) +
        b * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q)
            ((∑ r ∈ Finset.univ.erase k, y.W_hat r s t p q) + y.V_hat s t p q)) := by
      simp_rw [hterm, channelTraceTerm_mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsig, hint]
    set Sx := ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (P.hI k s t) (P.hI k p q) (x.W_hat k s t p q)
    set Sy := ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (P.hI k s t) (P.hI k p q) (y.W_hat k s t p q)
    set Ix := ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (P.hI k s t) (P.hI k p q)
        ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q)
    set Iy := ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (P.hI k s t) (P.hI k p q)
        ((∑ r ∈ Finset.univ.erase k, y.W_hat r s t p q) + y.V_hat s t p q)
    have ha' := mul_le_mul_of_nonneg_left (hx1 k) ha
    have hb' := mul_le_mul_of_nonneg_left (hy1 k) hb
    calc P.noiseVar k = a * P.noiseVar k + b * P.noiseVar k := by
          calc P.noiseVar k = (a + b) * P.noiseVar k := by rw [hab, one_mul]
            _ = a * P.noiseVar k + b * P.noiseVar k := by ring
      _ ≤ a * (1 / P.sinrReq k * Sx - Ix) + b * (1 / P.sinrReq k * Sy - Iy) := add_le_add ha' hb'
      _ = 1 / P.sinrReq k * (a * Sx + b * Sy) - (a * Ix + b * Iy) := by ring
  · rw [c2Hat_iff] at hx2 hy2 ⊢
    intro j
    rw [liftedErPower_mix]
    set px : ℝ := liftedErPower P x j
    set py : ℝ := liftedErPower P y j
    set ϱ : ℝ := (P.ehCircuit j).sensitivity
    set C : ℝ := (P.ehCircuit j).thresholdConst (P.ehReq j)
    have hconv := convexOn_exp.2 (Set.mem_univ (-ϱ * px)) (Set.mem_univ (-ϱ * py)) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [show -ϱ * (a * px + b * py) = a * (-ϱ * px) + b * (-ϱ * py) by ring]
    calc Real.exp (a * (-ϱ * px) + b * (-ϱ * py))
        ≤ a * Real.exp (-ϱ * px) + b * Real.exp (-ϱ * py) := hconv
      _ ≤ a * C + b * C :=
          add_le_add (mul_le_mul_of_nonneg_left (hx2 j) ha) (mul_le_mul_of_nonneg_left (hy2 j) hb)
      _ = C := by calc a * C + b * C = (a + b) * C := by ring
                    _ = C := by rw [hab, one_mul]
  · rw [LiftedAllocation.mix_V]
    exact (posSemidef_ofReal_smul ha hxV).add (posSemidef_ofReal_smul hb hyV)
  · intro k; rw [LiftedAllocation.mix_W]
    exact (isHermitian_ofReal_smul (hxW k)).add (isHermitian_ofReal_smul (hyW k))
  · intro s t; rw [LiftedAllocation.mix_b]
    exact ⟨by nlinarith [(hxb s t).1, (hyb s t).1], by nlinarith [(hxb s t).2, (hyb s t).2]⟩
  · intro t
    simp_rw [LiftedAllocation.mix_b, Finset.sum_add_distrib, ← Finset.mul_sum, hxbSum t, hybSum t]
    nlinarith
  · rw [c6_iff] at hx6 hy6 ⊢
    intro s t p q
    obtain ⟨hx6', hxle⟩ := hx6 s t p q
    obtain ⟨hy6', hyle⟩ := hy6 s t p q
    rw [Optimization.isMcCormickBound_iff] at hx6' hy6' ⊢
    simp only [LiftedAllocation.mix_beta, LiftedAllocation.mix_b]
    exact ⟨⟨by nlinarith [hx6'.1, hy6'.1], by nlinarith [hx6'.2.1, hy6'.2.1],
      by nlinarith [hx6'.2.2.1, hy6'.2.2.1], by nlinarith [hx6'.2.2.2, hy6'.2.2.2]⟩,
      by nlinarith⟩
  · rw [c7_iff] at hx7 hy7 ⊢
    intro k s t p q
    simp only [LiftedAllocation.mix_W, LiftedAllocation.mix_W_hat, LiftedAllocation.mix_beta]
    exact bigM_mix_psd ha hb hab (hx7 k s t p q) (hy7 k s t p q)
  · rw [c8_iff] at hx8 hy8 ⊢
    intro s t p q
    simp only [LiftedAllocation.mix_V, LiftedAllocation.mix_V_hat, LiftedAllocation.mix_beta]
    exact bigM_mix_psd ha hb hab (hx8 s t p q) (hy8 s t p q)

/-! ## Sharp Repaired Theorem 1: Fixed-Binary Rank-1 SDR Reconstruction -/

/-- Feasibility predicate for the fixed-binary semidefinite relaxation (SDR) subproblem of
`(prob2)` / `(prob4)` with fixed SOS1 binary selector `b`. -/
def FixedBinarySDRFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (b : ιS → Option ιT → ℝ)
    (W : ιI → Matrix ιA ιA ℂ) (V : Matrix ιA ιA ℂ) : Prop :=
  (∀ t : Option ιT, Optimization.IsSos1 (fun s ↦ b s t)) ∧
  (∀ k : ιI, (W k).PosSemidef) ∧ V.PosSemidef ∧
  (∀ k : ιI, let hI_k := effectiveChannel (P.hI k) b; P.noiseVar k ≤
    (1 / P.sinrReq k) * (quadForm hI_k hI_k (W k)).re -
    ((∑ r ∈ Finset.univ.erase k, (quadForm hI_k hI_k (W r)).re) +
      (quadForm hI_k hI_k V).re)) ∧
  (∀ j : ιE, let hE_j := effectiveChannel (P.hE j) b;
    Real.exp (-(P.ehCircuit j).sensitivity *
      ((∑ k : ιI, (quadForm hE_j hE_j (W k)).re) + (quadForm hE_j hE_j V).re)) ≤
      (P.ehCircuit j).thresholdConst (P.ehReq j))

lemma fixedBinarySDRFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (b : ιS → Option ιT → ℝ)
    (W : ιI → Matrix ιA ιA ℂ) (V : Matrix ιA ιA ℂ) :
    FixedBinarySDRFeasible P b W V ↔
      (∀ t : Option ιT, Optimization.IsSos1 (fun s ↦ b s t)) ∧
      (∀ k : ιI, (W k).PosSemidef) ∧ V.PosSemidef ∧
      (∀ k : ιI, let hI_k := effectiveChannel (P.hI k) b; P.noiseVar k ≤
        (1 / P.sinrReq k) * (quadForm hI_k hI_k (W k)).re -
        ((∑ r ∈ Finset.univ.erase k, (quadForm hI_k hI_k (W r)).re) +
          (quadForm hI_k hI_k V).re)) ∧
      (∀ j : ιE, let hE_j := effectiveChannel (P.hE j) b;
        Real.exp (-(P.ehCircuit j).sensitivity *
          ((∑ k : ιI, (quadForm hE_j hE_j (W k)).re) + (quadForm hE_j hE_j V).re)) ≤
          (P.ehCircuit j).thresholdConst (P.ehReq j)) := by rfl

/-- Total BS transmit power objective `∑_k Tr(W_k) + Tr(V)` of the fixed-binary SDR. -/
noncomputable def sdrObj {ιA ιI : Type*} [Fintype ιA] [Fintype ιI]
    (W : ιI → Matrix ιA ιA ℂ) (V : Matrix ιA ιA ℂ) : ℝ :=
  (∑ k : ιI, (W k).trace.re) + V.trace.re

lemma sdrObj_def {ιA ιI : Type*} [Fintype ιA] [Fintype ιI]
    (W : ιI → Matrix ιA ιA ℂ) (V : Matrix ιA ιA ℂ) :
    sdrObj W V = (∑ k : ιI, (W k).trace.re) + V.trace.re := by rfl

/-- Sharp repaired Theorem 1 (fixed-binary rank-1 SDR reconstruction):
for any well-posed SWIPT problem `P` and ANY feasible point `(W, V)` of the fixed-binary SDR
subproblem, the explicit rank-1 beamformers `w' k := (h_{I,k}^H W_k h_{I,k})^{-1/2} W_k h_{I,k}`
yield rank-1 matrices `W' k = w' k (w' k)^H` and `V' = V + ∑ k (W_k - W'_k)` that satisfy
`0 ⪯ W_k - W'_k`, `rank(W'_k) = 1`, exact preservation of desired signal powers, total covariance,
objective value, feasibility, and `P^{max}` big-M bounds. -/
theorem rankOne_reconstruction_fixed_binary {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hWP : P.WellPosed)
    {b : ιS → Option ιT → ℝ} {W : ιI → Matrix ιA ιA ℂ} {V : Matrix ιA ιA ℂ}
    (hFeas : FixedBinarySDRFeasible P b W V) :
    let hI_k : ιI → EuclideanSpace ℂ ιA := fun k ↦ effectiveChannel (P.hI k) b
    let w' : ιI → EuclideanSpace ℂ ιA := fun k ↦
      ((1 / Real.sqrt (quadForm (hI_k k) (hI_k k) (W k)).re : ℝ) : ℂ) •
        WithLp.toLp 2 ((W k).mulVec (hI_k k).ofLp)
    let W' : ιI → Matrix ιA ιA ℂ := fun k ↦ outerProd (w' k)
    let V' : Matrix ιA ιA ℂ := V + ∑ k : ιI, (W k - W' k)
    (∀ k, (W k - W' k).PosSemidef ∧ (W' k).rank = 1) ∧
    (∀ k, quadForm (hI_k k) (hI_k k) (W' k) = quadForm (hI_k k) (hI_k k) (W k)) ∧
    (∑ k : ιI, W' k) + V' = (∑ k : ιI, W k) + V ∧
    V'.PosSemidef ∧
    FixedBinarySDRFeasible P b W' V' ∧
    sdrObj W' V' = sdrObj W V ∧
    (sdrObj W V ≤ P.pMax →
      (∀ k, ((P.pMax : ℂ) • (1 : Matrix ιA ιA ℂ) - W' k).PosSemidef) ∧
      ((P.pMax : ℂ) • (1 : Matrix ιA ιA ℂ) - V').PosSemidef) := by
  intro hI_k w' W' V'
  rw [SwiptProblem.wellPosed_iff] at hWP
  rcases hWP with ⟨hSinrPos, hNoisePos, _, _, _, _⟩
  rw [fixedBinarySDRFeasible_iff] at hFeas
  rcases hFeas with ⟨hbSos, hWpsd, hVpsd, hSinr, hEh⟩
  have hd_pos : ∀ k, 0 < (quadForm (hI_k k) (hI_k k) (W k)).re := by
    intro k; have hk := hSinr k
    have hnonneg : 0 ≤ (∑ r ∈ Finset.univ.erase k,
        (quadForm (hI_k k) (hI_k k) (W r)).re) + (quadForm (hI_k k) (hI_k k) V).re :=
      add_nonneg (Finset.sum_nonneg fun r _ ↦ quadForm_self_re_nonneg _ (hWpsd r))
        (quadForm_self_re_nonneg _ hVpsd)
    have h1 : 0 < (1 / P.sinrReq k) * (quadForm (hI_k k) (hI_k k) (W k)).re := by
      linarith [hNoisePos k]
    have hsinr_inv : 0 < 1 / P.sinrReq k := one_div_pos.mpr (hSinrPos k)
    nlinarith
  have hQuad_W' : ∀ k (x : ιA → ℂ),
      star x ⬝ᵥ (W' k).mulVec x =
        ((Complex.normSq (star (hI_k k).ofLp ⬝ᵥ (W k).mulVec x) /
          (quadForm (hI_k k) (hI_k k) (W k)).re : ℝ) : ℂ) := by
    intro k x
    set d : ℝ := (quadForm (hI_k k) (hI_k k) (W k)).re
    set c : ℝ := 1 / Real.sqrt d
    have hd : 0 < d := hd_pos k
    have hc_sq : c ^ 2 = 1 / d := by dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt hd.le]
    rw [show W' k = outerProd (w' k) from rfl, dotProduct_outerProd_mulVec]
    have hw_eq : (w' k).ofLp = (c : ℂ) • ((W k).mulVec (hI_k k).ofLp) := rfl
    rw [hw_eq, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal,
      (dotProduct_mulVec_conj_eq (hWpsd k).isHermitian (hI_k k).ofLp x).symm,
      star_mulVec_dotProduct_eq (hWpsd k).isHermitian]
    set z : ℂ := star (hI_k k).ofLp ⬝ᵥ (W k).mulVec x
    have hzz : conj z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
    calc ((c : ℂ) * conj z) * ((c : ℂ) * z) = (c : ℂ) ^ 2 * (conj z * z) := by ring
      _ = ((c ^ 2 : ℝ) : ℂ) * (Complex.normSq z : ℂ) := by rw [hzz]; push_cast; rfl
      _ = ((Complex.normSq z / d : ℝ) : ℂ) := by rw [hc_sq]; push_cast; ring
  have hSubPsd : ∀ k, (W k - W' k).PosSemidef := by
    intro k; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hWpsd k).isHermitian.sub (isHermitian_outerProd (w' k)), fun x ↦ ?_⟩
    have hre : 0 ≤ (star x ⬝ᵥ (W k - W' k).mulVec x).re := by
      have hsub : star x ⬝ᵥ (W k - W' k).mulVec x =
          star x ⬝ᵥ (W k).mulVec x - star x ⬝ᵥ (W' k).mulVec x := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub, Complex.sub_re, hQuad_W' k x, Complex.ofReal_re]
      have hcs := psd_cauchy_schwarz (hWpsd k) (hI_k k).ofLp x
      have hd : 0 < (quadForm (hI_k k) (hI_k k) (W k)).re := hd_pos k
      have hd' : (star (hI_k k).ofLp ⬝ᵥ (W k).mulVec (hI_k k).ofLp).re =
          (quadForm (hI_k k) (hI_k k) (W k)).re := by rw [quadForm_def]
      rw [hd'] at hcs; rw [sub_nonneg, div_le_iff₀ hd]; linarith
    exact Complex.nonneg_iff.mpr ⟨hre, (dotProduct_mulVec_self_im
      ((hWpsd k).isHermitian.sub (isHermitian_outerProd (w' k))) x).symm⟩
  have hQuadEq : ∀ k, quadForm (hI_k k) (hI_k k) (W' k) = quadForm (hI_k k) (hI_k k) (W k) := by
    intro k
    rw [quadForm_def, hQuad_W' k (hI_k k).ofLp, quadForm_def]
    set z : ℂ := star (hI_k k).ofLp ⬝ᵥ (W k).mulVec (hI_k k).ofLp
    have hz_eq : z = (z.re : ℂ) := dotProduct_mulVec_self_eq_re (hWpsd k).isHermitian _
    have hns : Complex.normSq z = z.re ^ 2 := by
      calc Complex.normSq z = Complex.normSq (z.re : ℂ) := by nth_rw 1 [hz_eq]
        _ = z.re ^ 2 := by rw [Complex.normSq_ofReal]; ring
    have hz_re : (quadForm (hI_k k) (hI_k k) (W k)).re = z.re := by rw [quadForm_def]
    have hd : z.re ≠ 0 := by rw [← hz_re]; exact ne_of_gt (hd_pos k)
    rw [hns, sq, mul_div_cancel_right₀ _ hd, ← hz_eq]
  have hRank1 : ∀ k, (W' k).rank = 1 := by
    intro k
    have hle : (W' k).rank ≤ 1 := by
      change (outerProd (w' k)).rank ≤ 1; rw [outerProd_def]; exact Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < (W' k).rank := by
      by_contra h0
      have hzr : (W' k).rank = 0 := Nat.eq_zero_of_not_pos h0
      rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hzr
      have hzero : W' k = 0 := by
        ext i j; simpa [Matrix.col_apply] using congr_fun (hzr ((W' k).col j) ⟨j, rfl⟩) i
      have hq := congr_arg Complex.re (hQuadEq k)
      rw [hzero, quadForm_def] at hq
      simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re] at hq
      linarith [hd_pos k]
    omega
  have hSumEq : (∑ k : ιI, W' k) + V' = (∑ k : ιI, W k) + V := by
    dsimp only [V']
    rw [← add_assoc, add_right_comm (∑ k : ιI, W' k) V _, add_comm (∑ k : ιI, W' k) _,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by abel
  have hV'psd : V'.PosSemidef :=
    hVpsd.add (sum_posSemidef Finset.univ (fun k ↦ W k - W' k) fun k _ ↦ hSubPsd k)
  have hW'psd : ∀ k, (W' k).PosSemidef := fun k ↦ posSemidef_outerProd (w' k)
  have hFeas' : FixedBinarySDRFeasible P b W' V' := by
    rw [fixedBinarySDRFeasible_iff]
    refine ⟨hbSos, hW'psd, hV'psd, ?_, ?_⟩
    · intro k; dsimp only
      have hIntEq : (∑ r ∈ Finset.univ.erase k, (quadForm (hI_k k) (hI_k k) (W' r)).re) +
            (quadForm (hI_k k) (hI_k k) V').re =
          (∑ r ∈ Finset.univ.erase k, (quadForm (hI_k k) (hI_k k) (W r)).re) +
            (quadForm (hI_k k) (hI_k k) V).re := by
        have hl : (∑ r ∈ Finset.univ.erase k, quadForm (hI_k k) (hI_k k) (W' r)) +
              quadForm (hI_k k) (hI_k k) V' =
            (∑ r ∈ Finset.univ.erase k, quadForm (hI_k k) (hI_k k) (W r)) +
              quadForm (hI_k k) (hI_k k) V := by
          rw [← quadForm_sum_right_matrix, ← quadForm_add,
            ← quadForm_sum_right_matrix, ← quadForm_add]
          rw [show (∑ r ∈ Finset.univ.erase k, W' r) + V' = ((∑ r : ιI, W' r) + V') - W' k by
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]; abel,
            show (∑ r ∈ Finset.univ.erase k, W r) + V = ((∑ r : ιI, W r) + V) - W k by
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]; abel,
            quadForm_sub, quadForm_sub, hSumEq, hQuadEq k]
        simpa [Complex.add_re, Complex.re_sum] using congr_arg Complex.re hl
      change P.noiseVar k ≤
        1 / P.sinrReq k * (quadForm (hI_k k) (hI_k k) (W' k)).re -
          (∑ r ∈ Finset.univ.erase k, (quadForm (hI_k k) (hI_k k) (W' r)).re +
            (quadForm (hI_k k) (hI_k k) V').re)
      rw [congr_arg Complex.re (hQuadEq k), hIntEq]; exact hSinr k
    · intro j; dsimp only
      have hErEq : (∑ k : ιI, (quadForm (effectiveChannel (P.hE j) b)
              (effectiveChannel (P.hE j) b) (W' k)).re) +
            (quadForm (effectiveChannel (P.hE j) b) (effectiveChannel (P.hE j) b) V').re =
          (∑ k : ιI, (quadForm (effectiveChannel (P.hE j) b)
              (effectiveChannel (P.hE j) b) (W k)).re) +
            (quadForm (effectiveChannel (P.hE j) b) (effectiveChannel (P.hE j) b) V).re := by
        have hl : (∑ k : ιI, quadForm (effectiveChannel (P.hE j) b)
              (effectiveChannel (P.hE j) b) (W' k)) +
            quadForm (effectiveChannel (P.hE j) b) (effectiveChannel (P.hE j) b) V' =
          (∑ k : ιI, quadForm (effectiveChannel (P.hE j) b)
              (effectiveChannel (P.hE j) b) (W k)) +
            quadForm (effectiveChannel (P.hE j) b) (effectiveChannel (P.hE j) b) V := by
          rw [← quadForm_sum_right_matrix, ← quadForm_add, hSumEq,
            quadForm_add, quadForm_sum_right_matrix]
        simpa [Complex.add_re, Complex.re_sum] using congr_arg Complex.re hl
      rw [hErEq]; exact hEh j
  have hObjEq : sdrObj W' V' = sdrObj W V := by
    rw [sdrObj_def, sdrObj_def, ← Complex.re_sum, ← Complex.add_re, ← Matrix.trace_sum,
      ← Matrix.trace_add, hSumEq, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
      Complex.re_sum]
  refine ⟨fun k ↦ ⟨hSubPsd k, hRank1 k⟩, hQuadEq, hSumEq, hV'psd, hFeas', hObjEq, ?_⟩
  intro hp
  rw [← hObjEq, sdrObj_def] at hp
  have hW'tr : ∀ r, 0 ≤ (W' r).trace.re := fun r ↦ trace_re_nonneg_of_posSemidef (hW'psd r)
  have hV'tr : 0 ≤ V'.trace.re := trace_re_nonneg_of_posSemidef hV'psd
  have hSumNonneg : 0 ≤ ∑ r : ιI, (W' r).trace.re := Finset.sum_nonneg fun r _ ↦ hW'tr r
  refine ⟨fun k ↦ ?_, posSemidef_smul_one_sub_of_trace_le hV'psd (by linarith)⟩
  exact posSemidef_smul_one_sub_of_trace_le (hW'psd k)
    (by linarith [Finset.single_le_sum (fun r _ ↦ hW'tr r) (Finset.mem_univ k)])

/-- Corollary of `rankOne_reconstruction_fixed_binary`: every optimal solution `(W, V)` of the
fixed-binary SDR subproblem admits an optimal solution `(W', V')` of the exact same objective value
such that `(W' k).rank = 1` for all `k` (preserving `P^{max}` bounds when `sdrObj W V ≤ P.pMax`).
-/
theorem rankOne_optimal_fixed_binary {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hWP : P.WellPosed)
    {b : ιS → Option ιT → ℝ} {W : ιI → Matrix ιA ιA ℂ} {V : Matrix ιA ιA ℂ}
    (hFeas : FixedBinarySDRFeasible P b W V)
    (hOpt : ∀ W₂ V₂, FixedBinarySDRFeasible P b W₂ V₂ → sdrObj W V ≤ sdrObj W₂ V₂) :
    ∃ (W' : ιI → Matrix ιA ιA ℂ) (V' : Matrix ιA ιA ℂ),
      FixedBinarySDRFeasible P b W' V' ∧
      sdrObj W' V' = sdrObj W V ∧
      (∀ k, (W' k).rank = 1) ∧
      (∀ W₂ V₂, FixedBinarySDRFeasible P b W₂ V₂ → sdrObj W' V' ≤ sdrObj W₂ V₂) ∧
      (sdrObj W V ≤ P.pMax →
        (∀ k, ((P.pMax : ℂ) • (1 : Matrix ιA ιA ℂ) - W' k).PosSemidef) ∧
        ((P.pMax : ℂ) • (1 : Matrix ιA ιA ℂ) - V').PosSemidef) := by
  let hI_k : ιI → EuclideanSpace ℂ ιA := fun k ↦ effectiveChannel (P.hI k) b
  let w' : ιI → EuclideanSpace ℂ ιA := fun k ↦
    ((1 / Real.sqrt (quadForm (hI_k k) (hI_k k) (W k)).re : ℝ) : ℂ) •
      WithLp.toLp 2 ((W k).mulVec (hI_k k).ofLp)
  let W' : ιI → Matrix ιA ιA ℂ := fun k ↦ outerProd (w' k)
  let V' : Matrix ιA ιA ℂ := V + ∑ k : ιI, (W k - W' k)
  obtain ⟨hSub, _, _, _, hFeas', hObjEq, hBounds⟩ :=
    rankOne_reconstruction_fixed_binary hWP hFeas
  refine ⟨W', V', hFeas', hObjEq, fun k ↦ (hSub k).2, ?_, hBounds⟩
  intro W₂ V₂ hFeas₂; rw [hObjEq]; exact hOpt W₂ V₂ hFeas₂

/-- Bridging fixed-binary SDR reconstruction directly to `(prob1)` and `(prob2)` feasibility:
whenever `(W, V)` is feasible for `FixedBinarySDRFeasible P b` with `sdrObj W V ≤ P.pMax`,
the reconstructed rank-1 policy `(w', V', b)` is feasible for `(prob1)`, satisfies
`Prob1BoxFeasible`, and lifts to a `Prob2Feasible` allocation of objective
`(T + 1)^2 * sdrObj W V`. -/
theorem prob2Feasible_of_fixedBinarySDRFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hWP : P.WellPosed)
    {b : ιS → Option ιT → ℝ} {W : ιI → Matrix ιA ιA ℂ} {V : Matrix ιA ιA ℂ}
    (hFeas : FixedBinarySDRFeasible P b W V) (hpMax : sdrObj W V ≤ P.pMax) :
    let hI_k : ιI → EuclideanSpace ℂ ιA := fun k ↦ effectiveChannel (P.hI k) b
    let w' : ιI → EuclideanSpace ℂ ιA := fun k ↦
      ((1 / Real.sqrt (quadForm (hI_k k) (hI_k k) (W k)).re : ℝ) : ℂ) •
        WithLp.toLp 2 ((W k).mulVec (hI_k k).ofLp)
    let V' : Matrix ιA ιA ℂ := V + ∑ k : ιI, (W k - outerProd (w' k))
    Prob1BoxFeasible P w' V' b ∧
    Prob2Feasible P (liftPolicy w' V' b) ∧
    prob2Obj (liftPolicy w' V' b) = ((Fintype.card ιT + 1 : ℝ) ^ 2) * sdrObj W V := by
  intro hI_k w' V'
  have hWP' := hWP
  rw [SwiptProblem.wellPosed_iff] at hWP'
  rcases hWP' with ⟨hsinr, hnoise, hmax, _, heh, _⟩
  obtain ⟨_, _, _, hV'psd, hFeas', hObjEq, hBounds⟩ :=
    rankOne_reconstruction_fixed_binary hWP hFeas
  have hBounds' := hBounds hpMax
  rw [fixedBinarySDRFeasible_iff] at hFeas'
  rcases hFeas' with ⟨hbSos, _, _, hSinr', hEh'⟩
  have h1 : Prob1Feasible P w' V' b := by
    rw [prob1Feasible_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_, hV'psd, hbSos⟩
    · rw [irSinr_def]
      set h := effectiveChannel (P.hI k) b
      set A := ‖inner ℂ h (w' k)‖ ^ 2
      set B := (∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w' r)‖ ^ 2) + (quadForm h h V').re
      have hA : A = (quadForm h h (outerProd (w' k))).re := (quadForm_outerProd_re h (w' k)).symm
      have hB : B = (∑ r ∈ Finset.univ.erase k, (quadForm h h (outerProd (w' r))).re) +
          (quadForm h h V').re := by
        simp only [B, quadForm_outerProd_re]
      have hSinr_k : P.noiseVar k ≤ (1 / P.sinrReq k) * A - B := by
        rw [hA, hB]; exact hSinr' k
      have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (quadForm_self_re_nonneg _ hV'psd)
      have hden : 0 < B + P.noiseVar k := add_pos_of_nonneg_of_pos hB0 (hnoise k)
      have hk := hsinr k
      rw [le_div_iff₀ hden]
      have hmul : P.sinrReq k * P.noiseVar k ≤ P.sinrReq k * ((1 / P.sinrReq k) * A - B) :=
        mul_le_mul_of_nonneg_left hSinr_k hk.le
      have heq : P.sinrReq k * ((1 / P.sinrReq k) * A - B) = A - P.sinrReq k * B := by
        field_simp [hk.ne']
      linarith
    · rw [(P.ehCircuit j).harvestedPower_ge_iff_exp_le (hmax j) (heh j).1 (heh j).2]
      rw [erReceivedPower_def]
      simpa only [quadForm_outerProd_re] using hEh' j
  have hbox : Prob1BoxFeasible P w' V' b :=
    (prob1BoxFeasible_iff P w' V' b).mpr ⟨h1, hBounds'.1, hBounds'.2⟩
  obtain ⟨h2, hobj2⟩ := prob1_to_prob2 hWP h1 hBounds'.1 hBounds'.2
  have hobj1 : prob1Obj w' V' = sdrObj W V := by
    rw [← hObjEq, prob1Obj_def, sdrObj_def]
    dsimp only [hI_k, w', V']
    simp_rw [trace_outerProd_re]
  exact ⟨hbox, h2, by rw [hobj2, hobj1]⟩

end Papers.arxiv_2104_03346
