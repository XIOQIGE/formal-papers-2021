module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.DictatorIsolation

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Coordinate Oracles and Exact-Oracle Simulation (Corollaries 4.3 & 4.7)

Completes Section 4.1 (`subsection:approx-oracles`, `main-no-comments.tex:525-636`) of Iyer, Tal,
and Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms (zero megatheorems):

* `getApproxOracles`: explicit two-stage random-restriction candidate sampling, empirical dictator
  filtering, pairwise correlation deduplication, and pure-coin local-correction boosting.
* **Corollary 4.3 (`corollary:get-oracles`, `main-no-comments.tex:555-558`)**:
  `corollary_get_oracles` (constructive proof of De–Mossel–Neeman [FOCS 2019, Lemma 3.6]).
* **Corollary 4.7 (`corollary:approximate-to-exact-oracles`, `main-no-comments.tex:621-634`)**:
  `corollary_approximate_to_exact_oracles`, together with the combined coordinate-oracle interface
  `WithCoordAlg` and query-bounded exact-oracle simulator `simulateExactOracles`.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section GetOraclesAndSimulation

local instance instNeZeroMaxOneCoord (n : ℕ) : NeZero (max 1 n) := ⟨by positivity⟩

/-- Number of discretization pairs `M_disc(k, ε)` per candidate coordinate-oracle descriptor. -/
@[expose] noncomputable def rawDiscPairs (k : ℕ) (ε : ℝ) : ℕ :=
  let τ := ε ^ 2 / (k : ℝ)
  let γ := Real.sqrt (τ / (8 * (k : ℝ)))
  max 1 (fourierSampleCount (γ / 4) (1 / 400))

/-- Candidate pool size `L_cand(k, ε, δ)` for `getApproxOracles`. -/
@[expose] noncomputable def rawCandCount (k : ℕ) (ε δ : ℝ) : ℕ :=
  let τ := ε ^ 2 / (k : ℝ)
  let γ := Real.sqrt (τ / (8 * (k : ℝ)))
  let Q_B := max 2 (Nat.ceil (1600 / γ ^ 2))
  let p_hit := τ / (64 * (k : ℝ) * (Q_B : ℝ))
  Nat.ceil (Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit) + 1

/-- Worst-case adaptive query budget of `getApproxOracles k ε ν δ`. -/
@[expose] noncomputable def getOraclesQueryBound (k : ℕ) (ε δ : ℝ) : ℕ :=
  let L := rawCandCount k ε δ
  let M := rawDiscPairs k ε
  let mTest := max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L : ℝ) + 1))))
  let mCorr := max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L : ℝ) + 1) ^ 2)))
  L * (14 * mTest * M) + L * (L * (mCorr * (4 * M)))

/-- Constructive coordinate-oracle discovery algorithm (`corollary:get-oracles`,
`main-no-comments.tex:555-558`). -/
noncomputable def getApproxOracles {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ε ν δ : ℝ) : QueryAlg ι (List (OracleDesc ι)) :=
  let τ := ε ^ 2 / (k : ℝ)
  let γ := Real.sqrt (τ / (8 * (k : ℝ)))
  let Q_B := max 2 (Nat.ceil (1600 / γ ^ 2))
  let M_disc := rawDiscPairs k ε
  let L_cand := rawCandCount k ε δ
  let mTest := max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L_cand : ℝ) + 1))))
  let mCorr := max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L_cand : ℝ) + 1) ^ 2)))
  let R_ν := boostReps (3 / 10) (min (1 / 40) (ν / 2) * (δ / (2 * ((L_cand : ℝ) + 1))))
  replicateFin L_cand (sampleUniform (RawCand ι k Q_B M_disc)) >>= fun ts ↦
  (finMapM fun a : Fin L_cand ↦ testRawCandidate (mkRawDesc (ts a)) mTest) >>= fun passFlags ↦
  (finMapM fun a : Fin L_cand ↦
    finMapM fun b : Fin L_cand ↦
      if a.val < b.val then sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
      else pure false) >>= fun pairFlags ↦
  (fun ys ↦
    let keptIdx : List (Fin L_cand) :=
      (List.finRange L_cand).filter fun b ↦
        passFlags b &&
          (List.finRange L_cand).all fun a ↦
            !(decide (a.val < b.val) && passFlags a && pairFlags a b)
    keptIdx.map fun b ↦ withBoostMasks (mkRawDesc (ts b)) R_ν (ys b)) <$>
    finMapM fun _ : Fin L_cand ↦ sampleUniform (Fin R_ν → (ι → Bool))

/-- Explicit polynomial upper bounds on `rawDiscPairs`, `rawCandCount`, and `getOraclesQueryBound`
in `k`, `1 / ε`, and `log (1 / δ)` (`main-no-comments.tex:557-558,622,626`). -/
theorem getOracles_params_poly_bound :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (ε δ : ℝ),
      1 ≤ k → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      let P := k + Nat.ceil (1 / ε) + Nat.ceil (Real.log (1 / δ)) + 2
      rawDiscPairs k ε ≤ C * P ^ 4 ∧
        rawCandCount k ε δ ≤ C * P ^ 10 ∧
        getOraclesQueryBound k ε δ ≤ C * P ^ 26 := by
  let C0 : ℕ := 10 ^ 25
  have hC0_pos : 1 ≤ C0 := Nat.one_le_pow 25 10 (by norm_num)
  refine ⟨C0, hC0_pos, fun k ε δ hk hε0 _hε1 hδ0 _hδ1 ↦ ?_⟩
  intro P
  have hP1 : 1 ≤ P := by simp only [P]; omega
  have hPR : (2 : ℝ) ≤ P := by simp only [P]; push_cast; linarith
  have h1PR : (1 : ℝ) ≤ P := by linarith
  have h1P_pow (d : ℕ) : (1 : ℝ) ≤ (P : ℝ) ^ d := one_le_pow₀ h1PR
  have hk_le_P : (k : ℝ) ≤ P := by simp only [P]; push_cast; linarith
  have hinvε_le_P : 1 / ε ≤ P := by
    have h1 := Nat.le_ceil (1 / ε); simp only [P]; push_cast; linarith
  have hlogδ_le_P : Real.log (1 / δ) ≤ P := by
    have h1 := Nat.le_ceil (Real.log (1 / δ)); simp only [P]; push_cast; linarith
  have hinvδ_le_expP : 1 / δ ≤ Real.exp (P : ℝ) := by
    rw [← Real.exp_log (by positivity : 0 < 1 / δ)]
    exact Real.exp_le_exp.mpr hlogδ_le_P
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hP_le_expP : (P : ℝ) ≤ Real.exp (P : ℝ) := by linarith [Real.add_one_le_exp (P : ℝ)]
  have pow2_le_exp (c : ℕ) : (2 : ℝ) ^ c ≤ Real.exp ((c : ℝ) * (P : ℝ)) := by
    have hc1 : (2 : ℝ) ^ c ≤ (Real.exp 1) ^ c := pow_le_pow_left₀ (by norm_num) h2_le_exp1 c
    rw [← Real.exp_nat_mul, mul_one] at hc1
    exact hc1.trans (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ c by positivity]))
  set τ := ε ^ 2 / (k : ℝ)
  have hτ_pos : 0 < τ := by positivity
  have hinvτ_le : 1 / τ ≤ (P : ℝ) ^ 3 := by
    have hinvτ : 1 / τ = (k : ℝ) * (1 / ε) ^ 2 := by dsimp [τ]; field_simp
    rw [hinvτ]
    calc (k : ℝ) * (1 / ε) ^ 2
        ≤ (P : ℝ) * (P : ℝ) ^ 2 :=
          mul_le_mul hk_le_P (pow_le_pow_left₀ (by positivity) hinvε_le_P 2)
            (by positivity) (by positivity)
      _ = (P : ℝ) ^ 3 := by ring
  set γ := Real.sqrt (τ / (8 * (k : ℝ)))
  have hγ_sq : γ ^ 2 = τ / (8 * (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hinvγ2_le : 1 / γ ^ 2 ≤ 8 * (P : ℝ) ^ 4 := by
    have hinvγ2 : 1 / γ ^ 2 = 8 * (k : ℝ) * (1 / τ) := by rw [hγ_sq]; field_simp
    rw [hinvγ2]
    calc 8 * (k : ℝ) * (1 / τ)
        ≤ 8 * (P : ℝ) * (P : ℝ) ^ 3 := by
          nlinarith [hk_le_P, hinvτ_le, show (0 : ℝ) ≤ (P : ℝ) ^ 3 by positivity]
      _ = 8 * (P : ℝ) ^ 4 := by ring
  have hM_tight : rawDiscPairs k ε ≤ 2561 * P ^ 4 := by
    have hlog800 : Real.log 800 ≤ 10 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 10
      rw [← Real.exp_nat_mul] at h10
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by norm_num at h10 ⊢; linarith)
    have hceil_arg : 2 * Real.log (2 / (1 / 400 : ℝ)) / (γ / 4) ^ 2 ≤ 2560 * (P : ℝ) ^ 4 := by
      rw [show (2 : ℝ) / (1 / 400 : ℝ) = 800 by norm_num,
        show 2 * Real.log 800 / (γ / 4) ^ 2 = 32 * Real.log 800 * (1 / γ ^ 2) by field_simp; ring]
      nlinarith [show (0 : ℝ) ≤ 1 / γ ^ 2 by positivity, hinvγ2_le]
    have h1 : fourierSampleCount (γ / 4) (1 / 400) ≤ 2561 * P ^ 4 :=
      fourierSampleCount_le_of_le (by push_cast; linarith [h1P_pow 4])
    exact max_le (le_trans (Nat.one_le_pow 4 P hP1) (Nat.le_mul_of_pos_left _ (by norm_num))) h1
  set Q_B := max 2 (Nat.ceil (1600 / γ ^ 2))
  have hQB_le : (Q_B : ℝ) ≤ 12802 * (P : ℝ) ^ 4 := by
    have hc : (Nat.ceil (1600 / γ ^ 2) : ℝ) ≤ 1600 * (1 / γ ^ 2) + 1 := by
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1600 / γ ^ 2)).le
      have heq : 1600 / γ ^ 2 = 1600 * (1 / γ ^ 2) := by ring
      linarith
    rw [show (Q_B : ℝ) = max (2 : ℝ) (Nat.ceil (1600 / γ ^ 2) : ℝ) by simp [Q_B]]
    exact max_le (by linarith [h1P_pow 4]) (by linarith [h1P_pow 4, hinvγ2_le])
  set p_hit := τ / (64 * (k : ℝ) * (Q_B : ℝ))
  have hinv_phit_le : 1 / p_hit ≤ 819328 * (P : ℝ) ^ 8 := by
    have heq : 1 / p_hit = 64 * (k : ℝ) * (Q_B : ℝ) * (1 / τ) := by dsimp [p_hit]; field_simp
    rw [heq]
    calc 64 * (k : ℝ) * (Q_B : ℝ) * (1 / τ)
        ≤ 64 * (P : ℝ) * (12802 * (P : ℝ) ^ 4) * (P : ℝ) ^ 3 := by
          have hkQ : (k : ℝ) * (Q_B : ℝ) ≤ (P : ℝ) * (12802 * (P : ℝ) ^ 4) :=
            mul_le_mul hk_le_P hQB_le (by positivity) (by positivity)
          exact mul_le_mul (by linarith) hinvτ_le (by positivity) (by positivity)
      _ = 819328 * (P : ℝ) ^ 8 := by ring
  have hlog_cand : Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) ≤ 8 * (P : ℝ) := by
    have hnum_le : 4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) ≤ (2 : ℝ) ^ 3 * (P : ℝ) ^ 4 := by
      have hkε : (k : ℝ) ^ 2 / ε ^ 2 ≤ (P : ℝ) ^ 4 := by
        rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        calc (k : ℝ) ^ 2 * (1 / ε) ^ 2
            ≤ (P : ℝ) ^ 2 * (P : ℝ) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hk_le_P 2)
                (pow_le_pow_left₀ (by positivity) hinvε_le_P 2) (by positivity) (by positivity)
          _ = (P : ℝ) ^ 4 := by ring
      linarith [h1P_pow 4]
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    calc 4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ
        ≤ ((2 : ℝ) ^ 3 * (P : ℝ) ^ 4) * (1 / δ) := by
          rw [div_eq_mul_inv, one_div]
          exact mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ ≤ (Real.exp (3 * (P : ℝ)) * (Real.exp (P : ℝ)) ^ 4) * Real.exp (P : ℝ) :=
          mul_le_mul (mul_le_mul (pow2_le_exp 3)
            (pow_le_pow_left₀ (by positivity) hP_le_expP 4) (by positivity) (by positivity))
            hinvδ_le_expP (by positivity) (by positivity)
      _ = Real.exp (8 * (P : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL_tight : rawCandCount k ε δ ≤ 10 ^ 7 * P ^ 10 := by
    have hlog_nn : 0 ≤ Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) :=
      Real.log_nonneg (by
        rw [le_div_iff₀ hδ0]
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 / ε ^ 2 by positivity])
    have hprod : Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit ≤
        6554624 * (P : ℝ) ^ 9 := by
      rw [div_eq_mul_inv, ← one_div p_hit]
      calc Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) * (1 / p_hit)
          ≤ (8 * (P : ℝ)) * (819328 * (P : ℝ) ^ 8) :=
            mul_le_mul hlog_cand hinv_phit_le (by positivity) (by positivity)
        _ = 6554624 * (P : ℝ) ^ 9 := by ring
    have hc : Nat.ceil (Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit) ≤
        6554624 * P ^ 9 := Nat.ceil_le.mpr (by push_cast; exact hprod)
    have hpow9_10 : P ^ 9 ≤ P ^ 10 := Nat.pow_le_pow_right hP1 (by norm_num)
    have h1pow10 : 1 ≤ P ^ 10 := Nat.one_le_pow 10 P hP1
    calc rawCandCount k ε δ
        = Nat.ceil (Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit) + 1 := rfl
      _ ≤ 6554624 * P ^ 10 + P ^ 10 :=
          Nat.add_le_add (hc.trans (Nat.mul_le_mul_left _ hpow9_10)) h1pow10
      _ ≤ 10 ^ 7 * P ^ 10 := by
          rw [← Nat.add_one_mul]
          exact Nat.mul_le_mul_right _ (by norm_num)
  set L := rawCandCount k ε δ
  have hLR : (L : ℝ) ≤ (10 : ℝ) ^ 7 * (P : ℝ) ^ 10 := by exact_mod_cast hL_tight
  have hmTest_le : max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L : ℝ) + 1)))) ≤
      840001 * P := by
    have harg : 2 / (δ / (24 * ((L : ℝ) + 1))) ≤ Real.exp (42 * (P : ℝ)) := by
      have h1 : 2 / (δ / (24 * ((L : ℝ) + 1))) = 48 * ((L : ℝ) + 1) * (1 / δ) := by
        field_simp; ring
      rw [h1]
      have hnum : 48 * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ 31 * (P : ℝ) ^ 10 := by
        have h10 := h1P_pow 10
        linarith
      calc 48 * ((L : ℝ) + 1) * (1 / δ)
          ≤ ((2 : ℝ) ^ 31 * (P : ℝ) ^ 10) * (1 / δ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ (Real.exp (31 * (P : ℝ)) * (Real.exp (P : ℝ)) ^ 10) * Real.exp (P : ℝ) :=
            mul_le_mul (mul_le_mul (pow2_le_exp 31)
              (pow_le_pow_left₀ (by positivity) hP_le_expP 10) (by positivity) (by positivity))
              hinvδ_le_expP (by positivity) (by positivity)
        _ = Real.exp (42 * (P : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hlog : Real.log (2 / (δ / (24 * ((L : ℝ) + 1)))) ≤ 42 * (P : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr harg
    have hc : fourierSampleCount (1 / 100) (δ / (24 * ((L : ℝ) + 1))) ≤ 840000 * P := by
      refine fourierSampleCount_le_of_le ?_
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      linarith
    exact max_le (le_trans hP1 (Nat.le_mul_of_pos_left P (by norm_num)))
      (hc.trans (Nat.mul_le_mul_right P (by norm_num)))
  have hmCorr_le : max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L : ℝ) + 1) ^ 2))) ≤
      4051 * P := by
    have harg : 2 / (δ / (8 * ((L : ℝ) + 1) ^ 2)) ≤ Real.exp (81 * (P : ℝ)) := by
      have h1 : 2 / (δ / (8 * ((L : ℝ) + 1) ^ 2)) = 16 * ((L : ℝ) + 1) ^ 2 * (1 / δ) := by
        field_simp; ring
      rw [h1]
      have hLp1 : (L : ℝ) + 1 ≤ 2 * (10 : ℝ) ^ 7 * (P : ℝ) ^ 10 := by
        have h10 := h1P_pow 10
        linarith
      have hnum : 16 * ((L : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ 60 * (P : ℝ) ^ 20 := by
        have hsq := pow_le_pow_left₀ (by positivity) hLp1 2
        have hcoef : 16 * (2 * (10 : ℝ) ^ 7) ^ 2 ≤ (2 : ℝ) ^ 60 := by norm_num
        calc 16 * ((L : ℝ) + 1) ^ 2
            ≤ 16 * (2 * (10 : ℝ) ^ 7 * (P : ℝ) ^ 10) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ = (16 * (2 * (10 : ℝ) ^ 7) ^ 2) * (P : ℝ) ^ 20 := by ring
          _ ≤ (2 : ℝ) ^ 60 * (P : ℝ) ^ 20 :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
      calc 16 * ((L : ℝ) + 1) ^ 2 * (1 / δ)
          ≤ ((2 : ℝ) ^ 60 * (P : ℝ) ^ 20) * (1 / δ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ (Real.exp (60 * (P : ℝ)) * (Real.exp (P : ℝ)) ^ 20) * Real.exp (P : ℝ) :=
            mul_le_mul (mul_le_mul (pow2_le_exp 60)
              (pow_le_pow_left₀ (by positivity) hP_le_expP 20) (by positivity) (by positivity))
              hinvδ_le_expP (by positivity) (by positivity)
        _ = Real.exp (81 * (P : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hlog : Real.log (2 / (δ / (8 * ((L : ℝ) + 1) ^ 2))) ≤ 81 * (P : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr harg
    have hc : fourierSampleCount (1 / 5) (δ / (8 * ((L : ℝ) + 1) ^ 2)) ≤ 4050 * P := by
      refine fourierSampleCount_le_of_le ?_
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      linarith
    exact max_le (le_trans hP1 (Nat.le_mul_of_pos_left P (by norm_num)))
      (hc.trans (Nat.mul_le_mul_right P (by norm_num)))
  have hC1 : 2561 ≤ C0 := by dsimp [C0]; norm_num
  have hC2 : 10 ^ 7 ≤ C0 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine ⟨hM_tight.trans (Nat.mul_le_mul_right _ hC1),
    hL_tight.trans (Nat.mul_le_mul_right _ hC2), ?_⟩
  have hMR : (rawDiscPairs k ε : ℝ) ≤ 2561 * (P : ℝ) ^ 4 := by exact_mod_cast hM_tight
  have hmTR : (max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L : ℝ) + 1)))) : ℝ) ≤
      840001 * (P : ℝ) := by exact_mod_cast hmTest_le
  have hmCR : (max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L : ℝ) + 1) ^ 2))) : ℝ) ≤
      4051 * (P : ℝ) := by exact_mod_cast hmCorr_le
  have hp15 : (P : ℝ) ^ 15 ≤ (P : ℝ) ^ 26 := pow_le_pow_right₀ h1PR (by norm_num)
  have hp25 : (P : ℝ) ^ 25 ≤ (P : ℝ) ^ 26 := pow_le_pow_right₀ h1PR (by norm_num)
  have htotR : (getOraclesQueryBound k ε δ : ℝ) ≤ (10 : ℝ) ^ 25 * (P : ℝ) ^ 26 := by
    dsimp only [getOraclesQueryBound]
    push_cast
    have ht1 : (L : ℝ) * (14 *
        (max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L : ℝ) + 1)))) : ℝ) *
        (rawDiscPairs k ε : ℝ)) ≤
        ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) *
          (14 * (840001 * (P : ℝ)) * (2561 * (P : ℝ) ^ 4)) :=
      mul_le_mul hLR (mul_le_mul (mul_le_mul_of_nonneg_left hmTR (by norm_num)) hMR
        (by positivity) (by positivity)) (by positivity) (by positivity)
    have ht2 : (L : ℝ) * ((L : ℝ) *
        ((max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L : ℝ) + 1) ^ 2))) : ℝ) *
        (4 * (rawDiscPairs k ε : ℝ)))) ≤
        ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) * (((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) *
          ((4051 * (P : ℝ)) * (4 * (2561 * (P : ℝ) ^ 4)))) :=
      mul_le_mul hLR (mul_le_mul hLR
        (mul_le_mul hmCR (mul_le_mul_of_nonneg_left hMR (by norm_num))
          (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    have hc1 : ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) *
          (14 * (840001 * (P : ℝ)) * (2561 * (P : ℝ) ^ 4)) ≤
        (10 : ℝ) ^ 24 * (P : ℝ) ^ 15 := by
      have : (10 : ℝ) ^ 7 * 14 * 840001 * 2561 ≤ (10 : ℝ) ^ 24 := by norm_num
      calc ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) * (14 * (840001 * (P : ℝ)) * (2561 * (P : ℝ) ^ 4))
          = ((10 : ℝ) ^ 7 * 14 * 840001 * 2561) * (P : ℝ) ^ 15 := by ring
        _ ≤ (10 : ℝ) ^ 24 * (P : ℝ) ^ 15 := mul_le_mul_of_nonneg_right this (by positivity)
    have hc2 : ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) * (((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) *
          ((4051 * (P : ℝ)) * (4 * (2561 * (P : ℝ) ^ 4)))) ≤
        (10 : ℝ) ^ 24 * (P : ℝ) ^ 25 := by
      have : (10 : ℝ) ^ 7 * (10 : ℝ) ^ 7 * 4051 * 4 * 2561 ≤ (10 : ℝ) ^ 24 := by norm_num
      calc ((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) * (((10 : ℝ) ^ 7 * (P : ℝ) ^ 10) *
            ((4051 * (P : ℝ)) * (4 * (2561 * (P : ℝ) ^ 4))))
          = ((10 : ℝ) ^ 7 * (10 : ℝ) ^ 7 * 4051 * 4 * 2561) * (P : ℝ) ^ 25 := by ring
        _ ≤ (10 : ℝ) ^ 24 * (P : ℝ) ^ 25 := mul_le_mul_of_nonneg_right this (by positivity)
    have h1_26 : (10 : ℝ) ^ 24 * (P : ℝ) ^ 15 ≤ (10 : ℝ) ^ 24 * (P : ℝ) ^ 26 :=
      mul_le_mul_of_nonneg_left hp15 (by positivity)
    have h2_26 : (10 : ℝ) ^ 24 * (P : ℝ) ^ 25 ≤ (10 : ℝ) ^ 24 * (P : ℝ) ^ 26 :=
      mul_le_mul_of_nonneg_left hp25 (by positivity)
    have hsum24 : (10 : ℝ) ^ 24 * (P : ℝ) ^ 26 + (10 : ℝ) ^ 24 * (P : ℝ) ^ 26 ≤
        (10 : ℝ) ^ 25 * (P : ℝ) ^ 26 := by
      have : (2 : ℝ) * (10 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 25 := by norm_num
      calc (10 : ℝ) ^ 24 * (P : ℝ) ^ 26 + (10 : ℝ) ^ 24 * (P : ℝ) ^ 26
          = (2 * (10 : ℝ) ^ 24) * (P : ℝ) ^ 26 := by ring
        _ ≤ (10 : ℝ) ^ 25 * (P : ℝ) ^ 26 := mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  exact_mod_cast htotR

/-- Well-formedness predicate for the descriptor list output by `getApproxOracles`. -/
@[expose] def ValidOracleDescs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (k : ℕ) (ε ν δ : ℝ) (descs : List (OracleDesc ι)) : Prop :=
  descs.length ≤ rawCandCount k ε δ ∧
    ∃ (S : Finset ι) (jFn : Fin descs.length → ι),
      Function.Injective jFn ∧
      univ.image jFn = S ∧
      (∀ i : ι, ε ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f) → i ∈ S) ∧
      (∀ r : Fin descs.length,
        (descs.get r).numPairs = rawDiscPairs k ε ∧
        IsCloseToSignedDictator (1 / 20) (jFn r) (evalRawDesc f (descs.get r)) ∧
        relDist (evalDesc f (descs.get r)) (dictator (jFn r)) ≤ min (1 / 20) ν) ∧
      IsApproxCoordOracle f (min (1 / 20) ν) S
        (fun r ↦ evalDesc f (descs.get r))
        (fun _ ↦ (2 + 4 * boostReps (3 / 10)
          (min (1 / 40) (ν / 2) * (δ / (2 * ((rawCandCount k ε δ : ℝ) + 1))))) *
          rawDiscPairs k ε)

private def keptIdxList {L : ℕ} (pf : Fin L → Bool) (prf : Fin L → Fin L → Bool) :
    List (Fin L) :=
  (List.finRange L).filter fun b ↦
    pf b && (List.finRange L).all fun a ↦
      !(decide (a.val < b.val) && pf a && prf a b)

private theorem dedup_kept_indices {ι : Type*} [DecidableEq ι]
    {L : ℕ} (Close50 Close20 : Fin L → ι → Prop)
    (pf : Fin L → Bool) (prf : Fin L → Fin L → Bool)
    (h50_to_20 : ∀ a i, Close50 a i → Close20 a i)
    (h20_uniq : ∀ a i₁ i₂, Close20 a i₁ → Close20 a i₂ → i₁ = i₂)
    (hpf : ∀ a : Fin L,
      ((∃ i, Close50 a i) → pf a = true) ∧
      ((¬∃ j, Close20 a j) → pf a = false))
    (hprf : ∀ a b : Fin L, a.val < b.val → pf a = true → pf b = true →
      ∀ j₁ j₂ : ι, Close20 a j₁ → Close20 b j₂ → (prf a b = true ↔ j₁ = j₂)) :
    (keptIdxList pf prf).length ≤ L ∧
      ∃ (S : Finset ι) (jFn : Fin (keptIdxList pf prf).length → ι),
        Function.Injective jFn ∧
        univ.image jFn = S ∧
        (∀ i : ι, (∃ a : Fin L, Close50 a i) → i ∈ S) ∧
        (∀ r : Fin (keptIdxList pf prf).length,
          pf ((keptIdxList pf prf).get r) = true ∧
            Close20 ((keptIdxList pf prf).get r) (jFn r)) := by
  have hlen_le : (keptIdxList pf prf).length ≤ L :=
    (List.length_filter_le _ _).trans (List.length_finRange (n := L)).le
  refine ⟨hlen_le, ?_⟩
  have hpass_of_kept (r : Fin (keptIdxList pf prf).length) :
      pf ((keptIdxList pf prf).get r) = true := by
    have hmem := List.get_mem (keptIdxList pf prf) r
    exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2).1
  have hex_coord (r : Fin (keptIdxList pf prf).length) :
      ∃ j : ι, Close20 ((keptIdxList pf prf).get r) j := by
    by_contra hno
    exact Bool.noConfusion ((hpass_of_kept r).symm.trans ((hpf _).2 hno))
  obtain ⟨jFn, hjFn_close⟩ :
      ∃ jFn : Fin (keptIdxList pf prf).length → ι,
        ∀ r, Close20 ((keptIdxList pf prf).get r) (jFn r) :=
    ⟨fun r ↦ Classical.choose (hex_coord r), fun r ↦ Classical.choose_spec (hex_coord r)⟩
  have hkept_nodup : (keptIdxList pf prf).Nodup :=
    (List.nodup_finRange L).filter _
  have hjFn_inj : Function.Injective jFn := by
    intro r₁ r₂ heq
    by_contra hne
    have hb_ne : (keptIdxList pf prf).get r₁ ≠ (keptIdxList pf prf).get r₂ :=
      fun hb ↦ hne ((List.Nodup.get_inj_iff hkept_nodup).mp hb)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb_ne) with hlt | hlt
    · have hm₂ := List.get_mem (keptIdxList pf prf) r₂
      have hall := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hm₂).2).2
      have hb1 := List.all_eq_true.mp hall ((keptIdxList pf prf).get r₁) (List.mem_finRange _)
      rw [decide_eq_true hlt, hpass_of_kept r₁, Bool.true_and, Bool.true_and,
        Bool.not_eq_true'] at hb1
      have hpt := (hprf _ _ hlt (hpass_of_kept r₁) (hpass_of_kept r₂)
        (jFn r₁) (jFn r₂) (hjFn_close r₁) (hjFn_close r₂)).mpr heq
      exact Bool.noConfusion (hb1.symm.trans hpt)
    · have hm₁ := List.get_mem (keptIdxList pf prf) r₁
      have hall := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hm₁).2).2
      have hb2 := List.all_eq_true.mp hall ((keptIdxList pf prf).get r₂) (List.mem_finRange _)
      rw [decide_eq_true hlt, hpass_of_kept r₂, Bool.true_and, Bool.true_and,
        Bool.not_eq_true'] at hb2
      have hpt := (hprf _ _ hlt (hpass_of_kept r₂) (hpass_of_kept r₁)
        (jFn r₂) (jFn r₁) (hjFn_close r₂) (hjFn_close r₁)).mpr heq.symm
      exact Bool.noConfusion (hb2.symm.trans hpt)
  refine ⟨univ.image jFn, jFn, hjFn_inj, rfl, fun i ⟨a₀, ha₀_50⟩ ↦ ?_,
    fun r ↦ ⟨hpass_of_kept r, hjFn_close r⟩⟩
  have hex_nat : ∃ n : ℕ, ∃ hn : n < L, pf ⟨n, hn⟩ = true ∧ Close20 ⟨n, hn⟩ i :=
    ⟨a₀.val, a₀.isLt, (hpf a₀).1 ⟨i, ha₀_50⟩, h50_to_20 a₀ i ha₀_50⟩
  obtain ⟨hn₀, hb₀_pf, hb₀_20⟩ := @Nat.find_spec _ (Classical.decPred _) hex_nat
  let b₀ : Fin L := ⟨@Nat.find _ (Classical.decPred _) hex_nat, hn₀⟩
  have hb₀_min : ∀ a' : Fin L, a'.val < b₀.val → pf a' = true → ¬Close20 a' i :=
    fun a' hlt hpfa' hc ↦
      @Nat.find_min _ (Classical.decPred _) hex_nat a'.val hlt ⟨a'.isLt, hpfa', hc⟩
  have hb₀_kept : b₀ ∈ keptIdxList pf prf := by
    refine List.mem_filter.mpr ⟨List.mem_finRange b₀, ?_⟩
    rw [hb₀_pf, Bool.true_and, List.all_eq_true]
    intro a' _
    by_cases hlt : a'.val < b₀.val
    · rw [decide_eq_true hlt, Bool.true_and]
      by_cases hpfa' : pf a' = true
      · rw [hpfa', Bool.true_and, Bool.not_eq_true']
        have hex_a' : ∃ j', Close20 a' j' := by
          by_contra hno
          exact Bool.noConfusion (hpfa'.symm.trans ((hpf a').2 hno))
        obtain ⟨j', hj'⟩ := hex_a'
        have hj'_ne : j' ≠ i := fun heq ↦ hb₀_min a' hlt hpfa' (heq ▸ hj')
        exact Bool.eq_false_iff.mpr fun hpt ↦
          hj'_ne ((hprf a' b₀ hlt hpfa' hb₀_pf j' i hj' hb₀_20).mp hpt)
      · rw [Bool.eq_false_iff.mpr hpfa', Bool.false_and]; rfl
    · rw [decide_eq_false hlt, Bool.false_and, Bool.false_and]; rfl
  obtain ⟨r₀, hr₀_eq⟩ := List.mem_iff_get.mp hb₀_kept
  have hj_eq : jFn r₀ = i := by
    have hc1 := hjFn_close r₀
    rw [hr₀_eq] at hc1
    exact h20_uniq b₀ (jFn r₀) i hc1 hb₀_20
  exact mem_image.mpr ⟨r₀, mem_univ r₀, hj_eq⟩

private theorem pure_apply_not_toReal_le (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((PMF.pure b) (!b)).toReal ≤ δ := by
  have hne : (!b) ≠ b := by cases b <;> decide
  rw [PMF.pure_apply, ite_eq_right hne, ENNReal.toReal_zero]
  exact hδ

private theorem isApproxCoordOracle_of_descs {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (ν : ℝ) {M_pairs R_ν : ℕ}
    {descs : List (OracleDesc ι)} {S : Finset ι} {jFn : Fin descs.length → ι}
    (hjFn_inj : Function.Injective jFn) (hS_eq : univ.image jFn = S)
    (hnb : ∀ r : Fin descs.length, (descs.get r).numBoost = R_ν)
    (hnp : ∀ r : Fin descs.length, (descs.get r).numPairs = M_pairs)
    (hdist : ∀ r : Fin descs.length,
      relDist (evalDesc f (descs.get r)) (dictator (jFn r)) ≤ min (1 / 20) ν) :
    IsApproxCoordOracle f (min (1 / 20) ν) S
      (fun r ↦ evalDesc f (descs.get r))
      (fun _ ↦ (2 + 4 * R_ν) * M_pairs) :=
  { close_to_some := fun r ↦
      ⟨jFn r, hS_eq ▸ mem_image_of_mem jFn (mem_univ r), Or.inl (hdist r)⟩
    unique_for_coord := fun i hi ↦ by
      rw [← hS_eq] at hi
      obtain ⟨r, _, rfl⟩ := mem_image.mp hi
      refine ⟨r, Or.inl (hdist r), fun r' hr' ↦ ?_⟩
      have hlt_q : min (1 / 20) ν < 1 / 4 :=
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      exact hjFn_inj (isCloseToSignedDictator_unique hlt_q (Or.inl (hdist r')) hr')
    computable := fun r δ_e hδ_e ↦
      ⟨runDesc (descs.get r),
        fun x ↦ by
          have hq_r := (runDesc_spec f (descs.get r) x).1
          rw [hnb r, hnp r] at hq_r
          exact hq_r,
        fun x ↦ by
          rw [(runDesc_spec f (descs.get r) x).2]
          exact pure_apply_not_toReal_le (evalDesc f (descs.get r) x) hδ_e.le⟩ }

private theorem validOracleDescs_of_good {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (k : ℕ) (ε ν δ : ℝ)
    {Q_B M_disc L_cand R_ν : ℕ}
    (hL_eq : L_cand = rawCandCount k ε δ)
    (hM_eq : M_disc = rawDiscPairs k ε)
    (hR_eq : R_ν = boostReps (3 / 10)
      (min (1 / 40) (ν / 2) * (δ / (2 * ((rawCandCount k ε δ : ℝ) + 1)))))
    (ts : Fin L_cand → RawCand ι k Q_B M_disc)
    (pf : Fin L_cand → Bool)
    (prf : Fin L_cand → Fin L_cand → Bool)
    (ys : Fin L_cand → Fin R_ν → (ι → Bool))
    (hts : ∀ i : ι, ε ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f) →
      ∃ a : Fin L_cand, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a))))
    (hpf : ∀ a : Fin L_cand,
      ((∃ i, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))) →
        pf a = true) ∧
      ((¬∃ j, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a)))) →
        pf a = false))
    (hprf : ∀ a b : Fin L_cand, a.val < b.val → pf a = true → pf b = true →
      ∀ j₁ j₂ : ι,
        IsCloseToSignedDictator (1 / 20) j₁ (evalRawDesc f (mkRawDesc (ts a))) →
        IsCloseToSignedDictator (1 / 20) j₂ (evalRawDesc f (mkRawDesc (ts b))) →
        (prf a b = true ↔ j₁ = j₂))
    (hys : ∀ a : Fin L_cand, pf a = true →
      ∀ j : ι, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a))) →
        relDist (evalDesc f (withBoostMasks (mkRawDesc (ts a)) R_ν (ys a))) (dictator j) ≤
          min (1 / 20) ν) :
    ValidOracleDescs f k ε ν δ
      ((keptIdxList pf prf).map fun b ↦ withBoostMasks (mkRawDesc (ts b)) R_ν (ys b)) := by
  obtain ⟨hlen_le, S, jFn₀, hjFn₀_inj, hS_eq₀, hcov₀, hr₀⟩ :=
    dedup_kept_indices
      (fun a i ↦ IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a))))
      (fun a i ↦ IsCloseToSignedDictator (1 / 20) i (evalRawDesc f (mkRawDesc (ts a))))
      pf prf
      (fun _ _ h ↦ h.mono (by norm_num))
      (fun _ _ _ h1 h2 ↦ isCloseToSignedDictator_unique (by norm_num : (1 / 20 : ℝ) < 1 / 4) h1 h2)
      hpf hprf
  obtain ⟨descs, hdescs⟩ : ∃ d : List (OracleDesc ι),
      d = (keptIdxList pf prf).map fun b ↦ withBoostMasks (mkRawDesc (ts b)) R_ν (ys b) := ⟨_, rfl⟩
  rw [← hdescs]
  have hlen_eq : descs.length = (keptIdxList pf prf).length := by rw [hdescs, List.length_map]
  let jFn : Fin descs.length → ι := fun r ↦ jFn₀ (r.cast hlen_eq)
  have hjFn_inj : Function.Injective jFn := fun r₁ r₂ heq ↦ by
    have hc := hjFn₀_inj heq
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  have hS_eq : univ.image jFn = S := by
    rw [← hS_eq₀]
    ext i
    simp only [jFn, mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨r, rfl⟩; exact ⟨r.cast hlen_eq, rfl⟩,
      by rintro ⟨r₀, rfl⟩; exact ⟨r₀.cast hlen_eq.symm, rfl⟩⟩
  have hget (r : Fin descs.length) :
      descs.get r = withBoostMasks (mkRawDesc (ts ((keptIdxList pf prf).get (r.cast hlen_eq))))
        R_ν (ys ((keptIdxList pf prf).get (r.cast hlen_eq))) := by
    subst hdescs; simp
  have hr_props (r : Fin descs.length) :
      (descs.get r).numPairs = rawDiscPairs k ε ∧
        IsCloseToSignedDictator (1 / 20) (jFn r) (evalRawDesc f (descs.get r)) ∧
        relDist (evalDesc f (descs.get r)) (dictator (jFn r)) ≤ min (1 / 20) ν := by
    obtain ⟨hp, hc⟩ := hr₀ (r.cast hlen_eq)
    rw [hget r]
    exact ⟨by rw [← hM_eq]; rfl,
      by rw [evalRawDesc_withBoostMasks]; exact hc,
      hys _ hp (jFn r) hc⟩
  refine ⟨hL_eq ▸ (hlen_eq ▸ hlen_le), S, jFn, hjFn_inj, hS_eq, fun i hi ↦ hcov₀ i (hts i hi),
    hr_props, ?_⟩
  rw [← hR_eq]
  exact isApproxCoordOracle_of_descs f ν hjFn_inj hS_eq
    (fun r ↦ by rw [hget r]; rfl) (fun r ↦ (hr_props r).1) (fun r ↦ (hr_props r).2.2)

/-- Corollary 4.3 (`corollary:get-oracles`, `main-no-comments.tex:555-558`, constructive proof of
De–Mossel–Neeman [FOCS 2019, Lemma 3.6]): with `getOraclesQueryBound k ε δ`
(`≤ poly(k, 1/ε, log(1/δ))`) queries to `f`, `getApproxOracles k ε ν δ` outputs at most
`rawCandCount k ε δ` (`≤ poly(k, 1/ε, log(1/δ))`) coordinate-oracle descriptors that, with
probability at least `1 - δ`, form a `(min 0.05 ν)`-approximate coordinate oracle (in fact
`(min 0.05 ν)`-close to unsigned `+Dict_i`) covering every coordinate `i` with
`lowDegInf k i (toRealSign f) ≥ ε² / k`. -/
public theorem corollary_get_oracles {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool)
    {ε ν δ : ℝ} (hε0 : 0 < ε) (hν0 : 0 < ν) (hδ0 : 0 < δ) :
    ProbOracleComp.IsQueryBounded (getApproxOracles (ι := ι) k ε ν δ) (getOraclesQueryBound k ε δ) ∧
      ((evalQueryAlg (getApproxOracles k ε ν δ) f).toOuterMeasure
        {descs | ¬ValidOracleDescs f k ε ν δ descs}).toReal ≤ δ := by
  set τ := ε ^ 2 / (k : ℝ)
  have hτ0 : 0 < τ := by positivity
  set γ := Real.sqrt (τ / (8 * (k : ℝ)))
  set Q_B := max 2 (Nat.ceil (1600 / γ ^ 2))
  set M_disc := rawDiscPairs k ε
  set L_cand := rawCandCount k ε δ
  set mTest := max 1 (fourierSampleCount (1 / 100) (δ / (24 * ((L_cand : ℝ) + 1))))
  set mCorr := max 1 (fourierSampleCount (1 / 5) (δ / (8 * ((L_cand : ℝ) + 1) ^ 2)))
  set R_ν := boostReps (3 / 10) (min (1 / 40) (ν / 2) * (δ / (2 * ((L_cand : ℝ) + 1))))
  set δ_t := δ / (8 * ((L_cand : ℝ) + 1))
  set δ_c := δ / (8 * ((L_cand : ℝ) + 1) ^ 2)
  have hδ_t : 0 < δ_t := by positivity
  have hδ_c : 0 < δ_c := by positivity
  have hmTest_ge : fourierSampleCount (1 / 100) (δ_t / 3) ≤ mTest := by
    have heq : δ_t / 3 = δ / (24 * ((L_cand : ℝ) + 1)) := by dsimp [δ_t]; field_simp; ring
    rw [heq]; exact le_max_right 1 _
  have hmCorr_ge : fourierSampleCount (1 / 5) δ_c ≤ mCorr := le_max_right 1 _
  -- 1. Worst-case query bound
  have hq : ProbOracleComp.IsQueryBounded (getApproxOracles (ι := ι) k ε ν δ)
      (getOraclesQueryBound k ε δ) := by
    have hq_ts : ProbOracleComp.IsQueryBounded (spec := fnQuerySpec ι)
        (replicateFin L_cand (sampleUniform (RawCand ι k Q_B M_disc))) 0 := by
      simpa using isQueryBounded_replicateFin L_cand (isQueryBounded_sampleUniform _)
    have hq_pass (ts : Fin L_cand → RawCand ι k Q_B M_disc) :
        ProbOracleComp.IsQueryBounded
          (finMapM fun a : Fin L_cand ↦ testRawCandidate (mkRawDesc (ts a)) mTest)
          (L_cand * (14 * mTest * M_disc)) :=
      isQueryBounded_finMapM fun a ↦ (testRawCandidate_spec f (mkRawDesc (ts a)) hδ_t hmTest_ge).1
    have hq_pair (ts : Fin L_cand → RawCand ι k Q_B M_disc) :
        ProbOracleComp.IsQueryBounded
          (finMapM fun a : Fin L_cand ↦ finMapM fun b : Fin L_cand ↦
            if a.val < b.val then sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
            else pure false)
          (L_cand * (L_cand * (mCorr * (4 * M_disc)))) := by
      refine isQueryBounded_finMapM fun a ↦ isQueryBounded_finMapM fun b ↦ ?_
      split_ifs
      · have h1 := sameCoordTest_isQueryBounded (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
        exact h1.mono (by rw [mkRawDesc_numPairs, mkRawDesc_numPairs]; linarith)
      · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    have hq_ys : ProbOracleComp.IsQueryBounded (spec := fnQuerySpec ι)
        (finMapM fun _ : Fin L_cand ↦ sampleUniform (Fin R_ν → (ι → Bool))) 0 := by
      simpa using isQueryBounded_finMapM fun _ : Fin L_cand ↦
        isQueryBounded_sampleUniform (Fin R_ν → (ι → Bool))
    change ProbOracleComp.IsQueryBounded _
      (L_cand * (14 * mTest * M_disc) + L_cand * (L_cand * (mCorr * (4 * M_disc))))
    rw [show L_cand * (14 * mTest * M_disc) + L_cand * (L_cand * (mCorr * (4 * M_disc))) =
      0 + (L_cand * (14 * mTest * M_disc) +
        (L_cand * (L_cand * (mCorr * (4 * M_disc))) + 0)) by ring]
    exact hq_ts.bind fun ts ↦ (hq_pass ts).bind fun passFlags ↦
      (hq_pair ts).bind fun pairFlags ↦ isQueryBounded_map _ hq_ys
  refine ⟨hq, ?_⟩
  -- 2. Four-stage probability analysis
  set H := OracleComp.sumHandler ProbComp.unifOracle (fnOracle f)
  -- Stage A: `ts` hits every influential coordinate
  let GoodTs : Set (Fin L_cand → RawCand ι k Q_B M_disc) :=
    {ts | ∀ i : ι, τ ≤ lowDegInf k i (toRealSign f) →
      ∃ a : Fin L_cand, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))}
  have hStageA : ((OracleComp.evalWith H
      (replicateFin L_cand (sampleUniform (RawCand ι k Q_B M_disc)))).toOuterMeasure
        GoodTsᶜ).toReal ≤ δ / 4 := by
    dsimp only [H]
    rw [evalWith_replicateFin, evalWith_sampleUniform]
    set pUnif := PMF.uniformOfFintype (RawCand ι k Q_B M_disc)
    set pPi := Cslib.Probability.PMF.pi fun _ : Fin L_cand ↦ pUnif
    set S_inf := univ.filter fun i : ι ↦ τ ≤ lowDegInf k i (toRealSign f)
    have hcard_inf : (#S_inf : ℝ) ≤ (k : ℝ) ^ 2 / ε ^ 2 := by
      have hsum_lb : (#S_inf : ℝ) * τ ≤ ∑ i ∈ S_inf, lowDegInf k i (toRealSign f) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
      have hsum_ub : ∑ i ∈ S_inf, lowDegInf k i (toRealSign f) ≤ k := by
        calc ∑ i ∈ S_inf, lowDegInf k i (toRealSign f)
            ≤ ∑ i : ι, lowDegInf k i (toRealSign f) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun i _ _ ↦ lowDegreeInfluence_nonneg k i _
          _ ≤ (k : ℝ) * 𝔼 x, toRealSign f x ^ 2 :=
              sum_lowDegreeInfluence_le_mul_expect_sq k (toRealSign f)
          _ = k := by simp
      have hle : (#S_inf : ℝ) * (ε ^ 2 / (k : ℝ)) ≤ k := hsum_lb.trans hsum_ub
      rw [le_div_iff₀ (by positivity)]
      have hk_pos : (0 : ℝ) < k := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle hk_pos.le
      have hcancel : (#S_inf : ℝ) * (ε ^ 2 / (k : ℝ)) * (k : ℝ) = (#S_inf : ℝ) * ε ^ 2 := by
        field_simp
      linarith
    set p_hit := τ / (64 * (k : ℝ) * (Q_B : ℝ))
    have hphit_pos : 0 < p_hit := by positivity
    have hmiss_single (i : ι) (hi : i ∈ S_inf) :
        ((pPi).toOuterMeasure
          {ts | ∀ a : Fin L_cand,
            ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))}).toReal ≤
          Real.exp (-(L_cand : ℝ) * p_hit) := by
      have hhit : p_hit ≤ (pUnif.toOuterMeasure
          {t | IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}).toReal := by
        dsimp only [p_hit, pUnif, M_disc, rawDiscPairs, Q_B, γ, τ]
        exact sampleRawCand_hit_prob hk f hτ0 (mem_filter.mp hi).2
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl pUnif
        {t | IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}
      have h1_sub : (pUnif.toOuterMeasure
          {t | ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}).toReal ≤
          Real.exp (-p_hit) := by
        have hle1 : (pUnif.toOuterMeasure
            {t | IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}ᶜ).toReal ≤
            1 - p_hit := by linarith
        exact hle1.trans (by linarith [Real.add_one_le_exp (-p_hit)])
      have hpow := pi_forall_toOuterMeasure_le_pow pUnif
        {t | ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}
        (Real.exp_pos (-p_hit)).le h1_sub L_cand
      refine hpow.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hexp_le : Real.exp (-(L_cand : ℝ) * p_hit) ≤
        δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1)) := by
      have hceil : Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit ≤ L_cand := by
        have hle := Nat.le_ceil (Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit)
        have hL_eq :
            (Nat.ceil (Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) / p_hit) + 1 : ℕ) = L_cand := by
          dsimp [L_cand, rawCandCount, p_hit, Q_B, γ, τ]
        rw [← hL_eq]
        push_cast
        linarith
      rw [div_le_iff₀ hphit_pos] at hceil
      have hpos_rhs : 0 < δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1)) := by positivity
      rw [← Real.exp_log hpos_rhs]
      refine Real.exp_le_exp.mpr ?_
      have hinv : Real.log (δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1))) =
          -Real.log (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ) := by
        rw [show δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1)) =
          (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) / δ)⁻¹ by field_simp, Real.log_inv]
      linarith
    have hcov : GoodTsᶜ ⊆ ⋃ i ∈ S_inf,
        {ts : Fin L_cand → RawCand ι k Q_B M_disc |
          ∀ a : Fin L_cand,
            ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))} := by
      intro ts hts
      simp only [GoodTs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hts
      obtain ⟨i, hiτ, hnone⟩ := hts
      exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ i, hiτ⟩) hnone
    have hbu := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hcov).trans
      (MeasureTheory.measure_biUnion_finset_le S_inf _)
    have hfin_sum : (∑ i ∈ S_inf, pPi.toOuterMeasure
        {ts | ∀ a, ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have htoR := ENNReal.toReal_mono hfin_sum hbu
    rw [ENNReal.toReal_sum fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at htoR
    calc (pPi.toOuterMeasure GoodTsᶜ).toReal
        ≤ ∑ i ∈ S_inf, (pPi.toOuterMeasure
            {ts | ∀ a,
              ¬IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))}).toReal :=
                htoR
      _ ≤ ∑ _i ∈ S_inf, (δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1))) :=
          sum_le_sum fun i hi ↦ (hmiss_single i hi).trans hexp_le
      _ = (#S_inf : ℝ) * (δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) ^ 2 / ε ^ 2 + 1) * (δ / (4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 4 := by
          have hne : 4 * ((k : ℝ) ^ 2 / ε ^ 2 + 1) ≠ 0 := by positivity
          field_simp
  -- Stage B: `passFlags` soundness & completeness
  let GoodPass (ts : Fin L_cand → RawCand ι k Q_B M_disc) : Set (Fin L_cand → Bool) :=
    {pf | ∀ a : Fin L_cand,
      ((∃ i, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))) →
        pf a = true) ∧
      ((¬∃ j, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a)))) →
        pf a = false)}
  have hStageB (ts : Fin L_cand → RawCand ι k Q_B M_disc) :
      ((OracleComp.evalWith H
        (finMapM fun a : Fin L_cand ↦ testRawCandidate (mkRawDesc (ts a)) mTest)).toOuterMeasure
        (GoodPass ts)ᶜ).toReal ≤ δ / 8 := by
    let GP (a : Fin L_cand) : Set Bool :=
      {b | ((∃ i, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))) →
          b = true) ∧
        ((¬∃ j, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a)))) →
          b = false)}
    have hGP (a : Fin L_cand) :
        ((OracleComp.evalWith H (testRawCandidate (mkRawDesc (ts a)) mTest)).toOuterMeasure
          (GP a)ᶜ).toReal ≤ δ_t := by
      have hsp := testRawCandidate_spec f (mkRawDesc (ts a)) hδ_t hmTest_ge
      by_cases h50 : ∃ i, IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc (ts a)))
      · have h20 : ∃ j, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a))) := by
          obtain ⟨i, hi⟩ := h50
          exact ⟨i, hi.mono (by norm_num)⟩
        have hsub : (GP a)ᶜ ⊆ ({false} : Set Bool) := by
          intro b hb
          cases b
          · rfl
          · exfalso; exact hb ⟨fun _ ↦ rfl, fun hn ↦ absurd h20 hn⟩
        have hb1 : ((OracleComp.evalWith H
            (testRawCandidate (mkRawDesc (ts a)) mTest)).toOuterMeasure {false}).toReal ≤ δ_t := by
          rw [PMF.toOuterMeasure_apply_singleton]
          exact hsp.2.1 h50
        exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)).trans hb1
      · by_cases h20 : ∃ j, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a)))
        · have hempty : (GP a)ᶜ = ∅ := by
            ext b
            simp only [Set.mem_compl_iff, GP, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_not]
            exact ⟨fun h ↦ absurd h h50, fun h ↦ absurd h20 h⟩
          simp [hempty, hδ_t.le]
        · have hsub : (GP a)ᶜ ⊆ ({true} : Set Bool) := by
            intro b hb
            cases b
            · exfalso; exact hb ⟨fun h ↦ absurd h h50, fun _ ↦ rfl⟩
            · rfl
          have hb2 : ((OracleComp.evalWith H
              (testRawCandidate (mkRawDesc (ts a)) mTest)).toOuterMeasure {true}).toReal ≤ δ_t := by
            rw [PMF.toOuterMeasure_apply_singleton]
            exact hsp.2.2 h20
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)).trans hb2
    have hu := toOuterMeasure_finMapM_compl_le H _ GP hδ_t.le hGP
    refine hu.trans ?_
    dsimp [δ_t]
    rw [le_div_iff₀ (by norm_num)]
    have hpos : 0 < (L_cand : ℝ) + 1 := by positivity
    rw [show (L_cand : ℝ) * (δ / (8 * ((L_cand : ℝ) + 1))) * 8 =
      ((L_cand : ℝ) / ((L_cand : ℝ) + 1)) * δ by field_simp]
    have hfrac : (L_cand : ℝ) / ((L_cand : ℝ) + 1) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    nlinarith
  -- Stage C: `pairFlags` deduplication accuracy
  let GoodPair (ts : Fin L_cand → RawCand ι k Q_B M_disc) (pf : Fin L_cand → Bool) :
      Set (Fin L_cand → Fin L_cand → Bool) :=
    {prf | ∀ a b : Fin L_cand, a.val < b.val → pf a = true → pf b = true →
      ∀ j₁ j₂ : ι,
        IsCloseToSignedDictator (1 / 20) j₁ (evalRawDesc f (mkRawDesc (ts a))) →
        IsCloseToSignedDictator (1 / 20) j₂ (evalRawDesc f (mkRawDesc (ts b))) →
        (prf a b = true ↔ j₁ = j₂)}
  have hStageC (ts : Fin L_cand → RawCand ι k Q_B M_disc) (pf : Fin L_cand → Bool)
      (hpf : pf ∈ GoodPass ts) :
      ((OracleComp.evalWith H (finMapM fun a : Fin L_cand ↦ finMapM fun b : Fin L_cand ↦
        if a.val < b.val then sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
        else pure false)).toOuterMeasure (GoodPair ts pf)ᶜ).toReal ≤ δ / 8 := by
    let GPairCell (a b : Fin L_cand) : Set Bool :=
      {bit | a.val < b.val → pf a = true → pf b = true →
        ∀ j₁ j₂ : ι,
          IsCloseToSignedDictator (1 / 20) j₁ (evalRawDesc f (mkRawDesc (ts a))) →
          IsCloseToSignedDictator (1 / 20) j₂ (evalRawDesc f (mkRawDesc (ts b))) →
          (bit = true ↔ j₁ = j₂)}
    have hcell (a b : Fin L_cand) :
        ((OracleComp.evalWith H
          (if a.val < b.val then sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
          else pure false)).toOuterMeasure (GPairCell a b)ᶜ).toReal ≤ δ_c := by
      by_cases hcond : a.val < b.val ∧ pf a = true ∧ pf b = true
      · obtain ⟨hab, hpfa, hpfb⟩ := hcond
        simp only [hab, ↓reduceIte]
        have hex_a : ∃ j₁, IsCloseToSignedDictator (1 / 20) j₁
            (evalRawDesc f (mkRawDesc (ts a))) := by
          by_contra hno
          have hf := (hpf a).2 hno
          simp [hpfa] at hf
        have hex_b : ∃ j₂, IsCloseToSignedDictator (1 / 20) j₂
            (evalRawDesc f (mkRawDesc (ts b))) := by
          by_contra hno
          have hf := (hpf b).2 hno
          simp [hpfb] at hf
        obtain ⟨j₁, hj₁⟩ := hex_a
        obtain ⟨j₂, hj₂⟩ := hex_b
        have hsp := sameCoordTest_spec f (mkRawDesc (ts a)) (mkRawDesc (ts b)) hj₁ hj₂ hδ_c
          hmCorr_ge
        by_cases heq : j₁ = j₂
        · have hsub : (GPairCell a b)ᶜ ⊆ ({false} : Set Bool) := by
            intro bit hbit
            cases bit
            · rfl
            · exfalso; apply hbit
              intro _ _ _ j₁' j₂' hj₁' hj₂'
              have e1 := isCloseToSignedDictator_unique
                (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj₁ hj₁'
              have e2 := isCloseToSignedDictator_unique
                (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj₂ hj₂'
              simp [← e1, ← e2, heq]
          have hb : ((OracleComp.evalWith H
              (sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr)).toOuterMeasure
                {false}).toReal ≤ δ_c := by
            rw [PMF.toOuterMeasure_apply_singleton]
            exact hsp.1 heq
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)).trans hb
        · have hsub : (GPairCell a b)ᶜ ⊆ ({true} : Set Bool) := by
            intro bit hbit
            cases bit
            · exfalso; apply hbit
              intro _ _ _ j₁' j₂' hj₁' hj₂'
              have e1 := isCloseToSignedDictator_unique
                (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj₁ hj₁'
              have e2 := isCloseToSignedDictator_unique
                (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj₂ hj₂'
              simp [← e1, ← e2, heq]
            · rfl
          have hb : ((OracleComp.evalWith H
              (sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr)).toOuterMeasure
                {true}).toReal ≤ δ_c := by
            rw [PMF.toOuterMeasure_apply_singleton]
            exact hsp.2 heq
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)).trans hb
      · have hempty : (GPairCell a b)ᶜ = ∅ := by
          ext bit
          simp only [Set.mem_compl_iff, GPairCell, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_not]
          intro hab hpfa hpfb
          exact absurd ⟨hab, hpfa, hpfb⟩ hcond
        simp [hempty, hδ_c.le]
    let GPairRow (a : Fin L_cand) : Set (Fin L_cand → Bool) :=
      {row | ∀ b : Fin L_cand, row b ∈ GPairCell a b}
    have hrow (a : Fin L_cand) :
        ((OracleComp.evalWith H (finMapM fun b : Fin L_cand ↦
          if a.val < b.val then sameCoordTest (mkRawDesc (ts a)) (mkRawDesc (ts b)) mCorr
          else pure false)).toOuterMeasure (GPairRow a)ᶜ).toReal ≤ (L_cand : ℝ) * δ_c :=
      toOuterMeasure_finMapM_compl_le H _ (GPairCell a) hδ_c.le (hcell a)
    have hall := toOuterMeasure_finMapM_compl_le H _ GPairRow (by positivity) hrow
    have hset_eq : {prf : Fin L_cand → Fin L_cand → Bool | ∀ a, prf a ∈ GPairRow a}ᶜ =
        (GoodPair ts pf)ᶜ := by
      ext prf; simp [GPairRow, GPairCell, GoodPair]
    rw [hset_eq] at hall
    refine hall.trans ?_
    dsimp [δ_c]
    have hpos : 0 < ((L_cand : ℝ) + 1) ^ 2 := by positivity
    rw [show (L_cand : ℝ) * ((L_cand : ℝ) * (δ / (8 * ((L_cand : ℝ) + 1) ^ 2))) =
      ((L_cand : ℝ) ^ 2 / ((L_cand : ℝ) + 1) ^ 2) * (δ / 8) by field_simp]
    have hfrac : (L_cand : ℝ) ^ 2 / ((L_cand : ℝ) + 1) ^ 2 ≤ 1 :=
      (div_le_one hpos).mpr (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    nlinarith
  -- Stage D: `ys` local-correction masks boost to `min (1 / 20) ν`-close to `+Dict_j`
  let GoodYs (ts : Fin L_cand → RawCand ι k Q_B M_disc) (pf : Fin L_cand → Bool) :
      Set (Fin L_cand → Fin R_ν → (ι → Bool)) :=
    {ys | ∀ a : Fin L_cand, pf a = true →
      ∀ j : ι, IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a))) →
        relDist (evalDesc f (withBoostMasks (mkRawDesc (ts a)) R_ν (ys a))) (dictator j) ≤
          min (1 / 20) ν}
  have hStageD (ts : Fin L_cand → RawCand ι k Q_B M_disc) (pf : Fin L_cand → Bool)
      (hpf : pf ∈ GoodPass ts) :
      ((OracleComp.evalWith H
        (finMapM fun _ : Fin L_cand ↦ sampleUniform (Fin R_ν → (ι → Bool)))).toOuterMeasure
        (GoodYs ts pf)ᶜ).toReal ≤ δ / 4 := by
    set δ_y := δ / (4 * ((L_cand : ℝ) + 1))
    have hδ_y : 0 ≤ δ_y := by positivity
    let GY (a : Fin L_cand) : Set (Fin R_ν → (ι → Bool)) :=
      {ya | pf a = true → ∀ j : ι,
        IsCloseToSignedDictator (1 / 20) j (evalRawDesc f (mkRawDesc (ts a))) →
        relDist (evalDesc f (withBoostMasks (mkRawDesc (ts a)) R_ν ya)) (dictator j) ≤
          min (1 / 20) ν}
    have hGY (a : Fin L_cand) :
        ((OracleComp.evalWith H (sampleUniform (Fin R_ν → (ι → Bool)))).toOuterMeasure
          (GY a)ᶜ).toReal ≤ δ_y := by
      dsimp only [H]
      rw [evalWith_sampleUniform]
      by_cases hpfa : pf a = true
      · have hex_a : ∃ j, IsCloseToSignedDictator (1 / 20) j
            (evalRawDesc f (mkRawDesc (ts a))) := by
          by_contra hno
          have hf := (hpf a).2 hno
          simp [hpfa] at hf
        obtain ⟨j, hj⟩ := hex_a
        have hR_pos : 1 ≤ R_ν := boostReps_pos _ _
        have hR_ne : R_ν ≠ 0 := by omega
        let dYa (ya : Fin R_ν → (ι → Bool)) : ℝ :=
          relDist (evalDesc f (withBoostMasks (mkRawDesc (ts a)) R_ν ya)) (dictator j)
        have hexp_dYa : (𝔼 ya, dYa ya) ≤
            min (1 / 40) (ν / 2) * (δ / (2 * ((L_cand : ℝ) + 1))) := by
          have hd_eq (ya : Fin R_ν → (ι → Bool)) :
              dYa ya = 𝔼 x : ι → Bool,
                if boolMajority (fun r ↦ localCorrectStep (evalRawDesc f (mkRawDesc (ts a)))
                  x (ya r)) ≠ dictator j x then 1 else 0 := by
            dsimp [dYa]
            rw [← toOuterMeasure_uniform_ne_eq_relDist,
              Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
              Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
            refine expect_congr rfl fun x _ ↦ ?_
            have hev_b : evalDesc f (withBoostMasks (mkRawDesc (ts a)) R_ν ya) x =
                boolMajority (fun r ↦ localCorrectStep (evalRawDesc f (mkRawDesc (ts a)))
                  x (ya r)) := by
              have hnb : (withBoostMasks (mkRawDesc (ts a)) R_ν ya).numBoost ≠ 0 := hR_ne
              rw [evalDesc_eq_of_numBoost_ne_zero f hnb x, evalRawDesc_withBoostMasks]
              rfl
            simp only [Set.mem_ofPred_eq, hev_b]
          simp_rw [hd_eq]
          rw [expect_comm]
          have hpt_x (x : ι → Bool) :
              (𝔼 ya : Fin R_ν → (ι → Bool),
                if boolMajority (fun r ↦ localCorrectStep (evalRawDesc f (mkRawDesc (ts a)))
                  x (ya r)) ≠ dictator j x then (1 : ℝ) else 0) ≤
                Real.exp (-2 * (R_ν : ℝ) * (3 / 10 : ℝ) ^ 2) := by
            have hite_eq :
                (fun ya : Fin R_ν → (ι → Bool) ↦
                  if boolMajority (fun r ↦ localCorrectStep (evalRawDesc f (mkRawDesc (ts a)))
                    x (ya r)) ≠ dictator j x then (1 : ℝ) else 0) =
                fun ya ↦
                  if ya ∈ {ya : Fin R_ν → (ι → Bool) |
                    boolMajority (fun r ↦ localCorrectStep (evalRawDesc f (mkRawDesc (ts a)))
                      x (ya r)) ≠ dictator j x} then (1 : ℝ) else 0 := rfl
            rw [hite_eq, ← Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul,
              ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
            exact uniform_boost_masks_err_le (by norm_num : (1 / 20 : ℝ) ≤ 1 / 10) hj R_ν hR_pos x
          calc (𝔼 x : ι → Bool, 𝔼 ya, _)
              ≤ 𝔼 _x : ι → Bool, Real.exp (-2 * (R_ν : ℝ) * (3 / 10 : ℝ) ^ 2) :=
                expect_le_expect fun x _ ↦ hpt_x x
            _ = Real.exp (-2 * (R_ν : ℝ) * (3 / 10 : ℝ) ^ 2) := expect_const univ_nonempty _
            _ ≤ min (1 / 40) (ν / 2) * (δ / (2 * ((L_cand : ℝ) + 1))) :=
                exp_boostReps_le (by norm_num) (by positivity)
        have hν'_pos : 0 < min (1 / 20) ν := lt_min (by norm_num) hν0
        have hmarkov := uniformOfFintype_prob_le_markov (Φ := dYa) (a := min (1 / 20) ν)
          (fun _ ↦ relDist_nonneg _ _) hν'_pos
        have hsub : (GY a)ᶜ ⊆ {ya | min (1 / 20) ν ≤ dYa ya} := by
          intro ya hya
          simp only [Set.mem_compl_iff, GY, Set.mem_ofPred_eq, not_forall] at hya
          obtain ⟨_, j', hj', hnot_le⟩ := hya
          have heq_j := isCloseToSignedDictator_unique (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj hj'
          subst heq_j
          exact le_of_not_ge hnot_le
        have hmin_half : min (1 / 40) (ν / 2) = (1 / 2) * min (1 / 20) ν := by
          rcases le_total (1 / 20 : ℝ) ν with hle | hle
          · rw [min_eq_left hle, min_eq_left (by linarith)]
            norm_num
          · rw [min_eq_right hle, min_eq_right (by linarith)]
            ring
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)).trans (hmarkov.trans ?_)
        calc (𝔼 ya, dYa ya) / min (1 / 20) ν
            ≤ (min (1 / 40) (ν / 2) * (δ / (2 * ((L_cand : ℝ) + 1)))) / min (1 / 20) ν :=
              div_le_div_of_nonneg_right hexp_dYa hν'_pos.le
          _ = δ_y := by
              rw [hmin_half]
              dsimp [δ_y]
              have hne : min (1 / 20) ν ≠ 0 := hν'_pos.ne'
              field_simp; ring
      · have hempty : (GY a)ᶜ = ∅ := by ext ya; simp [GY, hpfa]
        simp [hempty, hδ_y]
    have hu := toOuterMeasure_finMapM_compl_le H _ GY hδ_y hGY
    have hset_eq : {ys : Fin L_cand → Fin R_ν → (ι → Bool) | ∀ a, ys a ∈ GY a}ᶜ =
        (GoodYs ts pf)ᶜ := by
      ext ys; simp [GY, GoodYs]
    rw [hset_eq] at hu
    refine hu.trans ?_
    dsimp [δ_y]
    have hpos : 0 < (L_cand : ℝ) + 1 := by positivity
    rw [show (L_cand : ℝ) * (δ / (4 * ((L_cand : ℝ) + 1))) =
      ((L_cand : ℝ) / ((L_cand : ℝ) + 1)) * (δ / 4) by field_simp]
    have hfrac : (L_cand : ℝ) / ((L_cand : ℝ) + 1) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    nlinarith
  -- Combine Stages A, B, C, D and prove `ValidOracleDescs` on the joint good event!
  dsimp [getApproxOracles]
  simp only [evalQueryAlg_bind, evalQueryAlg_map]
  have hδ_split : δ / 4 + (δ / 8 + (δ / 8 + δ / 4)) ≤ δ := by linarith
  refine (toOuterMeasure_bind_le_add _ _ GoodTs _ hStageA (by positivity) fun ts hts ↦
    toOuterMeasure_bind_le_add _ _ (GoodPass ts) _ (hStageB ts) (by positivity) fun pf hpf ↦
    toOuterMeasure_bind_le_add _ _ (GoodPair ts pf) _ (hStageC ts pf hpf) (by positivity)
      fun prf hprf ↦ ?_).trans hδ_split
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (hStageD ts pf hpf)
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ys hys_bad hys ↦ hys_bad ?_)
  exact validOracleDescs_of_good f k ε ν δ rfl rfl rfl ts pf prf ys hts hpf hprf hys

/-! ### Combined Coordinate-Oracle Interface and Corollary 4.7 -/

/-- Combined oracle query type for downstream algorithms accessing both `f : (ι → Bool) → Bool`
(`Sum.inl y`) and `m` coordinate oracles (`Sum.inr (r, y)`). -/
public abbrev WithCoordQuery (ι : Type*) (m : ℕ) : Type _ :=
  (ι → Bool) ⊕ (Fin m × (ι → Bool))

/-- Oracle specification returning `Bool` for both direct `f` queries and coordinate queries. -/
public abbrev WithCoordSpec (ι : Type*) (m : ℕ) : WithCoordQuery ι m → Type :=
  fun _ ↦ Bool

/-- Adaptive randomized algorithm accessing `f` and `m` coordinate oracles. -/
public abbrev WithCoordAlg (ι : Type*) (m : ℕ) (α : Type) : Type _ :=
  ProbOracleComp (WithCoordSpec ι m) α

/-- Idealized handler answering `Sum.inl y` with `f y` and `Sum.inr (r, y)` with exact
`dictator (jFn r) y` (`main-no-comments.tex:627,635`). -/
@[expose] public noncomputable def exactCoordHandler {ι : Type*} {m : ℕ}
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    (q : WithCoordQuery ι m) → PMF (WithCoordSpec ι m q)
  | Sum.inl y => PMF.pure (f y)
  | Sum.inr (r, y) => PMF.pure (dictator (jFn r) y)

/-- Evaluate a `WithCoordAlg` program against exact coordinate dictators `jFn`. -/
@[expose] public noncomputable def evalWithCoord {ι : Type*} {m : ℕ} {α : Type}
    (A : WithCoordAlg ι m α) (f : (ι → Bool) → Bool) (jFn : Fin m → ι) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn)) A

/-- Direct query to `f` inside `WithCoordAlg`. -/
@[expose] public def queryFnCoord {ι : Type*} {m : ℕ} (y : ι → Bool) : WithCoordAlg ι m Bool :=
  ProbOracleComp.query (Sum.inl y)

/-- Query the `r`-th coordinate oracle at `y` inside `WithCoordAlg`. -/
@[expose] public def queryDictCoord {ι : Type*} {m : ℕ} (r : Fin m) (y : ι → Bool) :
    WithCoordAlg ι m Bool :=
  ProbOracleComp.query (Sum.inr (r, y))

@[simp]
theorem evalWithCoord_queryFnCoord {ι : Type*} {m : ℕ} (f : (ι → Bool) → Bool)
    (jFn : Fin m → ι) (y : ι → Bool) :
    evalWithCoord (queryFnCoord y) f jFn = PMF.pure (f y) := by
  simp [evalWithCoord, queryFnCoord, ProbOracleComp.query, OracleComp.sumHandler, exactCoordHandler]

@[simp]
theorem evalWithCoord_queryDictCoord {ι : Type*} {m : ℕ} (f : (ι → Bool) → Bool)
    (jFn : Fin m → ι) (r : Fin m) (y : ι → Bool) :
    evalWithCoord (queryDictCoord r y) f jFn = PMF.pure (dictator (jFn r) y) := by
  simp [evalWithCoord, queryDictCoord, ProbOracleComp.query, OracleComp.sumHandler,
    exactCoordHandler]

theorem evalWithCoord_pure {ι : Type*} {m : ℕ} {α : Type} (a : α)
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (pure a) f jFn = PMF.pure a :=
  OracleComp.evalWith_pure _ a

theorem evalWithCoord_bind {ι : Type*} {m : ℕ} {α β : Type}
    (P : WithCoordAlg ι m α) (Q : α → WithCoordAlg ι m β)
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (P >>= Q) f jFn =
      (evalWithCoord P f jFn).bind fun a ↦ evalWithCoord (Q a) f jFn :=
  OracleComp.evalWith_bind _ P Q

theorem evalWithCoord_map {ι : Type*} {m : ℕ} {α β : Type}
    (g : α → β) (P : WithCoordAlg ι m α)
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (g <$> P) f jFn = (evalWithCoord P f jFn).map g :=
  OracleComp.evalWith_map _ g P

theorem evalWithCoord_sampleUniform {ι : Type*} {m : ℕ} (α : Type) [Fintype α] [Nonempty α]
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (sampleUniform α) f jFn = PMF.uniformOfFintype α :=
  evalWith_sampleUniform _ α

theorem evalWithCoord_replicateFin {ι : Type*} {m : ℕ} {α : Type} [Finite α]
    (R : ℕ) (P : WithCoordAlg ι m α) (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (replicateFin R P) f jFn =
      Cslib.Probability.PMF.pi fun _ : Fin R ↦ evalWithCoord P f jFn :=
  evalWith_replicateFin _ R P

theorem evalWithCoord_finMapM {ι : Type*} {m n : ℕ} {α : Type} [Finite α]
    (Ps : Fin n → WithCoordAlg ι m α) (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    evalWithCoord (finMapM Ps) f jFn =
      Cslib.Probability.PMF.pi fun j : Fin n ↦ evalWithCoord (Ps j) f jFn :=
  evalWith_finMapM _ Ps

theorem isQueryBounded_queryFnCoord {ι : Type*} {m : ℕ} (y : ι → Bool) :
    ProbOracleComp.IsQueryBounded (queryFnCoord (m := m) y) 1 :=
  ProbOracleComp.IsQueryBounded.query (Sum.inl y)

theorem isQueryBounded_queryDictCoord {ι : Type*} {m : ℕ} (r : Fin m) (y : ι → Bool) :
    ProbOracleComp.IsQueryBounded (queryDictCoord r y) 1 :=
  ProbOracleComp.IsQueryBounded.query (Sum.inr (r, y))

/-- Translate any `WithCoordAlg` program `A` into a pure black-box `QueryAlg ι α` by answering
each coordinate-oracle query `(r, y)` via `R`-repeated `LocalCorrect` on `runRawDesc (descs r)`. -/
@[expose] public noncomputable def simulateExactOracles {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {α : Type} (descs : Fin m → OracleDesc ι) (R : ℕ)
    (A : WithCoordAlg ι m α) : QueryAlg ι α :=
  substSubOracle
    (fun
      | Sum.inl y => queryFn y
      | Sum.inr (r, y) => substSubOracle (runRawDesc (descs r)) (localCorrectBoost R y))
    A

/-- Standalone query bound for `simulateExactOracles` (without needing an inhabited `jFn`). -/
public theorem isQueryBounded_simulateExactOracles {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {α : Type} {descs : Fin m → OracleDesc ι} {M : ℕ} (hM : 1 ≤ M)
    (hPairs : ∀ r, (descs r).numPairs ≤ M) {R : ℕ} (hR : 1 ≤ R)
    {A : WithCoordAlg ι m α} {q : ℕ} (hAq : ProbOracleComp.IsQueryBounded A q) :
    ProbOracleComp.IsQueryBounded (simulateExactOracles descs R A) (q * (4 * M * R)) := by
  let impl : WithCoordQuery ι m → QueryAlg ι Bool := fun
    | Sum.inl y => queryFn y
    | Sum.inr (r, y) => substSubOracle (runRawDesc (descs r)) (localCorrectBoost R y)
  have himpl_q (w : WithCoordQuery ι m) :
      ProbOracleComp.IsQueryBounded (impl w) (4 * M * R) := by
    cases w with
    | inl y => exact (isQueryBounded_queryFn y).mono (by nlinarith)
    | inr ry =>
      have hsub_q := isQueryBounded_substSubOracle (isQueryBounded_localCorrectBoost R ry.2)
        fun x ↦ (runRawDesc_spec (fun _ ↦ false) (descs ry.1) x).1
      exact hsub_q.mono (by have hp := hPairs ry.1; nlinarith)
  exact isQueryBounded_substSubOracle hAq himpl_q

/-- Exact-oracle simulation theorem (`corollary:approximate-to-exact-oracles` Bullet 4,
`main-no-comments.tex:627-634`): any `q`-query `WithCoordAlg` program `A` simulated with
repetition count `R ≥ 1` on `0.1`-close raw descriptors `descs` (`numPairs ≤ M`, `1 ≤ M`) uses at
most `q * (4 * M * R)` black-box queries to `f` and incurs total-variation drift at most
`q * exp(-2 * R * 0.09)`. -/
public theorem simulateExactOracles_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {α : Type} (f : (ι → Bool) → Bool)
    {descs : Fin m → OracleDesc ι} {jFn : Fin m → ι} {M : ℕ} (hM : 1 ≤ M)
    (hPairs : ∀ r, (descs r).numPairs ≤ M)
    (hClose : ∀ r, IsCloseToSignedDictator (1 / 10) (jFn r) (evalRawDesc f (descs r)))
    {R : ℕ} (hR : 1 ≤ R)
    {A : WithCoordAlg ι m α} {q : ℕ} (hAq : ProbOracleComp.IsQueryBounded A q)
    (E : Set α) :
    ProbOracleComp.IsQueryBounded (simulateExactOracles descs R A) (q * (4 * M * R)) ∧
      |((evalQueryAlg (simulateExactOracles descs R A) f).toOuterMeasure E).toReal -
        ((evalWithCoord A f jFn).toOuterMeasure E).toReal| ≤
        (q : ℝ) * Real.exp (-2 * (R : ℝ) * (3 / 10 : ℝ) ^ 2) := by
  refine ⟨isQueryBounded_simulateExactOracles hM hPairs hR hAq, ?_⟩
  let impl : WithCoordQuery ι m → QueryAlg ι Bool := fun
    | Sum.inl y => queryFn y
    | Sum.inr (r, y) => substSubOracle (runRawDesc (descs r)) (localCorrectBoost R y)
  let ideal : WithCoordQuery ι m → Bool := fun
    | Sum.inl y => f y
    | Sum.inr (r, y) => dictator (jFn r) y
  have hideal_eq : (fun w ↦ PMF.pure (ideal w)) = exactCoordHandler f jFn := by
    ext w b; cases w <;> rfl
  have herr (w : WithCoordQuery ι m) :
      1 - (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f))
        (impl w) (ideal w)).toReal ≤ Real.exp (-2 * (R : ℝ) * (3 / 10 : ℝ) ^ 2) := by
    cases w with
    | inl y =>
      have hev : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f))
          (impl (Sum.inl y)) = PMF.pure (f y) := evalQueryAlg_queryFn f y
      rw [hev]
      simp only [ideal, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, sub_self]
      positivity
    | inr ry =>
      obtain ⟨r, y⟩ := ry
      have hsub_ev : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f))
          (impl (Sum.inr (r, y))) =
          evalQueryAlg (localCorrectBoost R y) (evalRawDesc f (descs r)) := by
        dsimp [impl]
        rw [evalWith_substSubOracle]
        change OracleComp.evalWith _ (localCorrectBoost R y) =
          OracleComp.evalWith _ (localCorrectBoost R y)
        congr 2
        ext x b
        have hrw : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f))
            (runRawDesc (descs r) x) = PMF.pure (evalRawDesc f (descs r) x) :=
          (runRawDesc_spec f (descs r) x).2
        rw [hrw]; rfl
      rw [hsub_ev]
      set pB := evalQueryAlg (localCorrectBoost R y) (evalRawDesc f (descs r))
      have htot := Cslib.Probability.PMF.sum_toReal pB
      rw [Fintype.sum_bool] at htot
      have h1_sub : 1 - (pB (dictator (jFn r) y)).toReal = (pB (!(dictator (jFn r) y))).toReal := by
        cases dictator (jFn r) y <;> simp at htot ⊢ <;> linarith
      dsimp [ideal]
      rw [h1_sub]
      exact (corollary_localcorrect le_rfl (hClose r) R hR y).2
  have htv := evalWith_substSubOracle_tv_le hAq ideal impl (fnOracle f)
    (by positivity) herr E
  rw [hideal_eq] at htv
  exact htv

/-- Corollary 4.7 (`corollary:approximate-to-exact-oracles`, `main-no-comments.tex:621-634`):
combining Corollary 4.3 (`ν = 0.1`), Claim 4.6 (`distToClass_juntasOn_sub_le`), and Corollary 4.5
(`simulateExactOracles_spec`), `getApproxOracles k ε (1 / 10) δ` uses `getOraclesQueryBound k ε δ`
(`≤ poly(k, 1/ε, log(1/δ))`) queries and with probability at least `1 - δ` produces a coordinate
set `S` (`#S ≤ rawCandCount k ε δ`) and descriptors `descs` satisfying all four properties of
Corollary 4.7. -/
public theorem corollary_approximate_to_exact_oracles {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ProbOracleComp.IsQueryBounded (getApproxOracles (ι := ι) k ε (1 / 10) δ)
        (getOraclesQueryBound k ε δ) ∧
      ((evalQueryAlg (getApproxOracles k ε (1 / 10) δ) f).toOuterMeasure
        {descs | ¬(descs.length ≤ rawCandCount k ε δ ∧
          ∃ (S : Finset ι) (jFn : Fin descs.length → ι),
            Function.Injective jFn ∧
            univ.image jFn = S ∧
            #S ≤ rawCandCount k ε δ ∧
            (∀ i : ι, ε ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f) → i ∈ S) ∧
            |distToClass f (juntasOn S k) - distToClass f (juntas ι k)| ≤ ε ∧
            (∀ r : Fin descs.length,
              IsClose (1 / 10) (evalDesc f (descs.get r)) (dictator (jFn r))) ∧
            (∀ {α : Type} (A : WithCoordAlg ι descs.length α) (q : ℕ) (δ_sim : ℝ),
              ProbOracleComp.IsQueryBounded A q → 0 < δ_sim →
              let R := boostReps (3 / 10) (δ_sim / max 1 (q : ℝ))
              ProbOracleComp.IsQueryBounded (simulateExactOracles descs.get R A)
                  (q * (4 * rawDiscPairs k ε * R)) ∧
                ∀ E : Set α,
                  |((evalQueryAlg (simulateExactOracles descs.get R A) f).toOuterMeasure E).toReal -
                    ((evalWithCoord A f jFn).toOuterMeasure E).toReal| ≤ δ_sim))}).toReal ≤ δ := by
  obtain ⟨hq, hprob⟩ := corollary_get_oracles hk f hε0 (by norm_num : (0 : ℝ) < 1 / 10) hδ0
  refine ⟨hq, le_trans ?_ hprob⟩
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun descs hnot hval ↦ hnot ?_)
  obtain ⟨hlen, S, jFn, hinj, himg, hcov, hr_props, _⟩ := hval
  have hcardS : #S ≤ rawCandCount k ε δ := by
    rw [← himg, card_image_of_injective univ hinj, card_univ, Fintype.card_fin]
    exact hlen
  refine ⟨hlen, S, jFn, hinj, himg, hcardS, hcov,
    distToClass_juntasOn_sub_le hk f hε0.le hcov,
    fun r ↦ (hr_props r).2.2.trans (by norm_num), ?_⟩
  intro α A q δ_sim hAq hδ_sim R
  have hM1 : 1 ≤ rawDiscPairs k ε := le_max_left 1 _
  have hR1 : 1 ≤ R := boostReps_pos _ _
  have hsim := fun E ↦ simulateExactOracles_spec (jFn := jFn) f hM1
    (fun r ↦ ((hr_props r).1).le)
    (fun r ↦ ((hr_props r).2.1).mono (by norm_num))
    hR1 hAq E
  refine ⟨(hsim ∅).1, fun E ↦ (hsim E).2.trans ?_⟩
  have hexp := exp_boostReps_le (by norm_num : (0 : ℝ) < 3 / 10)
    (by positivity : 0 < δ_sim / max 1 (q : ℝ))
  calc (q : ℝ) * Real.exp (-2 * (R : ℝ) * (3 / 10 : ℝ) ^ 2)
      ≤ (q : ℝ) * (δ_sim / max 1 (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ max 1 (q : ℝ) * (δ_sim / max 1 (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 (q : ℝ)) (by positivity)
    _ = δ_sim := mul_div_cancel₀ δ_sim (by positivity)

end GetOraclesAndSimulation

end Papers.arxiv_2106_00287
