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

public import Papers.arxiv_2106_00287.PhaseTwoMass

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum $k$-Subset Fourier Mass Approximation (Theorem 5.8 & Appendix A)

Formalizes **Theorem 5.8** (`theorem_main_result_mass`, `main-no-comments.tex:1399-1404`) and its
complete Appendix A proof (`main-no-comments.tex:1520-1545`) of Iyer, Tal, and Whitmeyer
(`arXiv:2106.00287`) under standard Lean axioms:

* `maxSubsetFourierMass`: $\max_{|U| \le k} \sum_{S \subseteq U} \hat{f}(S)^2$, together with the
  exact post-restriction Parseval identity `subsetFourierMass_eq_expect_restrictOn`
  (`main-no-comments.tex:1536-1539`).
* `algPhaseTwoMass` & `lemma_phase_two_mass_correctness`: noise-free Phase-Two mass estimator at
  truncation level $\kappa = \max(1, \lceil \sqrt{k} \rceil)$ using `algLowDegRound`.
* `algSubexpMaxMass`, `subexpMaxMassQueryBound_le_exp`, & **`theorem_main_result_mass`**:
  estimates `maxSubsetFourierMass (toRealSign f) k` within `± ε` with probability `≥ 2 / 3` using
  $2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$ adaptive black-box queries.
* `subexp_max_mass_nonvacuous`: non-degenerate non-vacuity witness on `Fin 4 → Bool`.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section MaxSubsetFourierMass

/-! ### Theorem 5.8 (`algSubexpMaxMass`, `theorem_main_result_mass`) -/

/-- Worst-case `WithCoordAlg` query budget inside `algSubexpMaxMass`. -/
@[expose] public noncomputable def subexpMassCoordQueryBound (m k : ℕ) (ε : ℝ) : ℕ :=
  let ε_eff := min 1 ε
  let ε_m := Real.sqrt (ε_eff / 6)
  let ε_p2 := ε_eff / 3
  let δ₁ : ℝ := 1 / 20
  let k'_max := pruneRoundCount k (min 2 ε_m) δ₁
  let κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
  let ℓ_max := (branchFactor ε_m + 1) ^ branchDepth k κ₂ δ₁
  let δ_p2 := δ₁ / (ℓ_max : ℝ)
  k'_max * pruneRoundQueryBound m k ε_m δ₁ +
    max (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1)
      ((Icc 1 k'_max).sup fun m' ↦
        phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ + ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2)

/-- Worst-case black-box query budget of `algSubexpMaxMass`
($2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$, independent of `Fintype.card ι`). -/
@[expose] public noncomputable def subexpMaxMassQueryBound (k : ℕ) (ε : ℝ) : ℕ :=
  if k = 0 then
    fourierSampleCount (min 1 (ε / 2)) (1 / 3)
  else
    let ε_eff := min 1 ε
    let ε_m := Real.sqrt (ε_eff / 6)
    let ε_p2 := ε_eff / 3
    let δ₁ : ℝ := 1 / 20
    let m_max := rawCandCount k ε_m δ₁
    let M_pairs := rawDiscPairs k ε_m
    let q_sim_max := max (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
      ((Icc 1 m_max).sup fun m ↦
        let q_c := subexpMassCoordQueryBound m k ε
        q_c * (4 * M_pairs * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))))
    getOraclesQueryBound k ε_m δ₁ + q_sim_max

/-- Sub-exponential maximum $k$-subset Fourier mass approximation algorithm
(`theorem:main-result-mass`, `main-no-comments.tex:1399-1404,1520-1545`). -/
public noncomputable def algSubexpMaxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ε : ℝ) : QueryAlg ι ℝ :=
  if _hk0 : k = 0 then
    (fun r ↦ (clampUnit r) ^ 2) <$>
      estimateFourierBool ∅ (fourierSampleCount (min 1 (ε / 2)) (1 / 3))
  else
    let ε_eff := min 1 ε
    let ε_m := Real.sqrt (ε_eff / 6)
    let ε_p2 := ε_eff / 3
    let δ₁ : ℝ := 1 / 20
    let m_max := rawCandCount k ε_m δ₁
    let M_pairs := rawDiscPairs k ε_m
    let k'_max := pruneRoundCount k (min 2 ε_m) δ₁
    let κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    let ℓ_max := (branchFactor ε_m + 1) ^ branchDepth k κ₂ δ₁
    let δ_p2 := δ₁ / (ℓ_max : ℝ)
    getApproxOracles k ε_m (1 / 10) δ₁ >>= fun descs ↦
      if _hempty : descs.length = 0 then
        (fun r ↦ (clampUnit r) ^ 2) <$>
          estimateFourierBool ∅ (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
      else if _hok : descs.length ≤ m_max ∧
          ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
        let P_coord : WithCoordAlg ι descs.length ℝ :=
          algReduceOracles descs.length k ε_m δ₁ >>= fun chosen ↦
            if _hc0 : #chosen = 0 then
              let U0 : (Fin 0 → Bool) → WithCoordAlg ι descs.length Bool :=
                fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
              (fun est ↦ (clampUnit est) ^ 2) <$>
                estimateFourierBounded U0 ∅ (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
            else if _hc : #chosen ≤ k'_max then
              reindexCoordAlg (chosen.orderEmbOfFin rfl)
                (algPhaseOneBranch #chosen k κ₂ ε_m δ₁ >>= fun L ↦
                  if _hL : #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
                    (fun xs ↦ max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) <$>
                      listMapM (fun B_idx ↦ algPhaseTwoMass #chosen k B_idx ε_p2 δ_p2) L.toList
                  else
                    pure 0)
            else
              pure 0
        let q_c := subexpMassCoordQueryBound descs.length k ε
        let R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
        simulateExactOracles descs.get R_sim P_coord
      else
        pure 0

/-- Uniform $2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$ upper bound on
`subexpMaxMassQueryBound k ε` for all `k : ℕ` and `0 < ε` (`main-no-comments.tex:1401-1402`). -/
public theorem subexpMaxMassQueryBound_le_exp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      (subexpMaxMassQueryBound k ε : ℝ) ≤
        Real.exp (C * (Real.sqrt (k : ℝ) + 1) *
          Real.log ((k : ℝ) + 2 / min 1 ε + 10)) := by
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := getOracles_params_poly_bound
  have hC₀R : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀_pos
  refine ⟨10 ^ 10 * ((C₀ : ℝ) + 1), by linarith only [hC₀R], fun k {ε} hε ↦ ?_⟩
  set C_big : ℝ := 10 ^ 10 * ((C₀ : ℝ) + 1)
  set ε_eff := min 1 ε
  have hε_eff0 : 0 < ε_eff := lt_min zero_lt_one hε
  have hε_eff1 : ε_eff ≤ 1 := min_le_left 1 ε
  set L₀ := Real.log ((k : ℝ) + 2 / ε_eff + 10)
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL₀_ge2 : 2 ≤ L₀ := by
    dsimp [L₀]; rw [Real.le_log_iff_exp_le (by positivity)]
    have h : Real.exp 1 ≤ 3 := exp_one_le_three
    have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
  have hexpL₀ : Real.exp L₀ = (k : ℝ) + 2 / ε_eff + 10 := Real.exp_log (by positivity)
  have hpow2_L₀ (c : ℕ) : (2 : ℝ) ^ c ≤ Real.exp ((c : ℝ) * L₀) := by
    calc (2 : ℝ) ^ c ≤ (Real.exp 1) ^ c := pow_le_pow_left₀ (by norm_num) h2_le_exp1 c
      _ = Real.exp c := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp ((c : ℝ) * L₀) :=
          Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg c) (by linarith))
  by_cases hk0 : k = 0
  · subst hk0
    simp only [subexpMaxMassQueryBound, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero, zero_add,
      mul_one]
    have hmin_eq : min 1 (ε / 2) ≥ ε_eff / 2 := by
      dsimp [ε_eff]
      exact le_min (by linarith [min_le_left 1 ε]) (by linarith [min_le_right 1 ε])
    have h1_min : 1 / min 1 (ε / 2) ≤ 2 * (1 / ε_eff) := by
      rw [show 2 * (1 / ε_eff) = 1 / (ε_eff / 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) hmin_eq
    have hlog6_nn : 0 ≤ Real.log (2 / (1 / 3 : ℝ)) := Real.log_nonneg (by norm_num)
    have hlog6 : Real.log (2 / (1 / 3 : ℝ)) ≤ 3 := by
      rw [show (2 : ℝ) / (1 / 3) = 6 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
      exact (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num))
    have he2 : (1 / min 1 (ε / 2)) ^ 2 ≤ 4 * Real.exp (2 * L₀) := by
      calc (1 / min 1 (ε / 2)) ^ 2 ≤ (2 * (1 / ε_eff)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1_min 2
        _ = 4 * (1 / ε_eff) ^ 2 := by ring
        _ ≤ 4 * Real.exp (2 * L₀) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have h1 : 1 / ε_eff ≤ Real.exp L₀ := by
              have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
              rw [hexpL₀]; linarith
            exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
              (by rw [← Real.exp_nat_mul]; ring_nf)
    have h32 : (32 : ℝ) ≤ Real.exp (5 * L₀) := (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (hpow2_L₀ 5)
    have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L₀) := Real.one_le_exp (by positivity)
    have hfsc :=
      fourierSampleCount_cast_le_add_one (ε := min 1 (ε / 2)) (δ := 1 / 3) (by positivity)
    rw [one_div_pow] at he2
    have hdiv : 2 * Real.log (2 / (1 / 3 : ℝ)) / (min 1 (ε / 2)) ^ 2 + 1 ≤
      32 * Real.exp (2 * L₀) := by
      rw [div_eq_mul_one_div]
      have hm := mul_le_mul_of_nonneg_right
        (by linarith only [hlog6] : 2 * Real.log (2 / (1 / 3 : ℝ)) ≤ 6)
        (by positivity : 0 ≤ 1 / (min 1 (ε / 2)) ^ 2)
      linarith only [hm, he2, h1_2]
    calc (fourierSampleCount (min 1 (ε / 2)) (1 / 3) : ℝ)
        ≤ 32 * Real.exp (2 * L₀) := by linarith only [hfsc, hdiv]
      _ ≤ Real.exp (5 * L₀) * Real.exp (2 * L₀) := mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = Real.exp (7 * L₀) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C_big * L₀) :=
          Real.exp_le_exp.mpr (by dsimp [C_big]; nlinarith only [hC₀R, hL₀_ge2])
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    simp only [subexpMaxMassQueryBound, hk0, ↓reduceIte]
    set ε_m := Real.sqrt (ε_eff / 6)
    have hεm_pos : 0 < ε_m := Real.sqrt_pos.mpr (by positivity)
    have hεm_le1 : ε_m ≤ 1 := by
      dsimp [ε_m]
      exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    have hεm_sq : ε_m ^ 2 = ε_eff / 6 := Real.sq_sqrt (by positivity)
    have hinv_εm : 1 / ε_m ≤ 3 * (2 / ε_eff) := by
      have hsq : (1 / ε_m) ^ 2 ≤ (3 * (2 / ε_eff)) ^ 2 := by
        rw [one_div_pow, hεm_sq, show 1 / (ε_eff / 6) = 3 * (2 / ε_eff) by ring]
        have h6 : (1 : ℝ) ≤ 3 * (2 / ε_eff) := by
          rw [show 3 * (2 / ε_eff) = 6 / ε_eff by ring]
          exact (one_le_div hε_eff0).mpr (by linarith only [hε_eff1])
        nlinarith only [h6]
      have ha : 0 ≤ 1 / ε_m := by positivity
      have hb : 0 ≤ 3 * (2 / ε_eff) := by positivity
      nlinarith only [hsq, sq_nonneg (3 * (2 / ε_eff) - 1 / ε_m), ha, hb]
    set ε_p2 := ε_eff / 3
    have hεp2_pos : 0 < ε_p2 := by positivity
    have hεp2_le1 : ε_p2 ≤ 1 := by dsimp [ε_p2]; linarith
    set δ₁ : ℝ := 1 / 20
    obtain ⟨hM_ub, hm_ub, hget_ub⟩ := hpoly k ε_m δ₁ hk1 hεm_pos hεm_le1 (by norm_num) (by norm_num)
    set P := k + Nat.ceil (1 / ε_m) + Nat.ceil (Real.log (1 / δ₁)) + 2
    have hPR : (P : ℝ) ≤ Real.exp (4 * L₀) := by
      have hlog20 : Real.log (1 / δ₁) ≤ 5 := by
        rw [show 1 / δ₁ = 20 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have hc_log : (Nat.ceil (Real.log (1 / δ₁)) : ℝ) ≤ 6 := by
        linarith [(Nat.ceil_lt_add_one (a := Real.log (1 / δ₁))
          (Real.log_nonneg (by dsimp [δ₁]; norm_num))).le]
      have hc_ε : (Nat.ceil (1 / ε_m) : ℝ) ≤ 3 * (2 / ε_eff) + 1 := by
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε_m)).le]
      have h3 : (3 : ℝ) ≤ Real.exp (3 * L₀) := (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
        ((hpow2_L₀ 2).trans (Real.exp_le_exp.mpr (by push_cast; linarith only [hL₀_ge2])))
      dsimp [P]; push_cast
      have hsum : (k : ℝ) + (Nat.ceil (1 / ε_m) : ℝ) +
          (Nat.ceil (Real.log (1 / δ₁)) : ℝ) + 2 ≤ 3 * Real.exp L₀ := by
        rw [hexpL₀]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact hsum.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf))
    have hC₀_exp : (C₀ : ℝ) ≤ Real.exp ((C₀ : ℝ) * L₀) := by
      have : (C₀ : ℝ) ≤ (C₀ : ℝ) * L₀ := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [Real.add_one_le_exp ((C₀ : ℝ) * L₀)]
    set K_c : ℝ := (C₀ : ℝ) + 120
    have hK_pos : 121 ≤ K_c := by dsimp [K_c]; linarith
    have hM_exp : (rawDiscPairs k ε_m : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (rawDiscPairs k ε_m : ℝ) ≤ (C₀ : ℝ) * (P : ℝ) ^ 4 := by exact_mod_cast hM_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 4 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 4)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 16) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    have hm_max_exp : (rawCandCount k ε_m δ₁ : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (rawCandCount k ε_m δ₁ : ℝ) ≤ (C₀ : ℝ) * (P : ℝ) ^ 10 := by exact_mod_cast hm_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 10 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 10)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 40) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    have hget_exp : (getOraclesQueryBound k ε_m δ₁ : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (getOraclesQueryBound k ε_m δ₁ : ℝ)
          ≤ (C₀ : ℝ) * (P : ℝ) ^ 26 := by exact_mod_cast hget_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 26 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 26)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 104) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    set S_fac := Real.sqrt (k : ℝ) + 1
    have hS_ge1 : 1 ≤ S_fac := by dsimp [S_fac]; linarith [Real.sqrt_nonneg (k : ℝ)]
    set κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    set ℓ_max := (branchFactor ε_m + 1) ^ branchDepth k κ₂ δ₁
    have hℓ_pos : 1 ≤ ℓ_max := Nat.one_le_pow _ _ (by positivity)
    have hℓ_exp : (ℓ_max : ℝ) ≤ Real.exp (400 * S_fac * L₀) := by
      have hbr := branchCount_le_exp k κ₂ hεm_pos hεm_le1
      dsimp only at hbr
      have hdiv_κ : ((k / κ₂ : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
        have hκ_ge : Real.sqrt (k : ℝ) ≤ κ₂ :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h1 : ((k / κ₂ : ℕ) : ℝ) ≤ (k : ℝ) / (κ₂ : ℝ) := by
          rw [le_div_iff₀ (by dsimp [κ₂]; positivity)]
          exact_mod_cast Nat.div_mul_le_self k κ₂
        have h2 : (k : ℝ) / (κ₂ : ℝ) ≤ (k : ℝ) / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hκ_ge
        exact h1.trans (h2.trans_eq Real.div_sqrt)
      have hL_εm : Real.log ((k : ℝ) + 2 / ε_m + 10) ≤ 2 * L₀ := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h6 : (6 : ℝ) ≤ Real.exp L₀ := by
          rw [hexpL₀]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
            show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
        have : (k : ℝ) + 2 / ε_m + 10 ≤ 6 * Real.exp L₀ := by
          have : 2 / ε_m ≤ 6 * (2 / ε_eff) := by rw [div_eq_mul_one_div]; linarith only [hinv_εm]
          rw [hexpL₀]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), this]
        exact this.trans ((mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf))
      have hL_nn : 0 ≤ Real.log ((k : ℝ) + 2 / ε_m + 10) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          show (0 : ℝ) ≤ 2 / ε_m by positivity])
      exact hbr.trans (Real.exp_le_exp.mpr
        (by dsimp [S_fac]; nlinarith only [hdiv_κ, hL_εm, hL_nn, hL₀_ge2,
          Real.sqrt_nonneg (k : ℝ)]))
    have hKS : 121 ≤ K_c * S_fac := by nlinarith only [hK_pos, hS_ge1]
    set E_coord : ℝ := 2 * 10 ^ 6 * K_c * S_fac * L₀
    have hEc_ge2 : 2 ≤ E_coord := by
      have : 2 ≤ 2 * 10 ^ 6 * (K_c * S_fac) * L₀ := by nlinarith only [hKS, hL₀_ge2]
      dsimp [E_coord]; linarith only [this]
    have hlog40_nn : 0 ≤ Real.log (2 / δ₁) := Real.log_nonneg (by dsimp [δ₁]; norm_num)
    have hfsc_p2 : ((fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1 : ℕ) : ℝ) ≤
      Real.exp (20 * L₀) := by
      have hmin_eq : min 1 (ε_p2 / 2) = ε_eff / 6 := by
        rw [show ε_p2 / 2 = ε_eff / 6 by dsimp [ε_p2]; ring]
        exact min_eq_right (by linarith only [hε_eff1])
      rw [hmin_eq]
      have hlog40 : Real.log (2 / δ₁) ≤ 6 := by
        rw [show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have he2 : 1 / (ε_eff / 6) ^ 2 ≤ 36 * Real.exp (2 * L₀) := by
        rw [show 1 / (ε_eff / 6) ^ 2 = 36 * (1 / ε_eff) ^ 2 by rw [one_div_pow]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 : 1 / ε_eff ≤ Real.exp L₀ := by
          have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
          rw [hexpL₀]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
          (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
      have h512 : (512 : ℝ) ≤ Real.exp (9 * L₀) :=
        (by norm_num : (512 : ℝ) ≤ 2 ^ 9).trans ((hpow2_L₀ 9).trans_eq (by push_cast; rfl))
      have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L₀) := Real.one_le_exp (by positivity)
      have hfsc := fourierSampleCount_cast_le_add_one (ε := ε_eff / 6) (δ := δ₁) (by positivity)
      push_cast
      have hub : (fourierSampleCount (ε_eff / 6) δ₁ : ℝ) + 1 ≤
          512 * Real.exp (2 * L₀) := by
        rw [div_eq_mul_one_div (2 * Real.log (2 / δ₁))] at hfsc
        have hm := mul_le_mul_of_nonneg_right hlog40 (by positivity : 0 ≤ 1 / (ε_eff / 6) ^ 2)
        linarith only [hfsc, hm, he2, h1_2]
      calc _ ≤ 512 * Real.exp (2 * L₀) := hub
        _ ≤ Real.exp (9 * L₀) * Real.exp (2 * L₀) := mul_le_mul_of_nonneg_right h512 (by positivity)
        _ = Real.exp (11 * L₀) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (20 * L₀) := Real.exp_le_exp.mpr (by linarith)
    set k'_max := pruneRoundCount k (min 2 ε_m) δ₁
    have hk'_exp : (k'_max : ℝ) ≤ Real.exp (20 * L₀) := by
      have hmin_εm : min 2 ε_m = ε_m := min_eq_right (by linarith)
      have hlog40 : Real.log (2 / δ₁) ≤ 6 := by
        rw [show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have hke : ((k : ℝ) + 6) * (1 / ε_eff) ≤ Real.exp (2 * L₀) := by
        have h1 : (k : ℝ) + 6 ≤ Real.exp L₀ := by
          rw [hexpL₀]; linarith [show 0 ≤ 2 / ε_eff by positivity]
        have h2 : 1 / ε_eff ≤ Real.exp L₀ := by
          have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
          rw [hexpL₀]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      have h512 : (512 : ℝ) ≤ Real.exp (9 * L₀) :=
        (by norm_num : (512 : ℝ) ≤ 2 ^ 9).trans ((hpow2_L₀ 9).trans_eq (by push_cast; rfl))
      have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L₀) := Real.one_le_exp (by positivity)
      have hlog_nn : 0 ≤ Real.log (2 / δ₁) := Real.log_nonneg (by dsimp [δ₁]; norm_num)
      have hpr : (k'_max : ℝ) ≤
          max 0 (60 * ((k : ℝ) + Real.log (2 / δ₁)) / (min 2 ε_m) ^ 2) + 2 :=
        pruneRoundCount_cast_le_max_add_two k (min 2 ε_m) δ₁
      rw [hmin_εm, hεm_sq, max_eq_right (by positivity)] at hpr
      have hdiv : 60 * ((k : ℝ) + Real.log (2 / δ₁)) / (ε_eff / 6) =
          360 * (((k : ℝ) + Real.log (2 / δ₁)) * (1 / ε_eff)) := by ring
      rw [hdiv] at hpr
      have hub : (k'_max : ℝ) ≤ 512 * Real.exp (2 * L₀) := by
        have hm1 : ((k : ℝ) + Real.log (2 / δ₁)) * (1 / ε_eff) ≤ Real.exp (2 * L₀) :=
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hke
        linarith
      calc (k'_max : ℝ) ≤ 512 * Real.exp (2 * L₀) := hub
        _ ≤ Real.exp (9 * L₀) * Real.exp (2 * L₀) := mul_le_mul_of_nonneg_right h512 (by positivity)
        _ = Real.exp (11 * L₀) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (20 * L₀) := Real.exp_le_exp.mpr (by linarith)
    have hcoord_ub (m : ℕ) (hm1 : 1 ≤ m) (hm_le : m ≤ rawCandCount k ε_m δ₁) :
        (subexpMassCoordQueryBound m k ε : ℝ) ≤ Real.exp E_coord := by
      have hm_exp : (m : ℝ) ≤ Real.exp (K_c * L₀) :=
        (by exact_mod_cast hm_le : (m : ℝ) ≤ _).trans hm_max_exp
      have hLm_ub : Real.log ((m : ℝ) + (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10) ≤ 2 * K_c * L₀ := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h12 : (12 : ℝ) ≤ Real.exp (K_c * L₀) :=
          (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans ((hpow2_L₀ 4).trans
            (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hK_pos, hL₀_ge2])))
        have h1_K : Real.exp L₀ ≤ Real.exp (K_c * L₀) :=
          Real.exp_le_exp.mpr (by nlinarith only [hK_pos, hL₀_ge2])
        have hsum : (m : ℝ) + (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10 ≤ 12 * Real.exp (K_c * L₀) := by
          have h2m : 2 / ε_m ≤ 6 * (2 / ε_eff) := by
            rw [div_eq_mul_one_div]; linarith only [hinv_εm]
          have : (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10 ≤ 11 * Real.exp L₀ := by
            rw [hexpL₀, show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num]
            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), h2m,
              show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
          linarith only [hm_exp, this, h1_K]
        exact hsum.trans ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf))
      have hpr_ub : ((k'_max * pruneRoundQueryBound m k ε_m δ₁ : ℕ) : ℝ) ≤
          Real.exp (300 * K_c * L₀) := by
        have hpr := pruneQueryBound_le_exp (δ := δ₁) hm1 hk1 hεm_pos hεm_le1
          (by dsimp [δ₁]; norm_num) (by dsimp [δ₁]; norm_num)
        dsimp only at hpr
        exact hpr.trans (Real.exp_le_exp.mpr (by linarith only [hLm_ub]))
      set δ_p2 := δ₁ / (ℓ_max : ℝ)
      have hδp2_pos : 0 < δ_p2 := by positivity
      have hδp2_le1 : δ_p2 ≤ 1 := (div_le_one (by positivity)).mpr
        (by dsimp [δ₁]; linarith [show (1 : ℝ) ≤ ℓ_max by exact_mod_cast hℓ_pos])
      have hlog_δp2 : Real.log (2 / δ_p2) ≤ 406 * S_fac * L₀ := by
        rw [show 2 / δ_p2 = 40 * (ℓ_max : ℝ) by dsimp [δ_p2, δ₁]; rw [div_div_eq_mul_div]; ring,
          Real.log_le_iff_le_exp (by positivity)]
        have h40 : (40 : ℝ) ≤ Real.exp (6 * S_fac * L₀) :=
          (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans ((hpow2_L₀ 6).trans
            (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hS_ge1, hL₀_ge2])))
        exact (mul_le_mul h40 hℓ_exp (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      have hsup_m' :
          (((Icc 1 k'_max).sup fun m' ↦
            phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ +
              ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2 : ℕ) : ℝ) ≤
            Real.exp (10 ^ 6 * S_fac * L₀) := by
        have hnat : ((Icc 1 k'_max).sup fun m' ↦
            phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ +
              ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2) ≤
            Nat.floor (Real.exp (10 ^ 6 * S_fac * L₀)) := by
          refine Finset.sup_le fun m' hm' ↦ Nat.le_floor ?_
          obtain ⟨hm'1, hm'k'⟩ := mem_Icc.mp hm'
          have hm'_exp : (m' : ℝ) ≤ Real.exp (20 * L₀) :=
            (by exact_mod_cast hm'k' : (m' : ℝ) ≤ _).trans hk'_exp
          have hLm'1 : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10) ≤ 24 * L₀ := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have h12 : (12 : ℝ) ≤ Real.exp (4 * L₀) :=
              (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans
                ((hpow2_L₀ 4).trans_eq (by push_cast; rfl))
            have h1_20 : Real.exp L₀ ≤ Real.exp (20 * L₀) :=
              Real.exp_le_exp.mpr (by linarith only [hL₀_ge2])
            have hsum : (m' : ℝ) + (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10 ≤ 12 * Real.exp (20 * L₀) := by
              have h2m : 2 / ε_m ≤ 6 * (2 / ε_eff) := by
                rw [div_eq_mul_one_div]; linarith only [hinv_εm]
              have : (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10 ≤ 11 * Real.exp L₀ := by
                rw [hexpL₀, show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num]
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), h2m,
                  show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
              linarith only [hm'_exp, this, h1_20]
            exact hsum.trans ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq
              (by rw [← Real.exp_add]; ring_nf))
          have hLm'2 : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε_p2 + 10) ≤ 24 * L₀ := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have h8 : (8 : ℝ) ≤ Real.exp (4 * L₀) :=
              (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
                ((hpow2_L₀ 3).trans (Real.exp_le_exp.mpr (by push_cast; linarith only [hL₀_ge2])))
            have h1_20 : Real.exp L₀ ≤ Real.exp (20 * L₀) :=
              Real.exp_le_exp.mpr (by linarith only [hL₀_ge2])
            have hsum : (m' : ℝ) + (k : ℝ) + 2 / ε_p2 + 10 ≤ 8 * Real.exp (20 * L₀) := by
              have : (k : ℝ) + 2 / ε_p2 + 10 ≤ 7 * Real.exp L₀ := by
                rw [hexpL₀, show 2 / ε_p2 = 3 * (2 / ε_eff) by dsimp [ε_p2]; ring]
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε_eff by positivity]
              linarith only [hm'_exp, this, h1_20]
            exact hsum.trans ((mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq
              (by rw [← Real.exp_add]; ring_nf))
          have hp1 := claim_phase_one_mass_query_complexity (δ := δ₁) hm'1 hk1 hεm_pos hεm_le1
            (by dsimp [δ₁]; norm_num) (by dsimp [δ₁]; norm_num)
          dsimp only at hp1
          have hlog40 : Real.log (2 / δ₁) ≤ 6 := by
            rw [show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
            exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
              ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
                (by rw [← Real.exp_nat_mul]; norm_num))
          have hp1_ub : (phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ : ℝ) ≤
              Real.exp (10 ^ 5 * S_fac * L₀) := by
            have hnn : 0 ≤ Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε_m + 2 / δ₁ + 10) :=
              Real.log_nonneg (by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m'),
                (Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε_m by positivity,
                show (0 : ℝ) ≤ 2 / δ₁ by positivity])
            exact hp1.trans (Real.exp_le_exp.mpr
              (by dsimp [S_fac]; nlinarith only [hlog40, hLm'1, hnn, hL₀_ge2,
                Real.sqrt_nonneg (k : ℝ)]))
          have hp2 := phaseTwoMassQueryBound_le_exp hm'1 hk1 hεp2_pos hεp2_le1 hδp2_pos hδp2_le1
          dsimp only at hp2
          have hp2_ub : ((ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2 : ℕ) : ℝ) ≤
              Real.exp (9 * 10 ^ 5 * S_fac * L₀) := by
            rw [Nat.cast_mul]
            have hnn : 0 ≤ Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε_p2 + 10) :=
              Real.log_nonneg (by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m'),
                (Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε_p2 by positivity])
            have hp2' : (phaseTwoMassQueryBound m' k ε_p2 δ_p2 : ℝ) ≤
                Real.exp (8 * 10 ^ 5 * S_fac * L₀) :=
              hp2.trans (Real.exp_le_exp.mpr
                (by dsimp [S_fac] at hlog_δp2 ⊢
                    nlinarith only [hlog_δp2, hLm'2, hnn, hL₀_ge2, Real.sqrt_nonneg (k : ℝ)]))
            have hadd_p2 : 400 * S_fac * L₀ + 8 * 10 ^ 5 * S_fac * L₀ ≤
                9 * 10 ^ 5 * S_fac * L₀ := by nlinarith only [hS_ge1, hL₀_ge2]
            exact (mul_le_mul hℓ_exp hp2' (by positivity) (by positivity)).trans
              (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hadd_p2)
          rw [Nat.cast_add]
          have h2e : (2 : ℝ) ≤ Real.exp (10 ^ 5 * S_fac * L₀) :=
            h2_le_exp1.trans (Real.exp_le_exp.mpr (by nlinarith only [hS_ge1, hL₀_ge2]))
          have hle9 : Real.exp (10 ^ 5 * S_fac * L₀) ≤ Real.exp (9 * 10 ^ 5 * S_fac * L₀) :=
            Real.exp_le_exp.mpr (by nlinarith only [hS_ge1, hL₀_ge2])
          calc _ ≤ 2 * Real.exp (9 * 10 ^ 5 * S_fac * L₀) := by linarith only [hp1_ub, hp2_ub, hle9]
            _ ≤ Real.exp (10 ^ 5 * S_fac * L₀) * Real.exp (9 * 10 ^ 5 * S_fac * L₀) :=
                mul_le_mul_of_nonneg_right h2e (by positivity)
            _ = Real.exp (10 ^ 6 * S_fac * L₀) := by rw [← Real.exp_add]; ring_nf
        exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      change ((k'_max * pruneRoundQueryBound m k ε_m δ₁ +
          max (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1)
            ((Icc 1 k'_max).sup fun m' ↦
              phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ +
                ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add, Nat.cast_max]
      have hmax_le : max ((fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1 : ℕ) : ℝ) _ ≤
          Real.exp (10 ^ 6 * S_fac * L₀) :=
        max_le (hfsc_p2.trans (Real.exp_le_exp.mpr (by nlinarith only [hS_ge1, hL₀_ge2]))) hsup_m'
      have hpr' : ((k'_max * pruneRoundQueryBound m k ε_m δ₁ : ℕ) : ℝ) ≤
          Real.exp (10 ^ 6 * K_c * S_fac * L₀) :=
        hpr_ub.trans (Real.exp_le_exp.mpr
          (by have : K_c ≤ K_c * S_fac := le_mul_of_one_le_right (by positivity) hS_ge1
              nlinarith only [this, hL₀_ge2, hKS]))
      have hm'2 : Real.exp (10 ^ 6 * S_fac * L₀) ≤ Real.exp (10 ^ 6 * K_c * S_fac * L₀) :=
        Real.exp_le_exp.mpr
          (by have hSL : 0 ≤ S_fac * L₀ := by positivity
              nlinarith only [hK_pos, hSL])
      have h2e : (2 : ℝ) ≤ Real.exp (10 ^ 6 * K_c * S_fac * L₀) :=
        h2_le_exp1.trans (Real.exp_le_exp.mpr
          (by have : 2 ≤ 10 ^ 6 * (K_c * S_fac) * L₀ := by nlinarith only [hKS, hL₀_ge2]
              linarith only [this]))
      calc ((k'_max * pruneRoundQueryBound m k ε_m δ₁ : ℕ) : ℝ) + _
          ≤ 2 * Real.exp (10 ^ 6 * K_c * S_fac * L₀) :=
            (add_le_add hpr' (hmax_le.trans hm'2)).trans_eq (two_mul _).symm
        _ ≤ Real.exp (10 ^ 6 * K_c * S_fac * L₀) * Real.exp (10 ^ 6 * K_c * S_fac * L₀) :=
            mul_le_mul_of_nonneg_right h2e (by positivity)
        _ = Real.exp E_coord := by dsimp [E_coord]; rw [← Real.exp_add]; ring_nf
    have hKL_le_Ec : K_c * L₀ ≤ E_coord := by
      dsimp [E_coord]
      have hKL : 0 ≤ K_c * L₀ := by positivity
      nlinarith only [hKL, hS_ge1]
    have hM_ec : (rawDiscPairs k ε_m : ℝ) ≤ Real.exp E_coord :=
      hM_exp.trans (Real.exp_le_exp.mpr hKL_le_Ec)
    have hsim_sup :
        (((Icc 1 (rawCandCount k ε_m δ₁)).sup fun m ↦
          let q_c := subexpMassCoordQueryBound m k ε
          q_c * (4 * rawDiscPairs k ε_m * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))) : ℕ) : ℝ) ≤
          Real.exp (12 * E_coord) := by
      have hnat : ((Icc 1 (rawCandCount k ε_m δ₁)).sup fun m ↦
          let q_c := subexpMassCoordQueryBound m k ε
          q_c * (4 * rawDiscPairs k ε_m * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ)))) ≤
          Nat.floor (Real.exp (12 * E_coord)) := by
        refine Finset.sup_le fun m hm ↦ Nat.le_floor ?_
        obtain ⟨hm1, hm_le⟩ := mem_Icc.mp hm
        exact simBoostProduct_le_exp hEc_ge2 (hcoord_ub m hm1 hm_le) hM_ec
      exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_add, Nat.cast_max]
    have hfsc0 : (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ : ℝ) ≤ Real.exp (12 * E_coord) :=
      (by exact_mod_cast Nat.le_succ _ : (_ : ℝ) ≤
        (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1 : ℕ)
        ).trans (hfsc_p2.trans (Real.exp_le_exp.mpr
          (by have : 20 * L₀ ≤ K_c * L₀ := by nlinarith only [hK_pos, hL₀_ge2]
              linarith only [this, hKL_le_Ec, hEc_ge2])))
    have hmax_sim : max (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ : ℝ) _ ≤
        Real.exp (12 * E_coord) := max_le hfsc0 hsim_sup
    have hget12 : (getOraclesQueryBound k ε_m δ₁ : ℝ) ≤ Real.exp (12 * E_coord) :=
      hget_exp.trans (Real.exp_le_exp.mpr (by linarith only [hKL_le_Ec, hEc_ge2]))
    have h2e : (2 : ℝ) ≤ Real.exp (12 * E_coord) :=
      h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith only [hEc_ge2]))
    calc _ ≤ 2 * Real.exp (12 * E_coord) := by linarith only [hget12, hmax_sim]
      _ ≤ Real.exp (12 * E_coord) * Real.exp (12 * E_coord) :=
          mul_le_mul_of_nonneg_right h2e (by positivity)
      _ = Real.exp (24 * E_coord) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C_big * S_fac * L₀) := by
          refine Real.exp_le_exp.mpr ?_
          have hCK : 24 * (2 * 10 ^ 6 * K_c) ≤ C_big := by dsimp [C_big, K_c]; linarith only [hC₀R]
          have hSL : 0 ≤ S_fac * L₀ := by positivity
          dsimp [E_coord]
          nlinarith only [hCK, hSL]

/-- Theorem 5.8 (`theorem:main-result-mass`, `main-no-comments.tex:1399-1404,1520-1545`): for every
`k : ℕ`, Boolean function `f : (ι → Bool) → Bool`, and `0 < ε`, `algSubexpMaxMass k ε` uses at most
`subexpMaxMassQueryBound k ε` adaptive black-box queries
($2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$, independent of `Fintype.card ι`; see
`subexpMaxMassQueryBound_le_exp`) and estimates `maxSubsetFourierMass (toRealSign f) k` within
additive error `ε` with probability at least `2 / 3` (failure probability at most `1 / 3`). -/
public theorem theorem_main_result_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) :
    ProbOracleComp.IsQueryBounded (algSubexpMaxMass (ι := ι) k ε)
        (subexpMaxMassQueryBound k ε) ∧
      ((evalQueryAlg (algSubexpMaxMass k ε) f).toOuterMeasure
        {m_est : ℝ | ε ≤ |m_est - maxSubsetFourierMass (toRealSign f) k|}).toReal ≤ 1 / 3 := by
  set F := toRealSign f
  set ε_eff := min 1 ε
  have hε_eff0 : 0 < ε_eff := lt_min zero_lt_one hε
  have hε_eff_le : ε_eff ≤ ε := min_le_right 1 ε
  have hfc_empty_le1 : |fourierCoeff F ∅| ≤ 1 := by
    rw [fourierCoeff_empty]
    exact (abs_expect_le _ _).trans
      ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp))
  have hsq_empty_err (est : ℝ) {η : ℝ} (hη : |est - fourierCoeff F ∅| < min 1 (η / 2)) :
      |(clampUnit est) ^ 2 - fourierCoeff F ∅ ^ 2| < η := by
    have hcl_eq : clampUnit (fourierCoeff F ∅) = fourierCoeff F ∅ := clampUnit_eq_self hfc_empty_le1
    rw [← hcl_eq]
    have h1 := (clampUnit_props est (fourierCoeff F ∅)).2.2
    have h2 : min 1 (η / 2) ≤ η / 2 := min_le_right 1 (η / 2)
    linarith
  by_cases hk0 : k = 0
  · subst hk0
    dsimp [algSubexpMaxMass, subexpMaxMassQueryBound]
    obtain ⟨hq_e, hprob_e⟩ := claim_estimate_fourier_bool f ∅
      (by positivity : 0 < min 1 (ε / 2)) (by norm_num : (0 : ℝ) < 1 / 3) le_rfl
    refine ⟨isQueryBounded_map _ hq_e, ?_⟩
    simp only [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ hprob_e
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun r hbad ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, maxSubsetFourierMass_zero] at hbad ⊢
    by_contra hlt_e; push Not at hlt_e
    linarith [hsq_empty_err r hlt_e]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    dsimp [algSubexpMaxMass, subexpMaxMassQueryBound]
    rw [ite_eq_right hk0, ite_eq_right hk0]
    set ε_m := Real.sqrt (ε_eff / 6)
    have hεm_pos : 0 < ε_m := Real.sqrt_pos.mpr (by positivity)
    have hεm_sq : ε_m ^ 2 = ε_eff / 6 := Real.sq_sqrt (by positivity)
    set ε_p2 := ε_eff / 3
    have hεp2_pos : 0 < ε_p2 := by positivity
    set δ₁ : ℝ := 1 / 20
    have hδ₁_pos : 0 < δ₁ := by norm_num
    set m_max := rawCandCount k ε_m δ₁
    set M_pairs := rawDiscPairs k ε_m
    set k'_max := pruneRoundCount k (min 2 ε_m) δ₁
    set κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    set ℓ_max := (branchFactor ε_m + 1) ^ branchDepth k κ₂ δ₁
    have hℓ_pos : 1 ≤ ℓ_max := Nat.one_le_pow _ _ (by positivity)
    set δ_p2 := δ₁ / (ℓ_max : ℝ)
    have hδp2_pos : 0 < δ_p2 := by positivity
    let P_coord_fn (m : ℕ) : WithCoordAlg ι m ℝ :=
      algReduceOracles m k ε_m δ₁ >>= fun chosen ↦
        if #chosen = 0 then
          let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
            fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
          (fun est ↦ (clampUnit est) ^ 2) <$>
            estimateFourierBounded U0 ∅ (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
        else if #chosen ≤ k'_max then
          reindexCoordAlg (chosen.orderEmbOfFin rfl)
            (algPhaseOneBranch #chosen k κ₂ ε_m δ₁ >>= fun L ↦
              if #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
                (fun xs ↦ max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) <$>
                  listMapM (fun B_idx ↦ algPhaseTwoMass #chosen k B_idx ε_p2 δ_p2) L.toList
              else pure 0)
        else pure 0
    have hU0_spec (m : ℕ) (jFn_m : Fin m → ι) :
        let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
          fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
        ((evalWithCoord
            ((fun est ↦ (clampUnit est) ^ 2) <$>
              estimateFourierBounded U0 ∅ (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁))
            f jFn_m).toOuterMeasure
          {d : ℝ | ε_p2 ≤ |d - fourierCoeff F ∅ ^ 2|}).toReal ≤ δ₁ := by
      intro U0
      have hU0_q (x : Fin 0 → Bool) : ProbOracleComp.IsQueryBounded (U0 x) 1 := by
        simpa [U0] using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
          isQueryBounded_queryFnCoord y
      have hU0_alg : IsRandomizedBoundedAlg (exactCoordHandler f jFn_m)
          (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι → Bool, F y) U0 := by
        refine ⟨fun _ ↦ (abs_expect_le _ _).trans
          ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp)), fun _ ↦ ?_⟩
        dsimp [U0]
        change pmfSignExpect
          (evalWithCoord (sampleUniform (ι → Bool) >>= queryFnCoord) f jFn_m) = _
        rw [evalWithCoord_bind, evalWithCoord_sampleUniform]
        simp_rw [evalWithCoord_queryFnCoord]
        exact pmfSignExpect_uniform_bind_pure f
      have hest := claim_estimate_fourier_bounded hU0_alg hU0_q ∅
        (by positivity : 0 < min 1 (ε_p2 / 2)) hδ₁_pos le_rfl
      simp only [evalWithCoord_map, PMF.toOuterMeasure_map_apply]
      refine le_trans ?_ hest.2
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun est hbad ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
      by_contra hlt_e; push Not at hlt_e
      have hfc0 : fourierCoeff (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι →
        Bool, F y) ∅ = fourierCoeff F ∅ := by
        simp [fourierCoeff]
      rw [hfc0] at hlt_e
      linarith [hsq_empty_err est hlt_e]
    have hP_inner_q (m' : ℕ) :
        ProbOracleComp.IsQueryBounded
          (algPhaseOneBranch (ι := ι) m' k κ₂ ε_m δ₁ >>= fun L ↦
            if #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
              (fun xs ↦ max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) <$>
                listMapM (fun B_idx ↦ algPhaseTwoMass (ι := ι) m' k B_idx ε_p2 δ_p2) L.toList
            else pure 0)
          (phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ +
            ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2) := by
      refine (algPhaseOneBranch_query_and_invariants (ι := ι) m' k κ₂ ε_m δ₁).1.bind fun L ↦ ?_
      split_ifs with hL
      · have hp2_q (B_idx : Finset (Fin m')) (_hB : B_idx ∈ L.toList) :
            ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m' k B_idx ε_p2 δ_p2)
              (phaseTwoMassQueryBound m' k ε_p2 δ_p2) :=
          isQueryBounded_algPhaseTwoMass m' k B_idx ε_p2 δ_p2
        have hlen_L : L.toList.length ≤ ℓ_max := by rw [Finset.length_toList]; exact hL.1
        exact isQueryBounded_map _
          ((isQueryBounded_listMapM hp2_q).mono (Nat.mul_le_mul_right _ hlen_L))
      · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    have hP_coord_q (m : ℕ) :
        ProbOracleComp.IsQueryBounded (P_coord_fn m) (subexpMassCoordQueryBound m k ε) := by
      dsimp only [P_coord_fn]
      refine (algReduceOracles_query_and_card (ι := ι) m k hεm_pos hδ₁_pos).1.bind fun chosen ↦ ?_
      by_cases hc0 : #chosen = 0
      · simp only [hc0, ↓reduceIte]
        have hU0_q (x : Fin 0 → Bool) :
            ProbOracleComp.IsQueryBounded
              ((fun _ : Fin 0 → Bool ↦ sampleUniform (ι → Bool) >>= queryFnCoord (m :=
                m)) x) 1 := by
          simpa using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
            isQueryBounded_queryFnCoord y
        have hest := isQueryBounded_estimateFourierBounded hU0_q ∅
          (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
        exact (isQueryBounded_map _ hest).mono
          ((by omega : fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ * 1 ≤
            fourierSampleCount (min 1 (ε_p2 / 2)) δ₁ + 1).trans (le_max_left _ _))
      · simp only [hc0, ↓reduceIte]
        split_ifs with hc
        · have hm'1 : 1 ≤ #chosen := Nat.pos_of_ne_zero hc0
          exact (isQueryBounded_reindexCoordAlg _ (hP_inner_q #chosen)).mono
            ((Finset.le_sup (f := fun m' ↦
                phaseOneTreeQueryBound m' k κ₂ ε_m δ₁ +
                  ℓ_max * phaseTwoMassQueryBound m' k ε_p2 δ_p2)
              (mem_Icc.mpr ⟨hm'1, hc⟩)).trans (le_max_right _ _))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    obtain ⟨hq_ora, hprob_ora⟩ := corollary_get_oracles hk1 f hεm_pos
      (by norm_num : (0 : ℝ) < 1 / 10) hδ₁_pos
    let qSimFn (m : ℕ) : ℕ :=
      let q_c := subexpMassCoordQueryBound m k ε
      q_c * (4 * M_pairs * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ)))
    have htot_q :
        ProbOracleComp.IsQueryBounded
          (getApproxOracles (ι := ι) k ε_m (1 / 10) δ₁ >>= fun descs ↦
            if descs.length = 0 then
              (fun r ↦ (clampUnit r) ^ 2) <$>
                estimateFourierBool ∅ (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁)
            else if descs.length ≤ m_max ∧
                ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
              let q_c := subexpMassCoordQueryBound descs.length k ε
              let R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
              simulateExactOracles descs.get R_sim (P_coord_fn descs.length)
            else pure 0)
          (getOraclesQueryBound k ε_m δ₁ +
            max (fourierSampleCount (min 1 (ε_p2 / 2)) δ₁) ((Icc 1 m_max).sup qSimFn)) := by
      refine hq_ora.bind fun descs ↦ ?_
      by_cases hempty : descs.length = 0
      · simp only [hempty, ↓reduceIte]
        exact (isQueryBounded_map _
          (claim_estimate_fourier_bool f ∅ (by positivity) hδ₁_pos le_rfl).1).mono
          (le_max_left _ _)
      · simp only [hempty, ↓reduceIte]
        split_ifs with hok
        · have hm1 : 1 ≤ descs.length := Nat.pos_of_ne_zero hempty
          have hM1 : 1 ≤ M_pairs := le_max_left 1 _
          set q_c := subexpMassCoordQueryBound descs.length k ε
          set R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
          have hR1 : 1 ≤ R_sim := boostReps_pos _ _
          exact (isQueryBounded_simulateExactOracles hM1 hok.2 hR1
            (hP_coord_q descs.length)).mono
            ((Finset.le_sup (f := qSimFn) (mem_Icc.mpr ⟨hm1, hok.1⟩)).trans (le_max_right _ _))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    refine ⟨htot_q, ?_⟩
    -- Five-stage failure probability union bound (`5 * (1 / 20) = 1 / 4 ≤ 1 / 3`):
    let TargetBad : Set ℝ := {m_est : ℝ | ε ≤ |m_est - maxSubsetFourierMass F k|}
    let GoodDescs : Set (List (OracleDesc ι)) :=
      {descs | ValidOracleDescs f k ε_m (1 / 10) δ₁ descs}
    simp only [evalQueryAlg_bind]
    refine (toOuterMeasure_bind_le_add _ _ GoodDescs TargetBad
      hprob_ora (by norm_num : (0 : ℝ) ≤ 4 * δ₁) fun descs hdescs ↦ ?_).trans
      (by dsimp [δ₁]; norm_num)
    obtain ⟨hlen, S, jFn, hinj, himg, hcov, hr_props, _⟩ := hdescs
    -- Pick optimal `T_opt` (`#T_opt ≤ k`) achieving `maxSubsetFourierMass F k`:
    obtain ⟨T_opt, hTopt_k, hTopt_eq⟩ := exists_eq_maxSubsetFourierMass F k
    set T₀ := T_opt ∩ S
    have hT₀_S : T₀ ⊆ S := inter_subset_right
    have hT₀_k : #T₀ ≤ k := (card_le_card inter_subset_left).trans hTopt_k
    have hT₀_mass : maxSubsetFourierMass F k - ε_eff / 6 ≤
        ∑ R ∈ T₀.powerset, fourierCoeff F R ^ 2 := by
      have hloss := subsetFourierMass_inter_loss_le F hTopt_k (S := S)
      have hsum_inf : (∑ i ∈ T_opt \ S, lowDegInf k i F) ≤ ε_eff / 6 := by
        have hpt (i : ι) (hi : i ∈ T_opt \ S) : lowDegInf k i F ≤ ε_m ^ 2 / (k : ℝ) := by
          by_contra hgt; push Not at hgt
          exact (mem_sdiff.mp hi).2 (hcov i hgt.le)
        calc (∑ i ∈ T_opt \ S, lowDegInf k i F)
            ≤ ∑ _i ∈ T_opt \ S, (ε_m ^ 2 / (k : ℝ)) := sum_le_sum hpt
          _ = (#(T_opt \ S) : ℝ) * (ε_m ^ 2 / (k : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (ε_m ^ 2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (card_le_card sdiff_subset).trans hTopt_k) (by positivity)
          _ = ε_m ^ 2 := mul_div_cancel₀ _ (by positivity)
          _ = ε_eff / 6 := hεm_sq
      linarith
    by_cases hempty : descs.length = 0
    · rw [ite_eq_left hempty]
      have hS_emp : S = ∅ := by
        rw [← himg]
        exact card_eq_zero.mp (by rw [card_image_of_injective univ hinj, card_univ,
          Fintype.card_fin, hempty])
      have hT₀_emp : T₀ = ∅ := by simp [T₀, hS_emp]
      rw [hT₀_emp] at hT₀_mass
      simp only [powerset_empty, sum_singleton] at hT₀_mass
      have hfc_le_max : fourierCoeff F ∅ ^ 2 ≤ maxSubsetFourierMass F k := by
        simpa using subsetFourierMass_le_maxSubsetFourierMass F (Nat.zero_le k) (U := ∅)
      obtain ⟨_, hp_e⟩ := claim_estimate_fourier_bool f ∅
        (by positivity : 0 < min 1 (ε_p2 / 2)) hδ₁_pos le_rfl
      simp only [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
      refine (le_trans ?_ hp_e).trans (by dsimp [δ₁]; norm_num)
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun r hbad ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, TargetBad] at hbad ⊢
      by_contra hlt_e; push Not at hlt_e
      have h1 := hsq_empty_err r hlt_e
      have h2 : |fourierCoeff F ∅ ^ 2 - maxSubsetFourierMass F k| ≤ ε_eff / 6 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have htri := abs_add_le ((clampUnit r) ^ 2 - fourierCoeff F ∅ ^ 2)
        (fourierCoeff F ∅ ^ 2 - maxSubsetFourierMass F k)
      rw [sub_add_sub_cancel] at htri
      dsimp [ε_p2] at h1
      linarith
    · rw [ite_eq_right hempty]
      split_ifs with hok
      swap
      · exact absurd ⟨hlen, fun r ↦ by simpa using ((hr_props r).1).le⟩ hok
      set q_c := subexpMassCoordQueryBound descs.length k ε
      set R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
      have hM1 : 1 ≤ M_pairs := le_max_left 1 _
      have hR1 : 1 ≤ R_sim := boostReps_pos _ _
      have hsim_tv := (simulateExactOracles_spec (jFn := jFn) f hM1 (fun r ↦ ((hr_props r).1).le)
        (fun r ↦ (hr_props r).2.1.mono (by norm_num))
        hR1 (hP_coord_q descs.length) TargetBad).2
      have htv_le :
          |((evalQueryAlg (simulateExactOracles descs.get R_sim (P_coord_fn descs.length)) f
              ).toOuterMeasure TargetBad).toReal -
            ((evalWithCoord (P_coord_fn descs.length) f jFn).toOuterMeasure TargetBad).toReal| ≤
            δ₁ := by
        refine hsim_tv.trans ?_
        have hexp := exp_boostReps_le (by norm_num : (0 : ℝ) < 3 / 10)
          (by positivity : 0 < δ₁ / max 1 (q_c : ℝ))
        calc (q_c : ℝ) * Real.exp (-2 * (R_sim : ℝ) * (3 / 10 : ℝ) ^ 2)
            ≤ (q_c : ℝ) * (δ₁ / max 1 (q_c : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ max 1 (q_c : ℝ) * (δ₁ / max 1 (q_c : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 (q_c : ℝ)) (by positivity)
          _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
      have hT₀_img : T₀ ⊆ univ.image jFn := by rwa [himg]
      have hSprime_sp := claim_Sprime_correctness f hinj hT₀_img hT₀_k hεm_pos hδ₁_pos
      have hcard_inv := (algReduceOracles_query_and_card (ι := ι) descs.length k hεm_pos hδ₁_pos).2
        f jFn
      let GoodChosen : Set (Finset (Fin descs.length)) :=
        {chosen | #chosen ≤ k'_max ∧
          (T₀ ⊆ chosen.image jFn ∨
            (∑ S₀ with S₀ ⊆ T₀, fourierCoeff F S₀ ^ 2) - ε_m ^ 2 / 4 ≤
              ∑ S₀ with S₀ ⊆ T₀ ∩ chosen.image jFn, fourierCoeff F S₀ ^ 2)}
      have hGoodChosen_c :
          ((evalWithCoord (algReduceOracles descs.length k ε_m δ₁) f jFn).toOuterMeasure
            GoodChosenᶜ).toReal ≤ δ₁ := by
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_).trans
          hSprime_sp
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun chosen ↦ ?_
        by_cases hp0 : evalWithCoord (algReduceOracles descs.length k ε_m δ₁) f jFn chosen = 0
        · rw [Set.indicator_apply]; split_ifs <;> simp only [hp0, zero_le]
        · have hc_k' : #chosen ≤ k'_max := hcard_inv chosen hp0
          by_cases hcond : T₀ ⊆ chosen.image jFn ∨
              (∑ S₀ with S₀ ⊆ T₀, fourierCoeff F S₀ ^ 2) - ε_m ^ 2 / 4 ≤
                ∑ S₀ with S₀ ⊆ T₀ ∩ chosen.image jFn, fourierCoeff F S₀ ^ 2
          · have hnot : chosen ∉ GoodChosenᶜ := fun h ↦ h ⟨hc_k', hcond⟩
            rw [Set.indicator_of_notMem hnot]; exact zero_le
          · conv_rhs => rw [Set.indicator_apply, ite_eq_left (show chosen ∈ _ from hcond)]
            exact Set.indicator_le_self _ _ chosen
      have hideal_le :
          ((evalWithCoord (P_coord_fn descs.length) f jFn).toOuterMeasure TargetBad).toReal ≤
            3 * δ₁ := by
        dsimp [P_coord_fn]
        rw [evalWithCoord_bind, show 3 * δ₁ = δ₁ + 2 * δ₁ by ring]
        refine toOuterMeasure_bind_le_add _ _ GoodChosen TargetBad
          hGoodChosen_c (by positivity) fun chosen ⟨hc_card, hT₀_or⟩ ↦ ?_
        set T₁ := T₀ ∩ chosen.image jFn
        have hT₁_sub : T₁ ⊆ chosen.image jFn := inter_subset_right
        have hT₁_k : #T₁ ≤ k := (card_le_card inter_subset_left).trans hT₀_k
        have hpow_eq (W : Finset ι) :
            (∑ S₀ with S₀ ⊆ W, fourierCoeff F S₀ ^ 2) =
              ∑ S₀ ∈ W.powerset, fourierCoeff F S₀ ^ 2 := by
          congr 1; ext S₀; simp
        have hT₁_mass : maxSubsetFourierMass F k - 5 * ε_eff / 24 ≤
            ∑ R ∈ T₁.powerset, fourierCoeff F R ^ 2 := by
          rcases hT₀_or with hsub | hmass
          · have hT₁_eq : T₁ = T₀ := inter_eq_left.mpr hsub
            rw [hT₁_eq]; linarith
          · rw [hpow_eq T₀, hpow_eq T₁, hεm_sq] at hmass
            linarith
        by_cases hc0 : #chosen = 0
        · rw [ite_eq_left hc0]
          have hT₁_emp : T₁ = ∅ := by simp [T₁, card_eq_zero.mp hc0]
          rw [hT₁_emp] at hT₁_mass
          simp only [powerset_empty, sum_singleton] at hT₁_mass
          have hfc_le_max : fourierCoeff F ∅ ^ 2 ≤ maxSubsetFourierMass F k := by
            simpa using subsetFourierMass_le_maxSubsetFourierMass F (Nat.zero_le k) (U := ∅)
          have hsp0 := hU0_spec descs.length jFn
          refine (le_trans ?_ hsp0).trans (by dsimp [δ₁]; norm_num)
          refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono fun d hbad ↦ ?_)
          simp only [Set.mem_ofPred_eq, TargetBad] at hbad ⊢
          by_contra hlt_d; push Not at hlt_d
          have hdiff : |fourierCoeff F ∅ ^ 2 - maxSubsetFourierMass F k| ≤ 5 * ε_eff / 24 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have htri := abs_add_le (d - fourierCoeff F ∅ ^ 2)
            (fourierCoeff F ∅ ^ 2 - maxSubsetFourierMass F k)
          rw [sub_add_sub_cancel] at htri
          dsimp [ε_p2] at hlt_d
          linarith
        · rw [ite_eq_right hc0, ite_eq_left hc_card]
          let idx := chosen.orderEmbOfFin rfl
          set jFn' : Fin #chosen → ι := jFn ∘ idx
          have hinj' : Function.Injective jFn' := hinj.comp idx.injective
          have himg' : univ.image jFn' = chosen.image jFn := by
            have h1 : univ.image idx = chosen := by
              refine eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
              · obtain ⟨r, _, rfl⟩ := mem_image.mp hu
                exact Finset.orderEmbOfFin_mem chosen rfl r
              · rw [card_image_of_injective univ idx.injective, card_univ, Fintype.card_fin]
            dsimp [jFn']; rw [← image_image, h1]
          have hrw_ev := (reindexCoordAlg_spec idx (hP_inner_q #chosen) f jFn).2
          rw [hrw_ev]
          have hT₁_img : T₁ ⊆ univ.image jFn' := by rwa [himg']
          have hκ2_ge1 : 1 ≤ κ₂ := le_max_left 1 _
          have hp1_prob := (lemma_phase_one_correctness hκ2_ge1 f hinj' hT₁_img hT₁_k
            hεm_pos hδ₁_pos).2
          let GoodL : Set (Finset (Finset (Fin #chosen))) :=
            {L | #L ≤ ℓ_max ∧ (∀ B_idx ∈ L, #B_idx ≤ k) ∧
              ∃ B_idx ∈ L, B_idx.image jFn' ⊆ T₁ ∧
                (𝔼 z : ι → Bool,
                  ∑ S₀ with S₀ ⊆ T₁ \ B_idx.image jFn' ∧ κ₂ ≤ #S₀,
                    fourierCoeff (restrictOn (B_idx.image jFn') z F) S₀ ^ 2) ≤ ε_m ^ 2 / 4}
          rw [evalWithCoord_bind, show 2 * δ₁ = δ₁ + δ₁ by ring]
          refine toOuterMeasure_bind_le_add _ _ GoodL TargetBad
            hp1_prob hδ₁_pos.le fun L ⟨hL_card, hL_k, B₀, hB₀_L, hB₀_T₁, hB₀_mass⟩ ↦ ?_
          have hL_ok : #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k := ⟨hL_card, hL_k⟩
          rw [ite_eq_left hL_ok]
          simp only [evalWithCoord_map, PMF.toOuterMeasure_map_apply]
          let GoodBr (B_idx : Finset (Fin #chosen)) : Set (Finset (Fin #chosen) × ℝ) :=
            {um | B_idx ⊆ um.1 ∧ #um.1 ≤ k ∧
              um.2 ≤ (∑ R ∈ (um.1.image jFn').powerset, fourierCoeff F R ^ 2) + ε_p2 ∧
              ∀ T : Finset ι, B_idx.image jFn' ⊆ T → T ⊆ univ.image jFn' → #T ≤ k →
                (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) -
                  (𝔼 z : ι → Bool,
                    ∑ S₀ with S₀ ⊆ T \ B_idx.image jFn' ∧ κ₂ ≤ #S₀,
                      fourierCoeff (restrictOn (B_idx.image jFn') z F) S₀ ^ 2) - ε_p2 ≤
                  um.2}
          have hBr_prob (B_idx : Finset (Fin #chosen)) (hB : B_idx ∈ L.toList) :
              ((evalWithCoord (algPhaseTwoMass #chosen k B_idx ε_p2 δ_p2) f jFn').toOuterMeasure
                (GoodBr B_idx)ᶜ).toReal ≤ δ_p2 :=
            (lemma_phase_two_mass_correctness f hinj' (hL_k B_idx (Finset.mem_toList.mp hB))
              hεp2_pos hδp2_pos).2
          have hlist_prob := toOuterMeasure_listMapM_compl_le
            (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn'))
            (fun B_idx ↦ algPhaseTwoMass #chosen k B_idx ε_p2 δ_p2) GoodBr hδp2_pos.le
            L.toList hBr_prob
          have hlist_δ₁ : (L.toList.length : ℝ) * δ_p2 ≤ δ₁ := by
            rw [Finset.length_toList]
            have hcR : (#L : ℝ) ≤ ℓ_max := by exact_mod_cast hL_card
            calc (#L : ℝ) * (δ₁ / (ℓ_max : ℝ))
                ≤ (ℓ_max : ℝ) * (δ₁ / (ℓ_max : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcR (by positivity)
              _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
          refine le_trans ?_ (hlist_prob.trans hlist_δ₁)
          refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono fun xs hbad hfor2 ↦ ?_)
          exfalso
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, TargetBad] at hbad
          obtain ⟨hval_eq, hmem_or, hmax_all⟩ := argmaxWithDefault_spec Prod.snd (∅, (0 : ℝ)) xs
          set m_best := (argmaxWithDefault Prod.snd (∅, (0 : ℝ)) xs).2
          have hm_bounds := maxSubsetFourierMass_mem_Icc f k
          have hm_ub : m_best ≤ maxSubsetFourierMass F k + ε_p2 := by
            rw [hval_eq]
            rcases hmem_or with heq0 | hmem_xs
            · rw [heq0]; dsimp; linarith [hm_bounds.1]
            · obtain ⟨B_idx, _, _, hUk, hub_u, _⟩ := forall₂_mem_right hfor2 _ hmem_xs
              have hle_max := subsetFourierMass_le_maxSubsetFourierMass F
                (card_image_le.trans hUk : #((argmaxWithDefault Prod.snd (∅,
                  0) xs).1.1.image jFn') ≤
                  k)
              linarith
          have hm_lb : maxSubsetFourierMass F k - ε_eff / 4 - ε_p2 ≤ m_best := by
            obtain ⟨um₀, hum₀_xs, _, _, _, hlb₀⟩ :=
              forall₂_mem_left hfor2 B₀ (Finset.mem_toList.mpr hB₀_L)
            have h1 := hlb₀ T₁ hB₀_T₁ hT₁_img hT₁_k
            have h2 := hmax_all um₀ hum₀_xs
            rw [hεm_sq] at hB₀_mass
            linarith
          set m_cl := max 0 (min 1 m_best)
          have hcl_ub : m_cl ≤ maxSubsetFourierMass F k + ε_p2 := by
            dsimp [m_cl]
            exact max_le (by linarith [hm_bounds.1]) ((min_le_right 1 m_best).trans hm_ub)
          have hcl_lb : maxSubsetFourierMass F k - ε_eff / 4 - ε_p2 ≤ m_cl := by
            dsimp [m_cl]
            exact le_trans (le_min (by linarith [hm_bounds.2]) hm_lb) (le_max_right 0 _)
          have hlt_err : |m_cl - maxSubsetFourierMass F k| < ε := by
            have habs : |m_cl - maxSubsetFourierMass F k| ≤ (7 / 12) * ε_eff := by
              dsimp [ε_p2] at hcl_ub hcl_lb
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          linarith
      have hsum_le :
          ((evalQueryAlg (simulateExactOracles descs.get R_sim (P_coord_fn descs.length)) f
            ).toOuterMeasure TargetBad).toReal ≤ 4 * δ₁ := by
        linarith [(abs_le.mp htv_le).2, hideal_le]
      exact hsum_le

/-- Non-degenerate non-vacuity witness for Theorem 5.8 (`theorem_main_result_mass`): on
`Fin 4 → Bool` with `k = 2` and `ε = 1 / 8`, the non-constant Boolean function
`f x = xor (x 0) (x 1 && x 2)` has exact `maxSubsetFourierMass (toRealSign f) 2 = 1 / 2`, and
`algSubexpMaxMass 2 (1 / 8)` estimates `1 / 2` within `± 1 / 8` with probability `≥ 2 / 3`. -/
public theorem subexp_max_mass_nonvacuous :
    ∃ f : (Fin 4 → Bool) → Bool,
      f ≠ (fun _ ↦ false) ∧ f ≠ (fun _ ↦ true) ∧
      maxSubsetFourierMass (toRealSign f) 2 = 1 / 2 ∧
      ((evalQueryAlg (algSubexpMaxMass 2 (1 / 8)) f).toOuterMeasure
        {m_est : ℝ | (1 / 8 : ℝ) ≤ |m_est - 1 / 2|}).toReal ≤ 1 / 3 := by
  let f : (Fin 4 → Bool) → Bool := fun x ↦ xor (x 0) (x 1 && x 2)
  have hf_ne_f : f ≠ (fun _ ↦ false) := by
    intro h; have := congrFun h (fun i ↦ decide (i = 0)); simp [f] at this
  have hf_ne_t : f ≠ (fun _ ↦ true) := by
    intro h; have := congrFun h (fun _ ↦ false); simp [f] at this
  have hf_fourier : toRealSign f = fun x ↦
      (1 / 2 : ℝ) * chi ℝ ({0} : Finset (Fin 4)) x +
      (1 / 2 : ℝ) * chi ℝ ({0, 1} : Finset (Fin 4)) x +
      (1 / 2 : ℝ) * chi ℝ ({0, 2} : Finset (Fin 4)) x -
      (1 / 2 : ℝ) * chi ℝ ({0, 1, 2} : Finset (Fin 4)) x := by
    ext x
    simp only [chi_eq_prod_signVal, prod_singleton]
    rw [prod_pair (by decide), prod_pair (by decide), prod_insert (by decide),
      prod_pair (by decide)]
    change signVal (xor (x 0) (x 1 && x 2)) = _
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [signVal]
  have hfc_val (S : Finset (Fin 4)) :
      fourierCoeff (toRealSign f) S ^ 2 =
        if S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} then 1 / 4 else 0 := by
    have hlin : fourierCoeff (toRealSign f) S =
        (1 / 2) * fourierCoeff (chi ℝ {0}) S +
        (1 / 2) * fourierCoeff (chi ℝ {0, 1}) S +
        (1 / 2) * fourierCoeff (chi ℝ {0, 2}) S -
        (1 / 2) * fourierCoeff (chi ℝ {0, 1, 2}) S := by
      rw [hf_fourier]
      simp only [fourierCoeff, sub_mul, add_mul, mul_assoc, expect_sub_distrib,
        expect_add_distrib, ← mul_expect]
    rw [hlin, fourierCoeff_chi, fourierCoeff_chi, fourierCoeff_chi, fourierCoeff_chi]
    by_cases h1 : ({0} : Finset (Fin 4)) = S
    · subst h1
      have n1 : ({0, 1} : Finset (Fin 4)) ≠ {0} := by decide
      have n2 : ({0, 2} : Finset (Fin 4)) ≠ {0} := by decide
      have n3 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0} := by decide
      simp [n1, n2, n3]; norm_num
    · by_cases h2 : ({0, 1} : Finset (Fin 4)) = S
      · subst h2
        have n2 : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
        have n3 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
        simp [h1, n2, n3]; norm_num
      · by_cases h3 : ({0, 2} : Finset (Fin 4)) = S
        · subst h3
          have n3 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2} := by decide
          simp [h1, h2, n3]; norm_num
        · by_cases h4 : ({0, 1, 2} : Finset (Fin 4)) = S
          · subst h4; have : ({0, 1, 2} : Finset (Fin 4)) ≠ {0} := by decide
            have : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
            have : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2} := by decide
            simp_all; norm_num
          · have n1 : S ≠ {0} := Ne.symm h1
            have n2 : S ≠ {0, 1} := Ne.symm h2
            have n3 : S ≠ {0, 2} := Ne.symm h3
            have n4 : S ≠ {0, 1, 2} := Ne.symm h4
            simp [h1, h2, h3, h4, n1, n2, n3, n4]
  have hmax_eq : maxSubsetFourierMass (toRealSign f) 2 = 1 / 2 := by
    apply le_antisymm
    · obtain ⟨U, hU2, hU_eq⟩ := exists_eq_maxSubsetFourierMass (toRealSign f) 2
      rw [← hU_eq]
      simp_rw [hfc_val]
      have hnot012 : ¬(({0, 1, 2} : Finset (Fin 4)) ⊆ U) := fun h ↦
        absurd ((card_le_card h).trans hU2) (by decide)
      have hnot_both : ¬(({0, 1} : Finset (Fin 4)) ⊆ U ∧ ({0, 2} : Finset (Fin 4)) ⊆ U) := by
        rintro ⟨h01, h02⟩
        apply hnot012
        intro i hi
        rcases mem_insert.mp hi with rfl | hi'
        · exact h01 (by decide)
        · rcases mem_insert.mp hi' with rfl | hi''
          · exact h01 (by decide)
          · rw [mem_singleton.mp hi'']; exact h02 (by decide)
      by_cases h01 : ({0, 1} : Finset (Fin 4)) ⊆ U
      · have hn02 : ¬(({0, 2} : Finset (Fin 4)) ⊆ U) := fun h ↦ hnot_both ⟨h01, h⟩
        have hsub : U.powerset.filter
            (fun S ↦ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2}) ⊆ {{0}, {0, 1}} := by
          intro S hS
          obtain ⟨hSU, hcases⟩ := mem_filter.mp hS
          rw [mem_powerset] at hSU
          rcases hcases with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hSU hn02
          · exact absurd hSU hnot012
        rw [← sum_filter]
        calc _ ≤ ∑ _S ∈ ({{0}, {0, 1}} : Finset (Finset (Fin 4))), (1 / 4 : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = 1 / 2 := by rw [sum_pair (by decide)]; norm_num
      · have hsub : U.powerset.filter
            (fun S ↦ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2}) ⊆ {{0}, {0, 2}} := by
          intro S hS
          obtain ⟨hSU, hcases⟩ := mem_filter.mp hS
          rw [mem_powerset] at hSU
          rcases hcases with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hSU h01
          · simp
          · exact absurd hSU hnot012
        rw [← sum_filter]
        calc _ ≤ ∑ _S ∈ ({{0}, {0, 2}} : Finset (Finset (Fin 4))), (1 / 4 : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = 1 / 2 := by rw [sum_pair (by decide)]; norm_num
    · have hle := subsetFourierMass_le_maxSubsetFourierMass (toRealSign f)
        (by decide : #({0, 1} : Finset (Fin 4)) ≤ 2)
      refine le_trans ?_ hle
      simp_rw [hfc_val, ← sum_filter]
      have hf01 : ({0, 1} : Finset (Fin 4)).powerset.filter
          (fun S ↦ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2}) = {{0}, {0, 1}} := by decide
      rw [hf01, sum_pair (by decide)]; norm_num
  have hprob := (theorem_main_result_mass 2 f (by norm_num : (0 : ℝ) < 1 / 8)).2
  rw [hmax_eq] at hprob
  exact ⟨f, hf_ne_f, hf_ne_t, hmax_eq, hprob⟩

end MaxSubsetFourierMass

end Papers.arxiv_2106_00287
