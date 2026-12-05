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

public import Papers.arxiv_2106_00287.PhaseTwoComplexity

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
# Sub-Exponential Junta Distance Approximation and Tolerant Testing (Theorem 1.2)

Formalizes **Theorem 1.2** (`algSubexpJuntaDist`, `theorem_main_result`,
`subexpJuntaQueryBound_le_exp`, `main-no-comments.tex:155-159,1372-1396`), the non-relaxed tolerant
junta testing corollary (`corollary_main_tolerant_junta_tester`, `main-no-comments.tex:161`), and a
non-degenerate joint non-vacuity witness (`subexp_tolerant_junta_tester_nonvacuous`) of Iyer, Tal,
and Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section MainJuntaDistance

/-- Worst-case `WithCoordAlg` query budget of Steps 2a–2c inside `algSubexpJuntaDist`. -/
@[expose] public noncomputable def subexpCoordQueryBound (m k : ℕ) (ε₀ : ℝ) : ℕ :=
  let δ₁ : ℝ := 1 / 20
  let k'_max := pruneRoundCount k (min 2 ε₀) δ₁
  let κ₁ := max 1 (Nat.ceil (Real.sqrt (ε₀ * (k : ℝ))))
  let ℓ_max := (branchFactor ε₀ + 1) ^ branchDepth k κ₁ δ₁
  let δ_p2 := δ₁ / (ℓ_max : ℝ)
  k'_max * pruneRoundQueryBound m k ε₀ δ₁ +
    max (fourierSampleCount ε₀ δ₁ + 1)
      ((Icc 1 k'_max).sup fun m' ↦
        phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ + ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2)

/-- Worst-case black-box query budget of `algSubexpJuntaDist` (independent of ambient dimension
`Fintype.card ι`). -/
@[expose] public noncomputable def subexpJuntaQueryBound (k : ℕ) (ε : ℝ) : ℕ :=
  if k = 0 then
    fourierSampleCount (min 1 ε) (1 / 3)
  else
    let ε₀ := min 1 ε / 6
    let δ₁ : ℝ := 1 / 20
    let m_max := rawCandCount k (ε₀ / 2) δ₁
    let M_pairs := rawDiscPairs k (ε₀ / 2)
    let q_sim_max := max (fourierSampleCount ε₀ δ₁)
      ((Icc 1 m_max).sup fun m ↦
        let q_c := subexpCoordQueryBound m k ε₀
        q_c * (4 * M_pairs * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))))
    getOraclesQueryBound k (ε₀ / 2) δ₁ + q_sim_max

/-- Sub-exponential $k$-junta distance-approximation algorithm (`theorem:main-result`,
`main-no-comments.tex:155-159,1372-1396`). -/
public noncomputable def algSubexpJuntaDist {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ε : ℝ) : QueryAlg ι ℝ :=
  if _hk0 : k = 0 then
    (fun r ↦ (1 - min 1 |r|) / 2) <$>
      estimateFourierBool ∅ (fourierSampleCount (min 1 ε) (1 / 3))
  else
    let ε₀ := min 1 ε / 6
    let δ₁ : ℝ := 1 / 20
    let m_max := rawCandCount k (ε₀ / 2) δ₁
    let M_pairs := rawDiscPairs k (ε₀ / 2)
    let k'_max := pruneRoundCount k (min 2 ε₀) δ₁
    let κ₁ := max 1 (Nat.ceil (Real.sqrt (ε₀ * (k : ℝ))))
    let ℓ_max := (branchFactor ε₀ + 1) ^ branchDepth k κ₁ δ₁
    let δ_p2 := δ₁ / (ℓ_max : ℝ)
    getApproxOracles k (ε₀ / 2) (1 / 10) δ₁ >>= fun descs ↦
      if _hempty : descs.length = 0 then
        (fun r ↦ (1 - min 1 |r|) / 2) <$> estimateFourierBool ∅ (fourierSampleCount ε₀ δ₁)
      else if _hok : descs.length ≤ m_max ∧
          ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
        let P_coord : WithCoordAlg ι descs.length ℝ :=
          algReduceOracles descs.length k ε₀ δ₁ >>= fun chosen ↦
            if _hc0 : #chosen = 0 then
              let U0 : (Fin 0 → Bool) → WithCoordAlg ι descs.length Bool :=
                fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
              (fun est ↦ (1 - min 1 |est|) / 2) <$>
                estimateFourierBounded U0 ∅ (fourierSampleCount ε₀ δ₁)
            else if _hc : #chosen ≤ k'_max then
              reindexCoordAlg (chosen.orderEmbOfFin rfl)
                (algPhaseOneBranch #chosen k κ₁ ε₀ δ₁ >>= fun L ↦
                  if _hL : #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
                    (fun xs ↦
                      (1 - max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) / 2) <$>
                      listMapM (fun B_idx ↦ algPhaseTwo #chosen k B_idx ε₀ δ_p2) L.toList
                  else
                    pure 0)
            else
              pure 0
        let q_c := subexpCoordQueryBound descs.length k ε₀
        let R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
        simulateExactOracles descs.get R_sim P_coord
      else
        pure 0

/-- Uniform $2^{\tilde{O}(\sqrt{k/\varepsilon})}$ upper bound on `subexpJuntaQueryBound k ε` for all
`k : ℕ` and `0 < ε` (`main-no-comments.tex:157-158`). -/
public theorem subexpJuntaQueryBound_le_exp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      (subexpJuntaQueryBound k ε : ℝ) ≤
        Real.exp (C * (Real.sqrt ((k : ℝ) / min 1 ε) + 1) *
          Real.log ((k : ℝ) + 2 / min 1 ε + 10) ^ 2) := by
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
    dsimp [L₀]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h : Real.exp 1 ≤ 3 := exp_one_le_three
    have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    have h2e : 2 ≤ 2 / ε_eff := (le_div_iff₀ hε_eff0).mpr (by linarith)
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hexpL₀ : Real.exp L₀ = (k : ℝ) + 2 / ε_eff + 10 := Real.exp_log (by positivity)
  have hpow2_L₀ (c : ℕ) : (2 : ℝ) ^ c ≤ Real.exp ((c : ℝ) * L₀) := by
    calc (2 : ℝ) ^ c ≤ (Real.exp 1) ^ c := pow_le_pow_left₀ (by norm_num) h2_le_exp1 c
      _ = Real.exp c := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp ((c : ℝ) * L₀) :=
          Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg c) (by linarith))
  by_cases hk0 : k = 0
  · subst hk0
    simp only [subexpJuntaQueryBound, ↓reduceIte, Nat.cast_zero, zero_div, Real.sqrt_zero,
      zero_add, mul_one]
    have hlog6_nn : 0 ≤ Real.log (2 / (1 / 3 : ℝ)) := Real.log_nonneg (by norm_num)
    have hlog6 : Real.log (2 / (1 / 3 : ℝ)) ≤ 3 := by
      rw [show (2 : ℝ) / (1 / 3) = 6 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
      exact (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num))
    have he2 : 1 / ε_eff ^ 2 ≤ Real.exp (2 * L₀) := by
      have h1 : 1 / ε_eff ≤ Real.exp L₀ := by
        have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
        rw [hexpL₀]; linarith
      rw [← one_div_pow]
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h8 : (8 : ℝ) ≤ Real.exp (3 * L₀) := (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (hpow2_L₀ 3)
    have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L₀) := Real.one_le_exp (by positivity)
    have hfsc := fourierSampleCount_cast_le_add_one (ε := ε_eff) (δ := 1 / 3) (by positivity)
    have hdiv : 2 * Real.log (2 / (1 / 3 : ℝ)) / ε_eff ^ 2 + 1 ≤ 8 * Real.exp (2 * L₀) := by
      rw [div_eq_mul_one_div]
      have hm := mul_le_mul_of_nonneg_right
        (by linarith only [hlog6] : 2 * Real.log (2 / (1 / 3 : ℝ)) ≤ 6)
        (by positivity : 0 ≤ 1 / ε_eff ^ 2)
      linarith only [hm, he2, h1_2]
    calc (fourierSampleCount ε_eff (1 / 3) : ℝ)
        ≤ 8 * Real.exp (2 * L₀) := by linarith only [hfsc, hdiv]
      _ ≤ Real.exp (3 * L₀) * Real.exp (2 * L₀) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = Real.exp (5 * L₀) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C_big * L₀ ^ 2) :=
          Real.exp_le_exp.mpr (by dsimp [C_big]; nlinarith only [hC₀R, hL₀_ge2])
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    simp only [subexpJuntaQueryBound, hk0, ↓reduceIte]
    set ε₀ := ε_eff / 6
    have hε₀_pos : 0 < ε₀ := by positivity
    have hε₀_le1 : ε₀ ≤ 1 := by dsimp [ε₀]; linarith
    set δ₁ : ℝ := 1 / 20
    obtain ⟨hM_ub, hm_ub, hget_ub⟩ := hpoly k (ε₀ / 2) δ₁ hk1
      (by positivity) (by linarith) (by norm_num) (by norm_num)
    set P := k + Nat.ceil (1 / (ε₀ / 2)) + Nat.ceil (Real.log (1 / δ₁)) + 2
    have hPR : (P : ℝ) ≤ Real.exp (4 * L₀) := by
      have hlog20 : Real.log (1 / δ₁) ≤ 5 := by
        rw [show 1 / δ₁ = 20 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have hc_log : (Nat.ceil (Real.log (1 / δ₁)) : ℝ) ≤ 6 := by
        linarith [(Nat.ceil_lt_add_one (a := Real.log (1 / δ₁))
          (Real.log_nonneg (by dsimp [δ₁]; norm_num))).le]
      have hc_ε : (Nat.ceil (1 / (ε₀ / 2)) : ℝ) ≤ 6 * (2 / ε_eff) + 1 := by
        have heq : 1 / (ε₀ / 2) = 6 * (2 / ε_eff) := by dsimp [ε₀]; ring
        rw [heq]; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (2 / ε_eff))).le]
      have h6 : (6 : ℝ) ≤ Real.exp (3 * L₀) := (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (hpow2_L₀ 3)
      dsimp [P]; push_cast
      have hsum : (k : ℝ) + (Nat.ceil (1 / (ε₀ / 2)) : ℝ) +
          (Nat.ceil (Real.log (1 / δ₁)) : ℝ) + 2 ≤ 6 * Real.exp L₀ := by
        rw [hexpL₀]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact hsum.trans ((mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf))
    have hC₀_exp : (C₀ : ℝ) ≤ Real.exp ((C₀ : ℝ) * L₀) := by
      have : (C₀ : ℝ) ≤ (C₀ : ℝ) * L₀ := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [Real.add_one_le_exp ((C₀ : ℝ) * L₀)]
    set K_c : ℝ := (C₀ : ℝ) + 120
    have hK_pos : 121 ≤ K_c := by dsimp [K_c]; linarith
    have hM_exp : (rawDiscPairs k (ε₀ / 2) : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (rawDiscPairs k (ε₀ / 2) : ℝ) ≤ (C₀ : ℝ) * (P : ℝ) ^ 4 := by exact_mod_cast hM_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 4 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 4)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 16) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    have hm_max_exp : (rawCandCount k (ε₀ / 2) δ₁ : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (rawCandCount k (ε₀ / 2) δ₁ : ℝ) ≤ (C₀ : ℝ) * (P : ℝ) ^ 10 := by exact_mod_cast hm_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 10 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 10)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 40) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    have hget_exp : (getOraclesQueryBound k (ε₀ / 2) δ₁ : ℝ) ≤ Real.exp (K_c * L₀) := by
      calc (getOraclesQueryBound k (ε₀ / 2) δ₁ : ℝ)
          ≤ (C₀ : ℝ) * (P : ℝ) ^ 26 := by exact_mod_cast hget_ub
        _ ≤ Real.exp ((C₀ : ℝ) * L₀) * (Real.exp (4 * L₀)) ^ 26 :=
            mul_le_mul hC₀_exp (pow_le_pow_left₀ (by positivity) hPR 26)
              (by positivity) (by positivity)
        _ = Real.exp (((C₀ : ℝ) + 104) * L₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (K_c * L₀) := Real.exp_le_exp.mpr (by dsimp [K_c]; nlinarith only [hL₀_ge2])
    set S_fac := Real.sqrt ((k : ℝ) / ε_eff) + 1
    have hS_ge1 : 1 ≤ S_fac := by dsimp [S_fac]; linarith [Real.sqrt_nonneg ((k : ℝ) / ε_eff)]
    have hsqrt_ε₀ : Real.sqrt ((k : ℝ) / ε₀) ≤ 3 * Real.sqrt ((k : ℝ) / ε_eff) := by
      have heq : (k : ℝ) / ε₀ = 6 * ((k : ℝ) / ε_eff) := by dsimp [ε₀]; ring
      rw [heq, Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    set κ₁ := max 1 (Nat.ceil (Real.sqrt (ε₀ * (k : ℝ))))
    set ℓ_max := (branchFactor ε₀ + 1) ^ branchDepth k κ₁ δ₁
    have hℓ_pos : 1 ≤ ℓ_max := Nat.one_le_pow _ _ (by positivity)
    have hℓ_exp : (ℓ_max : ℝ) ≤ Real.exp (600 * S_fac * L₀) := by
      have hbr := branchCount_le_exp k κ₁ hε₀_pos hε₀_le1
      dsimp only at hbr
      have hdiv_κ : ((k / κ₁ : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) / ε₀) := by
        have hκ_ge : Real.sqrt (ε₀ * (k : ℝ)) ≤ κ₁ :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h1 : ((k / κ₁ : ℕ) : ℝ) ≤ (k : ℝ) / (κ₁ : ℝ) := by
          rw [le_div_iff₀ (by dsimp [κ₁]; positivity)]
          exact_mod_cast Nat.div_mul_le_self k κ₁
        have h2 : (k : ℝ) / (κ₁ : ℝ) ≤ (k : ℝ) / Real.sqrt (ε₀ * (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hκ_ge
        have h3 : (k : ℝ) / Real.sqrt (ε₀ * (k : ℝ)) = Real.sqrt ((k : ℝ) / ε₀) := by
          have hsq : ((k : ℝ) / Real.sqrt (ε₀ * (k : ℝ))) ^ 2 =
              (Real.sqrt ((k : ℝ) / ε₀)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
          have ha : 0 ≤ (k : ℝ) / Real.sqrt (ε₀ * (k : ℝ)) := by positivity
          have hb : 0 ≤ Real.sqrt ((k : ℝ) / ε₀) := Real.sqrt_nonneg _
          nlinarith only [hsq, sq_nonneg ((k : ℝ) / Real.sqrt (ε₀ * (k : ℝ)) -
            Real.sqrt ((k : ℝ) / ε₀)), ha, hb]
        exact h1.trans (h2.trans_eq h3)
      have hL_ε₀ : Real.log ((k : ℝ) + 2 / ε₀ + 10) ≤ 2 * L₀ := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h6 : (6 : ℝ) ≤ Real.exp L₀ := by
          rw [hexpL₀]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
            show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
        have : (k : ℝ) + 2 / ε₀ + 10 ≤ 6 * Real.exp L₀ := by
          rw [hexpL₀, show 2 / ε₀ = 6 * (2 / ε_eff) by dsimp [ε₀]; ring]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact this.trans ((mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf))
      have hL_nn : 0 ≤ Real.log ((k : ℝ) + 2 / ε₀ + 10) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          show (0 : ℝ) ≤ 2 / ε₀ by positivity])
      exact hbr.trans (Real.exp_le_exp.mpr
        (by dsimp [S_fac]; nlinarith only [hdiv_κ, hsqrt_ε₀, hL_ε₀, hL_nn, hL₀_ge2,
          Real.sqrt_nonneg ((k : ℝ) / ε_eff)]))
    have hKS : 121 ≤ K_c * S_fac := by nlinarith only [hK_pos, hS_ge1]
    have hL₀_sq : 4 ≤ L₀ ^ 2 := by nlinarith only [hL₀_ge2]
    set E_coord : ℝ := 2 * 10 ^ 6 * K_c * S_fac * L₀ ^ 2
    have hEc_ge2 : 2 ≤ E_coord := by
      have : 2 ≤ 2 * 10 ^ 6 * (K_c * S_fac) * L₀ ^ 2 := by nlinarith only [hKS, hL₀_sq]
      dsimp [E_coord]; linarith only [this]
    have hfsc_ε₀ : ((fourierSampleCount ε₀ δ₁ + 1 : ℕ) : ℝ) ≤ Real.exp (20 * L₀) := by
      have hlog40_nn : 0 ≤ Real.log (2 / δ₁) := Real.log_nonneg (by dsimp [δ₁]; norm_num)
      have hlog40 : Real.log (2 / δ₁) ≤ 6 := by
        rw [show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have he2 : 1 / ε₀ ^ 2 ≤ 36 * Real.exp (2 * L₀) := by
        rw [show 1 / ε₀ ^ 2 = 36 * (1 / ε_eff) ^ 2 by dsimp [ε₀]; rw [one_div_pow]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 : 1 / ε_eff ≤ Real.exp L₀ := by
          have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
          rw [hexpL₀]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
      have h512 : (512 : ℝ) ≤ Real.exp (9 * L₀) :=
        (by norm_num : (512 : ℝ) ≤ 2 ^ 9).trans (hpow2_L₀ 9)
      have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L₀) := Real.one_le_exp (by positivity)
      have hfsc := fourierSampleCount_cast_le_add_one (ε := ε₀) (δ := δ₁) (by positivity)
      push_cast
      have hub : (fourierSampleCount ε₀ δ₁ : ℝ) + 1 ≤ 512 * Real.exp (2 * L₀) := by
        rw [div_eq_mul_one_div] at hfsc
        have hm := mul_le_mul_of_nonneg_right hlog40 (by positivity : 0 ≤ 1 / ε₀ ^ 2)
        linarith only [hfsc, hm, he2, h1_2]
      calc (fourierSampleCount ε₀ δ₁ : ℝ) + 1
          ≤ 512 * Real.exp (2 * L₀) := hub
        _ ≤ Real.exp (9 * L₀) * Real.exp (2 * L₀) := mul_le_mul_of_nonneg_right h512 (by positivity)
        _ = Real.exp (11 * L₀) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (20 * L₀) := Real.exp_le_exp.mpr (by linarith)
    set k'_max := pruneRoundCount k (min 2 ε₀) δ₁
    have hk'_exp : (k'_max : ℝ) ≤ Real.exp (18 * L₀) := by
      have hdmn := dmnPrunedCount_le_linear k (by positivity : 0 < 3 * ε₀)
        (by norm_num : (0 : ℝ) < 4 * δ₁)
      have hdmn_eq : dmnPrunedCount k (3 * ε₀) (4 * δ₁) = k'_max := by
        rw [dmnPrunedCount_of_ne_zero hk0 (by dsimp [ε₀]; linarith)]
        dsimp [k'_max]
        rw [show 3 * ε₀ / 3 = ε₀ by ring, show 4 * δ₁ / 4 = δ₁ by ring]
      rw [hdmn_eq] at hdmn
      have hlog40 : max 0 (Real.log (8 / (4 * δ₁))) ≤ 6 := by
        refine max_le (by norm_num) ?_
        rw [show 8 / (4 * δ₁) = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
      have hk'_val : (k'_max : ℝ) ≤ 16384 * ((k : ℝ) * (1 / ε_eff) ^ 2) := by
        calc (k'_max : ℝ)
            ≤ (542 + 540 * max 0 (Real.log (8 / (4 * δ₁)))) * (k : ℝ) / (3 * ε₀) ^ 2 := hdmn
          _ ≤ (542 + 540 * 6) * (k : ℝ) / (ε_eff ^ 2 / 4) := by
              rw [show (3 * ε₀) ^ 2 = ε_eff ^ 2 / 4 by dsimp [ε₀]; ring]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) (by positivity)
          _ ≤ 16384 * ((k : ℝ) * (1 / ε_eff) ^ 2) := by
              rw [div_div_eq_mul_div, one_div_pow, div_eq_mul_inv, one_div,
                ← mul_assoc (16384 : ℝ)]
              exact mul_le_mul_of_nonneg_right
                (by linarith only [hkR] : (542 + 540 * 6) * (k : ℝ) * 4 ≤ 16384 * (k : ℝ))
                (inv_nonneg.mpr (sq_nonneg ε_eff))
      have h16k : (16384 : ℝ) ≤ Real.exp (14 * L₀) :=
        (by norm_num : (16384 : ℝ) = 2 ^ 14).trans_le
          ((hpow2_L₀ 14).trans_eq (by push_cast; rfl))
      have hk_e : (k : ℝ) ≤ Real.exp L₀ := by
        rw [hexpL₀]; linarith [show 0 ≤ 2 / ε_eff by positivity]
      have he2 : (1 / ε_eff) ^ 2 ≤ Real.exp (2 * L₀) := by
        have h1 : 1 / ε_eff ≤ Real.exp L₀ := by
          have : 1 / ε_eff ≤ 2 / ε_eff := div_le_div_of_nonneg_right (by norm_num) hε_eff0.le
          rw [hexpL₀]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
      calc (k'_max : ℝ)
          ≤ 16384 * ((k : ℝ) * (1 / ε_eff) ^ 2) := hk'_val
        _ ≤ Real.exp (14 * L₀) * (Real.exp L₀ * Real.exp (2 * L₀)) :=
            mul_le_mul h16k (mul_le_mul hk_e he2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = Real.exp (17 * L₀) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (18 * L₀) := Real.exp_le_exp.mpr (by linarith only [hL₀_ge2])
    have hcoord_ub (m : ℕ) (hm1 : 1 ≤ m) (hm_le : m ≤ rawCandCount k (ε₀ / 2) δ₁) :
        (subexpCoordQueryBound m k ε₀ : ℝ) ≤ Real.exp E_coord := by
      have hm_exp : (m : ℝ) ≤ Real.exp (K_c * L₀) :=
        (by exact_mod_cast hm_le : (m : ℝ) ≤ _).trans hm_max_exp
      set L_m := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10)
      have hLm_ub : L_m ≤ 2 * K_c * L₀ := by
        dsimp [L_m]; rw [Real.log_le_iff_le_exp (by positivity)]
        have h12 : (12 : ℝ) ≤ Real.exp (K_c * L₀) :=
          (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans ((hpow2_L₀ 4).trans
            (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hK_pos, hL₀_ge2])))
        have h1_K : Real.exp L₀ ≤ Real.exp (K_c * L₀) :=
          Real.exp_le_exp.mpr (by nlinarith only [hK_pos, hL₀_ge2])
        have hsum : (m : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10 ≤ 12 * Real.exp (K_c * L₀) := by
          have : (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10 ≤ 11 * Real.exp L₀ := by
            rw [hexpL₀, show 2 / ε₀ = 6 * (2 / ε_eff) by dsimp [ε₀]; ring,
              show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num]
            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
              show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
          linarith only [hm_exp, this, h1_K]
        exact hsum.trans ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf))
      have hpr_ub : ((k'_max * pruneRoundQueryBound m k ε₀ δ₁ : ℕ) : ℝ) ≤
          Real.exp (300 * K_c * L₀) := by
        have hpr := pruneQueryBound_le_exp (δ := δ₁) hm1 hk1 hε₀_pos hε₀_le1
          (by dsimp [δ₁]; norm_num) (by dsimp [δ₁]; norm_num)
        dsimp only at hpr
        dsimp [L_m] at hLm_ub
        exact hpr.trans (Real.exp_le_exp.mpr (by linarith only [hLm_ub]))
      set δ_p2 := δ₁ / (ℓ_max : ℝ)
      have hδp2_pos : 0 < δ_p2 := by positivity
      have hδp2_le1 : δ_p2 ≤ 1 := (div_le_one (by positivity)).mpr
        (by dsimp [δ₁]; linarith [show (1 : ℝ) ≤ ℓ_max by exact_mod_cast hℓ_pos])
      have hlog_δp2 : Real.log (2 / δ_p2) ≤ 606 * S_fac * L₀ := by
        rw [show 2 / δ_p2 = 40 * (ℓ_max : ℝ) by dsimp [δ_p2, δ₁]; rw [div_div_eq_mul_div]; ring,
          Real.log_le_iff_le_exp (by positivity)]
        have h40 : (40 : ℝ) ≤ Real.exp (6 * S_fac * L₀) :=
          (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans ((hpow2_L₀ 6).trans
            (Real.exp_le_exp.mpr (by push_cast; nlinarith only [hS_ge1, hL₀_ge2])))
        exact (mul_le_mul h40 hℓ_exp (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      have hsup_m' :
          (((Icc 1 k'_max).sup fun m' ↦
            phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ + ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2 : ℕ) :
              ℝ) ≤ Real.exp (10 ^ 6 * S_fac * L₀ ^ 2) := by
        have hnat : ((Icc 1 k'_max).sup fun m' ↦
            phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ + ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2) ≤
            Nat.floor (Real.exp (10 ^ 6 * S_fac * L₀ ^ 2)) := by
          refine Finset.sup_le fun m' hm' ↦ Nat.le_floor ?_
          obtain ⟨hm'1, hm'k'⟩ := mem_Icc.mp hm'
          have hm'_exp : (m' : ℝ) ≤ Real.exp (18 * L₀) :=
            (by exact_mod_cast hm'k' : (m' : ℝ) ≤ _).trans hk'_exp
          have hLm'1 : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10) ≤ 22 * L₀ := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have h12 : (12 : ℝ) ≤ Real.exp (4 * L₀) :=
              (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans
                ((hpow2_L₀ 4).trans_eq (by push_cast; rfl))
            have h1_18 : Real.exp L₀ ≤ Real.exp (18 * L₀) :=
              Real.exp_le_exp.mpr (by linarith only [hL₀_ge2])
            have hsum : (m' : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10 ≤ 12 * Real.exp (18 * L₀) := by
              have : (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10 ≤ 11 * Real.exp L₀ := by
                rw [hexpL₀, show 2 / ε₀ = 6 * (2 / ε_eff) by dsimp [ε₀]; ring,
                  show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num]
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
                  show 2 ≤ 2 / ε_eff from (le_div_iff₀ hε_eff0).mpr (by linarith)]
              linarith only [hm'_exp, this, h1_18]
            exact hsum.trans ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq
              (by rw [← Real.exp_add]; ring_nf))
          have hLm'2 : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 10) ≤ 22 * L₀ :=
            (Real.log_le_log (by positivity) (by dsimp [δ₁]; linarith)).trans hLm'1
          have hLm'2_nn : 0 ≤ Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 10) :=
            Real.log_nonneg (by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m'),
              (Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε₀ by positivity])
          have hp1 := claim_phase_one_query_complexity (δ := δ₁) hm'1 hk1 hε₀_pos hε₀_le1
            (by dsimp [δ₁]; norm_num) (by dsimp [δ₁]; norm_num)
          dsimp only at hp1
          have hlog40 : Real.log (2 / δ₁) ≤ 6 := by
            rw [show 2 / δ₁ = 40 by dsimp [δ₁]; norm_num, Real.log_le_iff_le_exp (by norm_num)]
            exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
              ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
                (by rw [← Real.exp_nat_mul]; norm_num))
          have hp1_ub : (phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ : ℝ) ≤
              Real.exp (10 ^ 5 * S_fac * L₀ ^ 2) := by
            have hLm'1_nn : 0 ≤ Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10) :=
              Real.log_nonneg (by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m'),
                (Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε₀ by positivity,
                show (0 : ℝ) ≤ 2 / δ₁ by positivity])
            have hf1 : 450 * (Real.sqrt ((k : ℝ) / ε₀) + Real.log (2 / δ₁) + 1) ≤
                3150 * S_fac := by
              dsimp [S_fac]
              linarith only [hsqrt_ε₀, hlog40, Real.sqrt_nonneg ((k : ℝ) / ε_eff)]
            have hf2 : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 2 / δ₁ + 10) ≤ 22 * L₀ ^ 2 := by
              nlinarith only [hLm'1, hL₀_ge2]
            have hmul := mul_le_mul hf1 hf2 hLm'1_nn (by positivity)
            exact hp1.trans (Real.exp_le_exp.mpr
              (by have hSL2 : 0 ≤ S_fac * L₀ ^ 2 := by positivity
                  linarith only [hmul, hSL2]))
          have hp2 := phaseTwoQueryBound_le_exp hm'1 hk1 hε₀_pos hε₀_le1 hδp2_pos hδp2_le1
          dsimp only at hp2
          have hp2_ub : ((ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2 : ℕ) : ℝ) ≤
              Real.exp (9 * 10 ^ 5 * S_fac * L₀ ^ 2) := by
            rw [Nat.cast_mul]
            have hsq_L : Real.log ((m' : ℝ) + (k : ℝ) + 2 / ε₀ + 10) ^ 2 ≤ 484 * L₀ ^ 2 := by
              nlinarith only [hLm'2, hLm'2_nn, hL₀_ge2]
            have hp2' : (phaseTwoQueryBound m' k ε₀ δ_p2 : ℝ) ≤
                Real.exp (8 * 10 ^ 5 * S_fac * L₀ ^ 2) := by
              have ht1 : 2 * Real.log (2 / δ_p2) ≤ 1212 * S_fac * L₀ ^ 2 := by
                have hSL : 0 ≤ S_fac * L₀ := by positivity
                nlinarith only [hlog_δp2, hSL, hL₀_ge2]
              have ht2a : 150 * (Real.sqrt ((k : ℝ) / ε₀) + 1) ≤ 450 * S_fac := by
                dsimp [S_fac]
                linarith only [hsqrt_ε₀, Real.sqrt_nonneg ((k : ℝ) / ε_eff)]
              have ht2 := mul_le_mul ht2a hsq_L (sq_nonneg _) (by positivity)
              exact hp2.trans (Real.exp_le_exp.mpr
                (by have hSL2 : 0 ≤ S_fac * L₀ ^ 2 := by positivity
                    linarith only [ht1, ht2, hSL2]))
            have hadd_p2 : 600 * S_fac * L₀ + 8 * 10 ^ 5 * S_fac * L₀ ^ 2 ≤
                9 * 10 ^ 5 * S_fac * L₀ ^ 2 := by
              have hSL : 0 ≤ S_fac * L₀ := by positivity
              nlinarith only [hSL, hL₀_ge2]
            exact (mul_le_mul hℓ_exp hp2' (by positivity) (by positivity)).trans
              (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hadd_p2)
          rw [Nat.cast_add]
          have h2e : (2 : ℝ) ≤ Real.exp (10 ^ 5 * S_fac * L₀ ^ 2) :=
            h2_le_exp1.trans (Real.exp_le_exp.mpr (by nlinarith only [hS_ge1, hL₀_sq]))
          have hle9 : Real.exp (10 ^ 5 * S_fac * L₀ ^ 2) ≤
              Real.exp (9 * 10 ^ 5 * S_fac * L₀ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith only [hS_ge1, hL₀_sq])
          calc (phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ : ℝ) +
                ((ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2 : ℕ) : ℝ)
              ≤ 2 * Real.exp (9 * 10 ^ 5 * S_fac * L₀ ^ 2) := by
                linarith only [hp1_ub, hp2_ub, hle9]
            _ ≤ Real.exp (10 ^ 5 * S_fac * L₀ ^ 2) * Real.exp (9 * 10 ^ 5 * S_fac * L₀ ^ 2) :=
                mul_le_mul_of_nonneg_right h2e (by positivity)
            _ = Real.exp (10 ^ 6 * S_fac * L₀ ^ 2) := by rw [← Real.exp_add]; ring_nf
        exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      change ((k'_max * pruneRoundQueryBound m k ε₀ δ₁ +
          max (fourierSampleCount ε₀ δ₁ + 1)
            ((Icc 1 k'_max).sup fun m' ↦
              phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ +
                ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add, Nat.cast_max]
      have hmax_le : max ((fourierSampleCount ε₀ δ₁ + 1 : ℕ) : ℝ) _ ≤
          Real.exp (10 ^ 6 * S_fac * L₀ ^ 2) :=
        max_le (hfsc_ε₀.trans (Real.exp_le_exp.mpr
          (by have : 1 ≤ S_fac * L₀ := by nlinarith only [hS_ge1, hL₀_ge2]
              nlinarith only [this, hL₀_ge2]))) hsup_m'
      have hpr' : ((k'_max * pruneRoundQueryBound m k ε₀ δ₁ : ℕ) : ℝ) ≤
          Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) :=
        hpr_ub.trans (Real.exp_le_exp.mpr
          (by have : K_c ≤ K_c * S_fac := le_mul_of_one_le_right (by positivity) hS_ge1
              have hKL : 0 ≤ K_c * L₀ := by positivity
              nlinarith only [this, hKL, hL₀_ge2, hKS]))
      have hm'2 : Real.exp (10 ^ 6 * S_fac * L₀ ^ 2) ≤
          Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) :=
        Real.exp_le_exp.mpr
          (by have hSL2 : 0 ≤ S_fac * L₀ ^ 2 := by positivity
              nlinarith only [hK_pos, hSL2])
      have h2e : (2 : ℝ) ≤ Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) :=
        h2_le_exp1.trans (Real.exp_le_exp.mpr
          (by have : 2 ≤ 10 ^ 6 * (K_c * S_fac) * L₀ ^ 2 := by nlinarith only [hKS, hL₀_sq]
              linarith only [this]))
      calc ((k'_max * pruneRoundQueryBound m k ε₀ δ₁ : ℕ) : ℝ) + _
          ≤ 2 * Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) := by linarith only [hpr', hmax_le, hm'2]
        _ ≤ Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) *
              Real.exp (10 ^ 6 * K_c * S_fac * L₀ ^ 2) :=
            mul_le_mul_of_nonneg_right h2e (by positivity)
        _ = Real.exp E_coord := by dsimp [E_coord]; rw [← Real.exp_add]; ring_nf
    -- Now bound `q_sim_max` and sum with `getOraclesQueryBound`:
    have hKL_le_Ec : K_c * L₀ ≤ E_coord := by
      dsimp [E_coord]
      have hKL : 0 ≤ K_c * L₀ := by positivity
      have hSL : 2 ≤ S_fac * L₀ := by nlinarith only [hS_ge1, hL₀_ge2]
      nlinarith only [hKL, hSL]
    have hM_ec : (rawDiscPairs k (ε₀ / 2) : ℝ) ≤ Real.exp E_coord :=
      hM_exp.trans (Real.exp_le_exp.mpr hKL_le_Ec)
    have hsim_sup :
        (((Icc 1 (rawCandCount k (ε₀ / 2) δ₁)).sup fun m ↦
          let q_c := subexpCoordQueryBound m k ε₀
          q_c * (4 * rawDiscPairs k (ε₀ / 2) * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))) : ℕ) :
            ℝ) ≤ Real.exp (12 * E_coord) := by
      have hnat : ((Icc 1 (rawCandCount k (ε₀ / 2) δ₁)).sup fun m ↦
          let q_c := subexpCoordQueryBound m k ε₀
          q_c * (4 * rawDiscPairs k (ε₀ / 2) * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ)))) ≤
          Nat.floor (Real.exp (12 * E_coord)) := by
        refine Finset.sup_le fun m hm ↦ Nat.le_floor ?_
        obtain ⟨hm1, hm_le⟩ := mem_Icc.mp hm
        exact simBoostProduct_le_exp hEc_ge2 (hcoord_ub m hm1 hm_le) hM_ec
      exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_add, Nat.cast_max]
    have hfsc0 : (fourierSampleCount ε₀ δ₁ : ℝ) ≤ Real.exp (12 * E_coord) :=
      (by exact_mod_cast Nat.le_succ _ : (fourierSampleCount ε₀ δ₁ : ℝ) ≤
        (fourierSampleCount ε₀ δ₁ + 1 : ℕ)).trans
        (hfsc_ε₀.trans (Real.exp_le_exp.mpr
          (by have : 20 * L₀ ≤ K_c * L₀ := by nlinarith only [hK_pos, hL₀_ge2]
              linarith only [this, hKL_le_Ec, hEc_ge2])))
    have hmax_sim : max (fourierSampleCount ε₀ δ₁ : ℝ) _ ≤ Real.exp (12 * E_coord) :=
      max_le hfsc0 hsim_sup
    have hget12 : (getOraclesQueryBound k (ε₀ / 2) δ₁ : ℝ) ≤ Real.exp (12 * E_coord) :=
      hget_exp.trans (Real.exp_le_exp.mpr (by linarith only [hKL_le_Ec, hEc_ge2]))
    have h2e : (2 : ℝ) ≤ Real.exp (12 * E_coord) :=
      h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith only [hEc_ge2]))
    calc (getOraclesQueryBound k (ε₀ / 2) δ₁ : ℝ) + max _ _
        ≤ 2 * Real.exp (12 * E_coord) := by linarith only [hget12, hmax_sim]
      _ ≤ Real.exp (12 * E_coord) * Real.exp (12 * E_coord) :=
          mul_le_mul_of_nonneg_right h2e (by positivity)
      _ = Real.exp (24 * E_coord) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C_big * S_fac * L₀ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hCK : 24 * (2 * 10 ^ 6 * K_c) ≤ C_big := by dsimp [C_big, K_c]; linarith only [hC₀R]
          have hSL2 : 0 ≤ S_fac * L₀ ^ 2 := by positivity
          dsimp [E_coord]
          nlinarith only [hCK, hSL2]

/-- Theorem 1.2 (`theorem:main-result`, `main-no-comments.tex:155-159,1372-1396`): for every
`k : ℕ`, Boolean function `f : (ι → Bool) → Bool`, and `0 < ε`, `algSubexpJuntaDist k ε` uses at
most `subexpJuntaQueryBound k ε` adaptive black-box queries ($2^{\tilde{O}(\sqrt{k/\varepsilon})}$,
independent of `Fintype.card ι`; see `subexpJuntaQueryBound_le_exp`) and estimates
`distToClass f (juntas ι k)` within additive error `ε` with probability at least `2 / 3` (failure
probability at most `1 / 3`). -/
public theorem theorem_main_result {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) :
    ProbOracleComp.IsQueryBounded (algSubexpJuntaDist (ι := ι) k ε)
        (subexpJuntaQueryBound k ε) ∧
      ((evalQueryAlg (algSubexpJuntaDist k ε) f).toOuterMeasure
        {d : ℝ | ε ≤ |d - distToClass f (juntas ι k)|}).toReal ≤ 1 / 3 := by
  set F := toRealSign f
  set ε_eff := min 1 ε
  have hε_eff0 : 0 < ε_eff := lt_min zero_lt_one hε
  have hε_eff_le : ε_eff ≤ ε := min_le_right 1 ε
  have hfc_empty_le1 : |fourierCoeff F ∅| ≤ 1 := by
    rw [fourierCoeff_empty]
    exact (abs_expect_le _ _).trans
      ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp))
  have hclamp_zero_err (est : ℝ) {η : ℝ} (hη : |est - fourierCoeff F ∅| < η) :
      |(1 - min 1 |est|) / 2 - (1 - |fourierCoeff F ∅|) / 2| < η := by
    have h1 : |min 1 |est| - (|fourierCoeff F ∅|)| ≤ |est - fourierCoeff F ∅| := by
      rcases le_total |est| 1 with hle1 | hge1
      · rw [min_eq_right hle1]; exact abs_abs_sub_abs_le _ _
      · rw [min_eq_left hge1, abs_of_nonneg (by linarith)]
        linarith [abs_sub_abs_le_abs_sub est (fourierCoeff F ∅)]
    have h2 : |(1 - min 1 |est|) / 2 - (1 - |fourierCoeff F ∅|) / 2| =
        |min 1 |est| - (|fourierCoeff F ∅|)| / 2 := by
      rw [show (1 - min 1 |est|) / 2 - (1 - |fourierCoeff F ∅|) / 2 =
        -(min 1 |est| - |fourierCoeff F ∅|) / 2 by ring, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (min 1 |est| - |fourierCoeff F ∅|)]
  by_cases hk0 : k = 0
  · subst hk0
    dsimp [algSubexpJuntaDist, subexpJuntaQueryBound]
    obtain ⟨hq_e, hprob_e⟩ := claim_estimate_fourier_bool f ∅ hε_eff0
      (by norm_num : (0 : ℝ) < 1 / 3) le_rfl
    refine ⟨isQueryBounded_map _ hq_e, ?_⟩
    simp only [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ hprob_e
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun r hbad ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
    by_contra hlt_e
    push Not at hlt_e
    have hd0 : distToClass f (juntas ι 0) = (1 - |fourierCoeff F ∅|) / 2 := by
      rw [distToClass_eq_of_nonempty f (juntas_nonempty 0), corrWithClass_juntas_zero]
    rw [hd0] at hbad
    linarith [hclamp_zero_err r hlt_e]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    dsimp [algSubexpJuntaDist, subexpJuntaQueryBound]
    rw [ite_eq_right hk0, ite_eq_right hk0]
    set ε₀ := ε_eff / 6
    have hε₀_pos : 0 < ε₀ := by positivity
    set δ₁ : ℝ := 1 / 20
    have hδ₁_pos : 0 < δ₁ := by norm_num
    set m_max := rawCandCount k (ε₀ / 2) δ₁
    set M_pairs := rawDiscPairs k (ε₀ / 2)
    set k'_max := pruneRoundCount k (min 2 ε₀) δ₁
    set κ₁ := max 1 (Nat.ceil (Real.sqrt (ε₀ * (k : ℝ))))
    set ℓ_max := (branchFactor ε₀ + 1) ^ branchDepth k κ₁ δ₁
    have hℓ_pos : 1 ≤ ℓ_max := Nat.one_le_pow _ _ (by positivity)
    set δ_p2 := δ₁ / (ℓ_max : ℝ)
    have hδp2_pos : 0 < δ_p2 := by positivity
    -- 1. Standalone query bound for `P_coord` at any `m`:
    let P_coord_fn (m : ℕ) : WithCoordAlg ι m ℝ :=
      algReduceOracles m k ε₀ δ₁ >>= fun chosen ↦
        if #chosen = 0 then
          let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
            fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
          (fun est ↦ (1 - min 1 |est|) / 2) <$>
            estimateFourierBounded U0 ∅ (fourierSampleCount ε₀ δ₁)
        else if #chosen ≤ k'_max then
          reindexCoordAlg (chosen.orderEmbOfFin rfl)
            (algPhaseOneBranch #chosen k κ₁ ε₀ δ₁ >>= fun L ↦
              if #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
                (fun xs ↦
                  (1 - max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) / 2) <$>
                  listMapM (fun B_idx ↦ algPhaseTwo #chosen k B_idx ε₀ δ_p2) L.toList
              else pure 0)
        else pure 0
    have hU0_spec (m : ℕ) (jFn_m : Fin m → ι) :
        let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
          fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
        ProbOracleComp.IsQueryBounded
            ((fun est ↦ (1 - min 1 |est|) / 2) <$>
              estimateFourierBounded U0 ∅ (fourierSampleCount ε₀ δ₁))
            (fourierSampleCount ε₀ δ₁ + 1) ∧
          ((evalWithCoord
              ((fun est ↦ (1 - min 1 |est|) / 2) <$>
                estimateFourierBounded U0 ∅ (fourierSampleCount ε₀ δ₁)) f jFn_m).toOuterMeasure
            {d : ℝ | ε₀ ≤ |d - (1 - |fourierCoeff F ∅|) / 2|}).toReal ≤ δ₁ := by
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
      have hest := claim_estimate_fourier_bounded hU0_alg hU0_q ∅ hε₀_pos hδ₁_pos le_rfl
      refine ⟨(isQueryBounded_map _ hest.1).mono (by omega), ?_⟩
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
      linarith [hclamp_zero_err est hlt_e]
    have hP_inner_q (m' : ℕ) :
        ProbOracleComp.IsQueryBounded
          (algPhaseOneBranch (ι := ι) m' k κ₁ ε₀ δ₁ >>= fun L ↦
            if #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k then
              (fun xs ↦
                (1 - max 0 (min 1 (argmaxWithDefault Prod.snd (∅, 0) xs).2)) / 2) <$>
                listMapM (fun B_idx ↦ algPhaseTwo (ι := ι) m' k B_idx ε₀ δ_p2) L.toList
            else pure 0)
          (phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ + ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2) := by
      refine (algPhaseOneBranch_query_and_invariants (ι := ι) m' k κ₁ ε₀ δ₁).1.bind fun L ↦ ?_
      split_ifs with hL
      · have hp2_q (B_idx : Finset (Fin m')) (_hB : B_idx ∈ L.toList) :
            ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m' k B_idx ε₀ δ_p2)
              (phaseTwoQueryBound m' k ε₀ δ_p2) := isQueryBounded_algPhaseTwo m' k B_idx ε₀ δ_p2
        have hlen_L : L.toList.length ≤ ℓ_max := by rw [Finset.length_toList]; exact hL.1
        exact isQueryBounded_map _
          ((isQueryBounded_listMapM hp2_q).mono (Nat.mul_le_mul_right _ hlen_L))
      · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    have hP_coord_q (m : ℕ) :
        ProbOracleComp.IsQueryBounded (P_coord_fn m) (subexpCoordQueryBound m k ε₀) := by
      dsimp only [P_coord_fn]
      refine (algReduceOracles_query_and_card (ι := ι) m k hε₀_pos hδ₁_pos).1.bind fun chosen ↦ ?_
      by_cases hc0 : #chosen = 0
      · simp only [hc0, ↓reduceIte]
        have hU0_q (x : Fin 0 → Bool) :
            ProbOracleComp.IsQueryBounded
              ((fun _ : Fin 0 → Bool ↦ sampleUniform (ι → Bool) >>= queryFnCoord (m :=
                m)) x) 1 := by
          simpa using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
            isQueryBounded_queryFnCoord y
        have hest := isQueryBounded_estimateFourierBounded hU0_q ∅ (fourierSampleCount ε₀ δ₁)
        exact (isQueryBounded_map _ hest).mono
          ((by omega : fourierSampleCount ε₀ δ₁ * 1 ≤ fourierSampleCount ε₀ δ₁ + 1).trans
            (le_max_left _ _))
      · simp only [hc0, ↓reduceIte]
        split_ifs with hc
        · have hm'1 : 1 ≤ #chosen := Nat.pos_of_ne_zero hc0
          exact (isQueryBounded_reindexCoordAlg _ (hP_inner_q #chosen)).mono
            ((Finset.le_sup (f := fun m' ↦
                phaseOneTreeQueryBound m' k κ₁ ε₀ δ₁ + ℓ_max * phaseTwoQueryBound m' k ε₀ δ_p2)
              (mem_Icc.mpr ⟨hm'1, hc⟩)).trans (le_max_right _ _))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    -- 2. Total black-box query bound:
    obtain ⟨hq_ora, hprob_ora⟩ := corollary_get_oracles hk1 f
      (by positivity : 0 < ε₀ / 2) (by norm_num : (0 : ℝ) < 1 / 10) hδ₁_pos
    let qSimFn (m : ℕ) : ℕ :=
      let q_c := subexpCoordQueryBound m k ε₀
      q_c * (4 * M_pairs * boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ)))
    have htot_q :
        ProbOracleComp.IsQueryBounded
          (getApproxOracles (ι := ι) k (ε₀ / 2) (1 / 10) δ₁ >>= fun descs ↦
            if descs.length = 0 then
              (fun r ↦ (1 - min 1 |r|) / 2) <$> estimateFourierBool ∅ (fourierSampleCount ε₀ δ₁)
            else if descs.length ≤ m_max ∧
                ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
              let q_c := subexpCoordQueryBound descs.length k ε₀
              let R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
              simulateExactOracles descs.get R_sim (P_coord_fn descs.length)
            else pure 0)
          (getOraclesQueryBound k (ε₀ / 2) δ₁ +
            max (fourierSampleCount ε₀ δ₁) ((Icc 1 m_max).sup qSimFn)) := by
      refine hq_ora.bind fun descs ↦ ?_
      by_cases hempty : descs.length = 0
      · simp only [hempty, ↓reduceIte]
        exact (isQueryBounded_map _ (claim_estimate_fourier_bool f ∅ hε₀_pos hδ₁_pos le_rfl).1).mono
          (le_max_left _ _)
      · simp only [hempty, ↓reduceIte]
        split_ifs with hok
        · have hm1 : 1 ≤ descs.length := Nat.pos_of_ne_zero hempty
          have hM1 : 1 ≤ M_pairs := le_max_left 1 _
          set q_c := subexpCoordQueryBound descs.length k ε₀
          set R_sim := boostReps (3 / 10) (δ₁ / max 1 (q_c : ℝ))
          have hR1 : 1 ≤ R_sim := boostReps_pos _ _
          exact (isQueryBounded_simulateExactOracles hM1 hok.2 hR1
            (hP_coord_q descs.length)).mono
            ((Finset.le_sup (f := qSimFn) (mem_Icc.mpr ⟨hm1, hok.1⟩)).trans (le_max_right _ _))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
    refine ⟨htot_q, ?_⟩
    -- 3. Five-stage failure probability union bound (`5 * (1 / 20) = 1 / 4 ≤ 1 / 3`):
    let TargetBad : Set ℝ := {d : ℝ | ε ≤ |d - distToClass f (juntas ι k)|}
    let GoodDescs : Set (List (OracleDesc ι)) :=
      {descs | ValidOracleDescs f k (ε₀ / 2) (1 / 10) δ₁ descs}
    simp only [evalQueryAlg_bind]
    refine (toOuterMeasure_bind_le_add _ _ GoodDescs TargetBad
      hprob_ora (by norm_num : (0 : ℝ) ≤ 4 * δ₁) fun descs hdescs ↦ ?_).trans
      (by dsimp [δ₁]; norm_num)
    obtain ⟨hlen, S, jFn, hinj, himg, hcov, hr_props, _⟩ := hdescs
    have hd_S := distToClass_juntasOn_sub_le hk1 f (by positivity : 0 ≤ ε₀ / 2) hcov
    by_cases hempty : descs.length = 0
    · rw [ite_eq_left hempty]
      have hS_emp : S = ∅ := by
        rw [← himg]
        exact card_eq_zero.mp (by rw [card_image_of_injective univ hinj, card_univ,
          Fintype.card_fin, hempty])
      rw [hS_emp, juntasOn_eq_juntasSub_of_card_le (by simp)] at hd_S
      have hd_emp : distToClass f (juntasSub (∅ : Finset ι)) = (1 - |fourierCoeff F ∅|) / 2 := by
        rw [distToClass_eq_of_nonempty f (juntasSub_nonempty ∅),
          (claim_maximum_correlation_junta F ∅).2.2]
        simp_rw [projAvg_empty F, expect_const univ_nonempty]
      obtain ⟨_, hp_e⟩ := claim_estimate_fourier_bool f ∅ hε₀_pos hδ₁_pos le_rfl
      simp only [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
      refine (le_trans ?_ hp_e).trans (by dsimp [δ₁]; norm_num)
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun r hbad ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, TargetBad] at hbad ⊢
      by_contra hlt_e; push Not at hlt_e
      have h1 := hclamp_zero_err r hlt_e
      rw [← hd_emp] at h1
      have htri := abs_add_le
        ((1 - min 1 |r|) / 2 - distToClass f (juntasSub ∅))
        (distToClass f (juntasSub ∅) - distToClass f (juntas ι k))
      rw [sub_add_sub_cancel] at htri
      have hd_S_le : |distToClass f (juntasSub ∅) - distToClass f (juntas ι k)| ≤ ε₀ / 2 := hd_S
      dsimp [ε₀] at h1 hd_S_le
      linarith
    · rw [ite_eq_right hempty]
      split_ifs with hok
      swap
      · exact absurd ⟨hlen, fun r ↦ by simpa using ((hr_props r).1).le⟩ hok
      set q_c := subexpCoordQueryBound descs.length k ε₀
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
      have hcoord_corr : corrWithClass F (juntas ι k) - corrWithClass F (juntasOn S k) ≤ ε₀ := by
        have hd1 := distToClass_eq_of_nonempty f (juntasOn_nonempty S k)
        have hd2 := distToClass_eq_of_nonempty f (juntas_nonempty k)
        linarith [(abs_le.mp hd_S).2]
      have hred_prob := (lemma_dmn_improvement_correctness k f hinj hε₀_pos hδ₁_pos).2
      let GoodChosen : Set (Finset (Fin descs.length)) :=
        {chosen | #chosen ≤ k'_max ∧
          corrWithClass F (juntasOn (univ.image jFn) k) -
            corrWithClass F (juntasOn (chosen.image jFn) k) ≤ ε₀}
      have hideal_le :
          ((evalWithCoord (P_coord_fn descs.length) f jFn).toOuterMeasure TargetBad).toReal ≤
            3 * δ₁ := by
        dsimp [P_coord_fn]
        rw [evalWithCoord_bind, show 3 * δ₁ = δ₁ + 2 * δ₁ by ring]
        refine toOuterMeasure_bind_le_add _ _ GoodChosen TargetBad
          hred_prob (by positivity) fun chosen ⟨hc_card, hcorr_loss⟩ ↦ ?_
        rw [himg] at hcorr_loss
        by_cases hc0 : #chosen = 0
        · rw [ite_eq_left hc0]
          have hc_emp : chosen.image jFn = ∅ := by simp [card_eq_zero.mp hc0]
          rw [hc_emp,
            juntasOn_eq_juntasSub_of_card_le (U := (∅ : Finset ι)) (by simp)] at hcorr_loss
          have hc_emp_val : corrWithClass F (juntasSub (∅ : Finset ι)) = |fourierCoeff F ∅| := by
            rw [(claim_maximum_correlation_junta F ∅).2.2]
            simp_rw [projAvg_empty F, expect_const univ_nonempty]
          have hsp0 := (hU0_spec descs.length jFn).2
          refine (le_trans ?_ hsp0).trans (by dsimp [δ₁]; norm_num)
          refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono fun d hbad ↦ ?_)
          simp only [Set.mem_ofPred_eq, TargetBad] at hbad ⊢
          by_contra hlt_d; push Not at hlt_d
          have hle_k : |fourierCoeff F ∅| ≤ corrWithClass F (juntas ι k) := by
            rw [← corrWithClass_juntas_zero]
            have hsub : juntas ι 0 ⊆ juntas ι k :=
              fun g ⟨T, hT, hg⟩ ↦ ⟨T, hT.trans (Nat.zero_le k), hg⟩
            exact csSup_le_csSup (Set.Finite.bddAbove ((Set.toFinite _).image _))
              ((juntas_nonempty 0).image _) (Set.image_mono hsub)
          have hge_k : corrWithClass F (juntas ι k) - 2 * ε₀ ≤ |fourierCoeff F ∅| := by
            rw [← hc_emp_val]; linarith
          have hd_k := distToClass_eq_of_nonempty f (juntas_nonempty k)
          have hdist_diff : |(1 - |fourierCoeff F ∅|) / 2 - distToClass f (juntas ι k)| ≤ ε₀ := by
            rw [hd_k]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have htri := abs_add_le (d - (1 - |fourierCoeff F ∅|) / 2)
            ((1 - |fourierCoeff F ∅|) / 2 - distToClass f (juntas ι k))
          rw [sub_add_sub_cancel] at htri
          dsimp [ε₀] at hlt_d hdist_diff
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
          set S' := chosen.image jFn
          -- Pick optimal `k`-junta `T₁ ⊆ S'` (`#T₁ ≤ k`):
          obtain ⟨g₁, hg₁_mem, hg₁_max⟩ := Set.Finite.exists_maximalFor
            (fun g ↦ corr F (toRealSign g)) (juntasOn S' k) (Set.toFinite _)
              (juntasOn_nonempty S' k)
          have hsup_S' : corrWithClass F (juntasOn S' k) ≤ corr F (toRealSign g₁) := by
            refine csSup_le ((juntasOn_nonempty S' k).image _) ?_
            rintro _ ⟨g, hg, rfl⟩
            by_contra hlt
            exact not_lt.mpr (hg₁_max hg (le_of_not_ge hlt)) (lt_of_not_ge hlt)
          obtain ⟨T₁, hT₁_S', hT₁_k, hg₁_dep⟩ := hg₁_mem
          have hT₁_corr : corrWithClass F (juntas ι k) - 2 * ε₀ ≤
            corrWithClass F (juntasSub T₁) := by
            have hle_sub : corr F (toRealSign g₁) ≤ corrWithClass F (juntasSub T₁) :=
              le_csSup (Set.Finite.bddAbove ((Set.toFinite _).image _)) ⟨g₁, hg₁_dep, rfl⟩
            linarith
          have hT₁_img : T₁ ⊆ univ.image jFn' := by rwa [himg']
          have hκ1 : 1 ≤ κ₁ := le_max_left 1 _
          have hp1_prob := (lemma_phase_one_correctness hκ1 f hinj' hT₁_img hT₁_k hε₀_pos hδ₁_pos).2
          let GoodL : Set (Finset (Finset (Fin #chosen))) :=
            {L | #L ≤ ℓ_max ∧ (∀ B_idx ∈ L, #B_idx ≤ k) ∧
              ∃ B_idx ∈ L, B_idx.image jFn' ⊆ T₁ ∧
                (𝔼 z : ι → Bool,
                  ∑ S₀ with S₀ ⊆ T₁ \ B_idx.image jFn' ∧ κ₁ ≤ #S₀,
                    fourierCoeff (restrictOn (B_idx.image jFn') z F) S₀ ^ 2) ≤ ε₀ ^ 2 / 4}
          rw [evalWithCoord_bind, show 2 * δ₁ = δ₁ + δ₁ by ring]
          refine toOuterMeasure_bind_le_add _ _ GoodL TargetBad
            hp1_prob hδ₁_pos.le fun L ⟨hL_card, hL_k, B₀, hB₀_L, hB₀_T₁, hB₀_mass⟩ ↦ ?_
          have hL_ok : #L ≤ ℓ_max ∧ ∀ B_idx ∈ L, #B_idx ≤ k := ⟨hL_card, hL_k⟩
          rw [ite_eq_left hL_ok]
          simp only [evalWithCoord_map, PMF.toOuterMeasure_map_apply]
          let GoodBr (B_idx : Finset (Fin #chosen)) : Set (Finset (Fin #chosen) × ℝ) :=
            {uc | B_idx ⊆ uc.1 ∧ #uc.1 ≤ k ∧
              uc.2 ≤ corrWithClass F (juntasSub (uc.1.image jFn')) + 2 * ε₀ ∧
              ∀ T : Finset ι, B_idx.image jFn' ⊆ T → T ⊆ univ.image jFn' → #T ≤ k →
                (𝔼 z : ι → Bool,
                  ∑ S₀ with S₀ ⊆ T \ B_idx.image jFn' ∧ κ₁ ≤ #S₀,
                    fourierCoeff (restrictOn (B_idx.image jFn') z F) S₀ ^ 2) ≤ ε₀ ^ 2 / 4 →
                corrWithClass F (juntasSub T) - (16 / 5) * ε₀ ≤ uc.2}
          have hBr_prob (B_idx : Finset (Fin #chosen)) (hB : B_idx ∈ L.toList) :
              ((evalWithCoord (algPhaseTwo #chosen k B_idx ε₀ δ_p2) f jFn').toOuterMeasure
                (GoodBr B_idx)ᶜ).toReal ≤ δ_p2 :=
            (lemma_phase_two_correctness f hinj' (hL_k B_idx (Finset.mem_toList.mp hB))
              hε₀_pos hδp2_pos).2
          have hlist_prob := toOuterMeasure_listMapM_compl_le
            (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn'))
            (fun B_idx ↦ algPhaseTwo #chosen k B_idx ε₀ δ_p2) GoodBr hδp2_pos.le L.toList hBr_prob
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
          set c_best := (argmaxWithDefault Prod.snd (∅, (0 : ℝ)) xs).2
          have hc_bounds := (juntas_corr_and_dist_bounds f k).1
          -- Upper bound `c_best ≤ corrWithClass F (juntas ι k) + 2 * ε₀`:
          have hc_ub : c_best ≤ corrWithClass F (juntas ι k) + 2 * ε₀ := by
            rw [hval_eq]
            rcases hmem_or with heq0 | hmem_xs
            · rw [heq0]; dsimp; linarith [hc_bounds.1]
            · obtain ⟨B_idx, _, _, hUk, hub_u, _⟩ := forall₂_mem_right hfor2 _ hmem_xs
              have hsub_jk : juntasSub ((argmaxWithDefault Prod.snd (∅, 0) xs).1.1.image jFn') ⊆
                  juntas ι k := fun g hg ↦
                ⟨_, (card_image_le).trans hUk, hg⟩
              have hle_jk :
                  corrWithClass F (juntasSub ((argmaxWithDefault Prod.snd (∅,
                    0) xs).1.1.image jFn')) ≤
                    corrWithClass F (juntas ι k) :=
                csSup_le_csSup (Set.Finite.bddAbove ((Set.toFinite _).image _))
                  ((juntasSub_nonempty _).image _) (Set.image_mono hsub_jk)
              linarith
          -- Lower bound `corrWithClass F (juntas ι k) - (26 / 5) * ε₀ ≤ c_best`:
          have hc_lb : corrWithClass F (juntas ι k) - (26 / 5) * ε₀ ≤ c_best := by
            obtain ⟨uc₀, huc₀_xs, _, _, _, hlb₀⟩ :=
              forall₂_mem_left hfor2 B₀ (Finset.mem_toList.mpr hB₀_L)
            have h1 := hlb₀ T₁ hB₀_T₁ hT₁_img hT₁_k hB₀_mass
            have h2 := hmax_all uc₀ huc₀_xs
            linarith
          -- Clamp `c_cl := max 0 (min 1 c_best)` is closer to `corrWithClass F (juntas ι k) ∈ [0,
          -- 1]`:
          set c_cl := max 0 (min 1 c_best)
          have hcl_ub : c_cl ≤ corrWithClass F (juntas ι k) + 2 * ε₀ := by
            dsimp [c_cl]
            exact max_le (by linarith [hc_bounds.1]) ((min_le_right 1 c_best).trans hc_ub)
          have hcl_lb : corrWithClass F (juntas ι k) - (26 / 5) * ε₀ ≤ c_cl := by
            dsimp [c_cl]
            exact le_trans (le_min (by linarith [hc_bounds.2]) hc_lb) (le_max_right 0 _)
          have hd_k := distToClass_eq_of_nonempty f (juntas_nonempty k)
          have hdist_lt : |(1 - c_cl) / 2 - distToClass f (juntas ι k)| < ε := by
            rw [hd_k]
            have habs : |(1 - c_cl) / 2 - (1 - corrWithClass F (juntas ι k)) / 2| ≤
                (13 / 5) * ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
            dsimp [ε₀] at habs
            linarith
          linarith
      have hsum_le :
          ((evalQueryAlg (simulateExactOracles descs.get R_sim (P_coord_fn descs.length)) f
            ).toOuterMeasure TargetBad).toReal ≤ 4 * δ₁ := by
        linarith [(abs_le.mp htv_le).2, hideal_le]
      exact hsum_le

/-- Non-relaxed `(k, k, c_l, c_u)` tolerant junta tester (`main-no-comments.tex:161`). -/
public noncomputable def algSubexpTolerantTester {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (c_l c_u : ℝ) : QueryAlg ι Bool :=
  (fun d ↦ decide (d < (c_l + c_u) / 2)) <$> algSubexpJuntaDist k ((c_u - c_l) / 3)

/-- Corollary to Theorem 1.2 (`main-no-comments.tex:161`): for any `k : ℕ` and `c_l < c_u`,
`algSubexpTolerantTester k c_l c_u` is a non-relaxed `(k, k, c_l, c_u)` tolerant junta tester with
worst-case query complexity `subexpJuntaQueryBound k ((c_u - c_l) / 3)`
($2^{\tilde{O}(\sqrt{k/(c_u - c_l)})}$). -/
public theorem corollary_main_tolerant_junta_tester {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {c_l c_u : ℝ} (hlu : c_l < c_u) :
    IsTolerantJuntaTester (algSubexpTolerantTester (ι := ι) k c_l c_u)
      k k c_l c_u (subexpJuntaQueryBound k ((c_u - c_l) / 3)) := by
  have hε : 0 < (c_u - c_l) / 3 := by linarith
  refine {
    queryBounded := isQueryBounded_map _
      (theorem_main_result (ι := ι) k (fun _ ↦ false) hε).1
    accept_close := fun f hclose ↦ by
      obtain ⟨_, hprob⟩ := theorem_main_result k f hε
      set pDist := evalQueryAlg (algSubexpJuntaDist k ((c_u - c_l) / 3)) f
      set pOut := evalQueryAlg (algSubexpTolerantTester k c_l c_u) f
      have hpOut : pOut = pDist.map (fun d ↦ decide (d < (c_l + c_u) / 2)) :=
        evalQueryAlg_map _ _ f
      have htot := Cslib.Probability.PMF.sum_toReal pOut
      rw [Fintype.sum_bool] at htot
      have hfalse_le : (pOut false).toReal ≤ 1 / 3 := by
        rw [← PMF.toOuterMeasure_apply_singleton, hpOut, PMF.toOuterMeasure_map_apply]
        refine le_trans ?_ hprob
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono fun d hd ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
          not_lt, Set.mem_ofPred_eq] at hd ⊢
        exact le_trans (by linarith) (le_abs_self _)
      change 2 / 3 ≤ (pOut true).toReal
      linarith
    reject_far := fun f hfar ↦ by
      obtain ⟨_, hprob⟩ := theorem_main_result k f hε
      set pDist := evalQueryAlg (algSubexpJuntaDist k ((c_u - c_l) / 3)) f
      set pOut := evalQueryAlg (algSubexpTolerantTester k c_l c_u) f
      have hpOut : pOut = pDist.map (fun d ↦ decide (d < (c_l + c_u) / 2)) :=
        evalQueryAlg_map _ _ f
      change (pOut true).toReal ≤ 1 / 3
      rw [← PMF.toOuterMeasure_apply_singleton, hpOut, PMF.toOuterMeasure_map_apply]
      refine le_trans ?_ hprob
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun d hd ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        Set.mem_ofPred_eq] at hd ⊢
      exact le_trans (by linarith) (neg_le_abs _)
  }

/-- Non-degenerate joint non-vacuity witness for Theorem 1.2 and Corollary 1.2a: on `Fin 5 → Bool`
with `k = 1`, `c_l = 1 / 4`, `c_u = 3 / 8`, both the close hypothesis
(`f_close x = xor (x 0) (x 1 && x 2)`, `dist ≤ 1 / 4`) and the far hypothesis
(`f_far = fullParity 5`, `dist = 1 / 2 ≥ 3 / 8`) are inhabited by non-constant Boolean functions. -/
public theorem subexp_tolerant_junta_tester_nonvacuous :
    ∃ (f_close f_far : (Fin 5 → Bool) → Bool),
      f_close ≠ (fun _ ↦ false) ∧ f_close ≠ (fun _ ↦ true) ∧
      distToClass f_close (juntas (Fin 5) 1) ≤ 1 / 4 ∧
      2 / 3 ≤ acceptProb (algSubexpTolerantTester 1 (1 / 4) (3 / 8)) f_close ∧
      3 / 8 ≤ distToClass f_far (juntas (Fin 5) 1) ∧
      acceptProb (algSubexpTolerantTester 1 (1 / 4) (3 / 8)) f_far ≤ 1 / 3 := by
  have htester := corollary_main_tolerant_junta_tester (ι := Fin 5) 1
    (by norm_num : (1 / 4 : ℝ) < 3 / 8)
  let f_close : (Fin 5 → Bool) → Bool := fun x ↦ xor (x 0) (x 1 && x 2)
  have hf_ne_f : f_close ≠ (fun _ ↦ false) := by
    intro h
    have := congrFun h (fun i ↦ decide (i = 0))
    simp [f_close] at this
  have hf_ne_t : f_close ≠ (fun _ ↦ true) := by
    intro h
    have := congrFun h (fun _ ↦ false)
    simp [f_close] at this
  have hdist_close : distToClass f_close (juntas (Fin 5) 1) ≤ 1 / 4 := by
    have hdict_mem : dictator (0 : Fin 5) ∈ juntas (Fin 5) 1 :=
      ⟨{0}, by simp, fun x y hxy ↦ hxy 0 (by simp)⟩
    have hle_d : distToClass f_close (juntas (Fin 5) 1) ≤ relDist f_close (dictator 0) :=
      csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact relDist_nonneg _ g⟩ ⟨dictator 0, hdict_mem, rfl⟩
    refine hle_d.trans ?_
    rw [relDist_eq_one_sub_boolCorr_div_two]
    have hbc : boolCorr f_close (dictator 0) = 1 / 2 := by
      have hpt (x : Fin 5 → Bool) :
          toRealSign f_close x * toRealSign (dictator 0) x =
            if x 1 && x 2 then -1 else 1 := by
        change signVal (xor (x 0) (x 1 && x 2)) * signVal (x 0) = _
        cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [signVal]
      change (𝔼 x : Fin 5 → Bool, toRealSign f_close x * toRealSign (dictator 0) x) = 1 / 2
      simp_rw [hpt]
      have hexp :
          (fun x : Fin 5 → Bool ↦ if (x 1 && x 2) = true then (-1 : ℝ) else 1) =
          fun x ↦ (1 : ℝ) / 2 + (1 / 2) * chi ℝ ({1} : Finset (Fin 5)) x +
            (1 / 2) * chi ℝ ({2} : Finset (Fin 5)) x -
            (1 / 2) * chi ℝ ({1, 2} : Finset (Fin 5)) x := by
        ext x
        rw [chi_singleton, chi_singleton, chi_eq_prod_signVal, prod_pair (by decide)]
        cases x 1 <;> cases x 2 <;> norm_num [signVal]
      rw [hexp, expect_sub_distrib, expect_add_distrib, expect_add_distrib,
        expect_const univ_nonempty, ← mul_expect, ← mul_expect, ← mul_expect,
        expect_chi, expect_chi, expect_chi]
      simp
    linarith
  let f_far := fullParity 5
  have hdist_far : 3 / 8 ≤ distToClass f_far (juntas (Fin 5) 1) := by
    rw [distToClass_fullParity_eq_half (by decide : 1 < 5)]; norm_num
  exact ⟨f_close, f_far, hf_ne_f, hf_ne_t, hdist_close,
    htester.accept_close f_close hdist_close, hdist_far, htester.reject_far f_far hdist_far⟩

end MainJuntaDistance

end Papers.arxiv_2106_00287
