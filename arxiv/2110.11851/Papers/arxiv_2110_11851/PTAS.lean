module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.MaxTwoCSP
public import Papers.arxiv_2110_11851.Voting
public import Papers.arxiv_2110_11851.VotingRand
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PTAS for Complete-Graph Unique Games (`arXiv:2110.11851`, Section 4)

This module formalizes Section 4 of Méot, de Mesmay, Mühlenthaler, and Newman,
*Voting algorithms for unique games on complete graphs* (`arXiv:2110.11851`, `main.tex:868–931`):

- **Theorem 4.1 (`\label{T:Maxversion}`, Karpinski–Schudy 2009 Thm 7, `main.tex:879–883`)**:
  `karpinski_schudy_max2csp`, combining the expected-loss analysis from `MaxTwoCSP.lean` with
  Hoeffding concentration (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`).
- **Theorem 4.2 (`\label{T:ptas}`, `main.tex:894–909`)**:
  `ugc_ptas`, `ugcPTAS_steps_bound`, and `linEq_ptas_quadratic_steps`.
- **Observation 4.3 (`main.tex:913–926`)**:
  `superRobust_and_maxPTAS_implies_minPTAS` and
  `npo_ptas_of_complementary_max_ptas_and_superRobust` on `Cslib.Complexity.NPOptimizationProblem`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section KarpinskiSchudy
/-- **Theorem 4.1 (`\label{T:Maxversion}`, Karpinski–Schudy 2009 Theorem 7, `main.tex:879–883`)**:
For any `Max-2-CSP` on `n ≥ 1` variables with alphabet `Fin q` (`q ≥ 1`) and any `τ > 0`, the
randomized algorithm `maxTwoCSPSampleAlgo` returns with probability at least `2 / 3` (under the
uniform distribution over `KSSample`) an assignment satisfying at least `maxOptVal - τ * n^2`
constraints, with step count bounded by `n^2 + 2^(C_q / τ^2)` (`maxTwoCSPSteps_bound`). -/
theorem karpinski_schudy_max2csp {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {τ : ℝ} (hτ : 0 < τ)
    (I : MaxTwoCSP n q) :
    let B := ksNumBlocks τ
    let s := ksSampleSize q τ
    let m := ksEvalSamples q τ
    have : Nonempty (KSSample n B s m) :=
      ⟨fun _ => ⟨0, hn⟩, fun _ _ => ⟨0, hn⟩, fun _ => (⟨0, hn⟩, ⟨0, hn⟩)⟩
    (2 / 3 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (KSSample n B s m)).toOuterMeasure
        { ω | (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤
          (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ) }).toReal := by
  classical
  intro B s m
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero q := ⟨by omega⟩
  change (2 / 3 : ℝ) ≤
    ((Cslib.Probability.PMF.uniformOfFintype (KSSample n B s m)).toOuterMeasure
      { ω | (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤
        (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ) }).toReal
  by_cases hτ1 : 1 ≤ τ
  · have hall : { ω : KSSample n B s m |
        (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤ (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ) } =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨xstar, hxstar⟩ := I.exists_max_optimal
      have hle := I.satVal_le_card_edges xstar
      have hm_le : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ n ^ 2 := by
        have h2 := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin n)
        simp only [Fintype.card_fin] at h2
        have : n * (n - 1) ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
        omega
      have hoptR : (I.maxOptVal : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (hxstar ▸ hle).trans hm_le
      nlinarith [sq_nonneg (n : ℝ),
        Nat.cast_nonneg (α := ℝ) (I.satVal (maxTwoCSPSampleAlgo hq τ I ω))]
    rw [hall, ← Finset.coe_univ, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), ENNReal.toReal_one]
    norm_num
  push Not at hτ1
  -- Main regime: `n ≥ 1` and `0 < τ < 1`.
  have hB : 0 < B := ksNumBlocks_pos τ
  have hs : 0 < s := ksSampleSize_pos q τ
  have hm : 0 < m := ksEvalSamples_pos q τ
  obtain ⟨xstar, hxstar⟩ := I.exists_max_optimal
  let ΩRS := (Fin s → Fin n) × (Fin B → Fin s → Fin n)
  let ΩT := Fin m → Fin n × Fin n
  have hcard_pos_RS : (0 : ℝ) < (Fintype.card ΩRS : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pos_T : (0 : ℝ) < (Fintype.card ΩT : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let yTrue : (Fin s → Fin n) → (Fin s → Fin q) := fun R j => xstar (R j)
  let xCand : (Fin s → Fin n) → (Fin B → Fin s → Fin n) → (Fin s → Fin q) → (Fin n → Fin q) :=
    fun R S y => ksCandidateAssign hq I R y S
  -- Bad event 1 (on `(R, S)`): true-seed greedy loses more than `(3/4) * τ * n^2`.
  let bad1 : Finset ΩRS := Finset.univ.filter fun rs : ΩRS =>
    (3 / 4 : ℝ) * τ * (n : ℝ) ^ 2 <
      (I.maxOptVal : ℝ) - (I.satVal (xCand rs.1 rs.2 (yTrue rs.1)) : ℝ)
  have hbad1_card : (bad1.card : ℝ) ≤ (1 / 6 : ℝ) * (Fintype.card ΩRS : ℝ) := by
    have hexp := expected_true_guess_loss_le hn hq hB hs I xstar
    rw [hxstar] at hexp
    have hcoeff : 4 * (q : ℝ) / Real.sqrt (s : ℝ) + 1 / (2 * (B : ℝ)) ≤ τ / 8 := by
      have hs_ge : (48 * (q : ℝ) / τ) ^ 2 ≤ (s : ℝ) := le_ksSampleSize q τ
      have hsqrt_ge : 48 * (q : ℝ) / τ ≤ Real.sqrt (s : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; exact hs_ge
      have h1 : 4 * (q : ℝ) / Real.sqrt (s : ℝ) ≤ τ / 12 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs))]
        calc 4 * (q : ℝ) = (τ / 12) * (48 * (q : ℝ) / τ) := by field_simp; ring
          _ ≤ (τ / 12) * Real.sqrt (s : ℝ) := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      have hB_ge : 12 / τ ≤ (B : ℝ) := le_ksNumBlocks τ
      have h2 : 1 / (2 * (B : ℝ)) ≤ τ / 24 := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = (τ / 24) * (2 * (12 / τ)) := by field_simp; ring
          _ ≤ (τ / 24) * (2 * (B : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hnn_loss : ∀ rs : ΩRS,
        0 ≤ (I.maxOptVal : ℝ) - (I.satVal (xCand rs.1 rs.2 (yTrue rs.1)) : ℝ) := fun rs => by
      have : (I.satVal (xCand rs.1 rs.2 (yTrue rs.1)) : ℝ) ≤ (I.maxOptVal : ℝ) :=
        Nat.cast_le.mpr (I.le_maxOptVal _)
      linarith
    have hmarkov : (bad1.card : ℝ) * ((3 / 4 : ℝ) * τ * (n : ℝ) ^ 2) ≤
        (Fintype.card ΩRS : ℝ) * ((τ / 8) * (n : ℝ) ^ 2) := by
      calc (bad1.card : ℝ) * ((3 / 4 : ℝ) * τ * (n : ℝ) ^ 2)
          = ∑ _rs ∈ bad1, ((3 / 4 : ℝ) * τ * (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ rs ∈ bad1, ((I.maxOptVal : ℝ) - (I.satVal (xCand rs.1 rs.2 (yTrue rs.1)) : ℝ)) :=
              Finset.sum_le_sum fun rs hrs => (Finset.mem_filter.mp hrs).2.le
        _ ≤ ∑ rs : ΩRS, ((I.maxOptVal : ℝ) - (I.satVal (xCand rs.1 rs.2 (yTrue rs.1)) : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg hnn_loss
        _ = ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n,
              ((I.maxOptVal : ℝ) - (I.satVal (xCand R S (yTrue R)) : ℝ)) := Fintype.sum_prod_type _
        _ ≤ (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
              ((4 * (q : ℝ) / Real.sqrt (s : ℝ) + 1 / (2 * (B : ℝ))) * (n : ℝ) ^ 2) := hexp
        _ ≤ (Fintype.card ΩRS : ℝ) * ((τ / 8) * (n : ℝ) ^ 2) := by
              rw [Fintype.card_prod, Nat.cast_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) (by positivity)
    have hpos : 0 < (3 / 4 : ℝ) * τ * (n : ℝ) ^ 2 := by positivity
    nlinarith
  -- Bad event 2 (for fixed `(R, S)`, on `T`): some guess `y` has eval error `≥ (τ/8) * n^2`.
  let bad2 : ΩRS → Finset ΩT := fun rs => Finset.univ.filter fun T : ΩT =>
    ∃ y : Fin s → Fin q,
      (τ / 8) * (n : ℝ) ^ 2 ≤
        |((n : ℝ) ^ 2 / (2 * (m : ℝ))) * (ksEvalScore hq I rs.1 rs.2 T y : ℝ) -
          (I.satVal (xCand rs.1 rs.2 y) : ℝ)|
  have hbad2_card : ∀ rs : ΩRS, ((bad2 rs).card : ℝ) ≤ (1 / 8 : ℝ) * (Fintype.card ΩT : ℝ) := by
    intro rs
    let badY : (Fin s → Fin q) → Finset ΩT := fun y => Finset.univ.filter fun T : ΩT =>
      (τ / 8) * (n : ℝ) ^ 2 ≤
        |((n : ℝ) ^ 2 / (2 * (m : ℝ))) * (ksEvalScore hq I rs.1 rs.2 T y : ℝ) -
          (I.satVal (xCand rs.1 rs.2 y) : ℝ)|
    have hsub : bad2 rs ⊆ Finset.univ.biUnion badY := by
      intro T hT
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hT).2
      exact Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_univ y, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hy⟩⟩
    have hperY : ∀ y : Fin s → Fin q,
        ((badY y).card : ℝ) / (Fintype.card ΩT : ℝ) ≤
          2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2) := by
      intro y
      let p : Fin m → PMF (Fin n × Fin n) :=
        fun _ => Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)
      let x := xCand rs.1 rs.2 y
      let sc : Fin m → (Fin n × Fin n) → ℝ := fun _ uv =>
        if uv.1 ≠ uv.2 ∧ I.P uv.1 uv.2 (x uv.1) (x uv.2) then 1 else 0
      have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p sc
        (fun _ uv _ => by dsimp only [sc]; split_ifs <;> norm_num) (show 0 ≤ τ / 4 by positivity)
      simp only [Fintype.card_fin] at hhoeff
      -- Compute the exact mean of `sc i` under uniform `Fin n × Fin n`.
      have hmean : ∀ i : Fin m, ∑ uv : Fin n × Fin n, (p i uv).toReal * sc i uv =
          2 * (I.satVal x : ℝ) / (n : ℝ) ^ 2 := by
        intro i
        have huni : ∀ uv : Fin n × Fin n, (p i uv).toReal = 1 / (n : ℝ) ^ 2 := by
          intro uv
          simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
            Fintype.card_fin]
          rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]; push_cast; ring
        simp_rw [huni, ← Finset.mul_sum]
        have hsum_sc : ∑ uv : Fin n × Fin n, sc i uv = 2 * (I.satVal x : ℝ) := by
          have h2 := I.twice_satVal_eq_orderedSatVal x
          rw [show 2 * (I.satVal x : ℝ) = (I.orderedSatVal x : ℝ) by exact_mod_cast h2,
            MaxTwoCSP.orderedSatVal_eq_sum, Fintype.sum_prod_type]
          push_cast
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [sc]
          rw [← Finset.sum_filter]
          have heq : (Finset.univ.filter fun v : Fin n => u ≠ v ∧ I.P u v (x u) (x v) = true) =
              (Finset.univ.erase u).filter fun v => I.P u v (x u) (x v) = true := by
            ext v; simp [ne_comm]
          rw [heq, Finset.sum_filter]
        rw [hsum_sc]; ring
      simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhoeff
      -- Identify `pi p` with `Cslib.Probability.PMF.uniformOfFintype ΩT`.
      have hpi_eq : Cslib.Probability.PMF.pi p = Cslib.Probability.PMF.uniformOfFintype ΩT := by
        ext T
        rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
        simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow,
          ENNReal.inv_pow]
      -- Identify the Hoeffding event with `badY y`.
      have hevent : (badY y : Set ΩT) =
          { T : ΩT | (m : ℝ) * (τ / 4) ≤
            |(∑ i : Fin m, sc i (T i)) - (m : ℝ) * (2 * (I.satVal x : ℝ) / (n : ℝ) ^ 2)| } := by
        ext T
        simp only [Finset.mem_coe, badY, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        have hsc_sum : (∑ i : Fin m, sc i (T i)) = (ksEvalScore hq I rs.1 rs.2 T y : ℝ) := by
          rw [ksEvalScore_eq_sum]
          push_cast
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsc_sum]
        have hfac_pos : (0 : ℝ) < (n : ℝ) ^ 2 / (2 * (m : ℝ)) := by positivity
        have hdiff_eq : ((n : ℝ) ^ 2 / (2 * (m : ℝ))) * (ksEvalScore hq I rs.1 rs.2 T y : ℝ) -
            (I.satVal x : ℝ) =
            ((n : ℝ) ^ 2 / (2 * (m : ℝ))) *
              ((ksEvalScore hq I rs.1 rs.2 T y : ℝ) -
                (m : ℝ) * (2 * (I.satVal x : ℝ) / (n : ℝ) ^ 2)) := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        rw [hdiff_eq, abs_mul, abs_of_pos hfac_pos,
          show (τ / 8) * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 / (2 * (m : ℝ))) * ((m : ℝ) * (τ / 4)) by
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring]
        exact mul_le_mul_iff_right₀ hfac_pos
      have hprob_eq :
          ((Cslib.Probability.PMF.uniformOfFintype ΩT).toOuterMeasure (badY y : Set ΩT)).toReal =
          ((badY y).card : ℝ) / (Fintype.card ΩT : ℝ) := by
        rw [PMF.toOuterMeasure_apply_finset]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
      rw [← hprob_eq, ← hpi_eq, hevent]
      exact hhoeff
    have hcard_union : ((bad2 rs).card : ℝ) / (Fintype.card ΩT : ℝ) ≤
        (q : ℝ) ^ s * (2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2)) := by
      have h1 : (bad2 rs).card ≤ ∑ y : Fin s → Fin q, (badY y).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1R : ((bad2 rs).card : ℝ) / (Fintype.card ΩT : ℝ) ≤
          ∑ y : Fin s → Fin q, ((badY y).card : ℝ) / (Fintype.card ΩT : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hcard_pos_T.le
      calc _ ≤ ∑ _y : Fin s → Fin q, (2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2)) :=
            h1R.trans (Finset.sum_le_sum fun y _ => hperY y)
        _ = (q : ℝ) ^ s * (2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    -- Show `q^s * 2 * exp(-2 * m * (τ/4)^2) ≤ 1/8`.
    have hexp_le : (q : ℝ) ^ s * (2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2)) ≤ 1 / 8 := by
      have hm_ge : 8 * ((s : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2 ≤ (m : ℝ) := le_ksEvalSamples q τ
      have harg : -2 * (m : ℝ) * (τ / 4) ^ 2 ≤ -((s : ℝ) * Real.log (q : ℝ)) - 4 := by
        have h1 : (s : ℝ) * Real.log (q : ℝ) + 4 ≤ (m : ℝ) * τ ^ 2 / 8 := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < τ ^ 2)).mp hm_ge
          linarith
        linarith
      have hqs_exp : (q : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (q : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Nat.cast_pos.mpr hq), mul_comm]
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h16_le_e4 : (16 : ℝ) ≤ Real.exp 4 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2_le_e 4
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow ⊢
        exact hpow
      calc (q : ℝ) ^ s * (2 * Real.exp (-2 * (m : ℝ) * (τ / 4) ^ 2))
          ≤ Real.exp ((s : ℝ) * Real.log (q : ℝ)) *
              (2 * Real.exp (-((s : ℝ) * Real.log (q : ℝ)) - 4)) := by
            rw [hqs_exp]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)) (by positivity)
        _ = 2 * Real.exp (-4) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 / 8 := by
            rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 4)]; linarith
    exact (div_le_iff₀ hcard_pos_T).mp (hcard_union.trans hexp_le)
  -- Combine `bad1` and `bad2` on `KSSample n B s m`.
  let goodSet : Finset (KSSample n B s m) := Finset.univ.filter fun ω =>
    (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤ (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ)
  let badAll : Finset (KSSample n B s m) := Finset.univ.filter fun ω =>
    (ω.1, ω.2.1) ∈ bad1 ∨ ω.2.2 ∈ bad2 (ω.1, ω.2.1)
  have hgood_of_not_bad : ∀ ω : KSSample n B s m, ω ∉ badAll → ω ∈ goodSet := by
    intro ⟨R, S, T⟩ hnb
    simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnb
    obtain ⟨hnb1, hnb2⟩ := hnb
    simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb1
    simp only [bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hnb2
    have htrue_est := hnb2 (yTrue R)
    let yStar := ksBestGuess hq I R S T
    have hstar_est := hnb2 yStar
    have hbest_le : (ksEvalScore hq I R S T (yTrue R) : ℝ) ≤ (ksEvalScore hq I R S T yStar : ℝ) :=
      Nat.cast_le.mpr (ksEvalScore_le_bestGuess hq I R S T (yTrue R))
    have hfac_nn : 0 ≤ (n : ℝ) ^ 2 / (2 * (m : ℝ)) := by positivity
    have hbest_scaled : ((n : ℝ) ^ 2 / (2 * (m : ℝ))) * (ksEvalScore hq I R S T (yTrue R) : ℝ) ≤
        ((n : ℝ) ^ 2 / (2 * (m : ℝ))) * (ksEvalScore hq I R S T yStar : ℝ) :=
      mul_le_mul_of_nonneg_left hbest_le hfac_nn
    have h1 := (abs_lt.mp htrue_est).1
    have h2 := (abs_lt.mp hstar_est).2
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and,
      maxTwoCSPSampleAlgo_of_lt_one hq hτ1]
    change (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤ (I.satVal (xCand R S yStar) : ℝ)
    linarith
  have hbadAll_card : (badAll.card : ℝ) ≤
      (1 / 6 + 1 / 8 : ℝ) * (Fintype.card (KSSample n B s m) : ℝ) := by
    let e3 : KSSample n B s m ≃ ΩRS × ΩT :=
      { toFun := fun ⟨R, S, T⟩ => ((R, S), T)
        invFun := fun ⟨⟨R, S⟩, T⟩ => (R, S, T)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hcard_all : (Fintype.card (KSSample n B s m) : ℝ) =
        (Fintype.card ΩRS : ℝ) * (Fintype.card ΩT : ℝ) := by
      rw [Fintype.card_congr e3, Fintype.card_prod, Nat.cast_mul]
    let S1 : Finset (ΩRS × ΩT) := bad1 ×ˢ Finset.univ
    let S2 : Finset (ΩRS × ΩT) := Finset.univ.sigma bad2 |>.map
      ⟨fun p => (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    have hbad_le : badAll.card ≤ S1.card + S2.card := by
      have hbij : badAll.card = (Finset.univ.filter fun p : ΩRS × ΩT =>
          p.1 ∈ bad1 ∨ p.2 ∈ bad2 p.1).card := by
        refine Finset.card_bij (fun ω _ => e3 ω) ?_ ?_ ?_
        · intro ⟨R, S, T⟩ h; simpa [badAll, e3] using h
        · intro _ _ _ _ h; exact e3.injective h
        · intro ⟨⟨R, S⟩, T⟩ h; exact ⟨(R, S, T), by simpa [badAll, e3] using h, rfl⟩
      rw [hbij]
      have hsub : (Finset.univ.filter fun p : ΩRS × ΩT => p.1 ∈ bad1 ∨ p.2 ∈ bad2 p.1) ⊆
          S1 ∪ S2 := by
        intro ⟨rs, T⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_union, S1, S2, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_map, Finset.mem_sigma]
        rcases hp with h1 | h2
        · left; exact h1
        · right; exact ⟨⟨rs, T⟩, ⟨trivial, h2⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
    have hS1 : (S1.card : ℝ) ≤ (1 / 6 : ℝ) * ((Fintype.card ΩRS : ℝ) * (Fintype.card ΩT : ℝ)) := by
      rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_right hbad1_card hcard_pos_T.le]
    have hS2 : (S2.card : ℝ) ≤ (1 / 8 : ℝ) * ((Fintype.card ΩRS : ℝ) * (Fintype.card ΩT : ℝ)) := by
      rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
      calc ∑ rs : ΩRS, ((bad2 rs).card : ℝ)
          ≤ ∑ _rs : ΩRS, ((1 / 8 : ℝ) * (Fintype.card ΩT : ℝ)) :=
            Finset.sum_le_sum fun rs _ => hbad2_card rs
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hbad_leR : (badAll.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hbad_le
    rw [hcard_all]; linarith
  have hgood_card : (2 / 3 : ℝ) * (Fintype.card (KSSample n B s m) : ℝ) ≤ (goodSet.card : ℝ) := by
    have hcomp : Fintype.card (KSSample n B s m) ≤ goodSet.card + badAll.card := by
      have hu : (Finset.univ : Finset (KSSample n B s m)) ⊆ goodSet ∪ badAll := by
        intro ω _
        by_cases hb : ω ∈ badAll
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (hgood_of_not_bad ω hb)
      have hle := Finset.card_le_card hu
      rw [Finset.card_univ] at hle
      exact hle.trans (Finset.card_union_le _ _)
    have hcompR :
        (Fintype.card (KSSample n B s m) : ℝ) ≤ (goodSet.card : ℝ) + (badAll.card : ℝ) := by
      exact_mod_cast hcomp
    linarith
  have hprob : ((Cslib.Probability.PMF.uniformOfFintype (KSSample n B s m)).toOuterMeasure
      { ω | (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤
        (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ) }).toReal =
      (goodSet.card : ℝ) / (Fintype.card (KSSample n B s m) : ℝ) := by
    have hset : { ω : KSSample n B s m |
        (I.maxOptVal : ℝ) - τ * (n : ℝ) ^ 2 ≤ (I.satVal (maxTwoCSPSampleAlgo hq τ I ω) : ℝ) } =
        (goodSet : Set (KSSample n B s m)) := by
      ext ω; simp [goodSet]
    rw [hset, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [hprob, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact hgood_card

end KarpinskiSchudy

/-! ### Theorem 4.2: PTAS for `\UGC` (and Faster Variant for `\minLinEqQcomp`) -/

section UGCPTAS

/-- Accuracy parameter passed to Theorem 4.1 inside Theorem 4.2: `τ' = (min τ 1)^2 / 216`. -/
noncomputable def ugcPTASMaxEps (τ : ℝ) : ℝ := (min τ 1) ^ 2 / 216

/-- Combined PTAS value for `\UGC` (`\label{T:ptas}`, `main.tex:894–909`): take the better of
the deterministic Voting Algorithm and the Theorem 4.1 Max-2-CSP algorithm on `I.toMaxTwoCSP`. -/
noncomputable def ugcPTASVal {n q : ℕ} (hq : 0 < q)
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q))
    (tie : (Fin q → ℕ) → Fin q) (τ : ℝ)
    (ω : KSSample n (ksNumBlocks (ugcPTASMaxEps τ)) (ksSampleSize q (ugcPTASMaxEps τ))
      (ksEvalSamples q (ugcPTASMaxEps τ))) : ℕ :=
  min (I.votingBestVal tie)
    (I.unsatCount (maxTwoCSPSampleAlgo hq (ugcPTASMaxEps τ) I.toMaxTwoCSP ω))

theorem ugcPTASVal_eq {n q : ℕ} (hq : 0 < q)
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q))
    (tie : (Fin q → ℕ) → Fin q) (τ : ℝ)
    (ω : KSSample n (ksNumBlocks (ugcPTASMaxEps τ)) (ksSampleSize q (ugcPTASMaxEps τ))
      (ksEvalSamples q (ugcPTASMaxEps τ))) :
    ugcPTASVal hq I tie τ ω =
      min (I.votingBestVal tie)
        (I.unsatCount (maxTwoCSPSampleAlgo hq (ugcPTASMaxEps τ) I.toMaxTwoCSP ω)) := by
  unfold ugcPTASVal; rfl

/-- `ugcPTASVal` is always realized by a genuine assignment `Fin n → Fin q`. -/
theorem exists_assign_ugcPTASVal {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q))
    (tie : (Fin q → ℕ) → Fin q) (τ : ℝ)
    (ω : KSSample n (ksNumBlocks (ugcPTASMaxEps τ)) (ksSampleSize q (ugcPTASMaxEps τ))
      (ksEvalSamples q (ugcPTASMaxEps τ))) :
    ∃ x : Fin n → Fin q, I.unsatCount x = ugcPTASVal hq I tie τ ω := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [ugcPTASVal_eq]
  rcases min_cases (I.votingBestVal tie)
      (I.unsatCount (maxTwoCSPSampleAlgo hq (ugcPTASMaxEps τ) I.toMaxTwoCSP ω)) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    obtain ⟨p, ℓ, hpℓ⟩ := I.exists_votingBestVal tie
    exact ⟨I.votingFin tie p ℓ, hpℓ⟩
  · rw [hmin]
    exact ⟨maxTwoCSPSampleAlgo hq (ugcPTASMaxEps τ) I.toMaxTwoCSP ω, rfl⟩

/-- Explicit step-count bound for Theorem 4.2: `O_q(n^3) + 2^{O_q(1 / τ^4)}` (`main.tex:897`). -/
theorem ugcPTAS_steps_bound {q : ℕ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {τ : ℝ}, 0 < τ → τ ≤ 1 →
      ((q * n ^ 3 : ℕ) : ℝ) + (maxTwoCSPSteps n q (ugcPTASMaxEps τ) : ℝ) ≤
        ((q + 1 : ℕ) : ℝ) * (n : ℝ) ^ 3 + (2 : ℝ) ^ (C / τ ^ 4) := by
  obtain ⟨C₀, hC₀, hbd⟩ := maxTwoCSPSteps_bound hq
  refine ⟨216 ^ 2 * C₀, by positivity, fun n τ hτ0 hτ1 => ?_⟩
  have hτ'_pos : 0 < ugcPTASMaxEps τ := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; positivity
  have hτ'_le1 : ugcPTASMaxEps τ ≤ 1 := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; nlinarith
  have hstep := hbd n hτ'_pos hτ'_le1
  have hpow_eq : C₀ / (ugcPTASMaxEps τ) ^ 2 = 216 ^ 2 * C₀ / τ ^ 4 := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; field_simp
  rw [hpow_eq] at hstep
  have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  push_cast
  linarith

/-- **Theorem 4.2 (`\label{T:ptas}`, `main.tex:894–909`)**:
When `q ≥ 1` is constant, for any `τ > 0` and any complete-graph `\UGC` instance `I` on `n ≥ 3`
vertices, with probability at least `2 / 3` the combined Voting + Max-2-CSP algorithm returns a
solution with at most `(1 + τ) * OPT_val` unsatisfied constraints, in time
`O_q(n^3) + 2^{O_q(1 / τ^4)}` (`ugcPTAS_steps_bound`). -/
theorem ugc_ptas {n q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q))
    {tie : (Fin q → ℕ) → Fin q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {τ : ℝ} (hτ : 0 < τ) :
    let τ' := ugcPTASMaxEps τ
    have : Nonempty (KSSample n (ksNumBlocks τ') (ksSampleSize q τ') (ksEvalSamples q τ')) :=
      ⟨fun _ => ⟨0, by omega⟩, fun _ _ => ⟨0, by omega⟩, fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    (2 / 3 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype
        (KSSample n (ksNumBlocks τ') (ksSampleSize q τ') (ksEvalSamples q τ'))).toOuterMeasure
        { ω | (ugcPTASVal hq I tie τ ω : ℝ) ≤ (1 + τ) * (I.optVal : ℝ) }).toReal := by
  intro τ'
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have : NeZero q := ⟨by omega⟩
  change (2 / 3 : ℝ) ≤
    ((Cslib.Probability.PMF.uniformOfFintype
      (KSSample n (ksNumBlocks τ') (ksSampleSize q τ') (ksEvalSamples q τ'))).toOuterMeasure
      { ω | (ugcPTASVal hq I tie τ ω : ℝ) ≤ (1 + τ) * (I.optVal : ℝ) }).toReal
  set m : ℕ := (⊤ : SimpleGraph (Fin n)).edgeFinset.card
  have hm_eq : 2 * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin n)
    simp only [Fintype.card_fin] at h
    have h' : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn2_le_3m : (n : ℝ) ^ 2 ≤ 3 * (m : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  set τ₀ : ℝ := min τ 1
  have hτ₀_pos : 0 < τ₀ := lt_min hτ one_pos
  have hτ₀_le1 : τ₀ ≤ 1 := min_le_right _ _
  have hτ₀_le : τ₀ ≤ τ := min_le_left _ _
  set ε : ℝ := (I.optVal : ℝ) / (m : ℝ)
  have hε0 : 0 ≤ ε := by positivity
  -- Case 1: `ε ≤ τ₀ / 72` (so `ε < 1/4`, Voting alone already achieves `≤ (1 + τ) * optVal`!).
  by_cases hsmall : ε ≤ τ₀ / 72
  · have hε_lt : ε < 1 / 2 := by linarith
    have hsat : I.IsEpsSatisfiable ε := by
      rw [UniqueGamesInstance.isEpsSatisfiable_iff]; dsimp only [ε]; field_simp; rfl
    have hvot := voting_main_lemma I htie hε0 hε_lt (by simpa using hn) hsat
    dsimp only at hvot
    set ν : ℝ := 2 / (1 - 2 * ε)
    have h12 : 1 / 2 ≤ 1 - 2 * ε := by linarith
    have hν_le4 : ν ≤ 4 := by
      dsimp only [ν]; rw [div_le_iff₀ (by linarith)]; linarith
    have hν_pos : 0 < ν := by dsimp only [ν]; positivity
    have h1n_le : 1 + 1 / ((n : ℝ) - 1) ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have : 1 / ((n : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hfac : 2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) ≤ τ₀ := by
      have h1 : ν * (2 + ν) ≤ 24 := by nlinarith
      have h2 : 2 * ε * (ν * (2 + ν)) ≤ 2 * (τ₀ / 72) * 24 := by
        exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      have h3 : 2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) =
          (2 * ε * (ν * (2 + ν))) * (1 + 1 / ((n : ℝ) - 1)) := by ring
      rw [h3]
      have h2' : 2 * ε * (ν * (2 + ν)) ≤ 2 * τ₀ / 3 := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hmul := mul_le_mul h2' h1n_le (by positivity) (by positivity)
      linarith
    have hvot_le : (I.votingBestVal tie : ℝ) ≤ (1 + τ) * (I.optVal : ℝ) := by
      have hm_eq_opt : ε * (m : ℝ) = (I.optVal : ℝ) := by dsimp only [ε]; field_simp
      have h1 :
          (ε + 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((Fintype.card (Fin n) : ℝ) - 1))) * (m : ℝ) =
          (1 + 2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) * (I.optVal : ℝ) := by
        simp only [Fintype.card_fin]
        calc _ = (1 + 2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) * (ε * (m : ℝ)) := by ring
          _ = _ := by rw [hm_eq_opt]
      rw [h1] at hvot
      exact hvot.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hall : { ω : KSSample n (ksNumBlocks τ') (ksSampleSize q τ') (ksEvalSamples q τ') |
        (ugcPTASVal hq I tie τ ω : ℝ) ≤ (1 + τ) * (I.optVal : ℝ) } = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ugcPTASVal]
      have hmin : ((min (I.votingBestVal tie)
          (I.unsatCount (maxTwoCSPSampleAlgo hq τ' I.toMaxTwoCSP ω)) : ℕ) : ℝ) ≤
          (I.votingBestVal tie : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
      exact hmin.trans hvot_le
    rw [hall, ← Finset.coe_univ, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), ENNReal.toReal_one]
    norm_num
  -- Case 2: `ε > τ₀ / 72`, so `n^2 ≤ 3 * m < (216 / τ₀) * optVal`; use Theorem 4.1!
  · push Not at hsmall
    have hτ'_pos : 0 < τ' := by dsimp only [τ', ugcPTASMaxEps]; positivity
    have hks := karpinski_schudy_max2csp (by omega) hq hτ'_pos I.toMaxTwoCSP
    refine hks.trans ?_
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun ω hω => ?_)
    replace hω := hω.1
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmin : (ugcPTASVal hq I tie τ ω : ℝ) ≤
        (I.unsatCount (maxTwoCSPSampleAlgo hq τ' I.toMaxTwoCSP ω) : ℝ) := by
      dsimp only [ugcPTASVal]; exact_mod_cast Nat.min_le_right _ _
    have hcomp1 : (I.toMaxTwoCSP.satVal (maxTwoCSPSampleAlgo hq τ' I.toMaxTwoCSP ω) : ℝ) +
        (I.unsatCount (maxTwoCSPSampleAlgo hq τ' I.toMaxTwoCSP ω) : ℝ) = (m : ℝ) := by
      exact_mod_cast I.toMaxTwoCSP_satVal_add_unsatCount _
    have hcomp2 : (I.toMaxTwoCSP.maxOptVal : ℝ) + (I.optVal : ℝ) = (m : ℝ) := by
      exact_mod_cast I.toMaxTwoCSP_maxOptVal_add_optVal
    have hunsat_le : (I.unsatCount (maxTwoCSPSampleAlgo hq τ' I.toMaxTwoCSP ω) : ℝ) ≤
        (I.optVal : ℝ) + τ' * (n : ℝ) ^ 2 := by linarith
    have hm_le_opt : (m : ℝ) ≤ (72 / τ₀) * (I.optVal : ℝ) := by
      have h1 : τ₀ / 72 < (I.optVal : ℝ) / (m : ℝ) := hsmall
      rw [lt_div_iff₀ hm_pos] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ₀_pos]
      linarith
    have hτ'n2 : τ' * (n : ℝ) ^ 2 ≤ τ₀ * (I.optVal : ℝ) := by
      dsimp only [τ', ugcPTASMaxEps]
      calc (τ₀ ^ 2 / 216) * (n : ℝ) ^ 2
          ≤ (τ₀ ^ 2 / 216) * (3 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn2_le_3m (by positivity)
        _ ≤ (τ₀ ^ 2 / 216) * (3 * ((72 / τ₀) * (I.optVal : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le_opt (by norm_num))
              (by positivity)
        _ = τ₀ * (I.optVal : ℝ) := by field_simp; ring
    have hfinal : (I.optVal : ℝ) + τ' * (n : ℝ) ^ 2 ≤ (1 + τ) * (I.optVal : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) I.optVal]
    exact hmin.trans (hunsat_le.trans hfinal)

/-- **Remark (`main.tex:900–901`)**: For `\minLinEqQcomp`, pairing the Randomized Voting
Algorithm (Theorem 3.7, `O(n^2)` time, prob `≥ 1/2`, run `3` independent times for prob `≥ 7/8`)
with Theorem 4.1 (`O(n^2) + 2^{O(1/τ^4)}`) achieves `(1 + τ)`-approximation in time
`O_q(n^2) + 2^{O_q(1 / τ^4)}`. -/
theorem linEq_ptas_quadratic_steps {q : ℕ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {τ : ℝ}, 0 < τ → τ ≤ 1 →
      ((3 * n ^ 2 : ℕ) : ℝ) + (maxTwoCSPSteps n q (ugcPTASMaxEps τ) : ℝ) ≤
        4 * (n : ℝ) ^ 2 + (2 : ℝ) ^ (C / τ ^ 4) := by
  obtain ⟨C₀, hC₀, hbd⟩ := maxTwoCSPSteps_bound hq
  refine ⟨216 ^ 2 * C₀, by positivity, fun n τ hτ0 hτ1 => ?_⟩
  have hτ'_pos : 0 < ugcPTASMaxEps τ := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; positivity
  have hτ'_le1 : ugcPTASMaxEps τ ≤ 1 := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; nlinarith
  have hstep := hbd n hτ'_pos hτ'_le1
  have hpow_eq : C₀ / (ugcPTASMaxEps τ) ^ 2 = 216 ^ 2 * C₀ / τ ^ 4 := by
    unfold ugcPTASMaxEps; rw [min_eq_left hτ1]; field_simp
  rw [hpow_eq] at hstep
  push_cast; linarith

end UGCPTAS

/-! ### Observation 4.3: Super-Robust Min-CSP + Max-Comp-CSP PTAS ⇒ Min-CSP PTAS -/

section Observation43

/-- **Observation 4.3 (Abstract version, `main.tex:913–926`)**:
Let `numC` be the number of constraints, `optMin` the minimum number of violated constraints
(`optMin ≤ numC`), and `optMax = numC - optMin` the complementary maximum satisfaction value.
If a super-robust algorithm yields `valSR ≤ (ε + C_sr * ε^2) * numC` (for `ε = optMin / numC`)
and a Max-Comp-CSP PTAS yields `valMax ≥ (1 - τ'^2) * optMax`, then for every `τ > 0` taking
the better of the two solutions yields at most `(1 + τ) * optMin` violated constraints. -/
theorem superRobust_and_maxPTAS_implies_minPTAS {numC optMin valSR valMax : ℕ} {C_sr τ : ℝ}
    (hC : 0 ≤ C_sr) (hτ : 0 < τ) (hopt : optMin ≤ numC) (hmax_le : valMax ≤ numC)
    (hsr : (valSR : ℝ) ≤
      (optMin : ℝ) + C_sr * ((optMin : ℝ) ^ 2 / (max 1 numC : ℝ)))
    (hptas : (1 - (min τ (τ / max 1 C_sr)) ^ 2) * ((numC - optMin : ℕ) : ℝ) ≤ (valMax : ℝ)) :
    ((min valSR (numC - valMax) : ℕ) : ℝ) ≤ (1 + τ) * (optMin : ℝ) := by
  set τ₁ : ℝ := min τ (τ / max 1 C_sr)
  have hmax1 : (1 : ℝ) ≤ max 1 C_sr := le_max_left _ _
  have hτ₁_pos : 0 < τ₁ := lt_min hτ (div_pos hτ (by linarith))
  have hτ₁_le : τ₁ ≤ τ := min_le_left _ _
  have hτ₁_C : C_sr * τ₁ ≤ τ := by
    have h1 : τ₁ ≤ τ / max 1 C_sr := min_le_right _ _
    have h2 : C_sr ≤ max 1 C_sr := le_max_right _ _
    calc C_sr * τ₁ ≤ max 1 C_sr * (τ / max 1 C_sr) :=
          mul_le_mul h2 h1 hτ₁_pos.le (by linarith)
      _ = τ := mul_div_cancel₀ τ (by linarith)
  rcases Nat.eq_zero_or_pos numC with rfl | hnum_pos
  · have hopt0 : optMin = 0 := by omega
    have hsr0 : valSR = 0 := by
      simp only [hopt0, Nat.cast_zero, zero_pow two_ne_zero, zero_div, mul_zero, add_zero] at hsr
      have : (valSR : ℝ) = 0 := le_antisymm hsr (Nat.cast_nonneg _)
      exact_mod_cast this
    simp [hsr0, hopt0]
  have hnumR_pos : (0 : ℝ) < (numC : ℝ) := Nat.cast_pos.mpr hnum_pos
  have hmax_eq : (max 1 numC : ℝ) = (numC : ℝ) := by
    have : (1 : ℝ) ≤ numC := by exact_mod_cast hnum_pos
    exact max_eq_right this
  rw [hmax_eq] at hsr
  by_cases hsmall : (optMin : ℝ) ≤ τ₁ * (numC : ℝ)
  · have hmin : ((min valSR (numC - valMax) : ℕ) : ℝ) ≤ (valSR : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    have hquad : C_sr * ((optMin : ℝ) ^ 2 / (numC : ℝ)) ≤ τ * (optMin : ℝ) := by
      have h1 : (optMin : ℝ) ^ 2 / (numC : ℝ) ≤ τ₁ * (optMin : ℝ) := by
        rw [div_le_iff₀ hnumR_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) optMin]
      calc C_sr * ((optMin : ℝ) ^ 2 / (numC : ℝ))
          ≤ C_sr * (τ₁ * (optMin : ℝ)) := mul_le_mul_of_nonneg_left h1 hC
        _ = (C_sr * τ₁) * (optMin : ℝ) := by ring
        _ ≤ τ * (optMin : ℝ) := mul_le_mul_of_nonneg_right hτ₁_C (Nat.cast_nonneg _)
    linarith
  · push Not at hsmall
    have hmin : ((min valSR (numC - valMax) : ℕ) : ℝ) ≤ ((numC - valMax : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_right _ _)
    rw [Nat.cast_sub hmax_le] at hmin
    rw [Nat.cast_sub hopt] at hptas
    have hcomp : (numC : ℝ) - (valMax : ℝ) ≤ (optMin : ℝ) + τ₁ ^ 2 * (numC : ℝ) := by
      nlinarith [sq_nonneg τ₁, Nat.cast_nonneg (α := ℝ) optMin]
    have hτ₁_sq : τ₁ ^ 2 * (numC : ℝ) ≤ τ * (optMin : ℝ) := by
      calc τ₁ ^ 2 * (numC : ℝ) = τ₁ * (τ₁ * (numC : ℝ)) := by ring
        _ ≤ τ₁ * (optMin : ℝ) := mul_le_mul_of_nonneg_left hsmall.le hτ₁_pos.le
        _ ≤ τ * (optMin : ℝ) := mul_le_mul_of_nonneg_right hτ₁_le (Nat.cast_nonneg _)
    linarith

/-- **Observation 4.3 (`NPOptimizationProblem.PTAS` form, `main.tex:913–926`)**:
Given complementary `Cslib.Complexity.NPOptimizationProblem`s `minP` (`goal = .minimize`) and
`maxP` (`goal = .maximize`) sharing feasibility and satisfying
`minP.value (a, b) + maxP.value (a, b) = numC a`, if `maxP.PTAS` holds and `minP` admits a
polynomial-time super-robust algorithm (`numC a * valSR ≤ numC a * opt + C_sr * opt^2`), then
`minP.PTAS` holds! -/
theorem npo_ptas_of_complementary_max_ptas_and_superRobust
    {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    (minP maxP : NPOptimizationProblem encI encS)
    (hmin_goal : minP.goal = .minimize) (hmax_goal : maxP.goal = .maximize)
    (hfeas : ∀ a b, minP.Feasible a b ↔ maxP.Feasible a b)
    (numC : α → ℕ)
    (hcomp : ∀ a b, minP.Feasible a b → minP.value (a, b) + maxP.value (a, b) = numC a)
    (hmax_ptas : maxP.PTAS)
    (C_sr : ℕ) (solveSR : α → β)
    (hsolveSR_poly : ComputableInPolyTime solveSR encI encS)
    (hsolveSR_feas : ∀ a, minP.Feasible a (solveSR a))
    (hsolveSR_bound : ∀ a b, minP.Feasible a b →
      max 1 (numC a) * minP.value (a, solveSR a) ≤
        max 1 (numC a) * minP.value (a, b) + C_sr * minP.value (a, b) ^ 2) :
    minP.PTAS := by
  intro k hk
  let K : ℕ := k * max 1 C_sr
  have hK_pos : 0 < K := Nat.mul_pos hk (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  obtain ⟨solveMax, hsolveMax_poly, hsolveMax_approx⟩ := hmax_ptas (K ^ 2) (by positivity)
  -- Combined solver: pick whichever of `solveSR a` and `solveMax a` has smaller `minP.value`.
  let solve : α → β := fun a =>
    if minP.value (a, solveSR a) ≤ minP.value (a, solveMax a) then solveSR a else solveMax a
  refine ⟨solve, ?_, fun a => ?_⟩
  · -- Polynomial-time computability via `ComputableInPolyTime.ite`!
    have hval1 : ComputableInPolyTime (fun a => minP.value (a, solveSR a)) encI encNat :=
      minP.computableInPolyTime_value.comp (ComputableInPolyTime.id'.prod hsolveSR_poly)
    have hval2 : ComputableInPolyTime (fun a => minP.value (a, solveMax a)) encI encNat :=
      minP.computableInPolyTime_value.comp (ComputableInPolyTime.id'.prod hsolveMax_poly)
    have hcond : ComputableInPolyTime
        (fun a => decide (minP.value (a, solveSR a) ≤ minP.value (a, solveMax a))) encI encBool :=
      ComputableInPolyTime.binary_le' hval1 hval2
    have hite := hcond.ite hsolveSR_poly hsolveMax_poly
    convert hite using 1
    funext a
    simp only [solve, decide_eq_true_eq]
  · -- Feasibility and `(1 + 1/k)` approximation guarantee!
    have hfeasMax : minP.Feasible a (solveMax a) :=
      (hfeas a (solveMax a)).mpr (hsolveMax_approx a).1
    have hfeasSolve : minP.Feasible a (solve a) := by
      dsimp only [solve]; split_ifs
      · exact hsolveSR_feas a
      · exact hfeasMax
    refine ⟨hfeasSolve, fun other hother => ?_⟩
    rw [hmin_goal]
    have hval_solve : minP.value (a, solve a) =
        min (minP.value (a, solveSR a)) (minP.value (a, solveMax a)) := by
      dsimp only [solve]; split_ifs with h
      · exact (Nat.min_eq_left h).symm
      · exact (Nat.min_eq_right (Nat.le_of_not_le h)).symm
    rw [hval_solve]
    have hsr_a := hsolveSR_bound a other hother
    have hmax_a := (hsolveMax_approx a).2 other ((hfeas a other).mp hother)
    rw [hmax_goal] at hmax_a
    have hc_other := hcomp a other hother
    have hc_max := hcomp a (solveMax a) hfeasMax
    -- Apply `superRobust_and_maxPTAS_implies_minPTAS` with `τ = 1 / k`!
    have hC_le : (C_sr : ℝ) ≤ (max 1 C_sr : ℕ) := by exact_mod_cast le_max_right 1 C_sr
    have hτ_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hmax1_eq : max (1 : ℝ) (C_sr : ℝ) = ((max 1 C_sr : ℕ) : ℝ) := by
      rw [Nat.cast_max, Nat.cast_one]
    have hτ1_eq : min (1 / (k : ℝ)) ((1 / (k : ℝ)) / max 1 (C_sr : ℝ)) = 1 / (K : ℝ) := by
      rw [hmax1_eq]
      have hle : (1 / (k : ℝ)) / ((max 1 C_sr : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((max 1 C_sr : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 C_sr
        exact div_le_self (by positivity) h1
      rw [min_eq_right hle]
      dsimp only [K]; push_cast; ring
    have hsrR : (minP.value (a, solveSR a) : ℝ) ≤
        (minP.value (a, other) : ℝ) +
          (C_sr : ℝ) * ((minP.value (a, other) : ℝ) ^ 2 / (max 1 (numC a) : ℝ)) := by
      have hm_eq : (max (1 : ℝ) (numC a : ℝ)) = ((max 1 (numC a) : ℕ) : ℝ) := by
        rw [Nat.cast_max, Nat.cast_one]
      have hpos : (0 : ℝ) < ((max 1 (numC a) : ℕ) : ℝ) := by
        have : 1 ≤ max 1 (numC a) := le_max_left _ _
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
      have hcast : ((max 1 (numC a) : ℕ) : ℝ) * (minP.value (a, solveSR a) : ℝ) ≤
          ((max 1 (numC a) : ℕ) : ℝ) * (minP.value (a, other) : ℝ) +
            (C_sr : ℝ) * (minP.value (a, other) : ℝ) ^ 2 := by exact_mod_cast hsr_a
      rw [hm_eq]
      rw [← mul_le_mul_iff_right₀ hpos]
      have hne : ((max 1 (numC a) : ℕ) : ℝ) ≠ 0 := hpos.ne'
      calc ((max 1 (numC a) : ℕ) : ℝ) * (minP.value (a, solveSR a) : ℝ)
          ≤ ((max 1 (numC a) : ℕ) : ℝ) * (minP.value (a, other) : ℝ) +
              (C_sr : ℝ) * (minP.value (a, other) : ℝ) ^ 2 := hcast
        _ = ((max 1 (numC a) : ℕ) : ℝ) *
              ((minP.value (a, other) : ℝ) +
                (C_sr : ℝ) * ((minP.value (a, other) : ℝ) ^ 2 / ((max 1 (numC a) : ℕ) : ℝ))) := by
            field_simp
    have hptasR : (1 - (min (1 / (k : ℝ)) ((1 / (k : ℝ)) / max 1 (C_sr : ℝ))) ^ 2) *
        ((numC a - minP.value (a, other) : ℕ) : ℝ) ≤ (maxP.value (a, solveMax a) : ℝ) := by
      rw [hτ1_eq]
      have hmaxR : ((K ^ 2 - 1 : ℕ) : ℝ) * (maxP.value (a, other) : ℝ) ≤
          ((K ^ 2 : ℕ) : ℝ) * (maxP.value (a, solveMax a) : ℝ) := by exact_mod_cast hmax_a
      have hK2 : 1 ≤ K ^ 2 := by nlinarith
      rw [Nat.cast_sub hK2] at hmaxR
      push_cast at hmaxR
      have hsub_eq : numC a - minP.value (a, other) = maxP.value (a, other) := by omega
      rw [hsub_eq]
      have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      rw [← mul_le_mul_iff_right₀ hK2_pos]
      have hrew : (K : ℝ) ^ 2 * ((1 - (1 / (K : ℝ)) ^ 2) * (maxP.value (a, other) : ℝ)) =
          ((K : ℝ) ^ 2 - 1) * (maxP.value (a, other) : ℝ) := by field_simp
      rw [hrew]; exact hmaxR
    have hmain := superRobust_and_maxPTAS_implies_minPTAS (numC := numC a)
      (optMin := minP.value (a, other)) (valSR := minP.value (a, solveSR a))
      (valMax := maxP.value (a, solveMax a)) (C_sr := C_sr) (τ := 1 / (k : ℝ))
      (Nat.cast_nonneg _) hτ_pos (by omega) (by omega) hsrR hptasR
    have hsub_max : numC a - maxP.value (a, solveMax a) = minP.value (a, solveMax a) := by omega
    rw [hsub_max] at hmain
    have hmul : (k : ℝ) * ((min (minP.value (a, solveSR a)) (minP.value (a, solveMax a)) : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (minP.value (a, other) : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1 := mul_le_mul_of_nonneg_left hmain hk_pos.le
      have hk_eq : (k : ℝ) * (1 + 1 / (k : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      calc _ ≤ (k : ℝ) * ((1 + 1 / (k : ℝ)) * (minP.value (a, other) : ℝ)) := h1
        _ = ((k + 1 : ℕ) : ℝ) * (minP.value (a, other) : ℝ) := by rw [← mul_assoc, hk_eq]
    have hcast : ((k * min (minP.value (a, solveSR a)) (minP.value (a, solveMax a)) : ℕ) : ℝ) ≤
        (((k + 1) * minP.value (a, other) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul] using hmul
    exact_mod_cast hcast

end Observation43

end Papers.arxiv_2110_11851
