module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.MainParams

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Sum-of-Squares Lower Bound Theorems (`thm:main`, `thm:informal-logd`)

Headline results of `arXiv:2111.09250` (`introduction.tex:150-207`, `psdness.tex`):

- `main_sos_lower_bound` (**Theorem 1.1**, `thm:main`, `introduction.tex:150-169`):
  there is an absolute constant `c_0 : ℕ` (`c_0 = 1400`) and threshold `N₀ : ℕ` such that for all
  `n ≥ N₀`, expected degree `d_deg ∈ [(log n)^2, n^(1/2)]`, SoS degree `D_SoS : ℕ`, and target
  `0 ≤ k ≤ n / (D_SoS^{c_0} * log n * √d_deg)`, with probability at least `1 - 1 / n` over
  `G ~ G(n, d_deg / n)` (`erdosRenyiPMF`), there exists a degree-`D_SoS` pseudoexpectation
  satisfying `indepSetConstraints G` with objective value `≥ (1 - 1 / √(log n)) * k`.
- `main_sos_lower_bound_eps`: arbitrary `ε_obj > 0` `(1 - ε_obj) * k` formulation of Theorem 1.1.
- `logd_sos_lower_bound_sparse`: sparse-regime half (`d_deg ∈ [n^{ε₁}, n^(1/2)]`) of Theorem 1.2
  (`thm:informal-logd`, `introduction.tex:196-207`) at SoS degree `⌊δ * log d_deg⌋`.
- `main_hypotheses_nonvacuous`: unconditional non-degenerate joint-hypothesis witness for the
  nontrivial regime of `main_sos_lower_bound`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators NNReal

/-! ### Event-probability bridge -/

/-- Bridge from complementary `bernoulliAverage` failure bound to `erdosRenyiPMF` success
probability. -/
theorem erdosRenyiPMF_event_prob_ge_of_compl_le {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) {δ : ℝ}
    (hfail : Cslib.BitString.bernoulliAverage (p : ℝ)
      (fun ω : NonDiagEdge n → Bool ↦
        @ite ℝ (¬ P (edgeBoolEquiv n ω)) (Classical.propDecidable _) (1 : ℝ) 0) ≤ δ) :
    1 - δ ≤ ((erdosRenyiPMF n p hp).toOuterMeasure {G | P G}).toReal := by
  classical
  rw [erdosRenyiPMF_event_prob_eq_bernoulliAverage]
  have hsum : Cslib.BitString.bernoulliAverage (p : ℝ)
        (fun ω : NonDiagEdge n → Bool ↦ if P (edgeBoolEquiv n ω) then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage (p : ℝ)
        (fun ω : NonDiagEdge n → Bool ↦ if ¬ P (edgeBoolEquiv n ω) then (1 : ℝ) else 0) = 1 := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    have hpt : (fun ω : NonDiagEdge n → Bool ↦
          (if P (edgeBoolEquiv n ω) then (1 : ℝ) else 0) +
          (if ¬ P (edgeBoolEquiv n ω) then (1 : ℝ) else 0)) = fun _ ↦ (1 : ℝ) := by
      funext ω; by_cases h : P (edgeBoolEquiv n ω) <;> simp [h]
    rw [hpt, Cslib.BitString.bernoulliAverage_const]
  have hfail' : Cslib.BitString.bernoulliAverage (p : ℝ)
      (fun ω : NonDiagEdge n → Bool ↦ if ¬ P (edgeBoolEquiv n ω) then (1 : ℝ) else 0) ≤ δ :=
    le_of_eq_of_le
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hfail
  linarith

/-! ### Nontrivial sparse regime failure bound -/

/-- Helper: in the nontrivial sparse regime (`2 ≤ D_SoS`,
`n / (8 d_deg) < k ≤ n / (D_SoS^1400 log n √d_deg)`), the candidate moment matrix yields a valid
degree-`D_SoS` pseudoexpectation of objective `≥ (1 - 1 / √(log n)) * k` with failure probability
`< 1 / n`. -/
private theorem main_nontrivial_sparse_fail_lt {n D_SoS : ℕ} {d_deg k : ℝ}
    (hlog : 2000 ≤ Real.log (n : ℝ))
    (hlog_rpow : 80 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 200))
    (hconst : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12000))
    (hd_lo : (Real.log (n : ℝ)) ^ 2 ≤ d_deg)
    (hd_hi : d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hD2 : 2 ≤ D_SoS)
    (hk_lo : (n : ℝ) / (8 * d_deg) < k)
    (hk_hi : k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg)) :
    let p : ℝ := d_deg / (n : ℝ)
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n))
        (Classical.propDecidable _) (1 : ℝ) 0) < 1 / (n : ℝ) := by
  classical
  intro p
  set d : ℕ := (D_SoS + 1) / 2
  set C : ℕ := 512
  set D_V : ℕ := 40 * d * (Nat.ceil (Real.log (n : ℝ)) + 1)
  obtain ⟨hn_ge2000, hp0, hp_le, hp12, hnp_ge1, hd_le_rpow, hDV_lo, hDV_hi, hDV_le_rpow,
    hDV3, hDV4p_le, h8, hsqrt2p_le, h8DV_sqrt2p, h8_sqrt, h8_cube, hsep_cancel⟩ :=
    main_sparse_basic_bounds hlog hlog_rpow hconst hd_lo hd_hi hD2 hk_lo hk_hi
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith only [hn_ge2000]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_gt1]
  have hn4 : 4 ≤ n := by exact_mod_cast (by linarith only [hn_ge2000] : (4 : ℝ) ≤ (n : ℝ))
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
  have hd_deg_ge1 : (1 : ℝ) ≤ d_deg := by nlinarith only [hlog, hd_lo]
  have hd_deg_pos : 0 < d_deg := by linarith only [hd_deg_ge1]
  have hp1 : p < 1 := by linarith only [hp12]
  have hd1 : 1 ≤ d := by omega
  have hD_le_2d : D_SoS ≤ 2 * d := by omega
  have hd_le_D : d ≤ D_SoS := by omega
  have hDV1 : 1 ≤ D_V := by
    have : 1 ≤ Nat.ceil (Real.log (n : ℝ)) + 1 := by omega
    dsimp only [D_V]; nlinarith only [hd1, this]
  have hd_le_DV : 2 * d ≤ D_V := by
    have : 1 ≤ Nat.ceil (Real.log (n : ℝ)) + 1 := by omega
    dsimp only [D_V]; nlinarith only [hd1, this]
  have hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ) := by nlinarith only [hDV_lo, hlog_pos]
  have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
  set M_m : ℝ := 2
  set B_v : ℝ := 4
  set W_L : ℝ := (n : ℝ) ^ 4
  set ε : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  set δ_frob : ℝ := (Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; nlinarith only [hn_gt1]
  have hWL_ge1 : (1 : ℝ) ≤ W_L := one_le_pow₀ hn_gt1.le
  have hδ_pos : 0 ≤ δ_frob := by positivity
  obtain ⟨hMm, hWL, hdecay_mid, hdecay_left, hdecay_int, hdecay_L, hdecay_C⟩ :=
    main_sparse_decay_bounds hlog hn_ge2000 hconst hd_deg_ge1 hD2 hd1 hd_le_D hDV1
      hd_le_rpow hDV_lo hDV_hi hk_pos hk_hi hp_le hp12
  obtain ⟨hδ_eps_mid, hδ_eps_int, hδ_WL⟩ :=
    main_sparse_frob_bounds hn_ge2000 hconst hd_hi hd_deg_ge1 hd1 hd_le_rpow hsqrt2p_le
  have hT_le := main_sparse_trunc_bound hn_ge2000 hd1 hDV1 hDV_lo hd_le_rpow hDV_le_rpow
    hconst hp0 hDV4p_le hsqrt2p_le h8DV_sqrt2p
  have hPSD_fail := prob_sparse_renormalized_not_posSemidef_lt hn4 hd1 hDV1 hd_le_DV (by omega)
    hDV_log hp0 hp_le hnp_ge1 hDV3 hk_pos hε_pos hε_le1 (by norm_num) hδ_pos hWL_ge1 h8
    (by norm_num) hMm hsep_cancel h8_sqrt h8_cube hWL le_rfl hδ_eps_mid hδ_eps_int hδ_WL
    hdecay_mid hdecay_left hdecay_int hdecay_L hdecay_C hT_le
  clear hMm hWL hdecay_mid hdecay_left hdecay_int hdecay_L hdecay_C hδ_eps_mid hδ_eps_int hδ_WL
    hT_le hDV4p_le h8 hsqrt2p_le h8DV_sqrt2p h8_sqrt h8_cube hsep_cancel hDV3 hd_le_rpow hDV_lo
    hDV_hi hδ_pos hWL_ge1 hε_pos hε_le1 hDV_log hd_le_DV hn4 hnp_ge1 hd_le_D
  set δ_obj : ℝ := 1 / Real.sqrt (Real.log (n : ℝ))
  have hδ_obj_pos : 0 < δ_obj := by positivity
  have hpDV : p * (D_V : ℝ) ≤ 1 := by
    calc p * (D_V : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 100) :=
          mul_le_mul hp_le hDV_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (-(49 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hk2p_le : k ^ 2 * p ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hk_simple : k ≤ (n : ℝ) / (Real.log (n : ℝ) * Real.sqrt d_deg) := by
      have hD_ge1 : (1 : ℝ) ≤ (D_SoS : ℝ) ^ 1400 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D_SoS))
      refine hk_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_)
      calc Real.log (n : ℝ) * Real.sqrt d_deg
          = 1 * Real.log (n : ℝ) * Real.sqrt d_deg := by ring
        _ ≤ (D_SoS : ℝ) ^ 1400 * Real.log (n : ℝ) * Real.sqrt d_deg := by gcongr
    have hsq := pow_le_pow_left₀ hk_pos.le hk_simple 2
    rw [div_pow, mul_pow, Real.sq_sqrt hd_deg_pos.le] at hsq
    calc k ^ 2 * p
        ≤ ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * d_deg)) * (d_deg / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq hp0.le
      _ = (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hn_pos.ne', hlog_pos.ne', hd_deg_pos.ne']
  clear hk_hi
  have hk_small : 8 * Real.exp 2 * k ^ 2 * p ≤ (n : ℝ) := by
    have hexp2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [h1, Real.exp_pos 1]
    calc 8 * Real.exp 2 * k ^ 2 * p = (8 * Real.exp 2) * (k ^ 2 * p) := by ring
      _ ≤ (8 * 9) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul (by linarith only [hexp2]) hk2p_le (by positivity) (by norm_num)
      _ ≤ (n : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hlog_pos)]
          have h72 : (8 * 9 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog]
          exact (mul_le_mul_of_nonneg_right h72 hn_pos.le).trans_eq (mul_comm _ _)
  have hobj_fail := prob_candidateMomentMatrix_objective_ge hn1 hd1 hDV1 hk_pos hδ_obj_pos hp0 hp12
    hpDV hk_small
  have hobj_lt : 16 * Real.exp 4 * (k ^ 2 * p / (n : ℝ) ^ 2) / δ_obj ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
    have hδ_sq : δ_obj ^ 2 = 1 / Real.log (n : ℝ) := by
      dsimp only [δ_obj]; rw [div_pow, one_pow, Real.sq_sqrt hlog_pos.le]
    have hexp4 : Real.exp 4 ≤ 55 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      linarith only [h2, show (2.72 : ℝ) ^ 4 ≤ 55 by norm_num]
    rw [hδ_sq]
    have hfrac : k ^ 2 * p / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
      calc k ^ 2 * p / (n : ℝ) ^ 2
          ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hk2p_le (sq_nonneg _)
        _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
            field_simp [hn_pos.ne', hlog_pos.ne']
    calc 16 * Real.exp 4 * (k ^ 2 * p / (n : ℝ) ^ 2) / (1 / Real.log (n : ℝ))
        ≤ 16 * 55 * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) / (1 / Real.log (n : ℝ)) := by
          gcongr
      _ = 880 / ((n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne', hlog_pos.ne']; ring
      _ ≤ 1 / (2 * (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hlog, hn_pos]
  have hPSD_lt : 10 * ε + 5 / (n : ℝ) ^ (2 : ℕ) ≤ 1 / (2 * (n : ℝ)) := by
    have heq : 10 * ε + 5 / (n : ℝ) ^ (2 : ℕ) = 11 / (2 * (n : ℝ) ^ 2) := by
      dsimp only [ε]; field_simp [hn_pos.ne']; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn_ge2000, hn_pos]
  have hunion : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if candidateMomentMatrixObjective n d D_V hd1 k p ω < (1 - δ_obj) * k
        then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases h1 : (renormalizedMomentMatrix n d D_V k p ω).PosSemidef
    · by_cases h2 : candidateMomentMatrixObjective n d D_V hd1 k p ω < (1 - δ_obj) * k
      · split_ifs <;> norm_num
      · push Not at h2
        have hcand_psd := candidateMomentMatrix_posSemidef_of_renormalized
          (div_pos hk_pos hn_pos) ω h1
        let E := pseudoExpectationOfMomentMatrix (G := edgeBoolEquiv n ω) hD_le_2d
          (candidateMomentMatrix n d D_V k p ω) hcand_psd
          (candidateMomentMatrix_isSoSSymmetric n d D_V k p ω)
          (candidateMomentMatrix_empty_eq_one n d D_V k p ω)
          (candidateMomentMatrix_feasible hp0 hp1 ω)
        have hobj_eq : E.toLinearMap (indepSetObjective n) =
            candidateMomentMatrixObjective n d D_V hd1 k p ω :=
          pseudoExpectationOfMomentMatrix_objective hD_le_2d hd1 _ _ _ _ _
        have hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n) :=
          ⟨E, hobj_eq.symm ▸ h2⟩
        simp only [hex, not_true_eq_false, ↓reduceIte]
        split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hsum_half : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have hPSD_fail' : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) <
      10 * ε + 5 / (n : ℝ) ^ (2 : ℕ) :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
      hPSD_fail
  have hlt : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n)
      then (1 : ℝ) else 0) < 1 / (n : ℝ) := by
    linarith only [hunion, hPSD_fail', hobj_fail, hPSD_lt, hobj_lt, hsum_half]
  exact lt_of_eq_of_lt
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hlt

/-! ### Theorem 1.1 (`thm:main`) and Sparse Corollary for Theorem 1.2 (`thm:informal-logd`) -/

/-- **Theorem 1.1 (`thm:main`, `introduction.tex:150-169`)**:
there is an absolute constant `c_0 : ℕ` (`c_0 = 1400`) and a threshold `N₀ : ℕ` such that for all
`n ≥ N₀`, every expected degree `d_deg ∈ [(Real.log n) ^ 2, n ^ (1 / 2 : ℝ)]`, every SoS degree
`D_SoS : ℕ`, and every target `0 ≤ k ≤ n / ((D_SoS : ℝ) ^ c_0 * Real.log n * Real.sqrt d_deg)`,
with probability at least `1 - 1 / n` over `G ~ G(n, d_deg / n)` (`erdosRenyiPMF`), there exists a
degree-`D_SoS` pseudoexpectation `E` satisfying the independent set constraints
(`x_v^2 - x_v = 0` and `x_u x_v = 0` for `{u, v} ∈ E(G)`) with objective value
`E[∑_v x_v] ≥ (1 - 1 / √(log n)) * k`. -/
theorem main_sos_lower_bound :
    ∃ c_0 : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (d_deg k : ℝ) (D_SoS : ℕ),
        (Real.log (n : ℝ)) ^ 2 ≤ d_deg →
        d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2) →
        0 ≤ k →
        k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg) →
        ∃ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) = d_deg / (n : ℝ) ∧
          1 - 1 / (n : ℝ) ≤ ((erdosRenyiPMF n p hp).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D_SoS,
                (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                  E.toLinearMap (indepSetObjective n)}).toReal := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_main_threshold
  refine ⟨1400, N₀, fun n hn d_deg k D_SoS hd_lo hd_hi hk_nn hk_hi ↦ ?_⟩
  obtain ⟨hlog, hlog_rpow, hconst⟩ := hN₀ n hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (n : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hle
    linarith only [this, hlog]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_gt1]
  have hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ) :=
    hlog.trans (by linarith only [Real.log_le_sub_one_of_pos hn_pos])
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith only [hn_ge2000] : (1 : ℝ) ≤ (n : ℝ))
  have hd_deg_ge1 : (1 : ℝ) ≤ d_deg := by nlinarith only [hlog, hd_lo]
  have hd_deg_pos : 0 < d_deg := by linarith only [hd_deg_ge1]
  have hp_real_pos : 0 < d_deg / (n : ℝ) := div_pos hd_deg_pos hn_pos
  have hp_real_le12 : d_deg / (n : ℝ) ≤ 1 / 2 := by
    have hsqrt : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith only [hn_ge2000])
    calc d_deg / (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hd_hi hn_pos.le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos,
            show (1 : ℝ) / 2 + -1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le]
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 1 / 2 := by norm_num
  let p : ℝ≥0 := ⟨d_deg / (n : ℝ), hp_real_pos.le⟩
  have hp_le1 : p ≤ 1 := by
    change (p : ℝ) ≤ 1; change d_deg / (n : ℝ) ≤ 1; linarith only [hp_real_le12]
  refine ⟨p, hp_le1, rfl, erdosRenyiPMF_event_prob_ge_of_compl_le p hp_le1 _ ?_⟩
  refine le_of_eq_of_le (b := Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
    (fun ω : NonDiagEdge n → Bool ↦
      if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
      then (1 : ℝ) else 0))
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) ?_
  have h1_sub_le : (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ k := by
    have hnn : 0 ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by positivity
    nlinarith only [hnn, hk_nn]
  by_cases hD1 : D_SoS ≤ 1
  · have hzero : (fun ω : NonDiagEdge n → Bool ↦
        if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
        then (1 : ℝ) else 0) = fun _ ↦ (0 : ℝ) := by
      funext ω
      have hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n) :=
        ⟨pseudoExpectation_deg_le_one hn1 hD1 (edgeBoolEquiv n ω) k, by
          rw [pseudoExpectation_deg_le_one_objective]; exact h1_sub_le⟩
      exact ite_eq_right (not_not.mpr hex)
    rw [hzero, Cslib.BitString.bernoulliAverage_const]
    positivity
  · by_cases hk_triv : k ≤ (n : ℝ) / (8 * d_deg)
    · have hnp_eq : (n : ℝ) * (d_deg / (n : ℝ)) = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
      have htriv := prob_trivial_regime_lower_bound (D_SoS := D_SoS) hn1 hp_real_pos hp_real_le12
        (hnp_eq.symm ▸ hd_deg_ge1) (hnp_eq.symm ▸ hk_triv)
      rw [hnp_eq] at htriv
      have hmono : Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
            (fun ω : NonDiagEdge n → Bool ↦
              if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                  (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                  (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
              then (1 : ℝ) else 0) ≤
          Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
            (fun ω : NonDiagEdge n → Bool ↦
              if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                  (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                  k ≤ E.toLinearMap (indepSetObjective n)
              then (1 : ℝ) else 0) :=
        Cslib.BitString.bernoulliAverage_mono hp_real_pos.le (by linarith) fun ω ↦ by
          by_cases hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
              (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
              k ≤ E.toLinearMap (indepSetObjective n)
          · obtain ⟨E, hE⟩ := hex
            have hex' : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                  E.toLinearMap (indepSetObjective n) := ⟨E, h1_sub_le.trans hE⟩
            rw [ite_eq_right (not_not.mpr hex')]
            split_ifs <;> norm_num
          · split_ifs <;> norm_num
      have hle_n : 1 / ((n : ℝ) * d_deg) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (le_mul_of_one_le_right hn_pos.le hd_deg_ge1)
      exact hmono.trans ((le_of_eq_of_le
        (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
        htriv).trans hle_n)
    · push Not at hD1 hk_triv
      exact (lt_of_eq_of_lt
        (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
        (main_nontrivial_sparse_fail_lt hlog hlog_rpow hconst hd_lo hd_hi (by omega)
          hk_triv hk_hi)).le

/-- Arbitrary-`ε_obj > 0` corollary of Theorem 1.1 (`thm:main`, `introduction.tex:150-169`):
achieves objective value `≥ (1 - ε_obj) * k` with probability at least `1 - 1 / n`. -/
theorem main_sos_lower_bound_eps :
    ∃ c_0 : ℕ, ∀ ε_obj : ℝ, 0 < ε_obj → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (d_deg k : ℝ) (D_SoS : ℕ),
        (Real.log (n : ℝ)) ^ 2 ≤ d_deg →
        d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2) →
        0 ≤ k →
        k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg) →
        ∃ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) = d_deg / (n : ℝ) ∧
          1 - 1 / (n : ℝ) ≤ ((erdosRenyiPMF n p hp).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D_SoS,
                (1 - ε_obj) * k ≤ E.toLinearMap (indepSetObjective n)}).toReal := by
  classical
  obtain ⟨c_0, N₁, hmain⟩ := main_sos_lower_bound
  refine ⟨c_0, fun ε_obj hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := eventually_log_ge (1 / ε_obj ^ 2 + 1)
  refine ⟨max N₁ N₂, fun n hn d_deg k D_SoS hd_lo hd_hi hk_nn hk_hi ↦ ?_⟩
  obtain ⟨p, hp, hpeq, hprob⟩ :=
    hmain n (le_trans (le_max_left _ _) hn) d_deg k D_SoS hd_lo hd_hi hk_nn hk_hi
  refine ⟨p, hp, hpeq, hprob.trans ?_⟩
  have hlog : 1 / ε_obj ^ 2 + 1 ≤ Real.log (n : ℝ) := hN₂ n (le_trans (le_max_right _ _) hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : 0 < 1 / ε_obj ^ 2 := by positivity
    linarith
  have hle_eps : 1 / Real.sqrt (Real.log (n : ℝ)) ≤ ε_obj := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
    have hsq : 1 ≤ (ε_obj * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      have h1 : 1 / ε_obj ^ 2 ≤ Real.log (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε_obj)
      rwa [mul_one_div_cancel (sq_pos_of_pos hε).ne'] at this
    nlinarith [mul_pos hε (Real.sqrt_pos.mpr hlog_pos)]
  rw [erdosRenyiPMF_event_prob_eq_bernoulliAverage, erdosRenyiPMF_event_prob_eq_bernoulliAverage]
  refine Cslib.BitString.bernoulliAverage_mono p.2 hp fun ω ↦ ?_
  by_cases h1 : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
      (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
      (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
  · obtain ⟨E, hE⟩ := h1
    have h2 : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
        (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
        (1 - ε_obj) * k ≤ E.toLinearMap (indepSetObjective n) :=
      ⟨E, le_trans (mul_le_mul_of_nonneg_right (by linarith) hk_nn) hE⟩
    rw [ite_eq_left ⟨E, hE⟩, ite_eq_left h2]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- **Sparse-regime half of Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`)**:
for any `ε₁, ε₂ > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every
`d_deg ∈ [n^{ε₁}, n^{1/2}]`, and every `0 ≤ k ≤ n / d_deg^{1/2 + ε₂}`, with probability at least
`1 - 1 / n` over `G ~ G(n, d_deg / n)` there exists a degree-`⌊δ * log d_deg⌋` pseudoexpectation
for `indepSetConstraints G` with objective value `≥ (1 - 1 / √(log n)) * k`. -/
theorem logd_sos_lower_bound_sparse {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ d_deg k : ℝ,
        (n : ℝ) ^ ε₁ ≤ d_deg →
        d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2) →
        0 ≤ k →
        k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂) →
        ∃ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) = d_deg / (n : ℝ) ∧
          1 - 1 / (n : ℝ) ≤ ((erdosRenyiPMF n p hp).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G)
                  (Nat.floor (δ * Real.log d_deg)),
                (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                  E.toLinearMap (indepSetObjective n)}).toReal := by
  obtain ⟨c_0, N₁, hmain⟩ := main_sos_lower_bound
  obtain ⟨N₂, hN₂⟩ := eventually_const_mul_log_le_rpow 1 (ε₁ / 2) (by norm_num) (by positivity)
  have hα_pos : 0 < ε₁ * ε₂ / ((c_0 + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨N₃, hN₃⟩ := eventually_const_mul_log_le_rpow 1 (ε₁ * ε₂ / ((c_0 + 1 : ℕ) : ℝ))
    (by norm_num) hα_pos
  obtain ⟨N₄, hN₄⟩ := eventually_log_ge 2
  refine ⟨1, by norm_num, max (max N₁ N₂) (max N₃ N₄),
    fun n hn d_deg k hd_lo hd_hi hk_nn hk_hi ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlog2 : 2 ≤ Real.log (n : ℝ) := hN₄ n hn4
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (n : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d_deg := (Real.one_le_rpow hn_gt1.le hε₁.le).trans hd_lo
  have hd_pos : 0 < d_deg := by linarith
  have hd_log2 : (Real.log (n : ℝ)) ^ 2 ≤ d_deg := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε₁ / 2) := by simpa using hN₂ n hn2
    calc (Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (ε₁ / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = (n : ℝ) ^ ε₁ := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ d_deg := hd_lo
  set D_SoS : ℕ := Nat.floor (1 * Real.log d_deg)
  have hD_le_log : (D_SoS : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (D_SoS : ℝ) ≤ 1 * Real.log d_deg :=
      Nat.floor_le (by rw [one_mul]; exact Real.log_nonneg hd_ge1)
    have h2 : Real.log d_deg ≤ Real.log (n : ℝ) := by
      have hd_le_n : d_deg ≤ (n : ℝ) :=
        hd_hi.trans ((Real.rpow_le_rpow_of_exponent_le hn_gt1.le
          (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq (Real.rpow_one _))
      exact Real.log_le_log hd_pos hd_le_n
    linarith
  have hk_main : k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg) := by
    by_cases hD0 : D_SoS = 0
    · exfalso
      have h4 : Real.exp 1 < d_deg := by
        have : (4 : ℝ) ≤ d_deg := by nlinarith
        linarith [Real.exp_one_lt_d9]
      have h1 : 1 < Real.log d_deg := by
        have := Real.log_lt_log (Real.exp_pos 1) h4
        rwa [Real.log_exp] at this
      have hpos : 1 ≤ D_SoS := Nat.le_floor (by push_cast; linarith)
      omega
    · have hD_pos : (0 : ℝ) < (D_SoS : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
      have hden_le : (D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg ≤
          d_deg ^ ((1 : ℝ) / 2 + ε₂) := by
        have hlog_bd : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε₁ * ε₂ / ((c_0 + 1 : ℕ) : ℝ)) := by
          simpa using hN₃ n hn3
        have hlog_pow : (Real.log (n : ℝ)) ^ (c_0 + 1) ≤ d_deg ^ ε₂ := by
          calc (Real.log (n : ℝ)) ^ (c_0 + 1)
              ≤ ((n : ℝ) ^ (ε₁ * ε₂ / ((c_0 + 1 : ℕ) : ℝ))) ^ (c_0 + 1) :=
                pow_le_pow_left₀ (by linarith) hlog_bd (c_0 + 1)
            _ = (n : ℝ) ^ (ε₁ * ε₂) := by
                rw [← Real.rpow_natCast _ (c_0 + 1), ← Real.rpow_mul hn_pos.le]
                congr 1; field_simp
            _ = ((n : ℝ) ^ ε₁) ^ ε₂ := Real.rpow_mul hn_pos.le ε₁ ε₂
            _ ≤ d_deg ^ ε₂ := Real.rpow_le_rpow (by positivity) hd_lo hε₂.le
        have hD_pow : (D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (c_0 + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hD_pos.le hD_le_log c_0) (by linarith)
        rw [Real.rpow_add hd_pos, ← Real.sqrt_eq_rpow, mul_comm (Real.sqrt d_deg)]
        exact mul_le_mul_of_nonneg_right (hD_pow.trans hlog_pow) (Real.sqrt_nonneg _)
      exact hk_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le)
  exact hmain n hn1 d_deg k D_SoS hd_log2 hd_hi hk_nn hk_main

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (`docs/CHECKLIST.md` §2) -/

/-- Unconditional non-degenerate joint-hypothesis witness for `main_sos_lower_bound`: for any
`c_0` and `N₀`, there exist concrete `n ≥ N₀`, `d_deg ∈ [(log n)^2, n^(1/2)]`, nontrivial SoS
degree `D_SoS ≥ 2`, and `k > n / (8 d_deg)` satisfying all hypotheses of `main_sos_lower_bound`
(strictly inside the nontrivial pseudocalibration regime). -/
theorem main_hypotheses_nonvacuous (c_0 N₀ : ℕ) :
    ∃ (n D_SoS : ℕ) (d_deg k : ℝ),
      N₀ ≤ n ∧ 2 ≤ D_SoS ∧
      (Real.log (n : ℝ)) ^ 2 ≤ d_deg ∧
      d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2) ∧
      (n : ℝ) / (8 * d_deg) < k ∧
      k ≤ (n : ℝ) / ((D_SoS : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg) := by
  obtain ⟨N₁, hN₁⟩ := eventually_const_mul_log_le_rpow 1 ((1 : ℝ) / 4) (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_const_mul_log_le_rpow (16 * (2 : ℝ) ^ c_0) ((1 : ℝ) / 4)
    (by positivity) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := eventually_log_ge 2
  let n : ℕ := max (max N₀ N₁) (max N₂ N₃)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog2 : 2 ≤ Real.log (n : ℝ) := hN₃ n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg (α := ℝ) n)
    rw [h0, Real.log_zero] at hlog2; linarith
  let d_deg : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2)
  let k : ℝ := (n : ℝ) / ((2 : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg)
  refine ⟨n, 2, d_deg, k, hn0, le_rfl, ?_, le_rfl, ?_, by simp [k]⟩
  · have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa using hN₁ n hn1
    calc (Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = d_deg := by
          dsimp only [d_deg]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
  · have hsqrt : Real.sqrt d_deg = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      dsimp only [d_deg]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    have hlt : (2 : ℝ) ^ c_0 * Real.log (n : ℝ) * Real.sqrt d_deg < 8 * d_deg := by
      have h2 := hN₂ n hn2
      have hsq_eq : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = d_deg := by
        dsimp only [d_deg]; rw [← Real.rpow_add hn_pos]; norm_num
      have hpos4 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
      rw [hsqrt]
      calc (2 : ℝ) ^ c_0 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)
          < (16 * (2 : ℝ) ^ c_0 * Real.log (n : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            have : 0 < (2 : ℝ) ^ c_0 * Real.log (n : ℝ) := by positivity
            nlinarith
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h2 hpos4.le
        _ = d_deg := hsq_eq
        _ < 8 * d_deg := by
            have : 0 < d_deg := Real.rpow_pos_of_pos hn_pos _
            linarith
    exact div_lt_div_of_pos_left hn_pos (by positivity) hlt

end Papers.arxiv_2111_09250
