module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Bajaj, Eric Torng, Shaunak D.
   Bopardikar, Alexander Von Moll, Isaac Weintraub, Eloy Garcia, David W. Casbeer, "Competitive
   Perimeter Defense of Conical Environments", arXiv:2110.04667,
   https://arxiv.org/abs/2110.04667. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04667.StayNearPerimeter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem `thm:SNP` (Section 4.3)

This module formalizes the exact Pythagorean-triple counterexample instance and two independent
refutations of Theorem `thm:SNP` (`main.tex:571-628`) of *Competitive Perimeter Defense of
Conical Environments* (`arXiv:2110.04667`), using only standard Lean axioms.

## Main definitions

* `Papers.arxiv_2110_04667.snpCounterexampleInstance`: exact Pythagorean-triple problem
  instance (`θ = π / 2`, `ρ = 4 / 5`, `r = 3 / 5`, `v = 1 / 30`) with `n_s = 3`,
  `ρ / cos θ_s = 1`, `D = 48 / 25`, satisfying all standing hypotheses and both the literal
  (`main.tex:572`) and intended (`main.tex:534`) Theorem `thm:SNP` hypotheses.

## Main results

* `Papers.arxiv_2110_04667.snp_hypotheses_inhabited`: non-vacuity witness showing
  `snpCounterexampleInstance` satisfies all hypotheses of Theorem `thm:SNP`.
* `Papers.arxiv_2110_04667.snp_not_competitive_any_c` and
  `Papers.arxiv_2110_04667.snp_not_claimed_competitive` (Refutation 1 of Theorem `thm:SNP`):
  literal Algorithm `algo:SNP` is not `c`-competitive for any constant `c : ℝ`.
* `Papers.arxiv_2110_04667.snp_steady_state_not_claimed_competitive` (Refutation 2 of
  Theorem `thm:SNP`): even with interval 2 completely empty (`S_l^2 = ∅` for all `l`), SNP
  captures at most `12` intruders while a continuous-time offline trajectory captures all `52`,
  refuting `(3 n_s - 1) / 2 = 4` (`52 > 4 · 12`).
-/

public section

namespace Papers.arxiv_2110_04667

/-! ### Exact Pythagorean counterexample instance and non-vacuity (`θ = π/2, ρ = 4/5, r = 3/5`) -/

/-- Exact Pythagorean-triple problem instance (`θ = π / 2`, `ρ = 4 / 5`, `r = 3 / 5`, `v = 1 / 30`)
for verifying non-vacuity of Theorem `thm:SNP`'s hypotheses and refuting Theorem `thm:SNP`. -/
noncomputable def snpCounterexampleInstance : ProblemInstance where
  theta := Real.pi / 2
  rho := 4 / 5
  v := 1 / 30
  r := 3 / 5
  theta_pos := by positivity
  theta_le_pi := by linarith [Real.pi_pos]
  rho_pos := by norm_num
  rho_lt_one := by norm_num
  v_pos := by norm_num
  v_lt_one := by norm_num
  r_pos := by norm_num
  r_lt_rho := by norm_num

private theorem snpCE_cos_thetaS :
    Real.cos (snpThetaS snpCounterexampleInstance) = 4 / 5 := by
  rw [snpThetaS_eq]
  change Real.cos (Real.arctan ((3 / 5 : ℝ) / (4 / 5))) = 4 / 5
  rw [show (3 / 5 : ℝ) / (4 / 5) = 3 / 4 by norm_num, Real.cos_arctan]
  have h : (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem snpCE_sin_thetaS :
    Real.sin (snpThetaS snpCounterexampleInstance) = 3 / 5 := by
  rw [snpThetaS_eq]
  change Real.sin (Real.arctan ((3 / 5 : ℝ) / (4 / 5))) = 3 / 5
  rw [show (3 / 5 : ℝ) / (4 / 5) = 3 / 4 by norm_num, Real.sin_arctan]
  have h : (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem snpCE_cos_two_thetaS :
    Real.cos (2 * snpThetaS snpCounterexampleInstance) = 7 / 25 := by
  rw [Real.cos_two_mul, snpCE_cos_thetaS]
  norm_num

private theorem snpCE_sin_two_thetaS :
    Real.sin (2 * snpThetaS snpCounterexampleInstance) = 24 / 25 := by
  rw [Real.sin_two_mul, snpCE_sin_thetaS, snpCE_cos_thetaS]
  norm_num

private theorem snpCE_two_thetaS_lt_pi_div_two :
    2 * snpThetaS snpCounterexampleInstance < Real.pi / 2 := by
  linarith [snpThetaS_lt_pi_div_four snpCounterexampleInstance]

private theorem snpCE_pi_div_two_lt_three_thetaS :
    Real.pi / 2 < 3 * snpThetaS snpCounterexampleInstance := by
  have hcos3 : Real.cos (3 * snpThetaS snpCounterexampleInstance) = -(44 / 125) := by
    rw [show 3 * snpThetaS snpCounterexampleInstance =
        2 * snpThetaS snpCounterexampleInstance + snpThetaS snpCounterexampleInstance by ring,
      Real.cos_add, snpCE_cos_two_thetaS, snpCE_cos_thetaS, snpCE_sin_two_thetaS,
      snpCE_sin_thetaS]
    norm_num
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ Real.cos (3 * snpThetaS snpCounterexampleInstance) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [snpThetaS_pos snpCounterexampleInstance, Real.pi_pos], hle⟩
  linarith

private theorem snpCE_numSectors : snpNumSectors snpCounterexampleInstance = 3 := by
  rw [snpNumSectors_eq]
  have hθs := snpThetaS_pos snpCounterexampleInstance
  have h2 := snpCE_two_thetaS_lt_pi_div_two
  have h3 := snpCE_pi_div_two_lt_three_thetaS
  have hθ : snpCounterexampleInstance.theta = Real.pi / 2 := rfl
  rw [hθ, Nat.ceil_eq_iff (by norm_num)]
  push_cast
  constructor
  · exact (lt_div_iff₀ hθs).mpr (by linarith)
  · exact (div_le_iff₀ hθs).mpr (by linarith)

private theorem snpCE_restingRadius : snpRestingRadius snpCounterexampleInstance = 1 := by
  rw [snpRestingRadius_eq, snpCE_cos_thetaS]
  change (4 / 5 : ℝ) / (4 / 5) = 1
  norm_num

private theorem snpCE_maxDist : snpMaxDist snpCounterexampleInstance = 48 / 25 := by
  rw [snpMaxDist_eq, snpCE_numSectors, snpCE_restingRadius]
  have hlt : ((3 : ℝ) - 1) * snpThetaS snpCounterexampleInstance < Real.pi / 2 := by
    have := snpCE_two_thetaS_lt_pi_div_two; linarith
  simp only [Nat.cast_ofNat, hlt, ↓reduceIte]
  rw [show ((3 : ℝ) - 1) * snpThetaS snpCounterexampleInstance =
      2 * snpThetaS snpCounterexampleInstance by ring, snpCE_sin_two_thetaS]
  norm_num

private theorem snpCE_travelTime : snpCounterexampleInstance.travelTime = 6 := by
  rw [ProblemInstance.travelTime_eq]
  change (1 - 4 / 5 : ℝ) / (1 / 30) = 6
  norm_num

/-- Non-vacuity witness for Theorem `thm:SNP` (`main.tex:572, 534`): `snpCounterexampleInstance`
satisfies `n_s = 3`, `D = 48 / 25 > 0`, `3 D ≤ (1 - ρ) / v`, `ρ / cos θ_s ≤ 1`, AND both the
literal `main.tex:572` inequality `2 / (ρ cos θ_s) ≤ 2 D` and the intended `main.tex:534`
inequality `ρ / cos θ_s ≤ 2 D`. -/
theorem snp_hypotheses_inhabited :
    let P := snpCounterexampleInstance
    snpNumSectors P = 3 ∧
    0 < snpMaxDist P ∧
    3 * snpMaxDist P ≤ P.travelTime ∧
    snpRestingRadius P ≤ 1 ∧
    snpRestingRadius P ≤ 2 * snpMaxDist P ∧
    2 / (P.rho * Real.cos (snpThetaS P)) ≤ 2 * snpMaxDist P := by
  refine ⟨snpCE_numSectors, ?_, ?_, ?_, ?_, ?_⟩
  · rw [snpCE_maxDist]; norm_num
  · rw [snpCE_maxDist, snpCE_travelTime]; norm_num
  · rw [snpCE_restingRadius]
  · rw [snpCE_restingRadius, snpCE_maxDist]; norm_num
  · rw [snpCE_cos_thetaS, snpCE_maxDist]
    change 2 / ((4 / 5 : ℝ) * (4 / 5)) ≤ 2 * (48 / 25)
    norm_num

private theorem snpCE_sector_eq (l : Fin (snpNumSectors snpCounterexampleInstance)) :
    l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by
  have hl : l.val < 3 := snpCE_numSectors ▸ l.isLt
  omega

private theorem snpCE_restingAngle_vals (l : Fin (snpNumSectors snpCounterexampleInstance)) :
    (l.val = 0 →
      snpRestingAngle snpCounterexampleInstance l = -(2 * snpThetaS snpCounterexampleInstance)) ∧
    (l.val = 1 → snpRestingAngle snpCounterexampleInstance l = 0) ∧
    (l.val = 2 →
      snpRestingAngle snpCounterexampleInstance l = 2 * snpThetaS snpCounterexampleInstance) := by
  have h3 : (snpNumSectors snpCounterexampleInstance : ℝ) = 3 := by
    exact_mod_cast snpCE_numSectors
  rw [snpRestingAngle_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [h, h3] <;> push_cast <;> ring

private theorem snpCE_restingPt_coords (l : Fin (snpNumSectors snpCounterexampleInstance)) :
    (l.val = 0 → snpRestingPt snpCounterexampleInstance l = pt (7 / 25) (-(24 / 25))) ∧
    (l.val = 1 → snpRestingPt snpCounterexampleInstance l = pt 1 0) ∧
    (l.val = 2 → snpRestingPt snpCounterexampleInstance l = pt (7 / 25) (24 / 25)) := by
  have ha := snpCE_restingAngle_vals l
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [snpRestingPt_eq, snpCE_restingRadius, ha.1 h, polarPt_neg_angle, snpCE_cos_two_thetaS,
      snpCE_sin_two_thetaS]
    norm_num
  · rw [snpRestingPt_eq, snpCE_restingRadius, ha.2.1 h, polarPt_zero_angle]
  · rw [snpRestingPt_eq, snpCE_restingRadius, ha.2.2 h]
    ext i
    fin_cases i
    · simp [polarPt_apply_zero, snpCE_cos_two_thetaS]
    · simp [polarPt_apply_one, snpCE_sin_two_thetaS]

/-- Any point on the ray `[0, restingPt N_1]` stays strictly farther than `r = 3 / 5` from any
active intruder on ray `α = 2 θ_s` (sector `N_3`). -/
private theorem snpCE_ray0_miss_ray2 {s y : ℝ} (hs : 0 ≤ s) (hy : 4 / 5 ≤ y) :
    (3 / 5 : ℝ) < dist (s • pt (7 / 25) (-(24 / 25)))
      (polarPt y (2 * snpThetaS snpCounterexampleInstance)) := by
  refine lt_dist_of_sq_lt ?_
  rw [smul_pt, dist_sq_eq_coords]
  simp only [pt_apply_zero, pt_apply_one, polarPt_apply_zero, polarPt_apply_one,
    snpCE_cos_two_thetaS, snpCE_sin_two_thetaS]
  nlinarith

/-- Any point on the ray `[0, restingPt N_1]` stays strictly farther than `r = 3 / 5` from any
active intruder on ray `α = 0` (sector `N_2`). -/
private theorem snpCE_ray0_miss_ray1 {s y : ℝ} (hy : 4 / 5 ≤ y) :
    (3 / 5 : ℝ) < dist (s • pt (7 / 25) (-(24 / 25))) (polarPt y 0) := by
  refine lt_dist_of_sq_lt ?_
  rw [smul_pt, polarPt_zero_angle, dist_pt_sq]
  have hsq : 0 ≤ (s - (7 / 25 : ℝ) * y) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Refutation 1 of Theorem `thm:SNP`: unbounded competitive ratio for literal Algorithm 2 -/

/-- Refutation 1 of Theorem `thm:SNP` (`main.tex:571-628`): on `snpCounterexampleInstance`
(which satisfies every hypothesis of Theorem `thm:SNP` and `main.tex:534`), literal Algorithm
`algo:SNP` is not `c`-competitive for ANY constant `c : ℝ`, because at iteration `j = 1`
comparison **C1** sums only intervals `j + 2 = 3` and `j + 3 = 4` for sectors `l ≠ i`, completely
ignoring arbitrarily many intruders arriving in `S_3^2`. -/
theorem snp_not_competitive_any_c (c : ℝ) :
    let P := snpCounterexampleInstance
    let h := snp_hypotheses_inhabited
    ¬ IsCompetitive P (snpAlg P h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.1) c := by
  dsimp only
  intro hcomp
  set P := snpCounterexampleInstance
  have hhyp := snp_hypotheses_inhabited
  have hD_eq : snpMaxDist P = 48 / 25 := snpCE_maxDist
  have hD_pos : 0 < snpMaxDist P := hhyp.2.1
  have h3D : 3 * snpMaxDist P ≤ P.travelTime := hhyp.2.2.1
  have hR : snpRestingRadius P ≤ 1 := hhyp.2.2.2.1
  have hInit : snpRestingRadius P ≤ 2 * snpMaxDist P := hhyp.2.2.2.2.1
  have hθs := snpThetaS_pos P
  have h2θs := snpCE_two_thetaS_lt_pi_div_two
  let l0 : Fin (snpNumSectors P) := ⟨0, by rw [snpCE_numSectors]; norm_num⟩
  let l2 : Fin (snpNumSectors P) := ⟨2, by rw [snpCE_numSectors]; norm_num⟩
  have hl0_ang : snpRestingAngle P l0 = -(2 * snpThetaS P) := (snpCE_restingAngle_vals l0).1 rfl
  have hl2_ang : snpRestingAngle P l2 = 2 * snpThetaS P := (snpCE_restingAngle_vals l2).2.2 rfl
  let u1 : Intruder P :=
    ⟨0, le_rfl, -(2 * snpThetaS P), by change -(Real.pi / 2) ≤ _; linarith,
      by change _ ≤ Real.pi / 2; linarith⟩
  let u2 : Intruder P :=
    ⟨3 / 2 * snpMaxDist P, by positivity, 2 * snpThetaS P,
      by change -(Real.pi / 2) ≤ _; linarith, by change _ ≤ Real.pi / 2; linarith⟩
  let M : ℕ := Nat.floor (max c 1) + 1
  let I : InputInstance P := u1 :: List.replicate M u2
  have hu1_sec : inSnpSector P l0 u1.angle := by
    dsimp only [u1]; rw [← hl0_ang]; exact inSnpSector_self P l0
  have hu2_sec : inSnpSector P l2 u2.angle := by
    dsimp only [u2]; rw [← hl2_ang]; exact inSnpSector_self P l2
  have hu1_int : ∀ m, inSnpInterval P m u1.arrivalTime ↔ m = 1 := by
    intro m
    rw [inSnpInterval_iff]
    constructor
    · rintro ⟨hm1, hlo, _⟩
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hpos : 0 < ((m - 1 : ℕ) : ℝ) * snpMaxDist P := by
        have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
        nlinarith
      change _ ≤ (0 : ℝ) at hlo
      linarith
    · rintro rfl
      exact ⟨le_rfl, by simp [u1], by simp [u1, hD_pos]⟩
  have hu2_int : ∀ m, inSnpInterval P m u2.arrivalTime ↔ m = 2 := by
    intro m
    rw [inSnpInterval_iff]
    constructor
    · rintro ⟨hm1, hlo, hhi⟩
      change _ ≤ 3 / 2 * snpMaxDist P at hlo
      change 3 / 2 * snpMaxDist P < _ at hhi
      have hlo' : ((m - 1 : ℕ) : ℝ) ≤ 3 / 2 := by nlinarith
      have hhi' : 3 / 2 < (m : ℝ) := by nlinarith
      have hm_gt1 : 1 < m := by
        by_contra hle
        have : m = 1 := by omega
        subst this; norm_num at hhi'
      have hm_le2 : m ≤ 2 := by
        by_contra hgt
        have : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 1)
        linarith
      omega
    · rintro rfl
      refine ⟨by norm_num, ?_, ?_⟩ <;> dsimp only [u2] <;> push_cast <;> linarith
  have hcnt1 : ∀ l : Fin (snpNumSectors P),
      snpSectorCount P I l 1 = if l = l0 then 1 else 0 := by
    intro l
    classical
    rw [snpSectorCount_eq]
    simp only [I, List.filter_cons]
    have hrep : (List.replicate M u2).filter (fun u ↦ decide (inSnpSet P l 1 u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      rw [(List.mem_replicate.mp hu).2]
      simp only [decide_eq_true_eq, inSnpSet_iff, hu2_int]
      omega
    rw [hrep]
    by_cases hl : l = l0
    · subst hl
      have h1 : inSnpSet P l0 1 u1 := (inSnpSet_iff _ _ _ _).mpr ⟨hu1_sec, (hu1_int 1).mpr rfl⟩
      simp [h1]
    · have hnot : ¬ inSnpSet P l 1 u1 := fun h ↦
        hl (inSnpSector_unique P ((inSnpSet_iff _ _ _ _).mp h).1 hu1_sec)
      simp [hl, hnot]
  have hcnt_ge3 : ∀ (l : Fin (snpNumSectors P)) (m : ℕ), 3 ≤ m → snpSectorCount P I l m = 0 := by
    intro l m hm
    classical
    rw [snpSectorCount_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu
    simp only [I, List.mem_cons, List.mem_replicate] at hu
    simp only [decide_eq_true_eq, inSnpSet_iff]
    rcases hu with rfl | ⟨_, rfl⟩
    · rw [hu1_int]; omega
    · rw [hu2_int]; omega
  have hcnt_l0_2 : snpSectorCount P I l0 2 = 0 := by
    classical
    rw [snpSectorCount_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu
    simp only [I, List.mem_cons, List.mem_replicate] at hu
    simp only [decide_eq_true_eq, inSnpSet_iff]
    rcases hu with rfl | ⟨_, rfl⟩
    · rw [hu1_int]; omega
    · intro h; exact absurd (congrArg Fin.val (inSnpSector_unique P h.1 hu2_sec)) (by decide)
  have hinit : snpInitSector P I = l0 := snpInitSector_eq_of_unique_pos P I l0 hcnt1
  have hstay_all : ∀ m : ℕ, snpState P I m = .stay l0 := by
    intro m
    induction m with
    | zero => rw [snpState_zero, hinit]
    | succ k ih =>
      have heta0 : ∀ l, snpEta P I (k + 1) l0 l = 0 := by
        intro l
        rw [snpEta_eq]
        split_ifs
        · by_cases hk : k = 0
          · subst hk; simp [hcnt_l0_2, hcnt_ge3]
          · simp [hcnt_ge3 _ (k + 2) (by omega), hcnt_ge3 _ (k + 3) (by omega),
              hcnt_ge3 _ (k + 4) (by omega)]
        · simp [hcnt_ge3 _ (k + 3) (by omega), hcnt_ge3 _ (k + 4) (by omega)]
      have hc1 : snpChooseC1 P I (k + 1) l0 = l0 :=
        snpChooseC1_eq_self_of_max P I (k + 1) l0 fun l ↦ by rw [heta0 l, heta0 l0]
      exact snpState_succ_stay P I k l0 ih (snpShouldSwitch_false_of_choose_eq P I (k + 1) l0 hc1)
  have hmiss_u2 : ¬ capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u2 := by
    rw [capturedBy_iff]
    rintro ⟨t, htl, htu, hdist⟩
    have hstay' : ∀ m : ℕ, snpState P I m = .stay (snpInitSector P I) := by
      rw [hinit]; exact hstay_all
    obtain ⟨s, hs0, _, hpos⟩ := snpPos_on_ray_of_stay_all P I hstay' t
    rw [snpTrajectory_pos_eq, hpos, hinit, (snpCE_restingPt_coords l0).1 rfl,
      intruderPos_eq] at hdist
    have hy : 4 / 5 ≤ intruderRadius P u2 t := (intruderRadius_mem_Icc P u2 htl htu).1
    have hgt := snpCE_ray0_miss_ray2 hs0 hy
    change _ ≤ (3 / 5 : ℝ) at hdist
    linarith
  have halg_le : algReward P (snpAlg P hD_pos h3D hInit hR) I ≤ 1 := by
    rw [algReward_eq, snpAlg_run_eq]
    refine le_trans (captureCount_le_of_subset P _ I {⟨0, by simp [I]⟩} ?_) (by simp)
    intro k hk
    simp only [Finset.mem_singleton]
    ext
    change k.val = 0
    by_contra hne
    have hget : I.get k = u2 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hk_eq : k = ⟨n + 1, by simpa [hn] using k.isLt⟩ := Fin.ext hn
      rw [hk_eq]
      simp [I]
    rw [hget] at hk
    exact hmiss_u2 hk
  have hopt_ge : M ≤ optReward P I := by
    let p2 := snpRestingPt P l2
    have hp2_cone : inCone P.theta p2 := snpRestingPt_inCone P hR l2
    have hp2_dist : dist 0 p2 = 1 := by
      dsimp only [p2]
      rw [dist_zero_left, snpRestingPt_eq, norm_polarPt _ _ (le_of_lt (snpRestingRadius_pos P)),
        snpCE_restingRadius]
    let γ : Trajectory P :=
      { pos := linearMove 0 p2 0 1
        lipschitz := lipschitzWith_one_of_dist_le
          (dist_linearMove_le 0 p2 zero_lt_one (by linarith))
        in_cone := fun _ _ ↦ linearMove_inCone_from_zero hp2_cone }
    let S : Finset (Fin I.length) := Finset.univ.filter (fun k : Fin I.length ↦ 1 ≤ k.val)
    have hS_cap : ∀ k ∈ S, capturedBy P γ (I.get k) := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hget : I.get k = u2 := by
        have hne : k.val ≠ 0 := by omega
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hk_eq : k = ⟨n + 1, by simpa [hn] using k.isLt⟩ := Fin.ext hn
        rw [hk_eq]
        simp [I]
      rw [hget, capturedBy_iff]
      refine ⟨u2.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
      change dist (linearMove 0 p2 0 1 (u2.arrivalTime + P.travelTime))
        (intruderPos P u2 (u2.arrivalTime + P.travelTime)) ≤ P.r
      have hge1 : 1 ≤ u2.arrivalTime + P.travelTime := by
        dsimp only [u2]; rw [hD_eq, snpCE_travelTime]; norm_num
      rw [linearMove_ge_right 0 p2 zero_lt_one hge1, intruderPos_eq, intruderRadius_perim]
      exact dist_snpRestingPt_perim_le P l2 (abs_sub_snpRestingAngle_of_inSnpSector P hu2_sec)
    have hS_card : S.card = M := by
      have hbij : S.card = (Finset.univ : Finset (Fin M)).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨k.val - 1, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have := k.isLt; simp only [I, List.length_cons, List.length_replicate] at this
          omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv : a.val - 1 = b.val - 1 := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + 1, by simp [I]⟩, ?_, by simp⟩
          simp [S]
      simpa using hbij
    exact le_trans (le_of_eq hS_card.symm)
      (le_trans (card_le_captureCount_of_subset P γ I S hS_cap) (captureCount_le_optReward P γ I))
  rw [isCompetitive_iff] at hcomp
  have hI := hcomp.2 I
  have hM_gt : c < (M : ℝ) := by
    have hlt : max c 1 < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    exact lt_of_le_of_lt (le_max_left c 1) hlt
  have hopt_cast : (M : ℝ) ≤ (optReward P I : ℝ) := by exact_mod_cast hopt_ge
  have halg_cast : (algReward P (snpAlg P hD_pos h3D hInit hR) I : ℝ) ≤ 1 := by
    exact_mod_cast halg_le
  nlinarith [hcomp.1]

/-- Corollary of Refutation 1: literal Algorithm `algo:SNP` fails the claimed `(3 n_s - 1) / 2`
competitive bound of Theorem `thm:SNP` (`main.tex:572`). -/
theorem snp_not_claimed_competitive :
    let P := snpCounterexampleInstance
    let h := snp_hypotheses_inhabited
    ¬ IsCompetitive P (snpAlg P h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.1)
      ((3 * (snpNumSectors P : ℝ) - 1) / 2) :=
  snp_not_competitive_any_c _

/-! ### Refutation 2 of Theorem `thm:SNP`: steady-state counterexample with `S^2 = ∅` -/

/-- Refutation 2 of Theorem `thm:SNP` (`main.tex:571-628`): even on an input instance whose
second interval is completely empty (`S_l^2 = ∅` for every sector `l`, ruling out any
initialization artifact), SNP stays in sector `N_1` throughout and captures at most `12` intruders
while a valid continuous-time offline trajectory captures all `52` intruders, refuting the claimed
competitive ratio `(3 n_s - 1) / 2 = 4` (`52 > 4 · 12`). -/
theorem snp_steady_state_not_claimed_competitive :
    let P := snpCounterexampleInstance
    let h := snp_hypotheses_inhabited
    ∃ I : InputInstance P,
      (∀ l : Fin (snpNumSectors P), snpSectorCount P I l 2 = 0) ∧
      ((3 * (snpNumSectors P : ℝ) - 1) / 2) *
        (algReward P (snpAlg P h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.1) I : ℝ) <
      (optReward P I : ℝ) := by
  dsimp only
  classical
  set P := snpCounterexampleInstance
  have hhyp := snp_hypotheses_inhabited
  have hD_eq : snpMaxDist P = 48 / 25 := snpCE_maxDist
  have hD_pos : 0 < snpMaxDist P := hhyp.2.1
  have h3D : 3 * snpMaxDist P ≤ P.travelTime := hhyp.2.2.1
  have hR : snpRestingRadius P ≤ 1 := hhyp.2.2.2.1
  have hInit : snpRestingRadius P ≤ 2 * snpMaxDist P := hhyp.2.2.2.2.1
  have hθs := snpThetaS_pos P
  have h2θs := snpCE_two_thetaS_lt_pi_div_two
  let l0 : Fin (snpNumSectors P) := ⟨0, by rw [snpCE_numSectors]; norm_num⟩
  let l1 : Fin (snpNumSectors P) := ⟨1, by rw [snpCE_numSectors]; norm_num⟩
  let l2 : Fin (snpNumSectors P) := ⟨2, by rw [snpCE_numSectors]; norm_num⟩
  have hl0_ang : snpRestingAngle P l0 = -(2 * snpThetaS P) := (snpCE_restingAngle_vals l0).1 rfl
  have hl1_ang : snpRestingAngle P l1 = 0 := (snpCE_restingAngle_vals l1).2.1 rfl
  have hl2_ang : snpRestingAngle P l2 = 2 * snpThetaS P := (snpCE_restingAngle_vals l2).2.2 rfl
  let D : ℝ := snpMaxDist P
  let b1 : Intruder P := ⟨(1 / 100 : ℝ) * D, by positivity, -(2 * snpThetaS P),
    by change -(Real.pi / 2) ≤ _; linarith, by change _ ≤ Real.pi / 2; linarith⟩
  let b2 : Intruder P := ⟨(201 / 100 : ℝ) * D, by positivity, 2 * snpThetaS P,
    by change -(Real.pi / 2) ≤ _; linarith, by change _ ≤ Real.pi / 2; linarith⟩
  let b3 : Intruder P := ⟨(275 / 100 : ℝ) * D, by positivity, 0,
    by change -(Real.pi / 2) ≤ _; linarith [Real.pi_pos],
    by change _ ≤ Real.pi / 2; linarith [Real.pi_pos]⟩
  let b4 : Intruder P := ⟨(350 / 100 : ℝ) * D, by positivity, -(2 * snpThetaS P),
    by change -(Real.pi / 2) ≤ _; linarith, by change _ ≤ Real.pi / 2; linarith⟩
  let b5 : Intruder P := ⟨(425 / 100 : ℝ) * D, by positivity, 0,
    by change -(Real.pi / 2) ≤ _; linarith [Real.pi_pos],
    by change _ ≤ Real.pi / 2; linarith [Real.pi_pos]⟩
  let b6 : Intruder P := ⟨(499 / 100 : ℝ) * D, by positivity, 2 * snpThetaS P,
    by change -(Real.pi / 2) ≤ _; linarith, by change _ ≤ Real.pi / 2; linarith⟩
  let I : InputInstance P :=
    [b1] ++ List.replicate 10 b2 ++ List.replicate 10 b3 ++
      List.replicate 11 b4 ++ List.replicate 10 b5 ++ List.replicate 10 b6
  have hb1_sec : inSnpSector P l0 b1.angle := by
    dsimp only [b1]; rw [← hl0_ang]; exact inSnpSector_self P l0
  have hb2_sec : inSnpSector P l2 b2.angle := by
    dsimp only [b2]; rw [← hl2_ang]; exact inSnpSector_self P l2
  have hb3_sec : inSnpSector P l1 b3.angle := by
    dsimp only [b3]; rw [← hl1_ang]; exact inSnpSector_self P l1
  have hb4_sec : inSnpSector P l0 b4.angle := by
    dsimp only [b4]; rw [← hl0_ang]; exact inSnpSector_self P l0
  have hb5_sec : inSnpSector P l1 b5.angle := by
    dsimp only [b5]; rw [← hl1_ang]; exact inSnpSector_self P l1
  have hb6_sec : inSnpSector P l2 b6.angle := by
    dsimp only [b6]; rw [← hl2_ang]; exact inSnpSector_self P l2
  have hint_iff : ∀ (c : ℝ) (k : ℕ), 1 ≤ k → ((k - 1 : ℕ) : ℝ) ≤ c → c < (k : ℝ) →
      ∀ m : ℕ, inSnpInterval P m (c * D) ↔ m = k := by
    intro c k hk1 hlo hhi m
    rw [inSnpInterval_iff]
    constructor
    · rintro ⟨hm1, hml, hmu⟩
      have hml' : ((m - 1 : ℕ) : ℝ) ≤ c := by nlinarith
      have hmu' : c < (m : ℝ) := by nlinarith
      have h1 : (k - 1 : ℝ) < (m : ℝ) :=
        lt_of_le_of_lt (by rw [Nat.cast_sub hk1, Nat.cast_one] at hlo; exact hlo) hmu'
      have h2 : ((m - 1 : ℕ) : ℝ) < (k : ℝ) := lt_of_le_of_lt hml' hhi
      have h1' : k - 1 < m := by
        have : ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by rw [Nat.cast_sub hk1, Nat.cast_one]; exact h1
        exact_mod_cast this
      have h2' : m - 1 < k := by exact_mod_cast h2
      omega
    · rintro rfl
      exact ⟨hk1, by nlinarith, by nlinarith⟩
  have hb1_int : ∀ m, inSnpInterval P m b1.arrivalTime ↔ m = 1 :=
    hint_iff (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
  have hb2_int : ∀ m, inSnpInterval P m b2.arrivalTime ↔ m = 3 :=
    hint_iff (201 / 100) 3 (by norm_num) (by norm_num) (by norm_num)
  have hb3_int : ∀ m, inSnpInterval P m b3.arrivalTime ↔ m = 3 :=
    hint_iff (275 / 100) 3 (by norm_num) (by norm_num) (by norm_num)
  have hb4_int : ∀ m, inSnpInterval P m b4.arrivalTime ↔ m = 4 :=
    hint_iff (350 / 100) 4 (by norm_num) (by norm_num) (by norm_num)
  have hb5_int : ∀ m, inSnpInterval P m b5.arrivalTime ↔ m = 5 :=
    hint_iff (425 / 100) 5 (by norm_num) (by norm_num) (by norm_num)
  have hb6_int : ∀ m, inSnpInterval P m b6.arrivalTime ↔ m = 5 :=
    hint_iff (499 / 100) 5 (by norm_num) (by norm_num) (by norm_num)
  have hrep_len : ∀ (n : ℕ) (u : Intruder P) (l : Fin (snpNumSectors P)) (m : ℕ),
      ((List.replicate n u).filter (fun w ↦ decide (inSnpSet P l m w))).length =
        if inSnpSet P l m u then n else 0 := by
    intro n u l m
    by_cases h : inSnpSet P l m u
    · simp only [h, ↓reduceIte]
      have : (List.replicate n u).filter (fun w ↦ decide (inSnpSet P l m w)) =
          List.replicate n u := by
        rw [List.filter_eq_self]
        intro w hw; rw [(List.mem_replicate.mp hw).2]; simp [h]
      simp [this]
    · simp only [h, ↓reduceIte]
      have : (List.replicate n u).filter (fun w ↦ decide (inSnpSet P l m w)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw; rw [(List.mem_replicate.mp hw).2]; simp [h]
      simp [this]
  have hcnt_formula : ∀ (l : Fin (snpNumSectors P)) (m : ℕ),
      snpSectorCount P I l m =
        (if l = l0 ∧ m = 1 then 1 else 0) +
        (if l = l2 ∧ m = 3 then 10 else 0) +
        (if l = l1 ∧ m = 3 then 10 else 0) +
        (if l = l0 ∧ m = 4 then 11 else 0) +
        (if l = l1 ∧ m = 5 then 10 else 0) +
        (if l = l2 ∧ m = 5 then 10 else 0) := by
    intro l m
    classical
    rw [snpSectorCount_eq]
    simp only [I, List.filter_append, List.length_append]
    have hs : ∀ {u : Intruder P} {l₀ : Fin (snpNumSectors P)} {k : ℕ},
        inSnpSector P l₀ u.angle → (∀ r, inSnpInterval P r u.arrivalTime ↔ r = k) →
        (inSnpSet P l m u ↔ l = l₀ ∧ m = k) := by
      intro u l₀ k hsec hint
      rw [inSnpSet_iff]
      constructor
      · rintro ⟨hs1, hi1⟩
        exact ⟨inSnpSector_unique P hs1 hsec, (hint m).mp hi1⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hsec, (hint m).mpr rfl⟩
    have h1 : (([b1] : InputInstance P).filter (fun w ↦ decide (inSnpSet P l m w))).length =
        if l = l0 ∧ m = 1 then 1 else 0 := by
      simpa only [List.replicate_one, hs hb1_sec hb1_int] using hrep_len 1 b1 l m
    simp only [h1, hrep_len, hs hb2_sec hb2_int, hs hb3_sec hb3_int, hs hb4_sec hb4_int,
      hs hb5_sec hb5_int, hs hb6_sec hb6_int]
  have hcnt_m2 : ∀ l : Fin (snpNumSectors P), snpSectorCount P I l 2 = 0 := by
    intro l; rw [hcnt_formula]; norm_num
  have hinit : snpInitSector P I = l0 :=
    snpInitSector_eq_of_unique_pos P I l0 fun l ↦ by rw [hcnt_formula]; simp
  have hstay_all : ∀ m : ℕ, snpState P I m = .stay l0 := by
    intro m
    induction m with
    | zero => rw [snpState_zero, hinit]
    | succ k ih =>
      have hl0_max : ∀ l : Fin (snpNumSectors P),
          snpEta P I (k + 1) l0 l ≤ snpEta P I (k + 1) l0 l0 := by
        intro l
        rcases snpCE_sector_eq l with h0 | h1 | h2
        · have : l = l0 := Fin.ext h0; rw [this]
        · have hl : l = l1 := Fin.ext h1
          have hne : l1 ≠ l0 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          have hne2 : l1 ≠ l2 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          have hne02 : l0 ≠ l2 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          rw [hl, snpEta_eq, snpEta_eq]
          simp only [hne, ↓reduceIte, hcnt_formula, hne.symm, hne2, hne02, false_and, true_and,
            ↓reduceIte]
          rcases k with _ | _ | _ | _ | k <;> simp
        · have hl : l = l2 := Fin.ext h2
          have hne : l2 ≠ l0 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          have hne1 : l2 ≠ l1 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          have hne01 : l0 ≠ l1 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
          rw [hl, snpEta_eq, snpEta_eq]
          simp only [hne, ↓reduceIte, hcnt_formula, hne.symm, hne1, hne01, false_and, true_and,
            ↓reduceIte]
          rcases k with _ | _ | _ | _ | k <;> simp
      have hc1 : snpChooseC1 P I (k + 1) l0 = l0 :=
        snpChooseC1_eq_self_of_max P I (k + 1) l0 hl0_max
      exact snpState_succ_stay P I k l0 ih (snpShouldSwitch_false_of_choose_eq P I (k + 1) l0 hc1)
  have hstay' : ∀ m : ℕ, snpState P I m = .stay (snpInitSector P I) := by
    rw [hinit]; exact hstay_all
  have hmiss_l2 : ∀ u : Intruder P, u.angle = 2 * snpThetaS P →
      ¬ capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u := by
    intro u hu
    rw [capturedBy_iff]
    rintro ⟨t, htl, htu, hdist⟩
    obtain ⟨s, hs0, _, hpos⟩ := snpPos_on_ray_of_stay_all P I hstay' t
    rw [snpTrajectory_pos_eq, hpos, hinit, (snpCE_restingPt_coords l0).1 rfl, intruderPos_eq,
      hu] at hdist
    have hy : 4 / 5 ≤ intruderRadius P u t := (intruderRadius_mem_Icc P u htl htu).1
    have hgt := snpCE_ray0_miss_ray2 hs0 hy
    change _ ≤ (3 / 5 : ℝ) at hdist
    linarith
  have hmiss_l1 : ∀ u : Intruder P, u.angle = 0 →
      ¬ capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u := by
    intro u hu
    rw [capturedBy_iff]
    rintro ⟨t, htl, htu, hdist⟩
    obtain ⟨s, _, _, hpos⟩ := snpPos_on_ray_of_stay_all P I hstay' t
    rw [snpTrajectory_pos_eq, hpos, hinit, (snpCE_restingPt_coords l0).1 rfl, intruderPos_eq,
      hu] at hdist
    have hy : 4 / 5 ≤ intruderRadius P u t := (intruderRadius_mem_Icc P u htl htu).1
    have hgt := snpCE_ray0_miss_ray1 (s := s) hy
    change _ ≤ (3 / 5 : ℝ) at hdist
    linarith
  have hI_len : I.length = 52 := by simp [I]
  have halg_le : algReward P (snpAlg P hD_pos h3D hInit hR) I ≤ 12 := by
    rw [algReward_eq, snpAlg_run_eq]
    classical
    let capSet : Finset (Fin I.length) :=
      Finset.univ.filter fun k : Fin I.length ↦ (I.get k).angle = -(2 * snpThetaS P)
    have hsub : captureCount P (snpTrajectory P hD_pos h3D hInit hR I) I ≤ capSet.card := by
      apply captureCount_le_of_subset
      intro k hk
      simp only [capSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : I.get k ∈ I := List.get_mem I k
      simp only [I, List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
      rcases hmem with ((((heq | ⟨_, heq⟩) | ⟨_, heq⟩) | ⟨_, heq⟩) | ⟨_, heq⟩) | ⟨_, heq⟩
      · rw [heq]
      · rw [heq] at hk; exact absurd hk (hmiss_l2 b2 rfl)
      · rw [heq] at hk; exact absurd hk (hmiss_l1 b3 rfl)
      · rw [heq]
      · rw [heq] at hk; exact absurd hk (hmiss_l1 b5 rfl)
      · rw [heq] at hk; exact absurd hk (hmiss_l2 b6 rfl)
    have hcard_le : capSet.card = 12 := by
      have hcf : ∀ (L : InputInstance P),
          (Finset.univ.filter fun k : Fin L.length ↦
            (L.get k).angle = -(2 * snpThetaS P)).card =
          (L.filter fun u ↦ decide (u.angle = -(2 * snpThetaS P))).length := by
        intro L
        induction L with
        | nil => simp
        | cons a l ih =>
          simp only [List.filter_cons, List.length_cons]
          have hsp : (Finset.univ.filter fun k : Fin (l.length + 1) ↦
                ((a :: l).get k).angle = -(2 * snpThetaS P)).card =
              (if a.angle = -(2 * snpThetaS P) then 1 else 0) +
              (Finset.univ.filter fun k : Fin l.length ↦
                (l.get k).angle = -(2 * snpThetaS P)).card := by
            rw [Fin.card_filter_univ_succ]
            by_cases ha : a.angle = -(2 * snpThetaS P) <;> simp [ha, add_comm]
          rw [hsp, ih]
          by_cases ha : a.angle = -(2 * snpThetaS P) <;> simp [ha, add_comm]
      have hrep_ang : ∀ (n : ℕ) (u : Intruder P),
          ((List.replicate n u).filter (fun w ↦ decide (w.angle = -(2 * snpThetaS P)))).length =
            if u.angle = -(2 * snpThetaS P) then n else 0 := by
        intro n u
        by_cases h : u.angle = -(2 * snpThetaS P)
        · simp only [h, ↓reduceIte]
          have : (List.replicate n u).filter (fun w ↦ decide (w.angle = -(2 * snpThetaS P))) =
              List.replicate n u := by
            rw [List.filter_eq_self]
            intro w hw; rw [(List.mem_replicate.mp hw).2]; simp [h]
          simp [this]
        · simp only [h, ↓reduceIte]
          have : (List.replicate n u).filter (fun w ↦ decide (w.angle = -(2 * snpThetaS P))) =
              [] := by
            rw [List.filter_eq_nil_iff]
            intro w hw; rw [(List.mem_replicate.mp hw).2]; simp [h]
          simp [this]
      rw [hcf I]
      simp only [I, List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
        hrep_ang]
      have hne1 : (0 : ℝ) ≠ -(2 * snpThetaS P) := by linarith
      have hne2 : 2 * snpThetaS P ≠ -(2 * snpThetaS P) := by linarith
      simp [b1, b2, b3, b4, b5, b6, hne1, hne2]
    omega
  -- Construct an explicit continuous-time offline trajectory capturing ALL 52 intruders.
  have hopt_eq : optReward P I = 52 := by
    let p0 := snpRestingPt P l0
    let p1 := snpRestingPt P l1
    let p2 := snpRestingPt P l2
    have hp0_eq : p0 = pt (7 / 25) (-(24 / 25)) := (snpCE_restingPt_coords l0).1 rfl
    have hp1_eq : p1 = pt 1 0 := (snpCE_restingPt_coords l1).2.1 rfl
    have hp2_eq : p2 = pt (7 / 25) (24 / 25) := (snpCE_restingPt_coords l2).2.2 rfl
    have hp0_c : inCone P.theta p0 := snpRestingPt_inCone P hR l0
    have hp1_c : inCone P.theta p1 := snpRestingPt_inCone P hR l1
    have hp2_c : inCone P.theta p2 := snpRestingPt_inCone P hR l2
    have hθ_eq : P.theta ≤ Real.pi / 2 := le_rfl
    have hd_0_p0 : dist 0 p0 ≤ 1 := by
      dsimp only [p0]
      rw [dist_zero_left, snpRestingPt_eq, norm_polarPt _ _ (le_of_lt (snpRestingRadius_pos P)),
        snpCE_restingRadius]
    have hd_p0_p2 : dist p0 p2 ≤ 48 / 25 := by
      refine dist_le_of_sq_le (by norm_num) ?_
      rw [hp0_eq, hp2_eq, dist_pt_sq]; norm_num
    have hd_p2_p1 : dist p2 p1 ≤ 6 / 5 := by
      refine dist_le_of_sq_le (by norm_num) ?_
      rw [hp2_eq, hp1_eq, dist_pt_sq]; norm_num
    have hd_p1_p0 : dist p1 p0 ≤ 6 / 5 := by
      refine dist_le_of_sq_le (by norm_num) ?_
      rw [hp1_eq, hp0_eq, dist_pt_sq]; norm_num
    have hd_p0_p1 : dist p0 p1 ≤ 6 / 5 := by rw [dist_comm]; exact hd_p1_p0
    have hd_p1_p2 : dist p1 p2 ≤ 6 / 5 := by rw [dist_comm]; exact hd_p2_p1
    set T1 : ℝ := b1.arrivalTime + P.travelTime
    set T2 : ℝ := b2.arrivalTime + P.travelTime
    set T3 : ℝ := b3.arrivalTime + P.travelTime
    set T4 : ℝ := b4.arrivalTime + P.travelTime
    set T5 : ℝ := b5.arrivalTime + P.travelTime
    set T6 : ℝ := b6.arrivalTime + P.travelTime
    have hT1 : T1 = 1 / 100 * (48 / 25) + 6 := by
      dsimp only [T1, b1, D]; rw [hD_eq, snpCE_travelTime]
    have hT2 : T2 = 201 / 100 * (48 / 25) + 6 := by
      dsimp only [T2, b2, D]; rw [hD_eq, snpCE_travelTime]
    have hT3 : T3 = 275 / 100 * (48 / 25) + 6 := by
      dsimp only [T3, b3, D]; rw [hD_eq, snpCE_travelTime]
    have hT4 : T4 = 350 / 100 * (48 / 25) + 6 := by
      dsimp only [T4, b4, D]; rw [hD_eq, snpCE_travelTime]
    have hT5 : T5 = 425 / 100 * (48 / 25) + 6 := by
      dsimp only [T5, b5, D]; rw [hD_eq, snpCE_travelTime]
    have hT6 : T6 = 499 / 100 * (48 / 25) + 6 := by
      dsimp only [T6, b6, D]; rw [hD_eq, snpCE_travelTime]
    have hT01 : 0 < T1 := by linarith
    have hT12 : T1 < T2 := by linarith
    have hT23 : T2 < T3 := by linarith
    have hT34 : T3 < T4 := by linarith
    have hT45 : T4 < T5 := by linarith
    have hT56 : T5 < T6 := by linarith
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ T1 then linearMove 0 p0 0 T1 t
      else if t ≤ T2 then linearMove p0 p2 T1 T2 t
      else if t ≤ T3 then linearMove p2 p1 T2 T3 t
      else if t ≤ T4 then linearMove p1 p0 T3 T4 t
      else if t ≤ T5 then linearMove p0 p1 T4 T5 t
      else linearMove p1 p2 T5 T6 t
    have hf1 : f T1 = p0 := by
      simp only [f, le_rfl, ↓reduceIte, linearMove_ge_right _ _ hT01 le_rfl]
    have hf2 : f T2 = p2 := by
      simp only [f, not_le.mpr hT12, le_rfl, ↓reduceIte, linearMove_ge_right _ _ hT12 le_rfl]
    have hf3 : f T3 = p1 := by
      simp only [f, not_le.mpr (lt_trans hT12 hT23), not_le.mpr hT23,
        le_rfl, ↓reduceIte, linearMove_ge_right _ _ hT23 le_rfl]
    have hf4 : f T4 = p0 := by
      simp only [f, not_le.mpr (lt_trans hT12 (lt_trans hT23 hT34)),
        not_le.mpr (lt_trans hT23 hT34), not_le.mpr hT34, le_rfl, ↓reduceIte,
        linearMove_ge_right _ _ hT34 le_rfl]
    have hf5 : f T5 = p1 := by
      simp only [f, not_le.mpr (lt_trans hT12 (lt_trans hT23 (lt_trans hT34 hT45))),
        not_le.mpr (lt_trans hT23 (lt_trans hT34 hT45)),
        not_le.mpr (lt_trans hT34 hT45), not_le.mpr hT45,
        le_rfl, ↓reduceIte, linearMove_ge_right _ _ hT45 le_rfl]
    have hf6 : f T6 = p2 := by
      simp only [f, not_le.mpr (lt_trans hT12 (lt_trans hT23 (lt_trans hT34 (lt_trans hT45 hT56)))),
        not_le.mpr (lt_trans hT23 (lt_trans hT34 (lt_trans hT45 hT56))),
        not_le.mpr (lt_trans hT34 (lt_trans hT45 hT56)),
        not_le.mpr (lt_trans hT45 hT56), not_le.mpr hT56, ↓reduceIte,
        linearMove_ge_right _ _ hT56 le_rfl]
    have hlip : LipschitzWith 1 f := by
      have hglue : ∀ {c : ℝ} {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 2)},
          (∀ x y, dist (f₁ x) (f₁ y) ≤ |x - y|) →
          (∀ x y, dist (f₂ x) (f₂ y) ≤ |x - y|) →
          f₁ c = f₂ c →
          ∀ x y,
            dist (if x ≤ c then f₁ x else f₂ x) (if y ≤ c then f₁ y else f₂ y) ≤ |x - y| := by
        intro c f₁ f₂ h₁ h₂ hjoin
        refine dist_le_of_split (c := c) ?_ ?_
        · intro x y hx hy
          simp only [hx, hy, ↓reduceIte]
          exact h₁ x y
        · intro x y hx hy
          have heq : ∀ z, c ≤ z → (if z ≤ c then f₁ z else f₂ z) = f₂ z := by
            intro z hz
            rcases eq_or_lt_of_le hz with rfl | hgt
            · simp only [le_rfl, ↓reduceIte, hjoin]
            · simp only [not_le.mpr hgt, ↓reduceIte]
          rw [heq x hx, heq y hy]
          exact h₂ x y
      have h5 := hglue (c := T5)
        (dist_linearMove_le p0 p1 hT45 (by linarith [hT4, hT5, hd_p0_p1]))
        (dist_linearMove_le p1 p2 hT56 (by linarith [hT5, hT6, hd_p1_p2]))
        (by rw [linearMove_ge_right _ _ hT45 le_rfl, linearMove_le_left _ _ hT56 le_rfl])
      have h4 := hglue (c := T4)
        (dist_linearMove_le p1 p0 hT34 (by linarith [hT3, hT4, hd_p1_p0])) h5
        (by simp only [le_of_lt hT45, ↓reduceIte,
          linearMove_ge_right _ _ hT34 le_rfl, linearMove_le_left _ _ hT45 le_rfl])
      have h3 := hglue (c := T3)
        (dist_linearMove_le p2 p1 hT23 (by linarith [hT2, hT3, hd_p2_p1])) h4
        (by simp only [le_of_lt hT34, ↓reduceIte,
          linearMove_ge_right _ _ hT23 le_rfl, linearMove_le_left _ _ hT34 le_rfl])
      have h2 := hglue (c := T2)
        (dist_linearMove_le p0 p2 hT12 (by linarith [hT1, hT2, hd_p0_p2])) h3
        (by simp only [le_of_lt hT23, ↓reduceIte,
          linearMove_ge_right _ _ hT12 le_rfl, linearMove_le_left _ _ hT23 le_rfl])
      have h1 := hglue (c := T1)
        (dist_linearMove_le 0 p0 hT01 (by linarith [hT1, hd_0_p0])) h2
        (by simp only [le_of_lt hT12, ↓reduceIte,
          linearMove_ge_right _ _ hT01 le_rfl, linearMove_le_left _ _ hT12 le_rfl])
      exact lipschitzWith_one_of_dist_le h1
    have hcone : ∀ t, 0 ≤ t → inCone P.theta (f t) := by
      intro t _
      unfold f
      split_ifs
      · exact linearMove_inCone_from_zero hp0_c
      · exact linearMove_inCone_of_le_pi_div_two hθ_eq hp0_c hp2_c
      · exact linearMove_inCone_of_le_pi_div_two hθ_eq hp2_c hp1_c
      · exact linearMove_inCone_of_le_pi_div_two hθ_eq hp1_c hp0_c
      · exact linearMove_inCone_of_le_pi_div_two hθ_eq hp0_c hp1_c
      · exact linearMove_inCone_of_le_pi_div_two hθ_eq hp1_c hp2_c
    let γ : Trajectory P := ⟨f, hlip, hcone⟩
    have hcap_all : ∀ u ∈ I, capturedBy P γ u := by
      intro u hu
      simp only [I, List.mem_append, List.mem_singleton, List.mem_replicate] at hu
      rw [capturedBy_iff]
      rcases hu with ((((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · refine ⟨T1, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T1) (intruderPos P b1 T1) ≤ P.r
        rw [hf1, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l0 (abs_sub_snpRestingAngle_of_inSnpSector P hb1_sec)
      · refine ⟨T2, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T2) (intruderPos P b2 T2) ≤ P.r
        rw [hf2, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l2 (abs_sub_snpRestingAngle_of_inSnpSector P hb2_sec)
      · refine ⟨T3, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T3) (intruderPos P b3 T3) ≤ P.r
        rw [hf3, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l1 (abs_sub_snpRestingAngle_of_inSnpSector P hb3_sec)
      · refine ⟨T4, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T4) (intruderPos P b4 T4) ≤ P.r
        rw [hf4, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l0 (abs_sub_snpRestingAngle_of_inSnpSector P hb4_sec)
      · refine ⟨T5, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T5) (intruderPos P b5 T5) ≤ P.r
        rw [hf5, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l1 (abs_sub_snpRestingAngle_of_inSnpSector P hb5_sec)
      · refine ⟨T6, by linarith [P.travelTime_pos], le_rfl, ?_⟩
        change dist (f T6) (intruderPos P b6 T6) ≤ P.r
        rw [hf6, intruderPos_eq, intruderRadius_perim]
        exact dist_snpRestingPt_perim_le P l2 (abs_sub_snpRestingAngle_of_inSnpSector P hb6_sec)
    apply le_antisymm (by rw [← hI_len]; exact optReward_le_length P I)
    have hcnt : captureCount P γ I = 52 := by
      rw [captureCount_eq_length_of_forall P γ I hcap_all, hI_len]
    exact le_trans (le_of_eq hcnt.symm) (captureCount_le_optReward P γ I)
  refine ⟨I, hcnt_m2, ?_⟩
  have hcoef : (3 * (snpNumSectors P : ℝ) - 1) / 2 = 4 := by
    rw [snpCE_numSectors]
    norm_num
  rw [hcoef, hopt_eq]
  have halg_cast : (algReward P (snpAlg P hD_pos h3D hInit hR) I : ℝ) ≤ 12 := by
    exact_mod_cast halg_le
  push_cast
  linarith

end Papers.arxiv_2110_04667
