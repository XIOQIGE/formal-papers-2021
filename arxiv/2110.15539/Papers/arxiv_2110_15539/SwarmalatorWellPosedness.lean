module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SwarmalatorBounds

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic

/-!
# Section 2.2: Global Swarmalator Well-Posedness and Minimal-Distance Lower Bound

Proves the uniform minimal-distance lower bound on `[0, T]` (`minDist_ge_of_posDeriv_Icc`), its
global-solution consequence (`minDist_ge_of_isSwarmalatorSolution`), and Proposition 2.2
(`proposition_2_2`) of Ha, Park, and Yang (`arXiv:2110.15539v1`).
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

private lemma pi_pair_diff_norm_le {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (f g : Fin N → E) (i j : Fin N) : ‖(f j - f i) - (g j - g i)‖ ≤ 2 * ‖f - g‖ := by
  rw [show (f j - f i) - (g j - g i) = (f j - g j) - (f i - g i) by abel]
  have hj : ‖f j - g j‖ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) j
  have hi : ‖f i - g i‖ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) i
  exact (norm_sub_le _ _).trans (by linarith)

private lemma minDist_ge_ordered_step {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) {T : ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ} (hX0 : X 0 = X₀)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hX_nc : ∀ t ∈ Icc 0 T, IsNoncollisional (X t))
    (hX_ode : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) t) :
    ∀ k ≤ numPairs N - 1, ∀ t ∈ Icc 0 T,
      minDistStep S X₀ k ≤ orderedDist (X t) (numPairs N - 1 - k) := by
  intro k
  induction k with
  | zero =>
    intro _ t₁ ht₁
    by_contra hlt
    have ht₁_lt : maxDist (X t₁) < minDistStep S X₀ 0 := by
      simpa only [Nat.sub_zero, orderedDist_last S.hN] using not_le.mp hlt
    let δ_star := nextDeltaNum S X₀ 1
    have hδ_pos := nextDeltaNum_pos S hX₀ one_pos
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast S.hN
    have hstep_lt : δ_star / (2 * N) < δ_star := div_lt_self hδ_pos (by linarith)
    have hmax0 : δ_star ≤ maxDist (X 0) := by
      dsimp only [δ_star]; rw [hX0, nextDeltaNum_def]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (minDist_le_maxDist X₀)
    obtain ⟨t_a, hta_co, hta_eq, hta_le⟩ := exists_last_crossing (fun s ↦ maxDist (X s)) δ_star
      ht₁ (continuous_maxDist.comp_continuousOn hX_cont) hmax0
      ((minDistStep_zero S X₀ ▸ ht₁_lt).trans hstep_lt)
    obtain ⟨i₀, j₀, hij₀, hij₀_eq⟩ := exists_pair_eq_maxDist S.hN (X t_a)
    exact clusterVar_contradiction S hX₀ hta_co.1 hta_co.2 ht₁.2 one_pos hX_cont hX_nc hX_ode
      Finset.univ (Finset.mem_univ i₀) (Finset.mem_univ j₀) hij₀ (hij₀_eq.trans hta_eq)
      (fun s hs a _ b _ ↦ (norm_le_maxDist (X s) a b).trans (hta_le s hs))
      (fun _ _ _ _ c hc ↦ False.elim (hc (Finset.mem_univ c)))
      fun a _ b _ ↦ (norm_le_maxDist (X t₁) a b).trans_lt (minDistStep_zero S X₀ ▸ ht₁_lt)
  | succ k ih =>
    intro hk t₁ ht₁
    have hQ : 0 < numPairs N := numPairs_pos S.hN
    have hih := ih (Nat.le_of_succ_le hk)
    let p : ℕ := numPairs N - 1 - (k + 1)
    have hp1 : p + 1 < numPairs N := by dsimp [p]; omega
    have hp : p < numPairs N := (Nat.lt_succ_self p).trans hp1
    have hp1_eq : p + 1 = numPairs N - 1 - k := by dsimp [p]; omega
    let δ_prev := minDistStep S X₀ k
    have hδ_prev_pos : 0 < δ_prev := minDistStep_pos S hX₀ k
    let δ_star := nextDeltaNum S X₀ δ_prev
    have hδ_pos := nextDeltaNum_pos S hX₀ hδ_prev_pos
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast S.hN
    have hstep_lt : δ_star / (2 * N) < δ_star := div_lt_self hδ_pos (by linarith)
    have hsep3 : δ_star ≤ δ_prev / 3 := by
      dsimp only [δ_star]; rw [nextDeltaNum_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hsep2 : 2 * δ_star < δ_prev := by linarith
    have hprev_ge : ∀ s ∈ Icc 0 T, δ_prev ≤ orderedDist (X s) (p + 1) := fun s hs ↦ by
      rw [hp1_eq]; exact hih s hs
    by_contra hlt
    have ht₁_lt : orderedDist (X t₁) p < δ_star / (2 * N) := by
      rw [minDistStep_succ] at hlt; exact not_le.mp hlt
    have hord0 : δ_star ≤ orderedDist (X 0) p := by
      dsimp only [δ_star]; rw [hX0, nextDeltaNum_def]
      refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
      rw [← orderedDist_zero S.hN X₀]; exact orderedDist_monotone X₀ (Nat.zero_le p) hp
    obtain ⟨t_a, hta_co, hta_eq, hta_le⟩ := exists_last_crossing (fun s ↦ orderedDist (X s) p)
      δ_star ht₁ ((continuous_orderedDist p).comp_continuousOn hX_cont) hord0
      (ht₁_lt.trans hstep_lt)
    have hsub_T : Icc t_a t₁ ⊆ Icc 0 T := fun s hs ↦ ⟨hta_co.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hfilter_eq : ∀ s ∈ Icc t_a t₁,
        (upperPairs N).filter (fun e ↦ ‖X s e.1 - X s e.2‖ ≤ δ_star) =
        (upperPairs N).filter (fun e ↦ ‖X s e.1 - X s e.2‖ < δ_prev) := fun s hs ↦ by
      let E_le := (upperPairs N).filter (fun e ↦ ‖X s e.1 - X s e.2‖ ≤ δ_star)
      let E_lt := (upperPairs N).filter (fun e ↦ ‖X s e.1 - X s e.2‖ < δ_prev)
      have hE_sub : E_le ⊆ E_lt := fun e he ↦ by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans_lt (by linarith)⟩
      have hE_card_lb : p + 1 ≤ E_le.card := (orderedDist_le_card_filter_le (X s) hp).trans
        (Finset.card_le_card fun e he ↦ by
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, he.2.trans (hta_le s hs)⟩)
      have hE_lt_ub : E_lt.card ≤ p + 1 := (Finset.card_le_card fun e he ↦ by
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, he.2.trans_le (hprev_ge s (hsub_T hs))⟩).trans
        (card_filter_lt_orderedDist_le (X s) hp1)
      exact Finset.eq_of_subset_of_card_le hE_sub (hE_lt_ub.trans hE_card_lb)
    have hgap_all : ∀ s ∈ Icc t_a t₁, ∀ u v : Fin N, u ≠ v →
        ‖X s u - X s v‖ ≤ δ_star ∨ δ_prev ≤ ‖X s u - X s v‖ := fun s hs u v huv ↦ by
      have hchk : ∀ {a b : Fin N}, a < b →
          ‖X s a - X s b‖ ≤ δ_star ∨ δ_prev ≤ ‖X s a - X s b‖ := fun {a b} hab ↦ by
        by_cases hlt_p : ‖X s a - X s b‖ < δ_prev
        · have hm : (a, b) ∈ (upperPairs N).filter (fun e ↦ ‖X s e.1 - X s e.2‖ < δ_prev) :=
            Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hab, hlt_p⟩
          rw [← hfilter_eq s hs, Finset.mem_filter] at hm; exact Or.inl hm.2
        · exact Or.inr (not_lt.mp hlt_p)
      rcases lt_or_gt_of_ne huv with h | h
      · exact hchk h
      · simpa only [norm_sub_rev] using hchk h
    have hmem_dl : δ_star ∈ distList (X t_a) := by
      rw [← hta_eq, orderedDist_eq_getElem (X t_a) hp]; exact List.getElem_mem _
    obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hij₀_eq⟩ := (mem_distList_iff (X t_a)).mp hmem_dl
    obtain ⟨C, hi₀C, hj₀C, hC_int0, hC_ext0⟩ := exists_closed_cluster (X t_a) hsep2
      (hgap_all t_a ⟨le_rfl, hta_co.2.le⟩) hij₀_eq
    have hstay : ∀ {u v : Fin N}, u ≠ v →
        (‖X t_a u - X t_a v‖ ≤ δ_star → ∀ s ∈ Icc t_a t₁, ‖X s u - X s v‖ ≤ δ_star) ∧
        (δ_prev ≤ ‖X t_a u - X t_a v‖ → ∀ s ∈ Icc t_a t₁, δ_prev ≤ ‖X s u - X s v‖) :=
      fun {u v} huv ↦ stay_of_gap (by linarith) (((continuous_apply u).comp_continuousOn
        (hX_cont.mono hsub_T)).sub ((continuous_apply v).comp_continuousOn
        (hX_cont.mono hsub_T))).norm fun s hs ↦ hgap_all s hs u v huv
    have h_int_all : ∀ s ∈ Icc t_a t₁, ∀ a ∈ C, ∀ b ∈ C, ‖X s a - X s b‖ ≤ δ_star :=
      fun s hs a ha b hb ↦ by
        by_cases hab : a = b
        · subst hab; simpa using hδ_pos.le
        · exact (hstay hab).1 (hC_int0 a ha b hb) s hs
    have h_ext_all : ∀ s ∈ Icc t_a t₁, ∀ a ∈ C, ∀ c ∉ C, δ_prev ≤ ‖X s a - X s c‖ :=
      fun s hs a ha c hc ↦
        (hstay (u := a) (v := c) fun heq ↦ hc (heq ▸ ha)).2 (hC_ext0 a ha c hc) s hs
    have ht₁_eq_small : (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ δ_star) =
        (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ orderedDist (X t₁) p) := by
      let E_le := (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ δ_star)
      let E_sm := (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ orderedDist (X t₁) p)
      have hsub : E_sm ⊆ E_le := fun e he ↦ by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans (ht₁_lt.trans hstep_lt).le⟩
      have hcard_sm : p + 1 ≤ E_sm.card := orderedDist_le_card_filter_le (X t₁) hp
      have hcard_le : E_le.card ≤ p + 1 := by
        dsimp only [E_le]
        rw [hfilter_eq t₁ ⟨hta_co.2.le, le_rfl⟩]
        exact (Finset.card_le_card fun e he ↦ by
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, he.2.trans_le (hprev_ge t₁ ht₁)⟩).trans
          (card_filter_lt_orderedDist_le (X t₁) hp1)
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have h_t1_lt : ∀ a ∈ C, ∀ b ∈ C, ‖X t₁ a - X t₁ b‖ < δ_star / (2 * N) := fun a ha b hb ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hm : (a, b) ∈ (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ δ_star) :=
          Finset.mem_filter.mpr
            ⟨mem_upperPairs.mpr hab, h_int_all t₁ ⟨hta_co.2.le, le_rfl⟩ a ha b hb⟩
        rw [ht₁_eq_small, Finset.mem_filter] at hm; exact hm.2.trans_lt ht₁_lt
      · rw [sub_self, norm_zero]; exact div_pos hδ_pos (mul_pos two_pos S.N_pos)
      · have hm : (b, a) ∈ (upperPairs N).filter (fun e ↦ ‖X t₁ e.1 - X t₁ e.2‖ ≤ δ_star) :=
          Finset.mem_filter.mpr
            ⟨mem_upperPairs.mpr hba, h_int_all t₁ ⟨hta_co.2.le, le_rfl⟩ b hb a ha⟩
        rw [ht₁_eq_small, Finset.mem_filter] at hm
        rw [norm_sub_rev]; exact hm.2.trans_lt ht₁_lt
    exact clusterVar_contradiction S hX₀ hta_co.1 hta_co.2 ht₁.2 hδ_prev_pos hX_cont hX_nc
      hX_ode C hi₀C hj₀C (mem_upperPairs.mp hij₀_mem).ne hij₀_eq h_int_all h_ext_all h_t1_lt

/-- Uniform minimal-distance lower bound on `[0, T]`. -/
lemma minDist_ge_of_posDeriv_Icc {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) {T : ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ} (hX0 : X 0 = X₀)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hX_nc : ∀ t ∈ Icc 0 T, IsNoncollisional (X t))
    (hX_ode : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) t) :
    ∀ t ∈ Icc 0 T, swarmMinDistLowerBound S X₀ ≤ minDist (X t) := by
  intro t ht
  rw [swarmMinDistLowerBound_def]
  simpa only [Nat.sub_self, orderedDist_zero S.hN] using
    minDist_ge_ordered_step S hX₀ hX0 hX_cont hX_nc hX_ode (numPairs N - 1) le_rfl t ht

/-- Uniform positive lower bound `swarmMinDistLowerBound S X₀ ≤ minDist (X t)` along any
global classical solution of `\eqref{B-5}`–`\eqref{B-6}`. -/
lemma minDist_ge_of_isSwarmalatorSolution {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ) :
    ∀ t ≥ 0, swarmMinDistLowerBound S X₀ ≤ minDist (X t) := by
  intro t ht
  exact minDist_ge_of_posDeriv_Icc S hX₀ hSol.X_zero
    (hSol.continuousOn_X.mono Icc_subset_Ici_self)
    (fun s hs ↦ hSol.noncollisional hs.1) (fun s hs i ↦ hSol.hasDerivAt_X hs.1 i) t ⟨ht, le_rfl⟩

private noncomputable def regPowerSmul {d : ℕ} (p ε₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (max ‖u‖ ε₀) ^ (-p) • u

private lemma norm_regPowerSmul_le {d : ℕ} {p ε₀ : ℝ} (hp : 1 ≤ p) (hε₀ : 0 < ε₀)
    (u : EuclideanSpace ℝ (Fin d)) : ‖regPowerSmul p ε₀ u‖ ≤ ε₀ ^ (1 - p) := by
  dsimp [regPowerSmul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_right hε₀.le) _)]
  have hmax_pos : 0 < max ‖u‖ ε₀ := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left (le_max_left ‖u‖ ε₀)
    (Real.rpow_pos_of_pos hmax_pos (-p)).le
  rw [← Real.rpow_add_one hmax_pos.ne', show -p + 1 = 1 - p by ring] at hmul
  exact hmul.trans (Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _) (sub_nonpos.mpr hp))

private lemma norm_rpow_sub_le_mvt {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ q - b ^ q| ≤ |q| * max (a ^ (q - 1)) (b ^ (q - 1)) * |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ q), max_comm, abs_sub_comm a b]; exact this hb ha (not_le.mp hle).le
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ q) (Icc a b) := fun r hr ↦
    (Real.continuousAt_rpow_const r q (Or.inl (ha.trans_le hr.1).ne')).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ q)
    (fun r ↦ q * r ^ (q - 1)) hlt hcont fun r hr ↦
      Real.hasDerivAt_rpow_const (Or.inl (ha.trans hr.1).ne')
  have heq : b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) :=
    ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
  have hc_pow : c ^ (q - 1) ≤ max (a ^ (q - 1)) (b ^ (q - 1)) := by
    rcases le_or_gt (q - 1) 0 with hq1 | hq1
    · exact (Real.rpow_le_rpow_of_nonpos ha hc.1.le hq1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (ha.trans_le hc.1.le).le hc.2.le hq1.le).trans (le_max_right _ _)
  rw [abs_sub_comm (a ^ q), heq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos
    (ha.trans hc.1) _), abs_sub_comm a b, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow (abs_nonneg _))
    (sub_pos.mpr hlt).le

private lemma norm_regPowerSmul_sub_le {d : ℕ} {p ε₀ : ℝ} (hp : 1 ≤ p) (hε₀ : 0 < ε₀)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖regPowerSmul p ε₀ u - regPowerSmul p ε₀ v‖ ≤ (1 + p) * ε₀ ^ (-p) * ‖u - v‖ := by
  wlog huv : ‖u‖ ≤ ‖v‖ generalizing u v
  · rw [norm_sub_rev (regPowerSmul p ε₀ u), norm_sub_rev u v]; exact this v u (not_le.mp huv).le
  let a := max ‖u‖ ε₀; let b := max ‖v‖ ε₀
  have ha_pos : 0 < a := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hb_pos : 0 < b := lt_of_lt_of_le hε₀ (le_max_right _ _)
  have hab : a ≤ b := max_le_max_right ε₀ huv
  have h1 : regPowerSmul p ε₀ u - regPowerSmul p ε₀ v =
      b ^ (-p) • (u - v) + (a ^ (-p) - b ^ (-p)) • u := by
    dsimp [regPowerSmul, a, b]; rw [smul_sub, sub_smul]; abel
  have hterm1 : ‖b ^ (-p) • (u - v)‖ ≤ ε₀ ^ (-p) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _)
      (by linarith)) (norm_nonneg _)
  have hba_le : |a - b| ≤ ‖u - v‖ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_total ‖v‖ ε₀ with hv | hv
    · simp only [a, b, max_eq_right (huv.trans hv), max_eq_right hv, sub_self]; exact norm_nonneg _
    · have heq : b - a ≤ ‖v‖ - ‖u‖ := by
        dsimp [a, b]; rw [max_eq_left hv]; linarith [le_max_left ‖u‖ ε₀]
      exact heq.trans ((norm_sub_norm_le v u).trans_eq (norm_sub_rev v u))
  have hmvt := norm_rpow_sub_le_mvt (q := -p) ha_pos hb_pos
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmax_pow : max (a ^ (-p - 1)) (b ^ (-p - 1)) = a ^ (-p - 1) :=
    max_eq_left (Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith))
  have hterm2 : ‖(a ^ (-p) - b ^ (-p)) • u‖ ≤ p * ε₀ ^ (-p) * ‖u - v‖ := by
    rw [hmax_pow, abs_neg, abs_of_nonneg hp0] at hmvt; rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul hmvt (le_max_left ‖u‖ ε₀) (norm_nonneg u) (by positivity)
    rw [show p * a ^ (-p - 1) * |a - b| * a = p * (a ^ (-p - 1) * a) * |a - b| by ring,
      ← Real.rpow_add_one ha_pos.ne', show -p - 1 + 1 = -p by ring] at hmul
    have ha_le : a ^ (-p) ≤ ε₀ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hε₀ (le_max_right _ _) (by linarith)
    exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha_le hp0) hba_le
      (abs_nonneg _) (by positivity))
  rw [h1]; exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

private lemma regDist_sub_le {a b ε₀ R : ℝ} (hε₀ : 0 < ε₀) (hR : ε₀ ≤ R) (q : ℝ) :
    |(min (max a ε₀) R) ^ q - (min (max b ε₀) R) ^ q| ≤
      |q| * max (ε₀ ^ (q - 1)) (R ^ (q - 1)) * |a - b| := by
  let x := min (max a ε₀) R; let y := min (max b ε₀) R
  have hx_mem : x ∈ Icc ε₀ R := ⟨le_min (le_max_right _ _) hR, min_le_right _ _⟩
  have hy_mem : y ∈ Icc ε₀ R := ⟨le_min (le_max_right _ _) hR, min_le_right _ _⟩
  have hmvt := norm_rpow_sub_le_mvt (q := q) (hε₀.trans_le hx_mem.1) (hε₀.trans_le hy_mem.1)
  have hmax_le : ∀ z ∈ Icc ε₀ R, z ^ (q - 1) ≤ max (ε₀ ^ (q - 1)) (R ^ (q - 1)) := fun z hz ↦ by
    rcases le_or_gt (q - 1) 0 with hq | hq
    · exact (Real.rpow_le_rpow_of_nonpos hε₀ hz.1 hq).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (hε₀.trans_le hz.1).le hz.2 hq.le).trans (le_max_right _ _)
  have h1 : |max a ε₀ - max b ε₀| ≤ |a - b| := abs_sub_le_iff.2 ⟨
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left b ε₀, le_abs_self (a - b)])
      (by linarith [le_max_right b ε₀, abs_nonneg (a - b)])),
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left a ε₀, neg_le_abs (a - b)])
      (by linarith [le_max_right a ε₀, abs_nonneg (a - b)]))⟩
  have h2 : |x - y| ≤ |max a ε₀ - max b ε₀| := by
    dsimp only [x, y]
    rcases le_total (max a ε₀) R with ha | ha <;> rcases le_total (max b ε₀) R with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_sub_le_iff]
      exact ⟨by linarith [abs_nonneg (max a ε₀ - max b ε₀)],
        by linarith [neg_le_abs (max a ε₀ - max b ε₀)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_sub_le_iff]
      exact ⟨by linarith [le_abs_self (max a ε₀ - max b ε₀)],
        by linarith [abs_nonneg (max a ε₀ - max b ε₀)]⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  exact hmvt.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (max_le (hmax_le x hx_mem) (hmax_le y hy_mem)) (abs_nonneg _)) (h2.trans h1)
    (abs_nonneg _) (by positivity))

/-- **Proposition 2.2 (`\label{P2.2}`, `SIR.tex` lines 278–288)**: if `0 < minDist X₀`, there
exists a global non-collisional classical solution `(X, Θ)` to `\eqref{B-5}`–`\eqref{B-6}`
satisfying `∀ t ≥ 0, δ̃₁ ≤ minDist (X t)` for `δ̃₁ := swarmMinDistLowerBound S X₀ > 0`
(generalizing `\label{P2.2}` by omitting the superfluous `0 < S.κ` condition). -/
theorem proposition_2_2 {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) (Θ₀ : Fin N → ℝ) :
    ∃ X Θ, IsSwarmalatorSolution S X₀ Θ₀ X Θ ∧
      ∃ δ₁ > 0, ∀ t ≥ 0, δ₁ ≤ minDist (X t) := by
  let δ₁ := swarmMinDistLowerBound S X₀
  have hδ₁ : 0 < δ₁ := swarmMinDistLowerBound_pos S hX₀
  let ε₀ := δ₁ / 2
  have hε₀ : 0 < ε₀ := half_pos hδ₁
  let V_max := (∑ i : Fin N, ‖S.w i‖) + S.Ma * ε₀ ^ (1 - S.α) + S.Mr * ε₀ ^ (1 - S.β)
  have hV_max : 0 < V_max := by
    have := S.Ma_pos; have := S.Mr_pos
    have hws : 0 ≤ ∑ i : Fin N, ‖S.w i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  let R_cut : ℝ → ℝ := fun t ↦ maxDist X₀ + 2 * V_max * max t 0 + ε₀ + 1
  have hR_ge : ∀ t, ε₀ + 1 ≤ R_cut t := fun t ↦ by
    dsimp [R_cut]; linarith [maxDist_nonneg X₀, mul_nonneg (mul_nonneg zero_le_two hV_max.le)
      (le_max_right t 0)]
  have hR_cont : Continuous R_cut := by unfold R_cut; fun_prop
  let State := (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)
  let vf : ℝ → State → State := fun t z ↦
    (fun i ↦ S.w i + ((1 : ℝ) / N) • ∑ j ∈ Finset.univ.erase i,
        (S.Ψa (z.2 j - z.2 i) • regPowerSmul S.α ε₀ (z.1 j - z.1 i) -
          S.Ψr (z.2 j - z.2 i) • regPowerSmul S.β ε₀ (z.1 j - z.1 i)),
     fun i ↦ S.ν i + (S.κ / N) * ∑ j ∈ Finset.univ.erase i,
        Real.sin (z.2 j - z.2 i) * (min (max ‖z.1 j - z.1 i‖ ε₀) (R_cut t)) ^ (-S.γ))
  obtain ⟨Ka, hKa⟩ := S.hΨa_lip; obtain ⟨Kr, hKr⟩ := S.hΨr_lip
  let L_x : ℝ := 2 * (Ka * ε₀ ^ (1 - S.α) + S.Ma * (1 + S.α) * ε₀ ^ (-S.α) +
    Kr * ε₀ ^ (1 - S.β) + S.Mr * (1 + S.β) * ε₀ ^ (-S.β))
  let L_th : ℝ → ℝ := fun t ↦ |S.κ| * (2 * max (ε₀ ^ (-S.γ)) (R_cut t ^ (-S.γ)) +
    2 * |S.γ| * max (ε₀ ^ (-S.γ - 1)) (R_cut t ^ (-S.γ - 1)))
  let L : ℝ → ℝ := fun t ↦ max L_x (L_th t)
  have hL_cont : ContinuousOn L (Ici 0) := by
    have h1 : Continuous (fun t ↦ R_cut t ^ (-S.γ)) :=
      hR_cont.rpow_const fun t ↦ Or.inl (by linarith [hR_ge t])
    have h2 : Continuous (fun t ↦ R_cut t ^ (-S.γ - 1)) :=
      hR_cont.rpow_const fun t ↦ Or.inl (by linarith [hR_ge t])
    have hc : Continuous L := continuous_const.max (continuous_const.mul ((continuous_const.mul
      (continuous_const.max h1)).add (continuous_const.mul (continuous_const.max h2))))
    exact hc.continuousOn
  have hvf_cont : ∀ z : State, ContinuousOn (fun t ↦ vf t z) (Ici 0) := fun z ↦ by
    have hsum : ∀ i : Fin N, Continuous (fun t ↦ ∑ j ∈ Finset.univ.erase i,
        Real.sin (z.2 j - z.2 i) * (min (max ‖z.1 j - z.1 i‖ ε₀) (R_cut t)) ^ (-S.γ)) :=
      fun i ↦ by
        classical
        refine Finset.univ.erase i |>.induction_on (by simp [continuous_const]) fun j s hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul ((continuous_const.min hR_cont).rpow_const fun t ↦ Or.inl
          (lt_min (lt_of_lt_of_le hε₀ (le_max_right _ _)) (by linarith [hR_ge t])).ne')).add ih
    exact (Continuous.prodMk continuous_const (continuous_pi fun i ↦ continuous_const.add
      (continuous_const.mul (hsum i)))).continuousOn
  have hvf_lip : ∀ t ∈ Ici 0, ∀ u v : State, ‖vf t u - vf t v‖ ≤ L t * ‖u - v‖ := fun t _ u v ↦ by
    have hN_pos := S.N_pos
    have hc_le : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) / N ≤ 1 := fun i ↦ by
      rw [div_le_one hN_pos]; exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin N))
    have hR_le : ε₀ ≤ R_cut t := by linarith [hR_ge t]
    have hdx : ∀ i : Fin N, ‖(vf t u).1 i - (vf t v).1 i‖ ≤ L_x * ‖u - v‖ := fun i ↦ by
      dsimp [vf]; rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr hN_pos)]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ‖(S.Ψa (u.2 j - u.2 i) • regPowerSmul S.α ε₀ (u.1 j - u.1 i) -
              S.Ψr (u.2 j - u.2 i) • regPowerSmul S.β ε₀ (u.1 j - u.1 i)) -
            (S.Ψa (v.2 j - v.2 i) • regPowerSmul S.α ε₀ (v.1 j - v.1 i) -
              S.Ψr (v.2 j - v.2 i) • regPowerSmul S.β ε₀ (v.1 j - v.1 i))‖ ≤ L_x * ‖u - v‖ :=
        fun j _ ↦ by
          have hpair : ∀ (Ψ : ℝ → ℝ) (K : ℝ≥0) (M p : ℝ), 0 ≤ M → 1 ≤ p → LipschitzWith K Ψ →
              (∀ θ, Ψ θ ≤ M) → (∀ θ, 0 ≤ Ψ θ) →
              ‖Ψ (u.2 j - u.2 i) • regPowerSmul p ε₀ (u.1 j - u.1 i) -
                Ψ (v.2 j - v.2 i) • regPowerSmul p ε₀ (v.1 j - v.1 i)‖ ≤
                2 * (K * ε₀ ^ (1 - p) + M * (1 + p) * ε₀ ^ (-p)) * ‖u - v‖ :=
            fun Ψ K M p hM hp hLip hUb hLb ↦ by
              have heq : Ψ (u.2 j - u.2 i) • regPowerSmul p ε₀ (u.1 j - u.1 i) -
                  Ψ (v.2 j - v.2 i) • regPowerSmul p ε₀ (v.1 j - v.1 i) =
                  (Ψ (u.2 j - u.2 i) - Ψ (v.2 j - v.2 i)) • regPowerSmul p ε₀ (u.1 j - u.1 i) +
                  Ψ (v.2 j - v.2 i) • (regPowerSmul p ε₀ (u.1 j - u.1 i) -
                    regPowerSmul p ε₀ (v.1 j - v.1 i)) := by rw [sub_smul, smul_sub]; abel
              have hfst : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
              have hsnd : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
              have hdu : ‖u.1 j - u.1 i - (v.1 j - v.1 i)‖ ≤ 2 * ‖u - v‖ :=
                (pi_pair_diff_norm_le u.1 v.1 i j).trans (by linarith)
              have hdth : |(u.2 j - u.2 i) - (v.2 j - v.2 i)| ≤ 2 * ‖u - v‖ :=
                (pi_pair_diff_norm_le u.2 v.2 i j).trans (by linarith)
              have hK := hLip.dist_le_mul (u.2 j - u.2 i) (v.2 j - v.2 i)
              rw [Real.dist_eq, Real.dist_eq] at hK
              rw [heq]; refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hLb _)]
              have ha1 := mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hdth K.coe_nonneg))
                (norm_regPowerSmul_le hp hε₀ (u.1 j - u.1 i)) (norm_nonneg _)
                (mul_nonneg K.coe_nonneg (by positivity))
              have ha2 := mul_le_mul (hUb (v.2 j - v.2 i))
                (norm_regPowerSmul_sub_le hp hε₀ (u.1 j - u.1 i) (v.1 j - v.1 i))
                (norm_nonneg _) hM
              have hcoef_nn : 0 ≤ M * ((1 + p) * ε₀ ^ (-p)) :=
                mul_nonneg hM (mul_nonneg (by linarith) (Real.rpow_nonneg hε₀.le _))
              have ha3 := mul_le_mul_of_nonneg_left hdu hcoef_nn
              calc |Ψ (u.2 j - u.2 i) - Ψ (v.2 j - v.2 i)| * ‖regPowerSmul p ε₀ (u.1 j - u.1 i)‖ +
                    Ψ (v.2 j - v.2 i) * ‖regPowerSmul p ε₀ (u.1 j - u.1 i) -
                      regPowerSmul p ε₀ (v.1 j - v.1 i)‖
                  ≤ ↑K * (2 * ‖u - v‖) * ε₀ ^ (1 - p) +
                    M * ((1 + p) * ε₀ ^ (-p) * ‖u.1 j - u.1 i - (v.1 j - v.1 i)‖) :=
                    add_le_add ha1 ha2
                _ = ↑K * (2 * ‖u - v‖) * ε₀ ^ (1 - p) +
                    (M * ((1 + p) * ε₀ ^ (-p))) * ‖u.1 j - u.1 i - (v.1 j - v.1 i)‖ := by ring
                _ ≤ ↑K * (2 * ‖u - v‖) * ε₀ ^ (1 - p) +
                    (M * ((1 + p) * ε₀ ^ (-p))) * (2 * ‖u - v‖) := by linarith [ha3]
                _ = 2 * (↑K * ε₀ ^ (1 - p) + M * (1 + p) * ε₀ ^ (-p)) * ‖u - v‖ := by ring
          have ha := hpair S.Ψa Ka S.Ma S.α S.Ma_pos.le S.hα hKa (fun θ ↦ (S.hΨa_mem θ).2)
            (fun θ ↦ S.hma.le.trans (S.hΨa_mem θ).1)
          have hr := hpair S.Ψr Kr S.Mr S.β S.Mr_pos.le S.one_lt_β.le hKr
            (fun θ ↦ (S.hΨr_mem θ).2) (fun θ ↦ S.hmr.le.trans (S.hΨr_mem θ).1)
          have hsub : (S.Ψa (u.2 j - u.2 i) • regPowerSmul S.α ε₀ (u.1 j - u.1 i) -
              S.Ψr (u.2 j - u.2 i) • regPowerSmul S.β ε₀ (u.1 j - u.1 i)) -
              (S.Ψa (v.2 j - v.2 i) • regPowerSmul S.α ε₀ (v.1 j - v.1 i) -
              S.Ψr (v.2 j - v.2 i) • regPowerSmul S.β ε₀ (v.1 j - v.1 i)) =
              (S.Ψa (u.2 j - u.2 i) • regPowerSmul S.α ε₀ (u.1 j - u.1 i) -
              S.Ψa (v.2 j - v.2 i) • regPowerSmul S.α ε₀ (v.1 j - v.1 i)) -
              (S.Ψr (u.2 j - u.2 i) • regPowerSmul S.β ε₀ (u.1 j - u.1 i) -
              S.Ψr (v.2 j - v.2 i) • regPowerSmul S.β ε₀ (v.1 j - v.1 i)) := by abel
          rw [hsub]; exact (norm_sub_le _ _).trans (by dsimp only [L_x]; linarith)
      have hsum_le := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hN_pos).le).trans ?_
      rw [← mul_assoc, ← div_eq_inv_mul]
      have hLx_nn : 0 ≤ L_x := by
        dsimp only [L_x]; have := S.Ma_pos; have := S.Mr_pos
        have := S.hα; have := S.one_lt_β; positivity
      exact mul_le_of_le_one_left (mul_nonneg hLx_nn (norm_nonneg _)) (hc_le i)
    have hdth : ∀ i : Fin N, ‖(vf t u).2 i - (vf t v).2 i‖ ≤ L_th t * ‖u - v‖ := fun i ↦ by
      dsimp only [vf]; rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hN_pos]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          |Real.sin (u.2 j - u.2 i) * (min (max ‖u.1 j - u.1 i‖ ε₀) (R_cut t)) ^ (-S.γ) -
            Real.sin (v.2 j - v.2 i) * (min (max ‖v.1 j - v.1 i‖ ε₀) (R_cut t)) ^ (-S.γ)| ≤
            (2 * max (ε₀ ^ (-S.γ)) (R_cut t ^ (-S.γ)) +
              2 * |S.γ| * max (ε₀ ^ (-S.γ - 1)) (R_cut t ^ (-S.γ - 1))) * ‖u - v‖ := fun j _ ↦ by
        let w : ℝ → ℝ := fun r ↦ (min (max r ε₀) (R_cut t)) ^ (-S.γ)
        have heq : Real.sin (u.2 j - u.2 i) * w ‖u.1 j - u.1 i‖ -
            Real.sin (v.2 j - v.2 i) * w ‖v.1 j - v.1 i‖ =
            (Real.sin (u.2 j - u.2 i) - Real.sin (v.2 j - v.2 i)) * w ‖u.1 j - u.1 i‖ +
            Real.sin (v.2 j - v.2 i) * (w ‖u.1 j - u.1 i‖ - w ‖v.1 j - v.1 i‖) := by ring
        have hw_bd : |w ‖u.1 j - u.1 i‖| ≤ max (ε₀ ^ (-S.γ)) (R_cut t ^ (-S.γ)) := by
          have hm : min (max ‖u.1 j - u.1 i‖ ε₀) (R_cut t) ∈ Icc ε₀ (R_cut t) :=
            ⟨le_min (le_max_right _ _) hR_le, min_le_right _ _⟩
          rw [abs_of_nonneg (Real.rpow_nonneg (hε₀.trans_le hm.1).le _)]
          rcases le_or_gt (-S.γ) 0 with hq | hq
          · exact (Real.rpow_le_rpow_of_nonpos hε₀ hm.1 hq).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (hε₀.trans_le hm.1).le hm.2 hq.le).trans (le_max_right _ _)
        have hsin_d := Real.lipschitzWith_sin.dist_le_mul (u.2 j - u.2 i) (v.2 j - v.2 i)
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsin_d
        have hfst : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
        have hsnd : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
        have hdth' : |(u.2 j - u.2 i) - (v.2 j - v.2 i)| ≤ 2 * ‖u - v‖ :=
          (pi_pair_diff_norm_le u.2 v.2 i j).trans (by linarith)
        have hdu' : |‖u.1 j - u.1 i‖ - ‖v.1 j - v.1 i‖| ≤ 2 * ‖u - v‖ :=
          (abs_norm_sub_norm_le _ _).trans ((pi_pair_diff_norm_le u.1 v.1 i j).trans (by linarith))
        have hw_d := regDist_sub_le hε₀ hR_le (-S.γ) (a := ‖u.1 j - u.1 i‖) (b := ‖v.1 j - v.1 i‖)
        rw [abs_neg] at hw_d
        have hm1 := mul_le_mul (hsin_d.trans hdth') hw_bd (abs_nonneg _) (by positivity)
        have hm2 := mul_le_mul (Real.abs_sin_le_one (v.2 j - v.2 i))
          (hw_d.trans (mul_le_mul_of_nonneg_left hdu' (by positivity))) (abs_nonneg _) zero_le_one
        change |Real.sin (u.2 j - u.2 i) * w ‖u.1 j - u.1 i‖ -
          Real.sin (v.2 j - v.2 i) * w ‖v.1 j - v.1 i‖| ≤ _
        rw [heq]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        dsimp only [w] at *; exact (add_le_add hm1 hm2).trans_eq (by ring)
      have hsum_le := ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (abs_nonneg S.κ) hN_pos.le)
      refine h1.trans ?_
      rw [show |S.κ| / ↑N * (↑(Finset.univ.erase i).card *
          ((2 * max (ε₀ ^ (-S.γ)) (R_cut t ^ (-S.γ)) +
            2 * |S.γ| * max (ε₀ ^ (-S.γ - 1)) (R_cut t ^ (-S.γ - 1))) * ‖u - v‖)) =
        (↑(Finset.univ.erase i).card / ↑N) * (L_th t * ‖u - v‖) by dsimp only [L_th]; ring]
      exact mul_le_of_le_one_left (by positivity) (hc_le i)
    rw [Prod.norm_def]; exact max_le
      ((pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp [L, L_x]; positivity) (norm_nonneg _))).2
        fun i ↦ (hdx i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp [L, L_th]; positivity) (norm_nonneg _))).2
        fun i ↦ (hdth i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  obtain ⟨Z, hZ_sol⟩ := ODE.exists_isGlobalODESolutionIci hL_cont hvf_cont hvf_lip (X₀, Θ₀)
  let X : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (Z t).1
  let Θ : ℝ → Fin N → ℝ := fun t ↦ (Z t).2
  have hX_cont : ContinuousOn X (Ici 0) :=
    continuousOn_fst.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hΘ_cont : ContinuousOn Θ (Ici 0) :=
    continuousOn_snd.comp hZ_sol.continuousOn (mapsTo_univ _ _)
  have hX0 : X 0 = X₀ := congrArg Prod.fst hZ_sol.apply_zero
  have hΘ0 : Θ 0 = Θ₀ := congrArg Prod.snd hZ_sol.apply_zero
  have hX_d : ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun s ↦ X s i) ((vf t (Z t)).1 i) (Ici 0) t := fun t ht i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin d)) (Fin N → ℝ))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hZ_sol.hasDerivWithinAt ht)
  have hΘ_d : ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun s ↦ Θ s i) ((vf t (Z t)).2 i) (Ici 0) t := fun t ht i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → EuclideanSpace ℝ (Fin d)) (Fin N → ℝ))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hZ_sol.hasDerivWithinAt ht)
  have hreg_eq_pos : ∀ {t : ℝ}, ε₀ ≤ minDist (X t) →
      ∀ i, (vf t (Z t)).1 i = swarmPosDeriv S (X t) (Θ t) i := fun {t} hmin i ↦ by
    dsimp [vf]; rw [swarmPosDeriv_def]; congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : ε₀ ≤ ‖(Z t).1 j - (Z t).1 i‖ :=
      hmin.trans (minDist_le_norm (X t) (Finset.ne_of_mem_erase hj))
    dsimp [regPowerSmul]; rw [max_eq_left hge, sub_smul, smul_smul, smul_smul]
  have hmin_ge : ∀ t ≥ 0, δ₁ ≤ minDist (X t) := fun t ht ↦ by
    by_contra hlt
    have ht_lt : minDist (X t) < δ₁ := not_le.mp hlt
    let S_bad : Set ℝ := {s ∈ Icc 0 t | minDist (X s) ≤ ε₀}
    have hX_t_nc_and_ge : ∃ T_chk ∈ Icc 0 t,
        (∀ s ∈ Icc 0 T_chk, ε₀ ≤ minDist (X s)) ∧ minDist (X T_chk) < δ₁ := by
      by_cases hne : S_bad.Nonempty
      · have hS_cl : IsClosed S_bad := ((continuous_minDist.comp_continuousOn
          (hX_cont.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic)
        let T_chk := sInf S_bad
        have hT_mem : T_chk ∈ S_bad := hS_cl.csInf_mem hne ⟨0, fun _ h ↦ h.1.1⟩
        have hT_pos : 0 < T_chk := lt_of_le_of_ne hT_mem.1.1 fun heq ↦ by
          have h0_le : minDist (X 0) ≤ ε₀ := heq ▸ hT_mem.2
          have h0_ge := swarmMinDistLowerBound_le_minDist S hX₀
          rw [hX0] at h0_le; dsimp only [δ₁, ε₀] at h0_le; linarith
        refine ⟨T_chk, hT_mem.1, fun s hs ↦ ?_, hT_mem.2.trans_lt (by dsimp [ε₀]; linarith)⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt_T
        · have h_ici_mem : Ici (0 : ℝ) ∈ 𝓝[<] T_chk :=
            mem_of_superset (Ico_mem_nhdsLT hT_pos) fun u hu ↦ hu.1
          have hlim : Tendsto (fun u ↦ minDist (X u)) (𝓝[<] T_chk) (𝓝 (minDist (X T_chk))) :=
            (continuous_minDist.comp_continuousOn hX_cont T_chk hT_mem.1.1).tendsto.mono_left
              (nhdsWithin_le_of_mem h_ici_mem)
          have hev : ∀ᶠ u in 𝓝[<] T_chk, ε₀ ≤ minDist (X u) := by
            filter_upwards [Ico_mem_nhdsLT hT_pos] with u hu
            exact le_of_lt <| by_contra fun hle ↦
              hu.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
                (⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, not_lt.mp hle⟩ : u ∈ S_bad))
          exact isClosed_Ici.mem_of_tendsto hlim hev
        · exact le_of_lt <| by_contra fun hle ↦
            hlt_T.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
              (⟨⟨hs.1, hs.2.trans hT_mem.1.2⟩, not_lt.mp hle⟩ : s ∈ S_bad))
      · refine ⟨t, ⟨ht, le_rfl⟩,
          fun s hs ↦ by_contra fun hlt_s ↦ hne ⟨s, hs, (not_le.mp hlt_s).le⟩, ht_lt⟩
    obtain ⟨T_chk, hT_mem, hge_eps, hT_lt⟩ := hX_t_nc_and_ge
    have hlb := minDist_ge_of_posDeriv_Icc S hX₀ hX0 (hX_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (minDist_pos_iff S.hN).mp (hε₀.trans_le (hge_eps s hs)))
      (fun s hs i ↦ by
        rw [← hreg_eq_pos (hge_eps s (Ioo_subset_Icc_self hs)) i]
        exact (hX_d s hs.1.le i).hasDerivAt (Ici_mem_nhds hs.1)) T_chk ⟨hT_mem.1, le_rfl⟩
    linarith
  have hvf_bound : ∀ t ≥ 0, ∀ i, ‖(vf t (Z t)).1 i‖ ≤ V_max := fun t _ i ↦ by
    dsimp [vf]
    have hpt : ∀ j ∈ Finset.univ.erase i,
        ‖S.Ψa (Θ t j - Θ t i) • regPowerSmul S.α ε₀ (X t j - X t i) -
          S.Ψr (Θ t j - Θ t i) • regPowerSmul S.β ε₀ (X t j - X t i)‖ ≤
        S.Ma * ε₀ ^ (1 - S.α) + S.Mr * ε₀ ^ (1 - S.β) := fun j _ ↦ by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (S.hma.le.trans (S.hΨa_mem _).1)]
        exact mul_le_mul (S.hΨa_mem _).2 (norm_regPowerSmul_le S.hα hε₀ _) (norm_nonneg _)
          S.Ma_pos.le
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (S.hmr.le.trans (S.hΨr_mem _).1)]
        exact mul_le_mul (S.hΨr_mem _).2 (norm_regPowerSmul_le S.one_lt_β.le hε₀ _)
          (norm_nonneg _) S.Mr_pos.le
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin N))
    have hsum := (((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hcard
        (by have := S.Ma_pos; have := S.Mr_pos; positivity))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr S.N_pos)]
    have h1 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr S.N_pos).le
    rw [inv_mul_cancel_left₀ S.N_pos.ne'] at h1; dsimp [V_max]
    change ‖S.w i‖ + _ ≤ _
    linarith [Finset.single_le_sum (f := fun k : Fin N ↦ ‖S.w k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)]
  have hdisp : ∀ t ≥ 0, ∀ i, ‖X t i - X₀ i‖ ≤ V_max * t := fun t ht i ↦ by
    have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ X s i) (f' := fun s ↦ (vf s (Z s)).1 i) (fun s hs ↦ hX_d s hs i)
      (fun s hs ↦ hvf_bound s hs i) le_rfl ht
    simpa [hX0, Real.norm_eq_abs, abs_of_nonneg ht] using h
  have hreg_eq_phase : ∀ t ≥ 0, ∀ i, (vf t (Z t)).2 i = swarmPhaseDeriv S (X t) (Θ t) i :=
    fun t ht i ↦ by
      dsimp [vf]; rw [swarmPhaseDeriv_def]; congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hge : ε₀ ≤ ‖X t j - X t i‖ :=
        (by dsimp [ε₀]; linarith : ε₀ ≤ δ₁).trans ((hmin_ge t ht).trans
          (minDist_le_norm (X t) (Finset.ne_of_mem_erase hj)))
      have hlt_R : ‖X t j - X t i‖ ≤ R_cut t := by
        have htri1 : ‖X t j - X t i‖ ≤ ‖(X t j - X₀ j) + (X₀ j - X₀ i)‖ + ‖X₀ i - X t i‖ := by
          rw [show X t j - X t i = ((X t j - X₀ j) + (X₀ j - X₀ i)) + (X₀ i - X t i) by abel]
          exact norm_add_le _ _
        have htri2 : ‖(X t j - X₀ j) + (X₀ j - X₀ i)‖ ≤ ‖X t j - X₀ j‖ + ‖X₀ j - X₀ i‖ :=
          norm_add_le _ _
        rw [norm_sub_rev (X₀ i) (X t i)] at htri1; dsimp [R_cut]; rw [max_eq_left ht]
        linarith [hdisp t ht j, hdisp t ht i, norm_le_maxDist X₀ j i]
      change Real.sin (Θ t j - Θ t i) * (min (max ‖X t j - X t i‖ ε₀) (R_cut t)) ^ (-S.γ) = _
      rw [max_eq_left hge, min_eq_left hlt_R]
  refine ⟨X, Θ, (isSwarmalatorSolution_iff).mpr ⟨fun t ht ↦ (minDist_pos_iff S.hN).mp
    (hδ₁.trans_le (hmin_ge t ht)), hX_cont, hΘ_cont, hX0, hΘ0, fun t ht i ↦ ?_,
    fun t ht i ↦ ?_⟩, δ₁, hδ₁, hmin_ge⟩
  · rw [← hreg_eq_pos ((by dsimp [ε₀]; linarith : ε₀ ≤ δ₁).trans (hmin_ge t ht)) i]
    exact hX_d t ht i
  · rw [← hreg_eq_phase t ht i]; exact hΘ_d t ht i

end Papers.arxiv_2110_15539
