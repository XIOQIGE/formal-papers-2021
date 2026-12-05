module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_06958.LowerBoundITPKarp
public import Papers.arxiv_2109_06958.LowerBoundOPT

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06958.UpperBoundRatio

/-!
# Proof of `lem:ITP-tight` and `thm:not-ptas` (Sections 5.2–5.3)

This module proves Lemma `lem:ITP-tight` (`itp_tight_lower_bound`, `main.tex:274-277`) and
Theorem `thm:not-ptas` (`itp_approx_ratio_lower_bound`, `main.tex:120-126`), together with
unconditional intended-domain joint non-vacuity witnesses on
`Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure unitSquare)`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section LowerBoundITP

/-! ### 4. Proof of `lem:ITP-tight` (`main.tex:274-277`) -/

private theorem itp_tight_lower_bound_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {α ε₁ : ℝ} (hα : 1 < α) (hε₁ : 0 < ε₁) :
    ∃ E : ℕ → Set Ω,
      EventAAS P E ∧
      (∀ n, NullMeasurableSet (E n) P) ∧
      ∀ᶠ n in atTop, ∀ ω ∈ E n,
        depotTourCost depotLower (karpTour n (sampleFinset X n ω)) ≤
          α * tspCost (insert depotLower (sampleFinset X n ω)) ∧
        (1 - ε₁) * (radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) +
          tspBeta * Real.sqrt (n : ℝ)) <
        itpCost depotLower (Nat.sqrt n) (karpTour n (sampleFinset X n ω)) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  set η : ℝ := min (min (1 / 4) ((α - 1) / (4 * α))) (min (ε₁ / 4) (1 / 4))
  have hη_pos : 0 < η := by
    have hα_pos : 0 < α := by linarith
    dsimp only [η]; positivity
  have hη_α : η ≤ (α - 1) / (4 * α) := (min_le_left _ _).trans (min_le_right _ _)
  have hη_ε : η ≤ ε₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  set δ : ℝ := (η / 2) * tspBeta
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Event 1: vanishing-`δ` Karp grid counts
  have hEvCnt := karp_grid_counts_aas hX
  -- Event 2: congruent-square TSP concentration on `karpRect`
  let R (n : ℕ) (k : Fin (karpR n * karpR n)) : Rect :=
    karpRect n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hEvTSP := sum_tspCost_congruent_rects_aas hX
    (fun n ↦ karpR n * karpR n) R karpD karpD
    (C_K := 1) (c_A := 1) (C_A := 2) (h₀ := 1)
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one
    (by
      filter_upwards [eventually_karpR_sq_bounds, eventually_ge_atTop 1] with n hrb _
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [Nat.cast_mul, one_mul, ← sq]
      exact hrb.2.trans (div_le_self hsq.le (by linarith [karpDelta_pos n])))
    (Eventually.of_forall fun n ↦ ⟨karpD_pos n, karpD_pos n⟩)
    (Eventually.of_forall fun _ _ ↦ ⟨karpRect_w .., karpRect_h ..⟩)
    (Eventually.of_forall fun n k ↦
      karpRect_halfOpen_subset_unitSquare n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (Eventually.of_forall fun n k₁ k₂ hne ↦
      karpRect_halfOpen_disjoint n (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
    (by
      filter_upwards [eventually_karpR_sq_bounds, eventually_ge_atTop 1,
        tendsto_karpDelta_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        n hrb hn1 hδh
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hr2_pos : (0 : ℝ) < (karpR n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (karpR_pos n))
      have hdd : karpD n * karpD n = 1 / (karpR n : ℝ) ^ 2 := by rw [karpD_eq]; ring
      rw [hdd]; constructor
      · rw [div_le_div_iff₀ hsq hr2_pos]
        have := hrb.2.trans (div_le_self hsq.le (by linarith [karpDelta_pos n])); linarith
      · rw [div_le_div_iff₀ hr2_pos hsq]
        have h1 : Real.sqrt (n : ℝ) / 2 ≤ (karpR n : ℝ) ^ 2 :=
          (div_le_div_of_nonneg_left hsq.le (by linarith [karpDelta_pos n])
            (by linarith)).trans hrb.1
        linarith)
    (by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (div_self (karpD_pos n).ne').symm)
    hδ_pos
  -- Event 3: BHH lower bound on `tspCost (sampleFinset X n ω)`
  have hbdd_sq : Bornology.IsBounded unitSquare := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_unitSquare_iff] at hp
    have h1 := dist_plane_le_l1 p 0
    simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at h1
    rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1] at h1
    linarith [hp.1.2, hp.2.2]
  have hbhh := beardwood_halton_hammersley measurableSet_unitSquare
    hbdd_sq (by rw [volume_unitSquare]; exact zero_lt_one) hX
  let Ωbhh : Set Ω := { ω |
    Tendsto
      (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (volume.real unitSquare * (n : ℝ)))
      atTop (𝓝 tspBeta) }
  have hΩbhh_ae : ∀ᵐ ω ∂P, ω ∈ Ωbhh := hbhh
  let E_bhh (n : ℕ) : Set Ω := { ω |
    (1 - η) * tspBeta * Real.sqrt (n : ℝ) ≤ tspCost (sampleFinset X n ω) }
  have hEbhh_null : ∀ n, NullMeasurableSet (E_bhh n) P := fun n ↦ by
    have hmeas : MeasurableSet { x : Fin n → Plane |
        (1 - η) * tspBeta * Real.sqrt (n : ℝ) ≤ tspCostFin n x } :=
      measurableSet_le measurable_const (measurable_tspCostFin n)
    refine (nullMeasurableSet_fin_pullback hX n hmeas).1.congr ?_
    refine Eventually.of_forall fun ω ↦ ?_
    change ((1 - η) * tspBeta * Real.sqrt (n : ℝ) ≤
      tspCostFin n (fun i : Fin n ↦ X i.val ω)) ↔ _
    rw [tspCostFin_eq, ← sampleFinset_eq_image_fin]; rfl
  have hEbhh_aas : EventAAS P E_bhh := by
    refine eventAAS_of_ae_eventually ?_
    filter_upwards [hΩbhh_ae] with ω hω
    dsimp only [Ωbhh, Set.mem_ofPred_eq] at hω
    have hvol : volume.real unitSquare = 1 := by simp [measureReal_def, volume_unitSquare]
    rw [hvol] at hω
    filter_upwards [hω.eventually (lt_mem_nhds (show (1 - η) * tspBeta < tspBeta by nlinarith)),
      eventually_ge_atTop 1] with n hn hn1
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [one_mul] at hn
    exact le_of_lt ((lt_div_iff₀ hsq).mp hn)
  let Ωopen : Set Ω := { ω | ∀ i : ℕ, X i ω ∈ openUnitSquare }
  have hΩopen_ae : ∀ᵐ ω ∂P, ω ∈ Ωopen := ae_mem_openUnitSquare hX
  have hΩopen_null : NullMeasurableSet Ωopen P := by
    have heq : ({ ω | ω ∉ Ωopen }ᶜ : Set Ω) = Ωopen := by ext; simp
    rw [← heq]
    exact (NullMeasurableSet.of_null (ae_iff.mp hΩopen_ae)).compl
  let E_all (n : ℕ) : Set Ω :=
    ((({ ω | ∀ k : Fin (karpR n * karpR n),
          Real.sqrt (n : ℝ) < (((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card : ℝ) ∧
          (((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card : ℝ) <
            (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ) } ∩
      { ω | |∑ k : Fin (karpR n * karpR n),
            tspCost ((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)) -
          tspBeta * Real.sqrt (karpD n * karpD n) *
            ∑ k : Fin (karpR n * karpR n),
              Real.sqrt (((sampleFinset X n ω).filter (· ∈ (R n k).halfOpen)).card : ℝ)| ≤
          δ * Real.sqrt (n : ℝ) }) ∩ E_bhh n) ∩ Ωopen)
  refine ⟨E_all,
    ((hEvCnt.1.inter₀ hEvTSP.1 hEvTSP.2).inter₀ hEbhh_aas hEbhh_null).inter_ae hΩopen_ae,
    fun n ↦ (((hEvCnt.2 n).inter (hEvTSP.2 n)).inter (hEbhh_null n)).inter hΩopen_null, ?_⟩
  -- Asymptotic thresholds for the deterministic bounds
  have hfactor_lo : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (1 + 2 * karpDelta n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 2 * karpDelta n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_karpDelta_zero.const_mul 2)
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 2 * karpDelta n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div h2 one_ne_zero
    rw [div_one] at h; exact h.congr fun _ ↦ rfl
  have hfactor_hi : Tendsto (fun n : ℕ ↦ Real.sqrt ((1 + 3 * karpDelta n) / (1 + karpDelta n)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + 3 * karpDelta n) / (1 + karpDelta n)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun n : ℕ ↦ 1 + 3 * karpDelta n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_karpDelta_zero.const_mul 3)
      have hden : Tendsto (fun n : ℕ ↦ 1 + karpDelta n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_karpDelta_zero
      have h := hnum.div hden one_ne_zero
      rw [div_one] at h; exact h.congr fun _ ↦ rfl
    simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hinv_sq : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsp_coeff : Tendsto (fun n : ℕ ↦ (1 - (Real.sqrt (n : ℝ))⁻¹) / (1 + 3 * karpDelta n))
      atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 - (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_sq
    have hden : Tendsto (fun n : ℕ ↦ 1 + 3 * karpDelta n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_karpDelta_zero.const_mul 3)
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h; exact h.congr fun _ ↦ rfl
  have herr_hi : Tendsto (fun n : ℕ ↦ (5 * (karpR n : ℝ) + 2004) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have h := (tendsto_karpR_div_sqrt_zero.const_mul 5).add (hinv_sq.const_mul 2004)
    rw [mul_zero, mul_zero, add_zero] at h
    exact h.congr fun n ↦ by ring
  filter_upwards [eventually_ge_atTop 16, eventually_karpR_sq_bounds,
    hfactor_lo.eventually (lt_mem_nhds (show 1 - η / 4 < 1 by linarith)),
    hfactor_hi.eventually (gt_mem_nhds (show 1 < 1 + η / 4 by linarith)),
    hsp_coeff.eventually (lt_mem_nhds (show 1 - ε₁ / 2 < 1 by linarith)),
    herr_hi.eventually (gt_mem_nhds (show (0 : ℝ) < (η / 4) * tspBeta by positivity)),
    tendsto_karpR_div_sqrt_zero.eventually (gt_mem_nhds (show (0 : ℝ) < ε₁ by linarith))] with
    n hn16 hrb hflo hfhi hsp_c herr_n hr_eps ω hω
  rcases hω with ⟨⟨⟨hCnt, hTSP⟩, hBhh⟩, hopen⟩
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos_nat : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hk_le_sq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le n)
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
  have hsq_lt_k1 : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
    have h1 : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt n)
    have h2 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h1; rwa [Real.sqrt_sq (by positivity)] at h2
  set V : Finset Plane := sampleFinset X n ω
  have hV_open : ∀ p ∈ V, p ∈ openUnitSquare := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := mem_sampleFinset_iff.mp hp; exact hopen i
  have hdet := karpTour_cost_and_split_bounds (n := n) hk_pos_nat
    (U := (1 + 3 * karpDelta n) * Real.sqrt (n : ℝ))
    hV_open (fun q ↦ by
      have hq := hCnt q
      have hk_lt : (Nat.sqrt n : ℝ) < ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) :=
        lt_of_le_of_lt hk_le_sq hq.1
      exact ⟨by exact_mod_cast hk_lt, le_of_lt hq.2⟩)
  -- Bound the main term `tspBeta * karpD n * ∑ √|V_q|`
  have hsum_sqrt_lo : (1 - η / 4) * Real.sqrt (n : ℝ) ≤
      Real.sqrt (karpD n * karpD n) *
        ∑ q : Fin (karpR n * karpR n), Real.sqrt ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) := by
    rw [Real.sqrt_mul_self (karpD_pos n).le]
    have h1 : ∑ _q : Fin (karpR n * karpR n), Real.sqrt (Real.sqrt (n : ℝ)) ≤
        ∑ q : Fin (karpR n * karpR n), Real.sqrt ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) :=
      Finset.sum_le_sum fun q _ ↦ Real.sqrt_le_sqrt (le_of_lt (hCnt q).1)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (karpD_pos n).le
    have hlhs : karpD n * ((karpR n : ℝ) * (karpR n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) =
        (karpR n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [karpD_eq]; have hr : (0 : ℝ) < (karpR n : ℝ) := Nat.cast_pos.mpr (karpR_pos n)
      field_simp [hr.ne']
    rw [hlhs] at hmul
    have hr_lo : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (1 + 2 * karpDelta n) ≤
      (karpR n : ℝ) := by
      have hsq := Real.sqrt_le_sqrt hrb.1
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_div hsq_pos.le] at hsq
      exact hsq
    have h2 := mul_le_mul_of_nonneg_right hr_lo (Real.sqrt_nonneg (Real.sqrt (n : ℝ)))
    have hrew : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (1 + 2 * karpDelta n) *
        Real.sqrt (Real.sqrt (n : ℝ)) =
        (1 / Real.sqrt (1 + 2 * karpDelta n)) * Real.sqrt (n : ℝ) := by
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt hsq_pos.le]; ring
    rw [hrew] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_of_lt hflo) hsq_pos.le
    linarith
  have hsum_sqrt_hi : Real.sqrt (karpD n * karpD n) *
        ∑ q : Fin (karpR n * karpR n), Real.sqrt ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) ≤
      (1 + η / 4) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul_self (karpD_pos n).le]
    have h1 : ∑ q : Fin (karpR n * karpR n),
      Real.sqrt ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) ≤
        ∑ _q : Fin (karpR n * karpR n), Real.sqrt ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum fun q _ ↦ Real.sqrt_le_sqrt (le_of_lt (hCnt q).2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (karpD_pos n).le
    have hrhs : karpD n * ((karpR n : ℝ) * (karpR n : ℝ) *
        Real.sqrt ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ))) =
        (karpR n : ℝ) * Real.sqrt (1 + 3 * karpDelta n) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [karpD_eq]; have hr : (0 : ℝ) < (karpR n : ℝ) := Nat.cast_pos.mpr (karpR_pos n)
      rw [Real.sqrt_mul (by linarith [karpDelta_pos n])]; field_simp [hr.ne']
    rw [hrhs] at hmul
    have hr_hi : (karpR n : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (1 + karpDelta n) := by
      have hsq := Real.sqrt_le_sqrt hrb.2
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_div hsq_pos.le] at hsq
      exact hsq
    have h2 := mul_le_mul_of_nonneg_right hr_hi
      (mul_nonneg (Real.sqrt_nonneg (1 + 3 * karpDelta n)) (Real.sqrt_nonneg (Real.sqrt (n : ℝ))))
    have hrew : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (1 + karpDelta n) *
        (Real.sqrt (1 + 3 * karpDelta n) * Real.sqrt (Real.sqrt (n : ℝ))) =
        Real.sqrt ((1 + 3 * karpDelta n) / (1 + karpDelta n)) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (by linarith [karpDelta_pos n])]
      have hss := Real.mul_self_sqrt hsq_pos.le
      calc Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (1 + karpDelta n) *
              (Real.sqrt (1 + 3 * karpDelta n) * Real.sqrt (Real.sqrt (n : ℝ)))
          = (Real.sqrt (1 + 3 * karpDelta n) / Real.sqrt (1 + karpDelta n)) *
              (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) := by ring
        _ = (Real.sqrt (1 + 3 * karpDelta n) / Real.sqrt (1 +
          karpDelta n)) * Real.sqrt (n : ℝ) := by
            rw [hss]
    have h3 := mul_le_mul_of_nonneg_right (le_of_lt hfhi) hsq_pos.le
    linarith [hrew]
  dsimp only [Set.mem_ofPred_eq] at hTSP
  have hTSP_lo := (abs_le.mp hTSP).1
  have hTSP_hi := (abs_le.mp hTSP).2
  have herr_lt : 5 * (karpR n : ℝ) + 2004 < (η / 4) * tspBeta * Real.sqrt (n : ℝ) :=
    (div_lt_iff₀ hsq_pos).mp herr_n
  have htour_hi : depotTourCost depotLower (karpTour n V) < (1 +
    η) * tspBeta * Real.sqrt (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_sqrt_hi hbeta_pos.le
    dsimp only [δ] at hTSP_hi
    linarith [hdet.2.1, hTSP_hi, h1, herr_lt]
  have htour_lo : (1 -
    η) * tspBeta * Real.sqrt (n : ℝ) < depotTourCost depotLower (karpTour n V) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_sqrt_lo hbeta_pos.le
    dsimp only [δ] at hTSP_lo
    have h2r : 2 * (karpR n : ℝ) < (η / 4) * tspBeta * Real.sqrt (n : ℝ) := by
      have : (0 : ℝ) ≤ (karpR n : ℝ) := Nat.cast_nonneg _
      linarith
    linarith [hdet.1, hTSP_lo, h1, h2r]
  constructor
  · -- `α`-approximate tour
    have hmono_tsp : tspCost V ≤ tspCost (insert depotLower V) :=
      tspCost_mono (Finset.subset_insert _ _)
    have hα_ineq : 1 + η ≤ α * (1 - η) := by
      have h1 : 4 * α * η ≤ α - 1 := by
        have := (le_div_iff₀ (show 0 < 4 * α by linarith)).mp hη_α; linarith
      have h2 : η ≤ α * η := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hα_ineq (show 0 ≤
      tspBeta * Real.sqrt (n : ℝ) by positivity)
    have h3 : α * ((1 - η) * tspBeta * Real.sqrt (n : ℝ)) ≤ α * tspCost (insert depotLower V) :=
      mul_le_mul_of_nonneg_left (hBhh.trans hmono_tsp) (by linarith)
    linarith
  · -- Lower bound on `itpCost`
    have hrad_ge : 600 * Real.sqrt (n : ℝ) ≤ radialCost depotLower (Nat.sqrt n) V := by
      have hcard_big : (karpR n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤ (V.card : ℝ) := by
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (karpR n * karpR n)))
            (fun q ↦ V.filter (· ∈ (R n q).halfOpen)) := fun q₁ _ q₂ _ hne ↦ by
          change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          exact Set.disjoint_left.mp (karpRect_halfOpen_disjoint n
            (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : (Finset.univ.biUnion fun q : Fin (karpR n * karpR n) ↦
            V.filter (· ∈ (R n q).halfOpen)) = V := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨_, hpV, _⟩; exact hpV
          · intro hpV
            obtain ⟨q, hq⟩ := (mem_openUnitSquare_iff_exists_karpRect n).mp (hV_open p hpV)
            exact ⟨q, hpV, hq⟩
        have hc_nat : V.card = ∑ q : Fin (karpR n * karpR n),
            (V.filter (· ∈ (R n q).halfOpen)).card := by
          conv_lhs => rw [← hunion]
          exact Finset.card_biUnion hdisj
        have hc : (V.card : ℝ) = ∑ q : Fin (karpR n * karpR n),
            ((V.filter (· ∈ (R n q).halfOpen)).card : ℝ) := by
          exact_mod_cast hc_nat
        have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ le_of_lt (hCnt q).1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          ← sq] at hsum
        linarith
      have hV_ge_n3 : (n : ℝ) / 3 ≤ (V.card : ℝ) := by
        have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have h1 : Real.sqrt (n : ℝ) / 3 ≤ (karpR n : ℝ) ^ 2 :=
          (div_le_div_of_nonneg_left hsq_pos.le (by linarith [karpDelta_pos n])
            (by linarith [karpDelta_le_one n])).trans hrb.1
        have h2 := mul_le_mul_of_nonneg_right h1 hsq_pos.le
        have hrew : Real.sqrt (n : ℝ) / 3 * Real.sqrt (n : ℝ) = (n : ℝ) / 3 := by
          rw [div_mul_eq_mul_div, hsq_mul]
        linarith
      have hdist_ge : ∀ x ∈ V, (1000 : ℝ) ≤ dist depotLower x := by
        intro x hx
        have hx0 := mem_openUnitSquare_iff.mp (hV_open x hx)
        have h1 := abs_sub_le_dist_plane depotLower x 1
        rw [depotLower_coord1, abs_of_nonpos (by linarith [hx0.2.1])] at h1
        linarith [hx0.2.1]
      have hsum_ge : (V.card : ℝ) * 1000 ≤ ∑ x ∈ V, dist depotLower x := by
        have h := Finset.sum_le_sum hdist_ge
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      rw [radialCost_eq]
      have hdiv_ge : 2 / Real.sqrt (n : ℝ) ≤ 2 / (Nat.sqrt n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hk_pos_nat) hk_le_sq
      have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc 600 * Real.sqrt (n : ℝ)
          ≤ (2 / Real.sqrt (n : ℝ)) * (((n : ℝ) / 3) * 1000) := by
            have hrew : (2 / Real.sqrt (n : ℝ)) * (((n : ℝ) / 3) * 1000) =
                (2000 / 3 : ℝ) * Real.sqrt (n : ℝ) := by
              field_simp [hsq_pos.ne']; linarith
            rw [hrew]; linarith
        _ ≤ (2 / (Nat.sqrt n : ℝ)) * ∑ x ∈ V, dist depotLower x :=
            mul_le_mul hdiv_ge (by linarith) (by positivity) (by positivity)
    have hrad_nn : 0 ≤ radialCost depotLower (Nat.sqrt n) V := by
      rw [radialCost_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    have hsp_rad : (1 - ε₁) * radialCost depotLower (Nat.sqrt n) V ≤
        (2 / ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ))) * (∑ x ∈ V, dist depotLower x) -
          6 * (karpR n : ℝ) := by
      have hcoeff : 1 - (Real.sqrt (n : ℝ))⁻¹ ≤ (Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ) := by
        rw [sub_le_iff_le_add, inv_eq_one_div, ← add_div, le_div_iff₀ hsq_pos]; linarith
      have hratio : (1 - ε₁ / 2) * radialCost depotLower (Nat.sqrt n) V ≤
          (2 / ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ))) * (∑ x ∈ V, dist depotLower x) := by
        rw [radialCost_eq]
        have hsum_nn : 0 ≤ ∑ x ∈ V, dist depotLower x := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        have h1 : (1 - ε₁ / 2) * (2 / (Nat.sqrt n : ℝ)) ≤
            2 / ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ)) := by
          have hkR : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hk_pos_nat
          have h2 : (1 - ε₁ / 2) ≤
              ((Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)) / (1 + 3 * karpDelta n) :=
            (le_of_lt hsp_c).trans
              (div_le_div_of_nonneg_right hcoeff (by linarith [karpDelta_pos n]))
          have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 / (Nat.sqrt n : ℝ) by positivity)
          have hrew : ((Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)) / (1 + 3 * karpDelta n) *
              (2 / (Nat.sqrt n : ℝ)) = 2 / ((1 + 3 * karpDelta n) * Real.sqrt (n : ℝ)) := by
            field_simp [hkR.ne', hsq_pos.ne', show (1 : ℝ) + 3 * karpDelta n ≠
              0 by linarith [karpDelta_pos n]]
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1 hsum_nn
        linarith [show (1 - ε₁ / 2) * ((2 / (Nat.sqrt n : ℝ)) * ∑ x ∈ V, dist depotLower x) =
          (1 - ε₁ / 2) * (2 / (Nat.sqrt n : ℝ)) * ∑ x ∈ V, dist depotLower x by ring]
      have h6r : 6 * (karpR n : ℝ) ≤ (ε₁ / 2) * radialCost depotLower (Nat.sqrt n) V := by
        have hr_lt : (karpR n : ℝ) < ε₁ * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsq_pos).mp hr_eps
        nlinarith only [hr_lt, hrad_ge, hε₁, hsq_pos]
      linarith only [hratio, h6r]
    have htour_ε : (1 - ε₁) * (tspBeta * Real.sqrt (n : ℝ)) <
        depotTourCost depotLower (karpTour n V) := by
      have h1 : (1 - ε₁) * (tspBeta * Real.sqrt (n : ℝ)) ≤
          (1 - η) * tspBeta * Real.sqrt (n : ℝ) := by
        have h1m : 1 - ε₁ ≤ 1 - η := by linarith only [hη_ε, hε₁]
        have hpos : 0 ≤ tspBeta * Real.sqrt (n : ℝ) := mul_nonneg hbeta_pos.le hsq_pos.le
        have hmul := mul_le_mul_of_nonneg_right h1m hpos
        linarith only [hmul,
          show (1 - η) * (tspBeta * Real.sqrt (n : ℝ)) =
            (1 - η) * tspBeta * Real.sqrt (n : ℝ) by ring]
      linarith only [h1, htour_lo]
    linarith only [hdet.2.2, hsp_rad, htour_ε]

/-- **Lemma `lem:ITP-tight`** (`main.tex` lines 274–277): for any `α > 1`, there exists a
traveling salesman tour `T` (constructed via Karp's grid partitioning) on `V ∪ {O}` that is
asymptotically almost surely `α`-approximate and satisfies, for every `ε₁ > 0`,
`itpCost O (Nat.sqrt n) T > (1 - ε₁) * (radialCost O (Nat.sqrt n) V + β √n)` asymptotically almost
surely. -/
theorem itp_tight_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {α : ℝ} (hα : 1 < α) :
    ∃ T : ℕ → Ω → List Plane,
      (∀ n ω, IsTSPTour (sampleFinset X n ω) (T n ω)) ∧
      EventAAS P (fun n ↦ { ω |
        depotTourCost depotLower (T n ω) ≤
          α * tspCost (insert depotLower (sampleFinset X n ω)) }) ∧
      ∀ {ε₁ : ℝ}, 0 < ε₁ →
        EventAAS P (fun n ↦ { ω |
          (1 - ε₁) * (radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) +
            tspBeta * Real.sqrt (n : ℝ)) <
          itpCost depotLower (Nat.sqrt n) (T n ω) }) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  refine ⟨fun n ω ↦ karpTour n (sampleFinset X n ω), fun n ω ↦ karpTour_isTSPTour n _, ?_, ?_⟩
  · obtain ⟨E, hEaas, _, hEsub⟩ := itp_tight_lower_bound_event hX hα zero_lt_one
    exact hEaas.mono (by filter_upwards [hEsub] with n hn ω hω; exact (hn ω hω).1)
  · intro ε₁ hε₁
    obtain ⟨E, hEaas, _, hEsub⟩ := itp_tight_lower_bound_event hX hα hε₁
    exact hEaas.mono (by filter_upwards [hEsub] with n hn ω hω; exact (hn ω hω).2)

/-! ### 5. Proof of `thm:not-ptas` (`main.tex:120-126`, `637-664`) -/

/-- **Theorem `thm:not-ptas`** (`main.tex` lines 120–126): for the fixed depot
`O = (1/2, -1000) ∈ ℝ²`, there exists an absolute constant `c₀ > 0` such that for every `α > 1`,
there exists a traveling salesman tour `T` (constructed via Karp's partitioning algorithm) on
`V ∪ {O}` such that asymptotically almost surely `T` is `α`-approximate, `cvrpOpt O (Nat.sqrt n) V`
is strictly positive, and the ITP approximation ratio `ITP(T) / OPT` is at least `1 + c₀`. -/
theorem itp_approx_ratio_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) :
    ∃ O : Plane, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {α : ℝ}, 1 < α →
        ∃ T : ℕ → Ω → List Plane,
          (∀ n ω, IsTSPTour (sampleFinset X n ω) (T n ω)) ∧
          EventAAS P (fun n ↦ { ω |
            depotTourCost O (T n ω) ≤ α * tspCost (insert O (sampleFinset X n ω)) ∧
            0 < cvrpOpt O (Nat.sqrt n) (sampleFinset X n ω) ∧
            1 + c₀ ≤ itpCost O (Nat.sqrt n) (T n ω) /
              cvrpOpt O (Nat.sqrt n) (sampleFinset X n ω) }) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  set L : ℝ := ∫ p, nnDist p ({depotLower} : Finset Plane) ∂uniformMeasure unitSquare
  have hL_pos : 0 < L := integral_nnDist_pos (Finset.singleton_nonempty depotLower)
  have hc1_pos : 0 < c1Lower := c1Lower_pos
  have hc1_lt : c1Lower < tspBeta := c1Lower_lt_tspBeta
  have hden_pos : 0 < 2 * L + tspBeta - c1Lower := by linarith
  set c₀ : ℝ := (1 / 2) * (c1Lower / (2 * L + tspBeta - c1Lower))
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨depotLower, c₀, hc0_pos, fun {α} hα ↦ ?_⟩
  refine ⟨fun n ω ↦ karpTour n (sampleFinset X n ω), fun n ω ↦ karpTour_isTSPTour n _, ?_⟩
  -- Choose `ε₁ > 0` so `f(ε₁) > 1 + c₀` and denominator `> 0`
  let f : ℝ → ℝ := fun e ↦
    ((1 - e) * (2 * L - 2 * e + tspBeta)) / ((1 + e) * (2 * L + 2 * e + tspBeta) - c1Lower)
  have hf_cont : ContinuousAt f 0 := by
    have hnum : ContinuousAt (fun e : ℝ ↦ (1 - e) * (2 * L - 2 * e + tspBeta)) 0 := by fun_prop
    have hden : ContinuousAt (fun e : ℝ ↦ (1 + e) * (2 * L + 2 * e + tspBeta) - c1Lower) 0 := by
      fun_prop
    have hne : (1 + (0 : ℝ)) * (2 * L + 2 * 0 + tspBeta) - c1Lower ≠ 0 := by
      simp only [add_zero, mul_zero, one_mul]; exact hden_pos.ne'
    exact hnum.div hden hne
  have hf0 : 1 + c₀ < f 0 := by
    have heq : f 0 = 1 + c1Lower / (2 * L + tspBeta - c1Lower) := by
      dsimp only [f]; simp only [sub_zero, mul_zero, add_zero, one_mul]
      field_simp [hden_pos.ne']; ring
    rw [heq]; dsimp only [c₀]; linarith [div_pos hc1_pos hden_pos]
  have hev_f := hf_cont.tendsto.eventually (lt_mem_nhds hf0)
  have hden_cont : ContinuousAt (fun e : ℝ ↦ (1 + e) * (2 * L + 2 * e + tspBeta) - c1Lower) 0 := by
    fun_prop
  have hev_den := hden_cont.tendsto.eventually (lt_mem_nhds (by
    change (0 : ℝ) < (1 + 0) * (2 * L + 2 * 0 + tspBeta) - c1Lower; linarith))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp (hev_f.and hev_den)
  set ε₁ : ℝ := min (min (1 / 4) (L / 4)) (r / 2)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₁_lt : ε₁ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε₁_L : 2 * ε₁ < 2 * L := by
    have : ε₁ ≤ L / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hf_val := hr_ball (y :=
    ε₁) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₁_pos]; exact hε₁_lt)
  obtain ⟨E_opt, hEopt_aas, hEopt_null, hEopt_sub⟩ := opt_strictly_better_bound_event hX hε₁_pos
  obtain ⟨E_itp, hEitp_aas, hEitp_null, hEitp_sub⟩ := itp_tight_lower_bound_event hX hα hε₁_pos
  have hE12_aas : EventAAS P (fun n ↦ E_opt n ∩ E_itp n) := hEopt_aas.inter₀ hEitp_aas hEitp_null
  -- SLLN for `radialCost`
  have hslln := ae_tendsto_nnDist_avg hX (Finset.singleton_nonempty depotLower)
  have hrad_aas : EventAAS P (fun n ↦ { ω |
      (2 * L - 2 * ε₁) * Real.sqrt (n : ℝ) < radialCost depotLower (Nat.sqrt n)
        (sampleFinset X n ω) ∧
      radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) < (2 * L +
        2 * ε₁) * Real.sqrt (n : ℝ) }) := by
    have hinj_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, Function.Injective (fun i : Fin n ↦ X i.val ω) :=
      ae_all_iff.mpr fun n ↦ ae_injective_sample hX n
    refine eventAAS_of_ae_eventually ?_
    filter_upwards [hslln, hinj_ae] with ω hω hinj
    have hratio_k : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (Nat.sqrt n : ℝ)) atTop (𝓝 1) := by
      have hhi : Tendsto (fun n : ℕ ↦ 1 + (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 1) := by
        have hnat : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ)) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]; intro b
          refine ⟨(Nat.ceil (max b 0)) ^ 2, fun n hn ↦ ?_⟩
          have hle : Nat.ceil (max b 0) ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
          exact (le_max_left b 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hle))
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hnat)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hk : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.le_sqrt.mpr (by omega))
        rw [one_le_div hk]
        have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
          exact_mod_cast (by rw [sq]; exact Nat.sqrt_le n)
        have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hk : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.le_sqrt.mpr (by omega))
        have h1 : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
          exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt n)
        have h2 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h1; rw [Real.sqrt_sq (by positivity)] at h2
        rw [div_le_iff₀ hk]
        have hrew : (1 + (Nat.sqrt n : ℝ)⁻¹) * (Nat.sqrt n : ℝ) = (Nat.sqrt n : ℝ) + 1 := by
          field_simp [hk.ne']
        linarith
    have hrad_lim : Tendsto (fun n : ℕ ↦
        radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) / Real.sqrt (n : ℝ))
        atTop (𝓝 (2 * L)) := by
      have hprod := ((hω.const_mul 2).mul hratio_k)
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hk : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.le_sqrt.mpr (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [radialCost_eq, sampleFinset_eq_image_fin, Finset.sum_image (fun _ _ _ _ h ↦ hinj n h)]
      have hsum_eq : ∑ i : Fin n, dist depotLower (X i.val ω) =
          ∑ i ∈ Finset.range n, nnDist (X i ω) ({depotLower} : Finset Plane) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [nnDist_singleton, dist_comm]
      rw [hsum_eq]
      have hsq_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hk.ne', hsq.ne', hn_pos.ne']
      rw [hsq_sq]
    filter_upwards [hrad_lim.eventually (lt_mem_nhds (show 2 * L - 2 * ε₁ < 2 * L by linarith)),
      hrad_lim.eventually (gt_mem_nhds (show 2 * L < 2 * L + 2 * ε₁ by linarith)),
      eventually_ge_atTop 1] with n hlo hhi hn1
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨(lt_div_iff₀ hsq).mp hlo, (div_lt_iff₀ hsq).mp hhi⟩
  -- Intersect `E_opt ∩ E_itp` with `hrad_aas` (via null-measurability of `E_opt ∩ E_itp`!)
  have hEall : EventAAS P (fun n ↦
      { ω | (2 * L - 2 * ε₁) * Real.sqrt (n : ℝ) <
              radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) ∧
            radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) <
              (2 * L + 2 * ε₁) * Real.sqrt (n : ℝ) } ∩ (E_opt n ∩ E_itp n)) :=
    hrad_aas.inter₀ hE12_aas (fun n ↦ (hEopt_null n).inter (hEitp_null n))
  refine hEall.mono ?_
  filter_upwards [hEopt_sub, hEitp_sub, eventually_ge_atTop 1] with n hopt_n hitp_n hn1 ω hω
  rcases hω with ⟨⟨hrad_lo, hrad_hi⟩, hopt_mem, hitp_mem⟩
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hopt_lt := hopt_n ω hopt_mem
  obtain ⟨happrox, hitp_gt⟩ := hitp_n ω hitp_mem
  have hrad_pos : 0 < radialCost depotLower (Nat.sqrt n) (sampleFinset X n ω) :=
    lt_trans (mul_pos (by linarith) hsq_pos) hrad_lo
  have hopt_pos : 0 < cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) :=
    lt_of_lt_of_le hrad_pos
      ((le_max_left _ _).trans (cvrpOpt_ge_max_radial_tsp depotLower hk_pos _))
  have hopt_ub : cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) <
      ((1 + ε₁) * (2 * L + 2 * ε₁ + tspBeta) - c1Lower) * Real.sqrt (n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hrad_hi (show 0 < 1 + ε₁ by linarith)
    linarith
  have hitp_lb : ((1 - ε₁) * (2 * L - 2 * ε₁ + tspBeta)) * Real.sqrt (n : ℝ) <
      itpCost depotLower (Nat.sqrt n) (karpTour n (sampleFinset X n ω)) := by
    have h1 := mul_lt_mul_of_pos_left hrad_lo (show 0 < 1 - ε₁ by
      have : ε₁ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith)
    linarith
  refine ⟨happrox, hopt_pos, ?_⟩
  have hf_eq : f ε₁ = (((1 - ε₁) * (2 * L - 2 * ε₁ + tspBeta)) * Real.sqrt (n : ℝ)) /
      (((1 + ε₁) * (2 * L + 2 * ε₁ + tspBeta) - c1Lower) * Real.sqrt (n : ℝ)) := by
    dsimp only [f]; field_simp [hsq_pos.ne']
  have hratio_gt : f ε₁ < itpCost depotLower (Nat.sqrt n) (karpTour n (sampleFinset X n ω)) /
      cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) := by
    rw [hf_eq]
    have hnum_pos : 0 < ((1 - ε₁) * (2 * L - 2 * ε₁ + tspBeta)) * Real.sqrt (n : ℝ) := by
      have : ε₁ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
      have : 0 < 1 - ε₁ := by linarith
      have : 0 < 2 * L - 2 * ε₁ + tspBeta := by linarith
      positivity
    calc (((1 - ε₁) * (2 * L - 2 * ε₁ + tspBeta)) * Real.sqrt (n : ℝ)) /
            (((1 + ε₁) * (2 * L + 2 * ε₁ + tspBeta) - c1Lower) * Real.sqrt (n : ℝ))
        < (((1 - ε₁) * (2 * L - 2 * ε₁ + tspBeta)) * Real.sqrt (n : ℝ)) /
            cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) :=
          div_lt_div_of_pos_left hnum_pos hopt_pos hopt_ub
      _ < itpCost depotLower (Nat.sqrt n) (karpTour n (sampleFinset X n ω)) /
            cvrpOpt depotLower (Nat.sqrt n) (sampleFinset X n ω) :=
          div_lt_div_of_pos_right hitp_lb hopt_pos
  linarith [hf_val.1]

/-! ### 6. Unconditional intended-domain joint non-vacuity witness -/

/-- Canonical i.i.d. uniform probability space on `[0, 1]²` inhabiting `IsUniformIID` without any
extra hypotheses. -/
theorem isUniformIID_infinitePi_unitSquare :
    have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
      isProbabilityMeasure_uniformMeasure_unitSquare
    IsUniformIID (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure unitSquare)
      (fun i (ω : ℕ → Plane) ↦ ω i) unitSquare := by
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  rw [isUniformIID_iff]
  refine ⟨inferInstance, ?_, fun i ↦ ?_⟩
  · simpa using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ uniformMeasure unitSquare) (X := fun _ (p : Plane) ↦ p)
      (fun _ ↦ measurable_id)
  · exact ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure unitSquare) i⟩

/-- Intended-domain joint non-vacuity instantiation of the main theorems (`thm:not-ptas`,
`thm:better-ratio`, multi-depot generalization, `lem:TSP`, `lem:OPT-better`, `lem:ITP-tight`) on the
canonical i.i.d. uniform `[0, 1]²` product measure. -/
example :
    have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
      isProbabilityMeasure_uniformMeasure_unitSquare
    let P := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure unitSquare
    let X : ℕ → (ℕ → Plane) → Plane := fun i ω ↦ ω i
    (∃ O : Plane, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {α : ℝ}, 1 < α → ∃ T : ℕ → (ℕ → Plane) → List Plane,
        (∀ n ω, IsTSPTour (sampleFinset X n ω) (T n ω)) ∧
        EventAAS P (fun n ↦ { ω |
          depotTourCost O (T n ω) ≤ α * tspCost (insert O (sampleFinset X n ω)) ∧
          0 < cvrpOpt O (Nat.sqrt n) (sampleFinset X n ω) ∧
          1 + c₀ ≤ itpCost O (Nat.sqrt n) (T n ω) /
            cvrpOpt O (Nat.sqrt n) (sampleFinset X n ω) })) ∧
    EventAAS P (fun n ↦ { ω |
      ∀ (k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (c : List Plane), IsTSPTour (sampleFinset X n ω) c →
          depotTourCost depotLower c ≤ 1 * tspCost (insert depotLower (sampleFinset X n ω)) →
          0 < cvrpOpt depotLower k (sampleFinset X n ω) ∧
          itpCost depotLower k c / cvrpOpt depotLower k (sampleFinset X n ω) ≤
            (915 / 1000 : ℝ) + 1 }) ∧
    (betaLower < tspBeta ∧ tspBeta < betaUpper) := by
  have hX := isUniformIID_infinitePi_unitSquare
  have hbdd_sq : Bornology.IsBounded unitSquare := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_unitSquare_iff] at hp
    have h1 := dist_plane_le_l1 p 0
    simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at h1
    rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1] at h1
    linarith [hp.1.2, hp.2.2]
  exact ⟨itp_approx_ratio_lower_bound hX,
    itp_approx_ratio_upper_bound hX depotLower le_rfl,
    (lemma_TSP measurableSet_unitSquare hbdd_sq
      (by rw [volume_unitSquare]; exact zero_lt_one) hX).2⟩

end LowerBoundITP

end Papers.arxiv_2109_06958
