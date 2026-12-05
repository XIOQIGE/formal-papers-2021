module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.Dynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Monotone

/-!
# Dynamic Social Distancing Game: Global Existence of Population Dynamics

This module completes the well-posedness analysis of the continuum-agent SIR/SIRD infection
dynamics (1) under standing Assumptions 1–3, stated in Section 2 and proved in Appendix A.1 of
Kordonis, Lagos, and Papavassilopoulos (`arXiv:2105.12431v1`):

- Step-by-step Banach-space Picard–Lindelöf evolution on $X = L^1([0, 1), \mathbb{R}^2)$
  (`IsPicardLindelof.of_time_independent` and
  `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) using the public saturated step
  vector field `satStepField` and Lipschitz bound `lipschitzWith_satStepField` from
  `Papers.arxiv_2105_12431.Dynamics` (equation (21)).
- Individual Picard iteration on each decision interval $[t_k, t_{k+1}]$ producing Borel
  measurable, continuously differentiable trajectories $(S^i(t), I^i(t))$ for every $i \in [0, 1)$,
  $[0, 1]^2$ compartment invariance, integrability and density-continuity well-posedness, and
  identification with the unsaturated ODE (1).

## Main declarations

- `Papers.arxiv_2105_12431.exists_isIndividualDynamicsSol`: global existence of a solution
  $(S^i(t), I^i(t))$ to (1) on $[0, 1) \times [0, T]$ under standing Assumptions 1–3.

## Source correspondence

- Section 2 and Appendix A.1 (`dynamicGame_.tex:218, 587-610`):
  `exists_isIndividualDynamicsSol`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2105_12431

private lemma satB_neg {B : ℝ} (hB : 0 ≤ B) (z : ℝ) : satB B (-z) = -satB B z := by
  rw [satB_def, satB_def]
  rcases le_total z B with h1 | h1 <;> rcases le_total (-B) z with h2 | h2
  · rw [min_eq_left h1, min_eq_left (by linarith : -z ≤ B),
      max_eq_left h2, max_eq_left (by linarith : -B ≤ -z)]
  · rw [min_eq_left h1, min_eq_right (by linarith : B ≤ -z),
      max_eq_right h2, max_eq_left (by linarith : -B ≤ B), neg_neg]
  · rw [min_eq_right h1, min_eq_left (by linarith : -z ≤ B),
      max_eq_left (by linarith : -B ≤ B), max_eq_right (by linarith : -z ≤ -B)]
  · have hB0 : B = 0 := by linarith
    subst hB0; simp

private lemma satB_monotone (B : ℝ) : Monotone (satB B) := by
  intro x y hxy
  rw [satB_def, satB_def]
  exact max_le_max_right _ (min_le_min_right _ hxy)

private lemma satB_add_sub_nonpos {B : ℝ} (hB : 0 ≤ B) (a c : ℝ) (hc : 0 ≤ c) :
    satB B (-a) + satB B (a - c) ≤ 0 := by
  have h1 : satB B (a - c) ≤ satB B a := satB_monotone B (by linarith)
  rw [satB_neg hB]
  linarith

private lemma norm_prod_pair_le {u v : ℝ} : ‖(u, v)‖ ≤ |u| + |v| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma riemannSum_tendsto_intervalIntegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto
      (fun m : ℕ ↦ ((b - a) / ((m + 1 : ℕ) : ℝ)) *
        ∑ q : Fin (m + 1), f (a + ((q : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)))
      atTop (nhds (∫ s in a..b, f s)) := by
  by_cases hab_eq : a = b
  · subst hab_eq; simp
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N0, fun m hm ↦ ?_⟩
    let M : ℝ := ((m + 1 : ℕ) : ℝ)
    have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos m)
    let pt : ℕ → ℝ := fun q ↦ a + ((q : ℝ) / M) * (b - a)
    have hpt_mem : ∀ q ≤ m + 1, pt q ∈ Icc a b := fun q hq ↦ by
      have hd0 : 0 ≤ (q : ℝ) / M := div_nonneg (Nat.cast_nonneg q) (le_of_lt hM_pos)
      have hd1 : (q : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hq)
      exact ⟨by dsimp only [pt]; linarith [mul_nonneg hd0 (le_of_lt hba_pos)],
        by dsimp only [pt]; nlinarith⟩
    have hpt_step : ∀ q : ℕ, pt (q + 1) - pt q = (b - a) / M := fun q ↦ by
      dsimp only [pt]; push_cast; field_simp [ne_of_gt hM_pos]; ring
    have hstep_lt : (b - a) / M < δ := by
      have hm_gt : (b - a) / δ < M := lt_trans hN0 (Nat.cast_lt.mpr (Nat.lt_succ_of_le hm))
      rw [div_lt_iff₀ hM_pos]; rw [div_lt_iff₀ hδ] at hm_gt; linarith
    have h_split_int :
        ∫ s in a..b, f s = ∑ q ∈ Finset.range (m + 1), ∫ s in pt q..pt (q + 1), f s := by
      have h_tele : ∀ n : ℕ, n ≤ m + 1 →
          ∫ s in a..pt n, f s = ∑ q ∈ Finset.range n, ∫ s in pt q..pt (q + 1), f s := by
        intro n
        induction n with
        | zero => intro _; simp [pt]
        | succ n ih =>
          intro hn
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
          refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
          · exact (hf.mono (Icc_subset_Icc le_rfl
              (hpt_mem n (Nat.le_of_succ_le hn)).2)).intervalIntegrable_of_Icc
              (hpt_mem n (Nat.le_of_succ_le hn)).1
          · exact (hf.mono (Icc_subset_Icc (hpt_mem n (Nat.le_of_succ_le hn)).1
              (hpt_mem (n + 1) hn).2)).intervalIntegrable_of_Icc
              (by linarith [hpt_step n, div_pos hba_pos hM_pos])
      have hptM : pt (m + 1) = b := by dsimp only [pt, M]; field_simp [ne_of_gt hM_pos]; ring
      rw [← hptM]; exact h_tele (m + 1) le_rfl
    have h_sum_eq :
        ((b - a) / M) * ∑ q : Fin (m + 1), f (pt q.1) =
        ∑ q ∈ Finset.range (m + 1), ∫ _ in pt q..pt (q + 1), f (pt q) := by
      rw [← Finset.sum_range (fun q ↦ f (pt q)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step q, mul_comm]
    rw [Real.dist_eq, h_sum_eq, h_split_int, ← Finset.sum_sub_distrib]
    have h_each : ∀ q ∈ Finset.range (m + 1),
        |(∫ _ in pt q..pt (q + 1), f (pt q)) - ∫ s in pt q..pt (q + 1), f s| ≤
          ((b - a) / M) * (ε / (2 * (b - a))) := by
      intro q hq
      have hq_lt : q < m + 1 := Finset.mem_range.mp hq
      have hle : pt q ≤ pt (q + 1) := by linarith [hpt_step q, div_pos hba_pos hM_pos]
      have hsub_icc : Icc (pt q) (pt (q + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hpt_mem q (Nat.le_of_lt hq_lt)).1
          (hpt_mem (q + 1) (Nat.succ_le_of_lt hq_lt)).2
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((hf.mono hsub_icc).intervalIntegrable_of_Icc hle)]
      calc
        |∫ s in pt q..pt (q + 1), (f (pt q) - f s)|
          ≤ ∫ s in pt q..pt (q + 1), |f (pt q) - f s| :=
              intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in pt q..pt (q + 1), (ε / (2 * (b - a))) := by
              refine intervalIntegral.integral_mono_on hle
                (((continuousOn_const.sub (hf.mono hsub_icc)).abs).intervalIntegrable_of_Icc hle)
                intervalIntegrable_const fun s hs ↦ ?_
              have hdist : dist (pt q) s < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
                linarith [hs.2, hpt_step q]
              have hfl := hδ_prop (pt q) (hpt_mem q (Nat.le_of_lt hq_lt)) s (hsub_icc hs) hdist
              rw [Real.dist_eq] at hfl; exact le_of_lt hfl
        _ = ((b - a) / M) * (ε / (2 * (b - a))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step q]
    calc
      |∑ q ∈ Finset.range (m + 1),
          ((∫ _ in pt q..pt (q + 1), f (pt q)) - ∫ s in pt q..pt (q + 1), f s)|
        ≤ ∑ q ∈ Finset.range (m + 1),
            |(∫ _ in pt q..pt (q + 1), f (pt q)) - ∫ s in pt q..pt (q + 1), f s| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (m + 1), ((b - a) / M) * (ε / (2 * (b - a))) :=
            Finset.sum_le_sum h_each
      _ = M * (((b - a) / M) * (ε / (2 * (b - a)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 2 := by field_simp [ne_of_gt hM_pos, ne_of_gt hba_pos]
      _ < ε := half_lt_self hε

private lemma measurable_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ} (hmeas : ∀ s ∈ Icc a b, Measurable (fun i ↦ f i s))
    (hcont : ∀ i : ℝ, ContinuousOn (fun s ↦ f i s) (Icc a b)) :
    Measurable (fun i ↦ ∫ s in a..b, f i s) := by
  let S : ℕ → ℝ → ℝ := fun m i ↦
    ((b - a) / ((m + 1 : ℕ) : ℝ)) *
      ∑ q : Fin (m + 1), f i (a + ((q : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a))
  have hS_meas : ∀ m : ℕ, Measurable (S m) := by
    intro m
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun q _ ↦ hmeas _ ?_)
    have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hd0 : 0 ≤ (q : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
    have hd1 : (q : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (le_of_lt q.isLt))
    exact ⟨by linarith [mul_nonneg hd0 (sub_nonneg.mpr hab)], by nlinarith [sub_nonneg.mpr hab]⟩
  exact measurable_of_tendsto_metrizable hS_meas
    (tendsto_pi_nhds.mpr fun i ↦ riemannSum_tendsto_intervalIntegral hab (hcont i))

private lemma measurable_intervalIntegral_prod_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ × ℝ} (hmeas : ∀ s ∈ Icc a b, Measurable (fun i ↦ f i s))
    (hcont : ∀ i : ℝ, ContinuousOn (fun s ↦ f i s) (Icc a b)) :
    Measurable (fun i ↦ ∫ s in a..b, f i s) := by
  have heq : (fun i ↦ ∫ s in a..b, f i s) =
      (fun i ↦ (∫ s in a..b, (f i s).1, ∫ s in a..b, (f i s).2)) := funext fun i ↦ by
    ext
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
        ((hcont i).intervalIntegrable_of_Icc hab)).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
        ((hcont i).intervalIntegrable_of_Icc hab)).symm
  rw [heq]
  exact (measurable_intervalIntegral_of_continuousOn hab
      (fun s hs ↦ measurable_fst.comp (hmeas s hs))
      (fun i ↦ continuous_fst.comp_continuousOn (hcont i))).prodMk
    (measurable_intervalIntegral_of_continuousOn hab
      (fun s hs ↦ measurable_snd.comp (hmeas s hs))
      (fun i ↦ continuous_snd.comp_continuousOn (hcont i)))

private lemma nonneg_of_deriv_nonneg_where_neg {a b : ℝ} {f f' : ℝ → ℝ}
    (ha : 0 ≤ f a) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Ioo a b, f t < 0 → 0 ≤ f' t) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦ by subst h; linarith
  let S : Set ℝ := {s ∈ Icc a t₁ | 0 ≤ f s}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, le_of_lt hat₁⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hsub : S = Subtype.val '' {s : Icc a t₁ | 0 ≤ f s.1} := by
      ext x
      exact ⟨fun ⟨hx, hf⟩ ↦ ⟨⟨x, hx⟩, hf, rfl⟩, fun ⟨⟨y, hy⟩, hf, hyx⟩ ↦ hyx ▸ ⟨hy, hf⟩⟩
    rw [hsub]
    have hcont_sub : Continuous (fun s : Icc a t₁ ↦ f s.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hcont.mono (Icc_subset_Icc le_rfl ht₁.2))
    exact ((IsClosed.isCompact (isClosed_le continuous_const hcont_sub)).image
      continuous_subtype_val).isClosed
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
    have hf0 := ht₀_mem.2; rw [h] at hf0; linarith
  have hneg_on : ∀ s ∈ Ioc t₀ t₁, f s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    linarith [hs.1, le_csSup hS_bdd ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt hs.1), hs.2⟩, hge⟩]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ht₀_lt
    (hcont.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁.2))
    (fun s hs ↦ hderiv s (Ioo_subset_Ioo ht₀_mem.1.1 ht₁.2 hs))
  have hf'_nonneg : 0 ≤ f' c :=
    hpos c (Ioo_subset_Ioo ht₀_mem.1.1 ht₁.2 hc_mem) (hneg_on c ⟨hc_mem.1, le_of_lt hc_mem.2⟩)
  have hslope_neg : (f t₁ - f t₀) / (t₁ - t₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [ht₀_mem.2]) (sub_pos.mpr ht₀_lt)
  linarith

private noncomputable def indLipschitzConst (P : GameParams) : ℝ≥0 :=
  ⟨2 * P.r * P.u_M ^ 2 + satBound P, by
    have hB : 0 ≤ satBound P := le_of_lt (satBound_pos P)
    nlinarith [P.hr, sq_nonneg P.u_M]⟩

private noncomputable def indSatVec (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) (m : ℝ → ℝ) (i t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (satB (satBound P) (-P.r * prof.act i k * clampUnit p.1 * m t),
    satB (satBound P) (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2))

private lemma ae_mem_Ico_unitAgentMeasure :
    ∀ᵐ i ∂unitAgentMeasure, i ∈ Ico (0 : ℝ) 1 := by
  rw [unitAgentMeasure_def]
  exact ae_restrict_mem measurableSet_Ico

private lemma norm_indSatVec_le (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) (m : ℝ → ℝ) (i t : ℝ) (p : ℝ × ℝ) :
    ‖indSatVec P prof k m i t p‖ ≤ 2 * satBound P := by
  have hB : 0 ≤ satBound P := le_of_lt (satBound_pos P)
  have h1 := abs_satB_le hB (-P.r * prof.act i k * clampUnit p.1 * m t)
  have h2 := abs_satB_le hB (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2)
  have hnorm := norm_prod_pair_le
    (u := satB (satBound P) (-P.r * prof.act i k * clampUnit p.1 * m t))
    (v := satB (satBound P) (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2))
  dsimp only [indSatVec]; linarith

private lemma lipschitzWith_indSatVec (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {m : ℝ → ℝ} {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) {t : ℝ}
    (hm_bound : |m t| ≤ P.u_M) :
    LipschitzWith (indLipschitzConst P) (indSatVec P prof k m i t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have hr0 : 0 ≤ P.r := le_of_lt P.hr
  have huM0 : 0 ≤ P.u_M := le_of_lt (lt_trans P.hum P.hu_lt)
  have hact_abs : |prof.act i k| ≤ P.u_M :=
    abs_le.mpr ⟨by linarith [P.hum, P.hu_lt, (prof.mem_actionSpace i hi k).1],
      (prof.mem_actionSpace i hi k).2⟩
  have hcl_diff : |clampUnit p.1 - clampUnit q.1| ≤ dist p q := by
    have h1 := lipschitzWith_clampUnit.dist_le_mul p.1 q.1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h2 : |p.1 - q.1| ≤ dist p q := by
      rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    exact le_trans h1 h2
  have hsnd_diff : |p.2 - q.2| ≤ dist p q := by
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hprod_diff : |P.r * prof.act i k * clampUnit p.1 * m t -
      P.r * prof.act i k * clampUnit q.1 * m t| ≤ P.r * P.u_M ^ 2 * dist p q := by
    rw [show P.r * prof.act i k * clampUnit p.1 * m t -
        P.r * prof.act i k * clampUnit q.1 * m t =
        P.r * prof.act i k * m t * (clampUnit p.1 - clampUnit q.1) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos P.hr]
    calc
      P.r * |prof.act i k| * |m t| * |clampUnit p.1 - clampUnit q.1|
        ≤ P.r * P.u_M * P.u_M * dist p q :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hact_abs hr0) hm_bound
              (abs_nonneg _) (mul_nonneg hr0 huM0))
            hcl_diff (abs_nonneg _) (mul_nonneg (mul_nonneg hr0 huM0) huM0)
      _ = P.r * P.u_M ^ 2 * dist p q := by ring
  have hsat_lip := lipschitzWith_satB (satBound P)
  have hc1 : |satB (satBound P) (-P.r * prof.act i k * clampUnit p.1 * m t) -
      satB (satBound P) (-P.r * prof.act i k * clampUnit q.1 * m t)| ≤
      P.r * P.u_M ^ 2 * dist p q := by
    have h1 := hsat_lip.dist_le_mul
      (-P.r * prof.act i k * clampUnit p.1 * m t)
      (-P.r * prof.act i k * clampUnit q.1 * m t)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    rw [show -P.r * prof.act i k * clampUnit p.1 * m t -
        -P.r * prof.act i k * clampUnit q.1 * m t =
        -(P.r * prof.act i k * clampUnit p.1 * m t -
          P.r * prof.act i k * clampUnit q.1 * m t) by ring, abs_neg] at h1
    exact le_trans h1 hprod_diff
  have hc2 : |satB (satBound P)
      (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2) -
      satB (satBound P)
      (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2)| ≤
      P.r * P.u_M ^ 2 * dist p q + satBound P * dist p q := by
    have h1 := hsat_lip.dist_le_mul
      (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2)
      (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h_split :
        (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2) -
        (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2) =
        (P.r * prof.act i k * clampUnit p.1 * m t -
          P.r * prof.act i k * clampUnit q.1 * m t) - P.αAgent i * (p.2 - q.2) := by ring
    calc
      |satB (satBound P) (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2) -
          satB (satBound P) (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2)|
        ≤ |(P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2) -
            (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2)| := h1
      _ ≤ |P.r * prof.act i k * clampUnit p.1 * m t -
            P.r * prof.act i k * clampUnit q.1 * m t| + P.αAgent i * |p.2 - q.2| := by
            rw [h_split]
            calc
              |(P.r * prof.act i k * clampUnit p.1 * m t -
                  P.r * prof.act i k * clampUnit q.1 * m t) - P.αAgent i * (p.2 - q.2)|
                ≤ |P.r * prof.act i k * clampUnit p.1 * m t -
                    P.r * prof.act i k * clampUnit q.1 * m t| +
                  |P.αAgent i * (p.2 - q.2)| := abs_sub _ _
              _ = |P.r * prof.act i k * clampUnit p.1 * m t -
                    P.r * prof.act i k * clampUnit q.1 * m t| +
                  P.αAgent i * |p.2 - q.2| := by
                  have hα : 0 < P.αAgent i := P.hα_pos _
                  rw [abs_mul, abs_of_pos hα]
      _ ≤ P.r * P.u_M ^ 2 * dist p q + satBound P * dist p q :=
            add_le_add hprod_diff (mul_le_mul (α_le_satBound P (P.typeOf i))
              hsnd_diff (abs_nonneg _) (le_of_lt (satBound_pos P)))
  rw [dist_eq_norm]
  have hnorm := norm_prod_pair_le
    (u := (indSatVec P prof k m i t p - indSatVec P prof k m i t q).1)
    (v := (indSatVec P prof k m i t p - indSatVec P prof k m i t q).2)
  change ‖(satB (satBound P) (-P.r * prof.act i k * clampUnit p.1 * m t) -
      satB (satBound P) (-P.r * prof.act i k * clampUnit q.1 * m t),
    satB (satBound P) (P.r * prof.act i k * clampUnit p.1 * m t - P.αAgent i * p.2) -
      satB (satBound P) (P.r * prof.act i k * clampUnit q.1 * m t - P.αAgent i * q.2))‖ ≤
    (2 * P.r * P.u_M ^ 2 + satBound P) * dist p q
  dsimp only [indSatVec, Prod.fst_sub, Prod.snd_sub] at hnorm
  linarith

private lemma continuousOn_indSatVec_const (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc a b)) (i : ℝ) (p : ℝ × ℝ) :
    ContinuousOn (fun t ↦ indSatVec P prof k m i t p) (Icc a b) := by
  have hsat : Continuous (satB (satBound P)) :=
    (lipschitzWith_satB (satBound P)).continuous
  exact (hsat.comp_continuousOn (continuousOn_const.mul hm)).prodMk
    (hsat.comp_continuousOn ((continuousOn_const.mul hm).sub continuousOn_const))

private lemma continuousOn_indSatVec_curve (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc a b)) (i : ℝ)
    {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ContinuousOn (fun s ↦ indSatVec P prof k m i s (γ s)) (Icc a b) := by
  have hsat : Continuous (satB (satBound P)) :=
    (lipschitzWith_satB (satBound P)).continuous
  have hcl : ContinuousOn (fun s ↦ clampUnit (γ s).1) (Icc a b) :=
    lipschitzWith_clampUnit.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hγ)
  exact (hsat.comp_continuousOn ((continuousOn_const.mul hcl).mul hm)).prodMk
    (hsat.comp_continuousOn (((continuousOn_const.mul hcl).mul hm).sub
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hγ))))

private lemma measurable_indSatVec_slice (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) (m_t : ℝ) {w : ℝ → ℝ × ℝ} (hw : Measurable w) :
    Measurable (fun i ↦ indSatVec P prof k (fun _ ↦ m_t) i 0 (w i)) := by
  have hact : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  have hsat : Measurable (satB (satBound P)) :=
    (lipschitzWith_satB (satBound P)).continuous.measurable
  have hcl : Measurable (fun i ↦ clampUnit (w i).1) :=
    lipschitzWith_clampUnit.continuous.measurable.comp (measurable_fst.comp hw)
  exact (hsat.comp (((measurable_const.mul hact).mul hcl).mul measurable_const)).prodMk
    (hsat.comp ((((measurable_const.mul hact).mul hcl).mul measurable_const).sub
      (P.measurable_αAgent.mul (measurable_snd.comp hw))))

private lemma memLp_initialPair {S_a I_a : ℝ → ℝ}
    (hSa_meas : Measurable S_a) (hIa_meas : Measurable I_a)
    (hbounds : ∀ i ∈ Ico (0 : ℝ) 1, 0 ≤ S_a i ∧ 0 ≤ I_a i ∧ S_a i + I_a i ≤ 1) :
    MemLp (fun i ↦ (S_a i, I_a i)) 1 unitAgentMeasure := by
  refine MemLp.of_bound (hSa_meas.prodMk hIa_meas).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
  have hb := hbounds i hi
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hb.1, abs_of_nonneg hb.2.1]
  exact max_le (by linarith) (by linarith)

private lemma exists_banach_step_ode (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} (hab : a < b) (x₀ : Lp (ℝ × ℝ) 1 unitAgentMeasure) :
    ∃ x : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure,
      x a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivAt x (satStepField P prof k (x t)) t := by
  let L : ℝ≥0 := ⟨2 * satBound P, by linarith [satBound_pos P]⟩
  let a_ball : ℝ≥0 := L * ⟨(b + 1) - (a - 1), by linarith⟩ + 1
  have hpl : IsPicardLindelof (fun _ ↦ satStepField P prof k)
      (tmin := a - 1) (tmax := b + 1) ⟨a, ⟨by linarith, by linarith⟩⟩
      x₀ a_ball 0 L (stepLipschitzConst P) := by
    refine IsPicardLindelof.of_time_independent
      (fun z _ ↦ norm_satStepField_le P prof k z)
      (lipschitzWith_satStepField P prof k).lipschitzOnWith ?_
    change (2 * satBound P) * max ((b + 1) - a) (a - (a - 1)) ≤
      (2 * satBound P) * ((b + 1) - (a - 1)) + 1 - 0
    have hmax : max ((b + 1) - a) (a - (a - 1)) ≤ (b + 1) - (a - 1) :=
      max_le (by linarith) (by linarith)
    nlinarith [satBound_pos P]
  obtain ⟨x, hx0, hx_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x, hx0, fun t ht ↦ (hx_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))⟩

private noncomputable def stepMeanInfected (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) (x : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure) (t : ℝ) : ℝ :=
  ∫ i, clampUnit (x t i).2 * prof.act i k ∂unitAgentMeasure

private lemma stepMeanInfected_bounds (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) (x : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure) (t : ℝ) :
    0 ≤ stepMeanInfected P prof k x t ∧ stepMeanInfected P prof k x t ≤ P.u_M := by
  have hact_meas : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  have hint : Integrable (fun i ↦ clampUnit (x t i).2 * prof.act i k) unitAgentMeasure := by
    have hmeas : AEStronglyMeasurable (fun i ↦ clampUnit (x t i).2 * prof.act i k)
        unitAgentMeasure :=
      (lipschitzWith_clampUnit.continuous.comp_aestronglyMeasurable
        ((Lp.memLp (x t)).integrable le_rfl).snd.aestronglyMeasurable).mul
        hact_meas.aestronglyMeasurable
    refine Integrable.of_bound hmeas P.u_M ?_
    filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
    have hub := prof.mem_actionSpace i hi k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_trans (le_of_lt P.hum) hub.1)]
    exact (mul_le_mul (abs_clampUnit_le_one _) hub.2
      (le_trans (le_of_lt P.hum) hub.1) zero_le_one).trans_eq (one_mul _)
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
    exact mul_nonneg (clampUnit_nonneg _)
      (le_trans (le_of_lt P.hum) (prof.mem_actionSpace i hi k).1)
  · calc
      stepMeanInfected P prof k x t
        ≤ ∫ _ : ℝ, P.u_M ∂unitAgentMeasure := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
          have hub := prof.mem_actionSpace i hi k
          exact (mul_le_mul (clampUnit_le_one _) hub.2
            (le_trans (le_of_lt P.hum) hub.1) zero_le_one).trans_eq (one_mul _)
      _ = P.u_M := by simp

private lemma continuousOn_stepMeanInfected (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} {x : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure}
    (hx_cont : ContinuousOn x (Icc a b)) :
    ContinuousOn (stepMeanInfected P prof k x) (Icc a b) := by
  have huM0 : 0 ≤ P.u_M := le_of_lt (lt_trans P.hum P.hu_lt)
  have hact_meas : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  have hact_bdd : ∀ᵐ i ∂unitAgentMeasure, ‖prof.act i k‖ ≤ P.u_M := by
    filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
    have hm := prof.mem_actionSpace i hi k
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [P.hum, P.hu_lt, hm.1], hm.2⟩
  have hclamp_int : ∀ z : Lp (ℝ × ℝ) 1 unitAgentMeasure,
      Integrable (fun i ↦ clampUnit (z i).2 * prof.act i k) unitAgentMeasure := by
    intro z
    have hmeas : AEStronglyMeasurable (fun i ↦ clampUnit (z i).2 * prof.act i k)
        unitAgentMeasure :=
      (lipschitzWith_clampUnit.continuous.comp_aestronglyMeasurable
        ((Lp.memLp z).integrable le_rfl).snd.aestronglyMeasurable).mul
        hact_meas.aestronglyMeasurable
    refine Integrable.of_bound hmeas P.u_M ?_
    filter_upwards [hact_bdd] with i hi
    rw [Real.norm_eq_abs] at hi
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_clampUnit_le_one _) hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let uM : ℝ≥0 := ⟨P.u_M, huM0⟩
  let g : Lp (ℝ × ℝ) 1 unitAgentMeasure → ℝ :=
    fun z ↦ ∫ i, clampUnit (z i).2 * prof.act i k ∂unitAgentMeasure
  have hlip : LipschitzWith uM g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [Real.dist_eq]
    have hsub : g z₁ - g z₂ =
        ∫ i, (clampUnit (z₁ i).2 - clampUnit (z₂ i).2) * prof.act i k ∂unitAgentMeasure := by
      dsimp only [g]
      rw [← integral_sub (hclamp_int z₁) (hclamp_int z₂)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hsub, ← Real.norm_eq_abs]
    calc
      ‖∫ i, (clampUnit (z₁ i).2 - clampUnit (z₂ i).2) * prof.act i k ∂unitAgentMeasure‖
        ≤ ∫ i, ‖(clampUnit (z₁ i).2 - clampUnit (z₂ i).2) * prof.act i k‖ ∂unitAgentMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ i, P.u_M * ‖(z₁ - z₂) i‖ ∂unitAgentMeasure := by
          refine integral_mono_ae
            (((hclamp_int z₁).sub (hclamp_int z₂)).norm.congr
              (Filter.Eventually.of_forall fun i ↦ by simp [sub_mul]))
            (((Lp.memLp (z₁ - z₂)).integrable le_rfl).norm.const_mul P.u_M) ?_
          filter_upwards [hact_bdd, Lp.coeFn_sub z₁ z₂] with i hi hts
          have hcl : ‖clampUnit (z₁ i).2 - clampUnit (z₂ i).2‖ ≤ ‖(z₁ - z₂) i‖ := by
            have h1 := lipschitzWith_clampUnit.dist_le_mul (z₁ i).2 (z₂ i).2
            simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← Real.norm_eq_abs] at h1
            rw [hts, Pi.sub_apply]
            exact h1.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
          rw [norm_mul, mul_comm]; exact mul_le_mul hi hcl (norm_nonneg _) huM0
      _ = (uM : ℝ) * dist z₁ z₂ := by
          rw [integral_const_mul, dist_eq_norm, L1.norm_eq_integral_norm]; rfl
  exact hlip.continuous.comp_continuousOn hx_cont

private lemma exists_indTraj_step (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc a b))
    (hm_bounds : ∀ t ∈ Icc a b, 0 ≤ m t ∧ m t ≤ P.u_M)
    {S_a I_a : ℝ → ℝ} (hSa_meas : Measurable S_a) (hIa_meas : Measurable I_a)
    (hinit_bounds : ∀ i ∈ Ico (0 : ℝ) 1, 0 ≤ S_a i ∧ 0 ≤ I_a i ∧ S_a i + I_a i ≤ 1) :
    ∃ y : ℝ → ℝ → ℝ × ℝ,
      (∀ i ∈ Ico (0 : ℝ) 1, y i a = (S_a i, I_a i)) ∧
      (∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
        HasDerivWithinAt (y i) (indSatVec P prof k m i t (y i t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Measurable (fun i ↦ y i t)) ∧
      (∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
        ‖y i t‖ ≤ 1 + 2 * satBound P * (b - a) + 1) := by
  classical
  let L : ℝ≥0 := ⟨2 * satBound P, by linarith [satBound_pos P]⟩
  let a_ball : ℝ≥0 := L * ⟨b - a, sub_nonneg.mpr (le_of_lt hab)⟩ + 1
  have hex : ∀ i ∈ Ico (0 : ℝ) 1, ∃ yi : ℝ → ℝ × ℝ,
      yi a = (S_a i, I_a i) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt yi (indSatVec P prof k m i t (yi t)) (Icc a b) t := by
    intro i hi
    have hpl : IsPicardLindelof (indSatVec P prof k m i)
        (tmin := a) (tmax := b) ⟨a, ⟨le_rfl, le_of_lt hab⟩⟩
        (S_a i, I_a i) a_ball 0 L (indLipschitzConst P) :=
      { lipschitzOnWith := fun t ht ↦ by
          have hmb := hm_bounds t ht
          have habs : |m t| ≤ P.u_M := abs_le.mpr ⟨by linarith [P.hum, P.hu_lt, hmb.1], hmb.2⟩
          exact (lipschitzWith_indSatVec P prof k hi habs).lipschitzOnWith
        continuousOn := fun p _ ↦ continuousOn_indSatVec_const P prof k hm_cont i p
        norm_le := fun _ _ p _ ↦ norm_indSatVec_le P prof k m i _ p
        mul_max_le := by
          change (2 * satBound P) * max (b - a) (a - a) ≤
            (2 * satBound P) * (b - a) + 1 - 0
          rw [sub_self, max_eq_left (sub_nonneg.mpr (le_of_lt hab))]; linarith }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let y : ℝ → ℝ → ℝ × ℝ := fun i t ↦
    if hi : i ∈ Ico (0 : ℝ) 1 then (Classical.choose (hex i hi)) t else (0, 0)
  have hy_init : ∀ i ∈ Ico (0 : ℝ) 1, y i a = (S_a i, I_a i) := fun i hi ↦ by
    dsimp only [y]; split_ifs; exact (Classical.choose_spec (hex i hi)).1
  have hy_deriv : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      HasDerivWithinAt (y i) (indSatVec P prof k m i t (y i t)) (Icc a b) t := by
    intro i hi t ht
    have h1 := (Classical.choose_spec (hex i hi)).2 t ht
    have heq : EqOn (y i) (Classical.choose (hex i hi)) (Icc a b) := fun s _ ↦ by
      dsimp only [y]; split_ifs; rfl
    have h2 := h1.congr_of_mem heq ht
    have hy_eq_t : y i t = Classical.choose (hex i hi) t := by dsimp only [y]; split_ifs; rfl
    rwa [← hy_eq_t] at h2
  have hy_bound : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      ‖y i t‖ ≤ 1 + 2 * satBound P * (b - a) + 1 := by
    intro i hi t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y i) (f' := fun s ↦ indSatVec P prof k m i s (y i s))
      (s := Icc a t) (C := 2 * satBound P)
      (fun s hs ↦
        (hy_deriv i hi s (Icc_subset_Icc le_rfl ht.2 hs)).mono (Icc_subset_Icc le_rfl ht.2))
      (fun s _ ↦ norm_indSatVec_le P prof k m i s (y i s))
      (convex_Icc a t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), hy_init i hi] at hmvt
    have hb0 := hinit_bounds i hi
    have hinit_norm : ‖(S_a i, I_a i)‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb0.1, abs_of_nonneg hb0.2.1]
      exact max_le (by linarith) (by linarith)
    calc
      ‖y i t‖ = ‖(y i t - (S_a i, I_a i)) + (S_a i, I_a i)‖ := by ring_nf
      _ ≤ ‖y i t - (S_a i, I_a i)‖ + ‖(S_a i, I_a i)‖ := norm_add_le _ _
      _ ≤ 2 * satBound P * (t - a) + 1 := add_le_add hmvt hinit_norm
      _ ≤ 1 + 2 * satBound P * (b - a) + 1 := by nlinarith [satBound_pos P, ht.2]
  have hy_picard : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      y i t = (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (y i s) := by
    intro i hi t ht
    have hcont_y : ContinuousOn (y i) (Icc a t) :=
      (HasDerivWithinAt.continuousOn fun s hs ↦ hy_deriv i hi s hs).mono
        (Icc_subset_Icc le_rfl ht.2)
    have hcont_rhs := continuousOn_indSatVec_curve P prof k
      (hm_cont.mono (Icc_subset_Icc le_rfl ht.2)) i hcont_y
    have hint : ∫ s in a..t, indSatVec P prof k m i s (y i s) = y i t - y i a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_y (fun s hs ↦ ?_)
        (hcont_rhs.intervalIntegrable_of_Icc ht.1)
      have hs_ab : s ∈ Ioo a b := Ioo_subset_Ioo le_rfl ht.2 hs
      exact (hy_deriv i hi s (Ioo_subset_Icc_self hs_ab)).hasDerivAt (Icc_mem_nhds hs_ab.1 hs_ab.2)
    rw [hint, hy_init i hi]; abel
  let Y : ℕ → ℝ → ℝ → ℝ × ℝ := Nat.rec
    (fun i _ ↦ if i ∈ Ico (0 : ℝ) 1 then (S_a i, I_a i) else (0, 0))
    (fun _ prev i t ↦ if i ∈ Ico (0 : ℝ) 1 then
      (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (prev i s) else (0, 0))
  have hY_cont : ∀ (n : ℕ) (i : ℝ), ContinuousOn (fun t ↦ Y n i t) (Icc a b) := by
    intro n
    induction n with
    | zero => intro _; exact continuousOn_const
    | succ n ih =>
      intro i
      by_cases hi : i ∈ Ico (0 : ℝ) 1
      · have hint_on :
            IntegrableOn (fun s ↦ indSatVec P prof k m i s (Y n i s)) (uIcc a b) volume := by
          rw [uIcc_of_le (le_of_lt hab)]
          exact (continuousOn_indSatVec_curve P prof k hm_cont i (ih i)).integrableOn_Icc
        have hprim :
            ContinuousOn (fun t ↦ ∫ s in a..t, indSatVec P prof k m i s (Y n i s)) (Icc a b) := by
          rw [← uIcc_of_le (le_of_lt hab)]
          exact intervalIntegral.continuousOn_primitive_interval hint_on
        refine ((continuousOn_const (c := (S_a i, I_a i))).add hprim).congr fun t _ ↦ ?_
        change (if i ∈ Ico (0 : ℝ) 1 then
          (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (Y n i s) else (0, 0)) = _
        split_ifs; rfl
      · refine (continuousOn_const (c := (0, 0))).congr fun t _ ↦ ?_
        change (if i ∈ Ico (0 : ℝ) 1 then
          (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (Y n i s) else (0, 0)) = _
        split_ifs; rfl
  have hY_meas : ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b → Measurable (fun i ↦ Y n i t) := by
    intro n
    induction n with
    | zero =>
      intro _ _
      convert (hSa_meas.prodMk hIa_meas).indicator
        (measurableSet_Ico (a := (0 : ℝ)) (b := 1)) using 1
      funext i; simp only [Set.indicator]; rfl
    | succ n ih =>
      intro t ht
      have hint_meas : Measurable (fun i ↦ ∫ s in a..t, indSatVec P prof k m i s (Y n i s)) :=
        measurable_intervalIntegral_prod_of_continuousOn ht.1
          (fun s hs ↦ measurable_indSatVec_slice P prof k (m s)
            (ih s (Icc_subset_Icc le_rfl ht.2 hs)))
          (fun i ↦ continuousOn_indSatVec_curve P prof k
            (hm_cont.mono (Icc_subset_Icc le_rfl ht.2)) i
            ((hY_cont n i).mono (Icc_subset_Icc le_rfl ht.2)))
      convert ((hSa_meas.prodMk hIa_meas).add hint_meas).indicator
        (measurableSet_Ico (a := (0 : ℝ)) (b := 1)) using 1
      funext i; simp only [Set.indicator, Pi.add_apply]; rfl
  let B₀ : ℝ := 2 + 2 * satBound P * (b - a) + 1
  let K_ind : ℝ := (indLipschitzConst P : ℝ)
  have hY_err : ∀ (n : ℕ) (i : ℝ), i ∈ Ico (0 : ℝ) 1 → ∀ t ∈ Icc a b,
      ‖Y n i t - y i t‖ ≤ B₀ * (K_ind * (t - a)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro i hi t ht
      have hY0 : Y 0 i t = (S_a i, I_a i) := by
        change (if i ∈ Ico (0 : ℝ) 1 then (S_a i, I_a i) else (0, 0)) = (S_a i, I_a i)
        split_ifs; rfl
      rw [hY0]
      have hb0 := hinit_bounds i hi
      have hinit_norm : ‖(S_a i, I_a i)‖ ≤ 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hb0.1, abs_of_nonneg hb0.2.1]
        exact max_le (by linarith) (by linarith)
      have hyb := hy_bound i hi t ht
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      calc
        ‖(S_a i, I_a i) - y i t‖ ≤ ‖(S_a i, I_a i)‖ + ‖y i t‖ := norm_sub_le _ _
        _ ≤ B₀ := by dsimp only [B₀]; linarith
    | succ n ih =>
      intro i hi t ht
      have hYn1 : Y (n + 1) i t =
          (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (Y n i s) := by
        change (if i ∈ Ico (0 : ℝ) 1 then
          (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (Y n i s) else (0, 0)) =
          (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s (Y n i s)
        split_ifs; rfl
      rw [hYn1, hy_picard i hi t ht, add_sub_add_left_eq_sub]
      have hcont_Y := continuousOn_indSatVec_curve P prof k
        (hm_cont.mono (Icc_subset_Icc le_rfl ht.2)) i
        ((hY_cont n i).mono (Icc_subset_Icc le_rfl ht.2))
      have hcont_y := continuousOn_indSatVec_curve P prof k
        (hm_cont.mono (Icc_subset_Icc le_rfl ht.2)) i
        ((HasDerivWithinAt.continuousOn fun s hs ↦ hy_deriv i hi s hs).mono
          (Icc_subset_Icc le_rfl ht.2))
      rw [← intervalIntegral.integral_sub
        (hcont_Y.intervalIntegrable_of_Icc ht.1) (hcont_y.intervalIntegrable_of_Icc ht.1)]
      have hrhs_cont : ContinuousOn
          (fun s ↦ K_ind * (B₀ * (K_ind * (s - a)) ^ n / (n.factorial : ℝ))) (Icc a t) := by
        fun_prop
      have h_poly_int :
          ∫ s in a..t, K_ind * (B₀ * (K_ind * (s - a)) ^ n / (n.factorial : ℝ)) =
            B₀ * (K_ind * (t - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hprim_cont : ContinuousOn
            (fun τ ↦ B₀ * (K_ind * (τ - a)) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Icc a t) := by
          fun_prop
        have hderiv_poly : ∀ s ∈ Ioo a t,
            HasDerivAt (fun τ ↦ B₀ * (K_ind * (τ - a)) ^ (n + 1) / ((n + 1).factorial : ℝ))
              (K_ind * (B₀ * (K_ind * (s - a)) ^ n / (n.factorial : ℝ))) s := by
          intro s _
          have hlin : HasDerivAt (fun τ ↦ K_ind * (τ - a)) K_ind s := by
            simpa using ((hasDerivAt_id s).sub_const a).const_mul K_ind
          have hmul := ((hlin.pow (n + 1)).const_mul B₀).div_const ((n + 1).factorial : ℝ)
          convert hmul using 1
          rw [Nat.factorial_succ]; push_cast
          have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hfact_ne, hn1_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hprim_cont hderiv_poly
          (hrhs_cont.intervalIntegrable_of_Icc ht.1)]
        simp [Nat.factorial_succ]
      calc
        ‖∫ s in a..t, (indSatVec P prof k m i s (Y n i s) - indSatVec P prof k m i s (y i s))‖
          ≤ ∫ s in a..t, ‖indSatVec P prof k m i s (Y n i s) - indSatVec P prof k m i s (y i s)‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in a..t, K_ind * (B₀ * (K_ind * (s - a)) ^ n / (n.factorial : ℝ)) := by
              refine intervalIntegral.integral_mono_on ht.1
                ((hcont_Y.sub hcont_y).norm.intervalIntegrable_of_Icc ht.1)
                (hrhs_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
              have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
              have hmb := hm_bounds s hs_ab
              have habs : |m s| ≤ P.u_M := abs_le.mpr ⟨by linarith [P.hum, P.hu_lt, hmb.1], hmb.2⟩
              have hlip := (lipschitzWith_indSatVec P prof k hi habs).dist_le_mul (Y n i s) (y i s)
              rw [dist_eq_norm] at hlip
              exact le_trans hlip
                (mul_le_mul_of_nonneg_left (ih i hi s hs_ab) (indLipschitzConst P).2)
        _ = B₀ * (K_ind * (t - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := h_poly_int
  have hy_meas : ∀ t ∈ Icc a b, Measurable (fun i ↦ y i t) := by
    intro t ht
    refine measurable_of_tendsto_metrizable (fun n ↦ hY_meas n t ht)
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    by_cases hi : i ∈ Ico (0 : ℝ) 1
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hY_err n i hi t ht) ?_
      simpa [mul_div_assoc] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (K_ind * (t - a))).const_mul B₀
    · have hY_zero : ∀ n : ℕ, Y n i t = (0, 0) := fun n ↦ by
        cases n
        · change (if i ∈ Ico (0 : ℝ) 1 then (S_a i, I_a i) else (0, 0)) = (0, 0)
          split_ifs; rfl
        · change (if i ∈ Ico (0 : ℝ) 1 then
            (S_a i, I_a i) + ∫ s in a..t, indSatVec P prof k m i s _ else (0, 0)) = (0, 0)
          split_ifs; rfl
      have hy_zero : y i t = (0, 0) := by dsimp only [y]; split_ifs; rfl
      simp [hY_zero, hy_zero]
  exact ⟨y, hy_init, hy_deriv, hy_meas, hy_bound⟩

private lemma indTraj_ae_eq_banach (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {a b : ℝ} (hab : a < b)
    (x : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure)
    (hx_deriv : ∀ t ∈ Icc a b, HasDerivAt x (satStepField P prof k (x t)) t)
    {y : ℝ → ℝ → ℝ × ℝ}
    (hy_init_ae : (fun i ↦ y i a) =ᵐ[unitAgentMeasure] x a)
    (hy_deriv : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      HasDerivWithinAt (y i)
        (indSatVec P prof k (stepMeanInfected P prof k x) i t (y i t)) (Icc a b) t)
    (hy_meas : ∀ t ∈ Icc a b, Measurable (fun i ↦ y i t))
    {C_y : ℝ} (hy_bound : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, ‖y i t‖ ≤ C_y) :
    ∀ t ∈ Icc a b, (fun i ↦ y i t) =ᵐ[unitAgentMeasure] x t := by
  let m := stepMeanInfected P prof k x
  have hy_memLp : ∀ t ∈ Icc a b, MemLp (fun i ↦ y i t) 1 unitAgentMeasure := by
    intro t ht
    refine MemLp.of_bound (hy_meas t ht).aestronglyMeasurable (max C_y 0) ?_
    filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
    exact le_trans (hy_bound i hi t ht) (le_max_left _ _)
  let z : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure := fun t ↦
    if ht : t ∈ Icc a b then (hy_memLp t ht).toLp (fun i ↦ y i t) else 0
  have hz_mem : ∀ t ∈ Icc a b, (z t : ℝ → ℝ × ℝ) =ᵐ[unitAgentMeasure] (fun i ↦ y i t) := by
    intro t ht
    have hzt : z t = (hy_memLp t ht).toLp (fun i ↦ y i t) := by
      dsimp only [z]; split_ifs; rfl
    rw [hzt]
    exact MemLp.coeFn_toLp (hy_memLp t ht)
  have hmem_frozen : ∀ (t : ℝ) (u : Lp (ℝ × ℝ) 1 unitAgentMeasure),
      MemLp (fun i ↦ indSatVec P prof k m i t (u i)) 1 unitAgentMeasure := by
    intro t u
    refine MemLp.of_bound ?_ (2 * satBound P)
      (Filter.Eventually.of_forall fun i ↦ norm_indSatVec_le P prof k m i t (u i))
    have hact : AEStronglyMeasurable (fun i ↦ prof.act i k) unitAgentMeasure :=
      ((measurable_pi_apply k).comp prof.measurable_act).aestronglyMeasurable
    have hsat : Continuous (satB (satBound P)) :=
      (lipschitzWith_satB (satBound P)).continuous
    have hcl : AEStronglyMeasurable (fun i ↦ clampUnit (u i).1) unitAgentMeasure :=
      lipschitzWith_clampUnit.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u).fst
    exact (hsat.comp_aestronglyMeasurable
        (((aestronglyMeasurable_const.mul hact).mul hcl).mul aestronglyMeasurable_const)).prodMk
      (hsat.comp_aestronglyMeasurable
        ((((aestronglyMeasurable_const.mul hact).mul hcl).mul aestronglyMeasurable_const).sub
          (P.measurable_αAgent.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).snd)))
  let v : ℝ → Lp (ℝ × ℝ) 1 unitAgentMeasure → Lp (ℝ × ℝ) 1 unitAgentMeasure :=
    fun t u ↦ (hmem_frozen t u).toLp (fun i ↦ indSatVec P prof k m i t (u i))
  have hv_z_eq : ∀ t ∈ Icc a b,
      (v t (z t) : ℝ → ℝ × ℝ) =ᵐ[unitAgentMeasure] (fun i ↦ indSatVec P prof k m i t (y i t)) := by
    intro t ht
    filter_upwards [MemLp.coeFn_toLp (hmem_frozen t (z t)), hz_mem t ht] with i h1 h2
    exact h1.trans (congrArg (indSatVec P prof k m i t) h2)
  have hv_x_eq : ∀ t ∈ Icc a b, v t (x t) = satStepField P prof k (x t) := by
    intro t _
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hmem_frozen t (x t)),
      satStepField_ae_eq P prof k (x t)] with i h1 h2
    rw [h1, h2, satStepFun_def]
    simp only [indSatVec, m, stepMeanInfected, unitAgentMeasure_def]
  have hv_lip : ∀ t ∈ Icc a b, LipschitzWith (indLipschitzConst P) (v t) := by
    intro t _
    have hmb := stepMeanInfected_bounds P prof k x t
    have hm_abs : |m t| ≤ P.u_M := abs_le.mpr ⟨by linarith [P.hum, P.hu_lt, hmb.1], hmb.2⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u₁ u₂
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    calc
      ∫ i, ‖(v t u₁ - v t u₂) i‖ ∂unitAgentMeasure
        = ∫ i, ‖indSatVec P prof k m i t (u₁ i) - indSatVec P prof k m i t (u₂ i)‖
            ∂unitAgentMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (v t u₁) (v t u₂),
            MemLp.coeFn_toLp (hmem_frozen t u₁),
            MemLp.coeFn_toLp (hmem_frozen t u₂)] with i h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
      _ ≤ ∫ i, (indLipschitzConst P : ℝ) * ‖(u₁ - u₂) i‖ ∂unitAgentMeasure := by
          refine integral_mono_ae
            (((hmem_frozen t u₁).integrable le_rfl).sub ((hmem_frozen t u₂).integrable le_rfl)).norm
            (((Lp.memLp (u₁ - u₂)).integrable le_rfl).norm.const_mul _) ?_
          filter_upwards [ae_mem_Ico_unitAgentMeasure, Lp.coeFn_sub u₁ u₂] with i hi hsub
          have hd := (lipschitzWith_indSatVec P prof k hi hm_abs).dist_le_mul (u₁ i) (u₂ i)
          rwa [dist_eq_norm, dist_eq_norm, ← Pi.sub_apply, ← hsub] at hd
      _ = (indLipschitzConst P : ℝ) * dist u₁ u₂ := by
          rw [integral_const_mul, dist_eq_norm, L1.norm_eq_integral_norm]
  have hz_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt z (v t (z t)) (Icc a b) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto
        (fun t' : ℝ ↦ ∫ i, ‖(t' - t)⁻¹ • (y i t' - y i t) -
          indSatVec P prof k m i t (y i t)‖ ∂unitAgentMeasure)
        (𝓝[Icc a b \ {t}] t) (nhds (∫ _ : ℝ, (0 : ℝ) ∂unitAgentMeasure)) := by
      refine tendsto_integral_filter_of_norm_le_const ?_ ⟨4 * satBound P, ?_⟩ ?_
      · rw [Filter.eventually_iff_exists_mem]
        refine ⟨Icc a b \ {t}, self_mem_nhdsWithin, fun t' ht' ↦ ?_⟩
        exact ((((hy_meas t' ht'.1).sub (hy_meas t ht)).const_smul (t' - t)⁻¹).sub
          (measurable_indSatVec_slice P prof k (m t) (hy_meas t ht))).norm.aestronglyMeasurable
      · rw [Filter.eventually_iff_exists_mem]
        refine ⟨Icc a b \ {t}, self_mem_nhdsWithin, fun t' ht' ↦ ?_⟩
        filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hne : t' - t ≠ 0 := sub_ne_zero.mpr ht'.2
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := y i) (f' := fun s ↦ indSatVec P prof k m i s (y i s))
          (s := Icc a b) (C := 2 * satBound P)
          (hy_deriv i hi) (fun s _ ↦ norm_indSatVec_le P prof k m i s (y i s))
          (convex_Icc a b) ht ht'.1
        have hslope_le : ‖(t' - t)⁻¹ • (y i t' - y i t)‖ ≤ 2 * satBound P := by
          rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hne)]
          linarith
        have hg_le : ‖indSatVec P prof k m i t (y i t)‖ ≤ 2 * satBound P :=
          norm_indSatVec_le P prof k m i t (y i t)
        exact (norm_sub_le _ _).trans (by linarith)
      · filter_upwards [ae_mem_Ico_unitAgentMeasure] with i hi
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hy_deriv i hi t ht)
        change Tendsto (fun t' ↦ slope (y i) t t') (𝓝[Icc a b \ {t}] t)
          (nhds (indSatVec P prof k m i t (y i t))) at hslope
        rw [tendsto_iff_norm_sub_tendsto_zero] at hslope
        simpa [slope_def_module, m] using hslope
    simp only [integral_zero] at hlim
    refine hlim.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Icc a b \ {t}, self_mem_nhdsWithin, fun t' ht' ↦ ?_⟩
    dsimp only
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (slope z t t') (v t (z t)),
      Lp.coeFn_smul (t' - t)⁻¹ (z t' - z t),
      Lp.coeFn_sub (z t') (z t),
      hz_mem t' ht'.1, hz_mem t ht, hv_z_eq t ht] with i h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, slope_def_module, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
  have hz_a : z a = x a := by
    have ha_cc : a ∈ Icc a b := ⟨le_rfl, le_of_lt hab⟩
    have hza : z a = (hy_memLp a ha_cc).toLp (fun i ↦ y i a) := by
      dsimp only [z]; split_ifs; rfl
    rw [hza]
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hy_memLp a ha_cc), hy_init_ae] with i h1 h2
    rw [h1, h2]
  have hx_v : ∀ t ∈ Icc a b, HasDerivAt x (v t (x t)) t := fun t ht ↦ by
    have hd := hx_deriv t ht; rwa [← hv_x_eq t ht] at hd
  have heqOn : EqOn z x (Icc a b) := by
    refine ODE_solution_unique_of_mem_Icc_right
      (s := fun _ ↦ Set.univ)
      (fun t ht ↦ (hv_lip t (Ico_subset_Icc_self ht)).lipschitzOnWith)
      (HasDerivWithinAt.continuousOn hz_deriv) (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _)
      (HasDerivAt.continuousOn hx_v)
      (fun t ht ↦ (hx_v t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) hz_a
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact (hz_deriv a ⟨le_rfl, le_of_lt hab⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    · exact ((hz_deriv t (Ico_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds hlt ht.2)).hasDerivWithinAt
  intro t ht
  have hzt_eq : z t = x t := heqOn ht
  filter_upwards [hz_mem t ht] with i hi
  rw [← hi, hzt_eq]

private lemma exists_step_dynamics (P : GameParams) (prof : AdmissibleProfile P)
    (k : Fin P.N) {S_a I_a : ℝ → ℝ}
    (hSa_meas : Measurable S_a) (hIa_meas : Measurable I_a)
    (hinit_bounds : ∀ i ∈ Ico (0 : ℝ) 1, 0 ≤ S_a i ∧ 0 ≤ I_a i ∧ S_a i + I_a i ≤ 1) :
    ∃ S_step I_step : ℝ → ℝ → ℝ,
      (∀ i ∈ Ico (0 : ℝ) 1,
        S_step i (P.t k.castSucc) = S_a i ∧ I_step i (P.t k.castSucc) = I_a i) ∧
      (∀ i ∈ Ico (0 : ℝ) 1,
        ContinuousOn (S_step i) (Icc (P.t k.castSucc) (P.t k.succ)) ∧
        ContinuousOn (I_step i) (Icc (P.t k.castSucc) (P.t k.succ))) ∧
      (∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ),
        Measurable (fun i ↦ S_step i τ) ∧ Measurable (fun i ↦ I_step i τ)) ∧
      (∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ),
        0 ≤ S_step i τ ∧ 0 ≤ I_step i τ ∧ S_step i τ + I_step i τ ≤ 1) ∧
      (∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
        HasDerivAt (S_step i)
          (-P.r * prof.act i k * stepPublicDensity P prof I_step k τ * S_step i τ) τ ∧
        HasDerivAt (I_step i)
          (P.r * prof.act i k * stepPublicDensity P prof I_step k τ * S_step i τ -
            P.αAgent i * I_step i τ) τ) := by
  let a := P.t k.castSucc
  let b := P.t k.succ
  have hab : a < b := P.ht_strictMono Fin.castSucc_lt_succ
  have hx0_mem := memLp_initialPair hSa_meas hIa_meas hinit_bounds
  obtain ⟨x, hx_init, hx_deriv⟩ := exists_banach_step_ode P prof k hab (hx0_mem.toLp _)
  let m := stepMeanInfected P prof k x
  have hm_cont : ContinuousOn m (Icc a b) :=
    continuousOn_stepMeanInfected P prof k (HasDerivAt.continuousOn hx_deriv)
  have hm_bounds : ∀ t ∈ Icc a b, 0 ≤ m t ∧ m t ≤ P.u_M :=
    fun t _ ↦ stepMeanInfected_bounds P prof k x t
  obtain ⟨y, hy_init, hy_deriv, hy_meas, hy_bound⟩ :=
    exists_indTraj_step P prof k hab hm_cont hm_bounds hSa_meas hIa_meas hinit_bounds
  have hy_init_ae : (fun i ↦ y i a) =ᵐ[unitAgentMeasure] x a := by
    rw [hx_init]
    filter_upwards [ae_mem_Ico_unitAgentMeasure, MemLp.coeFn_toLp hx0_mem] with i hi hlp
    rw [hy_init i hi, hlp]
  have hy_eq_x := indTraj_ae_eq_banach P prof k hab x hx_deriv hy_init_ae hy_deriv hy_meas hy_bound
  let S_step : ℝ → ℝ → ℝ := fun i t ↦ (y i t).1
  let I_step : ℝ → ℝ → ℝ := fun i t ↦ (y i t).2
  have hS_cont : ∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (S_step i) (Icc a b) := fun i hi ↦
    continuous_fst.comp_continuousOn (HasDerivWithinAt.continuousOn fun t ht ↦ hy_deriv i hi t ht)
  have hI_cont : ∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (I_step i) (Icc a b) := fun i hi ↦
    continuous_snd.comp_continuousOn (HasDerivWithinAt.continuousOn fun t ht ↦ hy_deriv i hi t ht)
  have hS_deriv_sat : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo a b,
      HasDerivAt (S_step i)
        (satB (satBound P) (-P.r * prof.act i k * clampUnit (S_step i t) * m t)) t := by
    intro i hi t ht
    exact ((hy_deriv i hi t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).fst
  have hI_deriv_sat : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo a b,
      HasDerivAt (I_step i)
        (satB (satBound P) (P.r * prof.act i k * clampUnit (S_step i t) * m t -
          P.αAgent i * I_step i t)) t := by
    intro i hi t ht
    exact ((hy_deriv i hi t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).snd
  have hS_nonneg : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, 0 ≤ S_step i t := by
    intro i hi
    refine nonneg_of_deriv_nonneg_where_neg
      (by dsimp only [S_step]; rw [hy_init i hi]; exact (hinit_bounds i hi).1)
      (hS_cont i hi) (hS_deriv_sat i hi) fun t _ hneg ↦ ?_
    have hcl : clampUnit (S_step i t) = 0 := by
      rw [clampUnit_def]; exact max_eq_right (min_le_of_left_le (le_of_lt hneg))
    simp [hcl, satB_def, le_of_lt (satBound_pos P)]
  have hI_nonneg : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, 0 ≤ I_step i t := by
    intro i hi
    refine nonneg_of_deriv_nonneg_where_neg
      (by dsimp only [I_step]; rw [hy_init i hi]; exact (hinit_bounds i hi).2.1)
      (hI_cont i hi) (hI_deriv_sat i hi) fun t ht hneg ↦ ?_
    have hB0 : 0 ≤ satBound P := le_of_lt (satBound_pos P)
    rw [← satB_eq_self_of_abs_le (by simpa using hB0 : |(0 : ℝ)| ≤ satBound P)]
    refine satB_monotone (satBound P) ?_
    have h1 : 0 ≤ P.r * prof.act i k * clampUnit (S_step i t) * m t :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt P.hr)
        (le_trans (le_of_lt P.hum) (prof.mem_actionSpace i hi k).1)) (clampUnit_nonneg _))
        (hm_bounds t (Ioo_subset_Icc_self ht)).1
    have h2 : P.αAgent i * I_step i t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (P.hα_pos _)) (le_of_lt hneg)
    linarith
  have hSI_le_one : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, S_step i t + I_step i t ≤ 1 := by
    intro i hi t ht
    have hrem : 0 ≤ 1 - (S_step i t + I_step i t) := by
      refine nonneg_of_deriv_nonneg_where_neg ?_
        (continuousOn_const.sub ((hS_cont i hi).add (hI_cont i hi)))
        (fun s hs ↦ ((hS_deriv_sat i hi s hs).add (hI_deriv_sat i hi s hs)).const_sub 1)
        (fun s hs _ ↦ ?_) t ht
      · simp only [Pi.sub_apply, Pi.add_apply]
        dsimp only [S_step, I_step]
        rw [hy_init i hi]
        linarith [(hinit_bounds i hi).2.2]
      · have hB0 : 0 ≤ satBound P := le_of_lt (satBound_pos P)
        have hI_nn : 0 ≤ P.αAgent i * I_step i s :=
          mul_nonneg (le_of_lt (P.hα_pos _)) (hI_nonneg i hi s (Ioo_subset_Icc_self hs))
        have hsum_np := satB_add_sub_nonpos hB0
          (P.r * prof.act i k * clampUnit (S_step i s) * m s) (P.αAgent i * I_step i s) hI_nn
        have hneg_eq : -P.r * prof.act i k * clampUnit (S_step i s) * m s =
            -(P.r * prof.act i k * clampUnit (S_step i s) * m s) := by ring
        change 0 ≤ -(satB (satBound P) (-P.r * prof.act i k * clampUnit (S_step i s) * m s) +
          satB (satBound P)
            (P.r * prof.act i k * clampUnit (S_step i s) * m s - P.αAgent i * I_step i s))
        rw [hneg_eq]
        linarith
    linarith
  have hm_eq_step : ∀ t ∈ Icc a b, m t = stepPublicDensity P prof I_step k t := by
    intro t ht
    rw [stepPublicDensity_def, ← unitAgentMeasure_def]
    change ∫ i, clampUnit (x t i).2 * prof.act i k ∂unitAgentMeasure =
      ∫ i, I_step i t * prof.act i k ∂unitAgentMeasure
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ico_unitAgentMeasure, hy_eq_x t ht] with i hi heq
    have h1 : clampUnit (x t i).2 * prof.act i k = clampUnit (y i t).2 * prof.act i k :=
      congrArg (fun p : ℝ × ℝ ↦ clampUnit p.2 * prof.act i k) heq.symm
    rw [h1]
    have hI0 := hI_nonneg i hi t ht
    have hI1 : I_step i t ≤ 1 := by linarith [hS_nonneg i hi t ht, hSI_le_one i hi t ht]
    change clampUnit (I_step i t) * prof.act i k = I_step i t * prof.act i k
    rw [clampUnit_eq_self hI0 hI1]
  refine ⟨S_step, I_step,
    fun i hi ↦ ⟨by dsimp only [S_step]; rw [hy_init i hi],
      by dsimp only [I_step]; rw [hy_init i hi]⟩,
    fun i hi ↦ ⟨hS_cont i hi, hI_cont i hi⟩,
    fun τ hτ ↦ ⟨measurable_fst.comp (hy_meas τ hτ), measurable_snd.comp (hy_meas τ hτ)⟩,
    fun i hi τ hτ ↦ ⟨hS_nonneg i hi τ hτ, hI_nonneg i hi τ hτ, hSI_le_one i hi τ hτ⟩,
    fun i hi τ hτ ↦ ?_⟩
  have hτ_cc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  have hS0 := hS_nonneg i hi τ hτ_cc
  have hI0 := hI_nonneg i hi τ hτ_cc
  have hSI1 := hSI_le_one i hi τ hτ_cc
  have hS1 : S_step i τ ≤ 1 := by linarith
  have hI1 : I_step i τ ≤ 1 := by linarith
  have hub := prof.mem_actionSpace i hi k
  have hu0 : 0 ≤ prof.act i k := le_trans (le_of_lt P.hum) hub.1
  have hmb := hm_bounds τ hτ_cc
  have hprod_nn : 0 ≤ P.r * prof.act i k * S_step i τ * m τ :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt P.hr) hu0) hS0) hmb.1
  have hprod_bound : P.r * prof.act i k * S_step i τ * m τ ≤ satBound P := by
    have h1 : P.r * prof.act i k * S_step i τ * m τ ≤ P.r * P.u_M ^ 2 := by
      calc
        P.r * prof.act i k * S_step i τ * m τ ≤ P.r * P.u_M * 1 * P.u_M :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hub.2 (le_of_lt P.hr)) hS1 hS0
              (mul_nonneg (le_of_lt P.hr) (le_trans hu0 hub.2)))
            hmb.2 hmb.1 (mul_nonneg (mul_nonneg (le_of_lt P.hr) (le_trans hu0 hub.2)) zero_le_one)
        _ = P.r * P.u_M ^ 2 := by ring
    exact le_trans h1 (r_mul_u_M_sq_le_satBound P)
  have hαI_nn : 0 ≤ P.αAgent i * I_step i τ := mul_nonneg (le_of_lt (P.hα_pos _)) hI0
  have hαI_bound : P.αAgent i * I_step i τ ≤ satBound P :=
    (mul_le_mul_of_nonneg_left hI1 (le_of_lt (P.hα_pos _))).trans
      ((mul_one _).trans_le (α_le_satBound P (P.typeOf i)))
  have h1_eq : satB (satBound P) (-P.r * prof.act i k * clampUnit (S_step i τ) * m τ) =
      -P.r * prof.act i k * stepPublicDensity P prof I_step k τ * S_step i τ := by
    rw [clampUnit_eq_self hS0 hS1,
      satB_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩), hm_eq_step τ hτ_cc]
    ring
  have h2_eq : satB (satBound P)
      (P.r * prof.act i k * clampUnit (S_step i τ) * m τ - P.αAgent i * I_step i τ) =
      P.r * prof.act i k * stepPublicDensity P prof I_step k τ * S_step i τ -
        P.αAgent i * I_step i τ := by
    rw [clampUnit_eq_self hS0 hS1,
      satB_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩), hm_eq_step τ hτ_cc]
    ring
  exact ⟨by have hd := hS_deriv_sat i hi τ hτ; rwa [h1_eq] at hd,
    by have hd := hI_deriv_sat i hi τ hτ; rwa [h2_eq] at hd⟩

public section

/-- Global existence of a solution $(S^i(t), I^i(t))$ to the individual infection dynamics
`\eqref{individual_dynamics}` on $[0, 1) \times [0, T]$ under standing Assumptions 1–3
(Section 2, `\label{Sec_Model}`, line 218; Appendix A.1, `\label{ProofExistenceDE}`,
lines 587–610). -/
theorem exists_isIndividualDynamicsSol (P : GameParams) (prof : AdmissibleProfile P) :
    ∃ S I : ℝ → ℝ → ℝ, IsIndividualDynamicsSol P prof S I := by
  have h_grid : ∀ (n : ℕ) (hn : n ≤ P.N),
      ∃ S I : ℝ → ℝ → ℝ,
        (∀ i ∈ Ico (0 : ℝ) 1, S i 0 = P.S0Agent i ∧ I i 0 = P.I0Agent i) ∧
        (∀ i ∈ Ico (0 : ℝ) 1,
          ContinuousOn (S i) (Icc 0 (P.t ⟨n, Nat.lt_succ_of_le hn⟩)) ∧
          ContinuousOn (I i) (Icc 0 (P.t ⟨n, Nat.lt_succ_of_le hn⟩))) ∧
        (∀ τ ∈ Icc 0 (P.t ⟨n, Nat.lt_succ_of_le hn⟩),
          Measurable (fun i ↦ S i τ) ∧ Measurable (fun i ↦ I i τ)) ∧
        (∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc 0 (P.t ⟨n, Nat.lt_succ_of_le hn⟩),
          0 ≤ S i τ ∧ 0 ≤ I i τ ∧ S i τ + I i τ ≤ 1) ∧
        (∀ (k : Fin P.N) (_ : k.1 < n) (i : ℝ), i ∈ Ico (0 : ℝ) 1 →
          ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
            HasDerivAt (S i) (-P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ) τ ∧
            HasDerivAt (I i) (P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ -
              P.αAgent i * I i τ) τ) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨fun i _ ↦ P.S0Agent i, fun i _ ↦ P.I0Agent i,
        fun _ _ ↦ ⟨rfl, rfl⟩,
        fun _ _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
        fun _ _ ↦ ⟨P.measurable_S0Agent, P.measurable_I0Agent⟩,
        fun i _ _ _ ↦ ⟨le_of_lt (P.hS0_pos _), P.hI0_nonneg _, P.hSI0_le _⟩,
        fun _ hk ↦ by omega⟩
    | succ n ih =>
      intro hn
      have hn' : n ≤ P.N := Nat.le_of_succ_le hn
      obtain ⟨S_prev, I_prev, hinit_p, hcont_p, hmeas_p, hbounds_p, hderiv_p⟩ := ih hn'
      let k : Fin P.N := ⟨n, hn⟩
      let a := P.t k.castSucc
      let b := P.t k.succ
      have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
      have hab : a ≤ b := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
      have ha_mem : a ∈ Icc 0 (P.t ⟨n, Nat.lt_succ_of_le hn'⟩) := ⟨ha0, le_rfl⟩
      obtain ⟨S_step, I_step, hinit_s, hcont_s, hmeas_s, hbounds_s, hderiv_s⟩ :=
        exists_step_dynamics P prof k (hmeas_p a ha_mem).1 (hmeas_p a ha_mem).2
          (fun i hi ↦ hbounds_p i hi a ha_mem)
      let S : ℝ → ℝ → ℝ := fun i τ ↦ if τ ≤ a then S_prev i τ else S_step i τ
      let I : ℝ → ℝ → ℝ := fun i τ ↦ if τ ≤ a then I_prev i τ else I_step i τ
      have hS_le : ∀ i τ, τ ≤ a → S i τ = S_prev i τ :=
        fun i τ h ↦ ite_eq_left_iff.mpr fun h' ↦ absurd h h'
      have hI_le : ∀ i τ, τ ≤ a → I i τ = I_prev i τ :=
        fun i τ h ↦ ite_eq_left_iff.mpr fun h' ↦ absurd h h'
      have hS_gt : ∀ i τ, a < τ → S i τ = S_step i τ :=
        fun i τ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)
      have hI_gt : ∀ i τ, a < τ → I i τ = I_step i τ :=
        fun i τ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)
      have hS_on_step : ∀ i ∈ Ico (0 : ℝ) 1, EqOn (S i) (S_step i) (Icc a b) := fun i hi τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · exact (hS_le i a le_rfl).trans (hinit_s i hi).1.symm
        · exact hS_gt i τ hlt
      have hI_on_step : ∀ i ∈ Ico (0 : ℝ) 1, EqOn (I i) (I_step i) (Icc a b) := fun i hi τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · exact (hI_le i a le_rfl).trans (hinit_s i hi).2.symm
        · exact hI_gt i τ hlt
      have h_union : Icc (0 : ℝ) (P.t ⟨n + 1, Nat.lt_succ_of_le hn⟩) = Icc 0 a ∪ Icc a b :=
        (Icc_union_Icc_eq_Icc ha0 hab).symm
      refine ⟨S, I, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; rw [hS_le i 0 ha0, hI_le i 0 ha0]; exact hinit_p i hi
      · intro i hi; rw [h_union]
        exact ⟨((hcont_p i hi).1.congr fun τ hτ ↦ hS_le i τ hτ.2).union_of_isClosed
            ((hcont_s i hi).1.congr (hS_on_step i hi)) isClosed_Icc isClosed_Icc,
          ((hcont_p i hi).2.congr fun τ hτ ↦ hI_le i τ hτ.2).union_of_isClosed
            ((hcont_s i hi).2.congr (hI_on_step i hi)) isClosed_Icc isClosed_Icc⟩
      · intro τ hτ
        by_cases hle : τ ≤ a
        · rw [show (fun i ↦ S i τ) = (fun i ↦ S_prev i τ) from funext fun i ↦ hS_le i τ hle,
            show (fun i ↦ I i τ) = (fun i ↦ I_prev i τ) from funext fun i ↦ hI_le i τ hle]
          exact hmeas_p τ ⟨hτ.1, hle⟩
        · have hgt : a < τ := lt_of_not_ge hle
          rw [show (fun i ↦ S i τ) = (fun i ↦ S_step i τ) from funext fun i ↦ hS_gt i τ hgt,
            show (fun i ↦ I i τ) = (fun i ↦ I_step i τ) from funext fun i ↦ hI_gt i τ hgt]
          exact hmeas_s τ ⟨le_of_lt hgt, hτ.2⟩
      · intro i hi τ hτ
        by_cases hle : τ ≤ a
        · rw [hS_le i τ hle, hI_le i τ hle]; exact hbounds_p i hi τ ⟨hτ.1, hle⟩
        · have hgt : a < τ := lt_of_not_ge hle
          rw [hS_gt i τ hgt, hI_gt i τ hgt]; exact hbounds_s i hi τ ⟨le_of_lt hgt, hτ.2⟩
      · intro k' hk' i hi τ hτ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq_idx
        · have hτ_lt_a : τ < a :=
            lt_of_lt_of_le hτ.2 (P.ht_strictMono.monotone (Nat.succ_le_of_lt hlt))
          have hdens :
              infectedPublicDensity P prof I τ = infectedPublicDensity P prof I_prev τ := by
            rw [infectedPublicDensity_eqOn_Ioo P prof I k' hτ,
              infectedPublicDensity_eqOn_Ioo P prof I_prev k' hτ,
              stepPublicDensity_def, stepPublicDensity_def]
            exact setIntegral_congr_fun measurableSet_Ico fun j _ ↦
              congrArg (· * prof.act j k') (hI_le j τ (le_of_lt hτ_lt_a))
          have hd := hderiv_p k' hlt i hi τ hτ
          rw [hdens, hS_le i τ (le_of_lt hτ_lt_a), hI_le i τ (le_of_lt hτ_lt_a)]
          exact ⟨hd.1.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hτ_lt_a) fun s hs ↦ hS_le i s (le_of_lt hs)),
            hd.2.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hτ_lt_a) fun s hs ↦ hI_le i s (le_of_lt hs))⟩
        · have hk'_eq : k' = k := Fin.ext heq_idx
          subst hk'_eq
          have hdens : infectedPublicDensity P prof I τ = stepPublicDensity P prof I_step k τ := by
            rw [infectedPublicDensity_eqOn_Ioo P prof I k hτ,
              stepPublicDensity_def, stepPublicDensity_def]
            exact setIntegral_congr_fun measurableSet_Ico fun j _ ↦
              congrArg (· * prof.act j k) (hI_gt j τ hτ.1)
          have hd := hderiv_s i hi τ hτ
          rw [hdens, hS_gt i τ hτ.1, hI_gt i τ hτ.1]
          exact ⟨hd.1.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hτ.1) fun s hs ↦ hS_gt i s hs),
            hd.2.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hτ.1) fun s hs ↦ hI_gt i s hs)⟩
  obtain ⟨S, I, hinit, hcont, hmeas, hbounds, hderiv⟩ := h_grid P.N le_rfl
  have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
  rw [htN_eq] at hcont hmeas hbounds
  refine ⟨S, I, ?_⟩
  rw [isIndividualDynamicsSol_iff]
  have hI_unit : ∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) P.T, 0 ≤ I i τ ∧ I i τ ≤ 1 :=
    fun i hi τ hτ ↦
      ⟨(hbounds i hi τ hτ).2.1, by linarith [(hbounds i hi τ hτ).1, (hbounds i hi τ hτ).2.2]⟩
  exact ⟨hinit, hcont, hmeas,
    fun τ hτ ↦ integrableOn_of_unit_bounds (hmeas τ hτ).2 fun i hi ↦ hI_unit i hi τ hτ,
    continuousOn_stepPublicDensity_of_bounds P prof (fun i hi ↦ (hcont i hi).2)
      (fun τ hτ ↦ (hmeas τ hτ).2) hI_unit,
    fun k i hi τ hτ ↦ hderiv k k.isLt i hi τ hτ⟩

end

end Papers.arxiv_2105_12431
