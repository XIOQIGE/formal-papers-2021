module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
public import Papers.arxiv_2111_05680.ValueFunction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Second-Order Necessary Optimality Conditions (`th:nc`)

Formalizes the second-order necessary optimality conditions (`\label{th:nc}`: lower-level LICQ
necessity and upper-level MFCQ necessity via the reduced Schur Hessian) for constrained minimax
problems from Section 2 of Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `secondOrderNecessary_lower_of_isLocalMinimax_hasLowerLICQ`: lower-level second-order necessity
  under `HasLowerLICQ`.
- `upperMultiplierSet_nonempty_compact_convex`,
  `secondOrderNecessary_upper_of_isLocalMinimax_hasUpperMFCQ`: upper-level multiplier compactness,
  convexity, and second-order necessity under `HasLowerJUC` and `HasUpperMFCQ`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. One-Sided Second-Derivative and Taylor Helpers -/

section CalculusHelpers

private lemma isLocalMin_Ici_second_deriv_nonneg {φ : ℝ → ℝ} {t₀ φ'' : ℝ}
    (hmin : IsLocalMinOn φ (Set.Ici t₀) t₀) (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ t₀ = 0) (hd2 : HasDerivAt (deriv φ) φ'' t₀) : 0 ≤ φ'' := by
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (slope (deriv φ) t₀) (𝓝[>] t₀) (𝓝 φ'') :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  have hderiv_neg : ∀ᶠ t in 𝓝[>] t₀, deriv φ t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht_gt
    have hpos : 0 < t - t₀ := sub_pos.2 ht_gt
    rw [slope_def_field, hd0, sub_zero, div_lt_iff₀ hpos] at ht
    linarith [ht, mul_neg_of_neg_of_pos hneg hpos]
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₃, hr₃, hb₃⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hderiv_neg
  let δ : ℝ := min (min r₁ r₂) (r₃ - t₀)
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) (sub_pos.2 hr₃)
  let b : ℝ := t₀ + δ / 2
  have htb : t₀ < b := by dsimp only [b]; linarith
  have hb_in : ∀ t ∈ Icc t₀ b, t ∈ Metric.ball t₀ (min r₁ r₂) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    have hle : t - t₀ ≤ δ / 2 := by dsimp only [b] at ht; linarith [ht.2]
    linarith [min_le_left (min r₁ r₂) (r₃ - t₀)]
  have hcont : ContinuousOn φ (Icc t₀ b) := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t ht) (min_le_right _ _))).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo t₀ b, HasDerivAt φ (deriv φ t) t := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t (Ioo_subset_Icc_self ht)) (min_le_right _ _))).hasDerivAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) htb hcont hderiv_Ioo
  have hcr₃ : c < r₃ := by
    have hδ_le : δ ≤ r₃ - t₀ := min_le_right _ _
    have hcb : c < b := hc.2
    dsimp only [b] at hcb; linarith
  have hc_neg : deriv φ c < 0 := hb₃ ⟨hc.1, hcr₃⟩
  have hmin_b : φ t₀ ≤ φ b :=
    hb₁ (lt_of_lt_of_le (hb_in b ⟨htb.le, le_rfl⟩) (min_le_left _ _)) htb.le
  have hslope_nn : 0 ≤ (φ b - φ t₀) / (b - t₀) :=
    div_nonneg (sub_nonneg.2 hmin_b) (sub_pos.2 htb).le
  linarith

private lemma neg_of_hasDerivAt2_zero_neg {g : ℝ → ℝ} {g' : ℝ → ℝ} {g'' : ℝ}
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (hd2 : HasDerivAt g' g'' 0)
    (hg'' : g'' < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
  have hslope : Tendsto (slope g' 0) (𝓝[>] 0) (𝓝 g'') :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hg'_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g' t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hg''), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hg'0, sub_zero, sub_zero, div_lt_iff₀ ht0] at ht
    linarith [ht, mul_neg_of_neg_of_pos hg'' ht0]
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hd1
  obtain ⟨r₂, hr₂, hb₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hg'_neg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ht0 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := ht0
  have ht_abs : t < min r₁ r₂ := by
    rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos] at ht
  have hcont : ContinuousOn g (Icc 0 t) := fun s hs ↦
    (hb₁ (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (ht_abs.trans_le (min_le_left _ _)))).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦
    hb₁ (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      exact hs.2.trans (ht_abs.trans_le (min_le_left _ _)))
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hcont hderiv
  have hgc_neg : g' c < 0 :=
    hb₂ ⟨hc.1, hc.2.trans (ht_abs.trans_le (min_le_right _ _))⟩
  rw [hg0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope_eq
  rw [← hslope_eq]
  exact mul_neg_of_neg_of_pos hgc_neg ht_pos

end CalculusHelpers

/-! ### 2. Lower-Level Second-Order Necessity (`th:nc`, Part 1) -/

section LowerSecondOrderNecessity

/-- **Second-order necessary condition at the lower level** (`\label{th:nc}` Part 1): at a local
minimax point `(xStar, yStar)` satisfying `HasLowerLICQ` with
`$C^2$` lower-level data, there exists a unique lower KKT multiplier pair `(μ*, λ*)`, and for every
`d ∈ P.lowerCriticalCone xStar yStar`, `∇²_{yy} L(x*, y*, μ*, λ*)(d, d) ≤ 0`. -/
theorem secondOrderNecessary_lower_of_isLocalMinimax_hasLowerLICQ
    {X Y ιH ιG ιh ιg : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {xStar : X} {yStar : Y}
    (hminimax : P.IsLocalMinimax xStar yStar)
    (hf : ContDiffAt ℝ 2 (P.obj xStar) yStar)
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (P.lowerEq i xStar) yStar)
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (P.lowerIneq j xStar) yStar)
    (hlicq : P.HasLowerLICQ xStar yStar) :
    (∃! p : (ιh → ℝ) × (ιg → ℝ), P.HasLowerKKT xStar yStar p.1 p.2) ∧
      ∀ p : (ιh → ℝ) × (ιg → ℝ), P.HasLowerKKT xStar yStar p.1 p.2 →
        ∀ d ∈ P.lowerCriticalCone xStar yStar,
          fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z p.1 p.2) y') yStar d d ≤
            0 := by
  classical
  let LP := P.lowerProgram xStar
  have hy_feas : LP.IsFeasible yStar := (P.lowerProgram_isFeasible_iff xStar yStar).2 hminimax.2.1
  have hmin_LP : IsLocalMinOn LP.obj LP.feasibleSet yStar := by
    rw [P.lowerProgram_feasibleSet]; exact hminimax.isLocalMaxOn.neg
  have hf_d : DifferentiableAt ℝ (P.obj xStar) yStar := hf.differentiableAt two_ne_zero
  have hh_d : ∀ i, DifferentiableAt ℝ (P.lowerEq i xStar) yStar :=
    fun i ↦ (hh i).differentiableAt two_ne_zero
  have hg_d : ∀ j, DifferentiableAt ℝ (P.lowerIneq j xStar) yStar :=
    fun j ↦ (hg j).differentiableAt two_ne_zero
  have hlicq_LP : LP.HasLICQ yStar := (P.hasLowerLICQ_iff_lowerProgram xStar yStar).1 hlicq
  obtain ⟨⟨μStar, lamStar⟩, hkkt_LP, huniq_LP⟩ :=
    LP.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hy_feas hmin_LP hf_d.neg
      (fun i ↦ (hh i).of_le one_le_two) (fun j ↦ ((hg j).neg).of_le one_le_two) hlicq_LP
  have hkkt : P.HasLowerKKT xStar yStar μStar lamStar :=
    (P.hasLowerKKT_iff_lowerProgram hf_d hh_d hg_d).2 hkkt_LP
  refine ⟨⟨(μStar, lamStar), hkkt, fun q hq_kkt ↦
      huniq_LP q ((P.hasLowerKKT_iff_lowerProgram hf_d hh_d hg_d).1 hq_kkt)⟩,
    fun q hq_kkt d hd ↦ ?_⟩
  obtain rfl : q = (μStar, lamStar) :=
    huniq_LP q ((P.hasLowerKKT_iff_lowerProgram hf_d hh_d hg_d).1 hq_kkt)
  let J₀ : Finset ιg := Finset.univ.filter fun j ↦
    P.lowerIneq j xStar yStar = 0 ∧ fderiv ℝ (P.lowerIneq j xStar) yStar d = 0
  have hlam_zero : ∀ j, j ∉ J₀ → lamStar j = 0 := by
    have hf_eq : fderiv ℝ (P.obj xStar) yStar d =
        ∑ j : ιg, lamStar j * fderiv ℝ (P.lowerIneq j xStar) yStar d := by
      have hL := congr_arg (fun L : StrongDual ℝ Y ↦ L d) hkkt.2.2.2
      rw [fderiv_y_lagrangian P xStar yStar μStar lamStar hf_d hh_d hg_d] at hL
      simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, zero_apply] at hL
      have hheq : ∑ i : ιh, μStar i * fderiv ℝ (P.lowerEq i xStar) yStar d = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hd.1 i, mul_zero]
      linarith
    have hnonpos : ∀ j : ιg, lamStar j * fderiv ℝ (P.lowerIneq j xStar) yStar d ≤ 0 := fun j ↦ by
      by_cases hj : j ∈ P.lowerActive xStar yStar
      · exact mul_nonpos_of_nonneg_of_nonpos (hkkt.2.1 j) (hd.2.1 j hj)
      · rw [(mul_eq_zero.1 (hkkt.2.2.1 j)).resolve_right hj, zero_mul]
    have hsum0 : ∑ j : ιg, lamStar j * fderiv ℝ (P.lowerIneq j xStar) yStar d = 0 :=
      le_antisymm (Finset.sum_nonpos fun j _ ↦ hnonpos j) (hf_eq ▸ hd.2.2)
    have hterm0 : ∀ j : ιg, lamStar j * fderiv ℝ (P.lowerIneq j xStar) yStar d = 0 := fun j ↦
      neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (f := fun k ↦
        -(lamStar k * fderiv ℝ (P.lowerIneq k xStar) yStar d))
        (fun k _ ↦ neg_nonneg.2 (hnonpos k))).1 (by simp [hsum0]) j (Finset.mem_univ j))
    intro j hj
    by_cases hact : P.lowerIneq j xStar yStar = 0
    · have hne : fderiv ℝ (P.lowerIneq j xStar) yStar d ≠ 0 :=
        fun h0 ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hact, h0⟩)
      exact (mul_eq_zero.1 (hterm0 j)).resolve_right hne
    · exact (mul_eq_zero.1 (hkkt.2.2.1 j)).resolve_right hact
  let LP_eq : Optimization.NonlinearProgram Y (ιh ⊕ J₀) Empty :=
    { obj := fun y ↦ -P.obj xStar y
      eqCon := Sum.elim (fun i ↦ P.lowerEq i xStar) (fun j : J₀ ↦ P.lowerIneq j.1 xStar)
      ineqCon := isEmptyElim }
  have hy_eq_feas : LP_eq.IsFeasible yStar := ⟨fun k ↦ by
    cases k with
    | inl i => exact hminimax.2.1.1 i
    | inr j => exact (Finset.mem_filter.1 j.2).2.1, isEmptyElim⟩
  have hlicq_eq : LP_eq.HasLICQ yStar := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc k
    let c' : ιh ⊕ {j : ιg // j ∈ P.lowerActive xStar yStar} → ℝ := Sum.elim
      (fun i ↦ c (.inl (.inl i)))
      (fun j ↦ if hj : j.1 ∈ J₀ then c (.inl (.inr ⟨j.1, hj⟩)) else 0)
    have hsum : ∑ p : ιh ⊕ {j : ιg // j ∈ P.lowerActive xStar yStar}, c' p • Sum.elim
        (fun i : ιh ↦ fderiv ℝ (P.lowerEq i xStar) yStar)
        (fun j : {j : ιg // j ∈ P.lowerActive xStar yStar} ↦
          fderiv ℝ (P.lowerIneq j.1 xStar) yStar) p = 0 := by
      have hJ : ∑ j : {j : ιg // j ∈ P.lowerActive xStar yStar},
          (if hj : j.1 ∈ J₀ then c (.inl (.inr ⟨j.1, hj⟩)) else 0) •
            fderiv ℝ (P.lowerIneq j.1 xStar) yStar =
          ∑ j : J₀, c (.inl (.inr j)) • fderiv ℝ (P.lowerIneq j.1 xStar) yStar := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : {j : ιg // j ∈ P.lowerActive xStar yStar} ↦ j.1 ∈ J₀)]
        have h0 : ∑ j ∈ Finset.univ.filter
            (fun j : {j : ιg // j ∈ P.lowerActive xStar yStar} ↦ ¬ j.1 ∈ J₀),
            (if hj : j.1 ∈ J₀ then c (.inl (.inr ⟨j.1, hj⟩)) else 0) •
              fderiv ℝ (P.lowerIneq j.1 xStar) yStar = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
        rw [h0, add_zero]
        exact Finset.sum_bij
          (fun j hj ↦ (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : J₀))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congr_arg (fun a : J₀ ↦ a.1) h))
          (fun j _ ↦ ⟨⟨j.1, (Finset.mem_filter.1 j.2).2.1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2])
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, c', hJ]
      have hc' : (∑ i : ιh, c (.inl (.inl i)) • fderiv ℝ (LP_eq.eqCon (.inl i)) yStar) +
          (∑ j : J₀, c (.inl (.inr j)) • fderiv ℝ (LP_eq.eqCon (.inr j)) yStar) = 0 := by
        simpa [Fintype.sum_sum_type] using hc
      exact hc'
    have hc'0 := Fintype.linearIndependent_iff.1 ((P.hasLowerLICQ_iff).1 hlicq) c' hsum
    rcases k with (i | j) | e'
    · exact hc'0 (.inl i)
    · simpa [c', j.2] using hc'0 (.inr ⟨j.1, (Finset.mem_filter.1 j.2).2.1⟩)
    · exact isEmptyElim e'.1
  have hd_ker : d ∈ LP_eq.activeKernel yStar := by
    rw [LP_eq.mem_activeKernel_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ isEmptyElim j⟩
    cases k with
    | inl i => exact hd.1 i
    | inr j => exact (Finset.mem_filter.1 j.2).2.2
  have hEq_cd : ∀ k : ιh ⊕ J₀, ContDiffAt ℝ 2 (LP_eq.eqCon k) yStar := fun k ↦ by
    cases k with | inl i => exact hh i | inr j => exact hg j.1
  obtain ⟨γ, hγ_cd, hγ0, hγ_deriv, hγ_eq⟩ :=
    LP_eq.exists_eqFeasible_contDiffAt_curve_of_hasLICQ
      two_ne_zero hy_eq_feas hEq_cd hlicq_eq hd_ker
  have hcont_γ : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 yStar) := by
    simpa [hγ0] using hγ_cd.continuousAt.tendsto
  have hineq_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ j : ιg, P.lowerIneq j xStar (γ t) ≤ 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ J₀
      · exact (nhdsWithin_le_nhds (hγ_eq.mono fun _ ht ↦ (ht.1 (.inr ⟨j, hj⟩)).le))
      · by_cases hact : j ∈ P.lowerActive xStar yStar
        · have hlt : fderiv ℝ (P.lowerIneq j xStar) yStar d < 0 :=
            lt_of_le_of_ne (hd.2.1 j hact)
              fun h0 ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hact, h0⟩)
          have hcomp : HasDerivAt (P.lowerIneq j xStar ∘ γ)
              (fderiv ℝ (P.lowerIneq j xStar) yStar d) 0 :=
            (by rw [hγ0]; exact (hg_d j).hasFDerivAt :
              HasFDerivAt (P.lowerIneq j xStar) _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
          have hslope : Tendsto (fun t : ℝ ↦ (P.lowerIneq j xStar (γ t) - 0) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (P.lowerIneq j xStar) yStar d)) :=
            ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
              (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr'
              (Eventually.of_forall fun _ ↦ by
                simp [slope_def_field, hγ0, P.mem_lowerActive_iff.1 hact])
          have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.lowerIneq j xStar (γ t) < 0 := by
            filter_upwards [hslope.eventually (Iio_mem_nhds hlt),
              self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
            rw [sub_zero, div_lt_iff₀ ht0] at ht
            linarith [ht, mul_neg_of_neg_of_pos hlt ht0]
          rw [eventually_nhdsWithin_iff] at hneg ⊢
          filter_upwards [hneg] with t ht ht0
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hgt
          · rw [hγ0]; exact (P.mem_lowerActive_iff.1 hact).le
          · exact (ht hgt).le
        · have hlt : P.lowerIneq j xStar yStar < 0 := lt_of_le_of_ne (hminimax.2.1.2 j) hact
          exact nhdsWithin_le_nhds
            ((((hg_d j).continuousAt.tendsto.comp hcont_γ).eventually
              (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le)
  let L : Y → ℝ := fun y ↦ -P.lagrangian xStar y μStar lamStar
  have hL_cd : ContDiffAt ℝ 2 L yStar := by
    rw [show L = fun y ↦ -P.obj xStar y - (∑ i : ιh, μStar i * P.lowerEq i xStar y) +
        (∑ j : ιg, lamStar j * P.lowerIneq j xStar y) from funext fun y ↦ by
      simp only [L, P.lagrangian_apply]; ring]
    exact ((hf.neg.sub (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hh i))).add
      (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hg j)))
  let ψ : ℝ → ℝ := L ∘ γ
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := (hγ0 ▸ hL_cd).comp 0 hγ_cd
  have hL_γ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), L (γ t) = -P.obj xStar (γ t) := by
    filter_upwards [hγ_eq] with t ht
    dsimp only [L]; rw [P.lagrangian_apply]
    have h1 : ∑ i : ιh, μStar i * P.lowerEq i xStar (γ t) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hti : P.lowerEq i xStar (γ t) = 0 := ht.1 (.inl i)
        rw [hti, mul_zero]
    have h2 : ∑ j : ιg, lamStar j * P.lowerIneq j xStar (γ t) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j ∈ J₀
        · have htj : P.lowerIneq j xStar (γ t) = 0 := ht.1 (.inr ⟨j, hj⟩)
          rw [htj, mul_zero]
        · rw [hlam_zero j hj, zero_mul]
    linarith
  have hL_0 : L yStar = -P.obj xStar yStar := by
    dsimp only [L]; rw [P.lagrangian_apply]
    have h1 : ∑ i : ιh, μStar i * P.lowerEq i xStar yStar = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hkkt.1.1 i, mul_zero]
    have h2 : ∑ j : ιg, lamStar j * P.lowerIneq j xStar yStar = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hkkt.2.2.1 j
    linarith
  have hψ_min : IsLocalMinOn ψ (Set.Ici 0) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    have hmax := hminimax.isLocalMaxOn
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
    filter_upwards [nhdsWithin_le_nhds hL_γ_eq, hineq_ev, nhdsWithin_le_nhds hγ_eq,
      nhdsWithin_le_nhds (hcont_γ.eventually hmax)] with t htL htg hth hm
    have hfeas_t : γ t ∈ P.lowerSet xStar := ⟨fun i ↦ hth.1 (.inl i), htg⟩
    change ψ 0 ≤ ψ t; dsimp only [ψ, Function.comp_apply]
    rw [hγ0, hL_0, htL]; exact neg_le_neg (hm hfeas_t)
  have hL_d0 : fderiv ℝ L yStar = 0 := by
    change fderiv ℝ (fun y ↦ -P.lagrangian xStar y μStar lamStar) yStar = 0
    rw [fderiv_fun_neg, hkkt.2.2.2, neg_zero]
  have hψ_d0 : deriv ψ 0 = 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L yStar) (γ 0) := by
      rw [hγ0]; exact (hL_cd.differentiableAt two_ne_zero).hasFDerivAt
    rw [(hL'.comp_hasDerivAt 0 hγ_deriv).deriv, hL_d0, zero_apply]
  have hγ_cd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := hγ_cd.eventually (by simp)
  have hL_cd_ev : ∀ᶠ y in 𝓝 yStar, ContDiffAt ℝ 2 L y := hL_cd.eventually (by simp)
  have hderiv_ψ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv ψ t = fderiv ℝ L (γ t) (deriv γ t) := by
    filter_upwards [hγ_cd_ev, hcont_γ.eventually hL_cd_ev] with t hγt hLt
    exact (((hLt.differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t
      ((hγt.differentiableAt two_ne_zero).hasDerivAt)).deriv
  have hd_fderiv_L : HasDerivAt (fun t ↦ fderiv ℝ L (γ t)) (fderiv ℝ (fderiv ℝ L) yStar d) 0 := by
    have hL2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) yStar) (γ 0) := by
      rw [hγ0]
      exact ((hL_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact hL2.comp_hasDerivAt 0 hγ_deriv
  have hd_deriv_γ : DifferentiableAt ℝ (deriv γ) 0 :=
    ((hγ_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hψ_d2 : HasDerivAt (deriv ψ) (fderiv ℝ (fderiv ℝ L) yStar d d) 0 := by
    refine (hd_fderiv_L.clm_apply hd_deriv_γ.hasDerivAt).congr_of_eventuallyEq
      hderiv_ψ_ev |>.congr_deriv ?_
    rw [hγ_deriv.deriv, hγ0, hL_d0, zero_apply, add_zero]
  have hψ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t :=
    (hψ_cd.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt two_ne_zero
  have hnn := isLocalMin_Ici_second_deriv_nonneg hψ_min hψ_diff_ev hψ_d0 hψ_d2
  have hL2_neg : fderiv ℝ (fderiv ℝ L) yStar =
      -fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y') yStar := by
    have hev : fderiv ℝ L =ᶠ[𝓝 yStar]
        fun y' ↦ -fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y' :=
      Eventually.of_forall fun y' ↦ by
        change fderiv ℝ (fun z ↦ -P.lagrangian xStar z μStar lamStar) y' = _; exact fderiv_fun_neg
    rw [hev.fderiv_eq, fderiv_fun_neg]
  rw [hL2_neg, neg_apply, neg_apply] at hnn
  linarith

end LowerSecondOrderNecessity

/-! ### 3. Upper-Level Second-Order Necessity (`th:nc`, Part 2) -/

section UpperSecondOrderNecessity

private lemma isLocalMin_Ici_deriv_nonneg {φ : ℝ → ℝ} {t₀ φ' : ℝ}
    (hmin : IsLocalMinOn φ (Set.Ici t₀) t₀) (hd : HasDerivAt φ φ' t₀) : 0 ≤ φ' := by
  have hslope : Tendsto (slope φ t₀) (𝓝[>] t₀) (𝓝 φ') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  refine ge_of_tendsto hslope ?_
  filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin (s := Ioi t₀)] with t ht ht_gt
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (ht ht_gt.le)) (sub_pos.2 ht_gt).le

private lemma comp_curve_second_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : ℝ → E} {xStar d w : E} (hx0 : x 0 = xStar)
    (hh : ContDiffAt ℝ 2 h xStar) (hx : ContDiffAt ℝ 2 x 0)
    (hxd1 : HasDerivAt x d 0) (hxd2 : HasDerivAt (deriv x) w 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (h ∘ x) t) ∧
      HasDerivAt (h ∘ x) (fderiv ℝ h xStar d) 0 ∧
      HasDerivAt (deriv (h ∘ x)) (fderiv ℝ (fderiv ℝ h) xStar d d + fderiv ℝ h xStar w) 0 := by
  have h1 : HasDerivAt (h ∘ x) (fderiv ℝ h xStar d) 0 :=
    (by rw [hx0]; exact (hh.differentiableAt two_ne_zero).hasFDerivAt :
      HasFDerivAt h _ (x 0)).comp_hasDerivAt 0 hxd1
  have hx_cd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 x t := hx.eventually (by simp)
  have hx_cont : Tendsto x (𝓝 (0 : ℝ)) (𝓝 xStar) := by
    simpa [hx0] using hx.continuousAt.tendsto
  have hh_cd_ev : ∀ᶠ z in 𝓝 xStar, ContDiffAt ℝ 2 h z := hh.eventually (by simp)
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (h ∘ x) t := by
    filter_upwards [hx_cd_ev, hx_cont.eventually hh_cd_ev] with t hxt hht
    exact (hht.differentiableAt two_ne_zero).comp t (hxt.differentiableAt two_ne_zero)
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (h ∘ x) t = fderiv ℝ h (x t) (deriv x t) := by
    filter_upwards [hx_cd_ev, hx_cont.eventually hh_cd_ev] with t hxt hht
    exact (((hht.differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t
      (hxt.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hd_fderiv : HasDerivAt (fun t ↦ fderiv ℝ h (x t)) (fderiv ℝ (fderiv ℝ h) xStar d) 0 :=
    (by rw [hx0]; exact ((hh.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt : HasFDerivAt (fderiv ℝ h) _ (x 0)).comp_hasDerivAt 0 hxd1
  have h2 := (hd_fderiv.clm_apply hxd2).congr_of_eventuallyEq hderiv_ev
  rw [hx0, hxd1.deriv] at h2
  exact ⟨hdiff_ev, h1, h2⟩

private lemma exists_rightInverse_of_linearIndependent {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Finite ι] (f : ι → StrongDual ℝ X)
    (hf : LinearIndependent ℝ f) :
    ∃ R : (ι → ℝ) →L[ℝ] X, ∀ (u : ι → ℝ) (j : ι), f j (R u) = u j := by
  classical
  cases nonempty_fintype ι
  let P_eq : Optimization.NonlinearProgram X ι Empty := ⟨fun _ ↦ 0, fun j x ↦ f j x, isEmptyElim⟩
  have hlicq : P_eq.HasLICQ 0 := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff]
    let e : (ι ⊕ {j : Empty // P_eq.ineqCon j 0 = 0}) ≃ ι :=
      Equiv.sumEmpty ι {j : Empty // P_eq.ineqCon j 0 = 0}
    have heq : Sum.elim (fun i ↦ fderiv ℝ (P_eq.eqCon i) 0)
        (fun j : {j : Empty // P_eq.ineqCon j 0 = 0} ↦ fderiv ℝ (P_eq.ineqCon j.1) 0) =
        f ∘ e := by
      ext p x
      rcases p with i | ⟨j, _⟩
      · simp [e, P_eq]
      · exact isEmptyElim j
    rw [heq]
    exact (linearIndependent_equiv' e rfl).2 hf
  have hrange := (P_eq.hasLICQ_iff_range_eq_top 0).1 hlicq
  rw [LinearMap.range_eq_top] at hrange
  have hv_ex : ∀ k : ι, ∃ v : X, ∀ j : ι, f j v = if j = k then 1 else 0 := fun k ↦ by
    let target : ι ⊕ {j : Empty // P_eq.ineqCon j 0 = 0} → ℝ :=
      Sum.elim (Pi.single k (1 : ℝ)) isEmptyElim
    obtain ⟨v, hv⟩ := hrange target
    refine ⟨v, fun j ↦ ?_⟩
    have hj := congr_fun hv (Sum.inl j)
    simpa [P_eq, target, Pi.single_apply, eq_comm] using hj
  choose v hv using hv_ex
  let R : (ι → ℝ) →L[ℝ] X :=
    ∑ k : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).smulRight (v k)
  refine ⟨R, fun u j ↦ ?_⟩
  simp only [R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul, hv]
  simp

/-- Multiplier set `\Lambda(x*)` is nonempty, compact, and convex under `HasLowerJUC` and
`HasUpperMFCQ` at a local minimax point. -/
theorem upperMultiplierSet_nonempty_compact_convex
    {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {xStar : X} {yStar : Y}
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hminimax : P.IsLocalMinimax xStar yStar)
    (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hH : ∀ j : ιH, ContDiffAt ℝ 1 (P.upperEq j) xStar)
    (hG : ∀ i : ιG, ContDiffAt ℝ 1 (P.upperIneq i) xStar)
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    (hmfcq : P.HasUpperMFCQ xStar) :
    (P.upperMultiplierSet xStar yStar μStar lamStar).Nonempty ∧
      IsCompact (P.upperMultiplierSet xStar yStar μStar lamStar) ∧
      Convex ℝ (P.upperMultiplierSet xStar yStar μStar lamStar) := by
  obtain ⟨δ₀, hδ₀, _, _, y, μ, lam, hy0, hμ0, hlam0, hcd_all, _, hjuc_all, _⟩ :=
    exists_lowerJUC_trajectory P hf hh hg hjuc
  have hcb := Metric.closedBall_mem_nhds xStar hδ₀
  have hcd_star := hcd_all xStar (Metric.mem_closedBall_self hδ₀.le)
  have hkkt_ev : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x) :=
    Filter.eventually_of_mem hcb fun x hx ↦ (hjuc_all x hx).1
  let φ : X → ℝ := fun x ↦ P.obj x (y x)
  have hf_d : DifferentiableAt ℝ (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, y xStar) := by
    rw [hy0]; exact hf.differentiableAt two_ne_zero
  have hh_d : ∀ i, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, y xStar) :=
    fun i ↦ by rw [hy0]; exact (hh i).differentiableAt two_ne_zero
  have hg_d : ∀ j, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, y xStar) :=
    fun j ↦ by rw [hy0]; exact (hg j).differentiableAt two_ne_zero
  have hφ_fd :
      fderiv ℝ φ xStar = fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar := by
    have hfd := (hasFDerivAt_valueFunction P hf_d hh_d hg_d
      (hcd_star.1.differentiableAt one_ne_zero) hcd_star.2.2.continuousAt hkkt_ev).fderiv
    simpa [φ, hy0, hμ0, hlam0] using hfd
  have hφ_cd : ContDiffAt ℝ 2 φ xStar := contDiffAt_valueFunction P
    (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i) (fun j ↦ hy0.symm ▸ hg j)
    hcd_star.1 hcd_star.2.1 hcd_star.2.2 hkkt_ev
  have hmin_up : IsLocalMinOn (P.upperProgram φ).obj (P.upperProgram φ).feasibleSet xStar := by
    rw [P.upperProgram_feasibleSet]
    exact exists_nhds_valueFunction_le_of_isLocalMinimax P hf hh hg hminimax hjuc hy0 hμ0 hlam0
      hcd_star.1.continuousAt hcd_star.2.1.continuousAt hcd_star.2.2.continuousAt hkkt_ev
  have hfeas_up : (P.upperProgram φ).IsFeasible xStar :=
    (P.upperProgram_isFeasible_iff φ xStar).2 hminimax.1
  have hmfcq_up : (P.upperProgram φ).HasMFCQ xStar :=
    (P.hasUpperMFCQ_iff_upperProgram φ xStar).1 hmfcq
  have hH_up : ∀ j : ιH, ContDiffAt ℝ 1 ((P.upperProgram φ).eqCon j) xStar := hH
  have hG_up : ∀ i : ιG, ContDiffAt ℝ 1 ((P.upperProgram φ).ineqCon i) xStar :=
    fun i ↦ (hG i).neg
  obtain ⟨u₀, v₀, hkkt₀⟩ := (P.upperProgram φ).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
    hfeas_up hmin_up (hφ_cd.differentiableAt two_ne_zero) hH_up hG_up hmfcq_up
  have hne : (P.upperMultiplierSet xStar yStar μStar lamStar).Nonempty :=
    ⟨(-u₀, v₀), (P.hasUpperKKT_iff_upperProgram hφ_fd).2 (by simpa using hkkt₀)⟩
  let negFst : (ιH → ℝ) × (ιG → ℝ) ≃ₜ (ιH → ℝ) × (ιG → ℝ) :=
    { toFun := fun p ↦ (-p.1, p.2)
      invFun := fun p ↦ (-p.1, p.2)
      left_inv := fun _ ↦ Prod.ext (neg_neg _) rfl
      right_inv := fun _ ↦ Prod.ext (neg_neg _) rfl
      continuous_toFun := continuous_fst.neg.prodMk continuous_snd
      continuous_invFun := continuous_fst.neg.prodMk continuous_snd }
  have hpre : P.upperMultiplierSet xStar yStar μStar lamStar =
      negFst ⁻¹' {q : (ιH → ℝ) × (ιG → ℝ) | (P.upperProgram φ).IsKKTPoint xStar q.1 q.2} := by
    ext ⟨u, v⟩
    change P.HasUpperKKT xStar u v yStar μStar lamStar ↔ (P.upperProgram φ).IsKKTPoint xStar (-u) v
    exact P.hasUpperKKT_iff_upperProgram hφ_fd
  have hcpt : IsCompact (P.upperMultiplierSet xStar yStar μStar lamStar) := by
    rw [hpre]
    exact negFst.isCompact_preimage.2
      ((P.upperProgram φ).isCompact_kktMultipliers_of_hasMFCQ hmfcq_up)
  have hconv : Convex ℝ (P.upperMultiplierSet xStar yStar μStar lamStar) := by
    rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [P.mem_upperMultiplierSet_iff, P.hasUpperKKT_iff] at hp₁ hp₂ ⊢
    refine ⟨hp₁.1, fun i ↦ add_nonneg (mul_nonneg ha (hp₁.2.1 i)) (mul_nonneg hb (hp₂.2.1 i)),
      fun i ↦ by
        change (a * p₁.2 i + b * p₂.2 i) * P.upperIneq i xStar = 0
        rw [add_mul, mul_assoc, hp₁.2.2.1 i, mul_zero, mul_assoc, hp₂.2.2.1 i, mul_zero, add_zero],
      ?_⟩
    have hstat1 := congr_arg (fun L : StrongDual ℝ X ↦ a • L) hp₁.2.2.2
    have hstat2 := congr_arg (fun L : StrongDual ℝ X ↦ b • L) hp₂.2.2.2
    have hadd := congr_arg₂ (· + ·) hstat1 hstat2
    simp only [smul_add, smul_zero, add_zero, Finset.smul_sum, smul_smul] at hadd
    ext w
    have h0 := congr_arg (fun L : StrongDual ℝ X ↦ L w) hadd
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at h0
    have hL_w : a * fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w +
        b * fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w =
        fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w := by
      calc a * fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w +
            b * fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w
          = (a + b) * fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w := by ring
        _ = fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar w := by rw [hab, one_mul]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply,
      Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      add_mul, Finset.sum_add_distrib]
    linarith [h0, hL_w]
  exact ⟨hne, hcpt, hconv⟩

/-- **Upper-level second-order necessary optimality condition** (`\label{th:nc}` Part 2): under
`HasLowerJUC`, `HasUpperMFCQ`, and `$C^2$` regularity at a local
minimax point `(xStar, yStar)`, for every `d ∈ P.upperCriticalCone xStar yStar μStar lamStar`
there exists `(u, v) ∈ \Lambda(x*)` making `dᵀ schurReducedHessian ... u v ... d ≥ 0`. -/
theorem secondOrderNecessary_upper_of_isLocalMinimax_hasUpperMFCQ
    {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hminimax : P.IsLocalMinimax xStar yStar)
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hH : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hG : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hjuc : P.HasLowerJUC xStar yStar μStar lamStar)
    (hmfcq : P.HasUpperMFCQ xStar)
    {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ P.upperCriticalCone xStar yStar μStar lamStar) :
    ∃ p ∈ P.upperMultiplierSet xStar yStar μStar lamStar,
      0 ≤ d.ofLp ⬝ᵥ
        (P.schurReducedHessian (P.lowerActiveFinset xStar yStar) xStar p.1 p.2 yStar μStar
          lamStar *ᵥ d.ofLp) := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  obtain ⟨δ₀, hδ₀, _, _, y, μ, lam, hy0, hμ0, hlam0, hcd_all, _, hjuc_all, _⟩ :=
    exists_lowerJUC_trajectory P hf hh hg hjuc
  have hcb := Metric.closedBall_mem_nhds xStar hδ₀
  have hcd_star := hcd_all xStar (Metric.mem_closedBall_self hδ₀.le)
  have hkkt_ev : ∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x) :=
    Filter.eventually_of_mem hcb fun x hx ↦ (hjuc_all x hx).1
  let φ : X → ℝ := fun x ↦ P.obj x (y x)
  have hf_d : DifferentiableAt ℝ (fun p : X × EuclideanSpace ℝ (Fin m) ↦ P.obj p.1 p.2)
      (xStar, y xStar) := by rw [hy0]; exact hf.differentiableAt two_ne_zero
  have hh_d : ∀ i, DifferentiableAt ℝ (fun p : X × EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2)
      (xStar, y xStar) := fun i ↦ by rw [hy0]; exact (hh i).differentiableAt two_ne_zero
  have hg_d : ∀ j, DifferentiableAt ℝ (fun p : X × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq j p.1 p.2) (xStar, y xStar) :=
    fun j ↦ by rw [hy0]; exact (hg j).differentiableAt two_ne_zero
  have hφ_fd :
      fderiv ℝ φ xStar = fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar := by
    have hfd := (hasFDerivAt_valueFunction P hf_d hh_d hg_d
      (hcd_star.1.differentiableAt one_ne_zero) hcd_star.2.2.continuousAt hkkt_ev).fderiv
    simpa [φ, hy0, hμ0, hlam0] using hfd
  have hφ_cd : ContDiffAt ℝ 2 φ xStar := contDiffAt_valueFunction P
    (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i) (fun j ↦ hy0.symm ▸ hg j)
    hcd_star.1 hcd_star.2.1 hcd_star.2.2 hkkt_ev
  have hmin_φ : IsLocalMinOn φ P.upperSet xStar := exists_nhds_valueFunction_le_of_isLocalMinimax
    P hf hh hg hminimax hjuc hy0 hμ0 hlam0 hcd_star.1.continuousAt hcd_star.2.1.continuousAt
    hcd_star.2.2.continuousAt hkkt_ev
  obtain ⟨⟨⟨u₀, v₀⟩, hΛ₀⟩, -, -⟩ := upperMultiplierSet_nonempty_compact_convex P hminimax hf hh hg
    (fun j ↦ (hH j).of_le one_le_two) (fun i ↦ (hG i).of_le one_le_two) hjuc hmfcq
  obtain ⟨R, hR⟩ := exists_rightInverse_of_linearIndependent
    (fun j : ιH ↦ fderiv ℝ (P.upperEq j) xStar) hmfcq.1
  let J₁ := {i : ιG // i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0}
  let φ'' : ℝ := fderiv ℝ (fderiv ℝ φ) xStar d d
  let H'' : ιH → ℝ := fun j ↦ fderiv ℝ (fderiv ℝ (P.upperEq j)) xStar d d
  let G'' : ιG → ℝ := fun i ↦ fderiv ℝ (fderiv ℝ (P.upperIneq i)) xStar d d
  let E_aug := X × ℝ
  let κ := (ιH ⊕ ιH) ⊕ (J₁ ⊕ Unit)
  let mkAug (L : StrongDual ℝ X) (c : ℝ) : StrongDual ℝ E_aug :=
    L.comp (ContinuousLinearMap.fst ℝ X ℝ) + c • (ContinuousLinearMap.snd ℝ X ℝ)
  let f_aug : κ → StrongDual ℝ E_aug := Sum.elim
    (Sum.elim (fun j ↦ mkAug (fderiv ℝ (P.upperEq j) xStar) (H'' j))
      (fun j ↦ -mkAug (fderiv ℝ (P.upperEq j) xStar) (H'' j)))
    (Sum.elim (fun i : J₁ ↦ -mkAug (fderiv ℝ (P.upperIneq i.1) xStar) (G'' i.1))
      (fun _ ↦ ContinuousLinearMap.snd ℝ X ℝ))
  let g_aug : StrongDual ℝ E_aug := mkAug (fderiv ℝ φ xStar) φ''
  have hfarkas_hyp : ∀ p : E_aug, (∀ k, 0 ≤ f_aug k p) → 0 ≤ g_aug p := by
    rintro ⟨w, s⟩ hfp
    have hmk : ∀ (L : StrongDual ℝ X) (c : ℝ), mkAug L c (w, s) = L w + s * c := fun L c ↦ by
      change L w + c * s = L w + s * c; ring
    have hs_nn : 0 ≤ s := hfp (.inr (.inr ()))
    have hEq0 : ∀ j : ιH, fderiv ℝ (P.upperEq j) xStar w + s * H'' j = 0 := fun j ↦ by
      have h1 : 0 ≤ fderiv ℝ (P.upperEq j) xStar w + s * H'' j := by
        simpa [f_aug, hmk] using hfp (.inl (.inl j))
      have h2 : 0 ≤ -(fderiv ℝ (P.upperEq j) xStar w + s * H'' j) := by
        simpa [f_aug, hmk] using hfp (.inl (.inr j))
      linarith
    have hIneq_le : ∀ i : J₁, fderiv ℝ (P.upperIneq i.1) xStar w + s * G'' i.1 ≤ 0 := fun i ↦ by
      have h1 : 0 ≤ -(fderiv ℝ (P.upperIneq i.1) xStar w + s * G'' i.1) := by
        simpa [f_aug, hmk] using hfp (.inr (.inl i))
      linarith
    rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
    · have hv₀_off : ∀ i : ιG, ¬ (i ∈ P.upperActive xStar ∧
          fderiv ℝ (P.upperIneq i) xStar d = 0) → v₀ i = 0 := fun i hi ↦ by
        by_cases hact : i ∈ P.upperActive xStar
        · have hlt : fderiv ℝ (P.upperIneq i) xStar d < 0 :=
            lt_of_le_of_ne (hd.2.1 i hact) fun h0 ↦ hi ⟨hact, h0⟩
          have hstat_d : fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar d +
              ∑ j : ιH, u₀ j * fderiv ℝ (P.upperEq j) xStar d +
              ∑ i' : ιG, v₀ i' * fderiv ℝ (P.upperIneq i') xStar d = 0 := by
            simpa [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
              smul_eq_mul] using congr_arg (fun L : StrongDual ℝ X ↦ L d) hΛ₀.2.2.2
          have hHu : ∑ j : ιH, u₀ j * fderiv ℝ (P.upperEq j) xStar d = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hd.1 j, mul_zero]
          have hnp : ∀ i' : ιG, v₀ i' * fderiv ℝ (P.upperIneq i') xStar d ≤ 0 := fun i' ↦ by
            by_cases hi' : i' ∈ P.upperActive xStar
            · exact mul_nonpos_of_nonneg_of_nonpos (hΛ₀.2.1 i') (hd.2.1 i' hi')
            · have hcompl := hΛ₀.2.2.1 i'
              dsimp only at hcompl
              rw [(mul_eq_zero.1 hcompl).resolve_right (P.mem_upperActive_iff.not.1 hi'), zero_mul]
          have hsum_nn : 0 ≤ ∑ i' : ιG, v₀ i' * fderiv ℝ (P.upperIneq i') xStar d := by
            linarith [hd.2.2, hstat_d, hHu]
          have hsum0 : ∑ i' : ιG, v₀ i' * fderiv ℝ (P.upperIneq i') xStar d = 0 :=
            le_antisymm (Finset.sum_nonpos fun i' _ ↦ hnp i') hsum_nn
          have hterm0 : v₀ i * fderiv ℝ (P.upperIneq i) xStar d = 0 := neg_eq_zero.1 <|
            (Finset.sum_eq_zero_iff_of_nonneg (f := fun k ↦
              -(v₀ k * fderiv ℝ (P.upperIneq k) xStar d))
              (fun k _ ↦ neg_nonneg.2 (hnp k))).1 (by simp [hsum0]) i (Finset.mem_univ i)
          exact (mul_eq_zero.1 hterm0).resolve_right hlt.ne
        · have hcompl := hΛ₀.2.2.1 i
          dsimp only at hcompl
          exact (mul_eq_zero.1 hcompl).resolve_right (P.mem_upperActive_iff.not.1 hact)
      have hstat_w : fderiv ℝ φ xStar w + ∑ j : ιH, u₀ j * fderiv ℝ (P.upperEq j) xStar w +
          ∑ i : ιG, v₀ i * fderiv ℝ (P.upperIneq i) xStar w = 0 := by
        rw [hφ_fd]
        simpa [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] using
          congr_arg (fun L : StrongDual ℝ X ↦ L w) hΛ₀.2.2.2
      have hHw : ∑ j : ιH, u₀ j * fderiv ℝ (P.upperEq j) xStar w = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj := hEq0 j; rw [zero_mul, add_zero] at hj; rw [hj, mul_zero]
      have hGw : ∑ i : ιG, v₀ i * fderiv ℝ (P.upperIneq i) xStar w ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ by
          by_cases hi : i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0
          · have hi1 := hIneq_le ⟨i, hi⟩; rw [zero_mul, add_zero] at hi1
            exact mul_nonpos_of_nonneg_of_nonpos (hΛ₀.2.1 i) hi1
          · rw [hv₀_off i hi, zero_mul]
      change 0 ≤ fderiv ℝ φ xStar w + φ'' * 0
      linarith
    · obtain ⟨d_mf, hd_mf_eq, hd_mf_ineq⟩ := hmfcq.2
      let w' : X := s⁻¹ • w
      have hcurve_lim : ∀ k : ℕ, 0 ≤ fderiv ℝ φ xStar (w' + ((k : ℝ) + 1)⁻¹ • d_mf) + φ'' := by
        intro k
        let ε : ℝ := ((k : ℝ) + 1)⁻¹
        have hε : 0 < ε := by positivity
        let w_ε : X := w' + ε • d_mf
        have hHw : ∀ j : ιH, fderiv ℝ (P.upperEq j) xStar w_ε + H'' j = 0 := fun j ↦ by
          simp only [w_ε, w', map_add, map_smul, smul_eq_mul, hd_mf_eq j, mul_zero, add_zero]
          have hj := congr_arg (s⁻¹ * ·) (hEq0 j)
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, mul_zero] at hj
          exact hj
        have hGw : ∀ i : J₁, fderiv ℝ (P.upperIneq i.1) xStar w_ε + G'' i.1 < 0 := fun i ↦ by
          simp only [w_ε, w', map_add, map_smul, smul_eq_mul]
          have hi : s⁻¹ * fderiv ℝ (P.upperIneq i.1) xStar w + G'' i.1 ≤ 0 := by
            have hle := mul_le_mul_of_nonneg_left (hIneq_le i) (inv_pos.2 hs_pos).le
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, mul_zero] at hle
            exact hle
          have hdm := mul_neg_of_pos_of_neg hε (hd_mf_ineq i.1 i.2.1)
          linarith
        let aff : ℝ × (ιH → ℝ) → X := fun q ↦ xStar + q.1 • d + (q.1 * q.1 / 2) • w_ε + R q.2
        have haff_cd : ContDiffAt ℝ 2 aff (0, 0) :=
          (((contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
            (((contDiffAt_fst.mul contDiffAt_fst).div_const 2).smul contDiffAt_const)).add
            (R.contDiff.contDiffAt.comp (0, 0) contDiffAt_snd))
        have haff0 : aff (0, 0) = xStar := by simp [aff]
        let Ψ : ℝ × (ιH → ℝ) → (ιH → ℝ) := fun q j ↦ P.upperEq j (aff q)
        have hΨ_cd : ContDiffAt ℝ 2 Ψ (0, 0) :=
          contDiffAt_pi.2 fun j ↦ (haff0 ▸ hH j).comp (0, 0) haff_cd
        have hΨ_0 : Ψ (0, 0) = 0 := funext fun j ↦ by simp [Ψ, haff0, hminimax.1.1 j]
        have haff_r : HasFDerivAt (fun u : ιH → ℝ ↦ aff (0, u)) (R : (ιH → ℝ) →L[ℝ] X) 0 := by
          have heq : (fun u : ιH → ℝ ↦ aff (0, u)) = fun u ↦ xStar + R u :=
            funext fun u ↦ by simp [aff]
          rw [heq]
          exact R.hasFDerivAt.const_add xStar
        have hΨ_r : HasFDerivAt (fun u : ιH → ℝ ↦ Ψ (0, u))
            (ContinuousLinearMap.id ℝ (ιH → ℝ)) 0 := by
          have hcoord : ∀ j : ιH, HasFDerivAt (fun u : ιH → ℝ ↦ P.upperEq j (aff (0, u)))
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιH ↦ ℝ) j) 0 := fun j ↦ by
            have hHj : HasFDerivAt (P.upperEq j) (fderiv ℝ (P.upperEq j) xStar) (aff (0, 0)) := by
              rw [haff0]; exact ((hH j).differentiableAt two_ne_zero).hasFDerivAt
            have hcmp : HasFDerivAt (fun u : ιH → ℝ ↦ P.upperEq j (aff (0, u)))
                ((fderiv ℝ (P.upperEq j) xStar).comp R) 0 :=
              hHj.comp (0 : ιH → ℝ) haff_r
            exact hcmp.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp [hR])
          exact (hasFDerivAt_pi.2 hcoord).congr_fderiv
            (ContinuousLinearMap.ext fun u ↦ funext fun j ↦ rfl)
        have hΨ_inv : (fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (ιH → ℝ)).IsInvertible := by
          have hcomp : HasFDerivAt (fun u : ιH → ℝ ↦ Ψ (0, u))
              (fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (ιH → ℝ)) 0 :=
            (hΨ_cd.differentiableAt two_ne_zero).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right 0 0)
          rw [hcomp.unique hΨ_r]
          exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ (ιH → ℝ))
        let u : ℝ → (ιH → ℝ) := hΨ_cd.implicitFunction two_ne_zero hΨ_inv
        have hu0 : u 0 = 0 := hΨ_cd.implicitFunction_apply_self two_ne_zero hΨ_inv
        have hu_cd : ContDiffAt ℝ 2 u 0 := hΨ_cd.contDiffAt_implicitFunction two_ne_zero hΨ_inv
        have hΨ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (t, u t) = 0 := by
          simpa [hΨ_0] using hΨ_cd.eventually_apply_implicitFunction two_ne_zero hΨ_inv
        let x : ℝ → X := fun t ↦ aff (t, u t)
        have hx0 : x 0 = xStar := by simp [x, hu0, haff0]
        have hx_cd : ContDiffAt ℝ 2 x 0 :=
          (((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
            (((contDiffAt_id.mul contDiffAt_id).div_const 2).smul contDiffAt_const)).add
            (R.contDiff.contDiffAt.comp 0 hu_cd))
        have hpoly : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ xStar + s • d + (s * s / 2) • w_ε)
            (d + t • w_ε) t := fun t ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d t := by
            simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add xStar
          have h2 : HasDerivAt (fun s : ℝ ↦ (s * s / 2) • w_ε) (t • w_ε) t :=
            ((((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2).congr_deriv
              (by ring)).smul_const w_ε
          exact h1.fun_add h2
        have hx_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (d + t • w_ε + R (deriv u t)) t := by
          filter_upwards [(hu_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt
            two_ne_zero] with t hut
          exact (hpoly t).fun_add (R.hasFDerivAt.comp_hasDerivAt t hut.hasDerivAt)
        have hu_d0 : deriv u 0 = 0 := by
          have hH0 : ∀ j : ιH, deriv (P.upperEq j ∘ x) 0 = 0 := fun j ↦ by
            have hev : (P.upperEq j ∘ x) =ᶠ[𝓝 (0 : ℝ)] 0 :=
              hΨ_ev.mono fun t ht ↦ congr_fun ht j
            rw [hev.deriv_eq]; simp
          have hdx0 : HasDerivAt x (d + R (deriv u 0)) 0 := by
            simpa using hx_deriv_ev.self_of_nhds
          ext j
          have hHj : HasFDerivAt (P.upperEq j) (fderiv ℝ (P.upperEq j) xStar) (x 0) := by
            rw [hx0]; exact ((hH j).differentiableAt two_ne_zero).hasFDerivAt
          have hcomp := (hHj.comp_hasDerivAt 0 hdx0).deriv
          rw [hH0 j, map_add, hd.1 j, zero_add, hR] at hcomp
          exact hcomp.symm
        have hxd1 : HasDerivAt x d 0 := by
          have hdx0 : HasDerivAt x (d + R (deriv u 0)) 0 := by
            simpa using hx_deriv_ev.self_of_nhds
          simpa [hu_d0] using hdx0
        have hu_d2 : deriv (deriv u) 0 = 0 := by
          have hu'_diff : DifferentiableAt ℝ (deriv u) 0 :=
            ((hu_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
              (differentiableAt_const (1 : ℝ))
          have hdx_d2 : HasDerivAt (deriv x) (w_ε + R (deriv (deriv u) 0)) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ d + t • w_ε + R (deriv u t))
                (w_ε + R (deriv (deriv u) 0)) 0 :=
              ((hasDerivAt_id' (0 : ℝ)).smul_const w_ε |>.const_add d |>.congr_deriv
                (by simp)).fun_add (R.hasFDerivAt.comp_hasDerivAt 0 hu'_diff.hasDerivAt)
            exact hlin.congr_of_eventuallyEq (hx_deriv_ev.mono fun t ht ↦ ht.deriv)
          ext j
          have hcomp2 := (comp_curve_second_deriv hx0 (hH j) hx_cd hxd1 hdx_d2).2.2
          have hconst : (0 : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] deriv (P.upperEq j ∘ x) := by
            have hzx : ∀ᶠ t in 𝓝 (0 : ℝ), (P.upperEq j ∘ x) =ᶠ[𝓝 t] 0 :=
              Eventually.eventually_nhds (hΨ_ev.mono fun t ht ↦ congr_fun ht j)
            exact hzx.mono fun t ht ↦ by
              change (0 : ℝ) = deriv (P.upperEq j ∘ x) t
              rw [ht.deriv_eq]; simp
          have h0 : 0 = fderiv ℝ (fderiv ℝ (P.upperEq j)) xStar d d +
              fderiv ℝ (P.upperEq j) xStar (w_ε + R (deriv (deriv u) 0)) :=
            (hasDerivAt_const 0 (0 : ℝ)).unique (hcomp2.congr_of_eventuallyEq hconst)
          change 0 = H'' j + fderiv ℝ (P.upperEq j) xStar (w_ε + R (deriv (deriv u) 0)) at h0
          rw [map_add, hR] at h0
          change deriv (deriv u) 0 j = 0
          linarith [h0, hHw j]
        have hxd2 : HasDerivAt (deriv x) w_ε 0 := by
          have hu'_diff : DifferentiableAt ℝ (deriv u) 0 :=
            ((hu_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
              (differentiableAt_const (1 : ℝ))
          have hlin : HasDerivAt (fun t : ℝ ↦ d + t • w_ε + R (deriv u t))
              (w_ε + R (deriv (deriv u) 0)) 0 :=
            ((hasDerivAt_id' (0 : ℝ)).smul_const w_ε |>.const_add d |>.congr_deriv
              (by simp)).fun_add (R.hasFDerivAt.comp_hasDerivAt 0 hu'_diff.hasDerivAt)
          simpa [hu_d2] using hlin.congr_of_eventuallyEq (hx_deriv_ev.mono fun t ht ↦ ht.deriv)
        have hfeas_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), x t ∈ P.upperSet := by
          have hHev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ j : ιH, P.upperEq j (x t) = 0 :=
            nhdsWithin_le_nhds (hΨ_ev.mono fun t ht j ↦ congr_fun ht j)
          have hGev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i : ιG, P.upperIneq i (x t) ≤ 0 :=
            Filter.eventually_all.2 fun i ↦ by
              by_cases hact : i ∈ P.upperActive xStar
              · have hGx := comp_curve_second_deriv hx0 (hG i) hx_cd hxd1 hxd2
                by_cases hdz : fderiv ℝ (P.upperIneq i) xStar d = 0
                · have hneg := neg_of_hasDerivAt2_zero_neg
                    (by simp [hx0, P.mem_upperActive_iff.1 hact])
                    (by simpa [hdz] using hGx.2.1.deriv)
                    (hGx.1.mono fun _ ht ↦ ht.hasDerivAt) hGx.2.2
                    (by simpa [G'', add_comm] using hGw ⟨i, hact, hdz⟩)
                  rw [eventually_nhdsWithin_iff] at hneg ⊢
                  filter_upwards [hneg] with t ht ht0
                  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hgt
                  · rw [hx0]; exact (P.mem_upperActive_iff.1 hact).le
                  · exact (ht hgt).le
                · have hlt : fderiv ℝ (P.upperIneq i) xStar d < 0 :=
                    lt_of_le_of_ne (hd.2.1 i hact) hdz
                  have hslope : Tendsto (fun t : ℝ ↦ (P.upperIneq i (x t) - 0) / t)
                      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (P.upperIneq i) xStar d)) :=
                    ((hasDerivAt_iff_tendsto_slope.1 hGx.2.1).mono_left
                      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr'
                      (Eventually.of_forall fun _ ↦ by
                        simp [slope_def_field, hx0, P.mem_upperActive_iff.1 hact])
                  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.upperIneq i (x t) < 0 := by
                    filter_upwards [hslope.eventually (Iio_mem_nhds hlt),
                      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
                    rw [sub_zero, div_lt_iff₀ ht0] at ht
                    linarith [ht, mul_neg_of_neg_of_pos hlt ht0]
                  rw [eventually_nhdsWithin_iff] at hneg ⊢
                  filter_upwards [hneg] with t ht ht0
                  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hgt
                  · rw [hx0]; exact (P.mem_upperActive_iff.1 hact).le
                  · exact (ht hgt).le
              · have hlt := lt_of_le_of_ne (hminimax.1.2 i) hact
                have hcont : Tendsto (fun t ↦ P.upperIneq i (x t)) (𝓝 (0 : ℝ))
                    (𝓝 (P.upperIneq i xStar)) := by
                  rw [← hx0]
                  exact ((hG i).continuousAt.comp_of_eq hx_cd.continuousAt hx0).tendsto
                exact nhdsWithin_le_nhds ((hcont.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le)
          filter_upwards [hHev, hGev] with t htH htG
          exact ⟨htH, htG⟩
        have hφ_comp := comp_curve_second_deriv hx0 hφ_cd hx_cd hxd1 hxd2
        have hφ_min_comp : IsLocalMinOn (φ ∘ x) (Set.Ici 0) 0 := by
          rw [IsLocalMinOn, IsMinFilter]
          rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin_φ
          have hx_tend : Tendsto x (𝓝 (0 : ℝ)) (𝓝 xStar) := by
            simpa [hx0] using hx_cd.continuousAt.tendsto
          filter_upwards [hfeas_ev, nhdsWithin_le_nhds (hx_tend.eventually hmin_φ),
            self_mem_nhdsWithin] with t ht_feas ht_min ht0
          change φ (x 0) ≤ φ (x t)
          rw [hx0]
          exact ht_min ht_feas
        have hd1_nn := isLocalMin_Ici_deriv_nonneg hφ_min_comp hφ_comp.2.1
        have hd1_zero : deriv (φ ∘ x) 0 = 0 := by
          rw [hφ_comp.2.1.deriv]
          exact le_antisymm (by rw [hφ_fd]; exact hd.2.2) hd1_nn
        have hsec := isLocalMin_Ici_second_deriv_nonneg hφ_min_comp hφ_comp.1 hd1_zero hφ_comp.2.2
        change 0 ≤ φ'' + fderiv ℝ φ xStar w_ε at hsec
        rw [add_comm] at hsec
        exact hsec
      have hlim : Tendsto (fun k : ℕ ↦ fderiv ℝ φ xStar (w' + ((k : ℝ) + 1)⁻¹ • d_mf) + φ'')
          atTop (𝓝 (fderiv ℝ φ xStar w' + φ'')) := by
        have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
        have ht : Tendsto (fun k : ℕ ↦ w' + ((k : ℝ) + 1)⁻¹ • d_mf) atTop (𝓝 w') := by
          simpa only [zero_smul, add_zero] using
            (tendsto_const_nhds (x := w')).add (ht0.smul_const d_mf)
        exact (((fderiv ℝ φ xStar).continuous.tendsto w').comp ht).add tendsto_const_nhds
      have hge0 := ge_of_tendsto hlim (Eventually.of_forall hcurve_lim)
      have hmul := mul_nonneg hs_pos.le hge0
      have hlin : s * (fderiv ℝ φ xStar w' + φ'') = fderiv ℝ φ xStar w + s * φ'' := by
        simp only [w', map_smul, smul_eq_mul, mul_add]
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      change 0 ≤ fderiv ℝ φ xStar w + φ'' * s
      linarith [hmul, hlin]
  obtain ⟨c, hc_nn, hc_sum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f_aug g_aug hfarkas_hyp
  let u : ιH → ℝ := fun j ↦ c (.inl (.inr j)) - c (.inl (.inl j))
  let v : ιG → ℝ := fun i ↦
    if hi : i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0 then
      c (.inr (.inl ⟨i, hi⟩))
    else 0
  have hsum_eval : ∀ (w : X) (s : ℝ),
      (∑ j : ιH, c (.inl (.inl j)) * (fderiv ℝ (P.upperEq j) xStar w + s * H'' j)) -
      (∑ j : ιH, c (.inl (.inr j)) * (fderiv ℝ (P.upperEq j) xStar w + s * H'' j)) -
      (∑ i : J₁, c (.inr (.inl i)) * (fderiv ℝ (P.upperIneq i.1) xStar w + s * G'' i.1)) +
      c (.inr (.inr ())) * s = fderiv ℝ φ xStar w + s * φ'' := fun w s ↦ by
    have hpt := congr_arg (fun L : StrongDual ℝ E_aug ↦ L (w, s)) hc_sum
    have hmk : ∀ (L : StrongDual ℝ X) (c : ℝ), mkAug L c (w, s) = L w + s * c := fun L c ↦ by
      change L w + c * s = L w + s * c; ring
    have hsum_lhs : (∑ k : κ, c k • f_aug k) (w, s) =
        (∑ j : ιH, c (.inl (.inl j)) * (fderiv ℝ (P.upperEq j) xStar w + s * H'' j)) -
        (∑ j : ιH, c (.inl (.inr j)) * (fderiv ℝ (P.upperEq j) xStar w + s * H'' j)) -
        (∑ i : J₁, c (.inr (.inl i)) * (fderiv ℝ (P.upperIneq i.1) xStar w + s * G'' i.1)) +
        c (.inr (.inr ())) * s := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      dsimp only [κ]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit)]
      simp only [smul_apply, smul_eq_mul, f_aug, Sum.elim_inl, Sum.elim_inr, neg_apply, hmk,
        mul_neg, Finset.sum_neg_distrib]
      change _ + -_ + (-_ + c (.inr (.inr ())) * s) = _
      ring
    rw [hsum_lhs, hmk] at hpt
    exact hpt
  have hkkt_uv : (u, v) ∈ P.upperMultiplierSet xStar yStar μStar lamStar := by
    refine ⟨hminimax.1, fun i ↦ by dsimp only [v]; split_ifs <;> [exact hc_nn _; exact le_rfl],
      fun i ↦ by
        dsimp only [v]; split_ifs with hi
        · rw [P.mem_upperActive_iff.1 hi.1, mul_zero]
        · rw [zero_mul],
      ?_⟩
    rw [← hφ_fd]
    ext w
    have hstat := hsum_eval w 0
    simp only [zero_mul, add_zero] at hstat
    have hv_sum : (∑ i : ιG, v i * fderiv ℝ (P.upperIneq i) xStar w) =
        ∑ i : J₁, c (.inr (.inl i)) * fderiv ℝ (P.upperIneq i.1) xStar w := by
      let J₁fin : Finset ιG := Finset.univ.filter fun i ↦
        i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0
      rw [← sum_finset_eq_univ J₁fin (fun i ↦ v i * fderiv ℝ (P.upperIneq i) xStar w) fun i hi ↦ by
        have hnot : ¬ (i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0) :=
          fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        dsimp only [v]; split_ifs; exact zero_mul _]
      let e : J₁fin ≃ J₁ := Equiv.subtypeEquiv (Equiv.refl ιG) fun i ↦ by
        simp only [J₁fin, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
      exact Fintype.sum_equiv e _ _ fun i ↦ by
        have hi : i.1 ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i.1) xStar d = 0 :=
          (Finset.mem_filter.1 i.2).2
        dsimp only [v]; split_ifs; rfl
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply,
      hv_sum]
    have hu_sum : (∑ j : ιH, u j * fderiv ℝ (P.upperEq j) xStar w) =
        (∑ j : ιH, c (.inl (.inr j)) * fderiv ℝ (P.upperEq j) xStar w) -
          (∑ j : ιH, c (.inl (.inl j)) * fderiv ℝ (P.upperEq j) xStar w) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [u]; ring
    rw [hu_sum]
    linarith [hstat]
  refine ⟨(u, v), hkkt_uv, ?_⟩
  have h01 := hsum_eval 0 1
  simp only [map_zero, zero_add, one_mul] at h01
  have hu_h : (∑ j : ιH, u j * H'' j) =
      (∑ j : ιH, c (.inl (.inr j)) * H'' j) - (∑ j : ιH, c (.inl (.inl j)) * H'' j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [u]; ring
  have hv_g : (∑ i : ιG, v i * G'' i) = ∑ i : J₁, c (.inr (.inl i)) * G'' i.1 := by
    let J₁fin : Finset ιG := Finset.univ.filter fun i ↦
      i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0
    rw [← sum_finset_eq_univ J₁fin (fun i ↦ v i * G'' i) fun i hi ↦ by
      have hnot : ¬ (i ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i) xStar d = 0) :=
        fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      dsimp only [v]; split_ifs; exact zero_mul _]
    let e : J₁fin ≃ J₁ := Equiv.subtypeEquiv (Equiv.refl ιG) fun i ↦ by
      simp only [J₁fin, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
    exact Fintype.sum_equiv e _ _ fun i ↦ by
      have hi : i.1 ∈ P.upperActive xStar ∧ fderiv ℝ (P.upperIneq i.1) xStar d = 0 :=
        (Finset.mem_filter.1 i.2).2
      dsimp only [v]; split_ifs; rfl
  have hge0 : 0 ≤ φ'' + (∑ j : ιH, u j * H'' j) + (∑ i : ιG, v i * G'' i) := by
    rw [hu_h, hv_g]; linarith [h01, hc_nn (.inr (.inr ()))]
  let L_up : X → ℝ := fun x' ↦
    φ x' + (∑ j : ιH, u j * P.upperEq j x') + (∑ i : ιG, v i * P.upperIneq i x')
  have hL_hess : Optimization.hessianMatrix L_up xStar =
      P.schurReducedHessian (P.lowerActiveFinset xStar yStar) xStar u v yStar μStar lamStar := by
    have hres := hessianMatrix_upperLagrangian_valueFunction_eq P (P.lowerActiveFinset xStar yStar)
      u v (hy0.symm ▸ hf) (fun i ↦ hy0.symm ▸ hh i) (fun j ↦ hy0.symm ▸ hg j) hH hG
      hcd_star.1 hcd_star.2.1 hcd_star.2.2 hkkt_ev (hy0 ▸ hμ0 ▸ hlam0 ▸ hjuc)
      (fun _ ↦ by simp [hy0])
    simpa [L_up, φ, hy0, hμ0, hlam0] using hres
  have hL_d2 : fderiv ℝ (fderiv ℝ L_up) xStar d d =
      φ'' + (∑ j : ιH, u j * H'' j) + (∑ i : ιG, v i * G'' i) := by
    have hev : fderiv ℝ L_up =ᶠ[𝓝 xStar] fun x' ↦
        fderiv ℝ φ x' + (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x') +
          (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x') := by
      filter_upwards [(hφ_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
        Filter.eventually_all.2 fun j ↦
          ((hH j).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
        Filter.eventually_all.2 fun i ↦
          ((hG i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero]
        with x' hφ' hH' hG'
      exact ((hφ'.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
        (hH' j).hasFDerivAt.const_mul (u j))).add
        (HasFDerivAt.fun_sum fun i _ ↦ (hG' i).hasFDerivAt.const_mul (v i))).fderiv
    have hfd : fderiv ℝ (fderiv ℝ L_up) xStar =
        fderiv ℝ (fderiv ℝ φ) xStar +
          (∑ j : ιH, u j • fderiv ℝ (fderiv ℝ (P.upperEq j)) xStar) +
          (∑ i : ιG, v i • fderiv ℝ (fderiv ℝ (P.upperIneq i)) xStar) := by
      rw [hev.fderiv_eq]
      exact (((hφ_cd.hasFDerivAt_fderiv le_rfl).fun_add (HasFDerivAt.fun_sum fun j _ ↦
        ((hH j).hasFDerivAt_fderiv le_rfl).const_smul (u j))).fun_add
        (HasFDerivAt.fun_sum fun i _ ↦
          ((hG i).hasFDerivAt_fderiv le_rfl).const_smul (v i))).fderiv
    simp [hfd, φ'', H'', G'']
  rw [← hL_hess, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec, hL_d2]
  exact hge0

end UpperSecondOrderNecessity

end Papers.arxiv_2111_05680
