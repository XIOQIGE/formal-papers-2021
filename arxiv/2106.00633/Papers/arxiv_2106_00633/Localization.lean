module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.GrowthEstimates

/-!
# Spatial Localization and Weak-$*$ Convergence of Restricted Jump Measures

Formalizes the first localization block of Section 5.2 (`\label{subsec:improved}`) of
Trautmann–Walter:

- Asymptotic strict convergence, strict dual excess `β < ‖p_k‖`, and eventual active-set
  nonemptiness along any non-terminating PDAJ sequence under nondegeneracy.
- Uniform smallness of `‖p_k(t)‖` outside the disjoint optimal balls `(tBar i - R, tBar i + R)`
  (`\label{coroll:isolvalit}`) in `eventually_norm_dualCurve_le_outside_balls`.
- Eventually exhaustive and pairwise disjoint partition of active indices into local balls
  `localActiveIdx` (`\label{prop:localofoit}`).
- Restricted active measures `localizedMeas`, lumped weights `localizedWeight`, their weak-$*$
  convergence to `μBar_i vBar_i δ_{tBar_i}`, convergence of lumped weights to `μBar_i`, eventual
  nonemptiness of every `localActiveIdx`, and convergence of total weights to `‖uBar'‖`
  (`\label{lem:convlocalized}`).

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 1020–1085):

- Unnumbered Proposition (lines 1021–1026) — `norm_derivMeasure_pos_of_nondegenerateSource2`,
  `tendstoStrictBV_and_nonempty_of_nonterminating`.
- `\label{coroll:isolvalit}` — `eventually_norm_dualCurve_le_outside_balls`.
- `\label{prop:localofoit}` — `localActiveIdx`, `localActiveIdx_pairwise_disjoint`,
  `eventually_localActiveIdx_biUnion`.
- `\label{def:restricmeasures}`, `\label{lem:convlocalized}` — `localizedMeas`,
  `localizedWeight`, `tendsto_localizedMeas_and_weight`.

Notation note: line 1025 deduces `u'_k ≠ 0` using `\bar{u}' ≠ 0` from
`\label{ass:nondegeneratesource2}` (`N ≥ 1` and `\bar{\mu}_i > 0`), and line 1083 prints `\mu^k_i`
in the first sum over `i=1,...,N_k`.

## Formalization notes

- `SuperfastBV.tex` line 1071 (`\label{lem:convlocalized}`, `arXiv:2106.00633v1`): the proof
  chooses `\chi \in C_0(I)` equal to `1` on all of `(\bar{t}_i - R, \bar{t}_i + R)`. Under
  `\eqref{eq:isolofvals}`, an open interval `(\bar{t}_i - R, \bar{t}_i + R) \subset (0, T)` may
  have endpoint `0` or `T`, on which no `C_0((0, T))` function can equal `1` identically.
  `tendsto_localizedMeas_and_weight` shrinks the cutoff support to
  `[\bar{t}_i - R/2, \bar{t}_i + R/2] \subset (\bar{t}_i - R, \bar{t}_i + R) \subset (0, T)`, and
  `Papers/arxiv-2106.00633/ErrataCounterexamples.lean` verifies that no `C_0((0,1))` cutoff equals
  `1` on `(0, 1)` for `witUBar` with `R = 1/2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Non-termination asymptotics and isolation of iterate dual curves -/

section AsymptoticsAndIsolation

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Under `NondegenerateSourceAssump1` and `NondegenerateSourceAssump2`, the unique optimal
minimizer satisfies `0 < ‖uBar.derivMeasure‖`. -/
theorem norm_derivMeasure_pos_of_nondegenerateSource2 {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf) :
    0 < ‖uBar.derivMeasure‖ := by
  have hN_pos : 0 < N := h1.pos_N
  obtain ⟨_, _, h_norm, _⟩ := coroll_uniqueness_decomp hβ hF_conv hF_diff huBar h1
  obtain ⟨_, hμ_pos, _, _⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  rw [h_norm]
  exact Finset.sum_pos (fun i _ ↦ hμ_pos i) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩

/-- Non-termination asymptotics: if a PDAJ sequence does not terminate finitely under
`NondegenerateSourceAssump1` and `NondegenerateSourceAssump2`, then `(u_k)` converges strictly to
`uBar`, `β < ‖p_k‖` for every `k ≥ 1`, and `(A k).size > 0` eventually. -/
theorem tendstoStrictBV_and_nonempty_of_nonterminating {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    (h_nonterm : ∀ m ≥ 1, ¬ IsBVMinimizer hT K F β ((A m).iterate hT (c m))) :
    VectorIntervalBV.TendstoStrictBV (fun k ↦ (A k).iterate hT (c k)) uBar ∧
      (∀ (k : ℕ) (hk : 1 ≤ k),
        β < ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
          (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk)‖) ∧
      ∀ᶠ k in atTop, 0 < (A k).size := by
  have h_uniq := exists_unique_minimizer_of_nondegenerateSource1 hβ hF_strict hF_diff huBar h1
  have h_strict :=
    tendstoStrictBV_of_unique hT hβ K hF_strict.convexOn hF_diff h_unbdd hL hseq h_uniq
  have h_gt : ∀ (k : ℕ) (hk : 1 ≤ k),
      β < ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
        (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk)‖ := by
    intro k hk
    by_contra hle
    push Not at hle
    exact h_nonterm k hk (isBVMinimizer_of_norm_dualCurve_le hβ hF_strict.convexOn hF_diff hseq hk
      hle)
  have h_bar_pos : 0 < ‖uBar.derivMeasure‖ :=
    norm_derivMeasure_pos_of_nondegenerateSource2 hβ hF_strict.convexOn hF_diff huBar h1 h2
  have h_tv_lim : Tendsto (fun k ↦ ‖((A k).iterate hT (c k)).derivMeasure‖) atTop
      (𝓝 ‖uBar.derivMeasure‖) :=
    (VectorIntervalBV.tendstoStrictBV_iff.mp h_strict).2
  have h_ev_pos : ∀ᶠ k in atTop, 0 < ‖((A k).iterate hT (c k)).derivMeasure‖ :=
    h_tv_lim.eventually (Ioi_mem_nhds h_bar_pos)
  refine ⟨h_strict, h_gt, h_ev_pos.mono fun k hk_pos ↦ ?_⟩
  by_contra h_zero
  have h_sz : (A k).size = 0 := Nat.eq_zero_of_not_pos h_zero
  have h_m0 : (A k).measure = 0 := by
    rw [ActiveSet.measure_def]
    exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h_sz ▸ j)
  rw [ActiveSet.derivMeasure_iterate, h_m0, norm_zero] at hk_pos
  exact lt_irrefl _ hk_pos

/-- Shrink isolation radius `R` to `R / 2` under `NondegenerateSourceAssump2` so that closed balls
`Icc (tBar i - R/2) (tBar i + R/2)` are compact subsets of `Ioo (tBar i - R) (tBar i + R)` and
hence strictly inside `(0, T)`. -/
theorem isIsolatedMaximizers_half {hT : 0 < T} {β : ℝ}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf) :
    IsIsolatedMaximizers hT K F β uBar tBar (min σ (θ₀ * (R / 2) ^ 2)) (R / 2) ∧
      (∀ i : Fin N, Icc ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2) ⊆
        Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) ∧
      NondegenerateSourceAssump2 hT K F β uBar tBar (R / 2) θ₀ K_adj_inf := by
  obtain ⟨hσ, hR, hR_sub, hR_disj, hR_out⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨hθ, hμ_pos, h_quad, hK_inf⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  have hIcc_sub : ∀ i : Fin N,
      Icc ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2) ⊆
        Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) := fun i t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h_sub_half : ∀ i : Fin N,
      Ioo ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2) ⊆ Ioo 0 T := fun i t ht ↦
    hR_sub i (hIcc_sub i ⟨ht.1.le, ht.2.le⟩)
  have h_disj_half : Pairwise fun i j : Fin N ↦
      Disjoint (Ioo ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2))
        (Ioo ((tBar j : ℝ) - R / 2) ((tBar j : ℝ) + R / 2)) := fun i j hij ↦
    (hR_disj hij).mono
      (fun t ht ↦ hIcc_sub i ⟨ht.1.le, ht.2.le⟩)
      (fun t ht ↦ hIcc_sub j ⟨ht.1.le, ht.2.le⟩)
  have h_out_half : ∀ t ∈ Icc 0 T,
      (∀ i : Fin N, t ∉ Ioo ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2)) →
        ‖dualCurve hT K F uBar t‖ ≤ β - min σ (θ₀ * (R / 2) ^ 2) := fun t ht hnot ↦ by
    by_cases hex : ∃ i : Fin N, t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)
    · obtain ⟨i, hti⟩ := hex
      have hti_not : t ∉ Ioo ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2) := hnot i
      have h_dist : R / 2 ≤ |t - (tBar i : ℝ)| := by
        rcases lt_or_ge (tBar i : ℝ) t with hlt | hle
        · have hge : (tBar i : ℝ) + R / 2 ≤ t := by
            by_contra hlt2
            push Not at hlt2
            exact hti_not ⟨by linarith, hlt2⟩
          rw [abs_of_pos (sub_pos.mpr hlt)]
          linarith
        · have hle2 : t ≤ (tBar i : ℝ) - R / 2 := by
            by_contra hgt
            push Not at hgt
            exact hti_not ⟨hgt, by linarith⟩
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith
      have h_sq : θ₀ * (R / 2) ^ 2 ≤ θ₀ * |t - (tBar i : ℝ)| ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hθ.le
        exact pow_le_pow_left₀ (half_pos hR).le h_dist 2
      have h_bd := h_quad i t hti
      have hmin : min σ (θ₀ * (R / 2) ^ 2) ≤ θ₀ * (R / 2) ^ 2 := min_le_right _ _
      linarith
    · push Not at hex
      have h_bd := hR_out t ht hex
      have hmin : min σ (θ₀ * (R / 2) ^ 2) ≤ σ := min_le_left _ _
      linarith
  refine ⟨(isIsolatedMaximizers_iff hT K F β uBar tBar _ _).mpr
    ⟨lt_min hσ (mul_pos hθ (sq_pos_of_pos (half_pos hR))), half_pos hR,
      h_sub_half, h_disj_half, h_out_half⟩, hIcc_sub, ?_⟩
  exact (nondegenerateSourceAssump2_iff hT K F β uBar tBar (R / 2) θ₀ K_adj_inf).mpr
    ⟨hθ, hμ_pos, fun i t ht ↦ h_quad i t (hIcc_sub i ⟨ht.1.le, ht.2.le⟩), hK_inf⟩

/-- Uniform isolation estimate on PDAJ dual curves: outside `⋃ i, (tBar i - R, tBar i + R)`,
`‖p_k(t)‖ ≤ β - σ / 2` holds for all sufficiently large `k`. -/
theorem eventually_norm_dualCurve_le_outside_balls {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R : ℝ}
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      ∀ t ∈ Icc 0 T, (∀ i : Fin N, t ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) →
        ‖dualCurve hT K F ((A k).iterate hT (c k)) t‖ ≤ β - σ / 2 := by
  obtain ⟨hσ, _, _, _, hR_out⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  have hp_lim :=
    (tendsto_obsOp_and_dualCurveC0 hT hβ K hF_strict hF_diff h_unbdd hL hseq huBar).2
  let hT0_bar :=
    ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1
  let pBar := dualCurveC0 hT K F uBar hT0_bar
  rw [Metric.tendsto_atTop] at hp_lim
  obtain ⟨⟨K₁, hK₁_ge⟩, hK₁⟩ := hp_lim (σ / 2) (half_pos hσ)
  refine ⟨max K₁ 1, le_max_right _ _, fun k hk t ht hnot ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K₁ 1).trans hk
  have hpk_dist :
      ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
          (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1) -
        pBar‖ < σ / 2 := by
    have h1 := hK₁ ⟨k, hk1⟩ ((le_max_left K₁ 1).trans hk)
    simpa only [dist_eq_norm] using h1
  have hbar_bd := hR_out t ht hnot
  rcases eq_or_lt_of_le ht.1 with rfl | ht0_pos
  · rw [dualCurve_zero, norm_zero]
    rw [dualCurve_zero, norm_zero] at hbar_bd
    linarith
  rcases eq_or_lt_of_le ht.2 with rfl | htT_lt
  · rw [dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1, norm_zero]
    rw [hT0_bar, norm_zero] at hbar_bd
    linarith
  have ht_Ioo : t ∈ Ioo 0 T := ⟨ht0_pos, htT_lt⟩
  let hT0_k := dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1
  let p_k := dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0_k
  have hdiff_pt : ‖p_k ⟨t, ht_Ioo⟩ - pBar ⟨t, ht_Ioo⟩‖ ≤ ‖p_k - pBar‖ :=
    (p_k - pBar).norm_coe_le_norm ⟨t, ht_Ioo⟩
  have h_pt : ‖dualCurve hT K F ((A k).iterate hT (c k)) t - dualCurve hT K F uBar t‖ < σ / 2 := by
    rw [← dualCurveC0_apply hT K F ((A k).iterate hT (c k)) hT0_k ⟨t, ht_Ioo⟩,
      ← dualCurveC0_apply hT K F uBar hT0_bar ⟨t, ht_Ioo⟩]
    exact hdiff_pt.trans_lt hpk_dist
  calc ‖dualCurve hT K F ((A k).iterate hT (c k)) t‖
      ≤ ‖dualCurve hT K F uBar t‖ +
          ‖dualCurve hT K F ((A k).iterate hT (c k)) t - dualCurve hT K F uBar t‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (dualCurve hT K F uBar t)
            (dualCurve hT K F ((A k).iterate hT (c k)) t - dualCurve hT K F uBar t)
    _ ≤ (β - σ) + σ / 2 := add_le_add hbar_bd h_pt.le
    _ = β - σ / 2 := by ring

end AsymptoticsAndIsolation

/-! ### 2. Active-set partition `localActiveIdx` and localized measure convergence -/

section LocalizationPartition

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Index subset `A^i_k ⊆ Fin A.size` of active jumps located inside `(tBar i - R, tBar i + R)`. -/
def localActiveIdx (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) : Finset (Fin A.size) :=
  by
    classical
    exact Finset.univ.filter fun j : Fin A.size ↦
      ((A.jump j).pos : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)

@[simp]
theorem mem_localActiveIdx (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) (j : Fin A.size) :
    j ∈ localActiveIdx A tBar R i ↔
      ((A.jump j).pos : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) := by
  classical
  simp [localActiveIdx]

/-- Pairwise disjointness of `localActiveIdx A tBar R i` across `i : Fin N` when the balls
`(tBar i - R, tBar i + R)` are pairwise disjoint. -/
theorem localActiveIdx_pairwise_disjoint (A : ActiveSet T d) {N : ℕ}
    {tBar : Fin N → Ioo (0 : ℝ) T} {R : ℝ}
    (hdisj : Pairwise (fun i₁ i₂ : Fin N ↦
      Disjoint (Ioo ((tBar i₁ : ℝ) - R) ((tBar i₁ : ℝ) + R))
        (Ioo ((tBar i₂ : ℝ) - R) ((tBar i₂ : ℝ) + R)))) :
    Pairwise (fun i₁ i₂ : Fin N ↦
      Disjoint (localActiveIdx A tBar R i₁) (localActiveIdx A tBar R i₂)) := by
  intro i₁ i₂ hi
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_localActiveIdx] at hj₁ hj₂
  exact Set.disjoint_left.mp (hdisj hi) hj₁ hj₂

/-- Exhaustive pairwise-disjoint partition of `Fin (A k).size` into `localActiveIdx (A k) tBar R i`
for all sufficiently large `k`. -/
theorem eventually_localActiveIdx_biUnion {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R : ℝ}
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      (Finset.univ : Finset (Fin (A k).size)) =
        Finset.univ.biUnion (localActiveIdx (A k) tBar R) ∧
      Pairwise (fun i₁ i₂ : Fin N ↦
        Disjoint (localActiveIdx (A k) tBar R i₁) (localActiveIdx (A k) tBar R i₂)) := by
  obtain ⟨hσ, _, _, hR_disj, _⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨K₀, hK₀_ge, hK₀⟩ := eventually_norm_dualCurve_le_outside_balls hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  refine ⟨K₀, hK₀_ge, fun k hk ↦ ⟨?_, localActiveIdx_pairwise_disjoint (A k) hR_disj⟩⟩
  ext j
  simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, true_and, mem_localActiveIdx]
  by_contra hnot
  push Not at hnot
  have hk1 : 1 ≤ k := hK₀_ge.trans hk
  have ht_Icc : (((A k).jump j).pos : ℝ) ∈ Icc 0 T := Ioo_subset_Icc_self ((A k).jump j).pos.2
  have h_out := hK₀ k hk (((A k).jump j).pos : ℝ) ht_Icc hnot
  have h_kkt := inner_dualCurve_dir_eq_beta hF_strict.convexOn hF_diff hseq hk1 j
  have h_le : β ≤ ‖dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump j).pos : ℝ)‖ := by
    calc β = ⟪dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump j).pos : ℝ),
          ((A k).jump j).dir⟫_ℝ := h_kkt.symm
      _ ≤ ‖dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump j).pos : ℝ)‖ *
            ‖((A k).jump j).dir‖ := real_inner_le_norm _ _
      _ = ‖dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump j).pos : ℝ)‖ := by
          rw [((A k).jump j).dir_norm, mul_one]
  linarith

/-- Sum any function over `Fin A.size` by grouping over the disjoint partition
`localActiveIdx A tBar R i`. -/
theorem sum_over_active_eq_sum_localActiveIdx {M : Type*} [AddCommMonoid M]
    {A : ActiveSet T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {R : ℝ}
    (huniv : (Finset.univ : Finset (Fin A.size)) =
      Finset.univ.biUnion (localActiveIdx A tBar R))
    (hdisj : Pairwise (fun i₁ i₂ : Fin N ↦
      Disjoint (localActiveIdx A tBar R i₁) (localActiveIdx A tBar R i₂)))
    (f : Fin A.size → M) :
    ∑ j : Fin A.size, f j = ∑ i : Fin N, ∑ j ∈ localActiveIdx A tBar R i, f j := by
  have h1 : ∑ j ∈ (Finset.univ.biUnion (localActiveIdx A tBar R) : Finset (Fin A.size)), f j =
      ∑ i ∈ (Finset.univ : Finset (Fin N)), ∑ j ∈ localActiveIdx A tBar R i, f j :=
    Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ hdisj hne
  rw [← huniv] at h1
  exact h1

/-- Restricted jump measure `U'_{k, i} = ∑ j ∈ A^i_k, μ^k_j v^k_j` supported inside the `i`-th
isolating interval `(tBar i - R, tBar i + R)`. -/
def localizedMeas (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) : BVMeas T d :=
  ∑ j ∈ localActiveIdx A tBar R i, A.weight j • (A.jump j).toMeasure

theorem localizedMeas_def (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) :
    localizedMeas A tBar R i =
      ∑ j ∈ localActiveIdx A tBar R i, A.weight j • (A.jump j).toMeasure := by rfl

/-- Sum of weights `∑ j ∈ A^i_k, μ^k_j` inside the local ball `(tBar i - R, tBar i + R)`. -/
def localizedWeight (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) : ℝ :=
  ∑ j ∈ localActiveIdx A tBar R i, A.weight j

theorem localizedWeight_def (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) :
    localizedWeight A tBar R i = ∑ j ∈ localActiveIdx A tBar R i, A.weight j := by rfl

theorem localizedWeight_nonneg (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) :
    0 ≤ localizedWeight A tBar R i :=
  Finset.sum_nonneg fun j _ ↦ (A.weight_pos j).le

private def c0SmulVec {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : C₀(X, ℝ)) (φ : C₀(X, E)) : C₀(X, E) where
  toFun t := χ t • φ t
  continuous_toFun := (map_continuous χ).smul (map_continuous φ)
  zero_at_infty' := by
    have hlim : Tendsto (fun t ↦ χ t • φ t) (cocompact X) (𝓝 ((0 : ℝ) • (0 : E))) :=
      (zero_at_infty χ).smul (zero_at_infty φ)
    simpa only [zero_smul] using hlim

private lemma c0SmulVec_apply {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (χ : C₀(X, ℝ)) (φ : C₀(X, E)) (t : X) :
    c0SmulVec χ φ t = χ t • φ t := rfl

private lemma norm_c0SmulVec_le {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (χ : C₀(X, ℝ)) (φ : C₀(X, E)) :
    ‖c0SmulVec χ φ‖ ≤ ‖χ‖ * ‖φ‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun t ↦ ?_
  rw [c0SmulVec_apply, norm_smul]
  exact mul_le_mul (χ.norm_coe_le_norm t) (φ.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)

private lemma exists_cutoff_and_tendstoWeakStar_localizedMeas {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ (K_half : ℕ) (χ : Fin N → C₀(Ioo (0 : ℝ) T, ℝ)),
      1 ≤ K_half ∧
      (∀ (i : Fin N) (k : ℕ), K_half ≤ k →
        ∀ ψ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)),
          VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure (c0SmulVec (χ i) ψ) =
            VectorMeasure.toC0Dual (localizedMeas (A k) tBar R i) ψ) ∧
      (∀ (i : Fin N) (ψ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d))),
        VectorMeasure.toC0Dual uBar.derivMeasure (c0SmulVec (χ i) ψ) =
          VectorMeasure.toC0Dual (optJumpWeight uBar tBar i • VectorMeasure.bvDirac (tBar i)
            (optJumpDir hT K F β uBar tBar i)) ψ) ∧
      ∀ i : Fin N, VectorMeasure.TendstoWeakStar (fun k ↦ localizedMeas (A k) tBar R i)
        (optJumpWeight uBar tBar i • VectorMeasure.bvDirac (tBar i)
          (optJumpDir hT K F β uBar tBar i)) := by
  obtain ⟨_, hR_pos, hR_sub, hR_disj, _⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨hIsol_half, hIcc_sub, _⟩ := isIsolatedMaximizers_half hIsol h2
  obtain ⟨K_half, hK_half_ge, hK_half⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol_half hseq
  obtain ⟨h_bar_deriv, _, _, _⟩ :=
    coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar h1
  have h_uniq := exists_unique_minimizer_of_nondegenerateSource1 hβ hF_strict hF_diff huBar h1
  have h_ws := (tendstoStrictBV_of_unique hT hβ K hF_strict.convexOn hF_diff h_unbdd hL hseq
    h_uniq).tendstoWeakStarBV.tendstoWeakStar_derivMeasure
  have h_idx_eq : ∀ (k : ℕ) (hk : K_half ≤ k) (i : Fin N),
      localActiveIdx (A k) tBar R i = localActiveIdx (A k) tBar (R / 2) i := fun k hk i ↦ by
    ext j
    simp only [mem_localActiveIdx]
    refine ⟨fun hjR ↦ ?_, fun hj_half ↦ hIcc_sub i ⟨hj_half.1.le, hj_half.2.le⟩⟩
    have hj_mem : j ∈ Finset.univ.biUnion (localActiveIdx (A k) tBar (R / 2)) := by
      rw [← (hK_half k hk).1]; exact Finset.mem_univ j
    obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hj_mem
    rw [mem_localActiveIdx] at hi'
    have hii' : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (hR_disj hne) hjR (hIcc_sub i' ⟨hi'.1.le, hi'.2.le⟩)
    rwa [hii']
  have h_bump : ∀ i : Fin N, ∃ χ : C₀(Ioo (0 : ℝ) T, ℝ),
      (∀ t : Ioo (0 : ℝ) T, (t : ℝ) ∈ Icc ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2) →
        χ t = 1) ∧
      (∀ t : Ioo (0 : ℝ) T, (t : ℝ) ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) → χ t = 0) := by
    intro i
    let K_i : Set (Ioo (0 : ℝ) T) :=
      Subtype.val ⁻¹' Icc ((tBar i : ℝ) - R / 2) ((tBar i : ℝ) + R / 2)
    let V_i : Set (Ioo (0 : ℝ) T) := Subtype.val ⁻¹' Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)
    have hK_comp : IsCompact K_i := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr ((hIcc_sub i).trans (hR_sub i))]
      exact isCompact_Icc
    obtain ⟨χ, hχ1, hχ_supp, _⟩ :=
      ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen hK_comp
        (isOpen_Ioo.preimage continuous_subtype_val) (fun t ht ↦ hIcc_sub i ht)
    exact ⟨χ, fun t ht ↦ hχ1 ht, fun t ht ↦
      Function.notMem_support.mp fun hm ↦ ht (hχ_supp hm)⟩
  choose χ hχ_one hχ_zero using h_bump
  have h_cut_loc : ∀ (i : Fin N) (k : ℕ), K_half ≤ k →
      ∀ ψ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)),
        VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure (c0SmulVec (χ i) ψ) =
          VectorMeasure.toC0Dual (localizedMeas (A k) tBar R i) ψ := fun i k hk ψ ↦ by
    rw [ActiveSet.derivMeasure_iterate, ActiveSet.measure_def, localizedMeas_def,
      VectorMeasure.toC0Dual_sum, VectorMeasure.toC0Dual_sum]
    simp only [VectorMeasure.toC0Dual_smul, sum_apply, smul_apply, smul_eq_mul,
      ActiveJump.toC0Dual_toMeasure]
    have hterm : ∀ j : Fin (A k).size,
        (A k).weight j * ⟪c0SmulVec (χ i) ψ ((A k).jump j).pos, ((A k).jump j).dir⟫_ℝ =
          if j ∈ localActiveIdx (A k) tBar R i then
            (A k).weight j * ⟪ψ ((A k).jump j).pos, ((A k).jump j).dir⟫_ℝ else 0 := fun j ↦ by
      rw [c0SmulVec_apply, real_inner_smul_left]
      by_cases hj : j ∈ localActiveIdx (A k) tBar R i
      · simp only [hj, ↓reduceIte]
        rw [h_idx_eq k hk i, mem_localActiveIdx] at hj
        rw [hχ_one i ((A k).jump j).pos ⟨hj.1.le, hj.2.le⟩, one_mul]
      · simp only [hj, ↓reduceIte]
        have hj2 : j ∈ Finset.univ.biUnion (localActiveIdx (A k) tBar (R / 2)) := by
          rw [← (hK_half k hk).1]; exact Finset.mem_univ j
        obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hj2
        have hi'_R : j ∈ localActiveIdx (A k) tBar R i' := by rwa [h_idx_eq k hk i']
        have hii' : i' ≠ i := fun h ↦ hj (h ▸ hi'_R)
        rw [mem_localActiveIdx] at hi'_R
        have hnot_in : (((A k).jump j).pos : ℝ) ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) :=
          Set.disjoint_left.mp (hR_disj hii') hi'_R
        rw [hχ_zero i ((A k).jump j).pos hnot_in, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h_cut_bar : ∀ (i : Fin N) (ψ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d))),
      VectorMeasure.toC0Dual uBar.derivMeasure (c0SmulVec (χ i) ψ) =
        VectorMeasure.toC0Dual (optJumpWeight uBar tBar i • VectorMeasure.bvDirac (tBar i)
          (optJumpDir hT K F β uBar tBar i)) ψ := fun i ψ ↦ by
    rw [h_bar_deriv, VectorMeasure.toC0Dual_sum]
    simp only [VectorMeasure.toC0Dual_smul, sum_apply, smul_apply, smul_eq_mul,
      VectorMeasure.toC0Dual_bvDirac_apply]
    rw [Finset.sum_eq_single i]
    · rw [c0SmulVec_apply, hχ_one i (tBar i) ⟨by linarith, by linarith⟩, one_smul]
    · intro j _ hji
      have hnot_i : (tBar j : ℝ) ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) :=
        Set.disjoint_left.mp (hR_disj hji) ⟨by linarith, by linarith⟩
      rw [c0SmulVec_apply, hχ_zero i (tBar j) hnot_i, zero_smul, inner_zero_left, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  refine ⟨K_half, χ, hK_half_ge, h_cut_loc, h_cut_bar, fun i ↦ ?_⟩
  rw [VectorMeasure.tendstoWeakStar_iff]
  intro ψ
  have h_bar_lim := (VectorMeasure.tendstoWeakStar_iff.mp h_ws) (c0SmulVec (χ i) ψ)
  rw [h_cut_bar i ψ] at h_bar_lim
  refine h_bar_lim.congr' ?_
  filter_upwards [eventually_ge_atTop K_half] with k hk
  exact h_cut_loc i k hk ψ

/-- Convergence of restricted active measures and lumped jump heights: for each optimal atom `i`,
`localizedMeas (A k) tBar R i ⇀* μBar_i vBar_i δ_{tBar_i}`,
`localizedWeight (A k) tBar R i → optJumpWeight uBar tBar i`,
`(localActiveIdx (A k) tBar R i).Nonempty` eventually, and
`(A k).totalWeight → ‖uBar.derivMeasure‖`. -/
theorem tendsto_localizedMeas_and_weight {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    (∀ i : Fin N, VectorMeasure.TendstoWeakStar (fun k ↦ localizedMeas (A k) tBar R i)
      (optJumpWeight uBar tBar i • VectorMeasure.bvDirac (tBar i)
        (optJumpDir hT K F β uBar tBar i))) ∧
      (∀ i : Fin N, Tendsto (fun k ↦ localizedWeight (A k) tBar R i) atTop
        (𝓝 (optJumpWeight uBar tBar i))) ∧
      (∀ i : Fin N, ∀ᶠ k in atTop, (localActiveIdx (A k) tBar R i).Nonempty) ∧
      Tendsto (fun k ↦ (A k).totalWeight) atTop (𝓝 ‖uBar.derivMeasure‖) := by
  obtain ⟨K_half, χ, hK_half_ge, h_cut_loc, h_cut_bar, h_ws_loc⟩ :=
    exists_cutoff_and_tendstoWeakStar_localizedMeas hβ hF_strict hF_diff h_unbdd hL huBar h1
      hIsol h2 hseq
  obtain ⟨_, _, h_bar_norm, _⟩ :=
    coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar h1
  obtain ⟨_, hμ_pos, _, _⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  have h_uniq := exists_unique_minimizer_of_nondegenerateSource1 hβ hF_strict hF_diff huBar h1
  have h_strict :=
    tendstoStrictBV_of_unique hT hβ K hF_strict.convexOn hF_diff h_unbdd hL hseq h_uniq
  have h_ws := h_strict.tendstoWeakStarBV.tendstoWeakStar_derivMeasure
  have h_w_lim : ∀ i : Fin N, Tendsto (fun k ↦ localizedWeight (A k) tBar R i) atTop
      (𝓝 (optJumpWeight uBar tBar i)) := by
    intro i
    have h_obs_dual :=
      (tendsto_obsOp_and_dualCurveC0 hT hβ K hF_strict hF_diff h_unbdd hL hseq huBar).2
    let hT0_bar :=
      ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1
    let pBar := dualCurveC0 hT K F uBar hT0_bar
    have h_rhs :
        VectorMeasure.toC0Dual (optJumpWeight uBar tBar i • VectorMeasure.bvDirac (tBar i)
          (optJumpDir hT K F β uBar tBar i)) pBar = β * optJumpWeight uBar tBar i := by
      rw [VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul,
        VectorMeasure.toC0Dual_bvDirac_apply, dualCurveC0_apply, optJumpDir_def, inner_smul_right,
        real_inner_self_eq_norm_sq]
      obtain ⟨_, _, hrange, _⟩ := (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
      have h_norm_p : ‖dualCurve hT K F uBar (tBar i : ℝ)‖ = β := by
        have hm : tBar i ∈ Set.range tBar := Set.mem_range_self i
        rw [hrange] at hm; exact hm
      rw [h_norm_p]
      field_simp [hβ.ne']
    have h_lhs : ∀ (k : ℕ) (hk : K_half ≤ k),
        VectorMeasure.toC0Dual (localizedMeas (A k) tBar R i)
          (dualCurveC0 hT K F ((A k).iterate hT (c k))
            (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq
              (hK_half_ge.trans hk))) =
          β * localizedWeight (A k) tBar R i := fun k hk ↦ by
      have hk1 : 1 ≤ k := hK_half_ge.trans hk
      rw [localizedMeas_def, localizedWeight_def, VectorMeasure.toC0Dual_sum]
      simp only [VectorMeasure.toC0Dual_smul, sum_apply, smul_apply, smul_eq_mul,
        ActiveJump.toC0Dual_toMeasure]
      have h_each : ∀ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j * ⟪(dualCurveC0 hT K F ((A k).iterate hT (c k))
              (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1))
            ((A k).jump j).pos, ((A k).jump j).dir⟫_ℝ = (A k).weight j * β := fun j _ ↦ by
        rw [dualCurveC0_apply, inner_dualCurve_dir_eq_beta hF_strict.convexOn hF_diff hseq hk1 j]
      rw [Finset.sum_congr rfl h_each, ← Finset.sum_mul, mul_comm]
    have h_tv_bdd : ∃ M : ℝ, ∀ᶠ k in atTop, ‖((A k).iterate hT (c k)).derivMeasure‖ ≤ M := by
      refine ⟨‖uBar.derivMeasure‖ + 1, ?_⟩
      exact (VectorIntervalBV.tendstoStrictBV_iff.mp h_strict).2.eventually
        (Iio_mem_nhds (lt_add_one _)) |>.mono fun _ hk ↦ hk.le
    obtain ⟨M_tv, hM_tv⟩ := h_tv_bdd
    have h_pair_lim : Tendsto (fun k ↦
        if hk : 1 ≤ k then
          VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
            (c0SmulVec (χ i) (dualCurveC0 hT K F ((A k).iterate hT (c k))
              (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk)))
        else 0) atTop (𝓝 (β * optJumpWeight uBar tBar i)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_ws_bar := (VectorMeasure.tendstoWeakStar_iff.mp h_ws) (c0SmulVec (χ i) pBar)
      rw [h_cut_bar i pBar, h_rhs] at h_ws_bar
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_ws_bar (ε / 2) (half_pos hε)
      have hM_pos : 0 < max M_tv 0 * (‖χ i‖ + 1) + 1 := by positivity
      obtain ⟨⟨N₂, hN₂_ge⟩, hN₂⟩ := Metric.tendsto_atTop.mp h_obs_dual
        ((ε / 2) / (max M_tv 0 * (‖χ i‖ + 1) + 1)) (by positivity)
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hM_tv
      refine ⟨max N₁ (max (max N₂ 1) N₃), fun k hk ↦ ?_⟩
      have hk1 : 1 ≤ k := (le_max_right N₂ 1).trans ((le_max_left _ N₃).trans
        ((le_max_right N₁ _).trans hk))
      simp only [hk1, ↓reduceDIte]
      let hT0_k := dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1
      let p_k := dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0_k
      have h_diff_c0 : c0SmulVec (χ i) p_k - c0SmulVec (χ i) pBar =
          c0SmulVec (χ i) (p_k - pBar) := by
        ext t; simp [c0SmulVec_apply, smul_sub]
      have h_term1 :
          |VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
            (c0SmulVec (χ i) (p_k - pBar))| < ε / 2 := by
        have h_op := (VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure).le_opNorm
          (c0SmulVec (χ i) (p_k - pBar))
        rw [VectorMeasure.norm_toC0Dual] at h_op
        have h_tv : ‖((A k).iterate hT (c k)).derivMeasure‖ ≤ max M_tv 0 :=
          (hN₃ k ((le_max_right _ N₃).trans ((le_max_right N₁ _).trans hk))).trans
            (le_max_left _ _)
        have h_pk : ‖p_k - pBar‖ < (ε / 2) / (max M_tv 0 * (‖χ i‖ + 1) + 1) := by
          have h2 := hN₂ ⟨k, hk1⟩ ((le_max_left N₂ 1).trans ((le_max_left _ N₃).trans
            ((le_max_right N₁ _).trans hk)))
          simpa only [dist_eq_norm] using h2
        calc |VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
              (c0SmulVec (χ i) (p_k - pBar))|
            ≤ ‖((A k).iterate hT (c k)).derivMeasure‖ * ‖c0SmulVec (χ i) (p_k - pBar)‖ := h_op
          _ ≤ max M_tv 0 * (‖χ i‖ * ‖p_k - pBar‖) :=
              mul_le_mul h_tv (norm_c0SmulVec_le _ _) (norm_nonneg _) (le_max_right _ _)
          _ ≤ (max M_tv 0 * (‖χ i‖ + 1) + 1) * ‖p_k - pBar‖ := by
              nlinarith [norm_nonneg (p_k - pBar), le_max_right M_tv 0]
          _ < (max M_tv 0 * (‖χ i‖ + 1) + 1) * ((ε / 2) / (max M_tv 0 * (‖χ i‖ + 1) + 1)) :=
              mul_lt_mul_of_pos_left h_pk hM_pos
          _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
      have h_term2 :
          |VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure (c0SmulVec (χ i) pBar) -
            β * optJumpWeight uBar tBar i| < ε / 2 := by
        simpa only [Real.dist_eq] using hN₁ k ((le_max_left _ _).trans hk)
      have h_lin : VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
            (c0SmulVec (χ i) p_k) - β * optJumpWeight uBar tBar i =
          VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
            (c0SmulVec (χ i) (p_k - pBar)) +
          (VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure (c0SmulVec (χ i) pBar) -
            β * optJumpWeight uBar tBar i) := by
        rw [← h_diff_c0, map_sub]; ring
      rw [Real.dist_eq, h_lin]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have h_scaled_lim : Tendsto (fun k ↦ β * localizedWeight (A k) tBar R i) atTop
        (𝓝 (β * optJumpWeight uBar tBar i)) := by
      refine h_pair_lim.congr' ?_
      filter_upwards [eventually_ge_atTop K_half] with k hk
      have hk1 : 1 ≤ k := hK_half_ge.trans hk
      simp only [hk1, ↓reduceDIte]
      rw [h_cut_loc i k hk, h_lhs k hk]
    simpa only [inv_mul_cancel_left₀ hβ.ne'] using h_scaled_lim.const_mul β⁻¹
  have h_ne_loc : ∀ i : Fin N, ∀ᶠ k in atTop, (localActiveIdx (A k) tBar R i).Nonempty := by
    intro i
    refine ((h_w_lim i).eventually (Ioi_mem_nhds (hμ_pos i))).mono fun k hk_pos ↦ ?_
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : localizedWeight (A k) tBar R i = 0 := by
      rw [localizedWeight_def, h_empty, Finset.sum_empty]
    linarith
  have h_tot_lim : Tendsto (fun k ↦ (A k).totalWeight) atTop (𝓝 ‖uBar.derivMeasure‖) := by
    have h_sum_lim : Tendsto (fun k ↦ ∑ i : Fin N, localizedWeight (A k) tBar R i) atTop
        (𝓝 (∑ i : Fin N, optJumpWeight uBar tBar i)) := by
      have h_aux : ∀ s : Finset (Fin N),
          Tendsto (fun k ↦ ∑ i ∈ s, localizedWeight (A k) tBar R i) atTop
            (𝓝 (∑ i ∈ s, optJumpWeight uBar tBar i)) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
        | cons a s ha ih => simpa only [Finset.sum_cons] using (h_w_lim a).add ih
      exact h_aux Finset.univ
    rw [← h_bar_norm] at h_sum_lim
    refine h_sum_lim.congr' ?_
    obtain ⟨K_full, _, hK_full⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff h_unbdd
      hL huBar hIsol hseq
    filter_upwards [eventually_ge_atTop K_full] with k hk
    obtain ⟨huniv, hdisj⟩ := hK_full k hk
    rw [ActiveSet.totalWeight_def, sum_over_active_eq_sum_localActiveIdx huniv hdisj]
    rfl
  exact ⟨h_ws_loc, h_w_lim, h_ne_loc, h_tot_lim⟩

end LocalizationPartition

end Papers.arxiv_2106_00633

end
