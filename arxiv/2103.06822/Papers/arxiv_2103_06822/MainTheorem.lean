module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2103_06822.ErrataCounterexamples

import Papers.arxiv_2103_06822.RectangleMassTransference
import Papers.arxiv_2103_06822.WeightCaseAnalysis

/-!
# Weighted Simultaneous Diophantine Approximation on $C^2$ Manifolds

This module completes the formalization under standard Lean axioms of the main theorem of Demi
Allen and Baowei Wang, *A note on weighted simultaneous Diophantine approximation on manifolds*
(`arXiv:2103.06822v1`, `\label{Conjecture W}`, Subsection 3.3 `\label{proof completion section}`).

Given an open nonempty domain $U \subseteq \mathbb{R}^d$ ($d \ge 1$) and a $C^2$ map
$f : U \to \mathbb{R}^m$ parameterizing the Monge manifold
$\mathcal{M} = \{(x, f(x)) : x \in U\} \subseteq \mathbb{R}^{d+m}$, together with positive weights
$\tau = (\tau_1, \dots, \tau_{d+m}) \in \mathbb{R}_{>0}^{d+m}$ satisfying
$\tau_1 \ge \dots \ge \tau_d \ge \max_{1 \le j \le m} \tau_{d+j}$ and
$\sum_{j=1}^m \tau_{d+j} < 1$, we establish:

1. **Supercritical & Critical Regimes (`1 ≤ ∑ k, τ k`)**:
   `Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold` proves
   $$\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) \ge
     \min_{1 \le i \le d} \left\{
       \frac{d + m + 1 + \sum_{k=i}^{d+m} (\tau_i - \tau_k)}{\tau_i + 1} - m \right\},$$
   proceeding via compact coordinate-cube localization inside $U$, Taylor manifold containment,
   full Lebesgue measure from the weighted Dirichlet theorem on $\mathcal{M}$, the Wang--Wu
   rectangle-to-rectangle Mass Transference Principle, Case 1 / Case 2 weight optimization, and
   right-hand continuity at the critical sum $\sum_{k=1}^{d+m} \tau_k = 1$.
2. **Subcritical & Critical Exact Dimension (`∑ k, τ k ≤ 1`) and Unconditional Form**:
   `Papers.«arxiv-2103.06822».dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one`
   proves $\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) = d$ whenever
   $\sum_{k=1}^{d+m} \tau_k \le 1$, and
   `Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim` proves
   $$\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) \ge
     \min\left\{d,\ \mathrm{manifoldApproxDimBound}(d, m, \tau)\right\}$$
   for all $\tau$ without any lower bound on $\sum_{k=1}^{d+m} \tau_k$.
3. **Curved-Manifold Specialization in Case 2**:
   `Papers.«arxiv-2103.06822».le_dimH_allenWangRegime_paraboloid3D` instantiates the main theorem
   on the curved paraboloid $f(x_1, x_2) = x_1^2 + x_2^2$ in $\mathbb{R}^3$ with weights
   $(4/5, 3/10, 1/4)$ strictly outside the Beresnevich--Levesley--Ward regime, yielding
   $\dim_{\mathrm{H}}(W_3(\tau) \cap \mathcal{M}) \ge 65 / 36$.

## Main declarations

- `Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold_of_one_lt_sum`
- `Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold`
- `Papers.«arxiv-2103.06822».dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one`
- `Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim`
- `Papers.«arxiv-2103.06822».le_dimH_allenWangRegime_paraboloid3D`

## Source correspondence

- `main.tex` (`arXiv:2103.06822v1`), Section 1
  `\label{Conjecture W}` (lines 238--243) and Subsection 3.3 `\label{proof completion section}`
  (lines 480--625).

## Formalization notes

In `\label{Conjecture W}`, Case 2 of Subsection 3.3 (`\label{K definition}`, line 538) selects
$1 \le K \le d$ with $\tau_K > (1 - \sum_{j=1}^m \tau_{d+j} - \sum_{k=K+1}^d \tau_k) / K$; at
$K = 1$ this requires $\sum_{k=1}^{d+m} \tau_k > 1$. When $\sum_{k=1}^{d+m} \tau_k < 1$, the
printed candidate minimum strictly exceeds $d = \dim_{\mathrm{H}} \mathcal{M}$
(`Papers.«arxiv-2103.06822».counterexample_conjectureW_sum_lt_one`). Under the standard Diophantine
condition $1 \le \sum_{k=1}^{d+m} \tau_k$, the exact formula holds
(`Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold`), while across all
weight sums the sharp capped bound $\min(d, \dots)$ holds unconditionally
(`Papers.«arxiv-2103.06822».le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim`).
-/

public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Compact Coordinate-Cube Localization in Open Subsets of $\mathbb{R}^d$ -/

private lemma exists_compact_convex_cube_subset_open {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ I : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact I ∧ Convex ℝ I ∧ (interior I).Nonempty ∧ I ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let δ : ℝ := r / (2 * (d : ℝ))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  let box : Set (Fin d → ℝ) := Set.Icc (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ)
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let I : Set (EuclideanSpace ℝ (Fin d)) := e '' box
  have hI_cpt : IsCompact I := isCompact_Icc.image e.continuous
  have hI_conv : Convex ℝ I := (convex_Icc _ _).linear_image e.toLinearMap
  have hI_int : (interior I).Nonempty := by
    have hx₀_box : x₀.ofLp ∈ interior box := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos] at hw
      exact ⟨fun i ↦ by
        have hwi : |w i - x₀.ofLp i| < δ := by simpa [Real.norm_eq_abs] using hw i
        dsimp only; linarith [(abs_lt.mp hwi).1],
      fun i ↦ by
        have hwi : |w i - x₀.ofLp i| < δ := by simpa [Real.norm_eq_abs] using hw i
        dsimp only; linarith [(abs_lt.mp hwi).2]⟩
    refine ⟨x₀, ?_⟩
    have himg_int : e '' interior box ⊆ interior I :=
      (e.toHomeomorph.image_interior box).le
    exact himg_int ⟨x₀.ofLp, hx₀_box, rfl⟩
  have hIU : I ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    refine hr_sub (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm]
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hsq : ‖(e w : EuclideanSpace ℝ (Fin d)) - x₀‖ ^ 2 ≤ ((d : ℝ) * δ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, ((e w : EuclideanSpace ℝ (Fin d)) - x₀) i ^ 2
          = ∑ i : Fin d, |w i - x₀ i| ^ 2 := by simp [e, sq_abs]
        _ ≤ ∑ _i : Fin d, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
            rw [abs_abs, abs_of_pos hδ_pos, abs_le]
            exact ⟨by linarith [hw.1 i], by linarith [hw.2 i]⟩
        _ = (d : ℝ) * δ ^ 2 := by simp
        _ ≤ (d : ℝ) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
        _ = ((d : ℝ) * δ) ^ 2 := by ring
    have hnorm : ‖(e w : EuclideanSpace ℝ (Fin d)) - x₀‖ ≤ (d : ℝ) * δ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hdδ : (d : ℝ) * δ = r / 2 := by
      dsimp only [δ]
      field_simp [hd_pos.ne']
    linarith
  exact ⟨I, hI_cpt, hI_conv, hI_int, hIU⟩

/-! ### Proof of the Main Theorem (`\label{Conjecture W}`) -/

/-- **Weighted simultaneous Diophantine approximation on $C^2$ manifolds (`1 < ∑ k, τ k` case)**:
under the hypotheses of `\label{Conjecture W}` with strict weight sum `1 < ∑ k, τ k`,
`ENNReal.ofReal (manifoldApproxDimBound d m τ) ≤ dimH (W_{d+m}(τ) ∩ M)`. -/
theorem le_dimH_weightedPowerApproxSet_inter_mongeManifold_of_one_lt_sum {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k) :
    ENNReal.ofReal (manifoldApproxDimBound d m τ) ≤
      dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) := by
  obtain ⟨I, hI_cpt, hI_conv, hI_int, hIU⟩ := exists_compact_convex_cube_subset_open hd hU hU_ne
  obtain ⟨c', hc'_pos, hsub_inter⟩ :=
    exists_pos_image_inter_manifoldBaseLimsup_subset hd hU hf hI_cpt hI_conv hIU
      hτ_pos hτ_anti hτ_dom
  obtain ⟨a, t, ha_gt, ht_nn, hat_eq, ha_cond, hdim_le⟩ :=
    exists_dirichlet_exponents_le_wangWuDim hd hτ_pos hτ_anti hτ_sum_codim hτ_sum_gt
  let N := manifoldResonantSet U f τ
  let c : ℝ := (4 : ℝ) ^ ((m : ℝ) / (d : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hI_inter_eq : I ∩ manifoldResonantApproxSet U N a c = manifoldResonantApproxSet I N a c := by
    rw [inter_manifoldResonantApproxSet, Set.inter_eq_self_of_subset_left hIU]
  have hI_null : MeasureTheory.volume (I \ manifoldResonantApproxSet I N a c) = 0 := by
    have hdiff_sub : I \ manifoldResonantApproxSet I N a c ⊆
        U \ manifoldResonantApproxSet U N a c := by
      rw [← hI_inter_eq]
      exact fun x ⟨hxI, hx_not⟩ ↦ ⟨hIU hxI, fun hxU ↦ hx_not ⟨hxI, hxU⟩⟩
    exact measure_mono_null hdiff_sub
      (volume_sdiff_manifoldResonantApproxSet_eq_zero hd hU hf hτ_pos hτ_sum_codim ha_gt ha_cond)
  have hW_eq : I ∩ manifoldBaseLimsup U f τ c' =
      manifoldResonantApproxSet I N (fun i ↦ a i + t i) c' := by
    have hexp : (fun i : Fin d ↦ τ (Fin.castAdd m i) + 1) = fun i ↦ a i + t i := by
      ext i; linarith [hat_eq i]
    rw [manifoldBaseLimsup_def, hexp, inter_manifoldResonantApproxSet,
      Set.inter_eq_self_of_subset_left hIU]
  have hdim_I : ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤
      dimH (I ∩ manifoldBaseLimsup U f τ c') := by
    rw [hW_eq]
    exact le_dimH_manifoldResonantApproxSet_of_volume_sdiff_eq_zero hd hI_int
      (fun _ hpq ↦ (mem_manifoldResonantSet_iff.mp hpq).1)
      (fun i ↦ zero_lt_one.trans (ha_gt i)) ht_nn hc_pos hc'_pos hI_null
  have hdim_embed : dimH ((fun x ↦ mongeEmbed x (f x)) '' (I ∩ manifoldBaseLimsup U f τ c')) =
      dimH (I ∩ manifoldBaseLimsup U f τ c') :=
    dimH_image_mongeEmbed_of_contDiffOn hU hf (Set.inter_subset_left.trans hIU)
  calc ENNReal.ofReal (manifoldApproxDimBound d m τ)
      ≤ ENNReal.ofReal (MeasureTheory.wangWuDim a t) := ENNReal.ofReal_le_ofReal hdim_le
    _ ≤ dimH (I ∩ manifoldBaseLimsup U f τ c') := hdim_I
    _ = dimH ((fun x ↦ mongeEmbed x (f x)) '' (I ∩ manifoldBaseLimsup U f τ c')) :=
        hdim_embed.symm
    _ ≤ dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) := dimH_mono hsub_inter

/-- **Allen--Wang Theorem (`\label{Conjecture W}`)** on weighted simultaneous Diophantine
approximation on $C^2$ manifolds: for any nonempty open $U \subseteq \mathbb{R}^d$ ($d \ge 1$),
$C^2$ map $f : U \to \mathbb{R}^m$ with Monge manifold
$\mathcal{M} = \{(x, f(x)) : x \in U\} \subseteq \mathbb{R}^{d+m}$, and weight vector
$\tau \in \mathbb{R}_{>0}^{d+m}$ satisfying
$\tau_1 \ge \dots \ge \tau_d \ge \max_{1 \le j \le m} \tau_{d+j}$,
$\sum_{j=1}^m \tau_{d+j} < 1$, and $1 \le \sum_{k=1}^{d+m} \tau_k$,
`ENNReal.ofReal (manifoldApproxDimBound d m τ) ≤ dimH (W_{d+m}(τ) ∩ M)`. -/
theorem le_dimH_weightedPowerApproxSet_inter_mongeManifold {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum : 1 ≤ ∑ k : Fin (d + m), τ k) :
    ENNReal.ofReal (manifoldApproxDimBound d m τ) ≤
      dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) := by
  have htend : Filter.Tendsto
      (fun η : ℝ ↦ ENNReal.ofReal (manifoldApproxDimBound d m (perturbFirstWeight τ η)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (ENNReal.ofReal (manifoldApproxDimBound d m τ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_manifoldApproxDimBound_add_first d m τ fun i ↦ by
        linarith [hτ_pos (Fin.castAdd m i)])
  refine le_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall ?_))
  intro η hη
  have hη_pos : 0 < η := hη
  have hle_τ : ∀ k, τ k ≤ perturbFirstWeight τ η k := fun k ↦ by
    rw [perturbFirstWeight_apply]
    split_ifs <;> linarith
  have hsub : weightedPowerApproxSet (d + m) (perturbFirstWeight τ η) ∩ mongeManifold U f ⊆
      weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f :=
    Set.inter_subset_inter_left _ (weightedPowerApproxSet_anti hle_τ)
  exact (le_dimH_weightedPowerApproxSet_inter_mongeManifold_of_one_lt_sum hd hU hU_ne hf
    (perturbFirstWeight_pos hτ_pos hη_pos.le)
    (antitone_perturbFirstWeight hτ_anti hη_pos.le)
    (perturbFirstWeight_natAdd_le_castAdd hd hτ_dom hη_pos.le)
    (sum_perturbFirstWeight_natAdd_lt_one hd hτ_sum_codim η)
    (one_lt_sum_perturbFirstWeight hd hτ_sum hη_pos)).trans (dimH_mono hsub)

private lemma manifoldApproxDimBound_eq_dim_of_sum_eq_one {d m : ℕ} (hd : 1 ≤ d)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hsum : ∑ k : Fin (d + m), τ k = 1) :
    manifoldApproxDimBound d m τ = (d : ℝ) := by
  refine le_antisymm
    (manifoldApproxDimBound_le_dim_of_one_le_sum hd
      (by linarith [hτ_pos (Fin.castAdd m ⟨0, hd⟩)]) hsum.ge) ?_
  rw [le_manifoldApproxDimBound_iff hd]
  intro i
  have hden_pos : 0 < τ (Fin.castAdd m i) + 1 := by linarith [hτ_pos (Fin.castAdd m i)]
  have hpart_le : (i.val : ℝ) * τ (Fin.castAdd m i) +
      (∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0) ≤
        ∑ k : Fin (d + m), τ k := by
    have hcnt : (∑ k : Fin (d + m), if k.val < i.val then τ (Fin.castAdd m i) else 0) =
        (i.val : ℝ) * τ (Fin.castAdd m i) := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun k : Fin (d + m) ↦ k.val < i.val)).card = i.val := by
        have hmap : Finset.map (Fin.castLEEmb (i.isLt.le.trans (Nat.le_add_right d m)))
            (Finset.univ : Finset (Fin i.val)) =
            Finset.univ.filter (fun k : Fin (d + m) ↦ k.val < i.val) := by
          ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply,
            Finset.mem_filter]
          exact ⟨by rintro ⟨j, rfl⟩; exact j.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, by ext; rfl⟩⟩
        rw [← hmap, Finset.card_map, Finset.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [← hcnt, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k.val < i.val
    · have hnot : ¬ i.val ≤ k.val := not_le.mpr hk
      simp only [hk, hnot, ↓reduceIte, add_zero]
      let j : Fin d := ⟨k.val, hk.trans i.isLt⟩
      have hjk : Fin.castAdd m j = k := by ext; rfl
      simpa only [hjk] using hτ_anti (show j ≤ i from hk.le)
    · simp [hk, not_lt.mp hk]
  have hdiff := manifoldApproxCandidate_sub_dim i hden_pos.ne'
  have hnn : 0 ≤ (1 - (i.val : ℝ) * τ (Fin.castAdd m i) -
      ∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0) / (τ (Fin.castAdd m i) + 1) :=
    div_nonneg (by linarith) hden_pos.le
  linarith

/-- In the subcritical and critical regimes `∑ k, τ k ≤ 1`, the intersection
`W_{d+m}(τ) ∩ M` achieves full manifold Hausdorff dimension `d`. -/
theorem dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_le : ∑ k : Fin (d + m), τ k ≤ 1) :
    dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) = (d : ℝ≥0∞) := by
  have hle : dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) ≤ (d : ℝ≥0∞) := by
    calc dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f)
        ≤ dimH (mongeManifold U f) := dimH_mono Set.inter_subset_right
      _ = (d : ℝ≥0∞) := dimH_mongeManifold_eq hU hU_ne hf
  refine le_antisymm hle ?_
  let η : ℝ := 1 - ∑ k : Fin (d + m), τ k
  have hη_nn : 0 ≤ η := sub_nonneg.mpr hτ_sum_le
  let τ₁ := perturbFirstWeight τ η
  have hsum₁ : ∑ k : Fin (d + m), τ₁ k = 1 := by
    have hdm : 0 < d + m := by omega
    have hcongr : ∑ k : Fin (d + m), τ₁ k =
        (∑ k : Fin (d + m), τ k) + ∑ k : Fin (d + m), if k = ⟨0, hdm⟩ then η else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [τ₁]; rw [perturbFirstWeight_apply]
      by_cases hk : k.val = 0
      · have hk' : k = ⟨0, hdm⟩ := Fin.ext hk
        simp [hk']
      · have hk' : k ≠ ⟨0, hdm⟩ := fun h ↦ hk (congrArg Fin.val h)
        simp [hk, hk']
    rw [hcongr, Finset.sum_ite_eq' Finset.univ (⟨0, hdm⟩ : Fin (d + m)) (fun _ ↦ η)]
    simp only [Finset.mem_univ, ↓reduceIte, η]; ring
  have hle_τ₁ : ∀ k, τ k ≤ τ₁ k := fun k ↦ by
    dsimp only [τ₁]; rw [perturbFirstWeight_apply]; split_ifs <;> linarith
  have hbound₁ := le_dimH_weightedPowerApproxSet_inter_mongeManifold hd hU hU_ne hf
    (perturbFirstWeight_pos hτ_pos hη_nn)
    (antitone_perturbFirstWeight hτ_anti hη_nn)
    (perturbFirstWeight_natAdd_le_castAdd hd hτ_dom hη_nn)
    (sum_perturbFirstWeight_natAdd_lt_one hd hτ_sum_codim η) hsum₁.ge
  rw [manifoldApproxDimBound_eq_dim_of_sum_eq_one hd
      (perturbFirstWeight_pos hτ_pos hη_nn) (antitone_perturbFirstWeight hτ_anti hη_nn) hsum₁,
    ENNReal.ofReal_natCast] at hbound₁
  exact hbound₁.trans
    (dimH_mono (Set.inter_subset_inter_left _ (weightedPowerApproxSet_anti hle_τ₁)))

/-- **Unconditional Allen--Wang Theorem across all positive weight vectors**: without any lower
bound on `∑ k, τ k`, `dimH (W_{d+m}(τ) ∩ M)` is bounded below by
`min (d : ℝ) (manifoldApproxDimBound d m τ)`. -/
theorem le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1) :
    ENNReal.ofReal (min (d : ℝ) (manifoldApproxDimBound d m τ)) ≤
      dimH (weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f) := by
  rcases le_or_gt 1 (∑ k : Fin (d + m), τ k) with hge | hlt
  · rw [min_eq_right (manifoldApproxDimBound_le_dim_of_one_le_sum hd
      (by linarith [hτ_pos (Fin.castAdd m ⟨0, hd⟩)]) hge)]
    exact le_dimH_weightedPowerApproxSet_inter_mongeManifold hd hU hU_ne hf
      hτ_pos hτ_anti hτ_dom hτ_sum_codim hge
  · rw [min_eq_left (dim_lt_manifoldApproxDimBound_of_sum_lt_one hd hτ_pos hτ_anti hlt).le,
      ENNReal.ofReal_natCast,
      dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one hd hU hU_ne hf
        hτ_pos hτ_anti hτ_dom hτ_sum_codim hlt.le]

/-- Concrete specialization of `le_dimH_weightedPowerApproxSet_inter_mongeManifold` to the curved
paraboloid `paraboloid3D` over `Metric.ball 0 1 ⊆ ℝ²` in Allen--Wang's strictly new Case 2 weight
regime `allenWangRegimeWeights = ![4/5, 3/10, 1/4]`, yielding Hausdorff dimension `≥ 65 / 36`. -/
theorem le_dimH_allenWangRegime_paraboloid3D :
    ENNReal.ofReal (65 / 36) ≤
      dimH (weightedPowerApproxSet (2 + 1) allenWangRegimeWeights ∩
        mongeManifold (Metric.ball 0 1) paraboloid3D) := by
  obtain ⟨hd, hU, hU_ne, hf, hpos, hanti, hdom, hcodim, hsum, -, -, -⟩ :=
    paraboloidManifold_caseTwo_witness
  have hmain := le_dimH_weightedPowerApproxSet_inter_mongeManifold hd hU hU_ne hf
    hpos hanti hdom hcodim hsum
  rwa [manifoldApproxDimBound_allenWangRegimeWeights_eq] at hmain

end Papers.arxiv_2103_06822
