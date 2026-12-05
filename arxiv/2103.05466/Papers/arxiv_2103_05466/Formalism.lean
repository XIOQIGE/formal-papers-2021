module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2103_05466.ConvexityAndBounds
public import Papers.arxiv_2103_05466.Spectrum
public import Papers.arxiv_2103_05466.SpectrumBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Mixed Multifractal Formalism (Section 5.1)

Differentiability and Legendre duality for $B_\xi$, validity of the mixed multifractal
formalism at differentiable points of $B_\xi$, and concrete benchmark verification on
$\lambda^1|_{\overline{B}(0, 1/2)}$ under standard Lean axioms:

1. **Gradient & Legendre duality**: coordinate nonnegativity of $-\nabla B_\xi(q)$ from
   antitonicity (`nonneg_neg_gradient_mixedPackingDim`), and exact Legendre conjugate evaluation
   `legendreConj_neg_gradient_eq` on subsets of `commonSupport μ ν` (and on `jointSupport μ ν`
   when component supports agree).
2. **Mixed multifractal formalism**: the exact-level measure bound
   (`mixedHausdorffMeasure_exactLevelSet_le_nu`), vanishing outside the exact level set on
   `commonSupport μ ν`, $\mathrm{supp}(\nu)$, and $S_\mu \cap S_\nu$ via the finiteness
   obstruction on $\mathrm{supp}(\nu) \setminus \mathrm{commonSupport}(\mu, \nu)$
   (`mixedHausdorffMeasure_commonSupport_sdiff_exactLevelSet_eq_zero`,
   `mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero`,
   `mixedHausdorffMeasure_inter_support_sdiff_exactLevelSet_eq_zero`), and the full formalism
   on `commonSupport μ ν`, under equal supports, and under `vectorSupport μ ⊆ ν.support`
   (`mixedMultifractalFormalism`, `mixedMultifractalFormalism_of_eq_support`,
   `mixedMultifractalFormalism_of_subset_support`).
3. **Non-vacuity benchmark**: joint verification of all formalism hypotheses on
   $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$ for arbitrary $k$ and $q \in \mathbb{R}^k$
   (`formalism_witness_volume_restrict`).

## Main declarations

- `nonneg_neg_gradient_mixedPackingDim`, `legendreConj_neg_gradient_eq`,
  `legendreConj_neg_gradient_eq_jointSupport`
- `mixedHausdorffMeasure_exactLevelSet_le_nu`,
  `mixedHausdorffMeasure_commonSupport_sdiff_exactLevelSet_eq_zero`,
  `mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero`,
  `mixedHausdorffMeasure_inter_support_sdiff_exactLevelSet_eq_zero`,
  `mixedMultifractalFormalism`, `mixedMultifractalFormalism_of_eq_support`,
  `mixedMultifractalFormalism_of_subset_support`
- `one_le_mixedHausdorffMeasure_const_volume_restrict`, `formalism_witness_volume_restrict`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): Section 5.1 (lines 1063--1111),
  `\label{lemme-1-formalisme}`, `\label{lemme-2-formalisme}`, and `\label{Formalisme-1}`.

## Formalization notes

- For `E = jointSupport μ ν` without `E ⊆ commonSupport μ ν`, `legendreConj_neg_gradient_eq`
  requires `E ⊆ commonSupport μ ν` (e.g. `∀ j, (μ j).support = ν.support`); for disjoint
  off-gauge supports ($k = 2$, $q = (2, -1/2)$), $B_\xi(S_\xi, \cdot)$ can vanish identically
  on a neighborhood of $q$ while taking negative values elsewhere.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Ratio, Besicovitch, and Weight Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ μ.support) (hr : 0 < r) : 0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)

private lemma prob_measure_support {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : μ μ.support = 1 := by
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (μ.support ∪ μ.supportᶜ) := by rw [union_compl_self, measure_univ]
    _ ≤ μ μ.support + μ μ.supportᶜ := measure_union_le _ _
    _ = μ μ.support := by rw [Measure.measure_compl_support, add_zero]

private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))

private lemma inner_single_right {k : ℕ} (γ : EuclideanSpace ℝ (Fin k)) (i : Fin k) (a : ℝ) :
    inner ℝ γ (EuclideanSpace.single i a) = γ.ofLp i * a := by
  simpa [mul_comm] using EuclideanSpace.inner_single_right i a γ

private lemma norm_single_one {k : ℕ} (j : Fin k) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp

private lemma eventually_ball_pos_lt_one {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν (Metric.ball x r) ∧ ν (Metric.ball x r) < 1 := by
  obtain ⟨δ, hδ, hlt⟩ := hν.measure_ball_lt_one_eventually
  exact eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
    ⟨δ, hδ, fun y hy hy0 ↦ ⟨measure_ball_pos_of_mem_support hx hy0,
      hlt y hy0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy) x⟩⟩

private lemma ball_rpow_le_of_relDimRatio_lt {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r c : ℝ}
    (hc : 0 < c) (hν0 : 0 < ν (Metric.ball x r)) (hν1 : ν (Metric.ball x r) < 1)
    (hlt : relDimRatio μ ν x r < ENNReal.ofReal c) :
    (ν (Metric.ball x r)) ^ c ≤ μ (Metric.ball x r) := by
  have hνt : ν (Metric.ball x r) ≠ ⊤ := (hν1.trans ENNReal.one_lt_top).ne
  have hν_pos : 0 < (ν (Metric.ball x r)).toReal := ENNReal.toReal_pos hν0.ne' hνt
  have hν_lt : (ν (Metric.ball x r)).toReal < 1 :=
    (ENNReal.toReal_lt_toReal hνt ENNReal.one_ne_top).mpr hν1
  have hlogν_neg : Real.log (ν (Metric.ball x r)).toReal < 0 := Real.log_neg hν_pos hν_lt
  have hnot : ¬ (ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r)) := by
    push Not; exact ⟨hν0.ne', hν1⟩
  rcases eq_or_ne (μ (Metric.ball x r)) 0 with hμ0 | hμ0
  · simp [relDimRatio_def, hμ0] at hlt
  rcases eq_or_ne (μ (Metric.ball x r)) ⊤ with hμtop | hμtop
  · simp [hμtop]
  have hμ_pos : 0 < (μ (Metric.ball x r)).toReal := ENNReal.toReal_pos hμ0 hμtop
  rw [relDimRatio_def, ite_eq_right hμ0, ite_eq_right hμtop, ite_eq_right hnot] at hlt
  rcases lt_or_ge 1 (μ (Metric.ball x r)) with hμ1 | _
  · exact (ENNReal.rpow_le_one (hν1.le) hc.le).trans hμ1.le
  · have hratio : Real.log (μ (Metric.ball x r)).toReal /
        Real.log (ν (Metric.ball x r)).toReal < c := by
      by_contra hge; push Not at hge; exact hlt.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hlog_le : Real.log ((ν (Metric.ball x r)).toReal ^ c) ≤
        Real.log (μ (Metric.ball x r)).toReal := by
      rw [Real.log_rpow hν_pos]; exact ((div_lt_iff_of_neg hlogν_neg).mp hratio).le
    rw [← ENNReal.ofReal_toReal hνt, ENNReal.ofReal_rpow_of_pos hν_pos,
      ← ENNReal.ofReal_toReal hμtop, ENNReal.ofReal_le_ofReal_iff hμ_pos.le]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hν_pos c) hμ_pos).mp hlog_le

private lemma le_ball_rpow_of_lt_relDimRatio {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ (Fin d)} {r c : ℝ}
    (hν0 : 0 < ν (Metric.ball x r)) (hν1 : ν (Metric.ball x r) < 1)
    (hlt : ENNReal.ofReal c < relDimRatio μ ν x r) :
    μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c := by
  have hνt : ν (Metric.ball x r) ≠ ⊤ := (hν1.trans ENNReal.one_lt_top).ne
  have hν_pos : 0 < (ν (Metric.ball x r)).toReal := ENNReal.toReal_pos hν0.ne' hνt
  have hν_lt : (ν (Metric.ball x r)).toReal < 1 :=
    (ENNReal.toReal_lt_toReal hνt ENNReal.one_ne_top).mpr hν1
  have hlogν_neg : Real.log (ν (Metric.ball x r)).toReal < 0 := Real.log_neg hν_pos hν_lt
  have hnot : ¬ (ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r)) := by
    push Not; exact ⟨hν0.ne', hν1⟩
  rcases eq_or_ne (μ (Metric.ball x r)) 0 with hμ0 | hμ0
  · simp [hμ0]
  have hμtop : μ (Metric.ball x r) ≠ ⊤ :=
    ((prob_le_one : μ _ ≤ 1).trans_lt ENNReal.one_lt_top).ne
  have hμ_pos : 0 < (μ (Metric.ball x r)).toReal := ENNReal.toReal_pos hμ0 hμtop
  rw [relDimRatio_def, ite_eq_right hμ0, ite_eq_right hμtop, ite_eq_right hnot] at hlt
  have hc_lt : c < Real.log (μ (Metric.ball x r)).toReal /
      Real.log (ν (Metric.ball x r)).toReal := by
    by_contra hle; push Not at hle; exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hlog_le : Real.log (μ (Metric.ball x r)).toReal ≤
      Real.log ((ν (Metric.ball x r)).toReal ^ c) := by
    rw [Real.log_rpow hν_pos]; exact ((lt_div_iff_of_neg hlogν_neg).mp hc_lt).le
  rw [← ENNReal.ofReal_toReal hνt, ENNReal.ofReal_rpow_of_pos hν_pos,
    ← ENNReal.ofReal_toReal hμtop,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hν_pos.le c)]
  exact (Real.log_le_log_iff hμ_pos (Real.rpow_pos_of_pos hν_pos c)).mp hlog_le

private lemma mixedHausdorffMeasure_eq_zero_of_besicovitch_weight {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q q' : EuclideanSpace ℝ (Fin k)) (t t' : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (hpack0 : mixedPackingMeasure μ ν q' t' E = 0)
    (hstep : ∀ η : ℝ, 0 < η → ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ 2 * r < η ∧
      mixedBallWeight μ ν q t x r ≤ mixedBallWeight μ ν q' t' x r) :
    mixedHausdorffMeasure μ ν q t E = 0 := by
  classical
  refine le_antisymm (iSup₂_le fun F hFE ↦ ?_) zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  let N : ℝ≥0∞ := (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)
  have hN_ne_top : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpiece : ∀ u : Set (EuclideanSpace ℝ (Fin d)),
      mixedHausdorffPre μ ν q t (F ∩ u) ≤ N * mixedPackingPre μ ν q' t' u := fun u ↦ by
    refine iSup₂_le fun η₁ hη₁ ↦ ?_
    have : Nonempty {η₂ : ℝ // 0 < η₂} := ⟨⟨1, zero_lt_one⟩⟩
    rw [mixedPackingPre_def, iInf_subtype',
      ENNReal.mul_iInf (fun htop _ ↦ (hN_ne_top htop).elim)]
    refine le_iInf fun ⟨η₂, hη₂⟩ ↦ ?_
    let η : ℝ := min η₁ η₂
    have hη : 0 < η := lt_min hη₁ hη₂
    have hex : ∀ x : EuclideanSpace ℝ (Fin d),
        ∃ r : ℝ, x ∈ F ∩ u → 0 < r ∧ 2 * r < η ∧
          mixedBallWeight μ ν q t x r ≤ mixedBallWeight μ ν q' t' x r := fun x ↦ by
      by_cases hx : x ∈ F ∩ u
      · obtain ⟨r, hr1, hr2, hr3⟩ := hstep η hη x (hFE hx.1); exact ⟨r, fun _ ↦ ⟨hr1, hr2, hr3⟩⟩
      · exact ⟨1, fun h ↦ (hx h).elim⟩
    choose r hr using hex
    obtain ⟨S, cx, cr, hpack, hrad, _, _, hinf⟩ :=
      iInf_isCenteredCovering_le_besicovitch_sum (F ∩ u) r hη
        (fun x hx ↦ ⟨(hr x hx).1, (hr x hx).2.1⟩) (mixedBallWeight μ ν q t)
    have hpre_le : mixedHausdorffPreAux μ ν q t η (F ∩ u) ≤
        N * mixedPackingPreAux μ ν q' t' η₂ u := by
      refine hinf.trans ?_
      calc ∑ m : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))),
              ∑' i : S m, mixedBallWeight μ ν q t (cx m i) (cr m i)
          ≤ ∑ m : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))),
              ∑' i : S m, mixedBallWeight μ ν q' t' (cx m i) (cr m i) := by
            refine Finset.sum_le_sum fun m _ ↦ tsum_le_tsum fun i ↦ ?_
            rw [hrad m i.1 i.2]; exact (hr (cx m i.1) ((hpack m).1 i.1 i.2).1).2.2
        _ ≤ ∑ _ : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))),
              mixedPackingPreAux μ ν q' t' η₂ u :=
            Finset.sum_le_sum fun m _ ↦ le_iSup₂_of_le (S m) (cx m) <| le_iSup₂_of_le (cr m)
              (((hpack m).mono_set inter_subset_right).mono_eps (min_le_right _ _)) le_rfl
        _ = N * mixedPackingPreAux μ ν q' t' η₂ u := by
            simp [N, Finset.sum_const, nsmul_eq_mul]
    exact (mixedHausdorffPreAux_anti_eps μ ν q t (min_le_left η₁ η₂) (F ∩ u)).trans hpre_le
  by_cases hN0 : N = 0
  · have hcov_lt : mixedPackingMeasure μ ν q' t' E < 1 := by rw [hpack0]; exact zero_lt_one
    rw [mixedPackingMeasure_def, iInf_lt_iff] at hcov_lt
    obtain ⟨u, hcov_lt⟩ := hcov_lt; rw [iInf_lt_iff] at hcov_lt
    obtain ⟨hEu, _⟩ := hcov_lt
    calc mixedHausdorffPre μ ν q t F
        ≤ ∑' n, mixedHausdorffPre μ ν q t (F ∩ u n) :=
          mixedHausdorffPre_le_tsum_inter μ ν q t (hFE.trans hEu)
      _ ≤ ∑' n, N * mixedPackingPre μ ν q' t' (u n) := tsum_le_tsum fun n ↦ hpiece (u n)
      _ = 0 := by simp [hN0]
      _ ≤ (δ : ℝ≥0∞) := zero_le
  · have hcov_lt : mixedPackingMeasure μ ν q' t' E < (δ : ℝ≥0∞) / N := by
      rw [hpack0]; exact ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' hN_ne_top
    rw [mixedPackingMeasure_def, iInf_lt_iff] at hcov_lt
    obtain ⟨u, hcov_lt⟩ := hcov_lt; rw [iInf_lt_iff] at hcov_lt
    obtain ⟨hEu, hu_sum⟩ := hcov_lt
    calc mixedHausdorffPre μ ν q t F
        ≤ ∑' n, mixedHausdorffPre μ ν q t (F ∩ u n) :=
          mixedHausdorffPre_le_tsum_inter μ ν q t (hFE.trans hEu)
      _ ≤ ∑' n, N * mixedPackingPre μ ν q' t' (u n) := tsum_le_tsum fun n ↦ hpiece (u n)
      _ = N * ∑' n, mixedPackingPre μ ν q' t' (u n) := ENNReal.tsum_mul_left
      _ ≤ N * ((δ : ℝ≥0∞) / N) := mul_le_mul' le_rfl hu_sum.le
      _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel hN0 hN_ne_top

private lemma mixedHausdorffMeasure_le_sum_fin {d k m : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} {F : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ ⋃ j, F j) (h0 : ∀ j, mixedHausdorffMeasure μ ν q t (F j) = 0) :
    mixedHausdorffMeasure μ ν q t E = 0 := by
  let G : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ if h : n < m then F ⟨n, h⟩ else ∅
  have hEG : E ⊆ ⋃ n, G n := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hEF hx); exact mem_iUnion.mpr ⟨j.1, by simp [G, j.isLt, hj]⟩
  have hG0 : ∀ n, mixedHausdorffMeasure μ ν q t (G n) = 0 := fun n ↦ by
    dsimp [G]; split_ifs with h
    · exact h0 ⟨n, h⟩
    · exact mixedHausdorffMeasure_empty μ ν q t
  exact le_antisymm
    ((mixedHausdorffMeasure_le_tsum_of_subset_iUnion μ ν q t hEG).trans_eq (by simp [hG0])) zero_le

private lemma ereal_add_le_of_forall_pos {d₀ : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) ≤ d₀) : (c : EReal) ≤ d₀ := by
  induction d₀ using EReal.rec with
  | bot => exact (not_le.mpr (EReal.bot_lt_coe (c - 1)) (h 1 zero_lt_one)).elim
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (h ε hε)])
  | top => exact le_top

/-! ### Gradient Nonnegativity and Legendre Duality for $B_\xi$ -/

section GradientAndLegendre

/-- Coordinatewise nonnegativity of $-\nabla B_\xi(E, q)$ at any differentiable point $q$ in a
finite neighborhood of $B_\xi(E, \cdot)$, deduced from coordinatewise antitonicity of
`mixedPackingDim`. -/
theorem nonneg_neg_gradient_mixedPackingDim {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ᶠ p in 𝓝 q, mixedPackingDim μ ν p E ≠ ⊤ ∧ mixedPackingDim μ ν p E ≠ ⊥)
    (hdif : DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ ν p E).toReal) q) (j : Fin k) :
    0 ≤ (-gradient (fun p ↦ (mixedPackingDim μ ν p E).toReal) q).ofLp j := by
  let _ : IsProbabilityMeasure ν := ‹IsProbabilityMeasure ν›
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun p ↦ (mixedPackingDim μ ν p E).toReal
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  have hq_fin := hfin.self_of_nhds
  have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hdif.hasGradientAt
  have hle_zero : (gradient f q).ofLp j ≤ 0 := by
    refine le_of_forall_pos_le_add fun c hc ↦ ?_; rw [zero_add]
    have hq_shift : ∀ᶠ t : ℝ in 𝓝 0,
        mixedPackingDim μ ν (q + t • e) E ≠ ⊤ ∧ mixedPackingDim μ ν (q + t • e) E ≠ ⊥ := by
      have hcont : Continuous (fun t : ℝ ↦ q + t • e) := by fun_prop
      have htd : Tendsto (fun t : ℝ ↦ q + t • e) (𝓝 0) (𝓝 q) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact htd.eventually hfin
    have hbd_shift : ∀ᶠ t : ℝ in 𝓝 0,
        ‖f (q + t • e) - f q - inner ℝ (gradient f q) (t • e)‖ ≤ c * ‖t • e‖ := by
      have hcont : Continuous (fun t : ℝ ↦ t • e) := by fun_prop
      have htd : Tendsto (fun t : ℝ ↦ t • e) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact htd.eventually (ho.bound hc)
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (hq_shift.and hbd_shift)
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    obtain ⟨hfin_t, hbd_t⟩ := hmem (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ)
    have hq_le : ∀ i : Fin k, q.ofLp i ≤ (q + t • e).ofLp i := fun i ↦ by
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        e, PiLp.single_apply]
      split_ifs <;> linarith
    have hanti : f (q + t • e) ≤ f q := by
      have hdim := mixedPackingDim_anti_q μ ν hq_le E
      rwa [← EReal.coe_toReal hfin_t.1 hfin_t.2, ← EReal.coe_toReal hq_fin.1 hq_fin.2,
        EReal.coe_le_coe_iff] at hdim
    rw [inner_smul_right, inner_single_right, mul_one, norm_smul,
      Real.norm_of_nonneg ht_pos.le, norm_single_one, mul_one] at hbd_t
    have habs := abs_le.mp (by simpa only [Real.norm_eq_abs] using hbd_t)
    exact (mul_le_mul_iff_right₀ ht_pos).mp (by linarith)
  simpa using neg_nonneg.mpr hle_zero

/-- Exact Legendre conjugate evaluation $B_\xi(E, \cdot)^*(-\nabla B_\xi(E, q)) =
\langle -\nabla B_\xi(E, q), q \rangle + B_\xi(E, q)$ on
$E \subseteq \mathrm{commonSupport}(\mu, \nu)$ at differentiable points in a finite
neighborhood. -/
theorem legendreConj_neg_gradient_eq {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν)
    (hfin : ∀ᶠ p in 𝓝 q, mixedPackingDim μ ν p E ≠ ⊤ ∧ mixedPackingDim μ ν p E ≠ ⊥)
    (hdif : DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ ν p E).toReal) q) :
    legendreConj (fun p ↦ mixedPackingDim μ ν p E)
      (-gradient (fun p ↦ (mixedPackingDim μ ν p E).toReal) q) =
      ((inner ℝ (-gradient (fun p ↦ (mixedPackingDim μ ν p E).toReal) q) q +
        (mixedPackingDim μ ν q E).toReal : ℝ) : EReal) := by
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun p ↦ (mixedPackingDim μ ν p E).toReal
  let α : EuclideanSpace ℝ (Fin k) := -gradient f q
  have hq_fin := hfin.self_of_nhds
  have hq_eq : mixedPackingDim μ ν q E = (f q : EReal) :=
    (EReal.coe_toReal hq_fin.1 hq_fin.2).symm
  refine le_antisymm ?_ ?_
  · rw [legendreConj_def]
    refine (iInf_le (fun p ↦ ((inner ℝ α p : ℝ) : EReal) + mixedPackingDim μ ν p E) q).trans_eq
      ?_
    rw [hq_eq, EReal.toReal_coe, ← EReal.coe_add]
  · rw [legendreConj_def]; refine le_iInf fun p ↦ ?_
    induction hp_dim : mixedPackingDim μ ν p E using EReal.rec with
    | top => rw [EReal.coe_add_top]; exact le_top
    | bot =>
      have hconv_fin : ∀ᶠ l : ℝ in 𝓝 0,
          mixedPackingDim μ ν (l • p + (1 - l) • q) E ≠ ⊤ ∧
          mixedPackingDim μ ν (l • p + (1 - l) • q) E ≠ ⊥ := by
        have hcont : Continuous (fun l : ℝ ↦ l • p + (1 - l) • q) := by fun_prop
        have htd : Tendsto (fun l : ℝ ↦ l • p + (1 - l) • q) (𝓝 0) (𝓝 q) := by
          simpa using hcont.tendsto (0 : ℝ)
        exact htd.eventually hfin
      obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp hconv_fin
      let l : ℝ := min (1 / 2) (δ / 2)
      have hl0 : 0 < l := lt_min (by norm_num) (half_pos hδ)
      have hl1 : l < 1 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨hl_top, hl_bot⟩ := hmem (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hl0]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ))
      let y := l • p + (1 - l) • q
      let s : ℝ := (f y - 1 - (1 - l) * (f q + 1)) / l
      have hconv := mixedPackingDim_convex_le μ ν hν hl0 hl1 hE
        (hp_dim ▸ EReal.bot_lt_coe s)
        (hq_eq ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one (f q)))
      rw [← EReal.coe_toReal hl_top hl_bot, EReal.coe_le_coe_iff] at hconv
      have heq : l * s + (1 - l) * (f q + 1) = f y - 1 := by
        dsimp [s]; field_simp [hl0.ne']; ring
      change f y ≤ l * s + (1 - l) * (f q + 1) at hconv
      rw [heq] at hconv; exact absurd hconv (by linarith)
    | coe v =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hdif.hasGradientAt
      have hsub : inner ℝ (gradient f q) (p - q) ≤ v - f q := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let c : ℝ := ε / (2 * (‖p - q‖ + 1))
        have hc : 0 < c := div_pos hε (by positivity)
        have hfin_l : ∀ᶠ l : ℝ in 𝓝 0,
            mixedPackingDim μ ν (q + l • (p - q)) E ≠ ⊤ ∧
            mixedPackingDim μ ν (q + l • (p - q)) E ≠ ⊥ := by
          have hcont : Continuous (fun l : ℝ ↦ q + l • (p - q)) := by fun_prop
          have htd : Tendsto (fun l : ℝ ↦ q + l • (p - q)) (𝓝 0) (𝓝 q) := by
            simpa using hcont.tendsto (0 : ℝ)
          exact htd.eventually hfin
        have hbd_l : ∀ᶠ l : ℝ in 𝓝 0,
            ‖f (q + l • (p - q)) - f q - inner ℝ (gradient f q) (l • (p - q))‖ ≤
              c * ‖l • (p - q)‖ := by
          have hcont : Continuous (fun l : ℝ ↦ l • (p - q)) := by fun_prop
          have htd : Tendsto (fun l : ℝ ↦ l • (p - q)) (𝓝 0) (𝓝 0) := by
            simpa using hcont.tendsto (0 : ℝ)
          exact htd.eventually (ho.bound hc)
        obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (hfin_l.and hbd_l)
        let l : ℝ := min (1 / 2) (min (δ / 2) (ε / 2))
        have hl0 : 0 < l := lt_min (by norm_num) (lt_min (half_pos hδ) (half_pos hε))
        have hl1 : l < 1 := (min_le_left _ _).trans_lt (by norm_num)
        obtain ⟨hfin_y, hbd_y⟩ := hmem (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hl0]
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
        have hline_eq : l • p + (1 - l) • q = q + l • (p - q) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have hconv := mixedPackingDim_convex_le μ ν hν hl0 hl1 hE
          (hp_dim ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right v (sq_pos_of_pos hl0)))
          (hq_eq ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right (f q) (sq_pos_of_pos hl0)))
        rw [hline_eq, ← EReal.coe_toReal hfin_y.1 hfin_y.2, EReal.coe_le_coe_iff] at hconv
        change f (q + l • (p - q)) ≤ l * (v + l ^ 2) + (1 - l) * (f q + l ^ 2) at hconv
        have hbd_abs := abs_le.mp (by simpa only [Real.norm_eq_abs] using hbd_y)
        rw [inner_smul_right, norm_smul, Real.norm_of_nonneg hl0.le] at hbd_abs
        have hdiv : inner ℝ (gradient f q) (p - q) ≤ v - f q + l + c * ‖p - q‖ := by
          have hmul : l * inner ℝ (gradient f q) (p - q) ≤
              l * (v - f q + l + c * ‖p - q‖) := by
            linarith [hbd_abs.1, show l * (v - f q + l + c * ‖p - q‖) =
              l * (v - f q) + l ^ 2 + l * (c * ‖p - q‖) by ring]
          exact (mul_le_mul_iff_right₀ hl0).mp hmul
        have hl_eps : l ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hc_eps : c * ‖p - q‖ ≤ ε / 2 := by
          dsimp [c]
          have hden : (0 : ℝ) < ‖p - q‖ + 1 := by positivity
          calc (ε / (2 * (‖p - q‖ + 1))) * ‖p - q‖
              ≤ (ε / (2 * (‖p - q‖ + 1))) * (‖p - q‖ + 1) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
            _ = ε / 2 := by
                rw [div_mul_eq_mul_div, mul_comm 2 (‖p - q‖ + 1), mul_comm ε (‖p - q‖ + 1),
                  mul_div_mul_left _ _ hden.ne']
        linarith
      have halp : inner ℝ α (p - q) = -inner ℝ (gradient f q) (p - q) := by
        simp [α, inner_neg_left]
      rw [inner_sub_right] at halp; linarith

/-- Specialization of `legendreConj_neg_gradient_eq` to $S_\xi = \mathrm{jointSupport}(\mu, \nu)$
when all component supports agree with $\mathrm{supp}(\nu)$. -/
theorem legendreConj_neg_gradient_eq_jointSupport {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    (hsup : ∀ j, (μ j).support = ν.support) {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) :
    legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν))
      (-gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) =
      ((inner ℝ (-gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) q +
        (mixedPackingDim μ ν q (jointSupport μ ν)).toReal : ℝ) : EReal) := by
  refine legendreConj_neg_gradient_eq μ ν hν (fun x hx ↦ ?_) hfin hdif
  have hxν : x ∈ ν.support := by
    rcases mem_jointSupport_iff.mp hx with hμ | hνx
    · obtain ⟨j, hj⟩ := mem_vectorSupport_iff.mp hμ; rwa [← hsup j]
    · exact hνx
  exact mem_commonSupport_iff.mpr ⟨fun j ↦ (hsup j).symm ▸ hxν, hxν⟩

end GradientAndLegendre

/-! ### Mixed Multifractal Formalism (Section 5.1) -/

section Formalism

private lemma shift_mixedPackingMeasure_eq_zero {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (j : Fin k) {sg β : ℝ} (hsg : sg = 1 ∨ sg = -1)
    (hβ : sg * β < sg * (-gradient
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q).ofLp j) :
    let B_q := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
    ∃ ε : ℝ, 0 < ε ∧ mixedPackingMeasure μ ν (q + (sg * ε) • EuclideanSpace.single j (1 : ℝ))
      (B_q - sg * ε * β) (commonSupport μ ν) = 0 := by
  intro B_q
  let f : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal
  let α := -gradient f q
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hdif.hasGradientAt
  let c : ℝ := (sg * α.ofLp j - sg * β) / 2
  have hβ' : sg * β < sg * α.ofLp j := hβ
  have hc : 0 < c := by dsimp [c]; linarith
  have hq_shift : ∀ᶠ ε : ℝ in 𝓝 0,
      mixedPackingDim μ ν (q + (sg * ε) • e) (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν (q + (sg * ε) • e) (jointSupport μ ν) ≠ ⊥ := by
    have hcont : Continuous (fun ε : ℝ ↦ q + (sg * ε) • e) := by fun_prop
    have htd : Tendsto (fun ε : ℝ ↦ q + (sg * ε) • e) (𝓝 0) (𝓝 q) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact htd.eventually hfin
  have hbd_shift : ∀ᶠ ε : ℝ in 𝓝 0,
      ‖f (q + (sg * ε) • e) - f q - inner ℝ (gradient f q) ((sg * ε) • e)‖ ≤
        c * ‖(sg * ε) • e‖ := by
    have hcont : Continuous (fun ε : ℝ ↦ (sg * ε) • e) := by fun_prop
    have htd : Tendsto (fun ε : ℝ ↦ (sg * ε) • e) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact htd.eventually (ho.bound hc)
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (hq_shift.and hbd_shift)
  let ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ
  obtain ⟨hfin_ε, hbd_ε⟩ := hmem (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ)
  have hinner : inner ℝ (gradient f q) ((sg * ε) • e) = -(sg * ε * α.ofLp j) := by
    rw [inner_smul_right, inner_single_right, mul_one]
    have hneg : (gradient f q).ofLp j = -α.ofLp j := by simp [α, f]
    rw [hneg]; ring
  have hnorm : ‖(sg * ε) • e‖ = ε := by
    have hsg_abs : |sg| = 1 := hsg.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hsg_abs, abs_of_pos hε, one_mul,
      norm_single_one, mul_one]
  rw [hinner, hnorm] at hbd_ε
  have habs := abs_le.mp (by simpa only [Real.norm_eq_abs] using hbd_ε)
  have hlt_dim : mixedPackingDim μ ν (q + (sg * ε) • e) (jointSupport μ ν) <
      ((B_q - sg * ε * β : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hfin_ε.1 hfin_ε.2, EReal.coe_lt_coe_iff]
    have hBq : f q = B_q := rfl
    have hcalc : - (sg * ε * α.ofLp j) + c * ε < -(sg * ε * β) := by
      have : c * ε = (sg * α.ofLp j - sg * β) * ε / 2 := by dsimp [c]; ring
      nlinarith
    linarith [habs.2]
  exact ⟨ε, hε, nonpos_iff_eq_zero.mp ((mixedPackingMeasure_mono μ ν _ _
    (commonSupport_subset_jointSupport μ ν)).trans_eq
    (mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν _ hν hlt_dim))⟩

private lemma mixedBallWeight_shift_le {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) (j : Fin k)
    (δ₁ δ₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ commonSupport μ ν)
    {r : ℝ} (hr : 0 < r)
    (hpow : (μ j (Metric.ball x r)) ^ (-δ₁) ≤ (ν (Metric.ball x r)) ^ (-δ₂)) :
    mixedBallWeight μ ν q t x r ≤
      mixedBallWeight μ ν (q + δ₁ • EuclideanSpace.single j (1 : ℝ)) (t - δ₂) x r := by
  obtain ⟨hxμ, hxν⟩ := mem_commonSupport_iff.mp hx
  have hμ0 : μ j (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support (hxμ j) hr).ne'
  have hμtop : μ j (Metric.ball x r) ≠ ⊤ :=
    ((prob_le_one : μ j _ ≤ 1).trans_lt ENNReal.one_lt_top).ne
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hxν hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  rw [mixedBallWeight_def, mixedBallWeight_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : (∏ i ∈ Finset.univ.erase j, (μ i (Metric.ball x r)) ^ (q.ofLp i)) =
      ∏ i ∈ Finset.univ.erase j, (μ i (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [e, (Finset.mem_erase.mp hi).1]
  have hj_split : (μ j (Metric.ball x r)) ^ (q.ofLp j) =
      (μ j (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp j) * (μ j (Metric.ball x r)) ^ (-δ₁) := by
    rw [← ENNReal.rpow_add _ _ hμ0 hμtop]; simp [e]
  have hν_split : (ν (Metric.ball x r)) ^ (t - δ₂) =
      (ν (Metric.ball x r)) ^ t * (ν (Metric.ball x r)) ^ (-δ₂) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hν0 hνtop]
  rw [hrest, hj_split, hν_split]
  calc ((μ j (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp j) * (μ j (Metric.ball x r)) ^ (-δ₁) *
          ∏ i ∈ Finset.univ.erase j, (μ i (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp i)) *
          (ν (Metric.ball x r)) ^ t
      = ((μ j (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp j) *
          ∏ i ∈ Finset.univ.erase j, (μ i (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp i)) *
          ((ν (Metric.ball x r)) ^ t * (μ j (Metric.ball x r)) ^ (-δ₁)) := by ring
    _ ≤ ((μ j (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp j) *
          ∏ i ∈ Finset.univ.erase j, (μ i (Metric.ball x r)) ^ ((q + δ₁ • e).ofLp i)) *
          ((ν (Metric.ball x r)) ^ t * (ν (Metric.ball x r)) ^ (-δ₂)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)

/-- Mixed Hausdorff measure upper bound on $E_\xi(-\nabla B_\xi(q))$ in terms of the $\nu$-gauge
Hausdorff measure. -/
theorem mixedHausdorffMeasure_exactLevelSet_le_nu {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    {η : ℝ} (hη : 0 < η) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    let B_q := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
    mixedHausdorffMeasure μ ν q B_q (exactLevelSet μ ν α) ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ α q + B_q - (k : ℝ) * η) (exactLevelSet μ ν α) := by
  intro α B_q
  have hα : ∀ j, 0 ≤ α.ofLp j := nonneg_neg_gradient_mixedPackingDim μ ν hfin hdif
  have hsub : exactLevelSet μ ν α ⊆ relLevelSet μ ν α := by rw [exactLevelSet_eq_relLevelSet]
  exact mixedHausdorffMeasure_le_nu_of_subset_relLevelSet μ ν hν hα q B_q hη
    (measurableSet_exactLevelSet μ ν hν α) hsub

/-- Vanishing of $\mathcal{H}_\xi^{q, B_\xi(q)}$ on the complement of
$E_\xi(-\nabla B_\xi(q))$ inside $\mathrm{commonSupport}(\mu, \nu)$. -/
theorem mixedHausdorffMeasure_commonSupport_sdiff_exactLevelSet_eq_zero {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    let B_q := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
    mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν \ exactLevelSet μ ν α) = 0 := by
  intro α B_q
  have hα_nonneg : ∀ j, 0 ≤ α.ofLp j := nonneg_neg_gradient_mixedPackingDim μ ν hfin hdif
  let A_low : Fin k → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j N ↦
    {x ∈ commonSupport μ ν | 0 < α.ofLp j - 1 / (N + 1 : ℝ) ∧
      relLowerDim (μ j) ν x < ENNReal.ofReal (α.ofLp j - 1 / (N + 1 : ℝ))}
  let A_upp : Fin k → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j N ↦
    {x ∈ commonSupport μ ν | ENNReal.ofReal (α.ofLp j + 1 / (N + 1 : ℝ)) < relUpperDim (μ j) ν x}
  have hcover : commonSupport μ ν \ exactLevelSet μ ν α ⊆
      ⋃ j : Fin k, (⋃ N : ℕ, A_low j N) ∪ (⋃ N : ℕ, A_upp j N) := fun x ⟨hx, hnot⟩ ↦ by
    simp only [exactLevelSet_def, mem_sep_iff, hx, true_and, not_forall, not_and] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hlu := relLowerDim_le_relUpperDim (μ j) ν x
    have htrich : relLowerDim (μ j) ν x < ENNReal.ofReal (α.ofLp j) ∨
        ENNReal.ofReal (α.ofLp j) < relUpperDim (μ j) ν x := by
      by_contra hcon; push Not at hcon
      exact hj (le_antisymm (hlu.trans hcon.2) hcon.1) (le_antisymm hcon.2 (hcon.1.trans hlu))
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rcases htrich with hlt_low | hlt_upp
    · left
      have hα_pos : 0 < α.ofLp j := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hlt_low; exact not_lt_zero hlt_low
      have hne_top : relLowerDim (μ j) ν x ≠ ⊤ := (hlt_low.trans ENNReal.ofReal_lt_top).ne
      have hlow_lt : (relLowerDim (μ j) ν x).toReal < α.ofLp j := by
        have h1 := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_lt_top.ne).mpr hlt_low
        rwa [ENNReal.toReal_ofReal hα_pos.le] at h1
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hα_pos (sub_pos.mpr hlow_lt))
      have hβ_pos : 0 < α.ofLp j - 1 / (N + 1 : ℝ) := by linarith [hN.trans_le (min_le_left _ _)]
      refine mem_iUnion.mpr ⟨N, hx, hβ_pos, ?_⟩
      rw [← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_lt_ofReal_iff hβ_pos]
      linarith [hN.trans_le (min_le_right _ _)]
    · right
      rcases eq_or_ne (relUpperDim (μ j) ν x) ⊤ with htop | hne_top
      · exact mem_iUnion.mpr ⟨0, hx, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hα_lt : α.ofLp j < (relUpperDim (μ j) ν x).toReal := by
          have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_lt_top.ne hne_top).mpr hlt_upp
          rwa [ENNReal.toReal_ofReal (hα_nonneg j)] at h1
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hα_lt)
        refine mem_iUnion.mpr ⟨N, hx, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hne_top]
        have hαj : 0 ≤ α.ofLp j := hα_nonneg j
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          linarith [show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity])).mpr (by linarith)
  refine mixedHausdorffMeasure_le_sum_fin μ ν q B_q hcover fun j ↦ ?_
  refine le_antisymm ((mixedHausdorffMeasure_union_le μ ν q B_q _ _).trans ?_) zero_le
  have hev_rad : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 2 * r < η := fun η hη ↦
    eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨η / 2, half_pos hη, fun y hy hy0 ↦ ⟨hy0, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy; linarith⟩⟩
  have hlow0 : ∀ N : ℕ, mixedHausdorffMeasure μ ν q B_q (A_low j N) = 0 := fun N ↦ by
    let β : ℝ := α.ofLp j - 1 / (N + 1 : ℝ)
    obtain ⟨ε, hε, hpack_cs⟩ := shift_mixedPackingMeasure_eq_zero μ ν hν hfin hdif j (sg := 1)
      (β := β) (Or.inl rfl)
      (by dsimp [β, α]; linarith [show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity])
    have hpack0 : mixedPackingMeasure μ ν (q + (1 * ε) • EuclideanSpace.single j (1 : ℝ))
        (B_q - 1 * ε * β) (A_low j N) = 0 :=
      nonpos_iff_eq_zero.mp ((mixedPackingMeasure_mono μ ν
        (q + (1 * ε) • EuclideanSpace.single j (1 : ℝ)) (B_q - 1 * ε * β)
        (fun _ (hx : _ ∈ A_low j N) ↦ hx.1)).trans_eq hpack_cs)
    refine mixedHausdorffMeasure_eq_zero_of_besicovitch_weight μ ν q _ B_q _ (A_low j N) hpack0
      fun η hη x ⟨hx_cs, hβ_pos, hlt_low⟩ ↦ ?_
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, relDimRatio (μ j) ν x r < ENNReal.ofReal β :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_low
    obtain ⟨r, hlt_r, ⟨hν0, hν1⟩, hr0, h2rη⟩ :=
      (hfreq.and_eventually ((eventually_ball_pos_lt_one hν (mem_commonSupport_iff.mp hx_cs).2).and
        (hev_rad η hη))).exists
    refine ⟨r, hr0, h2rη, mixedBallWeight_shift_le μ ν q B_q j (1 * ε) (1 * ε * β) hx_cs hr0 ?_⟩
    have hpow := (rpow_le_rpow_of_nonpos (neg_nonpos.mpr hε.le)
      (ball_rpow_le_of_relDimRatio_lt hβ_pos hν0 hν1 hlt_r)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_comm β (-ε)])
    simpa [one_mul, neg_mul] using hpow
  have hupp0 : ∀ N : ℕ, mixedHausdorffMeasure μ ν q B_q (A_upp j N) = 0 := fun N ↦ by
    let β : ℝ := α.ofLp j + 1 / (N + 1 : ℝ)
    obtain ⟨ε, hε, hpack_cs⟩ := shift_mixedPackingMeasure_eq_zero μ ν hν hfin hdif j (sg := -1)
      (β := β) (Or.inr rfl)
      (by dsimp [β, α]; linarith [show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity])
    have hpack0 : mixedPackingMeasure μ ν (q + (-1 * ε) • EuclideanSpace.single j (1 : ℝ))
        (B_q - -1 * ε * β) (A_upp j N) = 0 :=
      nonpos_iff_eq_zero.mp ((mixedPackingMeasure_mono μ ν
        (q + (-1 * ε) • EuclideanSpace.single j (1 : ℝ)) (B_q - -1 * ε * β)
        (fun _ (hx : _ ∈ A_upp j N) ↦ hx.1)).trans_eq hpack_cs)
    refine mixedHausdorffMeasure_eq_zero_of_besicovitch_weight μ ν q _ B_q _ (A_upp j N) hpack0
      fun η hη x ⟨hx_cs, hlt_upp⟩ ↦ ?_
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal β < relDimRatio (μ j) ν x r :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_upp
    obtain ⟨r, hlt_r, ⟨hν0, hν1⟩, hr0, h2rη⟩ :=
      (hfreq.and_eventually ((eventually_ball_pos_lt_one hν (mem_commonSupport_iff.mp hx_cs).2).and
        (hev_rad η hη))).exists
    refine ⟨r, hr0, h2rη, mixedBallWeight_shift_le μ ν q B_q j (-1 * ε) (-1 * ε * β) hx_cs hr0 ?_⟩
    have hpow := (ENNReal.rpow_le_rpow
      (le_ball_rpow_of_lt_relDimRatio hν0 hν1 hlt_r) hε.le).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_comm β ε])
    simpa [neg_mul, neg_neg] using hpow
  have h1 : mixedHausdorffMeasure μ ν q B_q (⋃ N, A_low j N) = 0 :=
    le_antisymm ((mixedHausdorffMeasure_iUnion_le μ ν q B_q _).trans_eq (by simp [hlow0])) zero_le
  have h2 : mixedHausdorffMeasure μ ν q B_q (⋃ N, A_upp j N) = 0 :=
    le_antisymm ((mixedHausdorffMeasure_iUnion_le μ ν q B_q _).trans_eq (by simp [hupp0])) zero_le
  rw [h1, h2, add_zero]

private lemma mixedPackingMeasure_eq_zero_of_subset_compl_support {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin k)}
    {j : Fin k} (hq : 0 < q.ofLp j) (t : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ⊆ ((μ j).support)ᶜ) :
    mixedPackingMeasure μ ν q t F = 0 := by
  let Fn : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x ∈ F | μ j (Metric.ball x (1 / (n + 1 : ℝ))) = 0}
  have hcov : F ⊆ ⋃ n : ℕ, Fn n := fun x hx ↦ by
    obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp (hF hx)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hUx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr
      ⟨n, hx, measure_mono_null ((Metric.ball_subset_ball hn.le).trans hball) hU0⟩
  have hFn0 : ∀ n : ℕ, mixedPackingMeasure μ ν q t (Fn n) = 0 := fun n ↦ by
    let ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have haux : mixedPackingPreAux μ ν q t ε (Fn n) = 0 := by
      refine le_antisymm (iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_) zero_le
      have hterm : ∀ i : ↥S, mixedBallWeight μ ν q t (x i.1) (r i.1) = 0 := fun i ↦ by
        obtain ⟨hxi, hri_pos, h2ri⟩ := hp.1 i.1 i.2
        have hr_le : r i.1 ≤ ε := by linarith
        have hμ0 : μ j (Metric.ball (x i.1) (r i.1)) = 0 :=
          measure_mono_null (Metric.ball_subset_ball hr_le) hxi.2
        have hprod0 :
            (∏ m : Fin k, (μ m (Metric.ball (x i.1) (r i.1))) ^ (q.ofLp m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j)
            (by rw [hμ0, ENNReal.zero_rpow_of_pos hq])
        rw [mixedBallWeight_def, hprod0, zero_mul]
      rw [tsum_congr hterm, tsum_zero]
    exact le_antisymm ((mixedPackingMeasure_le_mixedPackingPre μ ν q t (Fn n)).trans
      ((mixedPackingPre_le_mixedPackingPreAux μ ν q t hε (Fn n)).trans_eq haux)) zero_le
  exact le_antisymm
    ((mixedPackingMeasure_le_tsum_of_subset_iUnion μ ν q t hcov).trans_eq (by simp [hFn0]))
    zero_le

private lemma mixedHausdorffMeasure_eq_zero_of_subset_compl_support {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin k)}
    {j : Fin k} (hq : 0 < q.ofLp j) (t : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ⊆ ((μ j).support)ᶜ) :
    mixedHausdorffMeasure μ ν q t F = 0 := by
  have hle := mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingMeasure μ ν q t F
  rw [mixedPackingMeasure_eq_zero_of_subset_compl_support μ ν hq t hF, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma exists_notMem_support_pos_of_mem_support_sdiff_commonSupport {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support \ commonSupport μ ν) :
    ∃ i : Fin k, x ∉ (μ i).support ∧ 0 < q.ofLp i := by
  obtain ⟨hxν, hx_not⟩ := hx
  have hex : ∃ j₀ : Fin k, x ∉ (μ j₀).support := by
    by_contra hnot; push Not at hnot
    exact hx_not (mem_commonSupport_iff.mpr ⟨hnot, hxν⟩)
  obtain ⟨j₀, hj₀⟩ := hex
  by_contra hcon; push Not at hcon
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j₀ (1 : ℝ)
  have hq_shift : ∀ᶠ t : ℝ in 𝓝 0,
      mixedPackingDim μ ν (q - t • e) (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν (q - t • e) (jointSupport μ ν) ≠ ⊥ := by
    have hcont : Continuous (fun t : ℝ ↦ q - t • e) := by fun_prop
    have htd : Tendsto (fun t : ℝ ↦ q - t • e) (𝓝 0) (𝓝 q) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact htd.eventually hfin
  obtain ⟨δ₁, hδ₁, hmem⟩ := Metric.eventually_nhds_iff.mp hq_shift
  let ε : ℝ := δ₁ / 2
  have hε : 0 < ε := half_pos hδ₁
  let p : EuclideanSpace ℝ (Fin k) := q - ε • e
  obtain ⟨hp_ne_top, _⟩ := hmem (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ₁)
  have hpj₀ : p.ofLp j₀ < 0 := by
    have hqj₀ : q.ofLp j₀ ≤ 0 := hcon j₀ hj₀
    have hp_eq : p.ofLp j₀ = q.ofLp j₀ - ε := by simp [p, e]
    linarith
  have hpi_eq : ∀ i, i ≠ j₀ → p.ofLp i = q.ofLp i := fun i hi ↦ by simp [p, e, hi]
  obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp hj₀
  obtain ⟨r₀, hr₀, hball_U⟩ := Metric.mem_nhds_iff.mp hUx
  have hweight : ∀ s : ℝ, ∀ {r : ℝ}, 0 < r → r < r₀ →
      mixedBallWeight μ ν p s x r = ⊤ := fun s {r} hr hrr₀ ↦ by
    have hμj₀ : μ j₀ (Metric.ball x r) = 0 :=
      measure_mono_null ((Metric.ball_subset_ball hrr₀.le).trans hball_U) hU0
    have hj₀_top : (μ j₀ (Metric.ball x r)) ^ (p.ofLp j₀) = ⊤ := by
      rw [hμj₀, ENNReal.zero_rpow_of_neg hpj₀]
    have hother_ne : ∀ i ∈ Finset.univ.erase j₀,
        (μ i (Metric.ball x r)) ^ (p.ofLp i) ≠ 0 := fun i hi ↦ by
      by_cases hxi : x ∈ (μ i).support
      · have hμ_pos : 0 < μ i (Metric.ball x r) := measure_ball_pos_of_mem_support hxi hr
        have hμ_top : μ i (Metric.ball x r) ≠ ⊤ :=
          (prob_le_one.trans_lt ENNReal.one_lt_top).ne
        exact fun h0 ↦ (ENNReal.rpow_eq_zero_iff.mp h0).elim
          (fun h ↦ hμ_pos.ne' h.1) (fun h ↦ hμ_top h.1)
      · have hpi_nonpos : p.ofLp i ≤ 0 := by
          rw [hpi_eq i (Finset.mem_erase.mp hi).1]; exact hcon i hxi
        have h1_le : (1 : ℝ≥0∞) ≤ (μ i (Metric.ball x r)) ^ (p.ofLp i) := by
          simpa using rpow_le_rpow_of_nonpos hpi_nonpos (prob_le_one : μ i _ ≤ 1)
        exact (zero_lt_one.trans_le h1_le).ne'
    have hν_pos : 0 < ν (Metric.ball x r) := measure_ball_pos_of_mem_support hxν hr
    have hν_top : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    have hν_ne : (ν (Metric.ball x r)) ^ s ≠ 0 := fun h0 ↦
      (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h ↦ hν_pos.ne' h.1) (fun h ↦ hν_top h.1)
    rw [mixedBallWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      hj₀_top, mul_assoc, ENNReal.top_mul]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hother_ne) hν_ne
  have htop_aux : ∀ s δ : ℝ, 0 < δ → mixedPackingPreAux μ ν p s δ {x} = ⊤ := fun s δ hδ ↦ by
    let r : ℝ := min (r₀ / 2) (δ / 4)
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (by positivity)
    have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have h2r : 2 * r < δ := by linarith [min_le_right (r₀ / 2) (δ / 4)]
    have hp_pack : IsCenteredPacking δ {x} ({0} : Set ℕ) (fun _ ↦ x) (fun _ ↦ r) :=
      ⟨fun _ _ ↦ ⟨mem_singleton x, hr_pos, h2r⟩, by simp⟩
    rw [eq_top_iff, mixedPackingPreAux_def]
    refine le_iSup₂_of_le ({0} : Set ℕ) (fun _ ↦ x) <| le_iSup₂_of_le (fun _ ↦ r) hp_pack ?_
    exact (hweight s hr_pos hr_lt).symm.trans_le
      (le_tsum (fun _ : ↥({0} : Set ℕ) ↦ mixedBallWeight μ ν p s x r) ⟨0, rfl⟩)
  have htop_pre : ∀ s : ℝ, mixedPackingPre μ ν p s {x} = ⊤ := fun s ↦ by
    rw [eq_top_iff, mixedPackingPre_def]
    exact le_iInf₂ fun δ hδ ↦ (htop_aux s δ hδ).ge
  have htop_meas : ∀ s : ℝ, mixedPackingMeasure μ ν p s {x} = ⊤ := fun s ↦ by
    rw [eq_top_iff, mixedPackingMeasure_def]
    refine le_iInf₂ fun V hV ↦ ?_
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hV (mem_singleton x))
    exact (htop_pre s).ge.trans
      ((mixedPackingPre_mono μ ν p s (singleton_subset_iff.mpr hxn)).trans
        (le_tsum (fun m ↦ mixedPackingPre μ ν p s (V m)) n))
  have htop_joint : ∀ s : ℝ, mixedPackingMeasure μ ν p s (jointSupport μ ν) = ⊤ := fun s ↦
    top_unique ((htop_meas s).ge.trans
      (mixedPackingMeasure_mono μ ν p s (singleton_subset_iff.mpr (Or.inr hxν))))
  have hdim_top : mixedPackingDim μ ν p (jointSupport μ ν) = ⊤ := by
    simp [mixedPackingDim_def, htop_joint]
  exact hp_ne_top hdim_top

private lemma mixedHausdorffMeasure_support_sdiff_commonSupport_eq_zero {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥) (t : ℝ) :
    mixedHausdorffMeasure μ ν q t (ν.support \ commonSupport μ ν) = 0 := by
  let F : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
    if 0 < q.ofLp j then ((μ j).support)ᶜ else ∅
  have hcov : ν.support \ commonSupport μ ν ⊆ ⋃ j : Fin k, F j := fun x hx ↦ by
    obtain ⟨j, hxj, hqj⟩ :=
      exists_notMem_support_pos_of_mem_support_sdiff_commonSupport μ ν hfin hx
    exact mem_iUnion.mpr ⟨j, by simp [F, hqj, hxj]⟩
  refine mixedHausdorffMeasure_le_sum_fin μ ν q t hcov fun j ↦ ?_
  dsimp [F]; split_ifs with hqj
  · exact mixedHausdorffMeasure_eq_zero_of_subset_compl_support μ ν hqj t Subset.rfl
  · exact mixedHausdorffMeasure_empty μ ν q t

/-- Vanishing of $\mathcal{H}_\xi^{q, B_\xi(q)}$ on the complement of
$E_\xi(-\nabla B_\xi(q))$ inside $\mathrm{supp}(\nu)$, without extra support assumptions. -/
theorem mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    let B_q := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
    mixedHausdorffMeasure μ ν q B_q (ν.support \ exactLevelSet μ ν α) = 0 := by
  intro α B_q
  have hsub : ν.support \ exactLevelSet μ ν α ⊆
      (ν.support \ commonSupport μ ν) ∪ (commonSupport μ ν \ exactLevelSet μ ν α) :=
    fun x ⟨hxν, hnot⟩ ↦ by
      by_cases hcs : x ∈ commonSupport μ ν
      · exact Or.inr ⟨hcs, hnot⟩
      · exact Or.inl ⟨hxν, hcs⟩
  have h1 : mixedHausdorffMeasure μ ν q B_q (ν.support \ commonSupport μ ν) = 0 :=
    mixedHausdorffMeasure_support_sdiff_commonSupport_eq_zero μ ν hfin B_q
  have h2 : mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν \ exactLevelSet μ ν α) = 0 :=
    mixedHausdorffMeasure_commonSupport_sdiff_exactLevelSet_eq_zero μ ν hν hfin hdif
  have hle := (mixedHausdorffMeasure_mono μ ν q B_q hsub).trans
    (mixedHausdorffMeasure_union_le μ ν q B_q _ _)
  rw [h1, h2, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Vanishing of $\mathcal{H}_\xi^{q, B_\xi(q)}$ on the complement of $E_\xi(-\nabla B_\xi(q))$
inside $S_\mu \cap S_\nu$, without extra support assumptions. -/
theorem mixedHausdorffMeasure_inter_support_sdiff_exactLevelSet_eq_zero {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    let B_q := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
    mixedHausdorffMeasure μ ν q B_q
      ((vectorSupport μ ∩ ν.support) \ exactLevelSet μ ν α) = 0 := by
  intro α B_q
  have hsub : (vectorSupport μ ∩ ν.support) \ exactLevelSet μ ν α ⊆
      ν.support \ exactLevelSet μ ν α :=
    sdiff_subset_sdiff_left inter_subset_right
  have hle := (mixedHausdorffMeasure_mono μ ν q B_q hsub).trans_eq
    (mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero μ ν hν hfin hdif)
  exact nonpos_iff_eq_zero.mp hle

/-- **Mixed multifractal formalism**: if $B_\xi$ is finite near $q$, differentiable
at $q$, and $\mathcal{H}_\xi^{q, B_\xi(q)}(\mathrm{commonSupport}(\mu, \nu)) > 0$, then at
$\alpha = -\nabla B_\xi(q)$ both $\nu$-dimensions coincide with the Legendre conjugate
$B_\xi^*(\alpha)$. -/
theorem mixedMultifractalFormalism {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (commonSupport μ ν)) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    nuPackingDim ν (exactLevelSet μ ν α) = nuHausdorffDim ν (exactLevelSet μ ν α) ∧
    nuHausdorffDim ν (exactLevelSet μ ν α) =
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
  classical
  intro α
  let B_q : ℝ := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
  have hq_fin := hfin.self_of_nhds
  have hα_nonneg : ∀ j, 0 ≤ α.ofLp j := nonneg_neg_gradient_mixedPackingDim μ ν hfin hdif
  have hdiff0 : mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν \ exactLevelSet μ ν α) = 0 :=
    mixedHausdorffMeasure_commonSupport_sdiff_exactLevelSet_eq_zero μ ν hν hfin hdif
  have hexact_pos : 0 < mixedHausdorffMeasure μ ν q B_q (exactLevelSet μ ν α) := by
    by_contra h0; push Not at h0
    have hex0 : mixedHausdorffMeasure μ ν q B_q (exactLevelSet μ ν α) = 0 :=
      nonpos_iff_eq_zero.mp h0
    have hsub_cov : commonSupport μ ν ⊆
        exactLevelSet μ ν α ∪ (commonSupport μ ν \ exactLevelSet μ ν α) := fun x hx ↦
      if hxa : x ∈ exactLevelSet μ ν α then Or.inl hxa else Or.inr ⟨hx, hxa⟩
    have hcs_le : mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν) ≤
        mixedHausdorffMeasure μ ν q B_q (exactLevelSet μ ν α) +
        mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν \ exactLevelSet μ ν α) :=
      (mixedHausdorffMeasure_mono μ ν q B_q hsub_cov).trans
        (mixedHausdorffMeasure_union_le μ ν q B_q _ _)
    rw [hex0, hdiff0, add_zero] at hcs_le
    exact hpos.not_ge hcs_le
  have hlow_ereal : ((inner ℝ α q + B_q : ℝ) : EReal) ≤
      nuHausdorffDim ν (exactLevelSet μ ν α) := by
    refine ereal_add_le_of_forall_pos fun ε hε ↦ ?_
    let η : ℝ := ε / ((k : ℝ) + 1)
    have hmeas_pos : 0 < mixedHausdorffMeasure μ ν 0 (inner ℝ α q + B_q - (k : ℝ) * η)
        (exactLevelSet μ ν α) :=
      hexact_pos.trans_le
        (mixedHausdorffMeasure_exactLevelSet_le_nu μ ν hν hfin hdif (by positivity))
    have hdim_ge : ((inner ℝ α q + B_q - (k : ℝ) * η : ℝ) : EReal) ≤
        nuHausdorffDim ν (exactLevelSet μ ν α) := by
      rw [nuHausdorffDim_def]
      refine le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero Fin.elim0 ν 0 hν ?_
      simpa [mixedHausdorffMeasure_def, mixedHausdorffPre_def, mixedHausdorffPreAux_def,
        mixedBallWeight_zero_q] using hmeas_pos.ne'
    have hkη : (k : ℝ) * η ≤ ε := by
      dsimp [η]; calc (k : ℝ) * (ε / ((k : ℝ) + 1))
          ≤ ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by field_simp
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hdim_ge
  have hhp : nuHausdorffDim ν (exactLevelSet μ ν α) ≤ nuPackingDim ν (exactLevelSet μ ν α) :=
    mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 _
  have hpack_le : nuPackingDim ν (exactLevelSet μ ν α) ≤
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
    rw [exactLevelSet_eq_relLevelSet]
    exact nuPackingDim_relLevelSet_le_legendreConj μ ν hν hα_nonneg
      ((relLevelSet_subset_commonSupport μ ν α).trans (commonSupport_subset_jointSupport μ ν))
  have hleg_le : legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α ≤
      ((inner ℝ α q + B_q : ℝ) : EReal) := by
    rw [legendreConj_def]
    refine (iInf_le (fun p ↦ ((inner ℝ α p : ℝ) : EReal) +
      mixedPackingDim μ ν p (jointSupport μ ν)) q).trans_eq ?_
    rw [← EReal.coe_toReal hq_fin.1 hq_fin.2, ← EReal.coe_add]
  exact ⟨le_antisymm (hpack_le.trans (hleg_le.trans hlow_ereal)) hhp,
    le_antisymm (hhp.trans hpack_le) (hleg_le.trans hlow_ereal)⟩

/-- Specialization of `mixedMultifractalFormalism` when all component supports agree with
$\mathrm{supp}(\nu)$ (`commonSupport μ ν = jointSupport μ ν`). -/
theorem mixedMultifractalFormalism_of_eq_support {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    (hsup : ∀ j, (μ j).support = ν.support) {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν)) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    nuPackingDim ν (exactLevelSet μ ν α) = nuHausdorffDim ν (exactLevelSet μ ν α) ∧
    nuHausdorffDim ν (exactLevelSet μ ν α) =
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
  have hcs_eq : commonSupport μ ν = jointSupport μ ν := by
    ext x; simp only [mem_commonSupport_iff, mem_jointSupport_iff, mem_vectorSupport_iff]
    refine ⟨fun ⟨_, hxν⟩ ↦ Or.inr hxν, ?_⟩
    rintro (⟨j, hxj⟩ | hxν)
    · have hxν : x ∈ ν.support := (hsup j) ▸ hxj
      exact ⟨fun i ↦ (hsup i).symm ▸ hxν, hxν⟩
    · exact ⟨fun i ↦ (hsup i).symm ▸ hxν, hxν⟩
  exact mixedMultifractalFormalism μ ν hν hfin hdif (hcs_eq ▸ hpos)

/-- **Mixed multifractal formalism under support inclusion**: if $S_\mu \subseteq S_\nu$
(`vectorSupport μ ⊆ ν.support`), $B_\xi$ is finite near $q$ and differentiable at $q$, and
$\mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi) > 0$, then at $\alpha = -\nabla B_\xi(q)$ both
$\nu$-dimensions of $E_\xi(\alpha)$ equal the Legendre conjugate $B_\xi^*(\alpha)$. -/
theorem mixedMultifractalFormalism_of_subset_support {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    (hsub : vectorSupport μ ⊆ ν.support) {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν)) :
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    nuPackingDim ν (exactLevelSet μ ν α) = nuHausdorffDim ν (exactLevelSet μ ν α) ∧
    nuHausdorffDim ν (exactLevelSet μ ν α) =
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
  let B_q : ℝ := (mixedPackingDim μ ν q (jointSupport μ ν)).toReal
  have hjoint : jointSupport μ ν = ν.support := by
    rw [jointSupport_def, union_eq_right.mpr hsub]
  have hcs_pos : 0 < mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν) := by
    by_contra h0; push Not at h0
    have hcs0 : mixedHausdorffMeasure μ ν q B_q (commonSupport μ ν) = 0 :=
      nonpos_iff_eq_zero.mp h0
    have hdiff0 : mixedHausdorffMeasure μ ν q B_q (ν.support \ commonSupport μ ν) = 0 :=
      mixedHausdorffMeasure_support_sdiff_commonSupport_eq_zero μ ν hfin B_q
    have hcov : ν.support ⊆ commonSupport μ ν ∪ (ν.support \ commonSupport μ ν) :=
      fun x hx ↦ by
        by_cases hcs : x ∈ commonSupport μ ν
        · exact Or.inl hcs
        · exact Or.inr ⟨hx, hcs⟩
    have hle := (mixedHausdorffMeasure_mono μ ν q B_q hcov).trans
      (mixedHausdorffMeasure_union_le μ ν q B_q _ _)
    rw [hcs0, hdiff0, add_zero, ← hjoint] at hle
    exact hpos.not_ge hle
  exact mixedMultifractalFormalism μ ν hν hfin hdif hcs_pos

end Formalism

/-! ### Concrete Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

private lemma mixedBallWeight_const_support_eq {d k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (q : EuclideanSpace ℝ (Fin k)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support)
    {r : ℝ} (hr : 0 < r) :
    mixedBallWeight (fun _ : Fin k ↦ ν) ν q (1 - ∑ j : Fin k, q.ofLp j) x r =
      ν (Metric.ball x r) := by
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hx hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  have hprod : (∏ j : Fin k, (ν (Metric.ball x r)) ^ (q.ofLp j)) =
      (ν (Metric.ball x r)) ^ (∑ j : Fin k, q.ofLp j) := by
    classical
    suffices ∀ s : Finset (Fin k),
        (∏ j ∈ s, (ν (Metric.ball x r)) ^ (q.ofLp j)) =
          (ν (Metric.ball x r)) ^ (∑ j ∈ s, q.ofLp j) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hν0 hνtop]
  rw [mixedBallWeight_def, hprod, ← ENNReal.rpow_add _ _ hν0 hνtop, add_sub_cancel,
    ENNReal.rpow_one]

/-- Positive Hausdorff measure witness on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$ for any
$k \in \mathbb{N}$ and $q \in \mathbb{R}^k$:
$1 \le \mathcal{H}_{\xi_0}^{q, 1 - |q|}(\mathrm{supp}(\nu_0))$. -/
theorem one_le_mixedHausdorffMeasure_const_volume_restrict (k : ℕ)
    (q : EuclideanSpace ℝ (Fin k)) :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    1 ≤ mixedHausdorffMeasure (fun _ : Fin k ↦ ν₀) ν₀ q (1 - ∑ j : Fin k, q.ofLp j)
      ν₀.support := by
  intro ν₀
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hpre : 1 ≤ mixedHausdorffPre (fun _ : Fin k ↦ ν₀) ν₀ q
      (1 - ∑ j : Fin k, q.ofLp j) ν₀.support := by
    refine le_trans (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_)
      (mixedHausdorffPreAux_le_mixedHausdorffPre _ ν₀ q _ zero_lt_one ν₀.support)
    have : Countable ↥S := S.to_countable
    have hcov : ν₀.support ⊆ ⋃ i : ↥S, Metric.ball (x i.1) (r i.1) := fun z hz ↦
      let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.2 hz); mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    calc (1 : ℝ≥0∞) = ν₀ ν₀.support := (prob_measure_support ν₀).symm
      _ ≤ ν₀ (⋃ i : ↥S, Metric.ball (x i.1) (r i.1)) := measure_mono hcov
      _ ≤ ∑' i : ↥S, ν₀ (Metric.ball (x i.1) (r i.1)) := measure_iUnion_le _
      _ = ∑' i : ↥S, mixedBallWeight (fun _ : Fin k ↦ ν₀) ν₀ q (1 - ∑ j : Fin k, q.ofLp j)
            (x i.1) (r i.1) :=
          tsum_congr fun i ↦
            (mixedBallWeight_const_support_eq ν₀ q (hc.1 i.1 i.2).1 (hc.1 i.1 i.2).2.1).symm
  exact hpre.trans (mixedHausdorffPre_le_mixedHausdorffMeasure _ ν₀ q _ ν₀.support)

/-- Concrete joint non-vacuity benchmark witness on
$\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$ for every $k \in \mathbb{N}$ and
$q \in \mathbb{R}^k$: all hypotheses of `mixedMultifractalFormalism_of_eq_support` hold jointly,
$\nabla B_{\xi_0}(q) = -(1, \dots, 1)$, and every dimension in the formalism equals $1$. -/
theorem formalism_witness_volume_restrict (k : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ₀ : Fin k → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let S := jointSupport μ₀ ν₀
    let α := -gradient (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) q
    (∀ᶠ p in 𝓝 q, mixedPackingDim μ₀ ν₀ p S ≠ ⊤ ∧ mixedPackingDim μ₀ ν₀ p S ≠ ⊥) ∧
    DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) q ∧
    gradient (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) q =
      - ∑ j : Fin k, EuclideanSpace.single j (1 : ℝ) ∧
    0 < mixedHausdorffMeasure μ₀ ν₀ q (mixedPackingDim μ₀ ν₀ q S).toReal S ∧
    nuPackingDim ν₀ (exactLevelSet μ₀ ν₀ α) = 1 ∧
    nuHausdorffDim ν₀ (exactLevelSet μ₀ ν₀ α) = 1 ∧
    legendreConj (fun p ↦ mixedPackingDim μ₀ ν₀ p S) α = 1 := by
  intro ν₀ μ₀ S α
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  have hsup_eq : S = ν₀.support := by
    ext x; simp [S, μ₀, jointSupport_def, vectorSupport_eq_iUnion]
  have hdim_eq : ∀ p : EuclideanSpace ℝ (Fin k),
      mixedPackingDim μ₀ ν₀ p S = ((1 - ∑ j : Fin k, p.ofLp j : ℝ) : EReal) := fun p ↦ by
    rw [hsup_eq]; exact mixedPackingDim_const_support ν₀ hqa p
  have htoReal : ∀ p : EuclideanSpace ℝ (Fin k),
      (mixedPackingDim μ₀ ν₀ p S).toReal = 1 - ∑ j : Fin k, p.ofLp j := fun p ↦ by
    rw [hdim_eq p, EReal.toReal_coe]
  let g₀ : EuclideanSpace ℝ (Fin k) := - ∑ j : Fin k, EuclideanSpace.single j (1 : ℝ)
  have hgrad : HasGradientAt (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) g₀ q := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : EuclideanSpace ℝ (Fin k) ↦
        (mixedPackingDim μ₀ ν₀ (q + h) S).toReal -
          (mixedPackingDim μ₀ ν₀ q S).toReal - inner ℝ g₀ h) = 0 := by
      funext h; rw [htoReal (q + h), htoReal q]
      have hinner : inner ℝ g₀ h = - ∑ j : Fin k, h.ofLp j := by
        rw [show g₀ = - ∑ j : Fin k, EuclideanSpace.single j (1 : ℝ) from rfl, inner_neg_left,
          sum_inner]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.inner_single_left]; simp
      rw [hinner]; simp [Finset.sum_add_distrib]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have hfin : ∀ᶠ p in 𝓝 q, mixedPackingDim μ₀ ν₀ p S ≠ ⊤ ∧ mixedPackingDim μ₀ ν₀ p S ≠ ⊥ :=
    Eventually.of_forall fun p ↦ by rw [hdim_eq p]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hdif : DifferentiableAt ℝ (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) q :=
    hgrad.differentiableAt
  have hgrad_eq : gradient (fun p ↦ (mixedPackingDim μ₀ ν₀ p S).toReal) q = g₀ := hgrad.gradient
  have hpos : 0 < mixedHausdorffMeasure μ₀ ν₀ q (mixedPackingDim μ₀ ν₀ q S).toReal S := by
    rw [htoReal q, hsup_eq]
    exact zero_lt_one.trans_le (one_le_mixedHausdorffMeasure_const_volume_restrict k q)
  have hform := mixedMultifractalFormalism_of_eq_support μ₀ ν₀ hqa (fun _ ↦ rfl) hfin hdif hpos
  have hα_eq : α = ∑ j : Fin k, EuclideanSpace.single j (1 : ℝ) := by
    dsimp [α]; rw [hgrad_eq, neg_neg]
  have hexact_eq : exactLevelSet μ₀ ν₀ α = ν₀.support := by
    ext x; simp only [mem_exactLevelSet_iff, mem_commonSupport_iff, hα_eq]
    refine ⟨fun ⟨⟨_, hxν⟩, _⟩ ↦ hxν, fun hxν ↦ ⟨⟨fun _ ↦ hxν, hxν⟩, fun j ↦ ?_⟩⟩
    have hj_eq : (∑ i : Fin k, EuclideanSpace.single i (1 : ℝ)).ofLp j = 1 := by
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hj_eq, ENNReal.ofReal_one]; exact ⟨relLowerDim_self hqa hxν, relUpperDim_self hqa hxν⟩
  have hnuP : nuPackingDim ν₀ (exactLevelSet μ₀ ν₀ α) = 1 := by
    rw [hexact_eq, nuPackingDim_support ν₀ hqa]
  exact ⟨hfin, hdif, hgrad_eq, hpos, hnuP, hform.1.symm.trans hnuP,
    (hform.1.symm.trans hnuP) ▸ hform.2.symm⟩

end BenchmarkWitness


end Papers.arxiv_2103_05466
