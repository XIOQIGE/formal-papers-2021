module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Krandel, Raanan Schul, "Iterating the
   Big‐Pieces operator and larger sets", arXiv:2108.01581, https://arxiv.org/abs/2108.01581,
   DOI: https://doi.org/10.1112/blms.12683. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Doubling
public import Mathlib.MeasureTheory.Measure.Hausdorff
import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Ahlfors–David Regularity and the Big-Pieces Operator

This module formalizes quantitative and existential $k$-dimensional Ahlfors–David regularity
(`IsADRWith`, `IsADR`) and the quantitative and iterated Big-Pieces operators (`HasBigPiecesWith`,
`bigPiecesWith`, `bigPieces`, `bigPiecesQuant`, `bigPiecesIter`) in metric spaces equipped with the
$k$-dimensional Hausdorff measure $\mu_H^k$, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_01581.IsADRWith`, `Papers.arxiv_2108_01581.isADRWith_def`,
  `Papers.arxiv_2108_01581.isADRWith_iff`, `Papers.arxiv_2108_01581.IsADR`,
  `Papers.arxiv_2108_01581.isADR_def`, `Papers.arxiv_2108_01581.isADR_iff`: quantitative and
  existential $k$-dimensional Ahlfors–David regularity of a closed nontrivial subset $E$ of a
  metric space.
* `Papers.arxiv_2108_01581.IsADRWith.nonneg_dim`, `Papers.arxiv_2108_01581.IsADRWith.ediam_pos`,
  `Papers.arxiv_2108_01581.IsADRWith.diam_pos`, `Papers.arxiv_2108_01581.IsADRWith.mono`,
  `Papers.arxiv_2108_01581.IsADRWith.hausdorffMeasure_le_of_isBounded`,
  `Papers.arxiv_2108_01581.IsADRWith.hausdorffMeasure_lt_top_of_isBounded`,
  `Papers.arxiv_2108_01581.IsADRWith.hausdorffMeasure_inter_ball_pos`,
  `Papers.arxiv_2108_01581.IsADRWith.hausdorffMeasure_inter_ball_lt_top`: dimension, diameter,
  monotonicity, and finiteness/positivity properties of Ahlfors–David regular sets.
* `Papers.arxiv_2108_01581.IsADRWith.isDoublingWith_subtype`,
  `Papers.arxiv_2108_01581.IsADRWith.isDoubling_subtype`: every $k$-Ahlfors–David regular set is
  a doubling metric space in the subspace metric.
* `Papers.arxiv_2108_01581.isADRWith_Icc_real`, `Papers.arxiv_2108_01581.isADRWith_univ_real`:
  concrete $1$-Ahlfors–David regular witnesses on $\mathbb{R}$.
* `Papers.arxiv_2108_01581.HasBigPiecesWith`, `Papers.arxiv_2108_01581.bigPiecesWith`,
  `Papers.arxiv_2108_01581.bigPieces`, `Papers.arxiv_2108_01581.bigPiecesQuant`,
  `Papers.arxiv_2108_01581.bigPiecesIter`: the quantitative, existential, and $j$-fold iterated
  Big-Pieces operators, with monotonicity and reflexivity lemmas.

## Source correspondence

* Section 1 (`BP_-_FINAL.tex`, `arXiv:2108.01581`): $k$-Ahlfors–David regularity
  (`Papers.arxiv_2108_01581.IsADRWith`, `Papers.arxiv_2108_01581.IsADR`) and the Big-Pieces
  operators $\mathrm{BP}$ and $\mathrm{BP}^j$ (`Papers.arxiv_2108_01581.HasBigPiecesWith`,
  `Papers.arxiv_2108_01581.bigPiecesWith`, `Papers.arxiv_2108_01581.bigPieces`,
  `Papers.arxiv_2108_01581.bigPiecesQuant`, `Papers.arxiv_2108_01581.bigPiecesIter`).

## Formalization Notes

* In Section 1 of `arXiv:2108.01581`, the upper Ahlfors–David regularity bound
  $\mathcal{H}^k(E \cap B(x, r)) < C r^k$ is written alongside the lower bound under the quantifier
  $r \in (0, \mathrm{diam}(E))$, whereas Section 3 invokes upper regularity for all $r > 0$ (and
  finiteness of $\mathcal{H}^k(E)$ together with doubling on bounded sets). In arbitrary metric
  spaces, restricting the upper bound to $r < \mathrm{diam}(E)$ permits bounded non-doubling sets
  of infinite $\mathcal{H}^1$-measure for which the main superset theorem does not hold (see
  `Papers.arxiv_2108_01581.exists_counterexample_literalADR_superset_dim_one` and
  `README.md#formalization-notes`);
  `Papers.arxiv_2108_01581.IsADRWith` therefore states the upper bound for all $r > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2108_01581

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

section ADRDefinitions

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subset `E` of a metric space is *`k`-Ahlfors–David regular with constant `C`* if it is
closed, nontrivial, `1 < C`, satisfies `C⁻¹ * r ^ k < μH[k] (E ∩ ball x r)` for all `x ∈ E` and
`0 < r` with `ENNReal.ofReal r < Metric.ediam E`, and satisfies
`μH[k] (E ∩ ball x r) < C * r ^ k` for all `x ∈ E` and `0 < r`. -/
def IsADRWith (k C : ℝ) (E : Set X) : Prop :=
  IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r →
      μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k))

/-- Explicit equational unfolding of `IsADRWith`. -/
lemma isADRWith_def (k C : ℝ) (E : Set X) :
    IsADRWith k C E =
      (IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r →
          μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k))) :=
  rfl

/-- Characterization of `IsADRWith k C E`. -/
@[simp, grind =]
lemma isADRWith_iff {k C : ℝ} {E : Set X} :
    IsADRWith k C E ↔
      IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r →
          μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k)) :=
  Iff.rfl

/-- A subset `E` of a metric space is *`k`-Ahlfors–David regular* if there exists a constant
`C : ℝ` such that `IsADRWith k C E`. -/
def IsADR (k : ℝ) (E : Set X) : Prop :=
  ∃ C : ℝ, IsADRWith k C E

/-- Explicit equational unfolding of `IsADR`. -/
lemma isADR_def (k : ℝ) (E : Set X) :
    IsADR k E = ∃ C : ℝ, IsADRWith k C E :=
  rfl

/-- Characterization of `IsADR k E`. -/
@[simp, grind =]
lemma isADR_iff {k : ℝ} {E : Set X} :
    IsADR k E ↔ ∃ C : ℝ, IsADRWith k C E :=
  Iff.rfl

end ADRDefinitions

section ADRBasic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {k C C' : ℝ} {E : Set X}

/-- A `k`-Ahlfors–David regular set is closed. -/
lemma IsADRWith.isClosed (h : IsADRWith k C E) : IsClosed E :=
  h.1

/-- A `k`-Ahlfors–David regular set has at least two distinct points. -/
lemma IsADRWith.nontrivial (h : IsADRWith k C E) : E.Nontrivial :=
  h.2.1

/-- A `k`-Ahlfors–David regular set is nonempty. -/
lemma IsADRWith.nonempty (h : IsADRWith k C E) : E.Nonempty :=
  h.nontrivial.nonempty

/-- The regularity constant of a `k`-Ahlfors–David regular set satisfies `1 < C`. -/
lemma IsADRWith.one_lt_C (h : IsADRWith k C E) : 1 < C :=
  h.2.2.1

/-- The regularity constant of a `k`-Ahlfors–David regular set is strictly positive. -/
lemma IsADRWith.C_pos (h : IsADRWith k C E) : 0 < C :=
  zero_lt_one.trans h.one_lt_C

/-- Lower Ahlfors–David regularity bound for balls of radius `r` below `Metric.ediam E`. -/
lemma IsADRWith.lt_hausdorffMeasure_inter_ball (h : IsADRWith k C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) (hrd : ENNReal.ofReal r < Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r) :=
  h.2.2.2.1 x hx r hr hrd

/-- Upper Ahlfors–David regularity bound for balls of any positive radius `r`. -/
lemma IsADRWith.hausdorffMeasure_inter_ball_lt (h : IsADRWith k C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) :
    μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k) :=
  h.2.2.2.2 x hx r hr

/-- Every `IsADRWith k C E` set satisfies `IsADR k E`. -/
lemma IsADRWith.isADR (h : IsADRWith k C E) : IsADR k E :=
  ⟨C, h⟩

/-- Every `k`-Ahlfors–David regular set has strictly positive extended diameter. -/
theorem IsADRWith.ediam_pos (h : IsADRWith k C E) : 0 < Metric.ediam E := by
  obtain ⟨x, hx, y, hy, hne⟩ := h.nontrivial
  exact lt_of_lt_of_le (edist_pos.mpr hne) (Metric.edist_le_ediam_of_mem hx hy)

/-- Every bounded `k`-Ahlfors–David regular set has strictly positive diameter. -/
theorem IsADRWith.diam_pos (h : IsADRWith k C E) (hbd : Bornology.IsBounded E) :
    0 < Metric.diam E := by
  obtain ⟨x, hx, y, hy, hne⟩ := h.nontrivial
  exact lt_of_lt_of_le (dist_pos.mpr hne) (Metric.dist_le_diam_of_mem hbd hx hy)

/-- The dimension `k` of a `k`-Ahlfors–David regular set is nonnegative. -/
theorem IsADRWith.nonneg_dim (h : IsADRWith k C E) : 0 ≤ k := by
  by_contra hk
  push Not at hk
  obtain ⟨x, hx, y, hy, hne⟩ := h.nontrivial
  have hxy : 0 < dist x y := dist_pos.mpr hne
  let r₀ : ℝ := dist x y / 2
  have hr₀_pos : 0 < r₀ := half_pos hxy
  have hr₀_lt_ediam : ENNReal.ofReal r₀ < Metric.ediam E := by
    calc ENNReal.ofReal r₀
      _ < ENNReal.ofReal (dist x y) := (ENNReal.ofReal_lt_ofReal_iff hxy).mpr (half_lt_self hxy)
      _ = edist x y := (edist_dist x y).symm
      _ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hx hy
  have hmk : 0 < -k := neg_pos.mpr hk
  have hC : 0 < C := h.C_pos
  have hbase : 1 < C ^ 2 + 1 := by nlinarith [h.one_lt_C]
  let t : ℝ := (C ^ 2 + 1) ^ (-k)⁻¹
  have ht_gt_one : 1 < t := Real.one_lt_rpow hbase (inv_pos.mpr hmk)
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  let r : ℝ := r₀ / t
  have hr_pos : 0 < r := div_pos hr₀_pos ht_pos
  have hr_lt_r₀ : r < r₀ := div_lt_self hr₀_pos ht_gt_one
  have hr_lt_ediam : ENNReal.ofReal r < Metric.ediam E :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr_lt_r₀) hr₀_lt_ediam
  have hlow := h.lt_hausdorffMeasure_inter_ball hx hr_pos hr_lt_ediam
  have hup := h.hausdorffMeasure_inter_ball_lt hx hr₀_pos
  have hmono : μH[k] (E ∩ Metric.ball x r) ≤ μH[k] (E ∩ Metric.ball x r₀) :=
    measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball hr_lt_r₀.le))
  have htk : t ^ (-k) = C ^ 2 + 1 := by
    dsimp only [t]
    exact Real.rpow_inv_rpow (by positivity) hmk.ne'
  have hrk : r ^ k = r₀ ^ k * (C ^ 2 + 1) := by
    dsimp only [r]
    rw [Real.div_rpow hr₀_pos.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, htk]
  have hle : ENNReal.ofReal (C * r₀ ^ k) ≤ ENNReal.ofReal (C⁻¹ * r ^ k) := by
    apply ENNReal.ofReal_le_ofReal
    rw [hrk]
    have hr₀k_pos : 0 < r₀ ^ k := Real.rpow_pos_of_pos hr₀_pos k
    have hcoeff : C ≤ C⁻¹ * (C ^ 2 + 1) := by
      have : C⁻¹ * (C ^ 2 + 1) = C + C⁻¹ := by field_simp
      linarith [inv_pos.mpr hC]
    nlinarith
  exact lt_irrefl _ ((hle.trans_lt hlow).trans_le hmono |>.trans hup)

/-- Monotonicity of `IsADRWith` in the regularity constant: if `C ≤ C'`, then
`IsADRWith k C E` implies `IsADRWith k C' E`. -/
theorem IsADRWith.mono (hCC' : C ≤ C') (h : IsADRWith k C E) : IsADRWith k C' E := by
  refine ⟨h.isClosed, h.nontrivial, lt_of_lt_of_le h.one_lt_C hCC', ?_, ?_⟩
  · intro x hx r hr hrd
    have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ h.C_pos hCC'
    have hle : ENNReal.ofReal (C'⁻¹ * r ^ k) ≤ ENNReal.ofReal (C⁻¹ * r ^ k) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hr.le k))
    exact hle.trans_lt (h.lt_hausdorffMeasure_inter_ball hx hr hrd)
  · intro x hx r hr
    have hle : ENNReal.ofReal (C * r ^ k) ≤ ENNReal.ofReal (C' * r ^ k) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hr.le k))
    exact (h.hausdorffMeasure_inter_ball_lt hx hr).trans_le hle

/-- A bounded `k`-Ahlfors–David regular set satisfies
`μH[k] E ≤ ENNReal.ofReal (C * Metric.diam E ^ k)`. -/
theorem IsADRWith.hausdorffMeasure_le_of_isBounded (h : IsADRWith k C E)
    (hbd : Bornology.IsBounded E) :
    μH[k] E ≤ ENNReal.ofReal (C * Metric.diam E ^ k) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hD : 0 < Metric.diam E := h.diam_pos hbd
  let u : ℕ → ℝ := fun n ↦ Metric.diam E + ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by
    dsimp only [u]
    positivity
  have hle_u : ∀ n, μH[k] E ≤ ENNReal.ofReal (C * (u n) ^ k) := by
    intro n
    have hsub : E ⊆ E ∩ Metric.ball x (u n) := by
      intro y hy
      refine ⟨hy, Metric.mem_ball.mpr ?_⟩
      have hdist : dist y x ≤ Metric.diam E := Metric.dist_le_diam_of_mem hbd hy hx
      have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      dsimp only [u]
      linarith
    exact (measure_mono hsub).trans (h.hausdorffMeasure_inter_ball_lt hx (hu_pos n)).le
  have hu_tendsto : Tendsto u atTop (𝓝 (Metric.diam E)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
    simpa only [u, add_zero] using (tendsto_const_nhds (x := Metric.diam E)).add h1
  have hf_cont : ContinuousAt (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ k)) (Metric.diam E) :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hD.ne')))
  exact ge_of_tendsto (hf_cont.tendsto.comp hu_tendsto) (Eventually.of_forall hle_u)

/-- Every bounded `k`-Ahlfors–David regular set has finite `k`-dimensional Hausdorff measure. -/
theorem IsADRWith.hausdorffMeasure_lt_top_of_isBounded (h : IsADRWith k C E)
    (hbd : Bornology.IsBounded E) : μH[k] E < ⊤ :=
  (h.hausdorffMeasure_le_of_isBounded hbd).trans_lt ENNReal.ofReal_lt_top

/-- Every ball of positive radius centered on a `k`-Ahlfors–David regular set meets `E` in a set
of strictly positive `k`-dimensional Hausdorff measure. -/
theorem IsADRWith.hausdorffMeasure_inter_ball_pos (h : IsADRWith k C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) : 0 < μH[k] (E ∩ Metric.ball x r) := by
  obtain ⟨y, hy, hne⟩ := h.nontrivial.exists_ne x
  have hxy : 0 < dist y x := dist_pos.mpr hne
  let r' : ℝ := min r (dist y x / 2)
  have hr'_pos : 0 < r' := lt_min hr (half_pos hxy)
  have hr'_le : r' ≤ r := min_le_left _ _
  have hr'_lt : ENNReal.ofReal r' < Metric.ediam E := by
    calc ENNReal.ofReal r'
      _ ≤ ENNReal.ofReal (dist y x / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ < ENNReal.ofReal (dist y x) :=
        (ENNReal.ofReal_lt_ofReal_iff hxy).mpr (half_lt_self hxy)
      _ = edist y x := (edist_dist y x).symm
      _ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hy hx
  have hpos : 0 < ENNReal.ofReal (C⁻¹ * r' ^ k) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr h.C_pos) (Real.rpow_pos_of_pos hr'_pos k))
  have hmono : μH[k] (E ∩ Metric.ball x r') ≤ μH[k] (E ∩ Metric.ball x r) :=
    measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball hr'_le))
  exact hpos.trans (h.lt_hausdorffMeasure_inter_ball hx hr'_pos hr'_lt |>.trans_le hmono)

/-- Every ball of positive radius centered on a `k`-Ahlfors–David regular set meets `E` in a set
of finite `k`-dimensional Hausdorff measure. -/
theorem IsADRWith.hausdorffMeasure_inter_ball_lt_top (h : IsADRWith k C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) : μH[k] (E ∩ Metric.ball x r) < ⊤ :=
  (h.hausdorffMeasure_inter_ball_lt hx hr).trans ENNReal.ofReal_lt_top

end ADRBasic

section ADRDoubling

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k C : ℝ} {E : Set X}

/-- Quantitative doubling of an Ahlfors–David regular set: if `IsADRWith k C E`, then the
subspace `↥E` is metric doubling with constant `⌈C ^ 2 * 8 ^ k⌉₊ + 1`. -/
theorem IsADRWith.isDoublingWith_subtype (h : IsADRWith k C E) :
    Metric.IsDoublingWith (Nat.ceil (C ^ 2 * (8 : ℝ) ^ k) + 1) (↥E) := by
  classical
  intro x r hr
  by_cases hdiam : Metric.ediam E ≤ ENNReal.ofReal (r / 4)
  · refine ⟨{x}, by simp, fun z _ ↦ ?_⟩
    refine mem_iUnion₂.mpr ⟨x, Finset.mem_singleton_self x, ?_⟩
    rw [Metric.mem_closedBall]
    have hed : edist (z : X) (x : X) ≤ ENNReal.ofReal (r / 4) :=
      (Metric.edist_le_ediam_of_mem z.2 x.2).trans hdiam
    have hd : dist (z : X) (x : X) ≤ r / 4 := by
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    change dist (z : X) (x : X) ≤ r / 2
    linarith
  · push Not at hdiam
    obtain ⟨S, hS_sub, hS_sep, hS_cov, -⟩ :=
      Metric.exists_maximal_isSeparatedBy (C := E ∩ Metric.closedBall (x : X) r) (half_pos hr)
    have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ S →
        F.card ≤ Nat.ceil (C ^ 2 * (8 : ℝ) ^ k) := by
      intro F hFS
      have hdisj : (F : Set X).PairwiseDisjoint (fun s ↦ E ∩ Metric.ball s (r / 4)) := by
        intro s₁ hs₁ s₂ hs₂ hne
        have hball : Disjoint (Metric.ball s₁ (r / 4)) (Metric.ball s₂ (r / 4)) :=
          hS_sep.disjoint_ball (hFS hs₁) (hFS hs₂) hne (by linarith)
        exact hball.mono inter_subset_right inter_subset_right
      have hmeas : ∀ s ∈ F, MeasurableSet (E ∩ Metric.ball s (r / 4)) := fun s _ ↦
        h.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hunion_sub : (⋃ s ∈ F, E ∩ Metric.ball s (r / 4)) ⊆ E ∩ Metric.ball (x : X) (2 * r) := by
        refine iUnion₂_subset fun s hs z hz ↦ ⟨hz.1, Metric.mem_ball.mpr ?_⟩
        have hsx : dist s (x : X) ≤ r := Metric.mem_closedBall.mp (hS_sub (hFS hs)).2
        have hzs : dist z s < r / 4 := Metric.mem_ball.mp hz.2
        linarith [dist_triangle z s (x : X)]
      have hsum_ge :
          (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (r / 4) ^ k) ≤
            ∑ s ∈ F, μH[k] (E ∩ Metric.ball s (r / 4)) := by
        calc (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (r / 4) ^ k)
          _ = ∑ _s ∈ F, ENNReal.ofReal (C⁻¹ * (r / 4) ^ k) := by simp
          _ ≤ ∑ s ∈ F, μH[k] (E ∩ Metric.ball s (r / 4)) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact (h.lt_hausdorffMeasure_inter_ball (hS_sub (hFS hs)).1 (by positivity) hdiam).le
      have hsum_eq :
          ∑ s ∈ F, μH[k] (E ∩ Metric.ball s (r / 4)) =
            μH[k] (⋃ s ∈ F, E ∩ Metric.ball s (r / 4)) :=
        (measure_biUnion_finset hdisj hmeas).symm
      have hlt_top :
          (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (r / 4) ^ k) <
            ENNReal.ofReal (C * (2 * r) ^ k) :=
        calc (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (r / 4) ^ k)
          _ ≤ μH[k] (⋃ s ∈ F, E ∩ Metric.ball s (r / 4)) := hsum_ge.trans_eq hsum_eq
          _ ≤ μH[k] (E ∩ Metric.ball (x : X) (2 * r)) := measure_mono hunion_sub
          _ < ENNReal.ofReal (C * (2 * r) ^ k) :=
            h.hausdorffMeasure_inter_ball_lt x.2 (by positivity)
      have hreal : (F.card : ℝ) * (C⁻¹ * (r / 4) ^ k) < C * (2 * r) ^ k := by
        have hcast : (F.card : ℝ≥0∞) = ENNReal.ofReal (F.card : ℝ) := by simp
        rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at hlt_top
        exact (ENNReal.ofReal_lt_ofReal_iff
          (mul_pos h.C_pos (Real.rpow_pos_of_pos (by positivity) k))).mp hlt_top
      have hC_pos : 0 < C := h.C_pos
      have hr4_pos : 0 < (r / 4) ^ k := Real.rpow_pos_of_pos (by positivity) k
      have hratio : (2 * r) ^ k / (r / 4) ^ k = (8 : ℝ) ^ k := by
        rw [← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      have hcard_lt : (F.card : ℝ) < C ^ 2 * (8 : ℝ) ^ k := by
        have h1 : (F.card : ℝ) < (C * (2 * r) ^ k) / (C⁻¹ * (r / 4) ^ k) :=
          (lt_div_iff₀ (mul_pos (inv_pos.mpr hC_pos) hr4_pos)).mpr hreal
        have h2 : (C * (2 * r) ^ k) / (C⁻¹ * (r / 4) ^ k) = C ^ 2 * (8 : ℝ) ^ k := by
          rw [← hratio]
          field_simp
        linarith
      exact_mod_cast (hcard_lt.le.trans (Nat.le_ceil _))
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨F, hFS, hFcard⟩ :=
        (Set.Infinite.exists_subset_card_eq hinf (Nat.ceil (C ^ 2 * (8 : ℝ) ^ k) + 1))
      have hle := hfin_bound F hFS
      omega
    let Sfin : Finset X := hS_fin.toFinset
    have hSfin_mem : ∀ s ∈ Sfin, s ∈ E := fun s hs ↦ (hS_sub (hS_fin.mem_toFinset.mp hs)).1
    let T : Finset (↥E) := Sfin.preimage (Subtype.val : ↥E → X) Subtype.val_injective.injOn
    refine ⟨T, ?_, fun z hz ↦ ?_⟩
    · have hcard : T.card ≤ Sfin.card := Finset.card_le_card_of_injOn Subtype.val
        (fun _ ha ↦ Finset.mem_preimage.mp ha) Subtype.val_injective.injOn
      have hle := hfin_bound Sfin (by simp [Sfin])
      omega
    · have hz_mem : (z : X) ∈ E ∩ Metric.closedBall (x : X) r := ⟨z.2, hz⟩
      rcases mem_iUnion₂.mp (hS_cov hz_mem) with ⟨s, hs, hzs⟩
      have hs_fin : s ∈ Sfin := hS_fin.mem_toFinset.mpr hs
      refine mem_iUnion₂.mpr ⟨⟨s, hSfin_mem s hs_fin⟩, ?_, ?_⟩
      · exact Finset.mem_preimage.mpr hs_fin
      · exact Metric.ball_subset_closedBall hzs

/-- Every `k`-Ahlfors–David regular set is a doubling metric space in the subspace metric. -/
theorem IsADRWith.isDoubling_subtype (h : IsADRWith k C E) : Metric.IsDoubling (↥E) :=
  h.isDoublingWith_subtype.isDoubling

end ADRDoubling

section ADRWitnesses

/-- Any nondegenerate closed real interval `[a, b]` (`a < b`) is `1`-Ahlfors–David regular with
constant `3`. -/
theorem isADRWith_Icc_real {a b : ℝ} (hab : a < b) : IsADRWith 1 3 (Set.Icc a b) := by
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  refine ⟨isClosed_Icc, ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩,
    by norm_num, ?_, ?_⟩
  · intro x hx r hr hrd
    rw [h1, Real.rpow_one, Real.ball_eq_Ioo]
    have hdiam : Metric.ediam (Set.Icc a b) = ENNReal.ofReal (b - a) := by
      rw [Real.ediam_Icc]
    rw [hdiam] at hrd
    have hr_lt : r < b - a := (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mp hrd
    have hsub :
        Set.Ioo (max a (x - r)) (min b (x + r)) ⊆ Set.Icc a b ∩ Set.Ioo (x - r) (x + r) := by
      intro z hz
      exact ⟨⟨(le_max_left a (x - r)).trans hz.1.le, hz.2.le.trans (min_le_left b (x + r))⟩,
        (le_max_right a (x - r)).trans_lt hz.1, hz.2.trans_le (min_le_right b (x + r))⟩
    have hlen : r ≤ min b (x + r) - max a (x - r) := by
      rcases le_total (x - r) a with hleft | hleft <;>
        rcases le_total b (x + r) with hright | hright
      · rw [max_eq_left hleft, min_eq_left hright]
        linarith
      · rw [max_eq_left hleft, min_eq_right hright]
        linarith [hx.1]
      · rw [max_eq_right hleft, min_eq_left hright]
        linarith [hx.2]
      · rw [max_eq_right hleft, min_eq_right hright]
        linarith
    have hlt_real : (3 : ℝ)⁻¹ * r < min b (x + r) - max a (x - r) := by linarith
    calc ENNReal.ofReal ((3 : ℝ)⁻¹ * r)
      _ < ENNReal.ofReal (min b (x + r) - max a (x - r)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_real
      _ = volume (Set.Ioo (max a (x - r)) (min b (x + r))) := (Real.volume_Ioo).symm
      _ ≤ volume (Set.Icc a b ∩ Set.Ioo (x - r) (x + r)) := measure_mono hsub
  · intro x _ r hr
    rw [h1, Real.rpow_one]
    calc volume (Set.Icc a b ∩ Metric.ball x r)
      _ ≤ volume (Metric.ball x r) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (2 * r) := by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]
        congr 1
        ring
      _ < ENNReal.ofReal (3 * r) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- The real line `ℝ` is `1`-Ahlfors–David regular with constant `3`. -/
theorem isADRWith_univ_real : IsADRWith 1 3 (Set.univ : Set ℝ) := by
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  refine ⟨isClosed_univ, ⟨0, trivial, 1, trivial, zero_ne_one⟩, by norm_num, ?_, ?_⟩
  · intro x _ r hr _
    rw [h1, Real.rpow_one, univ_inter, Real.ball_eq_Ioo, Real.volume_Ioo]
    have hsub : x + r - (x - r) = 2 * r := by ring
    rw [hsub]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  · intro x _ r hr
    rw [h1, Real.rpow_one, univ_inter, Real.ball_eq_Ioo, Real.volume_Ioo]
    have hsub : x + r - (x - r) = 2 * r := by ring
    rw [hsub]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end ADRWitnesses

section BigPieces

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A set `E` has *big pieces of `ℱ`* at dimension `k` with constant `θ` if `0 < θ` and for every
`x ∈ E` and `0 < R` there exists `G ∈ ℱ` such that
`ENNReal.ofReal θ * μH[k] (Metric.ball x R ∩ E) ≤ μH[k] (Metric.ball x R ∩ E ∩ G)`. -/
def HasBigPiecesWith (k θ : ℝ) (ℱ : Set (Set X)) (E : Set X) : Prop :=
  0 < θ ∧ ∀ x ∈ E, ∀ R : ℝ, 0 < R →
    ∃ G ∈ ℱ, ENNReal.ofReal θ * μH[k] (Metric.ball x R ∩ E) ≤
      μH[k] (Metric.ball x R ∩ E ∩ G)

/-- Explicit equational unfolding of `HasBigPiecesWith`. -/
lemma hasBigPiecesWith_def (k θ : ℝ) (ℱ : Set (Set X)) (E : Set X) :
    HasBigPiecesWith k θ ℱ E =
      (0 < θ ∧ ∀ x ∈ E, ∀ R : ℝ, 0 < R →
        ∃ G ∈ ℱ, ENNReal.ofReal θ * μH[k] (Metric.ball x R ∩ E) ≤
          μH[k] (Metric.ball x R ∩ E ∩ G)) :=
  rfl

/-- Characterization of `HasBigPiecesWith k θ ℱ E`. -/
@[simp, grind =]
lemma hasBigPiecesWith_iff {k θ : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    HasBigPiecesWith k θ ℱ E ↔
      0 < θ ∧ ∀ x ∈ E, ∀ R : ℝ, 0 < R →
        ∃ G ∈ ℱ, ENNReal.ofReal θ * μH[k] (Metric.ball x R ∩ E) ≤
          μH[k] (Metric.ball x R ∩ E ∩ G) :=
  Iff.rfl

/-- The quantitative Big-Pieces operator: `bigPiecesWith k C θ ℱ` is the collection of sets `E`
that are `k`-Ahlfors–David regular with constant `C` and have big pieces of `ℱ` with constant
`θ`. -/
def bigPiecesWith (k C θ : ℝ) (ℱ : Set (Set X)) : Set (Set X) :=
  {E | IsADRWith k C E ∧ HasBigPiecesWith k θ ℱ E}

/-- Explicit equational unfolding of `bigPiecesWith`. -/
lemma bigPiecesWith_def (k C θ : ℝ) (ℱ : Set (Set X)) :
    bigPiecesWith k C θ ℱ = {E | IsADRWith k C E ∧ HasBigPiecesWith k θ ℱ E} :=
  rfl

/-- Membership characterization for `bigPiecesWith`. -/
@[simp, grind =]
lemma mem_bigPiecesWith_iff {k C θ : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    E ∈ bigPiecesWith k C θ ℱ ↔ IsADRWith k C E ∧ HasBigPiecesWith k θ ℱ E :=
  Iff.rfl

/-- The existential Big-Pieces operator `BP(ℱ)`: the collection of sets `E` belonging to
`bigPiecesWith k C θ ℱ` for some regularity constant `C` and big-pieces constant `θ`. -/
def bigPieces (k : ℝ) (ℱ : Set (Set X)) : Set (Set X) :=
  {E | ∃ C θ : ℝ, E ∈ bigPiecesWith k C θ ℱ}

/-- Explicit equational unfolding of `bigPieces`. -/
lemma bigPieces_def (k : ℝ) (ℱ : Set (Set X)) :
    bigPieces k ℱ = {E | ∃ C θ : ℝ, E ∈ bigPiecesWith k C θ ℱ} :=
  rfl

/-- Membership characterization for `bigPieces`. -/
@[simp, grind =]
lemma mem_bigPieces_iff {k : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    E ∈ bigPieces k ℱ ↔ ∃ C θ : ℝ, E ∈ bigPiecesWith k C θ ℱ :=
  Iff.rfl

/-- Quantitative iterated Big-Pieces operator indexed by a list of `(C, θ)` parameter pairs. -/
def bigPiecesQuant (k : ℝ) (ℱ : Set (Set X)) : List (ℝ × ℝ) → Set (Set X)
  | [] => ℱ
  | (C, θ) :: rest => bigPiecesWith k C θ (bigPiecesQuant k ℱ rest)

/-- Zero iterations of `bigPiecesQuant` return the base family `ℱ`. -/
@[simp, grind =]
lemma bigPiecesQuant_nil (k : ℝ) (ℱ : Set (Set X)) :
    bigPiecesQuant k ℱ [] = ℱ :=
  rfl

/-- One step of `bigPiecesQuant` applies `bigPiecesWith`. -/
@[simp, grind =]
lemma bigPiecesQuant_cons (k C θ : ℝ) (ℱ : Set (Set X)) (rest : List (ℝ × ℝ)) :
    bigPiecesQuant k ℱ ((C, θ) :: rest) = bigPiecesWith k C θ (bigPiecesQuant k ℱ rest) :=
  rfl

/-- The `j`-fold iterated Big-Pieces class `BP^j(ℱ)`: the union of `bigPiecesQuant k ℱ params`
over all parameter lists `params` of length `j`. -/
def bigPiecesIter (k : ℝ) (ℱ : Set (Set X)) (j : ℕ) : Set (Set X) :=
  {E | ∃ params : List (ℝ × ℝ), params.length = j ∧ E ∈ bigPiecesQuant k ℱ params}

/-- Explicit equational unfolding of `bigPiecesIter`. -/
lemma bigPiecesIter_def (k : ℝ) (ℱ : Set (Set X)) (j : ℕ) :
    bigPiecesIter k ℱ j =
      {E | ∃ params : List (ℝ × ℝ), params.length = j ∧ E ∈ bigPiecesQuant k ℱ params} :=
  rfl

/-- Membership characterization for `bigPiecesIter`. -/
@[simp, grind =]
lemma mem_bigPiecesIter_iff {k : ℝ} {ℱ : Set (Set X)} {j : ℕ} {E : Set X} :
    E ∈ bigPiecesIter k ℱ j ↔
      ∃ params : List (ℝ × ℝ), params.length = j ∧ E ∈ bigPiecesQuant k ℱ params :=
  Iff.rfl

/-- Zero iterations of `bigPiecesIter` return `ℱ`. -/
@[simp]
lemma bigPiecesIter_zero (k : ℝ) (ℱ : Set (Set X)) :
    bigPiecesIter k ℱ 0 = ℱ := by
  ext E
  simp

/-- One iteration of `bigPiecesIter` coincides with `bigPieces`. -/
@[simp]
lemma bigPiecesIter_one (k : ℝ) (ℱ : Set (Set X)) :
    bigPiecesIter k ℱ 1 = bigPieces k ℱ := by
  ext E
  constructor
  · rintro ⟨params, hlen, hmem⟩
    rcases List.length_eq_one_iff.mp hlen with ⟨⟨C, θ⟩, rfl⟩
    exact ⟨C, θ, hmem⟩
  · rintro ⟨C, θ, hmem⟩
    exact ⟨[(C, θ)], rfl, hmem⟩

/-- Characterization of `bigPiecesIter` at step `j + 1`. -/
lemma mem_bigPiecesIter_succ_iff {k : ℝ} {ℱ : Set (Set X)} {j : ℕ} {E : Set X} :
    E ∈ bigPiecesIter k ℱ (j + 1) ↔
      ∃ C θ : ℝ, ∃ rest : List (ℝ × ℝ),
        rest.length = j ∧ E ∈ bigPiecesWith k C θ (bigPiecesQuant k ℱ rest) := by
  constructor
  · rintro ⟨params, hlen, hmem⟩
    cases params with
    | nil => simp at hlen
    | cons hd rest =>
      rcases hd with ⟨C, θ⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact ⟨C, θ, rest, hlen, hmem⟩
  · rintro ⟨C, θ, rest, hlen, hmem⟩
    exact ⟨(C, θ) :: rest, by simp [hlen], hmem⟩

/-- Characterization of `bigPiecesIter` at `j = 2`. -/
lemma mem_bigPiecesIter_two_iff {k : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    E ∈ bigPiecesIter k ℱ 2 ↔
      ∃ C₁ θ₁ C₂ θ₂ : ℝ, E ∈ bigPiecesWith k C₁ θ₁ (bigPiecesWith k C₂ θ₂ ℱ) := by
  rw [mem_bigPiecesIter_succ_iff]
  constructor
  · rintro ⟨C₁, θ₁, rest, hlen, hmem⟩
    rcases List.length_eq_one_iff.mp hlen with ⟨⟨C₂, θ₂⟩, rfl⟩
    exact ⟨C₁, θ₁, C₂, θ₂, hmem⟩
  · rintro ⟨C₁, θ₁, C₂, θ₂, hmem⟩
    exact ⟨C₁, θ₁, [(C₂, θ₂)], rfl, hmem⟩

/-- The big-pieces constant is strictly positive. -/
lemma HasBigPiecesWith.θ_pos {k θ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (h : HasBigPiecesWith k θ ℱ E) : 0 < θ :=
  h.1

/-- Decreasing the big-pieces constant preserves `HasBigPiecesWith`. -/
lemma HasBigPiecesWith.mono_const {k θ θ' : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hθ' : 0 < θ') (hle : θ' ≤ θ) (h : HasBigPiecesWith k θ ℱ E) :
    HasBigPiecesWith k θ' ℱ E := by
  refine ⟨hθ', fun x hx R hR ↦ ?_⟩
  obtain ⟨G, hG, hmeas⟩ := h.2 x hx R hR
  exact ⟨G, hG,
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) bot_le).trans hmeas⟩

/-- Enlarging the target family preserves `HasBigPiecesWith`. -/
lemma HasBigPiecesWith.mono_family {k θ : ℝ} {ℱ ℱ' : Set (Set X)} {E : Set X}
    (hsub : ℱ ⊆ ℱ') (h : HasBigPiecesWith k θ ℱ E) :
    HasBigPiecesWith k θ ℱ' E := by
  refine ⟨h.1, fun x hx R hR ↦ ?_⟩
  obtain ⟨G, hG, hmeas⟩ := h.2 x hx R hR
  exact ⟨G, hsub hG, hmeas⟩

/-- Monotonicity of `bigPiecesWith` in the regularity constant, big-pieces constant, and family. -/
theorem bigPiecesWith_mono {k C C' θ θ' : ℝ} {ℱ ℱ' : Set (Set X)}
    (hCC' : C ≤ C') (hθ' : 0 < θ') (hθ : θ' ≤ θ) (hℱ : ℱ ⊆ ℱ') :
    bigPiecesWith k C θ ℱ ⊆ bigPiecesWith k C' θ' ℱ' :=
  fun _ ⟨hADR, hBP⟩ ↦ ⟨hADR.mono hCC', (hBP.mono_const hθ' hθ).mono_family hℱ⟩

/-- Enlarging the target family preserves `bigPieces`. -/
theorem bigPieces_mono {k : ℝ} {ℱ ℱ' : Set (Set X)} (hℱ : ℱ ⊆ ℱ') :
    bigPieces k ℱ ⊆ bigPieces k ℱ' :=
  fun _ ⟨C, θ, hmem⟩ ↦ ⟨C, θ, bigPiecesWith_mono le_rfl hmem.2.θ_pos le_rfl hℱ hmem⟩

/-- Every `k`-Ahlfors–David regular member of `ℱ` belongs to `bigPiecesWith k C 1 ℱ`. -/
theorem mem_bigPiecesWith_self {k C : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hEℱ : E ∈ ℱ) (hADR : IsADRWith k C E) :
    E ∈ bigPiecesWith k C 1 ℱ := by
  refine ⟨hADR, one_pos, fun x _ R _ ↦ ⟨E, hEℱ, ?_⟩⟩
  simp

/-- Enlarging the base family preserves `bigPiecesQuant`. -/
theorem bigPiecesQuant_mono {k : ℝ} {ℱ ℱ' : Set (Set X)} (hℱ : ℱ ⊆ ℱ') :
    ∀ params : List (ℝ × ℝ), bigPiecesQuant k ℱ params ⊆ bigPiecesQuant k ℱ' params
  | [] => hℱ
  | (_, _) :: rest => fun _ ⟨hADR, hBP⟩ ↦
      ⟨hADR, hBP.mono_family (bigPiecesQuant_mono hℱ rest)⟩

/-- Enlarging the base family preserves `bigPiecesIter`. -/
theorem bigPiecesIter_mono {k : ℝ} {ℱ ℱ' : Set (Set X)} (hℱ : ℱ ⊆ ℱ') (j : ℕ) :
    bigPiecesIter k ℱ j ⊆ bigPiecesIter k ℱ' j :=
  fun _ ⟨params, hlen, hmem⟩ ↦ ⟨params, hlen, bigPiecesQuant_mono hℱ params hmem⟩

end BigPieces

end Papers.arxiv_2108_01581

