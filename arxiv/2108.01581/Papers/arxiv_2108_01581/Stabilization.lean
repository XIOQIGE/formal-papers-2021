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

public import Papers.arxiv_2108_01581.UnboundedCase
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular

/-!
# Stabilization of the Iterated Big-Pieces Operator

This module formalizes quantitative parameter reduction and exact stabilization
$\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ ($j \ge 2$) for the iterated Big-Pieces
operator in metric spaces, together with compatibility bridges to
`MeasureTheory.IsAhlforsRegularUpTo` and `MeasureTheory.IsAhlforsDavidRegularSet` and a concrete
disconnected witness on $\mathbb{R}$, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_01581.bigPiecesWith_three_subset_two`: quantitative reduction of three
  Big-Pieces iterations into two iterations using `supersetADRConst` and `supersetBPConst`.
* `Papers.arxiv_2108_01581.exists_two_params_bigPiecesQuant_subset`: every quantitative $j$-fold
  iterated Big-Pieces class (`2 ≤ j`) is contained in a two-fold quantitative Big-Pieces class.
* `Papers.arxiv_2108_01581.subset_bigPieces_of_isADR`,
  `Papers.arxiv_2108_01581.bigPieces_subset_bigPiecesIter_two`,
  `Papers.arxiv_2108_01581.bigPiecesIter_succ_eq_of_two_le`,
  `Papers.arxiv_2108_01581.bigPiecesIter_eq_two_of_two_le`,
  `Papers.arxiv_2108_01581.bigPiecesIter_gt_two_eq_two`: upward inclusions and exact
  set-theoretic stabilization $\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ for all
  $j \ge 2$.
* `Papers.arxiv_2108_01581.IsADRWith.isAhlforsRegularUpTo`,
  `Papers.arxiv_2108_01581.IsADR.isAhlforsDavidRegularSet`: canonical bridges to
  `PaperLib.MeasureTheory.Geometric.AhlforsRegular`.
* `Papers.arxiv_2108_01581.exists_bigPiecesIter_stabilization_witness_real`: concrete
  $1$-dimensional two-interval witness $[0, 1] \cup [2, 3] \notin \mathcal{F}$ belonging to
  $\mathrm{BP}^3(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$.

## Source correspondence

* `\label{c:cor-1}` (`BP_-_FINAL.tex`, Section 3, `arXiv:2108.01581`) —
  `Papers.arxiv_2108_01581.bigPiecesWith_three_subset_two`,
  `Papers.arxiv_2108_01581.exists_two_params_bigPiecesQuant_subset`,
  `Papers.arxiv_2108_01581.bigPiecesIter_succ_eq_of_two_le`,
  `Papers.arxiv_2108_01581.bigPiecesIter_eq_two_of_two_le`,
  `Papers.arxiv_2108_01581.bigPiecesIter_gt_two_eq_two`.

## Formalization Notes

* In `\label{c:cor-1}` of `arXiv:2108.01581`, decreasing the Big-Pieces constants to absorb the
  quantitative constant change from `\label{t:thm-1}` yields a quantitative *inclusion* of the
  fixed-parameter $j$-fold class into a two-fold class (`exists_two_params_bigPiecesQuant_subset`)
  and exact *set equality* $\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ for the
  existential iterated operator (`bigPiecesIter_eq_two_of_two_le`), whereas no single pair
  $(\theta_1', \theta_2')$ gives set equality with a fixed-parameter $j$-fold class in general
  (see `Papers.arxiv_2108_01581.exists_counterexample_fixed_theta_bigPieces_eq` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_01581

open MeasureTheory Set
open scoped ENNReal MeasureTheory

section Stabilization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Quantitative three-to-two Big-Pieces reduction**: three quantitative applications of
`bigPiecesWith` are contained in two applications with inner constants given by `supersetADRConst`
and `supersetBPConst`. -/
theorem bigPiecesWith_three_subset_two
    {k C₁ θ₁ C₂ θ₂ C₃ θ₃ : ℝ} {ℱ : Set (Set X)} :
    bigPiecesWith k C₁ θ₁ (bigPiecesWith k C₂ θ₂ (bigPiecesWith k C₃ θ₃ ℱ)) ⊆
      bigPiecesWith k C₁ θ₁
        (bigPiecesWith k (supersetADRConst k C₂ θ₂ C₃) (supersetBPConst k C₂ θ₂ C₃ θ₃) ℱ) := by
  intro E hE
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases hasBigPiecesWith_iff.mp hE_bp with ⟨hθ₁, hE_pieces⟩
  refine mem_bigPiecesWith_iff.mpr ⟨hE_adr, hasBigPiecesWith_iff.mpr ⟨hθ₁, fun x hx R hR ↦ ?_⟩⟩
  obtain ⟨E', hE'_mem, hE'_meas⟩ := hE_pieces x hx R hR
  obtain ⟨F', hE'F', -, hF'_mem⟩ := exists_superset_bigPiecesWith hE'_mem
  refine ⟨F', hF'_mem, hE'_meas.trans (measure_mono ?_)⟩
  exact inter_subset_inter_right (Metric.ball x R ∩ E) hE'F'

/-- **Quantitative `j`-to-`2` Big-Pieces parameter reduction**: for every parameter list `params`
of length `2 ≤ params.length`, there exist valid regularity and Big-Pieces constants
`1 < C₁'`, `0 < θ₁'`, `1 < C₂'`, `0 < θ₂'` such that `bigPiecesQuant k ℱ params` is contained in
`bigPiecesWith k C₁' θ₁' (bigPiecesWith k C₂' θ₂' ℱ)`. -/
theorem exists_two_params_bigPiecesQuant_subset
    {k : ℝ} {ℱ : Set (Set X)} :
    ∀ {params : List (ℝ × ℝ)}, 2 ≤ params.length →
      ∃ C₁' θ₁' C₂' θ₂' : ℝ,
        1 < C₁' ∧ 0 < θ₁' ∧ 1 < C₂' ∧ 0 < θ₂' ∧
        bigPiecesQuant k ℱ params ⊆ bigPiecesWith k C₁' θ₁' (bigPiecesWith k C₂' θ₂' ℱ)
  | [], hlen => by simp at hlen
  | [_], hlen => by simp at hlen
  | [(C₁, θ₁), (C₂, θ₂)], _ => by
    by_cases hne : (bigPiecesQuant k ℱ [(C₁, θ₁), (C₂, θ₂)]).Nonempty
    · obtain ⟨E, hE⟩ := hne
      simp only [bigPiecesQuant_cons, bigPiecesQuant_nil] at hE
      rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
      obtain ⟨x₀, hx₀⟩ := hE_adr.nonempty
      obtain ⟨H, hH, -⟩ := (hasBigPiecesWith_iff.mp hE_bp).2 x₀ hx₀ 1 one_pos
      rcases mem_bigPiecesWith_iff.mp hH with ⟨hH_adr, hH_bp⟩
      exact ⟨C₁, θ₁, C₂, θ₂, hE_adr.one_lt_C, hE_bp.θ_pos, hH_adr.one_lt_C, hH_bp.θ_pos,
        Subset.rfl⟩
    · refine ⟨2, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact empty_subset _
  | (C₁, θ₁) :: p₂ :: p₃ :: rest, _ => by
    let tail : List (ℝ × ℝ) := p₂ :: p₃ :: rest
    have htail_len : 2 ≤ tail.length := by simp [tail]
    obtain ⟨C₂', θ₂', C₃', θ₃', hC₂', hθ₂', hC₃', hθ₃', hsub_tail⟩ :=
      exists_two_params_bigPiecesQuant_subset htail_len
    by_cases hne : (bigPiecesQuant k ℱ ((C₁, θ₁) :: tail)).Nonempty
    · obtain ⟨E, hE⟩ := hne
      rw [bigPiecesQuant_cons] at hE
      rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
      refine ⟨C₁, θ₁, supersetADRConst k C₂' θ₂' C₃', supersetBPConst k C₂' θ₂' C₃' θ₃',
        hE_adr.one_lt_C, hE_bp.θ_pos, one_lt_supersetADRConst hC₂' hθ₂' hC₃',
        supersetBPConst_pos hC₂' hθ₂' hC₃' hθ₃', ?_⟩
      rw [bigPiecesQuant_cons]
      exact (bigPiecesWith_mono le_rfl hE_bp.θ_pos le_rfl hsub_tail).trans
        bigPiecesWith_three_subset_two
    · refine ⟨2, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact empty_subset _

/-- Every family `ℱ` of `k`-Ahlfors–David regular sets is contained in `bigPieces k ℱ`. -/
theorem subset_bigPieces_of_isADR {k : ℝ} {ℱ : Set (Set X)}
    (hℱ : ∀ G ∈ ℱ, IsADR k G) :
    ℱ ⊆ bigPieces k ℱ := by
  intro E hE
  obtain ⟨C, hADR⟩ := hℱ E hE
  exact mem_bigPieces_iff.mpr ⟨C, 1, mem_bigPiecesWith_self hE hADR⟩

/-- Every set in `bigPieces k ℱ` belongs to `bigPiecesIter k ℱ 2`. -/
theorem bigPieces_subset_bigPiecesIter_two {k : ℝ} {ℱ : Set (Set X)} :
    bigPieces k ℱ ⊆ bigPiecesIter k ℱ 2 := by
  intro E hE
  rcases mem_bigPieces_iff.mp hE with ⟨C, θ, hmem⟩
  exact mem_bigPiecesIter_two_iff.mpr
    ⟨C, 1, C, θ, mem_bigPiecesWith_self hmem (mem_bigPiecesWith_iff.mp hmem).1⟩

/-- Upward inclusion `BP^j(ℱ) ⊆ BP^{j + 1}(ℱ)` for every `1 ≤ j`. -/
private lemma bigPiecesIter_subset_succ_of_one_le {k : ℝ} {ℱ : Set (Set X)} {j : ℕ}
    (hj : 1 ≤ j) :
    bigPiecesIter k ℱ j ⊆ bigPiecesIter k ℱ (j + 1) := by
  cases j with
  | zero => omega
  | succ m =>
    intro E hE
    rcases mem_bigPiecesIter_succ_iff.mp hE with ⟨C, θ, rest, hlen, hmem⟩
    have hADR : IsADRWith k C E := (mem_bigPiecesWith_iff.mp hmem).1
    have hself : E ∈ bigPiecesWith k C 1 (bigPiecesQuant k ℱ ((C, θ) :: rest)) :=
      mem_bigPiecesWith_self hmem hADR
    exact mem_bigPiecesIter_succ_iff.mpr ⟨C, 1, (C, θ) :: rest, by simp [hlen], hself⟩

/-- Upward inclusion `BP^2(ℱ) ⊆ BP^j(ℱ)` for every `2 ≤ j`. -/
private lemma bigPiecesIter_two_subset_of_two_le {k : ℝ} {ℱ : Set (Set X)} :
    ∀ {j : ℕ}, 2 ≤ j → bigPiecesIter k ℱ 2 ⊆ bigPiecesIter k ℱ j
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, _ => Subset.rfl
  | m + 3, _ =>
    (bigPiecesIter_two_subset_of_two_le (j := m + 2) (by omega)).trans
      (bigPiecesIter_subset_succ_of_one_le (by omega))

/-- Downward inclusion `BP^j(ℱ) ⊆ BP^2(ℱ)` for every `2 ≤ j`. -/
private lemma bigPiecesIter_subset_two_of_two_le {k : ℝ} {ℱ : Set (Set X)} {j : ℕ}
    (hj : 2 ≤ j) :
    bigPiecesIter k ℱ j ⊆ bigPiecesIter k ℱ 2 := by
  intro E hE
  rcases mem_bigPiecesIter_iff.mp hE with ⟨params, hlen, hmem⟩
  obtain ⟨C₁', θ₁', C₂', θ₂', -, -, -, -, hsub⟩ :=
    exists_two_params_bigPiecesQuant_subset (k := k) (ℱ := ℱ) (hlen ▸ hj)
  exact mem_bigPiecesIter_two_iff.mpr ⟨C₁', θ₁', C₂', θ₂', hsub hmem⟩

/-- **Exact stabilization of the iterated Big-Pieces operator**: for every `2 ≤ j`,
`bigPiecesIter k ℱ j = bigPiecesIter k ℱ 2`. -/
theorem bigPiecesIter_eq_two_of_two_le {k : ℝ} {ℱ : Set (Set X)} {j : ℕ}
    (hj : 2 ≤ j) :
    bigPiecesIter k ℱ j = bigPiecesIter k ℱ 2 :=
  Subset.antisymm (bigPiecesIter_subset_two_of_two_le hj)
    (bigPiecesIter_two_subset_of_two_le hj)

/-- Stepwise stabilization `BP^{j + 1}(ℱ) = BP^j(ℱ)` for every `2 ≤ j`. -/
theorem bigPiecesIter_succ_eq_of_two_le {k : ℝ} {ℱ : Set (Set X)} {j : ℕ}
    (hj : 2 ≤ j) :
    bigPiecesIter k ℱ (j + 1) = bigPiecesIter k ℱ j := by
  rw [bigPiecesIter_eq_two_of_two_le (Nat.le_succ_of_le hj), bigPiecesIter_eq_two_of_two_le hj]

/-- Stabilization of `bigPiecesIter` for every `2 < j`: `BP^j(ℱ) = BP^2(ℱ)`. -/
theorem bigPiecesIter_gt_two_eq_two {k : ℝ} {ℱ : Set (Set X)} {j : ℕ}
    (hj : 2 < j) :
    bigPiecesIter k ℱ j = bigPiecesIter k ℱ 2 :=
  bigPiecesIter_eq_two_of_two_le hj.le

end Stabilization

section HorizonBridge

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every set satisfying `IsADRWith k C E` satisfies
`MeasureTheory.IsAhlforsRegularUpTo (μH[k]) k C⁻¹ (C * 2 ^ k) (Metric.ediam E) E`. -/
theorem IsADRWith.isAhlforsRegularUpTo {k C : ℝ} {E : Set X}
    (h : IsADRWith k C E) :
    MeasureTheory.IsAhlforsRegularUpTo (μH[k]) k C⁻¹ (C * (2 : ℝ) ^ k) (Metric.ediam E) E := by
  rw [MeasureTheory.isAhlforsRegularUpTo_iff]
  refine ⟨h.nonneg_dim, inv_pos.mpr h.C_pos,
    mul_pos h.C_pos (Real.rpow_pos_of_pos zero_lt_two k), h.ediam_pos, ?_⟩
  intro x hx r hr hrR
  refine ⟨?_, ?_⟩
  · exact (h.lt_hausdorffMeasure_inter_ball hx hr hrR).le.trans
      (measure_mono (inter_subset_inter_right E Metric.ball_subset_closedBall))
  · have hcb : E ∩ Metric.closedBall x r ⊆ E ∩ Metric.ball x (2 * r) := fun y ⟨hyE, hyB⟩ ↦
      ⟨hyE, Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hyB])⟩
    calc μH[k] (E ∩ Metric.closedBall x r)
      _ ≤ μH[k] (E ∩ Metric.ball x (2 * r)) := measure_mono hcb
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ k) :=
        (h.hausdorffMeasure_inter_ball_lt hx (by positivity)).le
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ k * r ^ k) := by
        rw [Real.mul_rpow zero_le_two hr.le, mul_assoc]

/-- Every set satisfying `IsADR k E` is an `IsAhlforsDavidRegularSet k E`. -/
theorem IsADR.isAhlforsDavidRegularSet {k : ℝ} {E : Set X}
    (h : IsADR k E) :
    MeasureTheory.IsAhlforsDavidRegularSet k E := by
  obtain ⟨C, hC⟩ := h
  exact MeasureTheory.isAhlforsDavidRegularSet_iff.mpr
    ⟨μH[k], MeasureTheory.isUnifLocAhlforsRegularOn_iff.mpr
      ⟨C⁻¹, C * (2 : ℝ) ^ k, Metric.ediam E, hC.isAhlforsRegularUpTo⟩⟩

end HorizonBridge

section StabilizationWitness

/-- Lower Lebesgue measure bound for `Icc a b ∩ ball x r` when `0 < r ≤ b - a`. -/
private lemma volume_Icc_inter_ball_ge {a b x r : ℝ}
    (hx : x ∈ Set.Icc a b) (hr : 0 < r) (hr_le : r ≤ b - a) :
    ENNReal.ofReal r ≤ volume (Set.Icc a b ∩ Metric.ball x r) := by
  rw [Real.ball_eq_Ioo]
  have hsub :
      Set.Ioo (max a (x - r)) (min b (x + r)) ⊆ Set.Icc a b ∩ Set.Ioo (x - r) (x + r) :=
    fun z hz ↦ ⟨⟨(le_max_left a (x - r)).trans hz.1.le, hz.2.le.trans (min_le_left b (x + r))⟩,
      (le_max_right a (x - r)).trans_lt hz.1, hz.2.trans_le (min_le_right b (x + r))⟩
  have hlen : r ≤ min b (x + r) - max a (x - r) := by
    rcases le_total (x - r) a with hleft | hleft <;>
      rcases le_total b (x + r) with hright | hright
    · rw [max_eq_left hleft, min_eq_left hright]; exact hr_le
    · rw [max_eq_left hleft, min_eq_right hright]; linarith [hx.1]
    · rw [max_eq_right hleft, min_eq_left hright]; linarith [hx.2]
    · rw [max_eq_right hleft, min_eq_right hright]; linarith
  calc ENNReal.ofReal r
    _ ≤ ENNReal.ofReal (min b (x + r) - max a (x - r)) := ENNReal.ofReal_le_ofReal hlen
    _ = volume (Set.Ioo (max a (x - r)) (min b (x + r))) := Real.volume_Ioo.symm
    _ ≤ volume (Set.Icc a b ∩ Set.Ioo (x - r) (x + r)) := measure_mono hsub

/-- The disconnected two-interval union `[0, 1] ∪ [2, 3] ⊆ ℝ` satisfies `IsADRWith 1 4`. -/
private lemma isADRWith_two_Icc_real :
    IsADRWith 1 4 (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) := by
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  have hE_sub : E ⊆ Set.Icc (0 : ℝ) 3 := by
    rintro z (⟨h0, h1⟩ | ⟨h2, h3⟩) <;> exact ⟨by linarith, by linarith⟩
  have hediam_le : Metric.ediam E ≤ ENNReal.ofReal 3 :=
    (Metric.ediam_mono hE_sub).trans_eq (by rw [Real.ediam_Icc]; norm_num)
  refine ⟨isClosed_Icc.union isClosed_Icc,
    ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩, 1, Or.inl ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    by norm_num, ?_, ?_⟩
  · intro x hx r hr hrd
    rw [h1, Real.rpow_one]
    have hr3 : r < 3 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (hrd.trans_le hediam_le)
    let r' : ℝ := min r 1
    have hr'_pos : 0 < r' := lt_min hr zero_lt_one
    have hr'_le_r : r' ≤ r := min_le_left _ _
    have hlt_r' : ENNReal.ofReal ((4 : ℝ)⁻¹ * r) < ENNReal.ofReal r' := by
      refine (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr ?_
      have hr3_le : r / 3 ≤ r' := le_min (by linarith) (by linarith)
      linarith
    rcases hx with hx01 | hx23
    · have hlow := volume_Icc_inter_ball_ge hx01 hr'_pos
        ((min_le_right r 1).trans_eq (by norm_num))
      have hsub : Set.Icc (0 : ℝ) 1 ∩ Metric.ball x r' ⊆ E ∩ Metric.ball x r :=
        inter_subset_inter subset_union_left (Metric.ball_subset_ball hr'_le_r)
      exact hlt_r'.trans_le (hlow.trans (measure_mono hsub))
    · have hlow := volume_Icc_inter_ball_ge hx23 hr'_pos
        ((min_le_right r 1).trans_eq (by norm_num))
      have hsub : Set.Icc (2 : ℝ) 3 ∩ Metric.ball x r' ⊆ E ∩ Metric.ball x r :=
        inter_subset_inter subset_union_right (Metric.ball_subset_ball hr'_le_r)
      exact hlt_r'.trans_le (hlow.trans (measure_mono hsub))
  · intro x _ r hr
    rw [h1, Real.rpow_one]
    calc volume (E ∩ Metric.ball x r)
      _ ≤ volume (Metric.ball x r) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (2 * r) := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
      _ < ENNReal.ofReal (4 * r) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- `[0, 1] ∪ [2, 3] ⊆ ℝ` has Big Pieces with constant `1 / 6` over the family of nondegenerate
closed intervals. -/
private lemma hasBigPiecesWith_two_Icc_real :
    HasBigPiecesWith 1 (1 / 6) {G : Set ℝ | ∃ a b : ℝ, a < b ∧ G = Set.Icc a b}
      (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) := by
  let ℱ : Set (Set ℝ) := {G | ∃ a b : ℝ, a < b ∧ G = Set.Icc a b}
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  have hE_sub : E ⊆ Set.Icc (0 : ℝ) 3 := by
    rintro z (⟨h0, h1⟩ | ⟨h2, h3⟩) <;> exact ⟨by linarith, by linarith⟩
  refine ⟨by norm_num, fun x hx R hR ↦ ?_⟩
  rw [h1]
  let r' : ℝ := min R 1
  have hr'_pos : 0 < r' := lt_min hR zero_lt_one
  have hr'_le_R : r' ≤ R := min_le_left _ _
  have hup : ENNReal.ofReal (1 / 6) * volume (Metric.ball x R ∩ E) ≤ ENNReal.ofReal r' := by
    rcases le_or_gt R 1 with hR1 | hR1
    · have hr'_eq : r' = R := min_eq_left hR1
      have hball : volume (Metric.ball x R ∩ E) ≤ ENNReal.ofReal (2 * R) :=
        (measure_mono inter_subset_left).trans_eq
          (by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring)
      calc ENNReal.ofReal (1 / 6) * volume (Metric.ball x R ∩ E)
        _ ≤ ENNReal.ofReal (1 / 6) * ENNReal.ofReal (2 * R) :=
          mul_le_mul_of_nonneg_left hball bot_le
        _ = ENNReal.ofReal ((1 / 6) * (2 * R)) := (ENNReal.ofReal_mul (by norm_num)).symm
        _ ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal (by linarith)
    · have hr'_eq : r' = 1 := min_eq_right hR1.le
      have hsub3 : Metric.ball x R ∩ E ⊆ Set.Icc (0 : ℝ) 3 := inter_subset_right.trans hE_sub
      have hvol3 : volume (Metric.ball x R ∩ E) ≤ ENNReal.ofReal 3 :=
        (measure_mono hsub3).trans_eq (by rw [Real.volume_Icc]; norm_num)
      calc ENNReal.ofReal (1 / 6) * volume (Metric.ball x R ∩ E)
        _ ≤ ENNReal.ofReal (1 / 6) * ENNReal.ofReal 3 := mul_le_mul_of_nonneg_left hvol3 bot_le
        _ = ENNReal.ofReal ((1 / 6) * 3) := (ENNReal.ofReal_mul (by norm_num)).symm
        _ ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal (by linarith)
  rcases hx with hx01 | hx23
  · refine ⟨Set.Icc 0 1, ⟨0, 1, zero_lt_one, rfl⟩, hup.trans ?_⟩
    have hlow := volume_Icc_inter_ball_ge hx01 hr'_pos
      ((min_le_right R 1).trans_eq (by norm_num))
    refine hlow.trans (measure_mono fun z ⟨hzI, hzB⟩ ↦ ?_)
    exact ⟨⟨Metric.ball_subset_ball hr'_le_R hzB, Or.inl hzI⟩, hzI⟩
  · refine ⟨Set.Icc 2 3, ⟨2, 3, by norm_num, rfl⟩, hup.trans ?_⟩
    have hlow := volume_Icc_inter_ball_ge hx23 hr'_pos
      ((min_le_right R 1).trans_eq (by norm_num))
    refine hlow.trans (measure_mono fun z ⟨hzI, hzB⟩ ↦ ?_)
    exact ⟨⟨Metric.ball_subset_ball hr'_le_R hzB, Or.inr hzI⟩, hzI⟩

/-- **Concrete stabilization witness on `ℝ`**: over the family `ℱ` of nondegenerate closed
intervals `[a, b]`, the disconnected two-interval set `E = [0, 1] ∪ [2, 3]` satisfies `E ∉ ℱ`
while belonging to both `bigPiecesIter 1 ℱ 3` and `bigPiecesIter 1 ℱ 2`. -/
theorem exists_bigPiecesIter_stabilization_witness_real :
    let ℱ : Set (Set ℝ) := {G | ∃ a b : ℝ, a < b ∧ G = Set.Icc a b}
    let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3
    (∀ G ∈ ℱ, IsClosed G ∧ IsADR 1 G) ∧
      E ∉ ℱ ∧
      E ∈ bigPiecesIter 1 ℱ 3 ∧
      E ∈ bigPiecesIter 1 ℱ 2 := by
  dsimp only
  let ℱ : Set (Set ℝ) := {G | ∃ a b : ℝ, a < b ∧ G = Set.Icc a b}
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3
  have hℱ : ∀ G ∈ ℱ, IsClosed G ∧ IsADR 1 G := by
    rintro G ⟨a, b, hab, rfl⟩
    exact ⟨isClosed_Icc, (isADRWith_Icc_real hab).isADR⟩
  have hnotMem : E ∉ ℱ := by
    rintro ⟨a, b, _, hEq⟩
    have h0 : (0 : ℝ) ∈ Set.Icc a b := hEq ▸ Or.inl ⟨le_rfl, zero_le_one⟩
    have h3 : (3 : ℝ) ∈ Set.Icc a b := hEq ▸ Or.inr ⟨by norm_num, le_rfl⟩
    have hmid : (3 / 2 : ℝ) ∈ E := hEq.symm ▸ ⟨by linarith [h0.1], by linarith [h3.2]⟩
    rcases hmid with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  have hE_bp : E ∈ bigPieces 1 ℱ :=
    mem_bigPieces_iff.mpr ⟨4, 1 / 6, mem_bigPiecesWith_iff.mpr
      ⟨isADRWith_two_Icc_real, hasBigPiecesWith_two_Icc_real⟩⟩
  have hE_two : E ∈ bigPiecesIter 1 ℱ 2 := bigPieces_subset_bigPiecesIter_two hE_bp
  have hE_three : E ∈ bigPiecesIter 1 ℱ 3 := by
    rwa [bigPiecesIter_gt_two_eq_two (by norm_num)]
  exact ⟨hℱ, hnotMem, hE_three, hE_two⟩

end StabilizationWitness

end Papers.arxiv_2108_01581
