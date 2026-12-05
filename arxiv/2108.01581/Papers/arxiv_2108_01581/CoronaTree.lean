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

public import PaperLib.Topology.MetricSpace.DyadicCubes
public import Papers.arxiv_2108_01581.Defs
public import Papers.arxiv_2108_01581.Extension

/-!
# Dyadic Corona Stopping Tree and Descendant Measure Bound

This module formalizes the dyadic corona stopping-time decomposition and the descendant Hausdorff
measure bound for a bounded $k$-Ahlfors–David regular set
$E \in \mathrm{BP}(\mathrm{BP}(\mathcal{F}))$ of dimension $0 < k$, verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2108_01581.coronaDescendantConst`: explicit quantitative constant bounding the sum
  of descendant piece measures relative to an ancestor dyadic cube.
* `Papers.arxiv_2108_01581.dyadicCoronaPiece`, `Papers.arxiv_2108_01581.dyadicCoronaChildren`,
  `Papers.arxiv_2108_01581.dyadicCoronaStage`, `Papers.arxiv_2108_01581.dyadicCoronaCubes`,
  `Papers.arxiv_2108_01581.dyadicCoronaDescendants`: the per-cube Ahlfors–David regular extension
  piece and its stopping-time corona tree on `Metric.DyadicCubeTree E`.
* `Papers.arxiv_2108_01581.hausdorffMeasure_biUnion_dyadicCoronaDescendants`: for every stopping
  cube `q ∈ dyadicCoronaCubes T hk hE`, the Hausdorff measure of the union of corona pieces over its
  descendants equals the sum of their Hausdorff measures and is bounded by
  `coronaDescendantConst k C_E θ₁ C₁ * μH[k] (T.cube q.1 q.2)`.

## Implementation notes

* Applying the quantitative Ahlfors–David regular extension (`exists_adr_extension` with $A = 20$)
  to $B(c(Q), \rho(Q) / 2) \cap E \cap H \subseteq H$ produces closed regular pieces
  $F_Q \subseteq B(c(Q), \frac{13}{20} \rho(Q))$ in $\mathrm{BP}(\mathcal{F})$.
* Defining stopping children cube-by-cube (`dyadicCoronaChildren` testing separation against $F_Q$
  within $Q$) preserves both global piece separation across all stopping cubes and the parent-child
  proximity estimate used in the Big-Pieces scale-climbing step.

## Source correspondence

* `\label{l:lem-1}` (`BP_-_FINAL.tex`, Section 3, `arXiv:2108.01581`) —
  `Papers.arxiv_2108_01581.hausdorffMeasure_biUnion_dyadicCoronaDescendants`,
  `Papers.arxiv_2108_01581.coronaDescendantConst`,
  `Papers.arxiv_2108_01581.dyadicCoronaPiece`,
  `Papers.arxiv_2108_01581.dyadicCoronaCubes`,
  `Papers.arxiv_2108_01581.dyadicCoronaDescendants`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_01581

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

section Constants

/-- Explicit constant bounding the sum of descendant piece measures relative to the ancestor cube
measure in the dyadic corona construction. -/
noncomputable def coronaDescendantConst (k C_E θ₁ C₁ : ℝ) : ℝ :=
  (max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1) * C_E /
    min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))

/-- Explicit equational unfolding of `coronaDescendantConst`. -/
lemma coronaDescendantConst_def (k C_E θ₁ C₁ : ℝ) :
    coronaDescendantConst k C_E θ₁ C₁ =
      (max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1) * C_E /
        min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k)) :=
  rfl

private lemma pieceADRConst_eq (k C₁ : ℝ) :
    max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1 = extensionADRConst k C₁ 20 := by
  rw [extensionADRConst_def, extensionBallRatio_def]
  norm_num

/-- `coronaDescendantConst k C_E θ₁ C₁` is strictly positive whenever `1 < C_E`, `0 < θ₁`, and
`1 < C₁`. -/
lemma coronaDescendantConst_pos {k C_E θ₁ C₁ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) :
    0 < coronaDescendantConst k C_E θ₁ C₁ := by
  rw [coronaDescendantConst_def, pieceADRConst_eq]
  have hCE_pos : 0 < C_E := zero_lt_one.trans hCE
  have hC' : 0 < extensionADRConst k C₁ 20 := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
  have h24 : 0 < (24 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hmin : 0 < min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k)) :=
    lt_min (by positivity) (by positivity)
  positivity

end Constants

section CoronaPiece

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Positive `k`-dimensional Hausdorff measure (`0 < k`) implies nontriviality. -/
private lemma nontrivial_of_hausdorffMeasure_pos {k : ℝ} {S : Set X}
    (hk : 0 < k) (hμ : 0 < μH[k] S) : S.Nontrivial := by
  by_contra hnot
  rw [Set.not_nontrivial_iff] at hnot
  rcases hnot.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp at hμ
  · have := Measure.nullSingletonClass_hausdorff X hk
    simp at hμ

/-- Existence of a regular Big-Pieces extension piece inside `B(z, (13 / 120) * T.scale n)` for a
dyadic cube center `z ∈ T.centers n`. -/
private lemma exists_coronaPiece_of_mem_centers
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    ∃ Fq : Set X,
      1 < C₁ ∧ 0 < θ₂ ∧
      Fq ∈ bigPiecesWith k (extensionADRConst k C₁ 20) (extensionBPConst k C₁ θ₂ 20) ℱ ∧
      Fq ⊆ Metric.ball z ((13 / 120) * T.scale n) ∧
      ENNReal.ofReal θ₁ * μH[k] (Metric.ball z (T.scale n / 12) ∩ E) ≤
        μH[k] (Metric.ball z (T.scale n / 12) ∩ E ∩ Fq) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hzE : z ∈ E := T.centers_subset n hz
  let s : ℝ := T.scale n
  have hs_pos : 0 < s := T.scale_pos n
  have hs12_pos : 0 < s / 12 := by positivity
  obtain ⟨H, hH_mem, hH_meas⟩ := (hasBigPiecesWith_iff.mp hE_bp).2 z hzE (s / 12) hs12_pos
  rcases mem_bigPiecesWith_iff.mp hH_mem with ⟨hH_adr, hH_bp⟩
  let Gq : Set X := Metric.ball z (s / 12) ∩ E ∩ H
  have hE_ball_pos : 0 < μH[k] (Metric.ball z (s / 12) ∩ E) := by
    rw [inter_comm]
    exact hE_adr.hausdorffMeasure_inter_ball_pos hzE hs12_pos
  have hGq_pos : 0 < μH[k] Gq :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hE_bp.θ_pos).ne' hE_ball_pos.ne').trans_le hH_meas
  have hGq_nt : Gq.Nontrivial := nontrivial_of_hausdorffMeasure_pos hk hGq_pos
  have hGq_sub_ball : Gq ⊆ Metric.ball z (s / 12) := inter_subset_left.trans inter_subset_left
  have hGq_bd : Bornology.IsBounded Gq := Metric.isBounded_ball.subset hGq_sub_ball
  obtain ⟨Fq, hGq_sub_Fq, _, hFq_dist, hFq_adr, hFq_bp⟩ :=
    exists_adr_extension hH_adr inter_subset_right hGq_nt hGq_bd (by norm_num : (1 : ℝ) ≤ 20)
  have hdiam_Gq : Metric.diam Gq ≤ s / 6 := by
    calc Metric.diam Gq
      _ ≤ Metric.diam (Metric.ball z (s / 12)) :=
        Metric.diam_mono hGq_sub_ball Metric.isBounded_ball
      _ ≤ 2 * (s / 12) := Metric.diam_ball hs12_pos.le
      _ = s / 6 := by ring
  refine ⟨Fq, hH_adr.one_lt_C, hH_bp.θ_pos, mem_bigPiecesWith_iff.mpr ⟨hFq_adr, hFq_bp hH_bp⟩,
    fun x hx ↦ Metric.mem_ball.mpr ?_, ?_⟩
  · obtain ⟨g, hg, hxg⟩ := (Metric.infDist_lt_iff hGq_nt.nonempty).mp (hFq_dist x hx)
    have hgz : dist g z < s / 12 := Metric.mem_ball.mp (hGq_sub_ball hg)
    have htri : dist x z ≤ dist x g + dist g z := dist_triangle x g z
    have hdiam_le : 3 * Metric.diam Gq / 20 ≤ 3 * (s / 6) / 20 := by linarith
    have hlt : dist x g < 3 * (s / 6) / 20 := hxg.trans_le hdiam_le
    linarith
  · refine hH_meas.trans (measure_mono ?_)
    intro x hx
    exact ⟨hx.1, hGq_sub_Fq hx⟩

/-- The Ahlfors–David regular Big-Pieces piece `F_q ⊆ B(q.2, (13 / 120) * T.scale q.1)` associated
to a node `q = (n, z)` of a dyadic cube tree on `E` (equal to `∅` when `q.2 ∉ T.centers q.1`). -/
@[no_expose] noncomputable def dyadicCoronaPiece
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : Set X := by
  classical
  exact if hq : q.2 ∈ T.centers q.1 then
    Classical.choose (exists_coronaPiece_of_mem_centers T hk hE hq)
  else ∅

private lemma dyadicCoronaPiece_spec
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    1 < C₁ ∧ 0 < θ₂ ∧
      dyadicCoronaPiece T hk hE q ∈
        bigPiecesWith k (extensionADRConst k C₁ 20) (extensionBPConst k C₁ θ₂ 20) ℱ ∧
      dyadicCoronaPiece T hk hE q ⊆ Metric.ball q.2 ((13 / 120) * T.scale q.1) ∧
      ENNReal.ofReal θ₁ * μH[k] (Metric.ball q.2 (T.scale q.1 / 12) ∩ E) ≤
        μH[k] (Metric.ball q.2 (T.scale q.1 / 12) ∩ E ∩ dyadicCoronaPiece T hk hE q) := by
  classical
  have heq : dyadicCoronaPiece T hk hE q =
      Classical.choose (exists_coronaPiece_of_mem_centers T hk hE hq) := by
    simp [dyadicCoronaPiece, hq]
  rw [heq]
  exact Classical.choose_spec (exists_coronaPiece_of_mem_centers T hk hE hq)

@[simp]
lemma dyadicCoronaPiece_of_notMem
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q : ℕ × X} (hq : q.2 ∉ T.centers q.1) :
    dyadicCoronaPiece T hk hE q = ∅ := by
  classical
  simp [dyadicCoronaPiece, hq]

/-- Positivity of the inner Big-Pieces parameters `(C₁, θ₂)` extracted from an outer Big-Pieces
witness on `E`. -/
lemma inner_params_pos_of_dyadicCubeTree
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    1 < C₁ ∧ 0 < θ₂ := by
  have hspec := dyadicCoronaPiece_spec T hk hE (q := (0, T.rootCenter)) T.rootCenter_mem
  exact ⟨hspec.1, hspec.2.1⟩

/-- Every valid center node yields a corona piece in
`bigPiecesWith k (extensionADRConst k C₁ 20) (extensionBPConst k C₁ θ₂ 20) ℱ`. -/
lemma dyadicCoronaPiece_mem_bigPiecesWith
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    dyadicCoronaPiece T hk hE q ∈
      bigPiecesWith k (extensionADRConst k C₁ 20) (extensionBPConst k C₁ θ₂ 20) ℱ :=
  (dyadicCoronaPiece_spec T hk hE hq).2.2.1

/-- Every corona piece is closed. -/
lemma isClosed_dyadicCoronaPiece
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : IsClosed (dyadicCoronaPiece T hk hE q) := by
  by_cases hq : q.2 ∈ T.centers q.1
  · exact (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq)).1.isClosed
  · rw [dyadicCoronaPiece_of_notMem T hk hE hq]
    exact isClosed_empty

/-- Every corona piece is contained in `Metric.ball q.2 ((13 / 120) * T.scale q.1)`. -/
lemma dyadicCoronaPiece_subset_ball
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    dyadicCoronaPiece T hk hE q ⊆ Metric.ball q.2 ((13 / 120) * T.scale q.1) := by
  by_cases hq : q.2 ∈ T.centers q.1
  · exact (dyadicCoronaPiece_spec T hk hE hq).2.2.2.1
  · rw [dyadicCoronaPiece_of_notMem T hk hE hq]
    exact empty_subset _

/-- Every corona piece is bounded. -/
lemma isBounded_dyadicCoronaPiece
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : Bornology.IsBounded (dyadicCoronaPiece T hk hE q) :=
  Metric.isBounded_ball.subset (dyadicCoronaPiece_subset_ball T hk hE q)

/-- The diameter of every corona piece is at most `T.scale q.1 / 3`. -/
lemma diam_dyadicCoronaPiece_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    Metric.diam (dyadicCoronaPiece T hk hE q) ≤ T.scale q.1 / 3 := by
  have hs : 0 < T.scale q.1 := T.scale_pos q.1
  calc Metric.diam (dyadicCoronaPiece T hk hE q)
    _ ≤ Metric.diam (Metric.ball q.2 ((13 / 120) * T.scale q.1)) :=
      Metric.diam_mono (dyadicCoronaPiece_subset_ball T hk hE q) Metric.isBounded_ball
    _ ≤ 2 * ((13 / 120) * T.scale q.1) := Metric.diam_ball (by positivity)
    _ ≤ T.scale q.1 / 3 := by linarith

omit [MeasurableSpace X] [BorelSpace X] in
private lemma scale_le_two_diam {E : Set X} (T : Metric.DyadicCubeTree E)
    (hbase : T.baseScale = 2 * Metric.diam E) (n : ℕ) :
    T.scale n ≤ 2 * Metric.diam E :=
  (T.scale_anti (Nat.zero_le n)).trans_eq (by rw [T.scale_zero, hbase])

omit [MeasurableSpace X] [BorelSpace X] in
private lemma ball_third_inter_subset_cube {E : Set X} (T : Metric.DyadicCubeTree E)
    (hinner : T.innerConst = 1 / 3) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    Metric.ball z ((1 / 3) * T.scale n) ∩ E ⊆ T.cube n z := by
  have h := T.ball_inter_subset_cube n z hz
  rwa [hinner, mul_assoc, ← T.scale_def] at h

omit [MeasurableSpace X] [BorelSpace X] in
private lemma cube_subset_ball_two {E : Set X} (T : Metric.DyadicCubeTree E)
    (houter : T.outerConst = 2) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    T.cube n z ⊆ Metric.ball z (2 * T.scale n) ∩ E := by
  have h := T.cube_subset_ball n z hz
  rwa [houter, mul_assoc, ← T.scale_def] at h

omit [MeasurableSpace X] [BorelSpace X] in
private lemma diam_cube_le_four_scale {E : Set X} (T : Metric.DyadicCubeTree E)
    (houter : T.outerConst = 2) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    Metric.diam (T.cube n z) ≤ 4 * T.scale n :=
  (T.diam_cube_le hz).trans_eq (by rw [houter]; ring)

/-- Lower ADR bound on `Metric.ball q.2 r ∩ E` for `0 < r < 2 * Metric.diam E`. -/
private lemma ball_inter_E_lower_bound
    {k C_E : ℝ} {E : Set X} (hE_adr : IsADRWith k C_E E)
    (hbd : Bornology.IsBounded E) {z : X} (hzE : z ∈ E)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < Metric.diam E) :
    ENNReal.ofReal (C_E⁻¹ * r ^ k) ≤ μH[k] (Metric.ball z r ∩ E) := by
  have hediam : Metric.ediam E = ENNReal.ofReal (Metric.diam E) :=
    (ENNReal.ofReal_toReal hbd.ediam_ne_top).symm
  have hr_ediam : ENNReal.ofReal r < Metric.ediam E := by
    rw [hediam]
    exact (ENNReal.ofReal_lt_ofReal_iff (hE_adr.diam_pos hbd)).mpr hr_lt
  rw [inter_comm]
  exact (hE_adr.lt_hausdorffMeasure_inter_ball hzE hr_pos hr_ediam).le

/-- Quantitative measure capture of `dyadicCoronaPiece` inside `T.cube q.1 q.2`. -/
lemma dyadicCoronaPiece_capture
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    ENNReal.ofReal (min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))) * μH[k] (T.cube q.1 q.2) ≤
      μH[k] (T.cube q.1 q.2 ∩ dyadicCoronaPiece T hk hE q) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hD_pos : 0 < Metric.diam E := hE_adr.diam_pos hbd
  let s : ℝ := T.scale q.1
  have hs_pos : 0 < s := T.scale_pos q.1
  have hs_le : s ≤ 2 * Metric.diam E := scale_le_two_diam T hbase q.1
  have hzE : q.2 ∈ E := T.centers_subset q.1 hq
  have hlow_E : ENNReal.ofReal (C_E⁻¹ * (s / 12) ^ k) ≤
      μH[k] (Metric.ball q.2 (s / 12) ∩ E) :=
    ball_inter_E_lower_bound hE_adr hbd hzE (by positivity) (by linarith)
  have hup_cube : μH[k] (T.cube q.1 q.2) ≤ ENNReal.ofReal (C_E * (2 * s) ^ k) := by
    have hsub : T.cube q.1 q.2 ⊆ E ∩ Metric.ball q.2 (2 * s) := by
      rw [inter_comm]
      exact cube_subset_ball_two T houter hq
    exact (measure_mono hsub).trans (hE_adr.hausdorffMeasure_inter_ball_lt hzE (by positivity)).le
  let c₀ : ℝ := min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))
  have h24_pos : 0 < (24 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_le : c₀ ≤ θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k) := min_le_right _ _
  have h2s_pow : (2 * s) ^ k = (24 : ℝ) ^ k * (s / 12) ^ k := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have halg : c₀ * (C_E * (2 * s) ^ k) ≤ θ₁ * (C_E⁻¹ * (s / 12) ^ k) := by
    calc c₀ * (C_E * (2 * s) ^ k)
      _ ≤ (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k)) * (C_E * (2 * s) ^ k) :=
        mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      _ = θ₁ * (C_E⁻¹ * (s / 12) ^ k) := by
        rw [h2s_pow]
        field_simp
  have hcap := (dyadicCoronaPiece_spec T hk hE hq).2.2.2.2
  have hsub_cap : Metric.ball q.2 (s / 12) ∩ E ∩ dyadicCoronaPiece T hk hE q ⊆
      T.cube q.1 q.2 ∩ dyadicCoronaPiece T hk hE q := by
    have hball_sub : Metric.ball q.2 (s / 12) ⊆ Metric.ball q.2 ((1 / 3) * s) :=
      Metric.ball_subset_ball (by linarith)
    exact inter_subset_inter_left _ ((inter_subset_inter_left E hball_sub).trans
      (ball_third_inter_subset_cube T hinner hq))
  calc ENNReal.ofReal c₀ * μH[k] (T.cube q.1 q.2)
    _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (C_E * (2 * s) ^ k) :=
      mul_le_mul_of_nonneg_left hup_cube bot_le
    _ = ENNReal.ofReal (c₀ * (C_E * (2 * s) ^ k)) := (ENNReal.ofReal_mul hc₀_pos.le).symm
    _ ≤ ENNReal.ofReal (θ₁ * (C_E⁻¹ * (s / 12) ^ k)) := ENNReal.ofReal_le_ofReal halg
    _ = ENNReal.ofReal θ₁ * ENNReal.ofReal (C_E⁻¹ * (s / 12) ^ k) :=
      ENNReal.ofReal_mul hθ₁_pos.le
    _ ≤ ENNReal.ofReal θ₁ * μH[k] (Metric.ball q.2 (s / 12) ∩ E) :=
      mul_le_mul_of_nonneg_left hlow_E bot_le
    _ ≤ μH[k] (Metric.ball q.2 (s / 12) ∩ E ∩ dyadicCoronaPiece T hk hE q) := hcap
    _ ≤ μH[k] (T.cube q.1 q.2 ∩ dyadicCoronaPiece T hk hE q) := measure_mono hsub_cap

/-- Upper Hausdorff measure bound on `dyadicCoronaPiece` relative to `T.cube q.1 q.2`. -/
lemma hausdorffMeasure_dyadicCoronaPiece_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E) (hinner : T.innerConst = 1 / 3)
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    μH[k] (dyadicCoronaPiece T hk hE q) ≤
      ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) * μH[k] (T.cube q.1 q.2) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, -⟩
  have hFq_adr := (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq)).1
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hC'_pos : 0 < extensionADRConst k C₁ 20 := hFq_adr.C_pos
  have hD_pos : 0 < Metric.diam E := hE_adr.diam_pos hbd
  let s : ℝ := T.scale q.1
  have hs_pos : 0 < s := T.scale_pos q.1
  have hs_le : s ≤ 2 * Metric.diam E := scale_le_two_diam T hbase q.1
  have hFq_bd := isBounded_dyadicCoronaPiece T hk hE q
  have hFq_diam_pos : 0 < Metric.diam (dyadicCoronaPiece T hk hE q) := hFq_adr.diam_pos hFq_bd
  have hFq_diam_le : Metric.diam (dyadicCoronaPiece T hk hE q) ≤ s / 3 :=
    diam_dyadicCoronaPiece_le T hk hE q
  have hFq_le : μH[k] (dyadicCoronaPiece T hk hE q) ≤
      ENNReal.ofReal (extensionADRConst k C₁ 20 * (s / 3) ^ k) := by
    refine (hFq_adr.hausdorffMeasure_le_of_isBounded hFq_bd).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hFq_diam_pos.le hFq_diam_le hk.le) hC'_pos.le
  have hlow_cube : ENNReal.ofReal (C_E⁻¹ * (s / 3) ^ k) ≤ μH[k] (T.cube q.1 q.2) := by
    have hzE : q.2 ∈ E := T.centers_subset q.1 hq
    have hlow := ball_inter_E_lower_bound hE_adr hbd hzE (r := s / 3) (by positivity) (by linarith)
    refine hlow.trans (measure_mono ?_)
    rw [show s / 3 = (1 / 3) * s by ring]
    exact ball_third_inter_subset_cube T hinner hq
  have halg : extensionADRConst k C₁ 20 * (s / 3) ^ k =
      (extensionADRConst k C₁ 20 * C_E) * (C_E⁻¹ * (s / 3) ^ k) := by
    field_simp
  calc μH[k] (dyadicCoronaPiece T hk hE q)
    _ ≤ ENNReal.ofReal (extensionADRConst k C₁ 20 * (s / 3) ^ k) := hFq_le
    _ = ENNReal.ofReal ((extensionADRConst k C₁ 20 * C_E) * (C_E⁻¹ * (s / 3) ^ k)) := by rw [halg]
    _ = ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
          ENNReal.ofReal (C_E⁻¹ * (s / 3) ^ k) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) * μH[k] (T.cube q.1 q.2) :=
      mul_le_mul_of_nonneg_left hlow_cube bot_le

/-- Lower bound on `Metric.diam (dyadicCoronaPiece T hk hE q) ^ k`. -/
lemma diam_dyadicCoronaPiece_rpow_ge
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    (T.scale q.1 / 12) ^ k * (θ₁ / (C_E * extensionADRConst k C₁ 20)) ≤
      Metric.diam (dyadicCoronaPiece T hk hE q) ^ k := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hFq_adr := (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq)).1
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hC'_pos : 0 < extensionADRConst k C₁ 20 := hFq_adr.C_pos
  have hD_pos : 0 < Metric.diam E := hE_adr.diam_pos hbd
  let s : ℝ := T.scale q.1
  have hs_pos : 0 < s := T.scale_pos q.1
  have hs_le : s ≤ 2 * Metric.diam E := scale_le_two_diam T hbase q.1
  have hzE : q.2 ∈ E := T.centers_subset q.1 hq
  have hlow_E : ENNReal.ofReal (C_E⁻¹ * (s / 12) ^ k) ≤
      μH[k] (Metric.ball q.2 (s / 12) ∩ E) :=
    ball_inter_E_lower_bound hE_adr hbd hzE (by positivity) (by linarith)
  have hFq_bd := isBounded_dyadicCoronaPiece T hk hE q
  have hFq_diam_pos : 0 < Metric.diam (dyadicCoronaPiece T hk hE q) := hFq_adr.diam_pos hFq_bd
  have hcap := (dyadicCoronaPiece_spec T hk hE hq).2.2.2.2
  have hle_enn :
      ENNReal.ofReal (θ₁ * (C_E⁻¹ * (s / 12) ^ k)) ≤
        ENNReal.ofReal (extensionADRConst k C₁ 20 *
          Metric.diam (dyadicCoronaPiece T hk hE q) ^ k) := by
    calc ENNReal.ofReal (θ₁ * (C_E⁻¹ * (s / 12) ^ k))
      _ = ENNReal.ofReal θ₁ * ENNReal.ofReal (C_E⁻¹ * (s / 12) ^ k) :=
        ENNReal.ofReal_mul hθ₁_pos.le
      _ ≤ ENNReal.ofReal θ₁ * μH[k] (Metric.ball q.2 (s / 12) ∩ E) :=
        mul_le_mul_of_nonneg_left hlow_E bot_le
      _ ≤ μH[k] (Metric.ball q.2 (s / 12) ∩ E ∩ dyadicCoronaPiece T hk hE q) := hcap
      _ ≤ μH[k] (dyadicCoronaPiece T hk hE q) := measure_mono inter_subset_right
      _ ≤ ENNReal.ofReal (extensionADRConst k C₁ 20 *
            Metric.diam (dyadicCoronaPiece T hk hE q) ^ k) :=
        hFq_adr.hausdorffMeasure_le_of_isBounded hFq_bd
  have hreal : θ₁ * (C_E⁻¹ * (s / 12) ^ k) ≤
      extensionADRConst k C₁ 20 * Metric.diam (dyadicCoronaPiece T hk hE q) ^ k :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_pos hC'_pos (Real.rpow_pos_of_pos hFq_diam_pos k)).le).mp hle_enn
  have hdiv : (θ₁ * (C_E⁻¹ * (s / 12) ^ k)) / extensionADRConst k C₁ 20 ≤
      Metric.diam (dyadicCoronaPiece T hk hE q) ^ k :=
    (div_le_iff₀ hC'_pos).mpr (by linarith)
  refine le_trans ?_ hdiv
  dsimp only [s]
  exact le_of_eq (by field_simp)

end CoronaPiece

section CoronaTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Stopping-time children of a dyadic tree node `q = (n, z)`: the minimal-level strict dyadic
descendants `q' = (n', z')` of `q` whose cube lies at infimum distance strictly greater than
`(1 / 4) * T.scale n'` from `dyadicCoronaPiece T hk hE q`. -/
def dyadicCoronaChildren
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : Set (ℕ × X) :=
  {q' : ℕ × X | q.2 ∈ T.centers q.1 ∧
    ∃ hlt : q.1 < q'.1, q'.2 ∈ T.centers q'.1 ∧
      T.ancestor q'.1 q.1 hlt.le q'.2 = q.2 ∧
      (∀ y ∈ T.cube q'.1 q'.2,
        (1 / 4) * T.scale q'.1 < Metric.infDist y (dyadicCoronaPiece T hk hE q)) ∧
      ∀ (m : ℕ) (_ : q.1 < m) (h₂ : m < q'.1),
        ¬ ∀ y ∈ T.cube m (T.ancestor q'.1 m h₂.le q'.2),
            (1 / 4) * T.scale m < Metric.infDist y (dyadicCoronaPiece T hk hE q)}

/-- Explicit equational unfolding of `dyadicCoronaChildren`. -/
lemma dyadicCoronaChildren_def
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    dyadicCoronaChildren T hk hE q =
      {q' : ℕ × X | q.2 ∈ T.centers q.1 ∧
        ∃ hlt : q.1 < q'.1, q'.2 ∈ T.centers q'.1 ∧
          T.ancestor q'.1 q.1 hlt.le q'.2 = q.2 ∧
          (∀ y ∈ T.cube q'.1 q'.2,
            (1 / 4) * T.scale q'.1 < Metric.infDist y (dyadicCoronaPiece T hk hE q)) ∧
          ∀ (m : ℕ) (_ : q.1 < m) (h₂ : m < q'.1),
            ¬ ∀ y ∈ T.cube m (T.ancestor q'.1 m h₂.le q'.2),
                (1 / 4) * T.scale m < Metric.infDist y (dyadicCoronaPiece T hk hE q)} :=
  rfl

@[simp, grind =]
lemma mem_dyadicCoronaChildren_iff
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q q' : ℕ × X} :
    q' ∈ dyadicCoronaChildren T hk hE q ↔
      q.2 ∈ T.centers q.1 ∧
        ∃ hlt : q.1 < q'.1, q'.2 ∈ T.centers q'.1 ∧
          T.ancestor q'.1 q.1 hlt.le q'.2 = q.2 ∧
          (∀ y ∈ T.cube q'.1 q'.2,
            (1 / 4) * T.scale q'.1 < Metric.infDist y (dyadicCoronaPiece T hk hE q)) ∧
          ∀ (m : ℕ) (_ : q.1 < m) (h₂ : m < q'.1),
            ¬ ∀ y ∈ T.cube m (T.ancestor q'.1 m h₂.le q'.2),
                (1 / 4) * T.scale m < Metric.infDist y (dyadicCoronaPiece T hk hE q) :=
  Iff.rfl

/-- Stage `m` of the dyadic corona stopping tree starting from `(0, T.rootCenter)`. -/
def dyadicCoronaStage
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) : ℕ → Set (ℕ × X)
  | 0 => {(0, T.rootCenter)}
  | m + 1 => ⋃ q ∈ dyadicCoronaStage T hk hE m, dyadicCoronaChildren T hk hE q

@[simp, grind =]
lemma dyadicCoronaStage_zero
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    dyadicCoronaStage T hk hE 0 = {(0, T.rootCenter)} :=
  rfl

@[simp, grind =]
lemma dyadicCoronaStage_succ
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) (m : ℕ) :
    dyadicCoronaStage T hk hE (m + 1) =
      ⋃ q ∈ dyadicCoronaStage T hk hE m, dyadicCoronaChildren T hk hE q :=
  rfl

/-- All stopping nodes across all stages of the dyadic corona tree on `E`. -/
def dyadicCoronaCubes
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) : Set (ℕ × X) :=
  ⋃ m : ℕ, dyadicCoronaStage T hk hE m

/-- Explicit equational unfolding of `dyadicCoronaCubes`. -/
lemma dyadicCoronaCubes_def
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    dyadicCoronaCubes T hk hE = ⋃ m : ℕ, dyadicCoronaStage T hk hE m :=
  rfl

@[simp, grind =]
lemma mem_dyadicCoronaCubes_iff
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) {q : ℕ × X} :
    q ∈ dyadicCoronaCubes T hk hE ↔ ∃ m : ℕ, q ∈ dyadicCoronaStage T hk hE m :=
  mem_iUnion

/-- Relative stopping stage `m` starting from a node `q`. -/
private def dyadicCoronaRelStage
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : ℕ → Set (ℕ × X) :=
  Nat.rec {q} (fun _ s ↦ ⋃ p ∈ s, dyadicCoronaChildren T hk hE p)

/-- All corona descendants of a node `q` (including `q` itself at relative stage `0`). -/
def dyadicCoronaDescendants
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : Set (ℕ × X) :=
  ⋃ m : ℕ, Nat.rec ({q} : Set (ℕ × X)) (fun _ s ↦ ⋃ p ∈ s, dyadicCoronaChildren T hk hE p) m

/-- Explicit equational unfolding of `dyadicCoronaDescendants`. -/
lemma dyadicCoronaDescendants_def
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    dyadicCoronaDescendants T hk hE q =
      ⋃ m : ℕ, Nat.rec ({q} : Set (ℕ × X)) (fun _ s ↦ ⋃ p ∈ s, dyadicCoronaChildren T hk hE p) m :=
  rfl

@[simp]
lemma self_mem_dyadicCoronaDescendants
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : q ∈ dyadicCoronaDescendants T hk hE q :=
  mem_iUnion.mpr ⟨0, rfl⟩

private lemma dyadicCoronaDescendants_eq_iUnion_relStage
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    dyadicCoronaDescendants T hk hE q = ⋃ m : ℕ, dyadicCoronaRelStage T hk hE q m :=
  rfl

private lemma dyadicCoronaStage_eq_relStage
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) (m : ℕ) :
    dyadicCoronaStage T hk hE m = dyadicCoronaRelStage T hk hE (0, T.rootCenter) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (⋃ q ∈ dyadicCoronaStage T hk hE m, dyadicCoronaChildren T hk hE q) =
      ⋃ q ∈ dyadicCoronaRelStage T hk hE (0, T.rootCenter) m, dyadicCoronaChildren T hk hE q
    rw [ih]

private lemma dyadicCoronaCubes_eq_descendants_root
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    dyadicCoronaCubes T hk hE = dyadicCoronaDescendants T hk hE (0, T.rootCenter) := by
  ext q
  simp only [mem_dyadicCoronaCubes_iff, dyadicCoronaDescendants_eq_iUnion_relStage, mem_iUnion,
    dyadicCoronaStage_eq_relStage]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma countable_validNodes {E : Set X} (T : Metric.DyadicCubeTree E) :
    {q : ℕ × X | q.2 ∈ T.centers q.1}.Countable := by
  have heq : {q : ℕ × X | q.2 ∈ T.centers q.1} =
      ⋃ n : ℕ, (fun z ↦ (n, z)) '' (T.centers n : Set X) := by
    ext ⟨n, z⟩
    simp
  rw [heq]
  exact countable_iUnion fun n ↦ ((T.centers n).finite_toSet.image _).countable

/-- A corona child `q' ∈ dyadicCoronaChildren T hk hE q` has a valid center, strictly deeper
level `q.1 < q'.1`, and cube contained in `T.cube q.1 q.2 \ dyadicCoronaPiece T hk hE q`. -/
lemma dyadicCoronaChildren_subset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q q' : ℕ × X} (hq' : q' ∈ dyadicCoronaChildren T hk hE q) :
    q'.2 ∈ T.centers q'.1 ∧ q.1 < q'.1 ∧
      T.cube q'.1 q'.2 ⊆ T.cube q.1 q.2 \ dyadicCoronaPiece T hk hE q := by
  rcases hq' with ⟨_, hlt, hq'c, hanc, hsep, -⟩
  refine ⟨hq'c, hlt, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hsub := T.cube_subset_ancestor hlt.le hq'c
    rw [hanc] at hsub
    exact hsub hy
  · intro hyF
    have h0 : Metric.infDist y (dyadicCoronaPiece T hk hE q) = 0 := Metric.infDist_zero_of_mem hyF
    have hpos : 0 < (1 / 4) * T.scale q'.1 := mul_pos (by norm_num) (T.scale_pos q'.1)
    linarith [hsep y hy]

/-- Stopping children of a corona node `q` have pairwise disjoint dyadic cubes. -/
lemma dyadicCoronaChildren_pairwiseDisjoint
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) :
    (dyadicCoronaChildren T hk hE q).PairwiseDisjoint (fun q' ↦ T.cube q'.1 q'.2) := by
  have haux : ∀ {q₁ q₂ : ℕ × X},
      q₁ ∈ dyadicCoronaChildren T hk hE q →
      q₂ ∈ dyadicCoronaChildren T hk hE q →
      q₁.1 ≤ q₂.1 → ¬ Disjoint (T.cube q₁.1 q₁.2) (T.cube q₂.1 q₂.2) → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hle hndisj
    rcases hq₁ with ⟨_, hlt₁, hc₁, _, _, -⟩
    rcases hq₂ with ⟨_, _, hc₂, _, _, hmin₂⟩
    rcases T.disjoint_or_subset hle hc₁ hc₂ with hdisj | hsub
    · exact absurd hdisj hndisj
    · have hanc_eq : T.ancestor q₂.1 q₁.1 hle q₂.2 = q₁.2 := by
        by_contra hne
        have hd : Disjoint (T.cube q₁.1 q₁.2) (T.cube q₁.1 (T.ancestor q₂.1 q₁.1 hle q₂.2)) :=
          T.cube_pairwiseDisjoint q₁.1 hc₁ (T.ancestor_mem hle hc₂) (Ne.symm hne)
        have hz₂_in : q₂.2 ∈ T.cube q₂.1 q₂.2 := T.mem_cube_self hc₂
        exact Set.disjoint_left.mp hd (hsub hz₂_in) (T.cube_subset_ancestor hle hc₂ hz₂_in)
      rcases eq_or_lt_of_le hle with heq_lvl | hlt_lvl
      · have heq₂ : q₁.2 = q₂.2 := by
          have hmem₂ : q₂.2 ∈ T.cube q₁.1 q₁.2 := hsub (T.mem_cube_self hc₂)
          have hmem₁ : q₂.2 ∈ T.cube q₁.1 q₂.2 := by
            rw [heq_lvl]
            exact T.mem_cube_self hc₂
          by_contra hne2
          have hdisj_self := T.cube_pairwiseDisjoint q₁.1 hc₁ (by rwa [heq_lvl]) hne2
          exact Set.disjoint_left.mp hdisj_self hmem₂ hmem₁
        exact Prod.ext heq_lvl heq₂
      · exfalso
        refine hmin₂ q₁.1 hlt₁ hlt_lvl ?_
        rwa [hanc_eq]
  intro q₁ hq₁ q₂ hq₂ hne
  by_contra hndisj
  rcases le_total q₁.1 q₂.1 with hle | hle
  · exact hne (haux hq₁ hq₂ hle hndisj)
  · exact hne (haux hq₂ hq₁ hle (fun hd ↦ hndisj hd.symm)).symm

/-- The cubes of `dyadicCoronaChildren T hk hE q` partition
`T.cube q.1 q.2 \ dyadicCoronaPiece T hk hE q`. -/
lemma biUnion_dyadicCoronaChildren_eq
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (houter : T.outerConst = 2)
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) :
    (⋃ q' ∈ dyadicCoronaChildren T hk hE q, T.cube q'.1 q'.2) =
      T.cube q.1 q.2 \ dyadicCoronaPiece T hk hE q := by
  apply Subset.antisymm
  · exact iUnion₂_subset fun q' hq' ↦ (dyadicCoronaChildren_subset T hk hE hq').2.2
  · intro x ⟨hxQ, hx_not_F⟩
    have hxE : x ∈ E := T.cube_subset q.1 q.2 hq hxQ
    let Fq : Set X := dyadicCoronaPiece T hk hE q
    have hFq_adr := (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq)).1
    have hdist_pos : 0 < Metric.infDist x Fq :=
      (hFq_adr.isClosed.notMem_iff_infDist_pos hFq_adr.nonempty).mp hx_not_F
    let zm : ℕ → X := fun m ↦ Classical.choose (T.existsUnique_mem_cube hxE m).exists
    have hzm_mem : ∀ m, zm m ∈ T.centers m :=
      fun m ↦ (Classical.choose_spec (T.existsUnique_mem_cube hxE m).exists).1
    have hx_zm : ∀ m, x ∈ T.cube m (zm m) :=
      fun m ↦ (Classical.choose_spec (T.existsUnique_mem_cube hxE m).exists).2
    have hzm_anc : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), T.ancestor m₂ m₁ h (zm m₂) = zm m₁ := by
      intro m₁ m₂ h
      exact (T.existsUnique_mem_cube hxE m₁).unique
        ⟨T.ancestor_mem h (hzm_mem m₂), T.cube_subset_ancestor h (hzm_mem m₂) (hx_zm m₂)⟩
        ⟨hzm_mem m₁, hx_zm m₁⟩
    have hzm_q : zm q.1 = q.2 :=
      (T.existsUnique_mem_cube hxE q.1).unique ⟨hzm_mem q.1, hx_zm q.1⟩ ⟨hq, hxQ⟩
    have hlim : Tendsto (fun m ↦ (17 / 4 : ℝ) * T.scale m) atTop (𝓝 0) := by
      simpa using T.tendsto_scale_zero.const_mul (17 / 4 : ℝ)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (Metric.infDist x Fq) hdist_pos
    let M : ℕ := max K (q.1 + 1)
    have hM_gt : q.1 < M := Nat.lt_of_succ_le (le_max_right K (q.1 + 1))
    have hM_scale : (17 / 4 : ℝ) * T.scale M < Metric.infDist x Fq := by
      have h := hK M (le_max_left K (q.1 + 1))
      have hpos : 0 < (17 / 4 : ℝ) * T.scale M := mul_pos (by norm_num) (T.scale_pos M)
      rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at h
    have hex_elig : ∃ m : ℕ, q.1 < m ∧
        ∀ y ∈ T.cube m (zm m), (1 / 4) * T.scale m < Metric.infDist y Fq := by
      refine ⟨M, hM_gt, fun y hy ↦ ?_⟩
      have hxy : dist x y ≤ 4 * T.scale M :=
        (Metric.dist_le_diam_of_mem (T.isBounded_cube (hzm_mem M)) (hx_zm M) hy).trans
          (diam_cube_le_four_scale T houter (hzm_mem M))
      have hlip : Metric.infDist x Fq ≤ Metric.infDist y Fq + dist x y :=
        Metric.infDist_le_infDist_add_dist
      linarith
    classical
    let n' : ℕ := Nat.find hex_elig
    rcases Nat.find_spec hex_elig with ⟨hn'_gt, hn'_sep⟩
    refine mem_iUnion₂.mpr ⟨(n', zm n'), ?_, hx_zm n'⟩
    refine ⟨hq, hn'_gt, hzm_mem n', ?_, hn'_sep, ?_⟩
    · rw [hzm_anc hn'_gt.le, hzm_q]
    · intro m hqm hmn' hsep_m
      rw [hzm_anc hmn'.le] at hsep_m
      exact Nat.find_min hex_elig hmn' ⟨hqm, hsep_m⟩

/-- Parent-child proximity: every point in a stopping child cube `q'` lies within distance
`34 * T.scale q'.1` of `dyadicCoronaPiece T hk hE q`. -/
lemma infDist_dyadicCoronaPiece_le_of_mem_children
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hratio : T.scaleRatio = 1 / 8) (houter : T.outerConst = 2)
    {q q' : ℕ × X} (hq' : q' ∈ dyadicCoronaChildren T hk hE q)
    {y : X} (hy : y ∈ T.cube q'.1 q'.2) :
    Metric.infDist y (dyadicCoronaPiece T hk hE q) ≤ 34 * T.scale q'.1 := by
  rcases hq' with ⟨hq, hlt, hq'c, hanc, _, hmin⟩
  let Fq : Set X := dyadicCoronaPiece T hk hE q
  by_cases hstep : q'.1 = q.1 + 1
  · have hscale_eq : T.scale q.1 = 8 * T.scale q'.1 := by
      rw [hstep, T.scale_succ, hratio]
      ring
    have hy_parent : y ∈ T.cube q.1 q.2 := by
      have hsub := T.cube_subset_ancestor hlt.le hq'c
      rw [hanc] at hsub
      exact hsub hy
    have hyz : dist y q.2 < 2 * T.scale q.1 :=
      Metric.mem_ball.mp ((cube_subset_ball_two T houter hq) hy_parent).1
    have hFq_adr :=
      (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq)).1
    obtain ⟨w, hwF⟩ := hFq_adr.nonempty
    have hwz : dist w q.2 < (13 / 120) * T.scale q.1 :=
      Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE q hwF)
    calc Metric.infDist y Fq
      _ ≤ dist y w := Metric.infDist_le_dist_of_mem hwF
      _ ≤ dist y q.2 + dist q.2 w := dist_triangle y q.2 w
      _ ≤ 34 * T.scale q'.1 := by
        rw [dist_comm q.2 w]
        rw [hscale_eq] at hyz hwz
        linarith [T.scale_pos q'.1]
  · let m : ℕ := q'.1 - 1
    have hqm : q.1 < m := by omega
    have hmq' : m < q'.1 := by omega
    have hm_succ : m + 1 = q'.1 := by omega
    have hscale_eq : T.scale m = 8 * T.scale q'.1 := by
      have h := T.scale_succ m
      rw [hm_succ, hratio] at h
      linarith
    let wm : X := T.ancestor q'.1 m hmq'.le q'.2
    have hwm_c : wm ∈ T.centers m := T.ancestor_mem hmq'.le hq'c
    have hnot := hmin m hqm hmq'
    push Not at hnot
    obtain ⟨u, hu_cube, hu_dist⟩ := hnot
    have hy_wm : y ∈ T.cube m wm := T.cube_subset_ancestor hmq'.le hq'c hy
    have hyu : dist y u ≤ 4 * T.scale m :=
      (Metric.dist_le_diam_of_mem (T.isBounded_cube hwm_c) hy_wm hu_cube).trans
        (diam_cube_le_four_scale T houter hwm_c)
    have hlip : Metric.infDist y Fq ≤ Metric.infDist u Fq + dist y u :=
      Metric.infDist_le_infDist_add_dist
    rw [hscale_eq] at hu_dist hyu
    linarith [T.scale_pos q'.1]

private lemma relStage_props
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) (m : ℕ) :
    (∀ p ∈ dyadicCoronaRelStage T hk hE q m,
      p.2 ∈ T.centers p.1 ∧ q.1 ≤ p.1 ∧ (1 ≤ m → q.1 < p.1) ∧
        T.cube p.1 p.2 ⊆ T.cube q.1 q.2) ∧
    (dyadicCoronaRelStage T hk hE q m).PairwiseDisjoint (fun p ↦ T.cube p.1 p.2) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rintro p rfl
      exact ⟨hq, le_rfl, fun h ↦ absurd h (by omega), Subset.rfl⟩
    · simp [dyadicCoronaRelStage]
  | succ m ih =>
    rcases ih with ⟨ih_mem, ih_disj⟩
    refine ⟨?_, ?_⟩
    · intro p' hp'
      rcases mem_iUnion₂.mp hp' with ⟨p, hp, hp'c⟩
      rcases ih_mem p hp with ⟨_, hqp, _, hsub_p⟩
      rcases dyadicCoronaChildren_subset T hk hE hp'c with ⟨hp'_cent, hlt, hsub_p'⟩
      exact ⟨hp'_cent, (hqp.trans_lt hlt).le, fun _ ↦ hqp.trans_lt hlt,
        (hsub_p'.trans sdiff_subset).trans hsub_p⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases mem_iUnion₂.mp hp₁ with ⟨r₁, hr₁, hc₁⟩
      rcases mem_iUnion₂.mp hp₂ with ⟨r₂, hr₂, hc₂⟩
      by_cases hr : r₁ = r₂
      · subst hr
        exact dyadicCoronaChildren_pairwiseDisjoint T hk hE r₁ hc₁ hc₂ hne
      · have hdisj := ih_disj hr₁ hr₂ hr
        exact hdisj.mono
          ((dyadicCoronaChildren_subset T hk hE hc₁).2.2.trans sdiff_subset)
          ((dyadicCoronaChildren_subset T hk hE hc₂).2.2.trans sdiff_subset)

private lemma relStage_add
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) (m d : ℕ) :
    dyadicCoronaRelStage T hk hE q (m + d) =
      ⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaRelStage T hk hE p d := by
  induction d with
  | zero =>
    ext r
    simp [dyadicCoronaRelStage]
  | succ d ih =>
    ext r
    change (r ∈ ⋃ u ∈ dyadicCoronaRelStage T hk hE q (m + d), dyadicCoronaChildren T hk hE u) ↔
      r ∈ ⋃ p ∈ dyadicCoronaRelStage T hk hE q m,
        ⋃ u ∈ dyadicCoronaRelStage T hk hE p d, dyadicCoronaChildren T hk hE u
    rw [ih]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, ⟨p, hp, hu⟩, hr⟩
      exact ⟨p, hp, u, hu, hr⟩
    · rintro ⟨p, hp, u, hu, hr⟩
      exact ⟨u, ⟨p, hp, hu⟩, hr⟩

/-- Transitivity of membership in `dyadicCoronaDescendants`. -/
lemma dyadicCoronaDescendants_trans
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q p r : ℕ × X}
    (hp : p ∈ dyadicCoronaDescendants T hk hE q)
    (hr : r ∈ dyadicCoronaDescendants T hk hE p) :
    r ∈ dyadicCoronaDescendants T hk hE q := by
  rw [dyadicCoronaDescendants_eq_iUnion_relStage, mem_iUnion] at hp hr ⊢
  rcases hp with ⟨m, hpm⟩
  rcases hr with ⟨d, hrd⟩
  refine ⟨m + d, ?_⟩
  rw [relStage_add]
  exact mem_iUnion₂.mpr ⟨p, hpm, hrd⟩

/-- Descendants of a corona stopping cube belong to `dyadicCoronaCubes`. -/
lemma mem_dyadicCoronaCubes_of_mem_descendants
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q p : ℕ × X} (hq : q ∈ dyadicCoronaCubes T hk hE)
    (hp : p ∈ dyadicCoronaDescendants T hk hE q) :
    p ∈ dyadicCoronaCubes T hk hE := by
  rw [dyadicCoronaCubes_eq_descendants_root] at hq ⊢
  exact dyadicCoronaDescendants_trans T hk hE hq hp

/-- Every corona stopping cube has a valid center in `T.centers q.1`. -/
lemma centers_mem_of_mem_dyadicCoronaCubes
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q : ℕ × X} (hq : q ∈ dyadicCoronaCubes T hk hE) :
    q.2 ∈ T.centers q.1 := by
  rw [dyadicCoronaCubes_eq_descendants_root, dyadicCoronaDescendants_eq_iUnion_relStage,
    mem_iUnion] at hq
  rcases hq with ⟨m, hqm⟩
  exact ((relStage_props T hk hE T.rootCenter_mem m).1 q hqm).1

/-- Descendant properties: valid center, level order, and dyadic cube inclusion. -/
lemma dyadicCoronaDescendants_props
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q p : ℕ × X} (hq : q.2 ∈ T.centers q.1)
    (hp : p ∈ dyadicCoronaDescendants T hk hE q) :
    p.2 ∈ T.centers p.1 ∧ q.1 ≤ p.1 ∧ (p ≠ q → q.1 < p.1) ∧
      T.cube p.1 p.2 ⊆ T.cube q.1 q.2 := by
  rw [dyadicCoronaDescendants_eq_iUnion_relStage, mem_iUnion] at hp
  rcases hp with ⟨m, hpm⟩
  rcases (relStage_props T hk hE hq m).1 p hpm with ⟨hc, hle, hlt_m, hsub⟩
  refine ⟨hc, hle, fun hne ↦ ?_, hsub⟩
  cases m with
  | zero => exact absurd hpm hne
  | succ m => exact hlt_m (Nat.succ_pos m)

private lemma exists_child_of_mem_descendants_ne
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q r : ℕ × X} (hr : r ∈ dyadicCoronaDescendants T hk hE q) (hne : r ≠ q) :
    ∃ q' ∈ dyadicCoronaChildren T hk hE q, r ∈ dyadicCoronaDescendants T hk hE q' := by
  rw [dyadicCoronaDescendants_eq_iUnion_relStage, mem_iUnion] at hr
  rcases hr with ⟨m, hrm⟩
  cases m with
  | zero => exact absurd hrm hne
  | succ m =>
    have h1m : dyadicCoronaRelStage T hk hE q (1 + m) =
        ⋃ q' ∈ dyadicCoronaRelStage T hk hE q 1, dyadicCoronaRelStage T hk hE q' m :=
      relStage_add T hk hE q 1 m
    rw [Nat.add_comm m 1, h1m] at hrm
    rcases mem_iUnion₂.mp hrm with ⟨q', hq'1, hrq'⟩
    have hq'_child : q' ∈ dyadicCoronaChildren T hk hE q := by
      simpa [dyadicCoronaRelStage] using hq'1
    exact ⟨q', hq'_child, mem_iUnion.mpr ⟨m, hrq'⟩⟩

private lemma countable_dyadicCoronaRelStage
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) (m : ℕ) : (dyadicCoronaRelStage T hk hE q m).Countable := by
  induction m with
  | zero => exact countable_singleton q
  | succ m ih =>
    exact ih.biUnion fun p _ ↦
      (countable_validNodes T).mono fun _ hq' ↦ (dyadicCoronaChildren_subset T hk hE hq').1

/-- `dyadicCoronaCubes T hk hE` is countable. -/
lemma countable_dyadicCoronaCubes
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    (dyadicCoronaCubes T hk hE).Countable :=
  (countable_validNodes T).mono fun _ hq ↦ centers_mem_of_mem_dyadicCoronaCubes T hk hE hq

/-- `dyadicCoronaDescendants T hk hE q` is countable. -/
lemma countable_dyadicCoronaDescendants
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (q : ℕ × X) : (dyadicCoronaDescendants T hk hE q).Countable := by
  rw [dyadicCoronaDescendants_eq_iUnion_relStage]
  exact countable_iUnion (countable_dyadicCoronaRelStage T hk hE q)

/-- If two corona cubes `q₁, q₂ ∈ dyadicCoronaCubes` satisfy `q₁.1 ≤ q₂.1` and have overlapping
dyadic cubes, then `q₂` is a corona descendant of `q₁`. -/
lemma mem_dyadicCoronaDescendants_of_not_disjoint_cube
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {q₁ q₂ : ℕ × X}
    (hq₁ : q₁ ∈ dyadicCoronaCubes T hk hE) (hq₂ : q₂ ∈ dyadicCoronaCubes T hk hE)
    (hle : q₁.1 ≤ q₂.1) (hndisj : ¬ Disjoint (T.cube q₁.1 q₁.2) (T.cube q₂.1 q₂.2)) :
    q₂ ∈ dyadicCoronaDescendants T hk hE q₁ := by
  rw [dyadicCoronaCubes_eq_descendants_root, dyadicCoronaDescendants_eq_iUnion_relStage,
    mem_iUnion] at hq₁ hq₂
  rcases hq₁ with ⟨m₁, hm₁⟩
  rcases hq₂ with ⟨m₂, hm₂⟩
  rcases le_or_gt m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [relStage_add] at hm₂
    rcases mem_iUnion₂.mp hm₂ with ⟨p, hp_m₁, hq₂_p⟩
    have hp_cent := ((relStage_props T hk hE T.rootCenter_mem m₁).1 p hp_m₁).1
    have hsub : T.cube q₂.1 q₂.2 ⊆ T.cube p.1 p.2 :=
      ((relStage_props T hk hE hp_cent d).1 q₂ hq₂_p).2.2.2
    have hpeq : q₁ = p := by
      by_contra hne
      have hd := (relStage_props T hk hE T.rootCenter_mem m₁).2 hm₁ hp_m₁ hne
      exact hndisj (hd.mono_right hsub)
    subst hpeq
    exact mem_iUnion.mpr ⟨d, hq₂_p⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    rw [relStage_add] at hm₁
    rcases mem_iUnion₂.mp hm₁ with ⟨p, hp_m₂, hq₁_p⟩
    have hp_cent := ((relStage_props T hk hE T.rootCenter_mem m₂).1 p hp_m₂).1
    have hsub : T.cube q₁.1 q₁.2 ⊆ T.cube p.1 p.2 :=
      ((relStage_props T hk hE hp_cent d).1 q₁ hq₁_p).2.2.2
    have hpeq : p = q₂ := by
      by_contra hne
      have hd := (relStage_props T hk hE T.rootCenter_mem m₂).2 hp_m₂ hm₂ hne
      exact hndisj (hd.mono_left hsub)
    subst hpeq
    have hq₁_desc : q₁ ∈ dyadicCoronaDescendants T hk hE p := mem_iUnion.mpr ⟨d, hq₁_p⟩
    by_cases hqq : q₁ = p
    · subst hqq
      exact self_mem_dyadicCoronaDescendants T hk hE q₁
    · exfalso
      have hlt := (dyadicCoronaDescendants_props T hk hE hp_cent hq₁_desc).2.2.1 hqq
      omega

/-- **Global piece separation**: for any two distinct stopping nodes `q₁ ≠ q₂` in
`dyadicCoronaCubes`, their pieces are separated by strictly more than
`(1 / 10) * min (T.scale q₁.1) (T.scale q₂.1)`. -/
lemma dist_gt_of_mem_dyadicCoronaPiece_ne
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hinner : T.innerConst = 1 / 3)
    {q₁ q₂ : ℕ × X}
    (hq₁ : q₁ ∈ dyadicCoronaCubes T hk hE) (hq₂ : q₂ ∈ dyadicCoronaCubes T hk hE)
    (hne : q₁ ≠ q₂)
    {x₁ x₂ : X}
    (hx₁ : x₁ ∈ dyadicCoronaPiece T hk hE q₁) (hx₂ : x₂ ∈ dyadicCoronaPiece T hk hE q₂) :
    (1 / 10) * min (T.scale q₁.1) (T.scale q₂.1) < dist x₁ x₂ := by
  have haux : ∀ {p₁ p₂ : ℕ × X} {y₁ y₂ : X},
      p₁ ∈ dyadicCoronaCubes T hk hE → p₂ ∈ dyadicCoronaCubes T hk hE →
      p₁ ≠ p₂ → p₁.1 ≤ p₂.1 →
      y₁ ∈ dyadicCoronaPiece T hk hE p₁ → y₂ ∈ dyadicCoronaPiece T hk hE p₂ →
      (1 / 10) * T.scale p₂.1 < dist y₁ y₂ := by
    intro p₁ p₂ y₁ y₂ hp₁ hp₂ hpne hple hy₁ hy₂
    have hc₁ := centers_mem_of_mem_dyadicCoronaCubes T hk hE hp₁
    have hc₂ := centers_mem_of_mem_dyadicCoronaCubes T hk hE hp₂
    have hs₂_le_s₁ : T.scale p₂.1 ≤ T.scale p₁.1 := T.scale_anti hple
    have hs₂_pos : 0 < T.scale p₂.1 := T.scale_pos p₂.1
    have hy₁_ball : dist y₁ p₁.2 < (13 / 120) * T.scale p₁.1 :=
      Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE p₁ hy₁)
    have hy₂_ball : dist y₂ p₂.2 < (13 / 120) * T.scale p₂.1 :=
      Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE p₂ hy₂)
    rcases T.disjoint_or_subset hple hc₁ hc₂ with hdisj | hsub
    · have hp₂_not_cube₁ : p₂.2 ∉ T.cube p₁.1 p₁.2 :=
        Set.disjoint_right.mp hdisj (T.mem_cube_self hc₂)
      have hp₂_far : (1 / 3) * T.scale p₁.1 ≤ dist p₂.2 p₁.2 := by
        by_contra hlt
        push Not at hlt
        exact hp₂_not_cube₁ (ball_third_inter_subset_cube T hinner hc₁
          ⟨Metric.mem_ball.mpr hlt, T.centers_subset _ hc₂⟩)
      have htri1 : dist p₂.2 p₁.2 ≤ dist p₂.2 y₁ + dist y₁ p₁.2 := dist_triangle p₂.2 y₁ p₁.2
      have htri2 : dist p₂.2 y₁ ≤ dist p₂.2 y₂ + dist y₂ y₁ := dist_triangle p₂.2 y₂ y₁
      rw [dist_comm p₂.2 y₂, dist_comm y₂ y₁] at htri2
      linarith
    · have hndisj : ¬ Disjoint (T.cube p₁.1 p₁.2) (T.cube p₂.1 p₂.2) := by
        intro hd
        exact Set.disjoint_right.mp hd (T.mem_cube_self hc₂) (hsub (T.mem_cube_self hc₂))
      have hp₂_desc :=
        mem_dyadicCoronaDescendants_of_not_disjoint_cube T hk hE hp₁ hp₂ hple hndisj
      obtain ⟨q', hq'_child, hp₂_q'⟩ :=
        exists_child_of_mem_descendants_ne T hk hE hp₂_desc hpne.symm
      have hq'_cent := (dyadicCoronaChildren_subset T hk hE hq'_child).1
      rcases dyadicCoronaDescendants_props T hk hE hq'_cent hp₂_q' with ⟨_, hq'p₂, _, hsub_q'⟩
      have hp₂_in_q' : p₂.2 ∈ T.cube q'.1 q'.2 := hsub_q' (T.mem_cube_self hc₂)
      rcases hq'_child with ⟨_, _, _, _, hsep_q', -⟩
      have hinf_gt : (1 / 4) * T.scale q'.1 < Metric.infDist p₂.2 (dyadicCoronaPiece T hk hE p₁) :=
        hsep_q' p₂.2 hp₂_in_q'
      have hp₂_y₁ : Metric.infDist p₂.2 (dyadicCoronaPiece T hk hE p₁) ≤ dist p₂.2 y₁ :=
        Metric.infDist_le_dist_of_mem hy₁
      have hs₂_le_sq' : T.scale p₂.1 ≤ T.scale q'.1 := T.scale_anti hq'p₂
      have htri : dist p₂.2 y₁ ≤ dist p₂.2 y₂ + dist y₂ y₁ := dist_triangle p₂.2 y₂ y₁
      rw [dist_comm p₂.2 y₂, dist_comm y₂ y₁] at htri
      linarith
  rcases le_total q₁.1 q₂.1 with hle | hle
  · rw [min_eq_right (T.scale_anti hle)]
    exact haux hq₁ hq₂ hne hle hx₁ hx₂
  · rw [min_eq_left (T.scale_anti hle), dist_comm]
    exact haux hq₂ hq₁ hne.symm hle hx₂ hx₁

/-- Distinct corona stopping cubes have pairwise disjoint corona pieces. -/
lemma dyadicCoronaCubes_pairwiseDisjoint_piece
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hinner : T.innerConst = 1 / 3) :
    (dyadicCoronaCubes T hk hE).PairwiseDisjoint (dyadicCoronaPiece T hk hE) := by
  intro q₁ hq₁ q₂ hq₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hlt := dist_gt_of_mem_dyadicCoronaPiece_ne T hk hE hinner hq₁ hq₂ hne hx₁ hx₂
  rw [dist_self] at hlt
  have hpos : 0 < (1 / 10) * min (T.scale q₁.1) (T.scale q₂.1) :=
    mul_pos (by norm_num) (lt_min (T.scale_pos q₁.1) (T.scale_pos q₂.1))
  linarith

/-- Geometric decay of the unresolved cube measure at relative stage `m` under a valid node `q`. -/
private lemma measure_biUnion_relStage_cube_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {q : ℕ × X} (hq : q.2 ∈ T.centers q.1) (m : ℕ) :
    let c₀ := min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))
    (∑' p : ↥(dyadicCoronaRelStage T hk hE q m), μH[k] (T.cube p.1.1 p.1.2)) =
      μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, T.cube p.1 p.2) ∧
    μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, T.cube p.1 p.2) ≤
      ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] (T.cube q.1 q.2) := by
  intro c₀
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have h24_pos : 0 < (24 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have h1mc₀_nonneg : 0 ≤ 1 - c₀ := by linarith
  have hE_fin : μH[k] E < ⊤ := hE_adr.hausdorffMeasure_lt_top_of_isBounded hbd
  have hsum_eq : ∀ j : ℕ,
      (∑' p : ↥(dyadicCoronaRelStage T hk hE q j), μH[k] (T.cube p.1.1 p.1.2)) =
        μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q j, T.cube p.1 p.2) := by
    intro j
    refine (measure_biUnion (countable_dyadicCoronaRelStage T hk hE q j)
      (relStage_props T hk hE hq j).2 ?_).symm
    intro p hp
    exact T.measurableSet_cube ((relStage_props T hk hE hq j).1 p hp).1
  refine ⟨hsum_eq m, ?_⟩
  induction m with
  | zero =>
    have hu0 : (⋃ p ∈ dyadicCoronaRelStage T hk hE q 0, T.cube p.1 p.2) = T.cube q.1 q.2 := by
      simp [dyadicCoronaRelStage]
    rw [hu0, pow_zero, ENNReal.ofReal_one, one_mul]
  | succ m ih =>
    have hdiff_le : ∀ p ∈ dyadicCoronaRelStage T hk hE q m,
        μH[k] (T.cube p.1 p.2 \ dyadicCoronaPiece T hk hE p) ≤
          ENNReal.ofReal (1 - c₀) * μH[k] (T.cube p.1 p.2) := by
      intro p hp
      have hp_cent := ((relStage_props T hk hE hq m).1 p hp).1
      let Qp := T.cube p.1 p.2
      let Fp := dyadicCoronaPiece T hk hE p
      have hFp_meas : MeasurableSet Fp := (isClosed_dyadicCoronaPiece T hk hE p).measurableSet
      have hQp_lt_top : μH[k] Qp < ⊤ :=
        (measure_mono (T.cube_subset p.1 p.2 hp_cent)).trans_lt hE_fin
      have hcap : ENNReal.ofReal c₀ * μH[k] Qp ≤ μH[k] (Qp ∩ Fp) :=
        dyadicCoronaPiece_capture T hk hE hbd hbase hinner houter hp_cent
      have hpart : μH[k] (Qp \ Fp) + μH[k] (Qp ∩ Fp) = μH[k] Qp :=
        measure_sdiff_add_inter Qp hFp_meas
      have hsplit : ENNReal.ofReal (1 - c₀) * μH[k] Qp + ENNReal.ofReal c₀ * μH[k] Qp =
          μH[k] Qp := by
        rw [← add_mul, ← ENNReal.ofReal_add h1mc₀_nonneg hc₀_pos.le, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]
      have hterm_ne_top : ENNReal.ofReal c₀ * μH[k] Qp ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQp_lt_top.ne
      refine (ENNReal.add_le_add_iff_right hterm_ne_top).mp ?_
      calc μH[k] (Qp \ Fp) + ENNReal.ofReal c₀ * μH[k] Qp
        _ ≤ μH[k] (Qp \ Fp) + μH[k] (Qp ∩ Fp) := add_le_add_right hcap _
        _ = μH[k] Qp := hpart
        _ = ENNReal.ofReal (1 - c₀) * μH[k] Qp + ENNReal.ofReal c₀ * μH[k] Qp := hsplit.symm
    have hunion_succ :
        (⋃ p' ∈ dyadicCoronaRelStage T hk hE q (m + 1), T.cube p'.1 p'.2) =
          ⋃ p ∈ dyadicCoronaRelStage T hk hE q m,
            (T.cube p.1 p.2 \ dyadicCoronaPiece T hk hE p) := by
      ext x
      change (x ∈ ⋃ p' ∈ ⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaChildren T hk hE p,
          T.cube p'.1 p'.2) ↔ _
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p', ⟨p, hp, hp'⟩, hxp'⟩
        refine ⟨p, hp, ?_⟩
        rw [← biUnion_dyadicCoronaChildren_eq T hk hE houter
          ((relStage_props T hk hE hq m).1 p hp).1]
        exact mem_iUnion₂.mpr ⟨p', hp', hxp'⟩
      · rintro ⟨p, hp, hxp⟩
        rw [← biUnion_dyadicCoronaChildren_eq T hk hE houter
          ((relStage_props T hk hE hq m).1 p hp).1] at hxp
        rcases mem_iUnion₂.mp hxp with ⟨p', hp', hxp'⟩
        exact ⟨p', ⟨p, hp, hp'⟩, hxp'⟩
    rw [hunion_succ]
    calc μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m,
          (T.cube p.1 p.2 \ dyadicCoronaPiece T hk hE p))
      _ ≤ ∑' p : ↥(dyadicCoronaRelStage T hk hE q m),
            μH[k] (T.cube p.1.1 p.1.2 \ dyadicCoronaPiece T hk hE p.1) :=
        measure_biUnion_le _ (countable_dyadicCoronaRelStage T hk hE q m) _
      _ ≤ ∑' p : ↥(dyadicCoronaRelStage T hk hE q m),
            ENNReal.ofReal (1 - c₀) * μH[k] (T.cube p.1.1 p.1.2) :=
        tsum_le_tsum fun p ↦ hdiff_le p.1 p.2
      _ = ENNReal.ofReal (1 - c₀) *
            ∑' p : ↥(dyadicCoronaRelStage T hk hE q m), μH[k] (T.cube p.1.1 p.1.2) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 - c₀) *
            μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, T.cube p.1 p.2) := by
        rw [hsum_eq m]
      _ ≤ ENNReal.ofReal (1 - c₀) *
            (ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] (T.cube q.1 q.2)) :=
        mul_le_mul_of_nonneg_left ih bot_le
      _ = ENNReal.ofReal ((1 - c₀) ^ (m + 1)) * μH[k] (T.cube q.1 q.2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h1mc₀_nonneg, pow_succ']

/-- **Residual measure decay at corona stage `m`**: the uncovered part
`E \ ⋃ j < m, ⋃ q ∈ stage j, F_q` lies inside the union of stage-`m` cubes and has measure at most
`(1 - c₀) ^ m * μH[k] E`. -/
lemma residual_dyadicCoronaStage_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2) (m : ℕ) :
    let c₀ := min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))
    E \ (⋃ j ∈ Finset.range m, ⋃ q ∈ dyadicCoronaStage T hk hE j, dyadicCoronaPiece T hk hE q) ⊆
      ⋃ q ∈ dyadicCoronaStage T hk hE m, T.cube q.1 q.2 ∧
    μH[k] (E \ (⋃ j ∈ Finset.range m,
      ⋃ q ∈ dyadicCoronaStage T hk hE j, dyadicCoronaPiece T hk hE q)) ≤
      ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] E := by
  intro c₀
  have hsub : E \ (⋃ j ∈ Finset.range m,
        ⋃ q ∈ dyadicCoronaStage T hk hE j, dyadicCoronaPiece T hk hE q) ⊆
      ⋃ q ∈ dyadicCoronaStage T hk hE m, T.cube q.1 q.2 := by
    induction m with
    | zero =>
      intro x hx
      refine mem_iUnion₂.mpr ⟨(0, T.rootCenter), by simp, ?_⟩
      rw [T.cube_zero]
      exact hx.1
    | succ m ih =>
      intro x hx
      have hx_prev : x ∈ E \ (⋃ j ∈ Finset.range m,
          ⋃ q ∈ dyadicCoronaStage T hk hE j, dyadicCoronaPiece T hk hE q) := by
        refine ⟨hx.1, fun hmem ↦ hx.2 ?_⟩
        rcases mem_iUnion₂.mp hmem with ⟨j, hj, hxj⟩
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),
          hxj⟩
      rcases mem_iUnion₂.mp (ih hx_prev) with ⟨q, hq, hxq⟩
      have hq_cent : q.2 ∈ T.centers q.1 :=
        centers_mem_of_mem_dyadicCoronaCubes T hk hE (mem_iUnion.mpr ⟨m, hq⟩)
      have hx_not_Fq : x ∉ dyadicCoronaPiece T hk hE q := fun hxFq ↦ hx.2 <|
        mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
          mem_iUnion₂.mpr ⟨q, hq, hxFq⟩⟩
      have hpart := biUnion_dyadicCoronaChildren_eq T hk hE houter hq_cent
      have hxq_child : x ∈ ⋃ q' ∈ dyadicCoronaChildren T hk hE q, T.cube q'.1 q'.2 := by
        rw [hpart]
        exact ⟨hxq, hx_not_Fq⟩
      rcases mem_iUnion₂.mp hxq_child with ⟨q', hq', hxq'⟩
      exact mem_iUnion₂.mpr ⟨q', mem_iUnion₂.mpr ⟨q, hq, hq'⟩, hxq'⟩
  refine ⟨hsub, ?_⟩
  have hdec := (measure_biUnion_relStage_cube_le T hk hE hbd hbase hinner houter
    (q := (0, T.rootCenter)) T.rootCenter_mem m).2
  rw [← dyadicCoronaStage_eq_relStage, T.cube_zero] at hdec
  exact (measure_mono hsub).trans hdec

/-- **Corona descendant Hausdorff measure bound**: for every stopping cube
`q ∈ dyadicCoronaCubes T hk hE`, the `k`-dimensional Hausdorff measure of the union of corona
pieces over `dyadicCoronaDescendants T hk hE q` equals the sum of their Hausdorff measures and is
bounded above by `coronaDescendantConst k C_E θ₁ C₁ * μH[k] (T.cube q.1 q.2)`. -/
theorem hausdorffMeasure_biUnion_dyadicCoronaDescendants
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {q : ℕ × X} (hq : q ∈ dyadicCoronaCubes T hk hE) :
    μH[k] (⋃ q' ∈ dyadicCoronaDescendants T hk hE q, dyadicCoronaPiece T hk hE q') =
      (∑' q' : ↥(dyadicCoronaDescendants T hk hE q),
        μH[k] (dyadicCoronaPiece T hk hE q'.1)) ∧
    μH[k] (⋃ q' ∈ dyadicCoronaDescendants T hk hE q, dyadicCoronaPiece T hk hE q') ≤
      ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) * μH[k] (T.cube q.1 q.2) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_pos_of_dyadicCubeTree T hk hE with ⟨hC₁, -⟩
  have hq_cent : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq
  let D : Set (ℕ × X) := dyadicCoronaDescendants T hk hE q
  have hD_count : D.Countable := countable_dyadicCoronaDescendants T hk hE q
  have hD_sub : D ⊆ dyadicCoronaCubes T hk hE :=
    fun _ hp ↦ mem_dyadicCoronaCubes_of_mem_descendants T hk hE hq hp
  have hD_disj : D.PairwiseDisjoint (dyadicCoronaPiece T hk hE) :=
    (dyadicCoronaCubes_pairwiseDisjoint_piece T hk hE hinner).subset hD_sub
  have heq_sum :
      μH[k] (⋃ q' ∈ D, dyadicCoronaPiece T hk hE q') =
        ∑' q' : ↥D, μH[k] (dyadicCoronaPiece T hk hE q'.1) :=
    measure_biUnion hD_count hD_disj fun q' _ ↦
      (isClosed_dyadicCoronaPiece T hk hE q').measurableSet
  refine ⟨heq_sum, ?_⟩
  let c₀ : ℝ := min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hC'_pos : 0 < extensionADRConst k C₁ 20 := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
  have h24_pos : 0 < (24 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have h1mc₀_nonneg : 0 ≤ 1 - c₀ := by linarith
  have h1mc₀_lt_one : 1 - c₀ < 1 := by linarith
  have hunion_stages :
      (⋃ q' ∈ D, dyadicCoronaPiece T hk hE q') =
        ⋃ m : ℕ, ⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE p := by
    change (⋃ q' ∈ ⋃ m : ℕ, dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE q') = _
    rw [biUnion_iUnion]
  have hstage_le : ∀ m : ℕ,
      μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE p) ≤
        ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
          (ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] (T.cube q.1 q.2)) := by
    intro m
    rcases measure_biUnion_relStage_cube_le T hk hE hbd hbase hinner houter hq_cent m with
      ⟨hsum_m, hdec_m⟩
    calc μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE p)
      _ ≤ ∑' p : ↥(dyadicCoronaRelStage T hk hE q m),
            μH[k] (dyadicCoronaPiece T hk hE p.1) :=
        measure_biUnion_le _ (countable_dyadicCoronaRelStage T hk hE q m) _
      _ ≤ ∑' p : ↥(dyadicCoronaRelStage T hk hE q m),
            ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) * μH[k] (T.cube p.1.1 p.1.2) :=
        tsum_le_tsum fun p ↦
          hausdorffMeasure_dyadicCoronaPiece_le T hk hE hbd hbase hinner
            ((relStage_props T hk hE hq_cent m).1 p.1 p.2).1
      _ = ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
            ∑' p : ↥(dyadicCoronaRelStage T hk hE q m), μH[k] (T.cube p.1.1 p.1.2) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
            μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, T.cube p.1 p.2) := by
        rw [hsum_m]
      _ ≤ ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
            (ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] (T.cube q.1 q.2)) :=
        mul_le_mul_of_nonneg_left hdec_m bot_le
  have hgeom_sum :
      (∑' m : ℕ, ENNReal.ofReal ((1 - c₀) ^ m)) = ENNReal.ofReal c₀⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg h1mc₀_nonneg m)
      (summable_geometric_of_lt_one h1mc₀_nonneg h1mc₀_lt_one),
      tsum_geometric_of_lt_one h1mc₀_nonneg h1mc₀_lt_one, sub_sub_cancel]
  have hconst_eq :
      ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) * ENNReal.ofReal c₀⁻¹ =
        ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) := by
    rw [← ENNReal.ofReal_mul (by positivity), coronaDescendantConst_def, pieceADRConst_eq,
      div_eq_mul_inv]
  rw [hunion_stages]
  calc μH[k] (⋃ m : ℕ, ⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE p)
    _ ≤ ∑' m : ℕ, μH[k] (⋃ p ∈ dyadicCoronaRelStage T hk hE q m, dyadicCoronaPiece T hk hE p) :=
      measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
          (ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] (T.cube q.1 q.2)) :=
      tsum_le_tsum hstage_le
    _ = ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) *
          ((∑' m : ℕ, ENNReal.ofReal ((1 - c₀) ^ m)) * μH[k] (T.cube q.1 q.2)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = (ENNReal.ofReal (extensionADRConst k C₁ 20 * C_E) * ENNReal.ofReal c₀⁻¹) *
          μH[k] (T.cube q.1 q.2) := by
      rw [hgeom_sum, mul_assoc]
    _ = ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) * μH[k] (T.cube q.1 q.2) := by
      rw [hconst_eq]

/-- Scale-climbing ancestor lemma: given `q ∈ dyadicCoronaStage T hk hE m` and
`R' < 70 * T.scale 0`, there exists a corona ancestor `q_j ∈ dyadicCoronaCubes T hk hE` of `q`
with `R' < 70 * T.scale q_j.1` that is either `q` itself or has a corona child `p` above `q` with
`70 * T.scale p.1 ≤ R'`. -/
lemma exists_dyadicCoronaStage_scale_ancestor
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    {R' : ℝ} (hR' : R' < 70 * T.scale 0) :
    ∀ (m : ℕ) {q : ℕ × X}, q ∈ dyadicCoronaStage T hk hE m →
      ∃ q_j ∈ dyadicCoronaCubes T hk hE,
        R' < 70 * T.scale q_j.1 ∧
        (q_j = q ∨ ∃ p ∈ dyadicCoronaChildren T hk hE q_j,
          q ∈ dyadicCoronaDescendants T hk hE p ∧ 70 * T.scale p.1 ≤ R') := by
  intro m
  induction m with
  | zero =>
    intro q hq
    rw [dyadicCoronaStage_zero, mem_singleton_iff] at hq
    subst hq
    exact ⟨(0, T.rootCenter), mem_iUnion.mpr ⟨0, by simp⟩, hR', Or.inl rfl⟩
  | succ m ih =>
    intro q hq
    rw [dyadicCoronaStage_succ, mem_iUnion₂] at hq
    rcases hq with ⟨p₀, hp₀, hqp₀⟩
    by_cases hlt : R' < 70 * T.scale q.1
    · refine ⟨q, mem_iUnion.mpr ⟨m + 1, ?_⟩, hlt, Or.inl rfl⟩
      exact mem_iUnion₂.mpr ⟨p₀, hp₀, hqp₀⟩
    · push Not at hlt
      obtain ⟨q_j, hq_j_mem, hq_j_lt, hcase⟩ := ih hp₀
      refine ⟨q_j, hq_j_mem, hq_j_lt, Or.inr ?_⟩
      rcases hcase with rfl | ⟨p, hp_child, hp₀_desc, hp_le⟩
      · exact ⟨q, hqp₀, self_mem_dyadicCoronaDescendants T hk hE q, hlt⟩
      · have hq_in_p₀ : q ∈ dyadicCoronaDescendants T hk hE p₀ :=
          mem_iUnion.mpr ⟨1, by simpa [dyadicCoronaRelStage] using hqp₀⟩
        exact ⟨p, hp_child, dyadicCoronaDescendants_trans T hk hE hp₀_desc hq_in_p₀, hp_le⟩

end CoronaTree

end Papers.arxiv_2108_01581
