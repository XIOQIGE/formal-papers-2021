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

public import Papers.arxiv_2108_01581.Defs

import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Counterexamples for Bounded-Scale Regularity and Quantitative Big Pieces

This module formalizes three counterexamples on metric Borel spaces clarifying three
statement-level formulations in `arXiv:2108.01581`, verified under standard Lean axioms:

1. Restricting the upper Ahlfors–David regularity bound $\mu_H^k(E \cap B(x, r)) < C r^k$ to radii
   $0 < r < \mathrm{diam}(E)$ (`IsADRLiteralWith`, `IsADRLiteral`) permits bounded non-doubling
   sets of infinite $1$-dimensional Hausdorff measure for which no regular superset in the
   single-step Big-Pieces class exists (`exists_counterexample_literalADR_superset_dim_one`).
2. Fixing a pair of Big-Pieces constants $(\theta_1', \theta_2')$ while leaving the Ahlfors–David
   regularity constants existential (`bigPiecesTheta`) does not suffice for set equality with a
   fixed-parameter $3$-fold Big-Pieces class at dimension $k = 0$
   (`exists_counterexample_fixed_theta_bigPieces_eq`).
3. In the regular-extension construction for bounded subsets $G \subseteq E$, the Big-Pieces
   constant of an extension $\tilde{G} \subseteq \{x \in E : \mathrm{dist}(x, G) < 3 D / A\}$
   ($D = \mathrm{diam}(G)$) cannot be chosen as a function $\theta(k, \theta_E, A)$ independent of
   the Ahlfors–David regularity constant $C_E$ of $E$
   (`exists_counterexample_extension_bp_indep_of_adrConst`).

## Main declarations

* `Papers.arxiv_2108_01581.IsADRLiteralWith`, `Papers.arxiv_2108_01581.isADRLiteralWith_def`,
  `Papers.arxiv_2108_01581.isADRLiteralWith_iff`, `Papers.arxiv_2108_01581.IsADRLiteral`,
  `Papers.arxiv_2108_01581.isADRLiteral_def`, `Papers.arxiv_2108_01581.isADRLiteral_iff`:
  bounded-scale quantitative and existential $k$-Ahlfors–David regularity with the upper bound
  restricted to `ENNReal.ofReal r < Metric.ediam E`.
* `Papers.arxiv_2108_01581.bigPiecesLiteralWith`,
  `Papers.arxiv_2108_01581.bigPiecesLiteralWith_def`,
  `Papers.arxiv_2108_01581.mem_bigPiecesLiteralWith_iff`: quantitative Big-Pieces operator
  associated with `IsADRLiteralWith`.
* `Papers.arxiv_2108_01581.exists_counterexample_literalADR_superset_dim_one`: metric Borel space
  witness at $k = 1$ where $E$ lies in the two-fold `bigPiecesLiteralWith` class over closed
  `IsADRLiteralWith 1 3` sets, yet admits no `IsADRLiteral 1` superset with Big Pieces of
  $\mathcal{F}$.
* `Papers.arxiv_2108_01581.bigPiecesTheta`, `Papers.arxiv_2108_01581.bigPiecesTheta_def`,
  `Papers.arxiv_2108_01581.mem_bigPiecesTheta_iff`: Big-Pieces operator with fixed $\theta$ and
  existential regularity constant.
* `Papers.arxiv_2108_01581.exists_counterexample_fixed_theta_bigPieces_eq`: finite metric Borel
  space witness at $k = 0$ where no $\theta_1', \theta_2' > 0$ yield set equality between the
  two-fold fixed-$(\theta_1', \theta_2')$ class and the three-fold fixed-$3/4$ class.
* `Papers.arxiv_2108_01581.exists_counterexample_extension_bp_indep_of_adrConst`: finite metric
  Borel space witnesses at $k = 0$, $\theta_E = 1 / 2$, and $A = 10$ showing that no candidate
  Big-Pieces constant $\theta' > 0$ independent of $C_E$ works uniformly for bounded-neighborhood
  extensions of $G \subseteq E$.

## Source correspondence

* Section 1 and `\label{t:thm-1}` (`BP_-_FINAL.tex`, `arXiv:2108.01581`): comparison between the
  bounded-scale upper regularity quantifier $r \in (0, \mathrm{diam}(E))$
  (`Papers.arxiv_2108_01581.IsADRLiteralWith`,
  `Papers.arxiv_2108_01581.exists_counterexample_literalADR_superset_dim_one`) and unrestricted
  positive-scale upper regularity (`Papers.arxiv_2108_01581.IsADRWith`).
* `\label{c:cor-1}` (`BP_-_FINAL.tex`, `arXiv:2108.01581`): comparison between
  fixed-$(\theta_1', \theta_2')$ iteration (`Papers.arxiv_2108_01581.bigPiecesTheta`,
  `Papers.arxiv_2108_01581.exists_counterexample_fixed_theta_bigPieces_eq`) and existential
  parameter stabilization (`Papers.arxiv_2108_01581.bigPiecesIter`).
* `\label{l:lem-2}` (`BP_-_FINAL.tex`, `arXiv:2108.01581`): dependence of the extension Big-Pieces
  constant on the regularity constant $C_E$ of $E$
  (`Papers.arxiv_2108_01581.exists_counterexample_extension_bp_indep_of_adrConst`).

## Formalization Notes

* In Section 1 of `arXiv:2108.01581`, the upper regularity inequality is stated under
  $r \in (0, \mathrm{diam}(E))$, whereas the proof of `\label{t:thm-1}` uses upper regularity at
  all positive scales; `exists_counterexample_literalADR_superset_dim_one` records a
  $1$-dimensional metric-space witness showing that `\label{t:thm-1}` does not hold under the
  restricted upper quantifier alone.
* In `\label{c:cor-1}` of `arXiv:2108.01581`, the statement quantifies fixed
  $\theta_1', \theta_2' > 0$ for set equality with $\mathrm{BP}^j(\mathcal{F})$ at fixed
  $\theta_1, \dots, \theta_j > 0$, whereas the proof establishes stabilization of the existential
  operator $\mathrm{BP}^j(\mathcal{F})$; `exists_counterexample_fixed_theta_bigPieces_eq` shows
  that no single pair $(\theta_1', \theta_2')$ yields set equality at $j = 3$.
* In `\label{l:lem-2}` of `arXiv:2108.01581`, part (ii) writes the regularity constant of
  $\tilde{G}$ as $C(k, C_E, A)$, whereas the concluding sentence writes the Big-Pieces constant of
  $\tilde{G}$ as $\theta(k, \theta_E, A)$ without $C_E$;
  `exists_counterexample_extension_bp_indep_of_adrConst` shows that at $k = 0$, $\theta_E = 1 / 2$,
  and $A = 10$, no positive constant $\theta'$ independent of $C_E$ suffices.
-/

@[expose] public section

namespace Papers.arxiv_2108_01581

open MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

section LiteralADRDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Bounded-scale quantitative `k`-Ahlfors–David regularity with constant `C`: `E` is closed,
nontrivial, `1 < C`, and satisfies both `C⁻¹ * r ^ k < μH[k] (E ∩ ball x r)` and
`μH[k] (E ∩ ball x r) < C * r ^ k` for all `x ∈ E` and `0 < r` with
`ENNReal.ofReal r < Metric.ediam E`. -/
def IsADRLiteralWith (k C : ℝ) (E : Set X) : Prop :=
  IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k))

/-- Explicit equational unfolding of `IsADRLiteralWith`. -/
lemma isADRLiteralWith_def (k C : ℝ) (E : Set X) :
    IsADRLiteralWith k C E =
      (IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k))) :=
  rfl

/-- Characterization of `IsADRLiteralWith k C E`. -/
@[simp, grind =]
lemma isADRLiteralWith_iff {k C : ℝ} {E : Set X} :
    IsADRLiteralWith k C E ↔
      IsClosed E ∧ E.Nontrivial ∧ 1 < C ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ k) < μH[k] (E ∩ Metric.ball x r)) ∧
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam E →
          μH[k] (E ∩ Metric.ball x r) < ENNReal.ofReal (C * r ^ k)) :=
  Iff.rfl

/-- Existential bounded-scale `k`-Ahlfors–David regularity: there exists `C : ℝ` such that
`IsADRLiteralWith k C E`. -/
def IsADRLiteral (k : ℝ) (E : Set X) : Prop :=
  ∃ C : ℝ, IsADRLiteralWith k C E

/-- Explicit equational unfolding of `IsADRLiteral`. -/
lemma isADRLiteral_def (k : ℝ) (E : Set X) :
    IsADRLiteral k E = ∃ C : ℝ, IsADRLiteralWith k C E :=
  rfl

/-- Characterization of `IsADRLiteral k E`. -/
@[simp, grind =]
lemma isADRLiteral_iff {k : ℝ} {E : Set X} :
    IsADRLiteral k E ↔ ∃ C : ℝ, IsADRLiteralWith k C E :=
  Iff.rfl

/-- Quantitative Big-Pieces operator associated with `IsADRLiteralWith`: the collection of sets
`E` satisfying `IsADRLiteralWith k C E` and `HasBigPiecesWith k θ ℱ E`. -/
def bigPiecesLiteralWith (k C θ : ℝ) (ℱ : Set (Set X)) : Set (Set X) :=
  {E | IsADRLiteralWith k C E ∧ HasBigPiecesWith k θ ℱ E}

/-- Explicit equational unfolding of `bigPiecesLiteralWith`. -/
lemma bigPiecesLiteralWith_def (k C θ : ℝ) (ℱ : Set (Set X)) :
    bigPiecesLiteralWith k C θ ℱ = {E | IsADRLiteralWith k C E ∧ HasBigPiecesWith k θ ℱ E} :=
  rfl

/-- Membership characterization for `bigPiecesLiteralWith`. -/
@[simp, grind =]
lemma mem_bigPiecesLiteralWith_iff {k C θ : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    E ∈ bigPiecesLiteralWith k C θ ℱ ↔ IsADRLiteralWith k C E ∧ HasBigPiecesWith k θ ℱ E :=
  Iff.rfl

end LiteralADRDefs

section CounterexampleLiteralADR

private structure FourBlockIdx where
  block : Fin 4
  idx : ℕ
  deriving DecidableEq

private def isFarBlock : Fin 4 → Fin 4 → Bool
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

private lemma isFarBlock_comm : ∀ a b : Fin 4, isFarBlock a b = isFarBlock b a := by decide

private def fourBlockDist (u v : FourBlockIdx) : ℝ :=
  if u = v then 0 else if isFarBlock u.block v.block then 2 else 1

private lemma fourBlockDist_nonneg (u v : FourBlockIdx) : 0 ≤ fourBlockDist u v := by
  dsimp only [fourBlockDist]; split_ifs <;> norm_num

private lemma one_le_fourBlockDist {u v : FourBlockIdx} (hne : u ≠ v) :
    1 ≤ fourBlockDist u v := by
  simp only [fourBlockDist, hne, ↓reduceIte]; split_ifs <;> norm_num

private lemma fourBlockDist_le_two (u v : FourBlockIdx) : fourBlockDist u v ≤ 2 := by
  dsimp only [fourBlockDist]; split_ifs <;> norm_num

private instance : MetricSpace FourBlockIdx where
  dist := fourBlockDist
  dist_self u := by simp [fourBlockDist]
  dist_comm u v := by
    by_cases h : u = v
    · subst h; rfl
    · simp [fourBlockDist, h, Ne.symm h, isFarBlock_comm]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw
      simpa [fourBlockDist] using add_nonneg (fourBlockDist_nonneg u v) (fourBlockDist_nonneg v u)
    · by_cases huv : u = v
      · subst huv; simp [fourBlockDist]
      · by_cases hvw : v = w
        · subst hvw; simp [fourBlockDist]
        · linarith [fourBlockDist_le_two u w, one_le_fourBlockDist huv, one_le_fourBlockDist hvw]
  eq_of_dist_eq_zero {_ _} h0 := by by_contra hne; linarith [one_le_fourBlockDist hne]

private lemma one_le_dist_fourBlockIdx {u v : FourBlockIdx} (hne : u ≠ v) : 1 ≤ dist u v :=
  one_le_fourBlockDist hne

private lemma dist_fourBlockIdx_le_one {u v : FourBlockIdx}
    (hnear : isFarBlock u.block v.block = false) : dist u v ≤ 1 := by
  change fourBlockDist u v ≤ 1
  by_cases h : u = v <;> simp [fourBlockDist, h, hnear]

private instance : DiscreteTopology FourBlockIdx := by
  rw [discreteTopology_iff_isOpen_singleton]
  refine fun u ↦ Metric.isOpen_singleton_iff.mpr ⟨1 / 2, by norm_num, fun v hv ↦ ?_⟩
  by_contra hne; linarith [one_le_dist_fourBlockIdx hne]

private instance : Countable FourBlockIdx :=
  Countable.of_equiv (Fin 4 × ℕ)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun u ↦ (u.block, u.idx), fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : MeasurableSpace FourBlockIdx := borel FourBlockIdx
private instance : BorelSpace FourBlockIdx := ⟨rfl⟩

private def segEmbed (u : FourBlockIdx) (t : ℝ) : FourBlockIdx × ℝ := (u, t)

private lemma isometry_segEmbed (u : FourBlockIdx) : Isometry (segEmbed u) := fun _ _ ↦ by
  simp [segEmbed, Prod.edist_eq]

private def cyl (S : Set FourBlockIdx) : Set (FourBlockIdx × ℝ) := S ×ˢ Set.Icc (0 : ℝ) 1
private def seg (u : FourBlockIdx) : Set (FourBlockIdx × ℝ) := cyl {u}
private def blockCyl (b : Fin 4) : Set (FourBlockIdx × ℝ) := cyl {u | u.block = b}

private lemma eq_of_mem_ball_le_one {u v : FourBlockIdx} {s t R : ℝ}
    (h : (v, t) ∈ Metric.ball (u, s) R) (hR1 : R ≤ 1) : v = u := by
  by_contra hne
  linarith [one_le_dist_fourBlockIdx hne, (max_lt_iff.mp (Metric.mem_ball.mp h)).1]

private lemma cyl_inter_ball_eq_image {S : Set FourBlockIdx} {u : FourBlockIdx} (hu : u ∈ S)
    {s r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cyl S ∩ Metric.ball (u, s) r = segEmbed u '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball s r) := by
  ext ⟨v, t⟩
  constructor
  · rintro ⟨⟨_, ht⟩, hball⟩
    exact ⟨t, ⟨ht, (max_lt_iff.mp (Metric.mem_ball.mp hball)).2⟩,
      Prod.ext (eq_of_mem_ball_le_one hball hr1).symm rfl⟩
  · rintro ⟨t', ⟨ht', hts⟩, hpt⟩
    rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
    exact ⟨⟨hu, ht'⟩, Metric.mem_ball.mpr (max_lt (by simpa using hr0) hts)⟩

private lemma ediam_cyl_eq_one {S : Set FourBlockIdx} (hS : S.Nonempty)
    (hnear : ∀ u ∈ S, ∀ v ∈ S, isFarBlock u.block v.block = false) :
    Metric.ediam (cyl S) = 1 := by
  refine le_antisymm (Metric.ediam_le fun ⟨u, s⟩ hus ⟨v, t⟩ hvt ↦ ?_) ?_
  · rw [edist_dist, Prod.dist_eq]
    have huv : dist u v ≤ 1 := dist_fourBlockIdx_le_one (hnear u hus.1 v hvt.1)
    have hst : dist s t ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hus.2.1, hvt.2.2], by linarith [hus.2.2, hvt.2.1]⟩
    exact (ENNReal.ofReal_le_ofReal (max_le huv hst)).trans_eq ENNReal.ofReal_one
  · obtain ⟨u, hu⟩ := hS
    have hd : dist (u, (0 : ℝ)) (u, (1 : ℝ)) = 1 := by simp [Prod.dist_eq]
    calc (1 : ℝ≥0∞)
      _ = edist (u, (0 : ℝ)) (u, (1 : ℝ)) := by rw [edist_dist, hd, ENNReal.ofReal_one]
      _ ≤ Metric.ediam (cyl S) :=
        Metric.edist_le_ediam_of_mem ⟨hu, by norm_num⟩ ⟨hu, by norm_num⟩

private lemma isClosed_and_isADRLiteralWith_cyl {S : Set FourBlockIdx} (hS : S.Nonempty)
    (hnear : ∀ u ∈ S, ∀ v ∈ S, isFarBlock u.block v.block = false) :
    IsClosed (cyl S) ∧ IsADRLiteralWith 1 3 (cyl S) := by
  have hclosed : IsClosed (cyl S) := (isClosed_discrete S).prod isClosed_Icc
  refine ⟨hclosed, ?_⟩
  rw [isADRLiteralWith_iff]
  obtain ⟨u₀, hu₀⟩ := hS
  have hediam : Metric.ediam (cyl S) = 1 := ediam_cyl_eq_one ⟨u₀, hu₀⟩ hnear
  have hIcc : IsADRWith 1 3 (Set.Icc (0 : ℝ) 1) := isADRWith_Icc_real zero_lt_one
  refine ⟨hclosed, ⟨(u₀, 0), ⟨hu₀, by norm_num⟩, (u₀, 1), ⟨hu₀, by norm_num⟩, by simp⟩,
    by norm_num, ?_, ?_⟩
  · rintro ⟨u, s⟩ ⟨hu, hs⟩ r hr hrd
    rw [hediam, ← ENNReal.ofReal_one] at hrd
    have hr1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hrd
    rw [cyl_inter_ball_eq_image hu hr hr1.le,
      (isometry_segEmbed u).hausdorffMeasure_image (Or.inl zero_le_one)]
    refine hIcc.lt_hausdorffMeasure_inter_ball hs hr ?_
    simpa [Real.ediam_Icc] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1
  · rintro ⟨u, s⟩ ⟨hu, hs⟩ r hr hrd
    rw [hediam, ← ENNReal.ofReal_one] at hrd
    have hr1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hrd
    rw [cyl_inter_ball_eq_image hu hr hr1.le,
      (isometry_segEmbed u).hausdorffMeasure_image (Or.inl zero_le_one)]
    exact hIcc.hausdorffMeasure_inter_ball_lt hs hr

private lemma hausdorffMeasure_seg (u : FourBlockIdx) : μH[(1 : ℝ)] (seg u) = 1 := by
  have himg : seg u = segEmbed u '' Set.Icc (0 : ℝ) 1 := by
    ext ⟨v, t⟩; simp [seg, cyl, segEmbed]; tauto
  rw [himg, (isometry_segEmbed u).hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
  norm_num

private lemma hausdorffMeasure_blockCyl (b : Fin 4) : μH[(1 : ℝ)] (blockCyl b) = ⊤ := by
  have hunion : blockCyl b = ⋃ n : ℕ, seg ⟨b, n⟩ := by
    ext ⟨⟨b', n⟩, t⟩; simp [blockCyl, seg, cyl]
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (seg ⟨b, m⟩) (seg ⟨b, n⟩) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ⟨_, _⟩ hm hn ↦ hmn (by simpa [seg, cyl] using hm.1.symm.trans hn.1)
  have hmeas : ∀ n : ℕ, MeasurableSet (seg ⟨b, n⟩) := fun n ↦
    ((isClosed_discrete ({⟨b, n⟩} : Set FourBlockIdx)).prod isClosed_Icc).measurableSet
  rw [hunion, measure_iUnion hdisj hmeas]
  simp [hausdorffMeasure_seg]

private lemma blockCyl_subset_ball {b : Fin 4} {u : FourBlockIdx} {s R : ℝ}
    (hnear : isFarBlock b u.block = false) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hR : 1 < R) :
    blockCyl b ⊆ Metric.ball (u, s) R := by
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have hvu : dist v u ≤ 1 := dist_fourBlockIdx_le_one (hv.symm ▸ hnear)
  have hts : dist t s ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  exact ⟨hvu.trans_lt hR, hts.trans_lt hR⟩

private lemma mem_bigPiecesLiteralWith_cyl_of_witness {S : Set FourBlockIdx}
    {𝒢 : Set (Set (FourBlockIdx × ℝ))} (hS : S.Nonempty)
    (hnear : ∀ u ∈ S, ∀ v ∈ S, isFarBlock u.block v.block = false)
    (hwit : ∀ u ∈ S, ∃ G ∈ 𝒢, ∃ b : Fin 4,
      isFarBlock b u.block = false ∧ seg u ⊆ G ∧ blockCyl b ⊆ cyl S ∩ G) :
    cyl S ∈ bigPiecesLiteralWith 1 3 1 𝒢 := by
  refine ⟨(isClosed_and_isADRLiteralWith_cyl hS hnear).2, one_pos, ?_⟩
  rintro ⟨u, s⟩ ⟨hu, hs⟩ R _
  obtain ⟨G, hG𝒢, b, hb_near, hsegG, hbSG⟩ := hwit u hu
  refine ⟨G, hG𝒢, ?_⟩
  rcases le_or_gt R 1 with hR1 | hR1
  · have hsub : Metric.ball (u, s) R ∩ cyl S ⊆ G := fun ⟨v, t⟩ ⟨hball, _, ht⟩ ↦
      hsegG ⟨eq_of_mem_ball_le_one hball hR1, ht⟩
    rw [ENNReal.ofReal_one, one_mul, inter_eq_left.mpr hsub]
  · have hsub : blockCyl b ⊆ Metric.ball (u, s) R ∩ cyl S ∩ G := fun z hz ↦
      ⟨⟨blockCyl_subset_ball hb_near hs hR1 hz, (hbSG hz).1⟩, (hbSG hz).2⟩
    have htop : μH[(1 : ℝ)] (Metric.ball (u, s) R ∩ cyl S ∩ G) = ⊤ :=
      top_unique (hausdorffMeasure_blockCyl b ▸ measure_mono hsub)
    simp [htop]

private def pieceSet (b c : Fin 4) (m : ℕ) : Set (FourBlockIdx × ℝ) :=
  cyl ({⟨b, m⟩} ∪ {u | u.block = c})

private def baseFamily : Set (Set (FourBlockIdx × ℝ)) :=
  range (pieceSet 0 2) ∪ range (pieceSet 1 3)

private def midSet (b c : Fin 4) : Set (FourBlockIdx × ℝ) :=
  cyl {u | u.block = b ∨ u.block = c}

private lemma mem_bigPiecesLiteralWith_midSet {b c : Fin 4}
    (hnear : ∀ a₁ ∈ ({b, c} : Set (Fin 4)), ∀ a₂ ∈ ({b, c} : Set (Fin 4)),
      isFarBlock a₁ a₂ = false)
    (hp : ∀ m, pieceSet b c m ∈ baseFamily) :
    midSet b c ∈ bigPiecesLiteralWith 1 3 1 baseFamily := by
  refine mem_bigPiecesLiteralWith_cyl_of_witness ⟨⟨b, 0⟩, Or.inl rfl⟩
    (fun u hu v hv ↦ hnear u.block hu v.block hv) fun u hu ↦
      ⟨pieceSet b c u.idx, hp u.idx, c, hnear c (Or.inr rfl) u.block hu, ?_, ?_⟩
  · rintro ⟨v, t⟩ ⟨rfl, ht⟩
    rcases hu with hub | huc
    · exact ⟨Or.inl (by cases v; simpa using hub), ht⟩
    · exact ⟨Or.inr huc, ht⟩
  · exact fun z hz ↦ ⟨⟨Or.inr hz.1, hz.2⟩, Or.inr hz.1, hz.2⟩

private lemma mem_bigPiecesLiteralWith_two_target :
    midSet 0 1 ∈ bigPiecesLiteralWith 1 3 1 (bigPiecesLiteralWith 1 3 1 baseFamily) := by
  have hmid0 : midSet 0 2 ∈ bigPiecesLiteralWith 1 3 1 baseFamily :=
    mem_bigPiecesLiteralWith_midSet (by rintro a₁ (rfl | rfl) a₂ (rfl | rfl) <;> rfl)
      fun m ↦ Or.inl ⟨m, rfl⟩
  have hmid1 : midSet 1 3 ∈ bigPiecesLiteralWith 1 3 1 baseFamily :=
    mem_bigPiecesLiteralWith_midSet (by rintro a₁ (rfl | rfl) a₂ (rfl | rfl) <;> rfl)
      fun m ↦ Or.inr ⟨m, rfl⟩
  refine mem_bigPiecesLiteralWith_cyl_of_witness ⟨⟨0, 0⟩, Or.inl rfl⟩
    (by rintro u (hu | hu) v (hv | hv) <;> rw [hu, hv] <;> rfl) fun u hu ↦ ?_
  rcases hu with hu0 | hu1
  · refine ⟨midSet 0 2, hmid0, 0, by rw [hu0]; rfl, ?_, ?_⟩
    · exact fun ⟨v, t⟩ ⟨rfl, ht⟩ ↦ ⟨Or.inl hu0, ht⟩
    · exact fun z hz ↦ ⟨⟨Or.inl hz.1, hz.2⟩, Or.inl hz.1, hz.2⟩
  · refine ⟨midSet 1 3, hmid1, 1, by rw [hu1]; rfl, ?_, ?_⟩
    · exact fun ⟨v, t⟩ ⟨rfl, ht⟩ ↦ ⟨Or.inl hu1, ht⟩
    · exact fun z hz ↦ ⟨⟨Or.inr hz.1, hz.2⟩, Or.inl hz.1, hz.2⟩

/-- There exists a metric Borel space `X`, a family `ℱ` of closed sets satisfying
`IsADRLiteralWith 1 3`, and a set `E ∈ bigPiecesLiteralWith 1 3 1 (bigPiecesLiteralWith 1 3 1 ℱ)`
for which no superset `F ⊇ E` satisfies both `IsADRLiteral 1 F` and `HasBigPiecesWith 1 θ ℱ F`. -/
theorem exists_counterexample_literalADR_superset_dim_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (ℱ : Set (Set X)) (E : Set X),
      (∀ G ∈ ℱ, IsClosed G ∧ IsADRLiteralWith 1 3 G) ∧
      E ∈ bigPiecesLiteralWith 1 3 1 (bigPiecesLiteralWith 1 3 1 ℱ) ∧
      ¬ ∃ F : Set X, E ⊆ F ∧ IsADRLiteral 1 F ∧ ∃ θ : ℝ, HasBigPiecesWith 1 θ ℱ F := by
  refine ⟨FourBlockIdx × ℝ, inferInstance, inferInstance, inferInstance, baseFamily, midSet 0 1,
    ?_, mem_bigPiecesLiteralWith_two_target, ?_⟩
  · rintro G (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · refine isClosed_and_isADRLiteralWith_cyl ⟨⟨0, m⟩, Or.inl rfl⟩ ?_
      rintro u (rfl | hu) v (rfl | hv) <;> simp_all [isFarBlock]
    · refine isClosed_and_isADRLiteralWith_cyl ⟨⟨1, m⟩, Or.inl rfl⟩ ?_
      rintro u (rfl | hu) v (rfl | hv) <;> simp_all [isFarBlock]
  · rintro ⟨F, hEF, ⟨C, hFADR⟩, θ, hFBP⟩
    rw [isADRLiteralWith_iff] at hFADR
    rw [hasBigPiecesWith_iff] at hFBP
    let x₀ : FourBlockIdx × ℝ := (⟨0, 0⟩, 0)
    have hx₀F : x₀ ∈ F := hEF ⟨Or.inl rfl, by norm_num⟩
    have hA₀_sub : blockCyl 0 ⊆ Metric.ball x₀ (3 / 2) ∩ F := fun z hz ↦
      ⟨blockCyl_subset_ball rfl (by norm_num) (by norm_num) hz, hEF ⟨Or.inl hz.1, hz.2⟩⟩
    have hball_top : μH[(1 : ℝ)] (Metric.ball x₀ (3 / 2) ∩ F) = ⊤ :=
      top_unique (hausdorffMeasure_blockCyl 0 ▸ measure_mono hA₀_sub)
    obtain ⟨G, hG, hGmeas⟩ := hFBP.2 x₀ hx₀F (3 / 2) (by norm_num)
    have hθ_ne : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hFBP.1).ne'
    have hG_top : μH[(1 : ℝ)] (Metric.ball x₀ (3 / 2) ∩ F ∩ G) = ⊤ := by
      rw [hball_top, ENNReal.mul_top hθ_ne, top_le_iff] at hGmeas; exact hGmeas
    rcases hG with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hB₀_nonempty : (F ∩ blockCyl 2).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have hsub_seg : Metric.ball x₀ (3 / 2) ∩ F ∩ pieceSet 0 2 m ⊆ seg ⟨0, m⟩ := by
          rintro ⟨u, t⟩ ⟨⟨_, huF⟩, rfl | hu2, ht⟩
          · exact ⟨rfl, ht⟩
          · exact False.elim (eq_empty_iff_forall_notMem.mp hne (u, t) ⟨huF, hu2, ht⟩)
        have hle1 := (measure_mono hsub_seg).trans_eq (hausdorffMeasure_seg ⟨0, m⟩)
        rw [hG_top] at hle1; exact ENNReal.one_ne_top (top_unique hle1)
      obtain ⟨⟨v, t⟩, hvF, hv2, _⟩ := hB₀_nonempty
      let x₁ : FourBlockIdx × ℝ := (⟨1, 0⟩, 0)
      have hx₁F : x₁ ∈ F := hEF ⟨Or.inr rfl, by norm_num⟩
      have hdist_two : (2 : ℝ) ≤ dist (v, t) x₁ := by
        rw [Prod.dist_eq]
        refine le_trans ?_ (le_max_left _ _)
        have hv2' : v.block = 2 := hv2
        have hvne : v ≠ ⟨1, 0⟩ := fun h ↦ by subst h; simp at hv2'
        change (2 : ℝ) ≤ fourBlockDist v ⟨1, 0⟩
        simp [fourBlockDist, hvne, hv2', isFarBlock]
      have hediam_ge : ENNReal.ofReal (3 / 2) < Metric.ediam F :=
        calc ENNReal.ofReal (3 / 2)
          _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
          _ ≤ ENNReal.ofReal (dist (v, t) x₁) := ENNReal.ofReal_le_ofReal hdist_two
          _ = edist (v, t) x₁ := (edist_dist _ _).symm
          _ ≤ Metric.ediam F := Metric.edist_le_ediam_of_mem hvF hx₁F
      have hup := hFADR.2.2.2.2 x₀ hx₀F (3 / 2) (by norm_num) hediam_ge
      rw [inter_comm, hball_top] at hup
      exact not_top_lt (hup.trans ENNReal.ofReal_lt_top)
    · have hsub_seg : Metric.ball x₀ (3 / 2) ∩ F ∩ pieceSet 1 3 m ⊆ seg ⟨1, m⟩ := by
        rintro ⟨u, t⟩ ⟨⟨hball, _⟩, rfl | hu3, ht⟩
        · exact ⟨rfl, ht⟩
        · exfalso
          have hu3' : u.block = 3 := hu3
          have hlt : dist u ⟨0, 0⟩ < 3 / 2 := (max_lt_iff.mp (Metric.mem_ball.mp hball)).1
          have hune : u ≠ ⟨0, 0⟩ := fun h ↦ by subst h; simp at hu3'
          have hd2 : dist u ⟨0, 0⟩ = 2 := by
            change fourBlockDist u ⟨0, 0⟩ = 2; simp [fourBlockDist, hune, hu3', isFarBlock]
          linarith
      have hle1 := (measure_mono hsub_seg).trans_eq (hausdorffMeasure_seg ⟨1, m⟩)
      rw [hG_top] at hle1; exact ENNReal.one_ne_top (top_unique hle1)

end CounterexampleLiteralADR

section FixedThetaDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Fixed-`θ` Big-Pieces operator: `bigPiecesTheta k θ ℱ` is the collection of `k`-Ahlfors–David
regular sets `E` (with unrestricted regularity constant) satisfying `HasBigPiecesWith k θ ℱ E`. -/
def bigPiecesTheta (k θ : ℝ) (ℱ : Set (Set X)) : Set (Set X) :=
  {E | IsADR k E ∧ HasBigPiecesWith k θ ℱ E}

/-- Explicit equational unfolding of `bigPiecesTheta`. -/
lemma bigPiecesTheta_def (k θ : ℝ) (ℱ : Set (Set X)) :
    bigPiecesTheta k θ ℱ = {E | IsADR k E ∧ HasBigPiecesWith k θ ℱ E} :=
  rfl

/-- Membership characterization for `bigPiecesTheta`. -/
@[simp, grind =]
lemma mem_bigPiecesTheta_iff {k θ : ℝ} {ℱ : Set (Set X)} {E : Set X} :
    E ∈ bigPiecesTheta k θ ℱ ↔ IsADR k E ∧ HasBigPiecesWith k θ ℱ E :=
  Iff.rfl

end FixedThetaDefs

section FiniteZeroADRHelpers

private lemma hausdorffMeasure_zero_of_finite {X : Type*} [MetricSpace X] [Finite X]
    [MeasurableSpace X] [BorelSpace X] (S : Set X) :
    μH[(0 : ℝ)] S = ENNReal.ofReal (S.ncard : ℝ) := by
  rw [TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_apply_finite S S.toFinite,
    Set.ncard_eq_toFinset_card S S.toFinite, ENNReal.ofReal_natCast]

private lemma isClosed_and_isADRWith_zero_of_finite {X : Type*} [MetricSpace X] [DiscreteTopology X]
    [Finite X] [MeasurableSpace X] [BorelSpace X] {C : ℝ} {E : Set X} (hE : 2 ≤ E.ncard)
    (hC : ((Set.univ : Set X).ncard : ℝ) < C) : IsClosed E ∧ IsADRWith 0 C E := by
  have h2u : (2 : ℝ) ≤ ((Set.univ : Set X).ncard : ℝ) := by
    exact_mod_cast hE.trans (Set.ncard_le_ncard (subset_univ E))
  have h1C : 1 < C := by linarith
  refine ⟨isClosed_discrete E, isADRWith_iff.mpr ⟨isClosed_discrete E,
    Set.one_lt_ncard_iff_nontrivial.mp (by omega), h1C, fun x hx r hr _ ↦ ?_, fun _ _ r _ ↦ ?_⟩⟩
  · calc ENNReal.ofReal (C⁻¹ * r ^ (0 : ℝ))
      _ < ENNReal.ofReal 1 := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (inv_lt_one_of_one_lt₀ h1C)
      _ = μH[(0 : ℝ)] ({x} : Set X) := by
        rw [hausdorffMeasure_zero_of_finite, Set.ncard_singleton, Nat.cast_one]
      _ ≤ μH[(0 : ℝ)] (E ∩ Metric.ball x r) :=
        measure_mono (singleton_subset_iff.mpr ⟨hx, Metric.mem_ball_self hr⟩)
  · calc μH[(0 : ℝ)] (E ∩ Metric.ball _ r)
      _ ≤ μH[(0 : ℝ)] (Set.univ : Set X) := measure_mono (subset_univ _)
      _ = ENNReal.ofReal ((Set.univ : Set X).ncard : ℝ) := hausdorffMeasure_zero_of_finite _
      _ < ENNReal.ofReal (C * r ^ (0 : ℝ)) := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h1C)).mpr hC

end FiniteZeroADRHelpers

section CounterexampleFixedTheta

private inductive TwoClique : Type
  | left : Fin 3 → TwoClique
  | right : Fin 7 → TwoClique
  deriving DecidableEq

private def cliqueSide : TwoClique → Bool
  | .left _ => false
  | .right _ => true

private def twoCliqueDist (u v : TwoClique) : ℝ :=
  if u = v then 0 else if cliqueSide u = cliqueSide v then 1 else 10

private lemma twoCliqueDist_nonneg (u v : TwoClique) : 0 ≤ twoCliqueDist u v := by
  dsimp only [twoCliqueDist]; split_ifs <;> norm_num

private lemma one_le_twoCliqueDist {u v : TwoClique} (hne : u ≠ v) :
    1 ≤ twoCliqueDist u v := by
  simp only [twoCliqueDist, hne, ↓reduceIte]; split_ifs <;> norm_num

private instance : MetricSpace TwoClique where
  dist := twoCliqueDist
  dist_self u := by simp [twoCliqueDist]
  dist_comm u v := by
    by_cases h : u = v
    · subst h; rfl
    · simp [twoCliqueDist, h, Ne.symm h, eq_comm]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw
      simpa [twoCliqueDist] using add_nonneg (twoCliqueDist_nonneg u v) (twoCliqueDist_nonneg v u)
    · by_cases huv : u = v
      · subst huv; simp [twoCliqueDist]
      · by_cases hvw : v = w
        · subst hvw; simp [twoCliqueDist]
        · by_cases hside : cliqueSide u = cliqueSide w
          · have h1 : twoCliqueDist u w = 1 := by simp [twoCliqueDist, huw, hside]
            linarith [one_le_twoCliqueDist huv, one_le_twoCliqueDist hvw]
          · have h10 : twoCliqueDist u w = 10 := by simp [twoCliqueDist, huw, hside]
            by_cases hsv : cliqueSide u = cliqueSide v
            · have hvw_side : cliqueSide v ≠ cliqueSide w := fun h ↦ hside (hsv.trans h)
              have hd : twoCliqueDist v w = 10 := by simp [twoCliqueDist, hvw, hvw_side]
              linarith [twoCliqueDist_nonneg u v]
            · have hd : twoCliqueDist u v = 10 := by simp [twoCliqueDist, huv, hsv]
              linarith [twoCliqueDist_nonneg v w]
  eq_of_dist_eq_zero {_ _} h0 := by by_contra hne; linarith [one_le_twoCliqueDist hne]

private lemma one_le_dist_twoClique {u v : TwoClique} (hne : u ≠ v) : 1 ≤ dist u v :=
  one_le_twoCliqueDist hne

private instance : DiscreteTopology TwoClique := by
  rw [discreteTopology_iff_isOpen_singleton]
  refine fun u ↦ Metric.isOpen_singleton_iff.mpr ⟨1 / 2, by norm_num, fun v hv ↦ ?_⟩
  by_contra hne; linarith [one_le_dist_twoClique hne]

private instance : Finite TwoClique :=
  Finite.of_equiv (Fin 3 ⊕ Fin 7) ⟨Sum.elim .left .right,
    fun | .left i => .inl i | .right j => .inr j,
    fun s ↦ by cases s <;> rfl, fun u ↦ by cases u <;> rfl⟩

private instance : MeasurableSpace TwoClique := borel TwoClique
private instance : BorelSpace TwoClique := ⟨rfl⟩

private def sideSet (b : Bool) : Set TwoClique := {u | cliqueSide u = b}
private abbrev leftClique : Set TwoClique := sideSet false
private abbrev rightClique : Set TwoClique := sideSet true

private lemma leftClique_ncard : leftClique.ncard = 3 := by
  have heq : leftClique = range TwoClique.left := by ext u; cases u <;> simp [sideSet, cliqueSide]
  rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ TwoClique.left.inj h)]; simp

private lemma rightClique_ncard : rightClique.ncard = 7 := by
  have heq : rightClique = range TwoClique.right := by ext u; cases u <;> simp [sideSet, cliqueSide]
  rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ TwoClique.right.inj h)]; simp

private lemma disjoint_leftClique_rightClique : Disjoint leftClique rightClique :=
  Set.disjoint_left.mpr fun z hl hr ↦ by
    simp only [sideSet, mem_ofPred_eq] at hl hr
    rw [hl] at hr; cases hr

private lemma univ_twoClique_ncard : (Set.univ : Set TwoClique).ncard = 10 := by
  have hunion : (Set.univ : Set TwoClique) = leftClique ∪ rightClique := by
    ext u; cases u <;> simp [sideSet, cliqueSide]
  rw [hunion, Set.ncard_union_eq disjoint_leftClique_rightClique, leftClique_ncard,
    rightClique_ncard]

private lemma isClosed_and_isADRWith_twoClique {E : Set TwoClique} (hE : 2 ≤ E.ncard) :
    IsClosed E ∧ IsADRWith 0 11 E :=
  isClosed_and_isADRWith_zero_of_finite hE (by rw [univ_twoClique_ncard]; norm_num)

private lemma ball_twoClique_of_le_one {x : TwoClique} {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    Metric.ball x R = {x} := by
  ext y; simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simpa using hR0⟩
  by_contra hne; linarith [one_le_dist_twoClique hne]

private lemma ball_twoClique_two {x : TwoClique} {b : Bool} (hx : x ∈ sideSet b) :
    Metric.ball x 2 = sideSet b := by
  ext y; rw [Metric.mem_ball]; change twoCliqueDist y x < 2 ↔ cliqueSide y = b; rw [← hx]
  by_cases hyx : y = x
  · simp [twoCliqueDist, hyx]
  · by_cases hs : cliqueSide y = cliqueSide x <;> simp [twoCliqueDist, hyx, hs]; norm_num

private lemma subset_ball_of_subset_sideSet {S : Set TwoClique} {b : Bool} (hS : S ⊆ sideSet b)
    {x : TwoClique} (hx : x ∈ S) {R : ℝ} (hR : 1 < R) : S ⊆ Metric.ball x R := fun y hy ↦ by
  rw [Metric.mem_ball]; change twoCliqueDist y x < R
  by_cases hyx : y = x
  · simp [twoCliqueDist, hyx]; linarith
  · simp [twoCliqueDist, hyx, (hS hy).trans (hS hx).symm]; linarith

private lemma mem_bigPiecesTheta_step {S : Set TwoClique} {𝒢 : Set (Set TwoClique)}
    {b : Bool} {k : ℕ} {θ : ℝ} (hS : S ⊆ sideSet b) (hcard : S.ncard = k + 1) (hk : 2 ≤ k)
    (hθ0 : 0 < θ) (hθ_le : θ * ((k : ℝ) + 1) ≤ k) (hsub_fam : ∀ G ⊆ S, G.ncard = k → G ∈ 𝒢) :
    S ∈ bigPiecesTheta 0 θ 𝒢 := by
  refine ⟨⟨11, (isClosed_and_isADRWith_twoClique (by omega)).2⟩, hθ0, fun x hx R hR ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ :=
    (Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < S.ncard)).exists_ne x
  let G : Set TwoClique := S \ {y}
  have hGcard : G.ncard = k := by rw [ncard_sdiff_singleton_of_mem hy, hcard]; omega
  have hxG : x ∈ G := ⟨hx, fun h ↦ hyx (mem_singleton_iff.mp h).symm⟩
  refine ⟨G, hsub_fam G sdiff_subset hGcard, ?_⟩
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [ball_twoClique_of_le_one hR hR1, singleton_inter_of_mem hx, singleton_inter_of_mem hxG,
      hausdorffMeasure_zero_of_finite, Set.ncard_singleton, Nat.cast_one, ENNReal.ofReal_one,
      mul_one]
    exact ENNReal.ofReal_le_one.mpr (by nlinarith)
  · rw [inter_eq_right.mpr (subset_ball_of_subset_sideSet hS hx hR1),
      inter_eq_right.mpr (sdiff_subset : G ⊆ S), hausdorffMeasure_zero_of_finite S,
      hausdorffMeasure_zero_of_finite G, ← ENNReal.ofReal_mul hθ0.le, hcard, hGcard]
    push_cast; exact ENNReal.ofReal_le_ofReal hθ_le

private lemma theta_le_one_of_mem_bigPiecesTheta {θ : ℝ} {𝒢 : Set (Set TwoClique)}
    {E : Set TwoClique} (h : E ∈ bigPiecesTheta 0 θ 𝒢) : θ ≤ 1 := by
  obtain ⟨⟨_, hADR⟩, hBP⟩ := h
  obtain ⟨x, hx⟩ := hADR.nonempty
  obtain ⟨G, _, hmeas⟩ := hBP.2 x hx 1 zero_lt_one
  rw [ball_twoClique_of_le_one zero_lt_one le_rfl, singleton_inter_of_mem hx,
    hausdorffMeasure_zero_of_finite, hausdorffMeasure_zero_of_finite, Set.ncard_singleton,
    Nat.cast_one, ENNReal.ofReal_one, mul_one] at hmeas
  have hle : (({x} ∩ G : Set TwoClique).ncard : ℝ) ≤ 1 := by
    exact_mod_cast (Set.ncard_inter_le_ncard_left {x} G).trans_eq (Set.ncard_singleton x)
  exact ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hmeas).trans hle

private lemma exists_side_piece_bound {θ : ℝ} {𝒢 : Set (Set TwoClique)} {E : Set TwoClique}
    {b : Bool} (hE : E ∈ bigPiecesTheta 0 θ 𝒢) (hne : (E ∩ sideSet b).Nonempty) :
    ∃ G ∈ 𝒢, θ * ((E ∩ sideSet b).ncard : ℝ) ≤ ((G ∩ sideSet b).ncard : ℝ) := by
  obtain ⟨x, hxE, hxb⟩ := hne
  obtain ⟨G, hG, hmeas⟩ := hE.2.2 x hxE 2 (by norm_num)
  rw [ball_twoClique_two hxb, inter_comm (sideSet b) E, hausdorffMeasure_zero_of_finite,
    hausdorffMeasure_zero_of_finite, ← ENNReal.ofReal_mul hE.2.1.le] at hmeas
  have h1 : θ * ((E ∩ sideSet b).ncard : ℝ) ≤ ((E ∩ sideSet b ∩ G).ncard : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hmeas
  have hsub : E ∩ sideSet b ∩ G ⊆ G ∩ sideSet b := fun _ ⟨⟨_, hzb⟩, hzG⟩ ↦ ⟨hzG, hzb⟩
  have h2 : ((E ∩ sideSet b ∩ G).ncard : ℝ) ≤ ((G ∩ sideSet b).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (G ∩ sideSet b).toFinite
  exact ⟨G, hG, h1.trans h2⟩

private lemma mem_bigPiecesTheta_self_of_le_one {θ : ℝ} {𝒢 : Set (Set TwoClique)}
    {E : Set TwoClique} (hE𝒢 : E ∈ 𝒢) (hADR : IsADR 0 E) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    E ∈ bigPiecesTheta 0 θ 𝒢 := by
  refine ⟨hADR, hθ0, fun x _ R _ ↦ ⟨E, hE𝒢, ?_⟩⟩
  rw [inter_assoc, inter_self]
  simpa using mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hθ1) bot_le

private def cliqueFamily : Set (Set TwoClique) :=
  {G | (G ⊆ leftClique ∧ G.ncard = 2) ∨ (G ⊆ rightClique ∧ (G.ncard = 2 ∨ G.ncard = 3))}

private lemma ncard_inter_leftClique_le_two_step {𝒢 : Set (Set TwoClique)}
    (h𝒢 : ∀ G ∈ 𝒢, (G ∩ leftClique).ncard ≤ 2) :
    ∀ H ∈ bigPiecesTheta 0 (3 / 4) 𝒢, (H ∩ leftClique).ncard ≤ 2 := by
  intro H hH
  by_contra hgt; push Not at hgt
  obtain ⟨G, hG, hbound⟩ := exists_side_piece_bound hH
    ((Set.ncard_pos (H ∩ leftClique).toFinite).mp (by omega))
  have hG2 : ((G ∩ leftClique).ncard : ℝ) ≤ 2 := by exact_mod_cast h𝒢 G hG
  have hH3 : (3 : ℝ) ≤ ((H ∩ leftClique).ncard : ℝ) := by exact_mod_cast hgt
  linarith

/-- There exists a finite metric Borel space `X` and a family `ℱ` of closed `0`-Ahlfors–David
regular sets (with constant `11`) such that for all `θ₁' > 0` and `θ₂' > 0`, the two-fold
fixed-parameter class `bigPiecesTheta 0 θ₁' (bigPiecesTheta 0 θ₂' ℱ)` differs from the three-fold
class `bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) ℱ))`. -/
theorem exists_counterexample_fixed_theta_bigPieces_eq :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (ℱ : Set (Set X)),
      (∀ G ∈ ℱ, IsClosed G ∧ IsADRWith 0 11 G) ∧
      ∀ θ₁' θ₂' : ℝ, 0 < θ₁' → 0 < θ₂' →
        bigPiecesTheta 0 θ₁' (bigPiecesTheta 0 θ₂' ℱ) ≠
          bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) ℱ)) := by
  refine ⟨TwoClique, inferInstance, inferInstance, inferInstance, cliqueFamily, ?_, ?_⟩
  · rintro G ((⟨_, hcard⟩) | ⟨_, hcard | hcard⟩) <;>
      exact isClosed_and_isADRWith_twoClique (by omega)
  · intro θ₁' θ₂' hθ₁' hθ₂' hEq
    have hR4 : ∀ S ⊆ rightClique, S.ncard = 4 → S ∈ bigPiecesTheta 0 (3 / 4) cliqueFamily :=
      fun S hS hcard ↦ mem_bigPiecesTheta_step hS hcard (by omega) (by norm_num) (by norm_num)
        fun G hGS hG3 ↦ Or.inr ⟨hGS.trans hS, Or.inr hG3⟩
    have hR5 : ∀ S ⊆ rightClique, S.ncard = 5 →
        S ∈ bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) cliqueFamily) :=
      fun S hS hcard ↦ mem_bigPiecesTheta_step hS hcard (by omega) (by norm_num) (by norm_num)
        fun G hGS hG4 ↦ hR4 G (hGS.trans hS) hG4
    let S6 : Set TwoClique := rightClique \ {TwoClique.right 6}
    have hS6_card : S6.ncard = 6 := by
      rw [ncard_sdiff_singleton_of_mem (rfl : TwoClique.right 6 ∈ rightClique), rightClique_ncard]
    have hS6_RHS : S6 ∈
        bigPiecesTheta 0 (3 / 4)
          (bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) cliqueFamily)) :=
      mem_bigPiecesTheta_step sdiff_subset hS6_card (by omega) (by norm_num) (by norm_num)
        fun G hGS hG5 ↦ hR5 G (hGS.trans sdiff_subset) hG5
    have hS6_LHS : S6 ∈ bigPiecesTheta 0 θ₁' (bigPiecesTheta 0 θ₂' cliqueFamily) :=
      hEq.symm ▸ hS6_RHS
    have hθ₁'_le : θ₁' ≤ 1 := theta_le_one_of_mem_bigPiecesTheta hS6_LHS
    have hS6_inter : S6 ∩ rightClique = S6 := inter_eq_left.mpr sdiff_subset
    have hS6_ne : (S6 ∩ rightClique).Nonempty := ⟨TwoClique.right 0, ⟨rfl, by decide⟩, rfl⟩
    obtain ⟨H, hH_mem, hH_bound⟩ := exists_side_piece_bound hS6_LHS hS6_ne
    rw [hS6_inter, hS6_card, Nat.cast_ofNat] at hH_bound
    have hθ₂'_le : θ₂' ≤ 1 := theta_le_one_of_mem_bigPiecesTheta hH_mem
    let m : ℕ := (H ∩ rightClique).ncard
    have hm_pos : 0 < m := Nat.cast_pos.mp (by linarith : (0 : ℝ) < m)
    obtain ⟨G, hG_mem, hG_bound⟩ :=
      exists_side_piece_bound hH_mem ((Set.ncard_pos (H ∩ rightClique).toFinite).mp hm_pos)
    have hGR_le_3 : (G ∩ rightClique).ncard ≤ 3 := by
      rcases hG_mem with ⟨hGL, _⟩ | ⟨_, hGcard⟩
      · simp [(disjoint_leftClique_rightClique.mono_left hGL).inter_eq]
      · have hle := Set.ncard_inter_le_ncard_left G rightClique; omega
    have hm_le_3 : θ₂' * (m : ℝ) ≤ 3 := hG_bound.trans (by exact_mod_cast hGR_le_3)
    have hbase_left : ∀ G₀ ∈ cliqueFamily, (G₀ ∩ leftClique).ncard ≤ 2 := by
      rintro G₀ (⟨_, hG2⟩ | ⟨hGR, _⟩)
      · exact (Set.ncard_inter_le_ncard_left G₀ leftClique).trans hG2.le
      · simp [(disjoint_leftClique_rightClique.symm.mono_left hGR).inter_eq]
    have hL_not_LHS : leftClique ∉ bigPiecesTheta 0 θ₁' (bigPiecesTheta 0 θ₂' cliqueFamily) := by
      intro hmem
      have hle2 := ncard_inter_leftClique_le_two_step
        (ncard_inter_leftClique_le_two_step (ncard_inter_leftClique_le_two_step hbase_left))
        leftClique (hEq ▸ hmem)
      rw [inter_self, leftClique_ncard] at hle2; omega
    have hθ₂'_gt : 2 / 3 < θ₂' := by
      by_contra hle; push Not at hle
      have hL1 : leftClique ∈ bigPiecesTheta 0 θ₂' cliqueFamily :=
        mem_bigPiecesTheta_step Subset.rfl leftClique_ncard le_rfl hθ₂' (by norm_num; linarith)
          fun G₀ hG₀L hG₀2 ↦ Or.inl ⟨hG₀L, hG₀2⟩
      exact hL_not_LHS (mem_bigPiecesTheta_self_of_le_one hL1
        ⟨11, (isClosed_and_isADRWith_twoClique (by rw [leftClique_ncard]; omega)).2⟩ hθ₁' hθ₁'_le)
    have hθ₁'_gt : 2 / 3 < θ₁' := by
      by_contra hle; push Not at hle
      exact hL_not_LHS (mem_bigPiecesTheta_step Subset.rfl leftClique_ncard le_rfl hθ₁'
        (by norm_num; linarith) fun G₀ hG₀L hG₀2 ↦
          mem_bigPiecesTheta_self_of_le_one (Or.inl ⟨hG₀L, hG₀2⟩)
            ⟨11, (isClosed_and_isADRWith_twoClique (by omega)).2⟩ hθ₂' hθ₂'_le)
    have hm_lt_5 : (m : ℝ) < 5 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      nlinarith
    have hm_le_4 : (m : ℝ) ≤ 4 := by
      have : m < 5 := by exact_mod_cast hm_lt_5
      exact_mod_cast Nat.le_of_lt_succ this
    linarith

end CounterexampleFixedTheta

section CounterexampleExtensionBP

private inductive ExtCexPt (M : ℕ) : Type
  | g : Fin M → ExtCexPt M
  | s : Fin M → ExtCexPt M
  deriving DecidableEq

private def extCexDist {M : ℕ} (u v : ExtCexPt M) : ℝ :=
  if u = v then 0 else match u, v with | .g _, .g _ => 8 | _, _ => 4

private lemma extCexDist_nonneg {M : ℕ} (u v : ExtCexPt M) : 0 ≤ extCexDist u v := by
  by_cases h : u = v
  · simp [extCexDist, h]
  · cases u <;> cases v <;> simp [extCexDist, h]

private lemma four_le_extCexDist {M : ℕ} {u v : ExtCexPt M} (hne : u ≠ v) :
    4 ≤ extCexDist u v := by
  cases u <;> cases v <;> simp [extCexDist, hne]; norm_num

private lemma extCexDist_le_eight {M : ℕ} (u v : ExtCexPt M) : extCexDist u v ≤ 8 := by
  by_cases h : u = v
  · simp [extCexDist, h]
  · cases u <;> cases v <;> simp [extCexDist, h] <;> norm_num

private instance (M : ℕ) : MetricSpace (ExtCexPt M) where
  dist := extCexDist
  dist_self u := by simp [extCexDist]
  dist_comm u v := by
    by_cases h : u = v
    · subst h; rfl
    · cases u <;> cases v <;> simp [extCexDist, h, Ne.symm h]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw
      simpa [extCexDist] using add_nonneg (extCexDist_nonneg u v) (extCexDist_nonneg v u)
    · by_cases huv : u = v
      · subst huv; simp [extCexDist]
      · by_cases hvw : v = w
        · subst hvw; simp [extCexDist]
        · linarith [extCexDist_le_eight u w, four_le_extCexDist huv, four_le_extCexDist hvw]
  eq_of_dist_eq_zero {_ _} h0 := by by_contra hne; linarith [four_le_extCexDist hne]

private lemma four_le_dist_extCexPt {M : ℕ} {u v : ExtCexPt M} (hne : u ≠ v) : 4 ≤ dist u v :=
  four_le_extCexDist hne

private instance (M : ℕ) : DiscreteTopology (ExtCexPt M) := by
  rw [discreteTopology_iff_isOpen_singleton]
  refine fun u ↦ Metric.isOpen_singleton_iff.mpr ⟨1, one_pos, fun v hv ↦ ?_⟩
  by_contra hne; linarith [four_le_dist_extCexPt hne]

private instance (M : ℕ) : Finite (ExtCexPt M) :=
  Finite.of_equiv (Fin M ⊕ Fin M) ⟨Sum.elim .g .s, fun | .g i => .inl i | .s j => .inr j,
    fun x ↦ by cases x <;> rfl, fun u ↦ by cases u <;> rfl⟩

private instance (M : ℕ) : MeasurableSpace (ExtCexPt M) := borel (ExtCexPt M)
private instance (M : ℕ) : BorelSpace (ExtCexPt M) := ⟨rfl⟩

private def extG (M : ℕ) : Set (ExtCexPt M) := range ExtCexPt.g
private def extS (M : ℕ) : Set (ExtCexPt M) := range ExtCexPt.s
private def extPiece {M : ℕ} (i : Fin M) : Set (ExtCexPt M) := {.g i} ∪ extS M
private def extFamily (M : ℕ) : Set (Set (ExtCexPt M)) := range extPiece

private lemma extG_ncard (M : ℕ) : (extG M).ncard = M := by
  rw [extG, Set.ncard_range_of_injective (fun _ _ h ↦ ExtCexPt.g.inj h)]; simp

private lemma extS_ncard (M : ℕ) : (extS M).ncard = M := by
  rw [extS, Set.ncard_range_of_injective (fun _ _ h ↦ ExtCexPt.s.inj h)]; simp

private lemma disjoint_extG_extS (M : ℕ) : Disjoint (extG M) (extS M) :=
  Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by cases hi.trans hj.symm

private lemma univ_extCexPt_ncard (M : ℕ) : (Set.univ : Set (ExtCexPt M)).ncard = 2 * M := by
  have hunion : (Set.univ : Set (ExtCexPt M)) = extG M ∪ extS M := by
    ext u; cases u <;> simp [extG, extS]
  rw [hunion, Set.ncard_union_eq (disjoint_extG_extS M), extG_ncard, extS_ncard, two_mul]

private lemma extPiece_ncard {M : ℕ} (i : Fin M) : (extPiece i).ncard = M + 1 := by
  have hdisj : Disjoint ({ExtCexPt.g i} : Set (ExtCexPt M)) (extS M) :=
    (disjoint_extG_extS M).mono_left (singleton_subset_iff.mpr (mem_range_self i))
  rw [extPiece, Set.ncard_union_eq hdisj, Set.ncard_singleton, extS_ncard, add_comm]

private lemma isClosed_and_isADRWith_extCexPt {M : ℕ} {A : Set (ExtCexPt M)} (hA : 2 ≤ A.ncard) :
    IsClosed A ∧ IsADRWith 0 (2 * (M : ℝ) + 1) A :=
  isClosed_and_isADRWith_zero_of_finite hA (by rw [univ_extCexPt_ncard]; push_cast; linarith)

private lemma ball_g_subset_extPiece {M : ℕ} (i : Fin M) {R : ℝ} (hR : R ≤ 8) :
    Metric.ball (ExtCexPt.g i) R ⊆ extPiece i := fun y hy ↦ by
  cases y with
  | g k =>
    refine Or.inl (mem_singleton_iff.mpr (by_contra fun hne ↦ ?_))
    have hd : dist (ExtCexPt.g k) (ExtCexPt.g i) = 8 := by
      change extCexDist (ExtCexPt.g k) (ExtCexPt.g i) = 8; simp [extCexDist, hne]
    linarith [Metric.mem_ball.mp hy]
  | s k => exact Or.inr (mem_range_self k)

private lemma ball_s_subset_extPiece {M : ℕ} (j : Fin M) {R : ℝ} (hR : R ≤ 4) :
    Metric.ball (ExtCexPt.s j) R ⊆ extPiece j := fun y hy ↦ by
  have hyj : y = ExtCexPt.s j := by
    by_contra hne; linarith [four_le_dist_extCexPt hne, Metric.mem_ball.mp hy]
  exact hyj ▸ Or.inr (mem_range_self j)

private lemma ball_extCexPt_eq_univ_of_eight_lt {M : ℕ} (x : ExtCexPt M) {R : ℝ} (hR : 8 < R) :
    Metric.ball x R = Set.univ :=
  eq_univ_of_forall fun y ↦ Metric.mem_ball.mpr ((extCexDist_le_eight y x).trans_lt hR)

private lemma ball_s_eq_univ_of_four_lt {M : ℕ} (j : Fin M) {R : ℝ} (hR : 4 < R) :
    Metric.ball (ExtCexPt.s j) R = Set.univ := by
  refine eq_univ_of_forall fun y ↦ Metric.mem_ball.mpr (lt_of_le_of_lt ?_ hR)
  change extCexDist y (ExtCexPt.s j) ≤ 4
  by_cases h : y = ExtCexPt.s j <;> cases y <;> simp [extCexDist, h]

private lemma hasBigPiecesWith_univ_extFamily (M : ℕ) :
    HasBigPiecesWith 0 (1 / 2) (extFamily M) (Set.univ : Set (ExtCexPt M)) := by
  have h_univ (i : Fin M) : ENNReal.ofReal (1 / 2) *
      μH[(0 : ℝ)] (Set.univ : Set (ExtCexPt M)) ≤ μH[(0 : ℝ)] (extPiece i) := by
    rw [hausdorffMeasure_zero_of_finite, hausdorffMeasure_zero_of_finite, univ_extCexPt_ncard,
      extPiece_ncard, ← ENNReal.ofReal_mul (by norm_num)]
    push_cast; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h_sub {A B : Set (ExtCexPt M)} (hAB : A ⊆ B) :
      ENNReal.ofReal (1 / 2) * μH[(0 : ℝ)] A ≤ μH[(0 : ℝ)] (A ∩ B) := by
    rw [inter_eq_left.mpr hAB]
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hle bot_le
  refine hasBigPiecesWith_iff.mpr ⟨by norm_num, fun x _ R _ ↦ ?_⟩
  cases x with
  | g i =>
    refine ⟨extPiece i, ⟨i, rfl⟩, ?_⟩
    rcases le_or_gt R 8 with hR | hR
    · simpa only [inter_univ] using h_sub (ball_g_subset_extPiece i hR)
    · simpa [ball_extCexPt_eq_univ_of_eight_lt _ hR] using h_univ i
  | s j =>
    refine ⟨extPiece j, ⟨j, rfl⟩, ?_⟩
    rcases le_or_gt R 4 with hR | hR
    · simpa only [inter_univ] using h_sub (ball_s_subset_extPiece j hR)
    · simpa [ball_s_eq_univ_of_four_lt j hR] using h_univ j

private lemma isBounded_extG (M : ℕ) : Bornology.IsBounded (extG M) :=
  Metric.isBounded_iff.mpr ⟨8, fun u _ v _ ↦ extCexDist_le_eight u v⟩

private lemma diam_extG {M : ℕ} (hM : 2 ≤ M) : Metric.diam (extG M) = 8 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by norm_num) fun u _ v _ ↦ extCexDist_le_eight u v) ?_
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hne : (ExtCexPt.g i₀ : ExtCexPt M) ≠ ExtCexPt.g i₁ := fun h ↦
    absurd (congrArg Fin.val (ExtCexPt.g.inj h)) (by norm_num [i₀, i₁])
  have hd : dist (ExtCexPt.g i₀) (ExtCexPt.g i₁) = 8 := by
    change extCexDist (ExtCexPt.g i₀) (ExtCexPt.g i₁) = 8; simp [extCexDist, hne]
  exact hd ▸ Metric.dist_le_diam_of_mem (isBounded_extG M) ⟨i₀, rfl⟩ ⟨i₁, rfl⟩

private lemma four_le_infDist_s_extG {M : ℕ} (hM : 2 ≤ M) (j : Fin M) :
    4 ≤ Metric.infDist (ExtCexPt.s j) (extG M) :=
  (Metric.le_infDist ⟨ExtCexPt.g ⟨0, by omega⟩, mem_range_self _⟩).mpr fun _ ⟨_, hk⟩ ↦ by
    subst hk; exact four_le_dist_extCexPt (by simp)

private lemma extG_inter_extPiece {M : ℕ} (i : Fin M) :
    extG M ∩ extPiece i = {ExtCexPt.g i} := by
  ext u; simp only [extPiece, mem_inter_iff, mem_union, mem_singleton_iff]
  exact ⟨fun ⟨huG, h⟩ ↦ h.resolve_right (Set.disjoint_left.mp (disjoint_extG_extS M) huG),
    fun h ↦ by subst h; exact ⟨mem_range_self i, Or.inl rfl⟩⟩

/-- For every candidate positive constant `θ' > 0`, there exist a finite metric Borel space `X`,
a regularity constant `C_E > 1`, a `0`-Ahlfors–David regular set `E ⊆ X` with constant `C_E`,
a family `ℱ` of closed `0`-Ahlfors–David regular sets in `X`, and a bounded nontrivial subset
`G ⊆ E` such that `HasBigPiecesWith 0 (1 / 2) ℱ E` holds, yet no subset `Gt ⊆ E` satisfying
`G ⊆ Gt` and `∀ x ∈ Gt, Metric.infDist x G < 3 * Metric.diam G / 10` satisfies
`HasBigPiecesWith 0 θ' ℱ Gt`. -/
theorem exists_counterexample_extension_bp_indep_of_adrConst :
    ∀ θ' : ℝ, 0 < θ' →
      ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
        (C_E : ℝ) (ℱ : Set (Set X)) (E G : Set X),
        (∀ H ∈ ℱ, IsClosed H ∧ IsADR 0 H) ∧
        IsADRWith 0 C_E E ∧
        G ⊆ E ∧ G.Nontrivial ∧ Bornology.IsBounded G ∧
        HasBigPiecesWith 0 (1 / 2) ℱ E ∧
        ¬ ∃ Gt : Set X, G ⊆ Gt ∧ Gt ⊆ E ∧
          (∀ x ∈ Gt, Metric.infDist x G < 3 * Metric.diam G / 10) ∧
          HasBigPiecesWith 0 θ' ℱ Gt := by
  intro θ' hθ'
  let M : ℕ := max 2 (Nat.ceil θ'⁻¹ + 1)
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hθ'M : 1 < θ' * (M : ℝ) := by
    have hlt_inv : θ'⁻¹ < (M : ℝ) := by
      have hleM : ((Nat.ceil θ'⁻¹ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil θ'⁻¹ + 1)
      push_cast at hleM; linarith [Nat.le_ceil θ'⁻¹]
    exact (mul_inv_cancel₀ hθ'.ne').symm.trans_lt (mul_lt_mul_of_pos_left hlt_inv hθ')
  refine ⟨ExtCexPt M, inferInstance, inferInstance, inferInstance, 2 * (M : ℝ) + 1, extFamily M,
    Set.univ, extG M, ?_, ?_, subset_univ _, ?_, isBounded_extG M,
    hasBigPiecesWith_univ_extFamily M, ?_⟩
  · rintro H ⟨i, rfl⟩
    have h := isClosed_and_isADRWith_extCexPt
      (by rw [extPiece_ncard]; omega : 2 ≤ (extPiece i).ncard)
    exact ⟨h.1, h.2.isADR⟩
  · exact (isClosed_and_isADRWith_extCexPt
      (by rw [univ_extCexPt_ncard]; omega : 2 ≤ (Set.univ : Set (ExtCexPt M)).ncard)).2
  · exact Set.one_lt_ncard_iff_nontrivial.mp (by rw [extG_ncard]; omega)
  · rintro ⟨Gt, hGGt, _, hdist, hBP⟩
    have hGt_eq : Gt = extG M := by
      refine Subset.antisymm (fun u hu ↦ ?_) hGGt
      cases u with
      | g i => exact mem_range_self i
      | s j =>
        have hlt := hdist (ExtCexPt.s j) hu
        rw [diam_extG hM2] at hlt
        linarith [four_le_infDist_s_extG hM2 j]
    rw [hGt_eq, hasBigPiecesWith_iff] at hBP
    let x₀ : ExtCexPt M := ExtCexPt.g ⟨0, by omega⟩
    obtain ⟨H, ⟨i, rfl⟩, hmeas⟩ := hBP.2 x₀ (mem_range_self _) 9 (by norm_num)
    rw [ball_extCexPt_eq_univ_of_eight_lt x₀ (by norm_num), univ_inter, extG_inter_extPiece i,
      hausdorffMeasure_zero_of_finite, hausdorffMeasure_zero_of_finite, extG_ncard,
      Set.ncard_singleton, Nat.cast_one, ← ENNReal.ofReal_mul hBP.1.le] at hmeas
    linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmeas]

end CounterexampleExtensionBP

end Papers.arxiv_2108_01581
