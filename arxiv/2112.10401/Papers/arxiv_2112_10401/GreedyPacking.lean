module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10401.Defs

/-!
# Pigeonhole Packing-Covering Bound, Greedy Packing, and Relaxed Greedy Packing

This module formalizes the pigeonhole bound comparing $(n+1)$-point separation radii with
$n$-point fill distances (Lemma 2.2), the exact greedy packing (coffee-house) algorithm
(Algorithm 1, Lemma 3.1, Theorem 3.2), and the relaxed greedy packing family
(Algorithm 2, Theorem 3.6) in general metric and pseudo-metric spaces.

## Main declarations

* **Pigeonhole packing-covering inequality**:
  `Papers.arxiv_2112_10401.separationRadius_le_fillDistance_of_isPointDesign`,
  `Papers.arxiv_2112_10401.separationRadius_le_optimalFillDistance`,
  `Papers.arxiv_2112_10401.optimalSeparationRadius_le_fillDistance`.
* **Greedy packing**:
  `Papers.arxiv_2112_10401.IsGreedyPackingUpTo`,
  `Papers.arxiv_2112_10401.IsGreedyPackingSeq`,
  `Papers.arxiv_2112_10401.exists_isGreedyPackingSeq`,
  `Papers.arxiv_2112_10401.separationRadius_greedyPackingUpTo`,
  `Papers.arxiv_2112_10401.separationRadius_greedyPackingSeq`,
  `Papers.arxiv_2112_10401.greedyPackingUpTo_bounds`,
  `Papers.arxiv_2112_10401.greedyPackingSeq_bounds`,
  `Papers.arxiv_2112_10401.fillDistance_greedyPackingSeq_le`,
  `Papers.arxiv_2112_10401.separationRadius_greedyPackingSeq_ge`,
  `Papers.arxiv_2112_10401.meshRatio_greedyPackingSeq_le_two`,
  `Papers.arxiv_2112_10401.uniformityConstant_greedyPackingSeq_le_two`,
  `Papers.arxiv_2112_10401.isQuasiUniform_of_isGreedyPackingSeq`.
* **Relaxed greedy packing and unit-interval witness**:
  `Papers.arxiv_2112_10401.IsRelaxedGreedyUpTo`,
  `Papers.arxiv_2112_10401.IsRelaxedGreedySeq`,
  `Papers.arxiv_2112_10401.infDist_ge_of_mem_closedBall_argmax`,
  `Papers.arxiv_2112_10401.separationRadius_relaxedGreedyUpTo_ge`,
  `Papers.arxiv_2112_10401.relaxedGreedyUpTo_bounds`,
  `Papers.arxiv_2112_10401.relaxedGreedySeq_bounds`,
  `Papers.arxiv_2112_10401.fillDistance_relaxedGreedySeq_le`,
  `Papers.arxiv_2112_10401.separationRadius_relaxedGreedySeq_ge`,
  `Papers.arxiv_2112_10401.meshRatio_relaxedGreedySeq_le`,
  `Papers.arxiv_2112_10401.uniformityConstant_relaxedGreedySeq_le`,
  `Papers.arxiv_2112_10401.isQuasiUniform_of_isRelaxedGreedySeq`,
  `Papers.arxiv_2112_10401.exists_greedyPackingSeq_unitInterval`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 2, Lemma 2.2 (`\label{L:PR-CR-n-n+1}`, `mcom_PZ_hal.tex:253–258`):
  `separationRadius_le_fillDistance_of_isPointDesign`,
  `separationRadius_le_optimalFillDistance`, `optimalSeparationRadius_le_fillDistance`.
* Section 3.1, Algorithm 1 (`\label{algo:greedy-packing}`), Lemma 3.1 (`\label{th:2a}`), and
  Theorem 3.2 (`\label{th:2}`, `mcom_PZ_hal.tex:304–356`): `IsGreedyPackingUpTo`,
  `IsGreedyPackingSeq`, `separationRadius_greedyPackingUpTo`, `separationRadius_greedyPackingSeq`,
  `greedyPackingUpTo_bounds`, `greedyPackingSeq_bounds`,
  `uniformityConstant_greedyPackingSeq_le_two`.
* Section 3.2, Algorithm 2 (`\label{algo:relaxed-greedy-packing}`) and Theorem 3.6
  (`\label{th:3}`, `mcom_PZ_hal.tex:427–474`): `IsRelaxedGreedyUpTo`, `IsRelaxedGreedySeq`,
  `infDist_ge_of_mem_closedBall_argmax`, `separationRadius_relaxedGreedyUpTo_ge`,
  `relaxedGreedyUpTo_bounds`, `relaxedGreedySeq_bounds`, `uniformityConstant_relaxedGreedySeq_le`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Metric

section Helpers

variable {E : Type*}

private lemma isPointDesign_designPrefix_of_injOn {N : ℕ} {S : Set E} {x : ℕ → E}
    (hx0 : x 0 ∈ S) (hstep : ∀ m, m + 1 < N → x (m + 1) ∈ S) (hinj : Set.InjOn x (Set.Iio N))
    {n : ℕ} (hn : n ≤ N) : IsPointDesign n S (designPrefix x n) := by
  refine isPointDesign_iff.mpr ⟨?_, finite_designPrefix x n,
    ncard_designPrefix_of_injOn (hinj.mono (Set.Iio_subset_Iio hn))⟩
  rw [designPrefix_def]; rintro _ ⟨_ | m, hk, rfl⟩
  · exact hx0
  · exact hstep m (lt_of_lt_of_le hk hn)

private lemma bddBelow_offDiagDist_gp [PseudoMetricSpace E] (X : Set E) :
    BddBelow ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩

end Helpers

/-! ### 1. Pigeonhole packing-covering inequality -/

section PigeonholeBound

variable {E : Type*} [PseudoMetricSpace E]

/-- On a bounded domain $S$, the separation radius of any $(n+1)$-point design $Y \subseteq S$ is
at most the fill distance of any $n$-point design $X \subseteq S$ ($n \ge 1$). -/
theorem separationRadius_le_fillDistance_of_isPointDesign {S X Y : Set E}
    (hS : Bornology.IsBounded S) {n : ℕ} (hn : 1 ≤ n) (hX : IsPointDesign n S X)
    (hY : IsPointDesign (n + 1) S Y) :
    Metric.separationRadius Y ≤ Metric.fillDistance X S := by
  classical
  have hX_ne : X.Nonempty := hX.nonempty hn
  have hnear : ∀ y : Y, ∃ x : X, dist y.1 x.1 = Metric.infDist y.1 X := fun y ↦ by
    obtain ⟨x, hx, heq⟩ := hX.finite.isCompact.exists_infDist_eq_dist hX_ne y.1
    exact ⟨⟨x, hx⟩, heq.symm⟩
  let g : Y → X := fun y ↦ (hnear y).choose
  let _ := hX.finite.fintype
  let _ := hY.finite.fintype
  have hcardX : Fintype.card X = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hX.ncard_eq]
  have hcardY : Fintype.card Y = n + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hY.ncard_eq]
  obtain ⟨y₁, y₂, hne, hgy⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by omega)
  have hd₁ : dist y₁.1 (g y₁).1 ≤ Metric.fillDistance X S := by
    rw [(hnear y₁).choose_spec]; exact le_fillDistance_of_mem hS (hY.subset y₁.2)
  have hd₂ : dist y₂.1 (g y₁).1 ≤ Metric.fillDistance X S := by
    rw [hgy, (hnear y₂).choose_spec]; exact le_fillDistance_of_mem hS (hY.subset y₂.2)
  have h2q : 2 * Metric.separationRadius Y ≤ dist y₁.1 y₂.1 := by
    rw [separationRadius_def, ← mul_assoc]; norm_num
    exact csInf_le (bddBelow_offDiagDist_gp Y) ⟨(y₁, y₂), hne, rfl⟩
  linarith [dist_triangle y₁.1 (g y₁).1 y₂.1, dist_comm (g y₁).1 y₂.1]

/-- On a bounded domain $S$, the separation radius of any $(n+1)$-point design $Y \subseteq S$ is
at most the optimal $n$-point fill distance ($n \ge 1$). -/
theorem separationRadius_le_optimalFillDistance {S Y : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} (hn : 1 ≤ n) (hY : IsPointDesign (n + 1) S Y) :
    Metric.separationRadius Y ≤ optimalFillDistance n S := by
  have hcard : (n : ENat) ≤ S.encard :=
    (Nat.cast_le.mpr (Nat.le_succ n)).trans (exists_isPointDesign_iff.mp ⟨Y, hY⟩)
  exact le_optimalFillDistance hcard fun _ hX ↦
    separationRadius_le_fillDistance_of_isPointDesign hS hn hX hY

/-- On a bounded domain $S$, the optimal $(n+1)$-point separation radius is at most the fill
distance of any $n$-point design $X \subseteq S$ ($n \ge 1$). -/
theorem optimalSeparationRadius_le_fillDistance {S X : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} (hn : 1 ≤ n) (hX : IsPointDesign n S X) :
    optimalSeparationRadius (n + 1) S ≤ Metric.fillDistance X S :=
  optimalSeparationRadius_le (fillDistance_nonneg X S) fun _ hY ↦
    separationRadius_le_fillDistance_of_isPointDesign hS hn hX hY

private lemma fillDistance_le_two_div_mul_optimalFillDistance {S X : Set E}
    (hS : Bornology.IsBounded S) {n : ℕ} (hn : 2 ≤ n) (hX : IsPointDesign n S X)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hq : (a / 2) * Metric.fillDistance X S ≤ Metric.separationRadius X) :
    Metric.fillDistance X S ≤ (2 / a) * optimalFillDistance n S := by
  have hopt_nn : 0 ≤ (2 / a) * optimalFillDistance n S :=
    mul_nonneg (by positivity) (optimalFillDistance_nonneg n S)
  rcases (fillDistance_nonneg X S).eq_or_lt with hh0 | hh_pos
  · linarith
  · set h := Metric.fillDistance X S
    by_contra! hgt
    set ε := min ((h - (2 / a) * optimalFillDistance n S) / 2) (h / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_pos' : 0 < h - ε := by
      linarith [min_le_right ((h - (2 / a) * optimalFillDistance n S) / 2) (h / 2)]
    have hS_ne : S.Nonempty := (hX.nonempty (by omega)).mono hX.subset
    have hnot_le : ¬ Metric.fillDistance X S ≤ h - ε := not_le.mpr (by linarith)
    rw [fillDistance_le_iff hS_ne hS] at hnot_le; push Not at hnot_le
    obtain ⟨z, hzS, hz_dist⟩ := hnot_le
    have hzX : z ∉ X := fun hm ↦ by rw [Metric.infDist_zero_of_mem hm] at hz_dist; linarith
    have hY : IsPointDesign (n + 1) S (insert z X) :=
      isPointDesign_iff.mpr ⟨Set.insert_subset hzS hX.subset, hX.finite.insert z,
        by rw [Set.ncard_insert_of_notMem hzX hX.finite, hX.ncard_eq]⟩
    have hqY : (a / 2) * (h - ε) ≤ Metric.separationRadius (insert z X) := by
      rw [separationRadius_insert_of_nontrivial (hX.nontrivial hn) hzX]
      refine le_min ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hq) ?_
      calc (a / 2) * (h - ε)
          ≤ (1 / 2 : ℝ) * (h - ε) := mul_le_mul_of_nonneg_right (by linarith) hε_pos'.le
        _ ≤ (1 / 2 : ℝ) * Metric.infDist z X := mul_le_mul_of_nonneg_left hz_dist.le (by norm_num)
    have hle_opt : (a / 2) * (h - ε) ≤ optimalFillDistance n S :=
      hqY.trans (separationRadius_le_optimalFillDistance hS (by omega) hY)
    have hbound : h - ε ≤ (2 / a) * optimalFillDistance n S := by
      calc h - ε = (2 / a) * ((a / 2) * (h - ε)) := by field_simp
        _ ≤ (2 / a) * optimalFillDistance n S := mul_le_mul_of_nonneg_left hle_opt (by positivity)
    linarith [min_le_left ((h - (2 / a) * optimalFillDistance n S) / 2) (h / 2)]

end PigeonholeBound

/-! ### 2. Greedy packing -/

section GreedyPackingDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- A sequence $x : \mathbb{N} \to E$ satisfies greedy packing in $S$ up to length $N$ if
$x_0 \in S$ and for every $n$ with $n + 1 < N$, $x_{n+1} \in S$ maximizes the distance to the
current design `designPrefix x (n + 1)` over $S$. -/
def IsGreedyPackingUpTo (N : ℕ) (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n, n + 1 < N →
    x (n + 1) ∈ S ∧ IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1))

theorem isGreedyPackingUpTo_def (N : ℕ) (S : Set E) (x : ℕ → E) :
    IsGreedyPackingUpTo N S x =
      (x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1))) := by rfl

@[simp, grind =]
theorem isGreedyPackingUpTo_iff {N : ℕ} {S : Set E} {x : ℕ → E} :
    IsGreedyPackingUpTo N S x ↔
      x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1)) := by rfl

/-- An infinite sequence $x : \mathbb{N} \to E$ is a greedy packing sequence in $S$ if $x_0 \in S$
and at every step $n \ge 0$, $x_{n+1} \in S$ maximizes `Metric.infDist · (designPrefix x (n + 1))`
over $S$. -/
def IsGreedyPackingSeq (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n,
    x (n + 1) ∈ S ∧ IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1))

theorem isGreedyPackingSeq_def (S : Set E) (x : ℕ → E) :
    IsGreedyPackingSeq S x =
      (x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1))) := by rfl

@[simp, grind =]
theorem isGreedyPackingSeq_iff {S : Set E} {x : ℕ → E} :
    IsGreedyPackingSeq S x ↔
      x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ Metric.infDist y (designPrefix x (n + 1))) S (x (n + 1)) := by rfl

/-- Every greedy packing sequence satisfies `IsGreedyPackingUpTo N` for every truncation $N$. -/
theorem IsGreedyPackingSeq.upTo {S : Set E} {x : ℕ → E} (h : IsGreedyPackingSeq S x) (N : ℕ) :
    IsGreedyPackingUpTo N S x := ⟨h.1, fun n _ ↦ h.2 n⟩

/-- A sequence is a greedy packing sequence if and only if it satisfies `IsGreedyPackingUpTo N`
for all $N \in \mathbb{N}$. -/
theorem isGreedyPackingSeq_iff_forall_upTo {S : Set E} {x : ℕ → E} :
    IsGreedyPackingSeq S x ↔ ∀ N, IsGreedyPackingUpTo N S x :=
  ⟨fun h N ↦ h.upTo N, fun h ↦ ⟨(h 0).1, fun n ↦ (h (n + 2)).2 n (by omega)⟩⟩

/-- On a bounded domain $S$, each greedy step achieves distance equal to the current fill distance
`Metric.fillDistance (designPrefix x (n + 1)) S`. -/
theorem IsGreedyPackingUpTo.infDist_eq_fillDistance {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) {n : ℕ} (hn : n + 1 < N) :
    Metric.infDist (x (n + 1)) (designPrefix x (n + 1)) =
      Metric.fillDistance (designPrefix x (n + 1)) S := by
  obtain ⟨hmem, hmax⟩ := h.2 n hn
  refine le_antisymm (le_fillDistance_of_mem hS hmem) ?_
  rw [fillDistance_le_iff ⟨x 0, h.1⟩ hS]; exact isMaxOn_iff.mp hmax

/-- On any compact set $S$ containing $x_0$, a greedy packing sequence starting at $x_0$ exists. -/
theorem exists_isGreedyPackingSeq {S : Set E} (hS : IsCompact S) {x₀ : E} (hx₀ : x₀ ∈ S) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsGreedyPackingSeq S x := by
  have hstep : ∀ A : Set E, ∃ z ∈ S, IsMaxOn (fun y ↦ Metric.infDist y A) S z := fun A ↦
    hS.exists_isMaxOn ⟨x₀, hx₀⟩ (Metric.continuous_infDist_pt A).continuousOn
  let state : ℕ → E × Set E := fun n ↦ Nat.rec (x₀, {x₀})
    (fun _ st ↦ let z := (hstep st.2).choose; (z, insert z st.2)) n
  let x : ℕ → E := fun n ↦ (state n).1
  have hstate_snd : ∀ n : ℕ, (state n).2 = designPrefix x (n + 1) := by
    intro n; induction n with
    | zero => exact (designPrefix_one x).symm
    | succ k ih => rw [designPrefix_succ, ← ih]
  refine ⟨x, rfl, hx₀, fun n ↦ ?_⟩
  rw [← hstate_snd n]; exact (hstep (state n).2).choose_spec

end GreedyPackingDefs

section GreedyPackingMetric

variable {E : Type*} [MetricSpace E]

private lemma injOn_Iio_of_infDist_zero_imp_fillDistance_zero {N : ℕ} {S : Set E} {x : ℕ → E}
    (hS : Bornology.IsBounded S) (hcard : (N : ENat) ≤ S.encard)
    (hzero : ∀ n, n + 1 < N → Metric.infDist (x (n + 1)) (designPrefix x (n + 1)) = 0 →
      Metric.fillDistance (designPrefix x (n + 1)) S = 0) :
    Set.InjOn x (Set.Iio N) := by
  have hlt_ne : ∀ {i j : ℕ}, i < j → j < N → x i ≠ x j := by
    rintro i (_ | n) hij hjN heq
    · omega
    · have hmem : x (n + 1) ∈ designPrefix x (n + 1) :=
        mem_designPrefix_iff.mpr ⟨i, hij, heq⟩
      have hfd : Metric.fillDistance (designPrefix x (n + 1)) S = 0 :=
        hzero n hjN (Metric.infDist_zero_of_mem hmem)
      have hsub : S ⊆ designPrefix x (n + 1) := fun y hy ↦ by
        have hle := le_fillDistance_of_mem (X := designPrefix x (n + 1)) hS hy
        rw [hfd] at hle
        exact ((finite_designPrefix x (n + 1)).isClosed.mem_iff_infDist_zero
          (designPrefix_nonempty x (by omega))).mpr (le_antisymm hle Metric.infDist_nonneg)
      have henc : S.encard ≤ ((n + 1 : ℕ) : ENat) := by
        have hIio : (Set.Iio (n + 1)).encard = ((n + 1 : ℕ) : ENat) := by
          rw [← (Set.finite_Iio (n + 1)).cast_ncard_eq, ← Finset.coe_Iio, Set.ncard_coe_finset,
            Nat.card_Iio]
        rw [designPrefix_def] at hsub
        exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le x _).trans_eq hIio)
      exact absurd (Nat.cast_le (α := ENat).mp (hcard.trans henc)) (by omega)
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hlt_ne hlt hj hij).elim
  · rfl
  · exact (hlt_ne hgt hi hij.symm).elim

/-- On a bounded subset $S$ of a metric space with at least $N$ points, the first $N$ points
generated by greedy packing are pairwise distinct. -/
theorem IsGreedyPackingUpTo.injOn_Iio {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) (hcard : (N : ENat) ≤ S.encard) :
    Set.InjOn x (Set.Iio N) :=
  injOn_Iio_of_infDist_zero_imp_fillDistance_zero hS hcard fun n hn h0 ↦ by
    rw [← h.infDist_eq_fillDistance hS hn, h0]

/-- Every $n$-point prefix ($n \le N$) of a greedy packing up to $N \le |S|$ is an $n$-point
design in $S$. -/
theorem IsGreedyPackingUpTo.isPointDesign_designPrefix {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) (hcard : (N : ENat) ≤ S.encard)
    {n : ℕ} (hn : n ≤ N) : IsPointDesign n S (designPrefix x n) :=
  isPointDesign_designPrefix_of_injOn h.1 (fun m hm ↦ (h.2 m hm).1) (h.injOn_Iio hS hcard) hn

/-- On an infinite bounded subset $S$ of a metric space, every greedy packing sequence is a
design sequence in $S$. -/
theorem IsGreedyPackingSeq.isDesignSeq {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite) :
    IsDesignSeq S x := by
  refine isDesignSeq_iff.mpr ⟨by rintro _ ⟨_ | m, rfl⟩; exacts [h.1, (h.2 m).1], fun i j hij ↦ ?_⟩
  have hcard : ((max i j + 1 : ℕ) : ENat) ≤ S.encard := by rw [hS_inf.encard_eq]; exact le_top
  exact (h.upTo (max i j + 1)).injOn_Iio hS hcard
    (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij

private lemma separationRadius_designPrefix_ge_of_step {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (ha : 0 < a) (hS : Bornology.IsBounded S) (hx0 : x 0 ∈ S)
    (hmem : ∀ m, m + 1 < N → x (m + 1) ∈ S)
    (hstep : ∀ m, m + 1 < N → a * Metric.fillDistance (designPrefix x (m + 1)) S ≤
      Metric.infDist (x (m + 1)) (designPrefix x (m + 1)))
    (hinj : Set.InjOn x (Set.Iio N)) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (a / 2) * Metric.fillDistance (designPrefix x (n - 1)) S ≤
      Metric.separationRadius (designPrefix x n) := by
  suffices ∀ m : ℕ, 1 ≤ m → m + 1 ≤ N →
      (a / 2) * Metric.fillDistance (designPrefix x m) S ≤
        Metric.separationRadius (designPrefix x (m + 1)) by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using this (n - 1) (by omega) (by omega)
  intro m hm hmN; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    have hx10 : x 1 ≠ x 0 := fun heq ↦
      absurd (hinj (show 1 < N by omega) (show 0 < N by omega) heq) one_ne_zero
    have hpref2 : designPrefix x 2 = {x 1, x 0} := by rw [designPrefix_succ, designPrefix_one]
    have hinf1 : Metric.infDist (x 1) (designPrefix x 1) = dist (x 1) (x 0) := by
      rw [designPrefix_one, Metric.infDist_singleton]
    rw [hpref2, separationRadius_pair hx10, ← hinf1]; linarith [hstep 0 (by omega)]
  | succ l ih =>
    have hnt : (designPrefix x (l + 2)).Nontrivial :=
      (isPointDesign_designPrefix_of_injOn hx0 hmem hinj (by omega : l + 2 ≤ N)).nontrivial
        (by omega)
    have hnotMem : x (l + 2) ∉ designPrefix x (l + 2) := by
      rw [mem_designPrefix_iff]; rintro ⟨j, hj, hjx⟩
      have heq : j = l + 2 := hinj (show j < N by omega) (show l + 2 < N by omega) hjx
      omega
    have hanti : Metric.fillDistance (designPrefix x (l + 2)) S ≤
        Metric.fillDistance (designPrefix x (l + 1)) S :=
      fillDistance_anti_left (designPrefix_nonempty x (by omega))
        (designPrefix_mono (Nat.le_succ (l + 1))) hS
    rw [designPrefix_succ x (l + 2), separationRadius_insert_of_nontrivial hnt hnotMem]
    exact le_min
      ((mul_le_mul_of_nonneg_left hanti (by positivity)).trans (ih (by omega) (by omega)))
      (by linarith [hstep (l + 1) (by omega)])

private lemma upTo_bounds_of_sr_ge {a : ℝ} {S : Set E} {x : ℕ → E} {n : ℕ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hS : Bornology.IsBounded S) (hn : 2 ≤ n)
    (hX : IsPointDesign n S (designPrefix x n))
    (hX_prev : IsPointDesign (n - 1) S (designPrefix x (n - 1)))
    (hsr_ge : (a / 2) * Metric.fillDistance (designPrefix x (n - 1)) S ≤
      Metric.separationRadius (designPrefix x n)) :
    Metric.fillDistance (designPrefix x n) S ≤ (2 / a) * optimalFillDistance n S ∧
      (a / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
      Metric.meshRatio (designPrefix x n) S ≤ 2 / a := by
  have hanti : Metric.fillDistance (designPrefix x n) S ≤
      Metric.fillDistance (designPrefix x (n - 1)) S :=
    fillDistance_anti_left (designPrefix_nonempty x (by omega))
      (designPrefix_mono (by omega : n - 1 ≤ n)) hS
  have hq_ge : (a / 2) * Metric.fillDistance (designPrefix x n) S ≤
      Metric.separationRadius (designPrefix x n) :=
    (mul_le_mul_of_nonneg_left hanti (by positivity)).trans hsr_ge
  have hsr_opt : optimalSeparationRadius n S ≤
      Metric.fillDistance (designPrefix x (n - 1)) S := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      optimalSeparationRadius_le_fillDistance hS (by omega : 1 ≤ n - 1) hX_prev
  have hq_pos : 0 < Metric.separationRadius (designPrefix x n) :=
    separationRadius_pos hX.finite (hX.nontrivial hn)
  refine ⟨fillDistance_le_two_div_mul_optimalFillDistance hS hn hX ha0 ha1 hq_ge,
    (mul_le_mul_of_nonneg_left hsr_opt (by positivity)).trans hsr_ge, ?_⟩
  rw [meshRatio_def, div_le_iff₀ hq_pos]
  calc Metric.fillDistance (designPrefix x n) S
      = (2 / a) * ((a / 2) * Metric.fillDistance (designPrefix x n) S) := by field_simp
    _ ≤ (2 / a) * Metric.separationRadius (designPrefix x n) :=
        mul_le_mul_of_nonneg_left hq_ge (by positivity)

/-- Exact greedy separation-radius identity for finite prefixes: for $2 \le n \le N \le |S|$,
$q(\mathbf{X}_n) = \frac{1}{2}\,h(\mathbf{X}_{n-1}, S)$. -/
theorem separationRadius_greedyPackingUpTo {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) (hcard : (N : ENat) ≤ S.encard)
    {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    Metric.separationRadius (designPrefix x n) =
      Metric.fillDistance (designPrefix x (n - 1)) S / 2 := by
  have hinj : Set.InjOn x (Set.Iio N) := h.injOn_Iio hS hcard
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := Nat.exists_eq_add_of_le' hn
    subst hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hx10 : x 1 ≠ x 0 := fun heq ↦
        absurd (hinj (show 1 < N by omega) (show 0 < N by omega) heq) one_ne_zero
      have hpref2 : designPrefix x 2 = {x 1, x 0} := by rw [designPrefix_succ, designPrefix_one]
      rw [hpref2, separationRadius_pair hx10, ← Metric.infDist_singleton (x := x 1) (y := x 0),
        ← designPrefix_one, h.infDist_eq_fillDistance hS (by omega : 0 + 1 < N)]; linarith
    · have hnt : (designPrefix x (k + 1)).Nontrivial :=
        (h.isPointDesign_designPrefix hS hcard (by omega : k + 1 ≤ N)).nontrivial (by omega)
      have hnotMem : x (k + 1) ∉ designPrefix x (k + 1) := by
        rw [mem_designPrefix_iff]; rintro ⟨j, hj, hjx⟩
        have heq : j = k + 1 := hinj (show j < N by omega) (show k + 1 < N by omega) hjx
        omega
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 = (k + 1) + 1 by omega, designPrefix_succ,
        separationRadius_insert_of_nontrivial hnt hnotMem,
        h.infDist_eq_fillDistance hS (by omega : k + 1 < N)]
      exact (min_le_right _ _).trans_eq (by ring)
  · have hge := separationRadius_designPrefix_ge_of_step zero_lt_one hS h.1
      (fun m hm ↦ (h.2 m hm).1)
      (fun m hm ↦ by rw [one_mul, h.infDist_eq_fillDistance hS hm]) hinj hn hnN
    linarith

/-- Exact greedy separation-radius identity for infinite greedy packing sequences: for all
$n \ge 2$, $q(\mathbf{X}_n) = \frac{1}{2}\,h(\mathbf{X}_{n-1}, S)$. -/
theorem separationRadius_greedyPackingSeq {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite)
    {n : ℕ} (hn : 2 ≤ n) :
    Metric.separationRadius (designPrefix x n) =
      Metric.fillDistance (designPrefix x (n - 1)) S / 2 :=
  separationRadius_greedyPackingUpTo (h.upTo n) hS
    (by rw [hS_inf.encard_eq]; exact le_top) hn le_rfl

/-- Near-optimality and mesh-ratio bounds for greedy packing up to $N$: for all $2 \le n \le N$
with $N \le |S|$, $h(\mathbf{X}_n, S) \le 2 h_n^*$, $q(\mathbf{X}_n) \ge \frac{1}{2} q_n^*$, and
$\rho(\mathbf{X}_n, S) \le 2$. -/
theorem greedyPackingUpTo_bounds {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) (hcard : (N : ENat) ≤ S.encard)
    {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    Metric.fillDistance (designPrefix x n) S ≤ 2 * optimalFillDistance n S ∧
      (1 / 2 : ℝ) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
      Metric.meshRatio (designPrefix x n) S ≤ 2 := by
  have hsr := separationRadius_greedyPackingUpTo h hS hcard hn hnN
  simpa using upTo_bounds_of_sr_ge zero_lt_one le_rfl hS hn
    (h.isPointDesign_designPrefix hS hcard hnN)
    (h.isPointDesign_designPrefix hS hcard (by omega)) (by linarith)

/-- Near-optimality and mesh-ratio bounds for an infinite greedy packing sequence on an infinite
bounded subset $S$: for all $n \ge 2$, $h(\mathbf{X}_n, S) \le 2 h_n^*$,
$q(\mathbf{X}_n) \ge \frac{1}{2} q_n^*$, and $\rho(\mathbf{X}_n, S) \le 2$. -/
theorem greedyPackingSeq_bounds {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite)
    {n : ℕ} (hn : 2 ≤ n) :
    Metric.fillDistance (designPrefix x n) S ≤ 2 * optimalFillDistance n S ∧
      (1 / 2 : ℝ) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
      Metric.meshRatio (designPrefix x n) S ≤ 2 :=
  greedyPackingUpTo_bounds (h.upTo n) hS (by rw [hS_inf.encard_eq]; exact le_top) hn le_rfl

/-- Fill-distance 2-approximation bound for greedy packing sequences ($n \ge 2$). -/
theorem fillDistance_greedyPackingSeq_le {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite)
    {n : ℕ} (hn : 2 ≤ n) :
    Metric.fillDistance (designPrefix x n) S ≤ 2 * optimalFillDistance n S :=
  (greedyPackingSeq_bounds h hS hS_inf hn).1

/-- Separation-radius $\frac{1}{2}$-approximation bound for greedy packing sequences ($n \ge 2$). -/
theorem separationRadius_greedyPackingSeq_ge {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) :=
  (greedyPackingSeq_bounds h hS hS_inf hn).2.1

/-- Every prefix ($n \ge 2$) of a greedy packing sequence on an infinite bounded domain has mesh
ratio at most $2$. -/
theorem meshRatio_greedyPackingSeq_le_two {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite)
    {n : ℕ} (hn : 2 ≤ n) : Metric.meshRatio (designPrefix x n) S ≤ 2 :=
  (greedyPackingSeq_bounds h hS hS_inf hn).2.2

/-- Every greedy packing sequence on an infinite bounded domain has uniformity constant at most
$2$. -/
theorem uniformityConstant_greedyPackingSeq_le_two {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite) :
    uniformityConstant S x ≤ 2 := by
  rw [uniformityConstant_def]; refine iSup₂_le fun n hn ↦ ?_
  calc ENNReal.ofReal (Metric.meshRatio (designPrefix x n) S)
      ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal (meshRatio_greedyPackingSeq_le_two h hS hS_inf hn)
    _ = 2 := by norm_num

/-- Every greedy packing sequence on an infinite bounded domain is quasi-uniform. -/
theorem isQuasiUniform_of_isGreedyPackingSeq {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) (hS_inf : S.Infinite) :
    IsQuasiUniform S x :=
  isQuasiUniform_iff_uniformityConstant_lt_top.mpr
    ((uniformityConstant_greedyPackingSeq_le_two h hS hS_inf).trans_lt (by norm_num))

end GreedyPackingMetric

/-! ### 3. Relaxed greedy packing -/

section RelaxedGreedyDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- A sequence $x : \mathbb{N} \to E$ satisfies $a$-relaxed greedy packing in $S$ up to length $N$
if $x_0 \in S$ and for every $n$ with $n + 1 < N$, $x_{n+1} \in S$ lies at distance at least
$a \cdot h(\mathbf{X}_{n+1}, S)$ from `designPrefix x (n + 1)`. -/
def IsRelaxedGreedyUpTo (a : ℝ) (N : ℕ) (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n, n + 1 < N →
    x (n + 1) ∈ S ∧
      a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
        Metric.infDist (x (n + 1)) (designPrefix x (n + 1))

theorem isRelaxedGreedyUpTo_def (a : ℝ) (N : ℕ) (S : Set E) (x : ℕ → E) :
    IsRelaxedGreedyUpTo a N S x =
      (x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
            Metric.infDist (x (n + 1)) (designPrefix x (n + 1))) := by rfl

@[simp, grind =]
theorem isRelaxedGreedyUpTo_iff {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E} :
    IsRelaxedGreedyUpTo a N S x ↔
      x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
            Metric.infDist (x (n + 1)) (designPrefix x (n + 1)) := by rfl

/-- An infinite sequence $x : \mathbb{N} \to E$ is an $a$-relaxed greedy packing sequence in $S$ if
$x_0 \in S$ and at every step $n \ge 0$, $x_{n+1} \in S$ satisfies
$\mathrm{dist}(x_{n+1}, \mathbf{X}_{n+1}) \ge a \cdot h(\mathbf{X}_{n+1}, S)$. -/
def IsRelaxedGreedySeq (a : ℝ) (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n,
    x (n + 1) ∈ S ∧
      a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
        Metric.infDist (x (n + 1)) (designPrefix x (n + 1))

theorem isRelaxedGreedySeq_def (a : ℝ) (S : Set E) (x : ℕ → E) :
    IsRelaxedGreedySeq a S x =
      (x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
            Metric.infDist (x (n + 1)) (designPrefix x (n + 1))) := by rfl

@[simp, grind =]
theorem isRelaxedGreedySeq_iff {a : ℝ} {S : Set E} {x : ℕ → E} :
    IsRelaxedGreedySeq a S x ↔
      x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          a * Metric.fillDistance (designPrefix x (n + 1)) S ≤
            Metric.infDist (x (n + 1)) (designPrefix x (n + 1)) := by rfl

/-- Every $a$-relaxed greedy packing sequence satisfies `IsRelaxedGreedyUpTo a N` for every $N$. -/
theorem IsRelaxedGreedySeq.upTo {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (N : ℕ) : IsRelaxedGreedyUpTo a N S x := ⟨h.1, fun n _ ↦ h.2 n⟩

/-- Decreasing the relaxation threshold $a \le b$ preserves `IsRelaxedGreedyUpTo`. -/
theorem IsRelaxedGreedyUpTo.mono {a b : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E} (hab : a ≤ b)
    (h : IsRelaxedGreedyUpTo b N S x) : IsRelaxedGreedyUpTo a N S x :=
  ⟨h.1, fun n hn ↦ ⟨(h.2 n hn).1,
    (mul_le_mul_of_nonneg_right hab (fillDistance_nonneg _ S)).trans (h.2 n hn).2⟩⟩

/-- Decreasing the relaxation threshold $a \le b$ preserves `IsRelaxedGreedySeq`. -/
theorem IsRelaxedGreedySeq.mono {a b : ℝ} {S : Set E} {x : ℕ → E} (hab : a ≤ b)
    (h : IsRelaxedGreedySeq b S x) : IsRelaxedGreedySeq a S x :=
  ⟨h.1, fun n ↦ ⟨(h.2 n).1,
    (mul_le_mul_of_nonneg_right hab (fillDistance_nonneg _ S)).trans (h.2 n).2⟩⟩

/-- For $a \le 1$, `IsRelaxedGreedySeq a S x` is equivalent to the existence of step factors
$\alpha_n \in [a, 1]$ satisfying
$\mathrm{dist}(x_{n+1}, \mathbf{X}_{n+1}) \ge \alpha_n h(\mathbf{X}_{n+1}, S)$. -/
theorem isRelaxedGreedySeq_iff_exists_seq {a : ℝ} (ha1 : a ≤ 1) {S : Set E} {x : ℕ → E} :
    IsRelaxedGreedySeq a S x ↔
      x 0 ∈ S ∧ ∃ α : ℕ → ℝ, (∀ n, α n ∈ Set.Icc a 1) ∧ ∀ n,
        x (n + 1) ∈ S ∧
          α n * Metric.fillDistance (designPrefix x (n + 1)) S ≤
            Metric.infDist (x (n + 1)) (designPrefix x (n + 1)) := by
  refine ⟨fun h ↦ ⟨h.1, fun _ ↦ a, fun _ ↦ ⟨le_rfl, ha1⟩, h.2⟩, ?_⟩
  rintro ⟨hx0, α, hα, hstep⟩
  exact ⟨hx0, fun n ↦ ⟨(hstep n).1,
    (mul_le_mul_of_nonneg_right (hα n).1 (fillDistance_nonneg _ S)).trans (hstep n).2⟩⟩

/-- Exact greedy packing up to $N$ on a bounded domain $S$ is $1$-relaxed greedy packing up to
$N$. -/
theorem IsGreedyPackingUpTo.isRelaxedGreedyUpTo {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingUpTo N S x) (hS : Bornology.IsBounded S) :
    IsRelaxedGreedyUpTo 1 N S x :=
  ⟨h.1, fun n hn ↦ ⟨(h.2 n hn).1, by rw [one_mul, h.infDist_eq_fillDistance hS hn]⟩⟩

/-- Every exact greedy packing sequence on a bounded domain $S$ is a $1$-relaxed greedy packing
sequence. -/
theorem IsGreedyPackingSeq.isRelaxedGreedySeq {S : Set E} {x : ℕ → E}
    (h : IsGreedyPackingSeq S x) (hS : Bornology.IsBounded S) : IsRelaxedGreedySeq 1 S x :=
  ⟨h.1, fun n ↦ ⟨(h.2 n).1, by
    rw [one_mul, (h.upTo (n + 2)).infDist_eq_fillDistance hS (by omega)]⟩⟩

/-- If $x^* \in S$ maximizes `Metric.infDist · X` on a bounded domain $S$, then every point $z$ in
the closed ball $\overline{B}(x^*, (1 - \alpha)\,h_{X, S})$ satisfies
$\mathrm{dist}(z, X) \ge \alpha\,h_{X, S}$. -/
theorem infDist_ge_of_mem_closedBall_argmax {S X : Set E} (hS : Bornology.IsBounded S)
    {xStar z : E} (hxStar_mem : xStar ∈ S) (hxStar : IsMaxOn (fun y ↦ Metric.infDist y X) S xStar)
    {α : ℝ} (hz : z ∈ Metric.closedBall xStar ((1 - α) * Metric.fillDistance X S)) :
    α * Metric.fillDistance X S ≤ Metric.infDist z X := by
  have hfd : Metric.infDist xStar X = Metric.fillDistance X S := by
    refine le_antisymm (le_fillDistance_of_mem hS hxStar_mem) ?_
    rw [fillDistance_le_iff ⟨xStar, hxStar_mem⟩ hS]; exact isMaxOn_iff.mp hxStar
  have hdist : dist xStar z ≤ (1 - α) * Metric.fillDistance X S := by
    rw [dist_comm]; exact Metric.mem_closedBall.mp hz
  linarith [Metric.infDist_le_infDist_add_dist (x := xStar) (y := z) (s := X)]

end RelaxedGreedyDefs

section RelaxedGreedyMetric

variable {E : Type*} [MetricSpace E]

/-- On a bounded subset $S$ of a metric space with at least $N$ points, the first $N$ points
generated by $a$-relaxed greedy packing ($a > 0$) are pairwise distinct. -/
theorem IsRelaxedGreedyUpTo.injOn_Iio {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedyUpTo a N S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hcard : (N : ENat) ≤ S.encard) : Set.InjOn x (Set.Iio N) :=
  injOn_Iio_of_infDist_zero_imp_fillDistance_zero hS hcard fun n hn h0 ↦ by
    have hle := (h.2 n hn).2; rw [h0] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle ha) (fillDistance_nonneg _ S)

/-- Every $n$-point prefix ($n \le N$) of an $a$-relaxed greedy packing ($a > 0$) up to
$N \le |S|$ is an $n$-point design in $S$. -/
theorem IsRelaxedGreedyUpTo.isPointDesign_designPrefix {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedyUpTo a N S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hcard : (N : ENat) ≤ S.encard) {n : ℕ} (hn : n ≤ N) : IsPointDesign n S (designPrefix x n) :=
  isPointDesign_designPrefix_of_injOn h.1 (fun m hm ↦ (h.2 m hm).1) (h.injOn_Iio ha hS hcard) hn

/-- On an infinite bounded subset $S$ of a metric space, every $a$-relaxed greedy packing sequence
($a > 0$) is a design sequence in $S$. -/
theorem IsRelaxedGreedySeq.isDesignSeq {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) : IsDesignSeq S x := by
  refine isDesignSeq_iff.mpr ⟨by rintro _ ⟨_ | m, rfl⟩; exacts [h.1, (h.2 m).1], fun i j hij ↦ ?_⟩
  have hcard : ((max i j + 1 : ℕ) : ENat) ≤ S.encard := by rw [hS_inf.encard_eq]; exact le_top
  exact (h.upTo (max i j + 1)).injOn_Iio ha hS hcard
    (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij

private lemma le_one_of_isRelaxedGreedyUpTo {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedyUpTo a N S x) (hS : Bornology.IsBounded S)
    (hcard : (N : ENat) ≤ S.encard) (hN : 2 ≤ N) : a ≤ 1 := by
  obtain ⟨Y, hY⟩ := exists_isPointDesign_iff.mpr ((Nat.cast_le.mpr hN).trans hcard)
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hY.nontrivial le_rfl
  obtain ⟨y, hyS, hy_ne⟩ : ∃ y ∈ S, y ≠ x 0 := by
    by_cases h1 : y₁ = x 0
    · exact ⟨y₂, hY.subset hy₂, fun h2' ↦ hne (h1.trans h2'.symm)⟩
    · exact ⟨y₁, hY.subset hy₁, h1⟩
  have hfd_pos : 0 < Metric.fillDistance (designPrefix x 1) S := by
    refine (dist_pos.mpr hy_ne).trans_le ?_
    rw [← Metric.infDist_singleton (x := y) (y := x 0), ← designPrefix_one]
    exact le_fillDistance_of_mem hS hyS
  obtain ⟨hx1S, hstep⟩ := h.2 0 (by omega)
  have hub : Metric.infDist (x 1) (designPrefix x 1) ≤
      1 * Metric.fillDistance (designPrefix x 1) S := by
    rw [one_mul]; exact le_fillDistance_of_mem hS hx1S
  exact le_of_mul_le_mul_right (hstep.trans hub) hfd_pos

/-- Separation-radius lower bound for $a$-relaxed greedy packing up to $N$: for all
$2 \le n \le N \le |S|$ and $a > 0$, $q(\mathbf{X}_n) \ge \frac{a}{2}\,h(\mathbf{X}_{n-1}, S)$. -/
theorem separationRadius_relaxedGreedyUpTo_ge {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedyUpTo a N S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hcard : (N : ENat) ≤ S.encard) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (a / 2) * Metric.fillDistance (designPrefix x (n - 1)) S ≤
      Metric.separationRadius (designPrefix x n) :=
  separationRadius_designPrefix_ge_of_step ha hS h.1 (fun m hm ↦ (h.2 m hm).1)
    (fun m hm ↦ (h.2 m hm).2) (h.injOn_Iio ha hS hcard) hn hnN

/-- Near-optimality and mesh-ratio bounds for $a$-relaxed greedy packing up to $N$: for all
$2 \le n \le N \le |S|$ and $a > 0$, $h(\mathbf{X}_n, S) \le \frac{2}{a}\,h_n^*$,
$q(\mathbf{X}_n) \ge \frac{a}{2}\,q_n^*$, and $\rho(\mathbf{X}_n, S) \le \frac{2}{a}$. -/
theorem relaxedGreedyUpTo_bounds {a : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedyUpTo a N S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hcard : (N : ENat) ≤ S.encard) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    Metric.fillDistance (designPrefix x n) S ≤ (2 / a) * optimalFillDistance n S ∧
      (a / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
      Metric.meshRatio (designPrefix x n) S ≤ 2 / a :=
  upTo_bounds_of_sr_ge ha (le_one_of_isRelaxedGreedyUpTo h hS hcard (hn.trans hnN)) hS hn
    (h.isPointDesign_designPrefix ha hS hcard hnN)
    (h.isPointDesign_designPrefix ha hS hcard (by omega))
    (separationRadius_relaxedGreedyUpTo_ge h ha hS hcard hn hnN)

/-- Near-optimality and mesh-ratio bounds for an infinite $a$-relaxed greedy packing sequence on
an infinite bounded subset $S$: for all $n \ge 2$ and $a > 0$,
$h(\mathbf{X}_n, S) \le \frac{2}{a}\,h_n^*$, $q(\mathbf{X}_n) \ge \frac{a}{2}\,q_n^*$, and
$\rho(\mathbf{X}_n, S) \le \frac{2}{a}$. -/
theorem relaxedGreedySeq_bounds {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) {n : ℕ} (hn : 2 ≤ n) :
    Metric.fillDistance (designPrefix x n) S ≤ (2 / a) * optimalFillDistance n S ∧
      (a / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
      Metric.meshRatio (designPrefix x n) S ≤ 2 / a :=
  relaxedGreedyUpTo_bounds (h.upTo n) ha hS (by rw [hS_inf.encard_eq]; exact le_top) hn le_rfl

/-- Fill-distance $\frac{2}{a}$-approximation bound for $a$-relaxed greedy packing sequences
($n \ge 2$). -/
theorem fillDistance_relaxedGreedySeq_le {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) {n : ℕ} (hn : 2 ≤ n) :
    Metric.fillDistance (designPrefix x n) S ≤ (2 / a) * optimalFillDistance n S :=
  (relaxedGreedySeq_bounds h ha hS hS_inf hn).1

/-- Separation-radius $\frac{a}{2}$-approximation bound for $a$-relaxed greedy packing sequences
($n \ge 2$). -/
theorem separationRadius_relaxedGreedySeq_ge {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) {n : ℕ} (hn : 2 ≤ n) :
    (a / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) :=
  (relaxedGreedySeq_bounds h ha hS hS_inf hn).2.1

/-- Mesh-ratio upper bound $\frac{2}{a}$ for $a$-relaxed greedy packing sequences ($n \ge 2$). -/
theorem meshRatio_relaxedGreedySeq_le {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) {n : ℕ} (hn : 2 ≤ n) :
    Metric.meshRatio (designPrefix x n) S ≤ 2 / a :=
  (relaxedGreedySeq_bounds h ha hS hS_inf hn).2.2

/-- Uniformity constant bound $\sup_{n \ge 2} \rho(\mathbf{X}_n, S) \le \frac{2}{a}$ for an
$a$-relaxed greedy packing sequence on an infinite bounded domain. -/
theorem uniformityConstant_relaxedGreedySeq_le {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) : uniformityConstant S x ≤ ENNReal.ofReal (2 / a) := by
  rw [uniformityConstant_def]
  exact iSup₂_le fun n hn ↦
    ENNReal.ofReal_le_ofReal (meshRatio_relaxedGreedySeq_le h ha hS hS_inf hn)

/-- Every $a$-relaxed greedy packing sequence ($a > 0$) on an infinite bounded domain is
quasi-uniform. -/
theorem isQuasiUniform_of_isRelaxedGreedySeq {a : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsRelaxedGreedySeq a S x) (ha : 0 < a) (hS : Bornology.IsBounded S)
    (hS_inf : S.Infinite) : IsQuasiUniform S x :=
  isQuasiUniform_iff_uniformityConstant_lt_top.mpr
    ((uniformityConstant_relaxedGreedySeq_le h ha hS hS_inf).trans_lt ENNReal.ofReal_lt_top)

end RelaxedGreedyMetric

/-! ### 4. Unit-interval greedy packing witness -/

/-- On the compact unit interval $[0, 1] \subset \mathbb{R}$, greedy packing initialized at
$x_0 = \frac{1}{2}$ produces an injective quasi-uniform design sequence with uniformity constant
at most $2$. -/
theorem exists_greedyPackingSeq_unitInterval :
    ∃ x : ℕ → ℝ, x 0 = 1 / 2 ∧
      IsGreedyPackingSeq (Set.Icc (0 : ℝ) 1) x ∧
      IsDesignSeq (Set.Icc (0 : ℝ) 1) x ∧
      IsQuasiUniform (Set.Icc (0 : ℝ) 1) x ∧
      uniformityConstant (Set.Icc (0 : ℝ) 1) x ≤ 2 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hbdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := hcomp.isBounded
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have hx0_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  obtain ⟨x, hx0, hx⟩ := exists_isGreedyPackingSeq hcomp hx0_mem
  exact ⟨x, hx0, hx, hx.isDesignSeq hbdd hinf,
    isQuasiUniform_of_isGreedyPackingSeq hx hbdd hinf,
    uniformityConstant_greedyPackingSeq_le_two hx hbdd hinf⟩

end Papers.arxiv_2112_10401
