module

public import PaperLib.Topology.FixedPoint.Caristi
public import PaperLib.Topology.FixedPoint.InwardSet
public import Papers.arxiv_2104_12393.Contractions

/-!
# Generalized Inward Mappings and Compact Fixed-Point Theorems

This module formalizes the inward-mapping and compact-space fixed-point theory from Section 3
("Tool theorems, and inward mappings") of Lech Pasicki's preprint *Contractions, inwardness,
tool theorems* (`arXiv:2104.12393v1`).

Specifically, we formalize:
- Pasicki's Caristi-based contraction theorem (`exists_fixedPt_of_isAlphaContractionMap_co14`,
  Theorem 3.4) deducing condition `(co15)` and fixed-point existence from `(co14)` via the
  multivalued Caristi variational principle;
- Maciejewski's inclusion $\overline{I_X(x)} \subseteq \widetilde{I}_X(x)$ in real normed spaces
  (`weaklyInwardSet_subset_genInwardSet`), the generalized-inward directional distance-drop
  lemmas (`genInward_dist_drop`, `genInward_nearest_infDist_drop`, Lemma 3.5), and the $t = x$
  counterexample (`lemma35_at_self_counterexample`);
- fixed-point theorems for $\alpha$-contractions whose nearest points lie in the generalized
  inward set $\widetilde{I}_X(x)$ without assuming closed values
  (`exists_fixedPt_genInward_nearest_th36`, Theorem 3.6) or in the Halpern inward set $I_X(x)$ in
  a normed space with $\varepsilon = 0$ (`exists_fixedPt_inward_nearest_normed_th37`, Theorem 3.7);
- the graph-level contraction fixed-point theorem
  (`exists_fixedPt_of_isAlphaContractionMap_co17_th39`, Theorem 3.9), its specialization to
  closed-valued generalized inward $\alpha$-contractions (`exists_fixedPt_genInward_closed_th310`,
  Theorem 3.10), the convergent graph-orbit corollaries from an arbitrary starting graph point
  (`exists_convergent_sequences_from_genInward_cor311`,
  `exists_convergent_sequences_genInward_cor311`, Corollary 3.11), and the counterexample to the
  literal $v \in F(x)$ form of `(co18)` (`co18CounterexampleMap`, `co18_literal_counterexample`);
- the compact-domain fixed-point theorem under lower semicontinuity of $x \mapsto d(x, F(x))$ and
  strict distance-drop condition `(co21)` (`exists_fixedPt_compact_dist_drop_th313`, Theorem 3.13);
- a non-degenerate set-valued correspondence `halfIntervalCorrespondence` on $X = [0, 1]$ jointly
  satisfying the hypotheses of Theorems 3.6, 3.7, 3.10, and 3.13
  (`exists_nontrivial_inward_and_compact_fixedPt_witness`).

## Main declarations

- `exists_fixedPt_of_isAlphaContractionMap_co14`: Theorem 3.4 (``).
- `weaklyInwardSet_subset_genInwardSet`: Maciejewski's inclusion $\overline{I_X(x)} \subseteq
  \widetilde{I}_X(x)$ in real normed spaces.
- `genInward_dist_drop`, `genInward_nearest_infDist_drop`, `lemma35_at_self_counterexample`:
  Lemma 3.5 (``) and its $t = x$ counterexample.
- `exists_fixedPt_genInward_nearest_th36`: Theorem 3.6 (``).
- `exists_fixedPt_inward_nearest_normed_th37`: Theorem 3.7 (``).
- `exists_fixedPt_of_isAlphaContractionMap_co17_th39`: Theorem 3.9 (``).
- `exists_fixedPt_genInward_closed_th310`: Theorem 3.10 (``).
- `exists_convergent_sequences_from_genInward_cor311`,
  `exists_convergent_sequences_genInward_cor311`: Corollary 3.11 (``).
- `co18CounterexampleMap`, `co18_literal_counterexample`: counterexample to literal `\eqref{co18}`
  with $v \in F(x)$.
- `exists_fixedPt_compact_dist_drop_th313`: Theorem 3.13 (``).
- `halfIntervalCorrespondence`, `exists_nontrivial_inward_and_compact_fixedPt_witness`: concrete
  non-degenerate witness on $X = [0, 1]$.

## Source correspondence

- Source: `main.tex` (`arXiv:2104.12393v1`, CC0 1.0).
- `` (`\eqref{co14}`, `\eqref{co15}`): `exists_fixedPt_of_isAlphaContractionMap_co14`.
- Maciejewski inclusion: `weaklyInwardSet_subset_genInwardSet`.
- ``: `genInward_dist_drop`, `genInward_nearest_infDist_drop` (generalizes the second
  part by dropping $X \subseteq C$ and repairs $t \neq x$), `lemma35_at_self_counterexample`.
- ``: `exists_fixedPt_genInward_nearest_th36`.
- ``: `exists_fixedPt_inward_nearest_normed_th37`.
- `` (`\eqref{co17}`, `\eqref{co18}`):
  `exists_fixedPt_of_isAlphaContractionMap_co17_th39`, `co18_literal_counterexample`.
- ``: `exists_fixedPt_genInward_closed_th310`.
- ``: `exists_convergent_sequences_from_genInward_cor311`,
  `exists_convergent_sequences_genInward_cor311`.
- `` (`\eqref{co21}`): `exists_fixedPt_compact_dist_drop_th313` (generalizes
  `main.tex:841` by omitting the implicitly assumed nonempty-values hypothesis
  $F(x) \neq \emptyset$).

## Formalization Notes

- In `main.tex` (`arXiv:2104.12393v1`, lines 666, 723, and 783),
  displayed conditions `\eqref{co16}`, `\eqref{co18}`, and `\eqref{co20}` contain a typographical
  slip writing $v \in F(x)$ instead of $v \in F(z)$ (whereas the proof of Theorem 3.9 on line 730
  explicitly constructs $v \in F(z)$). For `\eqref{co16}` and `\eqref{co20}`, see the two-point
  swap counterexample `twoPointSwapMap` / `tool2_literal_counterexample` in `ToolTheorems.lean`.
  For `\eqref{co18}`, `co18_literal_counterexample` constructs the closed-valued
  $(1/3)$-contraction `co18CounterexampleMap` on $X = \{0, 3\}$ with $F(0) = \{2\}$,
  $F(3) = \{1\}$, $\alpha = 1/3$, and $\varepsilon = 1/2$, which satisfies literal `\eqref{co18}`
  with $v \in F(x)$ yet has no fixed point. Accordingly,
  `exists_fixedPt_of_isAlphaContractionMap_co17_th39` and `exists_fixedPt_genInward_closed_th310`
  state `\eqref{co18}` with the intended membership $v \in F(z)$.
- In `main.tex` (`arXiv:2104.12393v1`, lines 581–583 and 594–604),
  the literal display of $\widetilde{I}_X(x)$ omits the self-point disjunct $t = x$ and the
  quantifier $\exists z \in X$, and Lemma 3.5 is stated for $x \in X \subset C$ and
  $t \in C \cap \widetilde{I}_X(x)$ without requiring $t \neq x$ (while line 630 applies it to
  $C = F(x)$, where $X \subseteq C$ need not hold). Under Maciejewski's generalized inward set
  `genInwardSet` (which includes $t = x$), both conclusions of Lemma 3.5 fail at $t = x$ even on
  $X = C = [0, 1]$ (`lemma35_at_self_counterexample`). Both `genInward_dist_drop` and
  `genInward_nearest_infDist_drop` add the sharp repair `htx : t ≠ x`, and
  `genInward_nearest_infDist_drop` omits the unnecessary inclusion $X \subseteq C$.
-/

@[expose] public section

namespace Papers.arxiv_2104_12393

open Filter Metric NormedSpace PaperLib.Metric PaperLib.NormedSpace Set Topology
open scoped Topology

/-! ### Caristi-Based Contraction Theorem (Theorem 3.4) -/

section Theorem34

/-- On a nonempty complete subset $X \subseteq Y$ of a metric space, if
$F : X \to \mathcal{P}(Y)$ is an $\alpha$-contraction with $\alpha + \varepsilon < 1$ and every
non-fixed point $x$ admits $z \ne x$ with $(1 - \varepsilon) d(x, z) \le d(x, F(x)) - d(z, F(z))$,
then $(1 - \alpha - \varepsilon) d(x, z) \le d(x, F(x)) - d(z, F(z))$ holds and $F$ admits a
fixed point $x \in X$ with $(x : Y) \in F(x)$. -/
theorem exists_fixedPt_of_isAlphaContractionMap_co14 {Y : Type*} [MetricSpace Y]
    {X : Set Y} [CompleteSpace X] [Nonempty X] {α ε : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) (hαε : α + ε < 1)
    (hco14 : ∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, z ≠ x ∧ (1 - ε) * dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F x)) :
    (∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, z ≠ x ∧
        (1 - α - ε) * dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z)) ∧
    ∃ x : X, (x : Y) ∈ F x := by
  have hco15 : ∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, z ≠ x ∧
        (1 - α - ε) * dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z) := by
    intro x hx
    obtain ⟨z, hzx, hdrop⟩ := hco14 x hx
    have hlip : infDist (z : Y) (F z) ≤ infDist (z : Y) (F x) + α * dist z x :=
      hF.isHausdorffLipschitzMap.infDist_le_infDist_add_mul (z : Y) x z
    rw [dist_comm z x] at hlip
    refine ⟨z, hzx, ?_⟩
    linarith
  refine ⟨hco15, ?_⟩
  have hlsc : LowerSemicontinuous (fun x : X ↦ infDist (x : Y) (F x)) :=
    lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous
      hF.nonempty (Or.inr hF.isHausdorffContinuous)
  exact exists_mem_of_forall_notMem_exists_ne_mul_dist_le_infDist_sub
    (by linarith) hlsc hco15

end Theorem34

/-! ### Maciejewski's Inclusion and Generalized Inward Distance-Drop Lemmas (Lemma 3.5) -/

section InwardInclusionAndLemma35

/-- **Maciejewski's Inclusion**: in any real normed space $E$, the weakly inward set
$\overline{I_X(x)}$ is contained in Maciejewski's generalized inward set $\widetilde{I}_X(x)$. -/
theorem weaklyInwardSet_subset_genInwardSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {x : E} :
    weaklyInwardSet X x ⊆ genInwardSet X x :=
  PaperLib.NormedSpace.weaklyInwardSet_subset_genInwardSet

/-- Generalized-inward distance drop: if $t \in \widetilde{I}_X(x)$ with $t \ne x$ in a metric
space $Y$, then for every $\varepsilon > 0$ there exists $z \in X \setminus \{x\}$ with
$(1 - \varepsilon)\, d(x, z) \le d(x, t) - d(z, t)$. -/
theorem genInward_dist_drop {Y : Type*} [MetricSpace Y] {X : Set Y} {x t : Y}
    (ht : t ∈ genInwardSet X x) (htx : t ≠ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ X, z ≠ x ∧ (1 - ε) * dist x z ≤ dist x t - dist z t :=
  exists_ne_dist_le_sub_of_mem_genInwardSet ht htx hε

/-- Nearest-point generalized-inward distance drop: if $t \in C \cap \widetilde{I}_X(x)$ with
$t \ne x$ attains $d(x, t) = d(x, C)$, then for every $\varepsilon > 0$ there exists
$z \in X \setminus \{x\}$ with $(1 - \varepsilon)\, d(x, z) \le d(x, C) - d(z, C)$.
Dropping $X \subseteq C$ strictly generalizes the second part of the source lemma (which is
applied with $C = F(x)$ where $X \subseteq C$ need not hold), while `htx : t ≠ x` repairs the
degenerate $t = x$ case. -/
theorem genInward_nearest_infDist_drop {Y : Type*} [MetricSpace Y] {X C : Set Y} {x t : Y}
    (ht : t ∈ genInwardSet X x) (htx : t ≠ x) (htC : t ∈ C) (hmin : dist x t = infDist x C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ X, z ≠ x ∧ (1 - ε) * dist x z ≤ infDist x C - infDist z C :=
  exists_ne_dist_le_sub_infDist_of_mem_genInwardSet ht htx htC hmin hε

/-- Counterexample showing that without $t \ne x$, both distance-drop inequalities fail at
$t = x = 0 \in [0, 1] \cap \widetilde{I}_{[0, 1]}(0)$ even for the non-degenerate interval
$X = C = [0, 1] \subseteq \mathbb{R}$ and $\varepsilon = 1 / 2$. -/
theorem lemma35_at_self_counterexample :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1) ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ genInwardSet (Set.Icc (0 : ℝ) 1) 0 ∧
    dist (0 : ℝ) 0 = infDist (0 : ℝ) (Set.Icc (0 : ℝ) 1) ∧
    (¬ ∃ z ∈ Set.Icc (0 : ℝ) 1, z ≠ 0 ∧
      (1 - (1 / 2 : ℝ)) * dist 0 z ≤ dist (0 : ℝ) 0 - dist z 0) ∧
    (¬ ∃ z ∈ Set.Icc (0 : ℝ) 1, z ≠ 0 ∧
      (1 - (1 / 2 : ℝ)) * dist 0 z ≤
        infDist (0 : ℝ) (Set.Icc (0 : ℝ) 1) - infDist z (Set.Icc (0 : ℝ) 1)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, h0⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  refine ⟨hnt, h0, Subset.rfl, ⟨h0, subset_genInwardSet h0⟩, ?_, ?_, ?_⟩
  · rw [dist_self, infDist_zero_of_mem h0]
  · rintro ⟨z, -, hz0, hle⟩
    have hpos : 0 < dist (0 : ℝ) z := dist_pos.mpr hz0.symm
    rw [dist_self, dist_comm z 0] at hle
    linarith
  · rintro ⟨z, hz, hz0, hle⟩
    have hpos : 0 < dist (0 : ℝ) z := dist_pos.mpr hz0.symm
    rw [infDist_zero_of_mem h0, infDist_zero_of_mem hz] at hle
    linarith

end InwardInclusionAndLemma35

/-! ### Nearest-Point Generalized Inward and Normed Inward Theorems (Theorems 3.6 and 3.7) -/

section NearestInwardTheorems

/-- On a nonempty complete subset $X \subseteq Y$ of a metric space, if
$F : X \to \mathcal{P}(Y)$ is an $\alpha$-contraction (not necessarily closed-valued) such
that each $x \in X$ has a nearest point $t \in F(x)$ belonging to $\widetilde{I}_X(x)$, then for
every $\varepsilon > 0$ the infimum-distance step inequality holds and $F$ admits a fixed point
$x \in X$ with $(x : Y) \in F(x)$. -/
theorem exists_fixedPt_genInward_nearest_th36 {Y : Type*} [MetricSpace Y]
    {X : Set Y} [CompleteSpace X] [Nonempty X] {α : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F)
    (hnearest : ∀ x : X, ∃ t ∈ F x,
      dist (x : Y) t = infDist (x : Y) (F x) ∧ t ∈ genInwardSet X (x : Y)) :
    (∀ ε > 0, ∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, z ≠ x ∧
        (1 - α - ε) * dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z)) ∧
    ∃ x : X, (x : Y) ∈ F x := by
  have hco15 : ∀ {ε : ℝ}, 0 < ε → ∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, z ≠ x ∧
        (1 - α - ε) * dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z) := by
    intro ε hε x hx
    obtain ⟨t, htFx, hmin, htin⟩ := hnearest x
    have htx : t ≠ (x : Y) := fun h ↦ hx (h ▸ htFx)
    obtain ⟨z, hzX, hzx, hdrop⟩ := genInward_nearest_infDist_drop htin htx htFx hmin hε
    let z' : X := ⟨z, hzX⟩
    have hz'x : z' ≠ x := fun h ↦ hzx (congrArg Subtype.val h)
    have hlip : infDist (z' : Y) (F z') ≤ infDist (z' : Y) (F x) + α * dist z' x :=
      hF.isHausdorffLipschitzMap.infDist_le_infDist_add_mul (z' : Y) x z'
    have hdist_eq : dist (z' : Y) x = dist x z' := by
      rw [Subtype.dist_eq, dist_comm]
    have hsub_dist : dist (↑x) z = dist x ⟨z, hzX⟩ := rfl
    refine ⟨z', hz'x, ?_⟩
    dsimp [z'] at *
    rw [dist_comm] at hlip
    rw [hsub_dist] at hdrop
    linarith [show (1 - α - ε) * dist x ⟨z, hzX⟩ =
      (1 - ε) * dist x ⟨z, hzX⟩ - α * dist x ⟨z, hzX⟩ by ring]
  have hε₀ : (0 : ℝ) < (1 - α) / 2 := half_pos (sub_pos.mpr hF.lt_one)
  have hαε₀ : α + (1 - α) / 2 < 1 := by linarith [hF.lt_one]
  obtain ⟨_, hfix⟩ := exists_fixedPt_of_isAlphaContractionMap_co14 hF hαε₀ fun x hx ↦ by
    obtain ⟨t, htFx, hmin, htin⟩ := hnearest x
    have htx : t ≠ (x : Y) := fun h ↦ hx (h ▸ htFx)
    obtain ⟨z, hzX, hzx, hdrop⟩ := genInward_nearest_infDist_drop htin htx htFx hmin hε₀
    exact ⟨⟨z, hzX⟩, fun h ↦ hzx (congrArg Subtype.val h), hdrop⟩
  exact ⟨fun ε hε ↦ hco15 hε, hfix⟩

/-- On a nonempty complete subset $X \subseteq E$ of a real normed space, if
$F : X \to \mathcal{P}(E)$ is an $\alpha$-contraction such that each $x \in X$ has a nearest
point $t \in F(x)$ belonging to the Halpern inward set $I_X(x)$, then the $\varepsilon = 0$
infimum-distance step inequality holds and $F$ admits a fixed point $x \in X$ with
$(x : E) \in F(x)$. -/
theorem exists_fixedPt_inward_nearest_normed_th37 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} [CompleteSpace X] [Nonempty X] {α : ℝ} {F : X → Set E}
    (hF : IsAlphaContractionMap α F)
    (hnearest : ∀ x : X, ∃ t ∈ F x,
      dist (x : E) t = infDist (x : E) (F x) ∧ t ∈ inwardSet X (x : E)) :
    (∀ x : X, (x : E) ∉ F x →
      ∃ z : X, z ≠ x ∧ (1 - α) * dist x z ≤ infDist (x : E) (F x) - infDist (z : E) (F z)) ∧
    ∃ x : X, (x : E) ∈ F x := by
  have hco15 : ∀ x : X, (x : E) ∉ F x →
      ∃ z : X, z ≠ x ∧ (1 - α) * dist x z ≤ infDist (x : E) (F x) - infDist (z : E) (F z) := by
    intro x hx
    obtain ⟨t, htFx, hmin, htin⟩ := hnearest x
    have htx : t ≠ (x : E) := fun h ↦ hx (h ▸ htFx)
    obtain ⟨z, hzX, hzx, hray⟩ := exists_ne_dist_sub_eq_of_mem_inwardSet htin htx
    let z' : X := ⟨z, hzX⟩
    have hz'x : z' ≠ x := fun h ↦ hzx (congrArg Subtype.val h)
    have hlip : infDist (z' : E) (F z') ≤ infDist (z' : E) (F x) + α * dist z' x :=
      hF.isHausdorffLipschitzMap.infDist_le_infDist_add_mul (z' : E) x z'
    have hzt : infDist (z' : E) (F x) ≤ dist (z' : E) t := infDist_le_dist_of_mem htFx
    have hdist_tz : dist t (z' : E) = dist t (x : E) - dist (z' : E) (x : E) := hray
    rw [dist_comm t (z' : E), dist_comm t (x : E), dist_comm (z' : E) (x : E)] at hdist_tz
    rw [dist_comm z' x] at hlip
    rw [← Subtype.dist_eq] at hdist_tz
    refine ⟨z', hz'x, ?_⟩
    linarith
  refine ⟨hco15, ?_⟩
  have hlsc : LowerSemicontinuous (fun x : X ↦ infDist (x : E) (F x)) :=
    lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous
      hF.nonempty (Or.inr hF.isHausdorffContinuous)
  exact exists_mem_of_forall_notMem_exists_ne_mul_dist_le_infDist_sub
    (sub_pos.mpr hF.lt_one) hlsc hco15

end NearestInwardTheorems

/-! ### Graph-Level Contraction Theorem and Closed-Valued Inward Theorems (3.9, 3.10, 3.11) -/

section GraphAndClosedInwardTheorems

private lemma exists_mem_graph_dist_lt_of_isAlphaContractionMap {X Y : Type*}
    [MetricSpace X] [PseudoMetricSpace Y] {α ε ε₁ : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) (hε₁ : ε₁ < ε) {x z : X} (hzx : z ≠ x)
    {t : Y} (ht : t ∈ F x) :
    ∃ v ∈ F z, dist t v < (α + ε - ε₁) * dist x z := by
  have hfin : hausdorffEDist (F x) (F z) ≠ ⊤ := by
    rw [hausdorffEDist_comm]
    exact hF.hausdorffEDist_ne_top z x
  have hdxz_pos : 0 < dist x z := dist_pos.mpr hzx.symm
  have hdiff_pos : 0 < (ε - ε₁) * dist x z := mul_pos (sub_pos.mpr hε₁) hdxz_pos
  have hdist_lt : hausdorffDist (F x) (F z) < (α + ε - ε₁) * dist x z := by
    calc
      hausdorffDist (F x) (F z) = hausdorffDist (F z) (F x) := hausdorffDist_comm
      _ ≤ α * dist z x := hF.hausdorffDist_le z x
      _ = α * dist x z := by rw [dist_comm]
      _ < (α + ε - ε₁) * dist x z := by linarith
  have hpos : 0 < (α + ε - ε₁) * dist x z := lt_of_le_of_lt hausdorffDist_nonneg hdist_lt
  have hedist_lt : hausdorffEDist (F x) (F z) < ENNReal.ofReal ((α + ε - ε₁) * dist x z) := by
    rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos.le]
    exact hdist_lt
  obtain ⟨v, hvFz, htv⟩ := exists_edist_lt_of_hausdorffEDist_lt ht hedist_lt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hpos] at htv
  exact ⟨v, hvFz, htv⟩

private lemma exists_fixedPt_of_co18_on_closed_graph {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {X : Set Y} (hX : IsClosed X) [Nonempty X] {α ε : ℝ}
    {F : X → Set Y} (hcl : ∀ x : X, IsClosed (F x)) (hF : IsAlphaContractionMap α F)
    (hαε : α + ε < 1)
    (hco18 : ∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
      ∃ z : X, z ≠ x ∧ ∃ v ∈ F z,
        (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v ∧
        (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v)) :
    ∃ x : X, (x : Y) ∈ F x := by
  have : CompleteSpace X := hX.completeSpace_coe
  let G : Set (X × Y) := {p : X × Y | p.2 ∈ F p.1}
  have hG_closed : IsClosed G := hF.isHausdorffContinuous.isClosed_graph hcl hF.nonempty
  have : CompleteSpace G := hG_closed.completeSpace_coe
  let ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨t₀, ht₀⟩ := hF.nonempty x₀
  have : Nonempty G := ⟨⟨(x₀, t₀), ht₀⟩⟩
  let φ : G → ℝ := fun p ↦ dist (p.1.1 : Y) p.1.2
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).dist
      (continuous_snd.comp continuous_subtype_val)
  have hφ_lsc : LowerSemicontinuous φ := hφ_cont.lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  let k : ℝ := max (α + ε) 1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc_pos : 0 < (1 - α - ε) / k := div_pos (by linarith) hk_pos
  by_contra! hno
  have hstep : ∀ p : G, p ∉ (∅ : Set G) →
      ∃ q : G, q ≠ p ∧ ((1 - α - ε) / k) * dist p q ≤ φ p - φ q := by
    intro p _
    obtain ⟨z, hzx, v, hvFz, h1, h2⟩ := hco18 p.1.1 (hno p.1.1) p.1.2 p.2
    let q : G := ⟨(z, v), hvFz⟩
    have hqp : q ≠ p := fun h ↦ hzx (congrArg (fun r : G ↦ r.1.1) h)
    have hdrop_pos : 0 < φ p - φ q := by
      have hpos1 : 0 < (1 - α - ε) * dist p.1.1 z :=
        mul_pos (by linarith) (dist_pos.mpr hzx.symm)
      exact lt_of_lt_of_le hpos1 h1
    have hle_fst : (1 - α - ε) * dist p.1.1 q.1.1 ≤ k * (φ p - φ q) := by
      calc
        (1 - α - ε) * dist p.1.1 q.1.1 ≤ φ p - φ q := h1
        _ = 1 * (φ p - φ q) := (one_mul _).symm
        _ ≤ k * (φ p - φ q) := mul_le_mul_of_nonneg_right (le_max_right _ _) hdrop_pos.le
    have hle_snd : (1 - α - ε) * dist p.1.2 q.1.2 ≤ k * (φ p - φ q) := by
      calc
        (1 - α - ε) * dist p.1.2 q.1.2 ≤ (α + ε) * (φ p - φ q) := h2
        _ ≤ k * (φ p - φ q) := mul_le_mul_of_nonneg_right (le_max_left _ _) hdrop_pos.le
    have hdist_pq : dist p q = max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) := rfl
    have hmul_max : (1 - α - ε) * dist p q ≤ k * (φ p - φ q) := by
      rw [hdist_pq, mul_max_of_nonneg _ _ (by linarith)]
      exact max_le hle_fst hle_snd
    refine ⟨q, hqp, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    linarith
  obtain ⟨p, hp⟩ := exists_mem_of_forall_notMem_exists_ne_mul_dist_le_sub
    (ι := id) (F := fun _ ↦ (∅ : Set G)) hc_pos hφ_lsc hφ_bdd hstep
  exact hp

/-- On a nonempty closed subset $X \subseteq Y$ of a complete metric space, if
$F : X \to \mathcal{P}(Y)$ is a closed-valued $\alpha$-contraction with
$\alpha + \varepsilon < 1$ and every $(x, t) \in \mathrm{graph}(F)$ with $x \notin F(x)$
admits $z \ne x$ with $(1 - \varepsilon_1) d(x, z) \le d(x, t) - d(z, t)$ for some
$\varepsilon_1 \in (0, \varepsilon)$, then the coupled step bounds hold with $v \in F(z)$ and
$F$ admits a fixed point $x \in X$ with $(x : Y) \in F(x)$. -/
theorem exists_fixedPt_of_isAlphaContractionMap_co17_th39 {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {X : Set Y} (hX : IsClosed X) [Nonempty X] {α ε ε₁ : ℝ}
    {F : X → Set Y} (hcl : ∀ x : X, IsClosed (F x)) (hF : IsAlphaContractionMap α F)
    (hαε : α + ε < 1) (hε₁ : ε₁ ∈ Set.Ioo 0 ε)
    (hco17 : ∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
      ∃ z : X, z ≠ x ∧ (1 - ε₁) * dist x z ≤ dist (x : Y) t - dist (z : Y) t) :
    (∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
      ∃ z : X, z ≠ x ∧ ∃ v ∈ F z,
        (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v ∧
        (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) ∧
        (1 - α - ε) * max (dist x z) (dist t v / (α + ε)) ≤
          dist (x : Y) t - dist (z : Y) v) ∧
    ∃ x : X, (x : Y) ∈ F x := by
  have hco18_pair : ∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
      ∃ z : X, z ≠ x ∧ ∃ v ∈ F z,
        (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v ∧
        (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) := by
    intro x hx t ht
    obtain ⟨z, hzx, hdrop⟩ := hco17 x hx t ht
    obtain ⟨v, hvFz, htv⟩ := exists_mem_graph_dist_lt_of_isAlphaContractionMap hF hε₁.2 hzx ht
    have htri : dist (z : Y) v ≤ dist (z : Y) t + dist t v := dist_triangle _ _ _
    have h1 : (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v := by linarith
    have hdxz_pos : 0 < dist x z := dist_pos.mpr hzx.symm
    have htv_le : dist t v ≤ (α + ε) * dist x z := by
      have : 0 ≤ ε₁ * dist x z := mul_nonneg hε₁.1.le hdxz_pos.le
      linarith
    have h2 : (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) := by
      have hαε_pos : 0 < α + ε := by
        have hpos_prod : 0 < (α + ε) * dist x z :=
          lt_of_le_of_lt (dist_nonneg (x := t) (y := v))
            (by linarith [mul_nonneg hε₁.1.le hdxz_pos.le])
        exact pos_of_mul_pos_left hpos_prod hdxz_pos.le
      calc
        (1 - α - ε) * dist t v ≤ (1 - α - ε) * ((α + ε) * dist x z) :=
          mul_le_mul_of_nonneg_left htv_le (by linarith)
        _ = (α + ε) * ((1 - α - ε) * dist x z) := by ring
        _ ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) :=
          mul_le_mul_of_nonneg_left h1 hαε_pos.le
    exact ⟨z, hzx, v, hvFz, h1, h2⟩
  refine ⟨?_, exists_fixedPt_of_co18_on_closed_graph hX hcl hF hαε hco18_pair⟩
  intro x hx t ht
  obtain ⟨z, hzx, v, hvFz, h1, h2⟩ := hco18_pair x hx t ht
  refine ⟨z, hzx, v, hvFz, h1, h2, ?_⟩
  have hdxz_pos : 0 < dist x z := dist_pos.mpr hzx.symm
  have hαε_pos : 0 < α + ε := by
    obtain ⟨v', _, htv'⟩ := exists_mem_graph_dist_lt_of_isAlphaContractionMap hF hε₁.2 hzx ht
    have hpos_prod : 0 < (α + ε) * dist x z :=
      lt_of_le_of_lt (dist_nonneg (x := t) (y := v'))
        (by linarith [mul_nonneg hε₁.1.le hdxz_pos.le])
    exact pos_of_mul_pos_left hpos_prod hdxz_pos.le
  have hdiv : (1 - α - ε) * (dist t v / (α + ε)) ≤ dist (x : Y) t - dist (z : Y) v := by
    rw [mul_div_assoc', div_le_iff₀ hαε_pos]
    linarith
  rw [mul_max_of_nonneg _ _ (by linarith)]
  exact max_le h1 hdiv

/-- On a nonempty closed subset $X \subseteq Y$ of a complete metric space, if
$F : X \to \mathcal{P}(Y)$ is a closed-valued $\alpha$-contraction such that
$F(x) \subseteq \widetilde{I}_X(x)$ for every $x \in X$, then for every $\varepsilon > 0$ with
$\alpha + \varepsilon < 1$ the coupled step bounds hold and $F$ admits a fixed point $x \in X$
with $(x : Y) \in F(x)$. -/
theorem exists_fixedPt_genInward_closed_th310 {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {X : Set Y} (hX : IsClosed X) [Nonempty X] {α : ℝ}
    {F : X → Set Y} (hcl : ∀ x : X, IsClosed (F x)) (hF : IsAlphaContractionMap α F)
    (hinward : ∀ x : X, F x ⊆ genInwardSet X (x : Y)) :
    (∀ ε > 0, α + ε < 1 → ∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
      ∃ z : X, z ≠ x ∧ ∃ v ∈ F z,
        (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v ∧
        (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) ∧
        (1 - α - ε) * max (dist x z) (dist t v / (α + ε)) ≤
          dist (x : Y) t - dist (z : Y) v) ∧
    ∃ x : X, (x : Y) ∈ F x := by
  have hstep : ∀ {ε : ℝ}, 0 < ε → α + ε < 1 →
      (∀ x : X, (x : Y) ∉ F x → ∀ t ∈ F x,
        ∃ z : X, z ≠ x ∧ ∃ v ∈ F z,
          (1 - α - ε) * dist x z ≤ dist (x : Y) t - dist (z : Y) v ∧
          (1 - α - ε) * dist t v ≤ (α + ε) * (dist (x : Y) t - dist (z : Y) v) ∧
          (1 - α - ε) * max (dist x z) (dist t v / (α + ε)) ≤
            dist (x : Y) t - dist (z : Y) v) ∧
      ∃ x : X, (x : Y) ∈ F x := by
    intro ε hε hαε
    refine exists_fixedPt_of_isAlphaContractionMap_co17_th39 hX hcl hF hαε
      ⟨half_pos hε, half_lt_self hε⟩ fun x hx t ht ↦ ?_
    have htx : t ≠ (x : Y) := fun h ↦ hx (h ▸ ht)
    obtain ⟨z, hzX, hzx, hdrop⟩ := genInward_dist_drop (hinward x ht) htx (half_pos hε)
    let z' : X := ⟨z, hzX⟩
    have hz'x : z' ≠ x := fun h ↦ hzx (congrArg Subtype.val h)
    exact ⟨z', hz'x, hdrop⟩
  obtain ⟨_, hfix⟩ := hstep (half_pos (sub_pos.mpr hF.lt_one)) (by linarith [hF.lt_one])
  exact ⟨fun ε hε hαε ↦ (hstep hε hαε).1, hfix⟩

/-- Starting from any point $(x_0, t_0) \in \mathrm{graph}(F)$ of a closed-valued
generalized-inward $\alpha$-contraction on a closed subset $X \subseteq Y$ of a complete metric
space, for any $\varepsilon > 0$ with $\alpha + \varepsilon < 1$ there exist convergent sequences
$(x_n)_{n \in \mathbb{N}}$ in $X$ and $(t_n)_{n \in \mathbb{N}}$ in $Y$ with $x_0, t_0$ as
initial terms, $t_n \in F(x_n)$, $x_n \to x$, $t_n \to t$, $(x : Y) \in F(x)$, $t \in F(x)$, and
$(1 - \alpha - \varepsilon)\, d(x_n, x_{n+1}) \le d(x_n, t_n) - d(x_{n+1}, t_{n+1})$ for all
$n \in \mathbb{N}$. -/
theorem exists_convergent_sequences_from_genInward_cor311 {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {X : Set Y} (hX : IsClosed X) {α ε : ℝ}
    {F : X → Set Y} (hcl : ∀ x : X, IsClosed (F x)) (hF : IsAlphaContractionMap α F)
    (hinward : ∀ x : X, F x ⊆ genInwardSet X (x : Y)) (hε : 0 < ε) (hαε : α + ε < 1)
    (x₀ : X) (t₀ : Y) (ht₀ : t₀ ∈ F x₀) :
    ∃ (x : X) (t : Y) (x_n : ℕ → X) (t_n : ℕ → Y),
      x_n 0 = x₀ ∧ t_n 0 = t₀ ∧
      (∀ n, t_n n ∈ F (x_n n)) ∧
      Tendsto x_n atTop (𝓝 x) ∧ Tendsto t_n atTop (𝓝 t) ∧
      (x : Y) ∈ F x ∧ t ∈ F x ∧
      ∀ n, (1 - α - ε) * dist (x_n n) (x_n (n + 1)) ≤
        dist (x_n n : Y) (t_n n) - dist (x_n (n + 1) : Y) (t_n (n + 1)) := by
  if hx₀ : (x₀ : Y) ∈ F x₀ then
    refine ⟨x₀, t₀, fun _ ↦ x₀, fun _ ↦ t₀, rfl, rfl, fun _ ↦ ht₀,
      tendsto_const_nhds, tendsto_const_nhds, hx₀, ht₀, fun _ ↦ ?_⟩
    simp
  else
    have : Nonempty X := ⟨x₀⟩
    have : CompleteSpace X := hX.completeSpace_coe
    let G : Set (X × Y) := {p : X × Y | p.2 ∈ F p.1}
    have hG_closed : IsClosed G := hF.isHausdorffContinuous.isClosed_graph hcl hF.nonempty
    have : CompleteSpace G := hG_closed.completeSpace_coe
    let φ : G → ℝ := fun p ↦ dist (p.1.1 : Y) p.1.2
    have hφ_cont : Continuous φ :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).dist
        (continuous_snd.comp continuous_subtype_val)
    let c : ℝ := 1 - α - ε
    have hc_pos : 0 < c := by linarith
    have hco18 := (exists_fixedPt_genInward_closed_th310 hX hcl hF hinward).1 ε hε hαε
    have hgraph_step : ∀ p : G, (p.1.1 : Y) ∉ F p.1.1 →
        ∃ q : G, q ≠ p ∧ c * dist p q ≤ φ p - φ q := by
      intro p hp
      obtain ⟨z, hzx, v, hvFz, h1, h2, -⟩ := hco18 p.1.1 hp p.1.2 p.2
      let q : G := ⟨(z, v), hvFz⟩
      have hqp : q ≠ p := fun h ↦ hzx (congrArg (fun r : G ↦ r.1.1) h)
      have hdrop_pos : 0 < φ p - φ q :=
        lt_of_lt_of_le (mul_pos hc_pos (dist_pos.mpr hzx.symm)) h1
      have hle_snd : c * dist p.1.2 q.1.2 ≤ φ p - φ q := by
        calc
          c * dist p.1.2 q.1.2 ≤ (α + ε) * (φ p - φ q) := h2
          _ ≤ 1 * (φ p - φ q) := mul_le_mul_of_nonneg_right hαε.le hdrop_pos.le
          _ = φ p - φ q := one_mul _
      refine ⟨q, hqp, ?_⟩
      change c * max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) ≤ φ p - φ q
      rw [mul_max_of_nonneg _ _ hc_pos.le]
      exact max_le h1 hle_snd
    let p₀ : G := ⟨(x₀, t₀), ht₀⟩
    let S : Set (Set G) :=
      {A : Set G | p₀ ∈ A ∧ ∀ p ∈ A, ∀ q ∈ A, c * dist p q ≤ |φ p - φ q|}
    have hp₀S : ({p₀} : Set G) ∈ S := by
      refine ⟨mem_singleton p₀, fun p hp q hq ↦ ?_⟩
      rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq, dist_self, mul_zero, sub_self, abs_zero]
    obtain ⟨A, hp₀A_sub, hAmax⟩ := zorn_subset_nonempty S (fun C hCS hchain hCne ↦ by
      refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun B hB ↦ subset_sUnion_of_mem hB⟩
      · obtain ⟨B, hB⟩ := hCne
        exact mem_sUnion.mpr ⟨B, hB, (hCS hB).1⟩
      · intro p hp q hq
        obtain ⟨B₁, hB₁, hp₁⟩ := mem_sUnion.mp hp
        obtain ⟨B₂, hB₂, hq₂⟩ := mem_sUnion.mp hq
        rcases hchain.total hB₁ hB₂ with h12 | h21
        · exact (hCS hB₂).2 p (h12 hp₁) q hq₂
        · exact (hCS hB₁).2 p hp₁ q (h21 hq₂)) {p₀} hp₀S
    have hp₀A : p₀ ∈ A := hp₀A_sub (mem_singleton p₀)
    have hA_mem : A ∈ S := hAmax.prop
    let γ : ℝ := sInf (φ '' A)
    have hφA_ne : (φ '' A).Nonempty := ⟨φ p₀, p₀, hp₀A, rfl⟩
    have hφA_bdd : BddBelow (φ '' A) := ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩
    have hγ_le : ∀ p ∈ A, γ ≤ φ p := fun p hp ↦ csInf_le hφA_bdd ⟨p, hp, rfl⟩
    have hmin_fix : ∀ p ∈ A, φ p = γ → (p.1.1 : Y) ∈ F p.1.1 := by
      intro p hpA hφp
      by_contra hp_not
      obtain ⟨q, hqp, hstep⟩ := hgraph_step p hp_not
      have hq_lt : φ q < γ := by
        have hpos : 0 < c * dist p q := mul_pos hc_pos (dist_pos.mpr hqp.symm)
        linarith
      have h_ins_S : insert q A ∈ S := by
        refine ⟨mem_insert_of_mem q hp₀A, fun r hr s hs ↦ ?_⟩
        have hle_rq : ∀ u ∈ A, c * dist u q ≤ |φ u - φ q| := fun u huA ↦ by
          have hup : c * dist u p ≤ φ u - φ p := by
            have h1 := hA_mem.2 u huA p hpA
            rwa [abs_of_nonneg (sub_nonneg.mpr (hφp ▸ hγ_le u huA))] at h1
          have htri : dist u q ≤ dist u p + dist p q := dist_triangle u p q
          have hmul : c * dist u q ≤ φ u - φ q := by
            have := mul_le_mul_of_nonneg_left htri hc_pos.le
            linarith
          exact hmul.trans (le_abs_self _)
        rcases mem_insert_iff.mp hr with rfl | hrA <;> rcases mem_insert_iff.mp hs with rfl | hsA
        · simp
        · rw [dist_comm, abs_sub_comm]
          exact hle_rq s hsA
        · exact hle_rq r hrA
        · exact hA_mem.2 r hrA s hsA
      have hqA : q ∈ A := hAmax.le_of_ge h_ins_S (subset_insert q A) (mem_insert q A)
      exact not_lt_of_ge (hγ_le q hqA) hq_lt
    by_cases hcase : ∃ p ∈ A, φ p = γ
    · obtain ⟨p, hpA, hφp⟩ := hcase
      have hp_fix : (p.1.1 : Y) ∈ F p.1.1 := hmin_fix p hpA hφp
      let x_n : ℕ → X := fun n ↦ if n = 0 then p₀.1.1 else p.1.1
      let t_n : ℕ → Y := fun n ↦ if n = 0 then p₀.1.2 else p.1.2
      refine ⟨p.1.1, p.1.2, x_n, t_n, rfl, rfl, fun n ↦ ?_, ?_, ?_, hp_fix, p.2, fun n ↦ ?_⟩
      · cases n with
        | zero => exact p₀.2
        | succ _ => exact p.2
      · exact tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by simp [x_n, Nat.ne_of_gt hn]⟩)
      · exact tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by simp [t_n, Nat.ne_of_gt hn]⟩)
      · cases n with
        | zero =>
          simp only [x_n, t_n, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          have h0p : c * dist p₀ p ≤ φ p₀ - φ p := by
            have h1 := hA_mem.2 p₀ hp₀A p hpA
            rwa [abs_of_nonneg (sub_nonneg.mpr (hφp ▸ hγ_le p₀ hp₀A))] at h1
          have hfst : dist p₀.1.1 p.1.1 ≤ dist p₀ p := le_max_left _ _
          exact (mul_le_mul_of_nonneg_left hfst hc_pos.le).trans h0p
        | succ _ =>
          simp [x_n, t_n]
    · have hstrict : ∀ p ∈ A, γ < φ p := fun p hpA ↦
        lt_of_le_of_ne (hγ_le p hpA) fun h ↦ hcase ⟨p, hpA, h.symm⟩
      have hnext : ∀ (n : ℕ) (p : A),
          ∃ q : A, φ q.1 < min (φ p.1) (γ + 1 / ((n : ℝ) + 1)) := by
        intro n p
        have hmin_gt : γ < min (φ p.1) (γ + 1 / ((n : ℝ) + 1)) :=
          lt_min (hstrict p.1 p.2)
            (by linarith [one_div_pos.mpr (Nat.cast_add_one_pos (α := ℝ) n)])
        obtain ⟨y, ⟨q, hqA, rfl⟩, hy⟩ := (csInf_lt_iff hφA_bdd hφA_ne).mp hmin_gt
        exact ⟨⟨q, hqA⟩, hy⟩
      let seq : ℕ → A := Nat.rec ⟨p₀, hp₀A⟩ fun n p ↦ Classical.choose (hnext n p)
      let p_n : ℕ → G := fun n ↦ (seq n).1
      have hp_mem : ∀ n, p_n n ∈ A := fun n ↦ (seq n).2
      have hp_step_lt : ∀ n, φ (p_n (n + 1)) < min (φ (p_n n)) (γ + 1 / ((n : ℝ) + 1)) :=
        fun n ↦ Classical.choose_spec (hnext n (seq n))
      have hφ_tendsto : Tendsto (fun n ↦ φ (p_n n)) atTop (𝓝 γ) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have hupper : Tendsto (fun n : ℕ ↦ γ + 1 / ((n : ℝ) + 1)) atTop (𝓝 γ) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Filter.Eventually.of_forall fun n ↦ hγ_le (p_n (n + 1)) (hp_mem (n + 1)))
          (Filter.Eventually.of_forall fun n ↦ (hp_step_lt n).le.trans (min_le_right _ _))
      have hp_cauchy : CauchySeq p_n := by
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        obtain ⟨N, hN⟩ :=
          Metric.cauchySeq_iff.mp hφ_tendsto.cauchySeq (c * δ) (mul_pos hc_pos hδ)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hφ_dist : |φ (p_n m) - φ (p_n n)| < c * δ := by
          simpa [Real.dist_eq] using hN m hm n hn
        have hmul : c * dist (p_n m) (p_n n) < c * δ :=
          lt_of_le_of_lt (hA_mem.2 (p_n m) (hp_mem m) (p_n n) (hp_mem n)) hφ_dist
        exact lt_of_mul_lt_mul_left hmul hc_pos.le
      obtain ⟨p_lim, hp_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
      have hφ_lim : φ p_lim = γ :=
        tendsto_nhds_unique (hφ_cont.continuousAt.tendsto.comp hp_lim) hφ_tendsto
      have hp_lim_A : p_lim ∈ A := by
        have h_ins_S : insert p_lim A ∈ S := by
          refine ⟨mem_insert_of_mem p_lim hp₀A, fun r hr s hs ↦ ?_⟩
          have hle_lim : ∀ u ∈ A, c * dist u p_lim ≤ |φ u - φ p_lim| := fun u huA ↦ by
            have hL : Tendsto (fun n ↦ c * dist u (p_n n)) atTop (𝓝 (c * dist u p_lim)) :=
              tendsto_const_nhds.mul
                ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hp_lim)
            have hR : Tendsto (fun n ↦ |φ u - φ (p_n n)|) atTop (𝓝 |φ u - φ p_lim|) :=
              ((continuous_const.sub hφ_cont).abs.continuousAt.tendsto).comp hp_lim
            exact le_of_tendsto_of_tendsto hL hR
              (Filter.Eventually.of_forall fun n ↦ hA_mem.2 u huA (p_n n) (hp_mem n))
          rcases mem_insert_iff.mp hr with rfl | hrA <;> rcases mem_insert_iff.mp hs with rfl | hsA
          · simp
          · rw [dist_comm, abs_sub_comm]
            exact hle_lim s hsA
          · exact hle_lim r hrA
          · exact hA_mem.2 r hrA s hsA
        exact hAmax.le_of_ge h_ins_S (subset_insert p_lim A) (mem_insert p_lim A)
      have hp_lim_fix : (p_lim.1.1 : Y) ∈ F p_lim.1.1 := hmin_fix p_lim hp_lim_A hφ_lim
      refine ⟨p_lim.1.1, p_lim.1.2, fun n ↦ (p_n n).1.1, fun n ↦ (p_n n).1.2, rfl, rfl,
        fun n ↦ (p_n n).2,
        (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hp_lim,
        (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hp_lim,
        hp_lim_fix, p_lim.2, fun n ↦ ?_⟩
      have hstep_le : c * dist (p_n n) (p_n (n + 1)) ≤ φ (p_n n) - φ (p_n (n + 1)) := by
        have h1 := hA_mem.2 (p_n n) (hp_mem n) (p_n (n + 1)) (hp_mem (n + 1))
        have hlt : φ (p_n (n + 1)) ≤ φ (p_n n) := (hp_step_lt n).le.trans (min_le_left _ _)
        rwa [abs_of_nonneg (sub_nonneg.mpr hlt)] at h1
      have hfst : dist (p_n n).1.1 (p_n (n + 1)).1.1 ≤ dist (p_n n) (p_n (n + 1)) := le_max_left _ _
      exact (mul_le_mul_of_nonneg_left hfst hc_pos.le).trans hstep_le

/-- For a closed-valued generalized-inward $\alpha$-contraction on a nonempty closed subset
$X \subseteq Y$ of a complete metric space and any $\varepsilon > 0$ with
$\alpha + \varepsilon < 1$, there exist convergent sequences $(x_n)_{n \in \mathbb{N}}$ in $X$ and
$(t_n)_{n \in \mathbb{N}}$ in $Y$ with $t_n \in F(x_n)$, $x_n \to x$, $t_n \to t$,
$(x : Y) \in F(x)$, $t \in F(x)$, and
$(1 - \alpha - \varepsilon)\, d(x_n, x_{n+1}) \le d(x_n, t_n) - d(x_{n+1}, t_{n+1})$ for all $n$. -/
theorem exists_convergent_sequences_genInward_cor311 {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {X : Set Y} (hX : IsClosed X) [Nonempty X] {α ε : ℝ}
    {F : X → Set Y} (hcl : ∀ x : X, IsClosed (F x)) (hF : IsAlphaContractionMap α F)
    (hinward : ∀ x : X, F x ⊆ genInwardSet X (x : Y)) (hε : 0 < ε) (hαε : α + ε < 1) :
    ∃ (x : X) (t : Y) (x_n : ℕ → X) (t_n : ℕ → Y),
      (∀ n, t_n n ∈ F (x_n n)) ∧
      Tendsto x_n atTop (𝓝 x) ∧ Tendsto t_n atTop (𝓝 t) ∧
      (x : Y) ∈ F x ∧ t ∈ F x ∧
      ∀ n, (1 - α - ε) * dist (x_n n) (x_n (n + 1)) ≤
        dist (x_n n : Y) (t_n n) - dist (x_n (n + 1) : Y) (t_n (n + 1)) := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨t₀, ht₀⟩ := hF.nonempty x₀
  obtain ⟨x, t, x_n, t_n, -, -, hmem, hx, ht, hfix, htf, hstep⟩ :=
    exists_convergent_sequences_from_genInward_cor311 hX hcl hF hinward hε hαε x₀ t₀ ht₀
  exact ⟨x, t, x_n, t_n, hmem, hx, ht, hfix, htf, hstep⟩

/-- Closed-valued $(1/3)$-contraction on $X = \{0, 3\} \subseteq \mathbb{R}$ sending
$0 \mapsto \{2\}$ and $3 \mapsto \{1\}$, used to refute the literal $v \in F(x)$ form of
`(co18)`. -/
noncomputable def co18CounterexampleMap (x : ({0, 3} : Set ℝ)) : Set ℝ :=
  if (x : ℝ) = 0 then {2} else {1}

/-- Definitional unfolding of `co18CounterexampleMap`. -/
lemma co18CounterexampleMap_def (x : ({0, 3} : Set ℝ)) :
    co18CounterexampleMap x = if (x : ℝ) = 0 then {2} else {1} :=
  rfl

/-- Counterexample showing that the literal $v \in F(x)$ version of `(co18)` does not imply the
existence of a fixed point even for a closed-valued $(1 / 3)$-contraction on the closed
nontrivial set $X = \{0, 3\} \subseteq \mathbb{R}$ with $\varepsilon = 1 / 2$. -/
theorem co18_literal_counterexample :
    Nontrivial ({0, 3} : Set ℝ) ∧
    IsClosed ({0, 3} : Set ℝ) ∧
    (∀ x : ({0, 3} : Set ℝ), IsClosed (co18CounterexampleMap x)) ∧
    IsAlphaContractionMap (1 / 3 : ℝ) co18CounterexampleMap ∧
    (0 : ℝ) < 1 / 2 ∧
    (1 / 3 : ℝ) + 1 / 2 < 1 ∧
    (∀ (x : ({0, 3} : Set ℝ)) (t : ℝ), (x : ℝ) ∉ co18CounterexampleMap x →
      t ∈ co18CounterexampleMap x →
      ∃ z : ({0, 3} : Set ℝ), z ≠ x ∧ ∃ v ∈ co18CounterexampleMap x,
        (1 - (1 / 3 : ℝ) - 1 / 2) * max (dist x z) (dist t v / (1 / 3 + 1 / 2)) ≤
          dist (x : ℝ) t - dist (z : ℝ) v) ∧
    ¬ ∃ x : ({0, 3} : Set ℝ), (x : ℝ) ∈ co18CounterexampleMap x := by
  let p0 : ({0, 3} : Set ℝ) := ⟨0, mem_insert 0 {3}⟩
  let p3 : ({0, 3} : Set ℝ) := ⟨3, mem_insert_of_mem 0 (mem_singleton 3)⟩
  have hnt : Nontrivial ({0, 3} : Set ℝ) :=
    ⟨p0, p3, fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩
  have hX_closed : IsClosed ({0, 3} : Set ℝ) := (Set.toFinite ({0, 3} : Set ℝ)).isClosed
  have hcl : ∀ x : ({0, 3} : Set ℝ), IsClosed (co18CounterexampleMap x) := by
    intro x
    rw [co18CounterexampleMap_def]
    split_ifs <;> exact isClosed_singleton
  have hne : ∀ x : ({0, 3} : Set ℝ), (co18CounterexampleMap x).Nonempty := by
    intro x
    rw [co18CounterexampleMap_def]
    split_ifs <;> exact singleton_nonempty _
  have hF : IsAlphaContractionMap (1 / 3 : ℝ) co18CounterexampleMap := by
    refine ⟨by norm_num, hne, fun x y ↦ ?_⟩
    have hbound : hausdorffEDist (co18CounterexampleMap y) (co18CounterexampleMap x) ≤
        ENNReal.ofReal ((1 / 3 : ℝ) * dist y x) := by
      rcases x.2 with hx0 | hx3 <;> rcases y.2 with hy0 | hy3
      · have hxy : y = x := Subtype.ext (by rw [hy0, hx0])
        rw [hxy, hausdorffEDist_self]
        exact zero_le
      · have hFx : co18CounterexampleMap x = {2} := by simp [co18CounterexampleMap_def, hx0]
        have hFy : co18CounterexampleMap y = {1} := by
          have hy3' : (y : ℝ) = 3 := hy3
          simp [co18CounterexampleMap_def, hy3']
        have hdyx : dist y x = 3 := by
          have hy3' : (y : ℝ) = 3 := hy3
          rw [Subtype.dist_eq, hy3', hx0, Real.dist_eq]
          norm_num
        rw [hFy, hFx, hdyx]
        refine hausdorffEDist_le_of_mem_edist ?_ ?_ <;>
          (intro u hu; rw [mem_singleton_iff.mp hu]; refine ⟨_, rfl, ?_⟩
           rw [edist_dist, Real.dist_eq]; norm_num)
      · have hFx : co18CounterexampleMap x = {1} := by
          have hx3' : (x : ℝ) = 3 := hx3
          simp [co18CounterexampleMap_def, hx3']
        have hFy : co18CounterexampleMap y = {2} := by simp [co18CounterexampleMap_def, hy0]
        have hdyx : dist y x = 3 := by
          have hx3' : (x : ℝ) = 3 := hx3
          rw [Subtype.dist_eq, hy0, hx3', Real.dist_eq]
          norm_num
        rw [hFy, hFx, hdyx]
        refine hausdorffEDist_le_of_mem_edist ?_ ?_ <;>
          (intro u hu; rw [mem_singleton_iff.mp hu]; refine ⟨_, rfl, ?_⟩
           rw [edist_dist, Real.dist_eq]; norm_num)
      · have hx3' : (x : ℝ) = 3 := hx3
        have hy3' : (y : ℝ) = 3 := hy3
        have hxy : y = x := Subtype.ext (by rw [hy3', hx3'])
        rw [hxy, hausdorffEDist_self]
        exact zero_le
    have hfin : hausdorffEDist (co18CounterexampleMap y) (co18CounterexampleMap x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
    refine ⟨hfin, ?_⟩
    change (hausdorffEDist (co18CounterexampleMap y) (co18CounterexampleMap x)).toReal ≤
      (1 / 3 : ℝ) * dist y x
    rw [← ENNReal.toReal_ofReal (mul_nonneg (by norm_num) dist_nonneg)]
    exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hbound
  have hco18_lit : ∀ (x : ({0, 3} : Set ℝ)) (t : ℝ), (x : ℝ) ∉ co18CounterexampleMap x →
      t ∈ co18CounterexampleMap x →
      ∃ z : ({0, 3} : Set ℝ), z ≠ x ∧ ∃ v ∈ co18CounterexampleMap x,
        (1 - (1 / 3 : ℝ) - 1 / 2) * max (dist x z) (dist t v / (1 / 3 + 1 / 2)) ≤
          dist (x : ℝ) t - dist (z : ℝ) v := by
    intro x t _ ht
    rcases x.2 with hx0 | hx3
    · have ht2 : t = 2 := by simpa [co18CounterexampleMap_def, hx0] using ht
      refine ⟨p3, fun h ↦ by have := congrArg Subtype.val h; norm_num [p3, hx0] at this,
        2, by simp [co18CounterexampleMap_def, hx0], ?_⟩
      have hdxz : dist x p3 = 3 := by
        rw [Subtype.dist_eq, hx0]
        change dist (0 : ℝ) 3 = 3
        rw [Real.dist_eq]
        norm_num
      rw [hdxz, ht2, dist_self, zero_div, max_eq_left (by norm_num), hx0]
      change (1 - (1 / 3 : ℝ) - 1 / 2) * 3 ≤ dist (0 : ℝ) 2 - dist (3 : ℝ) 2
      rw [Real.dist_eq, Real.dist_eq]
      norm_num
    · have hx3' : (x : ℝ) = 3 := hx3
      have ht1 : t = 1 := by simpa [co18CounterexampleMap_def, hx3'] using ht
      refine ⟨p0, fun h ↦ by have := congrArg Subtype.val h; norm_num [p0, hx3'] at this,
        1, by simp [co18CounterexampleMap_def, hx3'], ?_⟩
      have hdxz : dist x p0 = 3 := by
        rw [Subtype.dist_eq, hx3']
        change dist (3 : ℝ) 0 = 3
        rw [Real.dist_eq]
        norm_num
      rw [hdxz, ht1, dist_self, zero_div, max_eq_left (by norm_num), hx3']
      change (1 - (1 / 3 : ℝ) - 1 / 2) * 3 ≤ dist (3 : ℝ) 1 - dist (0 : ℝ) 1
      rw [Real.dist_eq, Real.dist_eq]
      norm_num
  have hnofix : ¬ ∃ x : ({0, 3} : Set ℝ), (x : ℝ) ∈ co18CounterexampleMap x := by
    rintro ⟨x, hx⟩
    rcases x.2 with hx0 | hx3
    · simp [co18CounterexampleMap_def, hx0] at hx
    · have hx3' : (x : ℝ) = 3 := hx3
      simp [co18CounterexampleMap_def, hx3'] at hx
  exact ⟨hnt, hX_closed, hcl, hF, by norm_num, by norm_num, hco18_lit, hnofix⟩

end GraphAndClosedInwardTheorems

/-! ### Compact-Space Fixed-Point Theorem (Theorem 3.13) -/

section Theorem313

/-- On a nonempty compact subset $X \subseteq Y$ of a metric space, if
$x \mapsto d(x, F(x))$ is lower semicontinuous and every $x \in X$ with $(x : Y) \notin F(x)$
admits $z \in X$ with $d(z, F(z)) < d(x, F(x))$, then $F$ admits a fixed point $x \in X$ with
$(x : Y) \in F(x)$. This generalizes the source statement by omitting the implicitly assumed
nonempty-values condition $F(x) \ne \emptyset$, which is not needed in the compactness
argument. -/
theorem exists_fixedPt_compact_dist_drop_th313 {Y : Type*} [MetricSpace Y]
    {X : Set Y} (hX : IsCompact X) [Nonempty X] {F : X → Set Y}
    (hlsc : LowerSemicontinuous (fun x : X ↦ infDist (x : Y) (F x)))
    (hco21 : ∀ x : X, (x : Y) ∉ F x →
      ∃ z : X, infDist (z : Y) (F z) < infDist (x : Y) (F x)) :
    ∃ x : X, (x : Y) ∈ F x := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨x, -, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn Set.univ).exists_isMinOn Set.univ_nonempty isCompact_univ
  refine ⟨x, ?_⟩
  by_contra hx
  obtain ⟨z, hz⟩ := hco21 x hx
  exact not_lt_of_ge (hmin (mem_univ z)) hz

end Theorem313

/-! ### Non-Degenerate Witness on $X = [0, 1]$ Jointly Satisfying Theorems 3.6, 3.7, 3.10, 3.13 -/

section ConcreteWitness

/-- Non-degenerate set-valued correspondence $F(x) = [0, x / 2]$ on $X = [0, 1] \subseteq
\mathbb{R}$, jointly satisfying all hypotheses of Theorems 3.6, 3.7, 3.10, and 3.13. -/
noncomputable def halfIntervalCorrespondence (x : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  Set.Icc 0 ((x : ℝ) / 2)

/-- Definitional unfolding of `halfIntervalCorrespondence`. -/
lemma halfIntervalCorrespondence_def (x : Set.Icc (0 : ℝ) 1) :
    halfIntervalCorrespondence x = Set.Icc 0 ((x : ℝ) / 2) :=
  rfl

/-- Membership characterization for `halfIntervalCorrespondence`. -/
@[simp, grind =]
lemma mem_halfIntervalCorrespondence_iff {x : Set.Icc (0 : ℝ) 1} {y : ℝ} :
    y ∈ halfIntervalCorrespondence x ↔ 0 ≤ y ∧ y ≤ (x : ℝ) / 2 :=
  Iff.rfl

/-- Every value of `halfIntervalCorrespondence` is nonempty. -/
theorem halfIntervalCorrespondence_nonempty (x : Set.Icc (0 : ℝ) 1) :
    (halfIntervalCorrespondence x).Nonempty :=
  ⟨0, le_rfl, by linarith [x.2.1]⟩

/-- Every value of `halfIntervalCorrespondence` is closed in $\mathbb{R}$. -/
theorem isClosed_halfIntervalCorrespondence (x : Set.Icc (0 : ℝ) 1) :
    IsClosed (halfIntervalCorrespondence x) :=
  isClosed_Icc

/-- The value of `halfIntervalCorrespondence` at $1 \in [0, 1]$ is nontrivial. -/
theorem nontrivial_halfIntervalCorrespondence_one :
    (halfIntervalCorrespondence ⟨1, zero_le_one, le_rfl⟩).Nontrivial := by
  refine ⟨0, ?_, 1 / 2, ?_, by norm_num⟩ <;> simp

/-- `halfIntervalCorrespondence` is a $(1 / 2)$-contraction on $[0, 1]$. -/
theorem isAlphaContractionMap_halfIntervalCorrespondence :
    IsAlphaContractionMap (1 / 2) halfIntervalCorrespondence := by
  refine ⟨by norm_num, halfIntervalCorrespondence_nonempty, fun x y ↦ ?_⟩
  have hbound : ∀ a b : Set.Icc (0 : ℝ) 1,
      hausdorffEDist (halfIntervalCorrespondence a) (halfIntervalCorrespondence b) ≤
        ENNReal.ofReal ((1 / 2) * dist a b) := by
    intro a b
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro u hu
      let v : ℝ := min u ((b : ℝ) / 2)
      refine ⟨v, ⟨le_min hu.1 (by linarith [b.2.1]), min_le_right _ _⟩, ?_⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total u ((b : ℝ) / 2) with hub | hbu
      · have hv_eq : v = u := min_eq_left hub
        rw [hv_eq, sub_self]
        exact mul_nonneg (by norm_num) (abs_nonneg _)
      · have hv_eq : v = (b : ℝ) / 2 := min_eq_right hbu
        rw [hv_eq]
        have hab : (a : ℝ) - (b : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := le_abs_self _
        linarith [hu.2, hab]
    · intro v hv
      let u : ℝ := min v ((a : ℝ) / 2)
      refine ⟨u, ⟨le_min hv.1 (by linarith [a.2.1]), min_le_right _ _⟩, ?_⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total v ((a : ℝ) / 2) with hva | hav
      · have hu_eq : u = v := min_eq_left hva
        rw [hu_eq, sub_self]
        exact mul_nonneg (by norm_num) (abs_nonneg _)
      · have hu_eq : u = (a : ℝ) / 2 := min_eq_right hav
        rw [hu_eq]
        have hba : (b : ℝ) - (a : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith [hv.2, hba]
  have hle : hausdorffEDist (halfIntervalCorrespondence y) (halfIntervalCorrespondence x) ≤
      ENNReal.ofReal ((1 / 2) * dist y x) := hbound y x
  have hfin : hausdorffEDist (halfIntervalCorrespondence y) (halfIntervalCorrespondence x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hfin, ?_⟩
  change (hausdorffEDist (halfIntervalCorrespondence y) (halfIntervalCorrespondence x)).toReal ≤
    (1 / 2) * dist y x
  rw [← ENNReal.toReal_ofReal (mul_nonneg (by norm_num) dist_nonneg)]
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hle

/-- Point-to-set infimum distance $d(x, F(x)) = x / 2$ for `halfIntervalCorrespondence`. -/
theorem infDist_halfIntervalCorrespondence (x : Set.Icc (0 : ℝ) 1) :
    infDist (x : ℝ) (halfIntervalCorrespondence x) = (x : ℝ) / 2 := by
  refine le_antisymm ?_ ((le_infDist (halfIntervalCorrespondence_nonempty x)).mpr fun u hu ↦ ?_)
  · have hmem : (x : ℝ) / 2 ∈ halfIntervalCorrespondence x := ⟨by linarith [x.2.1], le_rfl⟩
    calc
      infDist (x : ℝ) (halfIntervalCorrespondence x) ≤ dist (x : ℝ) ((x : ℝ) / 2) :=
        infDist_le_dist_of_mem hmem
      _ = (x : ℝ) / 2 := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [x.2.1])]
        ring
  · rw [Real.dist_eq, abs_of_nonneg (by linarith [x.2.1, hu.2])]
    linarith [hu.2]

/-- Every value of `halfIntervalCorrespondence` lies inside $X = [0, 1]$, hence inside both
$I_X(x)$ and $\widetilde{I}_X(x)$. -/
theorem halfIntervalCorrespondence_subset_Icc (x : Set.Icc (0 : ℝ) 1) :
    halfIntervalCorrespondence x ⊆ Set.Icc (0 : ℝ) 1 := by
  intro u hu
  exact ⟨hu.1, by linarith [hu.2, x.2.2]⟩

/-- For every $x \in [0, 1]$, the point $t = x / 2$ is a nearest point of
`halfIntervalCorrespondence x` to $x$ lying in both $I_X(x)$ and $\widetilde{I}_X(x)$. -/
theorem exists_nearest_inward_halfIntervalCorrespondence (x : Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ halfIntervalCorrespondence x,
      dist (x : ℝ) t = infDist (x : ℝ) (halfIntervalCorrespondence x) ∧
      t ∈ inwardSet (Set.Icc (0 : ℝ) 1) (x : ℝ) ∧
      t ∈ genInwardSet (Set.Icc (0 : ℝ) 1) (x : ℝ) := by
  have ht_mem : (x : ℝ) / 2 ∈ halfIntervalCorrespondence x := ⟨by linarith [x.2.1], le_rfl⟩
  have ht_Icc : (x : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := halfIntervalCorrespondence_subset_Icc x ht_mem
  refine ⟨(x : ℝ) / 2, ht_mem, ?_, subset_inwardSet ht_Icc, subset_genInwardSet ht_Icc⟩
  rw [infDist_halfIntervalCorrespondence, Real.dist_eq, abs_of_nonneg (by linarith [x.2.1])]
  ring

/-- Non-degenerate concrete witness on $X = [0, 1]$ jointly satisfying the hypotheses of
Theorems 3.6, 3.7, 3.10, and 3.13, and admitting a fixed point via each of them. -/
theorem exists_nontrivial_inward_and_compact_fixedPt_witness :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
    IsClosed (Set.Icc (0 : ℝ) 1) ∧
    (halfIntervalCorrespondence ⟨1, zero_le_one, le_rfl⟩).Nontrivial ∧
    IsAlphaContractionMap (1 / 2) halfIntervalCorrespondence ∧
    (∀ x : Set.Icc (0 : ℝ) 1, ∃ t ∈ halfIntervalCorrespondence x,
      dist (x : ℝ) t = infDist (x : ℝ) (halfIntervalCorrespondence x) ∧
      t ∈ genInwardSet (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
    (∀ x : Set.Icc (0 : ℝ) 1, ∃ t ∈ halfIntervalCorrespondence x,
      dist (x : ℝ) t = infDist (x : ℝ) (halfIntervalCorrespondence x) ∧
      t ∈ inwardSet (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
    (∀ x : Set.Icc (0 : ℝ) 1,
      halfIntervalCorrespondence x ⊆ genInwardSet (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
    LowerSemicontinuous
      (fun x : Set.Icc (0 : ℝ) 1 ↦ infDist (x : ℝ) (halfIntervalCorrespondence x)) ∧
    (∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∉ halfIntervalCorrespondence x →
      ∃ z : Set.Icc (0 : ℝ) 1,
        infDist (z : ℝ) (halfIntervalCorrespondence z) <
          infDist (x : ℝ) (halfIntervalCorrespondence x)) ∧
    ∃ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ halfIntervalCorrespondence x := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hF : IsAlphaContractionMap (1 / 2) halfIntervalCorrespondence :=
    isAlphaContractionMap_halfIntervalCorrespondence
  have hlsc : LowerSemicontinuous
      (fun x : Set.Icc (0 : ℝ) 1 ↦ infDist (x : ℝ) (halfIntervalCorrespondence x)) :=
    lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous
      halfIntervalCorrespondence_nonempty (Or.inr hF.isHausdorffContinuous)
  have hco21 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∉ halfIntervalCorrespondence x →
      ∃ z : Set.Icc (0 : ℝ) 1,
        infDist (z : ℝ) (halfIntervalCorrespondence z) <
          infDist (x : ℝ) (halfIntervalCorrespondence x) := by
    intro x hx
    have hx_pos : 0 < (x : ℝ) := by
      refine lt_of_le_of_ne x.2.1 fun h0 ↦ hx ?_
      rw [← h0]
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    rw [infDist_halfIntervalCorrespondence, infDist_halfIntervalCorrespondence]
    dsimp
    linarith
  exact ⟨hnt, isCompact_Icc, isClosed_Icc, nontrivial_halfIntervalCorrespondence_one, hF,
    fun x ↦ let ⟨t, ht1, ht2, _, ht4⟩ := exists_nearest_inward_halfIntervalCorrespondence x
      ⟨t, ht1, ht2, ht4⟩,
    fun x ↦ let ⟨t, ht1, ht2, ht3, _⟩ := exists_nearest_inward_halfIntervalCorrespondence x
      ⟨t, ht1, ht2, ht3⟩,
    fun x ↦ (halfIntervalCorrespondence_subset_Icc x).trans subset_genInwardSet,
    hlsc, hco21, exists_fixedPt_compact_dist_drop_th313 isCompact_Icc hlsc hco21⟩

end ConcreteWitness

end Papers.arxiv_2104_12393

end
