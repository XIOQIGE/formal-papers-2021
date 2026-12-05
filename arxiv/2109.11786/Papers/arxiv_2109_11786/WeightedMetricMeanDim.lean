module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11786.WeightedEntropy
public import Papers.arxiv_2109_11786.WeightedMeanDim

import Mathlib.Order.Filter.ENNReal

/-!
# Weighted Metric Mean Dimension and Repaired Scale Inequalities

This module formalizes weighted cover mesh, weighted metric mean dimension, the repaired `3ε`
scale inequalities connecting mesh, spanning, and separated growth rates, and vanishing of weighted
metric mean dimension under finite weighted topological entropy:

1. **Weighted cover mesh and metric mean dimension**: extended-diameter cover mesh
   `weightedCoverMesh`, minimal open-cover cardinality `weightedMeshMincard`, mesh growth rate
   `weightedMeshRate`, and weighted metric mean dimension `weightedMetricMeanDim`.
2. **Repaired scale inequalities and entropy vanishing**: repaired scale comparison
   $r_n^{\mathbf{a}}(\varepsilon) \le \sharp_{\mathrm{mesh}}(d_n^{\mathbf{a}}, \varepsilon)$
   and $\sharp_{\mathrm{mesh}}(d_n^{\mathbf{a}}, 3\varepsilon) \le
   r_n^{\mathbf{a}}(\varepsilon)$, equivalence of `weightedMetricMeanDim` with the spanning and
   separated scale-rate formulations (`weightedMetricMeanDim_eq_liminf_span` and
   `weightedMetricMeanDim_eq_liminf_sep`), and finite-entropy vanishing
   (`weightedTopEntropy_eq_top_of_weightedMetricMeanDim_ne_zero` and
   `weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top`).

## Main declarations

- `Papers.arxiv_2109_11786.weightedCoverMesh`, `Papers.arxiv_2109_11786.weightedMeshMincard`,
  `Papers.arxiv_2109_11786.weightedMeshMincard_antitone`,
  `Papers.arxiv_2109_11786.weightedMeshMincard_lt_top_of_compactSpace`,
  `Papers.arxiv_2109_11786.weightedMeshRate`, `Papers.arxiv_2109_11786.weightedMeshRate_anti`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim`.
- `Papers.arxiv_2109_11786.weightedSpanMincard_le_weightedMeshMincard`,
  `Papers.arxiv_2109_11786.weightedMeshMincard_three_mul_le_weightedSpanMincard`,
  `Papers.arxiv_2109_11786.weightedSpanRate_le_weightedMeshRate`,
  `Papers.arxiv_2109_11786.weightedMeshRate_three_mul_le_weightedSpanRate`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_liminf_span`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_liminf_sep`.
- `Papers.arxiv_2109_11786.weightedTopEntropy_eq_top_of_weightedMetricMeanDim_ne_zero`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 257–298):

- Cover mesh, $S^{\mathbf{a}}$, and Definition `` (lines 257–274):
  `Papers.arxiv_2109_11786.weightedCoverMesh`, `Papers.arxiv_2109_11786.weightedMeshMincard`,
  `Papers.arxiv_2109_11786.weightedMeshRate`, `Papers.arxiv_2109_11786.weightedMetricMeanDim`.
- Repaired scale inequalities and equivalence (lines 284–291):
  `Papers.arxiv_2109_11786.weightedSpanMincard_le_weightedMeshMincard`,
  `Papers.arxiv_2109_11786.weightedMeshMincard_three_mul_le_weightedSpanMincard`,
  `Papers.arxiv_2109_11786.weightedSpanRate_le_weightedMeshRate`,
  `Papers.arxiv_2109_11786.weightedMeshRate_three_mul_le_weightedSpanRate`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_liminf_span`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_liminf_sep`.
- Proposition and Corollary (lines 292–297, finite entropy vanishing):
  `Papers.arxiv_2109_11786.weightedTopEntropy_eq_top_of_weightedMetricMeanDim_ne_zero`,
  `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top`.

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, line 286) states
  $r^{\mathbf{a}}(X_1, \varepsilon) \ge S^{\mathbf{a}}(X_1, 2\varepsilon) \ge
  r^{\mathbf{a}}(X_1, 2\varepsilon)$, which does not hold in general because open balls of
  radius $\varepsilon$ can have diameter $2\varepsilon$ rather than strictly less than
  $2\varepsilon$. We prove the sharp repaired inequality
  $r^{\mathbf{a}}(X_1, \varepsilon) \ge S^{\mathbf{a}}(X_1, 3\varepsilon) \ge
  r^{\mathbf{a}}(X_1, 3\varepsilon)$ using open weighted Bowen balls of radius
  $\frac{4}{3}\varepsilon$ (extended diameter $\le \frac{8}{3}\varepsilon <
  3\varepsilon$), establishing `weightedMetricMeanDim_eq_liminf_span`.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

section WeightedMetricMeanDimension

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Mesh of a finite family `α` of subsets of `X 0` with respect to the weighted Bowen
pseudometric `weightedBowenPseudoMetricSpace d T π a n`, measured via `Metric.ediam` in
`ℝ≥0∞`. -/
noncomputable def weightedCoverMesh (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (n : ℕ)
    (α : Finset (Set (X 0))) : ℝ≥0∞ :=
  α.sup fun U ↦
    @Metric.ediam (X 0)
      (weightedBowenPseudoMetricSpace d T π a n).toPseudoEMetricSpace.toEDist U

/-- Definitional formula for `weightedCoverMesh`. -/
theorem weightedCoverMesh_def (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (n : ℕ)
    (α : Finset (Set (X 0))) :
    weightedCoverMesh d T π a n α =
      α.sup fun U ↦
        @Metric.ediam (X 0)
          (weightedBowenPseudoMetricSpace d T π a n).toPseudoEMetricSpace.toEDist U := rfl

private lemma weightedBowenDist_lt_of_weightedCoverMesh_lt
    {d : ∀ i : Fin (m + 1), MetricSpace (X i)}
    {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} {a : Fin (m + 1) → ℝ} {n : ℕ}
    {α : Finset (Set (X 0))} {ε : ℝ}
    (hmesh : weightedCoverMesh d T π a n α < ENNReal.ofReal ε)
    {U : Set (X 0)} (hU : U ∈ α) {x y : X 0} (hx : x ∈ U) (hy : y ∈ U) :
    weightedBowenDist d T π a n x y < ε := by
  let pm : PseudoMetricSpace (X 0) := weightedBowenPseudoMetricSpace d T π a n
  have hε : 0 < ε := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hmesh)
  have hmesh' : α.sup (fun V ↦ @Metric.ediam (X 0) pm.toPseudoEMetricSpace.toEDist V) <
      ENNReal.ofReal ε := by
    simpa only [weightedCoverMesh_def] using hmesh
  have hediam : @Metric.ediam (X 0) pm.toPseudoEMetricSpace.toEDist U < ENNReal.ofReal ε :=
    lt_of_le_of_lt (Finset.le_sup hU) hmesh'
  have hedist : @edist (X 0) pm.toPseudoEMetricSpace.toEDist x y < ENNReal.ofReal ε := by
    let _ : PseudoEMetricSpace (X 0) := pm.toPseudoEMetricSpace
    exact lt_of_le_of_lt (Metric.edist_le_ediam_of_mem hx hy) hediam
  rw [@edist_dist (X 0) pm x y, weightedBowenPseudoMetricSpace_dist] at hedist
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hedist

/-- Minimal cardinality in `ℕ∞` of a finite open cover `α` of `X 0` whose
`weightedCoverMesh` is strictly less than `ENNReal.ofReal ε`. -/
noncomputable def weightedMeshMincard [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (α : Finset (Set (X 0))) (_ : ∀ U ∈ α, IsOpen U) (_ : (⋃ U ∈ α, U) = Set.univ)
    (_ : weightedCoverMesh d T π a n α < ENNReal.ofReal ε), (α.card : ℕ∞)

/-- Definitional formula for `weightedMeshMincard`. -/
theorem weightedMeshMincard_def [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (n : ℕ) (ε : ℝ) :
    weightedMeshMincard d T π a n ε =
      ⨅ (α : Finset (Set (X 0))) (_ : ∀ U ∈ α, IsOpen U) (_ : (⋃ U ∈ α, U) = Set.univ)
        (_ : weightedCoverMesh d T π a n α < ENNReal.ofReal ε), (α.card : ℕ∞) := rfl

/-- Antitonicity of `ε ↦ weightedMeshMincard d T π a n ε`. -/
theorem weightedMeshMincard_antitone [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (n : ℕ) :
    Antitone fun ε ↦ weightedMeshMincard d T π a n ε := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [weightedMeshMincard_def, weightedMeshMincard_def]
  exact iInf_mono fun α ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hlt ↦
    ⟨lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal hε), le_rfl⟩

/-- Mesh exponential growth rate `S^{\mathbf{a}}(X_1, ε)` in `[0, ∞]`. -/
noncomputable def weightedMeshRate [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (ε : ℝ) : ℝ≥0∞ :=
  (ExpGrowth.expGrowthSup fun n ↦ (weightedMeshMincard d T π a n ε : ℝ≥0∞)).toENNReal

/-- Definitional formula for `weightedMeshRate`. -/
theorem weightedMeshRate_def [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (ε : ℝ) :
    weightedMeshRate d T π a ε =
      (ExpGrowth.expGrowthSup fun n ↦ (weightedMeshMincard d T π a n ε : ℝ≥0∞)).toENNReal := rfl

/-- Antitonicity of `ε ↦ weightedMeshRate d T π a ε`. -/
theorem weightedMeshRate_anti [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) :
    Antitone fun ε ↦ weightedMeshRate d T π a ε := fun _ _ hε ↦
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedMeshMincard_antitone d T π a n hε)

/-- Weighted metric mean dimension $\mathrm{mdim}_M^{\mathbf{a}}(X_1, d)$ in `[0, ∞]`. -/
noncomputable def weightedMetricMeanDim [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ ↦ weightedMeshRate d T π a ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

/-- Definitional formula for `weightedMetricMeanDim`. -/
theorem weightedMetricMeanDim_def [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) :
    weightedMetricMeanDim d T π a =
      Filter.liminf
        (fun ε : ℝ ↦ weightedMeshRate d T π a ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) :=
  rfl

end WeightedMetricMeanDimension

section ScaleInequalitiesAndEntropyVanishing

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Spanning cardinality lower bound: every finite open cover of mesh `< ε` yields a spanning
subset of at most the same cardinality, so `weightedSpanMincard d T π a n ε Set.univ ≤
weightedMeshMincard d T π a n ε`. -/
theorem weightedSpanMincard_le_weightedMeshMincard [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (n : ℕ) (ε : ℝ) :
    weightedSpanMincard d T π a n ε Set.univ ≤ weightedMeshMincard d T π a n ε := by
  classical
  rw [weightedMeshMincard_def]
  refine le_iInf₂ fun α _ ↦ le_iInf₂ fun hα_cov hmesh ↦ ?_
  let F : Finset (X 0) := α.biUnion fun U ↦ if hU : U.Nonempty then {hU.some} else ∅
  have hF_card : F.card ≤ α.card := by
    calc F.card ≤ ∑ U ∈ α, (if hU : U.Nonempty then ({hU.some} : Finset (X 0)).card else 0) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun U _ ↦ by split_ifs <;> simp)
      _ ≤ ∑ _U ∈ α, 1 := Finset.sum_le_sum fun U _ ↦ by split_ifs <;> simp
      _ = α.card := by simp
  have hspan : IsWeightedSpanning d T π a n ε Set.univ F := fun x _ ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hα_cov ▸ Set.mem_univ x)
    have hUne : U.Nonempty := ⟨x, hxU⟩
    refine ⟨hUne.some, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨U, hU, ?_⟩), ?_⟩
    · simp [hUne]
    · exact (weightedBowenDist_lt_of_weightedCoverMesh_lt hmesh hU hxU hUne.some_mem).le
  exact (weightedSpanMincard_le_card hspan).trans (Nat.cast_le.mpr hF_card)

private lemma weightedCoverMesh_le_of_dist_le
    {d : ∀ i : Fin (m + 1), MetricSpace (X i)}
    {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} {a : Fin (m + 1) → ℝ} {n : ℕ}
    {α : Finset (Set (X 0))} {r : ℝ}
    (h : ∀ U ∈ α, ∀ u ∈ U, ∀ v ∈ U, weightedBowenDist d T π a n u v ≤ r) :
    weightedCoverMesh d T π a n α ≤ ENNReal.ofReal r := by
  let pm : PseudoMetricSpace (X 0) := weightedBowenPseudoMetricSpace d T π a n
  let _ : PseudoEMetricSpace (X 0) := pm.toPseudoEMetricSpace
  rw [weightedCoverMesh_def]
  refine Finset.sup_le fun U hU ↦ Metric.ediam_le fun u hu v hv ↦ ?_
  rw [@edist_dist (X 0) pm u v, weightedBowenPseudoMetricSpace_dist]
  exact ENNReal.ofReal_le_ofReal (h U hU u hu v hv)

/-- Three-epsilon scale inequality: under compatible metrics `d i` and continuous
`T i`, `π i`, covering `X 0` by open weighted Bowen balls of radius `(4 / 3) * ε` centered at a
minimal `(a, n, ε)`-spanning set yields `weightedMeshMincard d T π a n (3 * ε) ≤
weightedSpanMincard d T π a n ε Set.univ` for `0 < ε`. -/
theorem weightedMeshMincard_three_mul_le_weightedSpanMincard
    [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    weightedMeshMincard d T π a n (3 * ε) ≤ weightedSpanMincard d T π a n ε Set.univ := by
  classical
  rw [weightedSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ ?_
  let r : ℝ := 4 / 3 * ε
  have hr : 0 < r := by positivity
  let α : Finset (Set (X 0)) := F.image fun y ↦ weightedBowenBall d T π a n y r
  have hα_open : ∀ U ∈ α, IsOpen U := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨y, _, rfl⟩
    exact isOpen_weightedBowenBall d T π hd hT hπ a n y r
  have hα_cov : (⋃ U ∈ α, U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨y, hyF, hxy⟩ := hF x (Set.mem_univ x)
    refine Set.mem_iUnion₂.mpr ⟨weightedBowenBall d T π a n y r,
      Finset.mem_image_of_mem _ hyF, ?_⟩
    rw [mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n y x hr,
      weightedBowenDist_comm]
    dsimp [r]
    exact hxy.trans_lt (by linarith)
  have hα_mesh : weightedCoverMesh d T π a n α < ENNReal.ofReal (3 * ε) := by
    have h83 : ENNReal.ofReal (8 / 3 * ε) < ENNReal.ofReal (3 * ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    refine lt_of_le_of_lt (weightedCoverMesh_le_of_dist_le fun U hU u hu v hv ↦ ?_) h83
    rcases Finset.mem_image.mp hU with ⟨y, _, rfl⟩
    rw [mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n y u hr] at hu
    rw [mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n y v hr] at hv
    calc weightedBowenDist d T π a n u v
        ≤ weightedBowenDist d T π a n u y + weightedBowenDist d T π a n y v :=
          weightedBowenDist_triangle d T π a n u y v
      _ = weightedBowenDist d T π a n y u + weightedBowenDist d T π a n y v := by
          rw [weightedBowenDist_comm d T π a n u y]
      _ ≤ r + r := add_le_add hu.le hv.le
      _ = 8 / 3 * ε := by dsimp [r]; ring
  have hmin : weightedMeshMincard d T π a n (3 * ε) ≤ (α.card : ℕ∞) := by
    rw [weightedMeshMincard_def]
    exact iInf₂_le_of_le α hα_open (iInf₂_le_of_le hα_cov hα_mesh le_rfl)
  exact hmin.trans (Nat.cast_le.mpr Finset.card_image_le)

/-- Compactness finiteness of `weightedMeshMincard` for `0 < ε` under compatible metrics
`d i` and continuous `T i`, `π i`. -/
theorem weightedMeshMincard_lt_top_of_compactSpace [instTop : ∀ i, TopologicalSpace (X i)]
    [CompactSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    weightedMeshMincard d T π a n ε < ⊤ := by
  have h3 : weightedMeshMincard d T π a n (3 * (ε / 3)) ≤
      weightedSpanMincard d T π a n (ε / 3) Set.univ :=
    weightedMeshMincard_three_mul_le_weightedSpanMincard d T π hd hT hπ a n (by positivity)
  have hlt := weightedSpanMincard_univ_lt_top d T π hd hT hπ a n (ε := ε / 3) (by positivity)
  rw [show 3 * (ε / 3) = ε by ring] at h3
  exact h3.trans_lt hlt

/-- Scale-rate inequality `r^{\mathbf{a}}(X_1, ε) ≤ S^{\mathbf{a}}(X_1, ε)`. -/
theorem weightedSpanRate_le_weightedMeshRate [TopologicalSpace (X 0)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (ε : ℝ) :
    weightedSpanRate d T π a ε ≤ weightedMeshRate d T π a ε := by
  rw [weightedSpanRate_def, weightedMeshRate_def]
  exact EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedSpanMincard_le_weightedMeshMincard d T π a n ε)

/-- Repaired scale-rate inequality `S^{\mathbf{a}}(X_1, 3ε) ≤ r^{\mathbf{a}}(X_1, ε)` for
`0 < ε` under compatible metrics `d i` and continuous `T i`, `π i`. -/
theorem weightedMeshRate_three_mul_le_weightedSpanRate
    [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    weightedMeshRate d T π a (3 * ε) ≤ weightedSpanRate d T π a ε := by
  rw [weightedMeshRate_def, weightedSpanRate_def]
  exact EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedMeshMincard_three_mul_le_weightedSpanMincard d T π hd hT hπ a n hε)

private lemma liminf_mul_eq_of_tendsto_one {f g c : ℝ → ℝ≥0∞}
    (hc : Tendsto c (𝓝[>] 0) (𝓝 1)) (hfg : f =ᶠ[𝓝[>] 0] fun ε ↦ c ε * g ε) :
    Filter.liminf f (𝓝[>] 0) = Filter.liminf g (𝓝[>] 0) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_lt_one_mul_le fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr_lt_top : r < ⊤ := hr.trans ENNReal.one_lt_top
    have hinv_gt : (1 : ℝ≥0∞) < r⁻¹ := ENNReal.one_lt_inv.mpr hr
    have hle : ∀ᶠ ε in 𝓝[>] 0, r * f ε ≤ g ε := by
      filter_upwards [hfg, hc.eventually (gt_mem_nhds hinv_gt)] with ε hε hcε
      rw [hε, ← mul_assoc]
      have hrc : r * c ε ≤ 1 := by
        calc r * c ε ≤ r * r⁻¹ := by gcongr
          _ = 1 := ENNReal.mul_inv_cancel hr0 hr_lt_top.ne
      exact mul_le_of_le_one_left' hrc
    calc r * Filter.liminf f (𝓝[>] 0)
        = Filter.liminf (fun ε ↦ r * f ε) (𝓝[>] 0) :=
          (ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hr0 hr_lt_top.ne).symm
      _ ≤ Filter.liminf g (𝓝[>] 0) := Filter.liminf_le_liminf hle
  · refine ENNReal.le_of_forall_lt_one_mul_le fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr_lt_top : r < ⊤ := hr.trans ENNReal.one_lt_top
    have hle : ∀ᶠ ε in 𝓝[>] 0, r * g ε ≤ f ε := by
      filter_upwards [hfg, hc.eventually (lt_mem_nhds hr)] with ε hε hcε
      rw [hε]
      gcongr
    calc r * Filter.liminf g (𝓝[>] 0)
        = Filter.liminf (fun ε ↦ r * g ε) (𝓝[>] 0) :=
          (ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hr0 hr_lt_top.ne).symm
      _ ≤ Filter.liminf f (𝓝[>] 0) := Filter.liminf_le_liminf hle

private lemma tendsto_neg_log_div_neg_log_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ε : ℝ ↦ (-Real.log ε) / (-Real.log (k * ε))) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hratio : Tendsto (fun ε : ℝ ↦ 1 - Real.log k / (-Real.log ε)) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
  rw [sub_zero] at hratio
  have hinv : Tendsto (fun ε : ℝ ↦ (1 - Real.log k / (-Real.log ε))⁻¹) (𝓝[>] 0) (𝓝 1⁻¹) :=
    hratio.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog.eventually_gt_atTop (max 0 (Real.log k))]
    with ε hε1 hεk
  have hε_pos : 0 < ε := hε1.1
  have hneg_pos : 0 < -Real.log ε := lt_of_le_of_lt (le_max_left _ _) hεk
  have hlog_ne : Real.log ε ≠ 0 := neg_ne_zero.mp hneg_pos.ne'
  have hsub : -Real.log (k * ε) = -Real.log ε - Real.log k := by
    rw [Real.log_mul hk.ne' hε_pos.ne']; ring
  have heq : 1 - Real.log k / (-Real.log ε) = (-Real.log ε - Real.log k) / (-Real.log ε) := by
    field_simp [hlog_ne]
    ring
  rw [hsub, heq, inv_div]

private lemma liminf_div_neg_log_comp_mul (r : ℝ → ℝ≥0∞) {k : ℝ} (hk : 0 < k) :
    Filter.liminf (fun ε : ℝ ↦ r (k * ε) / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) =
      Filter.liminf (fun ε : ℝ ↦ r ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := by
  let F : ℝ → ℝ≥0∞ := fun ε ↦ r ε / ENNReal.ofReal (-Real.log ε)
  have ht : ∀ {c : ℝ}, 0 < c → Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    intro c hc
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ hε ↦
      mul_pos hc hε⟩
    simpa using ((continuous_const_mul c).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hcomp_eq : Filter.liminf (fun ε : ℝ ↦ F (k * ε)) (𝓝[>] 0) = Filter.liminf F (𝓝[>] 0) := by
    refine le_antisymm ?_ ((ht hk).liminf_le_liminf_comp)
    have hcomp2 : Filter.liminf (fun ε : ℝ ↦ F (k * ε)) (𝓝[>] 0) ≤
        Filter.liminf (fun ε : ℝ ↦ F (k * (k⁻¹ * ε))) (𝓝[>] 0) :=
      (ht (inv_pos.mpr hk)).liminf_le_liminf_comp (u := fun ε ↦ F (k * ε))
    have heq : (fun ε : ℝ ↦ F (k * (k⁻¹ * ε))) = F := funext fun ε ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    rwa [heq] at hcomp2
  rw [← hcomp_eq]
  refine (liminf_mul_eq_of_tendsto_one
    (c := fun ε ↦ ENNReal.ofReal ((-Real.log ε) / (-Real.log (k * ε)))) ?_ ?_).symm
  · simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_neg_log_div_neg_log_mul hk))
  · have hlim1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hlim2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) k⁻¹ :=
      Ioo_mem_nhdsGT (inv_pos.mpr hk)
    filter_upwards [hlim1, hlim2] with ε h1 h2
    have hε_pos : 0 < ε := h1.1
    have hε_lt1 : ε < 1 := h1.2
    have hkε_pos : 0 < k * ε := mul_pos hk hε_pos
    have hkε_lt1 : k * ε < 1 := (mul_lt_mul_of_pos_left h2.2 hk).trans_eq (mul_inv_cancel₀ hk.ne')
    have hA_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε_pos hε_lt1)
    have hB_pos : 0 < -Real.log (k * ε) := neg_pos.mpr (Real.log_neg hkε_pos hkε_lt1)
    let A : ℝ≥0∞ := ENNReal.ofReal (-Real.log ε)
    let B : ℝ≥0∞ := ENNReal.ofReal (-Real.log (k * ε))
    have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr hA_pos).ne'
    have hAtop : A ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc_eq : ENNReal.ofReal ((-Real.log ε) / (-Real.log (k * ε))) = A / B := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hA_pos.le,
        ENNReal.ofReal_inv_of_pos hB_pos, ← div_eq_mul_inv]
    dsimp only [F]
    rw [hc_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc r (k * ε) * B⁻¹
        = (r (k * ε) * (A * A⁻¹)) * B⁻¹ := by rw [ENNReal.mul_inv_cancel hA0 hAtop, mul_one]
      _ = A * B⁻¹ * (r (k * ε) * A⁻¹) := by ring

/-- Equivalence between `weightedMetricMeanDim` and the spanning scale-rate formulation
under compatible metrics `d i` and continuous `T i`, `π i`. -/
theorem weightedMetricMeanDim_eq_liminf_span [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) :
    weightedMetricMeanDim d T π a =
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rw [weightedMetricMeanDim_def]
  have h1 :
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦ weightedMeshRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) :=
    Filter.liminf_le_liminf (Eventually.of_forall fun ε ↦ by
      gcongr; exact weightedSpanRate_le_weightedMeshRate d T π a ε)
  have h2 :
      Filter.liminf (fun ε : ℝ ↦ weightedMeshRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
    rw [← liminf_div_neg_log_comp_mul (weightedMeshRate d T π a) (show (0 : ℝ) < 3 by norm_num)]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    gcongr
    exact weightedMeshRate_three_mul_le_weightedSpanRate d T π hd hT hπ a hε
  exact le_antisymm h2 h1

/-- Equivalence between `weightedMetricMeanDim` and the separated scale-rate formulation
under compatible metrics `d i` and continuous `T i`, `π i`. -/
theorem weightedMetricMeanDim_eq_liminf_sep [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) :
    weightedMetricMeanDim d T π a =
      Filter.liminf (fun ε : ℝ ↦ weightedSepRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rw [weightedMetricMeanDim_eq_liminf_span d T π hd hT hπ a]
  have h1 :
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦ weightedSepRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    gcongr
    exact weightedSpanRate_le_weightedSepRate d T π a hε
  have h2 :
      Filter.liminf (fun ε : ℝ ↦ weightedSepRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
    rw [← liminf_div_neg_log_comp_mul (weightedSpanRate d T π a) (show (0 : ℝ) < 2⁻¹ by norm_num)]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun ε ↦ ?_)
    rw [show (2⁻¹ : ℝ) * ε = ε / 2 by ring]
    gcongr
    exact weightedSepRate_le_weightedSpanRate_half d T π a ε
  exact le_antisymm h1 h2

/-- Finite weighted topological entropy forces the weighted metric mean dimension to vanish. -/
theorem weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top
    [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (hfin : weightedTopEntropy d T π a < ⊤) :
    weightedMetricMeanDim d T π a = 0 := by
  rw [weightedMetricMeanDim_eq_liminf_span d T π hd hT hπ a]
  refine nonpos_iff_eq_zero.mp ?_
  have hle :
      Filter.liminf (fun ε : ℝ ↦ weightedSpanRate d T π a ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦ weightedTopEntropy d T π a / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hrate : weightedSpanRate d T π a ε ≤ weightedTopEntropy d T π a := by
      rw [weightedTopEntropy_def]
      exact le_iSup₂_of_le ε hε le_rfl
    gcongr
  have htop : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_nhds_top.mpr
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hdiv : Tendsto (fun ε : ℝ ↦ weightedTopEntropy d T π a / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [ENNReal.div_top] using ENNReal.Tendsto.const_div htop (Or.inr hfin.ne)
  exact hle.trans_eq hdiv.liminf_eq

/-- Positive weighted metric mean dimension forces the weighted topological entropy to be `⊤`. -/
theorem weightedTopEntropy_eq_top_of_weightedMetricMeanDim_ne_zero
    [instTop : ∀ i, TopologicalSpace (X i)]
    (d : ∀ i : Fin (m + 1), MetricSpace (X i))
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (hne : weightedMetricMeanDim d T π a ≠ 0) :
    weightedTopEntropy d T π a = ⊤ := by
  by_contra hntop
  exact hne (weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top d T π hd hT hπ a
    (lt_top_iff_ne_top.mpr hntop))

end ScaleInequalitiesAndEntropyVanishing

end Papers.arxiv_2109_11786
