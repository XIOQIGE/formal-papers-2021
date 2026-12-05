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

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Papers.arxiv_2109_11786.WeightedBowenMetric

/-!
# Weighted Measure-Theoretic and Topological Entropy on Factor Towers

This module develops weighted Kolmogorov--Sinai measure-theoretic entropy and weighted Bowen--
Dinaburg topological entropy for finite factor towers `(X i, T i)` (`i : Fin (m + 1)`):

- pushforward preservation of invariant and ergodic probability measures along `towerProj`, together
  with the weighted Kolmogorov--Sinai entropy `weightedMeasureEntropy`, classical specialization at
  `(1, 0, ..., 0)`, and iterate scaling;
- weighted spanning and separated sets (`IsWeightedSpanning`, `IsWeightedSeparated`), minimal
  spanning and maximal separated cardinalities (`weightedSpanMincard`, `weightedSepMaxcard`),
  sandwich inequalities, and compactness finiteness bounds;
- scale rates `weightedSpanRate`, `weightedSepRate`, and weighted topological entropy
  `weightedTopEntropy`, including monotonicity, sandwich inequalities, right-hand limit convergence
  as `ε → 0⁺`, and coincidence of the spanning and separated formulations.

## Main declarations

- `Papers.arxiv_2109_11786.measurable_towerProj`,
  `Papers.arxiv_2109_11786.measurePreserving_towerProj_map`,
  `Papers.arxiv_2109_11786.ergodic_towerProj_map`,
  `Papers.arxiv_2109_11786.weightedMeasureEntropy`,
  `Papers.arxiv_2109_11786.weightedMeasureEntropy_eq_kolmogorovSinaiEntropy_of_weight_first`,
  `Papers.arxiv_2109_11786.weightedMeasureEntropy_iterate`: weighted measure-theoretic entropy.
- `Papers.arxiv_2109_11786.IsWeightedSpanning`, `Papers.arxiv_2109_11786.weightedSpanMincard`,
  `Papers.arxiv_2109_11786.IsWeightedSeparated`, `Papers.arxiv_2109_11786.weightedSepMaxcard`,
  `Papers.arxiv_2109_11786.weightedSpanMincard_le_weightedSepMaxcard`,
  `Papers.arxiv_2109_11786.weightedSepMaxcard_le_weightedSpanMincard_half`,
  `Papers.arxiv_2109_11786.weightedSpanMincard_lt_top_of_isCompact`,
  `Papers.arxiv_2109_11786.weightedSepMaxcard_lt_top_of_isCompact`: spanning and separated
  cardinalities and sandwich inequalities.
- `Papers.arxiv_2109_11786.weightedSpanRate`, `Papers.arxiv_2109_11786.weightedSepRate`,
  `Papers.arxiv_2109_11786.weightedTopEntropy`,
  `Papers.arxiv_2109_11786.weightedSpanRate_le_weightedSepRate`,
  `Papers.arxiv_2109_11786.weightedSepRate_le_weightedSpanRate_half`,
  `Papers.arxiv_2109_11786.tendsto_weightedSpanRate_weightedTopEntropy`,
  `Papers.arxiv_2109_11786.tendsto_weightedSepRate_weightedTopEntropy`,
  `Papers.arxiv_2109_11786.weightedTopEntropy_eq_sSup_sep`: scale rates and weighted topological
  entropy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 78–82,
96–106, and 275–283):

- Invariant/ergodic measures $M(X_i, T_i)$, $E(X_i, T_i)$ and $\mathbf{a}$-weighted
  measure-theoretic entropy $h_\mu^{\mathbf{a}}(T_1)$ (lines 78–82):
  `Papers.arxiv_2109_11786.measurePreserving_towerProj_map`,
  `Papers.arxiv_2109_11786.ergodic_towerProj_map`,
  `Papers.arxiv_2109_11786.weightedMeasureEntropy`.
- Definition `` ($(\mathbf{a}, n, \epsilon)$-spanning sets and $r_n^{\mathbf{a}}$):
  `Papers.arxiv_2109_11786.IsWeightedSpanning`, `Papers.arxiv_2109_11786.weightedSpanMincard`.
- Unlabelled separated-set definition ($(\mathbf{a}, n, \epsilon)$-separated sets and
  $s_n^{\mathbf{a}}$): `Papers.arxiv_2109_11786.IsWeightedSeparated`,
  `Papers.arxiv_2109_11786.weightedSepMaxcard`.
- Scale rates $r^{\mathbf{a}}$ and $s^{\mathbf{a}}$ and weighted topological entropy
  $h^{\mathbf{a}}$: `Papers.arxiv_2109_11786.weightedSpanRate`,
  `Papers.arxiv_2109_11786.weightedSepRate`, `Papers.arxiv_2109_11786.weightedTopEntropy`,
  `Papers.arxiv_2109_11786.tendsto_weightedSpanRate_weightedTopEntropy`,
  `Papers.arxiv_2109_11786.tendsto_weightedSepRate_weightedTopEntropy`,
  `Papers.arxiv_2109_11786.weightedTopEntropy_eq_sSup_sep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Set Filter Topology ExpGrowth ENNReal
open scoped NNReal ENNReal BigOperators

variable {m : ℕ} {X : Fin (m + 1) → Type*}

section WeightedMeasureEntropy

/-- Each composed tower projection `towerProj π i` is measurable whenever every step map `π j` is
measurable. -/
theorem measurable_towerProj [∀ i, MeasurableSpace (X i)]
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Measurable (π i))
    (i : Fin (m + 1)) : Measurable (towerProj π i) :=
  Fin.induction measurable_id (fun j ih ↦ (hπ j).comp ih) i

/-- Pushing forward a `T 0`-invariant measure along `towerProj π i` yields a `T i`-invariant
measure on `X i`. -/
theorem measurePreserving_towerProj_map [∀ i, MeasurableSpace (X i)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Measurable (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Measurable (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    {μ : MeasureTheory.Measure (X 0)} (hμ : MeasureTheory.MeasurePreserving (T 0) μ μ)
    (i : Fin (m + 1)) :
    MeasureTheory.MeasurePreserving (T i) (μ.map (towerProj π i)) (μ.map (towerProj π i)) := by
  have hmp : Measurable (towerProj π i) := measurable_towerProj hπ i
  refine ⟨hT i, ?_⟩
  rw [MeasureTheory.Measure.map_map (hT i) hmp, ← (semiconj_towerProj hcomm i).comp_eq,
    ← MeasureTheory.Measure.map_map hmp hμ.measurable, hμ.map_eq]

/-- Pushing forward an ergodic `T 0`-invariant measure along `towerProj π i` yields an ergodic
`T i`-invariant measure on `X i`. -/
theorem ergodic_towerProj_map [∀ i, MeasurableSpace (X i)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Measurable (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Measurable (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    {μ : MeasureTheory.Measure (X 0)} (herg : Ergodic (T 0) μ)
    (i : Fin (m + 1)) :
    Ergodic (T i) (μ.map (towerProj π i)) := by
  have hmp : Measurable (towerProj π i) := measurable_towerProj hπ i
  refine Ergodic.of_preimage_eq
    (measurePreserving_towerProj_map hT hπ hcomm herg.toMeasurePreserving i) fun {s} hs hinv ↦ ?_
  have hpre : (T 0) ⁻¹' (towerProj π i ⁻¹' s) = towerProj π i ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage]
    rw [semiconj_towerProj hcomm i x]
    exact Set.ext_iff.mp hinv (towerProj π i x)
  rw [eventuallyEmptyOrUniv_iff]
  have hpre_ae : ((T 0) ⁻¹' (towerProj π i ⁻¹' s) : Set (X 0)) =ᵐ[μ] towerProj π i ⁻¹' s := by
    rw [hpre]
  have hconst := herg.aeconst_set (hmp hs).nullMeasurableSet hpre_ae
  rw [eventuallyEmptyOrUniv_iff] at hconst
  rcases hconst with h1 | h0
  · left
    exact (MeasureTheory.ae_map_iff hmp.aemeasurable hs).mpr h1
  · right
    exact (MeasureTheory.ae_map_iff hmp.aemeasurable hs.compl).mpr h0

/-- Weighted Kolmogorov--Sinai measure-theoretic entropy
$h_\mu^{\mathbf{a}}(T_1) = \sum_{i=1}^k a_i h_{\mu \circ \tau_{i-1}^{-1}}(T_i)$
valued in `ℝ≥0∞`. -/
noncomputable def weightedMeasureEntropy [∀ i, MeasurableSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (a : Fin (m + 1) → ℝ) (μ : MeasureTheory.Measure (X 0)) : ℝ≥0∞ :=
  ∑ i : Fin (m + 1),
    ENNReal.ofReal (a i) *
      MeasureTheory.kolmogorovSinaiEntropy (T i) (μ.map (towerProj π i))

/-- Definitional formula for `weightedMeasureEntropy`. -/
theorem weightedMeasureEntropy_def [∀ i, MeasurableSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    (a : Fin (m + 1) → ℝ) (μ : MeasureTheory.Measure (X 0)) :
    weightedMeasureEntropy T π a μ =
      ∑ i : Fin (m + 1),
        ENNReal.ofReal (a i) *
          MeasureTheory.kolmogorovSinaiEntropy (T i) (μ.map (towerProj π i)) := rfl

/-- When `a 0 = 1` and `a i.succ = 0` for all `i`, `weightedMeasureEntropy` recovers the classical
Kolmogorov--Sinai entropy of `(X 0, T 0, μ)`. -/
theorem weightedMeasureEntropy_eq_kolmogorovSinaiEntropy_of_weight_first
    [∀ i, MeasurableSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ)
    {a : Fin (m + 1) → ℝ} (ha₀ : a 0 = 1) (ha : ∀ i : Fin m, a i.succ = 0)
    (μ : MeasureTheory.Measure (X 0)) :
    weightedMeasureEntropy T π a μ = MeasureTheory.kolmogorovSinaiEntropy (T 0) μ := by
  rw [weightedMeasureEntropy_def, Finset.sum_eq_single 0]
  · rw [ha₀, ENNReal.ofReal_one, one_mul, towerProj_zero, MeasureTheory.Measure.map_id]
  · intro i _ hi0
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    rw [ha j, ENNReal.ofReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Iterate scaling $h_\mu^{\mathbf{a}}(T_1^k) = k \cdot h_\mu^{\mathbf{a}}(T_1)$ for any
`T 0`-invariant probability measure `μ`. -/
theorem weightedMeasureEntropy_iterate [∀ i, MeasurableSpace (X i)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Measurable (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Measurable (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    (a : Fin (m + 1) → ℝ) {μ : MeasureTheory.Measure (X 0)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.MeasurePreserving (T 0) μ μ) (k : ℕ) :
    weightedMeasureEntropy (fun i ↦ (T i)^[k]) π a μ =
      (k : ℝ≥0∞) * weightedMeasureEntropy T π a μ := by
  rw [weightedMeasureEntropy_def, weightedMeasureEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprob : MeasureTheory.IsProbabilityMeasure (μ.map (towerProj π i)) :=
    ⟨by rw [MeasureTheory.Measure.map_apply (measurable_towerProj hπ i) MeasurableSet.univ,
          Set.preimage_univ, MeasureTheory.measure_univ]⟩
  have hpres := measurePreserving_towerProj_map hT hπ hcomm hμ i
  rw [hpres.kolmogorovSinaiEntropy_iterate k, nsmul_eq_mul, ← mul_assoc,
    mul_comm (ENNReal.ofReal (a i)) (k : ℝ≥0∞), mul_assoc]

end WeightedMeasureEntropy

section SpanningAndSeparated

section
variable (d : ∀ i : Fin (m + 1), MetricSpace (X i))
  (T : ∀ i : Fin (m + 1), X i → X i)
  (π : ∀ i : Fin m, X i.castSucc → X i.succ)

/-- `(a, n, ε)`-spanning predicate: every `x ∈ K` lies within closed `weightedBowenDist ≤ ε`
of some `y ∈ F`. -/
def IsWeightedSpanning (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K F : Set (X 0)) : Prop :=
  ∀ x ∈ K, ∃ y ∈ F, weightedBowenDist d T π a n x y ≤ ε

/-- Definitional unfolding of `IsWeightedSpanning`. -/
lemma isWeightedSpanning_def (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K F : Set (X 0)) :
    IsWeightedSpanning d T π a n ε K F =
      (∀ x ∈ K, ∃ y ∈ F, weightedBowenDist d T π a n x y ≤ ε) := rfl

@[simp, grind =]
lemma isWeightedSpanning_iff (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K F : Set (X 0)) :
    IsWeightedSpanning d T π a n ε K F ↔
      ∀ x ∈ K, ∃ y ∈ F, weightedBowenDist d T π a n x y ≤ ε := Iff.rfl

/-- Minimal cardinality `r_n^{\mathbf{a}}(ε, K)` in `ℕ∞` of a finite `(a, n, ε)`-spanning set for
`K`. -/
noncomputable def weightedSpanMincard (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K : Set (X 0)) : ℕ∞ :=
  ⨅ (F : Finset (X 0)) (_ : IsWeightedSpanning d T π a n ε K F), (F.card : ℕ∞)

/-- Definitional unfolding of `weightedSpanMincard`. -/
lemma weightedSpanMincard_def (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K : Set (X 0)) :
    weightedSpanMincard d T π a n ε K =
      ⨅ (F : Finset (X 0)) (_ : IsWeightedSpanning d T π a n ε K F), (F.card : ℕ∞) := rfl

end

/-- Upper bound `weightedSpanMincard ≤ F.card` from any finite `(a, n, ε)`-spanning set `F`. -/
theorem weightedSpanMincard_le_card
    {d : ∀ i : Fin (m + 1), MetricSpace (X i)}
    {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ}
    {a : Fin (m + 1) → ℝ} {n : ℕ} {ε : ℝ} {K : Set (X 0)} {F : Finset (X 0)}
    (h : IsWeightedSpanning d T π a n ε K F) :
    weightedSpanMincard d T π a n ε K ≤ F.card :=
  iInf₂_le F h

section
variable (d : ∀ i : Fin (m + 1), MetricSpace (X i))
  (T : ∀ i : Fin (m + 1), X i → X i)
  (π : ∀ i : Fin m, X i.castSucc → X i.succ)

@[simp]
lemma weightedSpanMincard_empty (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) :
    weightedSpanMincard d T π a n ε ∅ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have h0 : IsWeightedSpanning d T π a n ε ∅ (∅ : Finset (X 0)) := fun _ hx ↦ hx.elim
  simpa using weightedSpanMincard_le_card h0

/-- A nonempty subset `K` requires at least one point in any `(a, n, ε)`-spanning set. -/
theorem one_le_weightedSpanMincard (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ)
    {K : Set (X 0)} (hK : K.Nonempty) :
    1 ≤ weightedSpanMincard d T π a n ε K := by
  rw [weightedSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ ?_
  obtain ⟨x, hx⟩ := hK
  obtain ⟨y, hyF, _⟩ := hF x hx
  exact_mod_cast Finset.card_pos.mpr ⟨y, hyF⟩

/-- Antitonicity of `ε ↦ weightedSpanMincard d T π a n ε K`. -/
theorem weightedSpanMincard_antitone (a : Fin (m + 1) → ℝ) (n : ℕ) (K : Set (X 0)) :
    Antitone fun ε ↦ weightedSpanMincard d T π a n ε K := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [weightedSpanMincard_def, weightedSpanMincard_def]
  exact iInf_mono fun F ↦ iInf_mono' fun hspan ↦
    ⟨fun x hx ↦ let ⟨y, hyF, hle⟩ := hspan x hx; ⟨y, hyF, hle.trans hε⟩, le_rfl⟩

/-- Monotonicity of `n ↦ weightedSpanMincard d T π a n ε K`. -/
theorem weightedSpanMincard_mono_time (a : Fin (m + 1) → ℝ) (ε : ℝ) (K : Set (X 0)) :
    Monotone fun n ↦ weightedSpanMincard d T π a n ε K := by
  intro n₁ n₂ hn
  dsimp only
  rw [weightedSpanMincard_def, weightedSpanMincard_def]
  exact iInf_mono fun F ↦ iInf_mono' fun hspan ↦
    ⟨fun x hx ↦ let ⟨y, hyF, hle⟩ := hspan x hx
      ⟨y, hyF, (weightedBowenDist_mono_time d T π a x y hn).trans hle⟩, le_rfl⟩

/-- Finiteness of `weightedSpanMincard` on any compact subset `K` for `0 < ε` under
compatible metrics `d i` and continuous `T i`, `π i`. -/
theorem weightedSpanMincard_lt_top_of_isCompact [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {K : Set (X 0)} (hK : IsCompact K) :
    weightedSpanMincard d T π a n ε K < ⊤ := by
  classical
  have hcov : K ⊆ ⋃ x ∈ K, weightedBowenBall d T π a n x ε := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, (mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n x x hε).mpr
      (by simp [hε])⟩
  obtain ⟨F, _, hF_fin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_weightedBowenBall d T π hd hT hπ a n x ε) hcov
  have hspan : IsWeightedSpanning d T π a n ε K hF_fin.toFinset := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hFcov hx)
    refine ⟨y, Finset.mem_coe.mpr (hF_fin.mem_toFinset.mpr hyF), ?_⟩
    rw [weightedBowenDist_comm]
    exact ((mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n y x hε).mp hxy).le
  exact (weightedSpanMincard_le_card hspan).trans_lt (WithTop.coe_lt_top _)

/-- Finiteness of `weightedSpanMincard` on `Set.univ` when `X 0` is compact, `0 < ε`,
the metrics `d i` match `[∀ i, TopologicalSpace (X i)]`, and `T i`, `π i` are continuous. -/
theorem weightedSpanMincard_univ_lt_top
    [instTop : ∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    weightedSpanMincard d T π a n ε Set.univ < ⊤ :=
  weightedSpanMincard_lt_top_of_isCompact d T π hd hT hπ a n hε isCompact_univ

/-- `(a, n, ε)`-separated predicate: `E ⊆ K` and distinct points satisfy `ε < weightedBowenDist`. -/
def IsWeightedSeparated (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K E : Set (X 0)) : Prop :=
  E ⊆ K ∧ E.Pairwise fun x y ↦ ε < weightedBowenDist d T π a n x y

/-- Definitional unfolding of `IsWeightedSeparated`. -/
lemma isWeightedSeparated_def (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K E : Set (X 0)) :
    IsWeightedSeparated d T π a n ε K E =
      (E ⊆ K ∧ E.Pairwise fun x y ↦ ε < weightedBowenDist d T π a n x y) := rfl

@[simp, grind =]
lemma isWeightedSeparated_iff (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K E : Set (X 0)) :
    IsWeightedSeparated d T π a n ε K E ↔
      E ⊆ K ∧ E.Pairwise fun x y ↦ ε < weightedBowenDist d T π a n x y := Iff.rfl

/-- Maximal cardinality `s_n^{\mathbf{a}}(ε, K)` in `ℕ∞` of a finite `(a, n, ε)`-separated subset
of `K`. -/
noncomputable def weightedSepMaxcard (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K : Set (X 0)) : ℕ∞ :=
  ⨆ (E : Finset (X 0)) (_ : IsWeightedSeparated d T π a n ε K E), (E.card : ℕ∞)

/-- Definitional unfolding of `weightedSepMaxcard`. -/
lemma weightedSepMaxcard_def (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K : Set (X 0)) :
    weightedSepMaxcard d T π a n ε K =
      ⨆ (E : Finset (X 0)) (_ : IsWeightedSeparated d T π a n ε K E), (E.card : ℕ∞) := rfl

end

/-- Lower bound `E.card ≤ weightedSepMaxcard` from any finite `(a, n, ε)`-separated set `E`. -/
theorem IsWeightedSeparated.card_le_weightedSepMaxcard
    {d : ∀ i : Fin (m + 1), MetricSpace (X i)}
    {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ}
    {a : Fin (m + 1) → ℝ} {n : ℕ} {ε : ℝ} {K : Set (X 0)} {E : Finset (X 0)}
    (h : IsWeightedSeparated d T π a n ε K E) :
    (E.card : ℕ∞) ≤ weightedSepMaxcard d T π a n ε K :=
  le_iSup₂ (f := fun (E : Finset (X 0)) (_ : IsWeightedSeparated d T π a n ε K E) ↦
    (E.card : ℕ∞)) E h

section
variable (d : ∀ i : Fin (m + 1), MetricSpace (X i))
  (T : ∀ i : Fin (m + 1), X i → X i)
  (π : ∀ i : Fin m, X i.castSucc → X i.succ)

@[simp]
lemma weightedSepMaxcard_empty (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) :
    weightedSepMaxcard d T π a n ε ∅ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  rw [weightedSepMaxcard_def]
  refine iSup₂_le fun E hE ↦ ?_
  have hE0 : E = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hE.1)
  simp [hE0]

/-- Any nonempty subset `K` admits a singleton `(a, n, ε)`-separated subset. -/
theorem one_le_weightedSepMaxcard (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ)
    {K : Set (X 0)} (hK : K.Nonempty) :
    1 ≤ weightedSepMaxcard d T π a n ε K := by
  obtain ⟨x, hx⟩ := hK
  have hsep : IsWeightedSeparated d T π a n ε K ({x} : Finset (X 0)) := by
    rw [Finset.coe_singleton]
    exact ⟨Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton x _⟩
  simpa using hsep.card_le_weightedSepMaxcard

/-- Antitonicity of `ε ↦ weightedSepMaxcard d T π a n ε K`. -/
theorem weightedSepMaxcard_antitone (a : Fin (m + 1) → ℝ) (n : ℕ) (K : Set (X 0)) :
    Antitone fun ε ↦ weightedSepMaxcard d T π a n ε K := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [weightedSepMaxcard_def, weightedSepMaxcard_def]
  exact biSup_mono fun _ hsep ↦
    ⟨hsep.1, fun _ hx _ hy hne ↦ lt_of_le_of_lt hε (hsep.2 hx hy hne)⟩

/-- Monotonicity of `n ↦ weightedSepMaxcard d T π a n ε K`. -/
theorem weightedSepMaxcard_mono_time (a : Fin (m + 1) → ℝ) (ε : ℝ) (K : Set (X 0)) :
    Monotone fun n ↦ weightedSepMaxcard d T π a n ε K := by
  intro n₁ n₂ hn
  dsimp only
  rw [weightedSepMaxcard_def, weightedSepMaxcard_def]
  exact biSup_mono fun _ hsep ↦
    ⟨hsep.1, fun x hx y hy hne ↦
      lt_of_lt_of_le (hsep.2 hx hy hne) (weightedBowenDist_mono_time d T π a x y hn)⟩

/-- Spanning-separated inequality `r_n^{\mathbf{a}}(ε, K) ≤ s_n^{\mathbf{a}}(ε, K)` for `0 < ε`.
-/
theorem weightedSpanMincard_le_weightedSepMaxcard
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (K : Set (X 0)) :
    weightedSpanMincard d T π a n ε K ≤ weightedSepMaxcard d T π a n ε K := by
  classical
  rcases eq_top_or_lt_top (weightedSepMaxcard d T π a n ε K) with htop | hfin
  · exact htop ▸ le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    have h_bdda :
        BddAbove (Finset.card '' {E : Finset (X 0) | IsWeightedSeparated d T π a n ε K E}) :=
      ⟨k, fun _ ⟨E, hE, hcard⟩ ↦ by
        rw [← hcard, ← ENat.natCast_le_natCast, hk]
        exact hE.card_le_weightedSepMaxcard⟩
    have h_nemp :
        (Finset.card '' {E : Finset (X 0) | IsWeightedSeparated d T π a n ε K E}).Nonempty :=
      ⟨0, ∅, by simp [IsWeightedSeparated], Finset.card_empty⟩
    obtain ⟨E, hE, hE_max⟩ := Nat.sSup_mem h_nemp h_bdda
    have hE_span : IsWeightedSpanning d T π a n ε K E := fun x hx ↦ by
      by_contra! hfar
      have hx_not_mem : x ∉ E := fun hxE ↦ by
        have hgt := hfar x hxE
        rw [weightedBowenDist_self] at hgt
        exact hgt.not_ge hε.le
      have hins : IsWeightedSeparated d T π a n ε K (insert x E : Finset (X 0)) := by
        rw [Finset.coe_insert]
        refine ⟨Set.insert_subset hx hE.1, fun u hu v hv huv ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hu with rfl | huE <;>
          rcases Set.mem_insert_iff.mp hv with rfl | hvE
        · exact absurd rfl huv
        · exact hfar v hvE
        · rw [weightedBowenDist_comm]
          exact hfar u huE
        · exact hE.2 huE hvE huv
      have hle_sup := le_csSup h_bdda ⟨insert x E, hins, rfl⟩
      rw [← hE_max, Finset.card_insert_of_notMem hx_not_mem] at hle_sup
      omega
    exact (weightedSpanMincard_le_card hE_span).trans hE.card_le_weightedSepMaxcard

/-- Separated-spanning inequality `s_n^{\mathbf{a}}(ε, K) ≤ r_n^{\mathbf{a}}(ε / 2, K)`. -/
theorem weightedSepMaxcard_le_weightedSpanMincard_half
    (a : Fin (m + 1) → ℝ) (n : ℕ) (ε : ℝ) (K : Set (X 0)) :
    weightedSepMaxcard d T π a n ε K ≤ weightedSpanMincard d T π a n (ε / 2) K := by
  classical
  rw [weightedSepMaxcard_def, weightedSpanMincard_def]
  refine iSup₂_le fun E hE ↦ le_iInf₂ fun F hF ↦ Nat.cast_le.mpr ?_
  have hchoice : ∀ x : X 0, x ∈ E → ∃ y ∈ F, weightedBowenDist d T π a n x y ≤ ε / 2 :=
    fun x hxE ↦ hF x (hE.1 hxE)
  choose f hf_mem hf_dist using hchoice
  refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ E then f x hx else x)
    (fun x hx ↦ by simp only [Finset.mem_coe] at hx ⊢; simpa [hx] using hf_mem x hx) ?_
  intro x₁ hx₁ x₂ hx₂ heq
  simp only [Finset.mem_coe] at hx₁ hx₂
  by_contra hne
  have h1 : weightedBowenDist d T π a n x₁ (f x₁ hx₁) ≤ ε / 2 := hf_dist x₁ hx₁
  have h2 : weightedBowenDist d T π a n x₂ (f x₂ hx₂) ≤ ε / 2 := hf_dist x₂ hx₂
  have hf_eq : f x₁ hx₁ = f x₂ hx₂ := by simpa [hx₁, hx₂] using heq
  have htri : weightedBowenDist d T π a n x₁ x₂ ≤ ε := by
    calc weightedBowenDist d T π a n x₁ x₂
        ≤ weightedBowenDist d T π a n x₁ (f x₁ hx₁) +
            weightedBowenDist d T π a n (f x₁ hx₁) x₂ :=
          weightedBowenDist_triangle d T π a n x₁ (f x₁ hx₁) x₂
      _ = weightedBowenDist d T π a n x₁ (f x₁ hx₁) +
            weightedBowenDist d T π a n x₂ (f x₂ hx₂) := by
          rw [hf_eq, weightedBowenDist_comm d T π a n (f x₂ hx₂) x₂]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  exact (hE.2 hx₁ hx₂ hne).not_ge htri

/-- Finiteness of `weightedSepMaxcard` on any compact subset `K` for `0 < ε` under
compatible metrics `d i` and continuous `T i`, `π i`. -/
theorem weightedSepMaxcard_lt_top_of_isCompact [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {K : Set (X 0)} (hK : IsCompact K) :
    weightedSepMaxcard d T π a n ε K < ⊤ :=
  (weightedSepMaxcard_le_weightedSpanMincard_half d T π a n ε K).trans_lt
    (weightedSpanMincard_lt_top_of_isCompact d T π hd hT hπ a n (half_pos hε) hK)

/-- Finiteness of `weightedSepMaxcard` on `Set.univ` when `X 0` is compact, `0 < ε`,
the metrics `d i` match `[∀ i, TopologicalSpace (X i)]`, and `T i`, `π i` are continuous. -/
theorem weightedSepMaxcard_univ_lt_top
    [instTop : ∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    weightedSepMaxcard d T π a n ε Set.univ < ⊤ :=
  weightedSepMaxcard_lt_top_of_isCompact d T π hd hT hπ a n hε isCompact_univ

end

end SpanningAndSeparated

section RatesAndEntropy

variable (d : ∀ i : Fin (m + 1), MetricSpace (X i))
  (T : ∀ i : Fin (m + 1), X i → X i)
  (π : ∀ i : Fin m, X i.castSucc → X i.succ)
  (a : Fin (m + 1) → ℝ)

/-- Spanning scale rate `r^{\mathbf{a}}(X_1, ε) = limsup_{n → ∞} (1/n) log r_n^{\mathbf{a}}(ε)`. -/
noncomputable def weightedSpanRate (ε : ℝ) : ℝ≥0∞ :=
  (ExpGrowth.expGrowthSup fun n ↦ (weightedSpanMincard d T π a n ε Set.univ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `weightedSpanRate`. -/
lemma weightedSpanRate_def (ε : ℝ) :
    weightedSpanRate d T π a ε =
      (ExpGrowth.expGrowthSup fun n ↦
        (weightedSpanMincard d T π a n ε Set.univ : ℝ≥0∞)).toENNReal := rfl

/-- Separated scale rate `s^{\mathbf{a}}(X_1, ε) = limsup_{n → ∞} (1/n) log s_n^{\mathbf{a}}(ε)`. -/
noncomputable def weightedSepRate (ε : ℝ) : ℝ≥0∞ :=
  (ExpGrowth.expGrowthSup fun n ↦ (weightedSepMaxcard d T π a n ε Set.univ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `weightedSepRate`. -/
lemma weightedSepRate_def (ε : ℝ) :
    weightedSepRate d T π a ε =
      (ExpGrowth.expGrowthSup fun n ↦
        (weightedSepMaxcard d T π a n ε Set.univ : ℝ≥0∞)).toENNReal := rfl

/-- Weighted topological entropy `h^{\mathbf{a}}(X_1) = sup_{ε > 0} r^{\mathbf{a}}(X_1, ε)`. -/
noncomputable def weightedTopEntropy : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), weightedSpanRate d T π a ε

/-- Definitional unfolding of `weightedTopEntropy`. -/
lemma weightedTopEntropy_def :
    weightedTopEntropy d T π a = ⨆ (ε : ℝ) (_ : 0 < ε), weightedSpanRate d T π a ε := rfl

/-- Antitonicity of `ε ↦ weightedSpanRate d T π a ε`. -/
theorem weightedSpanRate_anti : Antitone fun ε ↦ weightedSpanRate d T π a ε := fun _ _ hε ↦
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedSpanMincard_antitone d T π a n Set.univ hε)

/-- Antitonicity of `ε ↦ weightedSepRate d T π a ε`. -/
theorem weightedSepRate_anti : Antitone fun ε ↦ weightedSepRate d T π a ε := fun _ _ hε ↦
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedSepMaxcard_antitone d T π a n Set.univ hε)

/-- Inequality `weightedSpanRate d T π a ε ≤ weightedSepRate d T π a ε` for `0 < ε`. -/
theorem weightedSpanRate_le_weightedSepRate {ε : ℝ} (hε : 0 < ε) :
    weightedSpanRate d T π a ε ≤ weightedSepRate d T π a ε :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedSpanMincard_le_weightedSepMaxcard d T π a n hε Set.univ)

/-- Inequality `weightedSepRate d T π a ε ≤ weightedSpanRate d T π a (ε / 2)`. -/
theorem weightedSepRate_le_weightedSpanRate_half (ε : ℝ) :
    weightedSepRate d T π a ε ≤ weightedSpanRate d T π a (ε / 2) :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (weightedSepMaxcard_le_weightedSpanMincard_half d T π a n ε Set.univ)

/-- Equivalence between `weightedTopEntropy` and its separated-set supremum formula. -/
theorem weightedTopEntropy_eq_sSup_sep :
    weightedTopEntropy d T π a = ⨆ (ε : ℝ) (_ : 0 < ε), weightedSepRate d T π a ε := by
  rw [weightedTopEntropy_def]
  exact le_antisymm
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε (weightedSpanRate_le_weightedSepRate d T π a hε))
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε)
      (weightedSepRate_le_weightedSpanRate_half d T π a ε))

/-- Right-hand limit `lim_{ε → 0⁺} weightedSpanRate d T π a ε = weightedTopEntropy d T π a`. -/
theorem tendsto_weightedSpanRate_weightedTopEntropy :
    Tendsto (fun ε ↦ weightedSpanRate d T π a ε) (𝓝[>] 0) (𝓝 (weightedTopEntropy d T π a)) := by
  have hs : sSup ((fun ε : ℝ ↦ weightedSpanRate d T π a ε) '' Set.Ioi 0) =
      weightedTopEntropy d T π a := by
    rw [sSup_image, weightedTopEntropy_def]; rfl
  exact hs ▸ (weightedSpanRate_anti d T π a).tendsto_nhdsGT 0

/-- Right-hand limit `lim_{ε → 0⁺} weightedSepRate d T π a ε = weightedTopEntropy d T π a`. -/
theorem tendsto_weightedSepRate_weightedTopEntropy :
    Tendsto (fun ε ↦ weightedSepRate d T π a ε) (𝓝[>] 0) (𝓝 (weightedTopEntropy d T π a)) := by
  have hs : sSup ((fun ε : ℝ ↦ weightedSepRate d T π a ε) '' Set.Ioi 0) =
      weightedTopEntropy d T π a := by
    rw [sSup_image, weightedTopEntropy_eq_sSup_sep]; rfl
  exact hs ▸ (weightedSepRate_anti d T π a).tendsto_nhdsGT 0

private lemma expGrowthSup_coe_nonneg_of_one_le {f : ℕ → ℕ∞} (hmono : Monotone f)
    (h1 : 1 ≤ f 0) : 0 ≤ ExpGrowth.expGrowthSup fun n ↦ (f n : ℝ≥0∞) := by
  apply Monotone.expGrowthSup_nonneg (fun _ _ hmn ↦ ENat.toENNReal_mono (hmono hmn))
  intro h0
  have h1' : (1 : ℝ≥0∞) ≤ (f 0 : ℝ≥0∞) := by exact_mod_cast h1
  rw [congrFun h0 0] at h1'
  exact absurd h1' (by simp)

/-- Nonnegativity of the spanning exponential growth rate when `X 0` is nonempty. -/
theorem expGrowthSup_weightedSpanMincard_nonneg [Nonempty (X 0)] (ε : ℝ) :
    0 ≤ ExpGrowth.expGrowthSup
      fun n ↦ (weightedSpanMincard d T π a n ε Set.univ : ℝ≥0∞) :=
  expGrowthSup_coe_nonneg_of_one_le (weightedSpanMincard_mono_time d T π a ε Set.univ)
    (one_le_weightedSpanMincard d T π a 0 ε Set.univ_nonempty)

/-- Nonnegativity of the separated exponential growth rate when `X 0` is nonempty. -/
theorem expGrowthSup_weightedSepMaxcard_nonneg [Nonempty (X 0)] (ε : ℝ) :
    0 ≤ ExpGrowth.expGrowthSup
      fun n ↦ (weightedSepMaxcard d T π a n ε Set.univ : ℝ≥0∞) :=
  expGrowthSup_coe_nonneg_of_one_le (weightedSepMaxcard_mono_time d T π a ε Set.univ)
    (one_le_weightedSepMaxcard d T π a 0 ε Set.univ_nonempty)

end RatesAndEntropy


end Papers.arxiv_2109_11786
