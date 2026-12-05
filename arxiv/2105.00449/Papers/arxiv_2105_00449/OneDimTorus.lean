module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.TorusCompression
public import Papers.arxiv_2105_00449.OrderPreservation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-Dimensional Discrete Torus Compression Theorem

Moment identities for the ignored vertex set on the one-dimensional discrete torus $C_{n+3}$,
the Paley–Zygmund concentration inequality for nonnegative $L^2$ random variables, and both parts of
the probabilistic graph-compression theorem for zero-field Ising models with i.i.d. standard
Gaussian couplings. All results are proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».gaussAbsLtProb`: standard Gaussian interval probability
  $\theta = \int_{-\delta}^{\delta} e^{-\xi^2/2}/\sqrt{2\pi}\,d\xi$.
- `Papers.«arxiv-2105.00449».prob_biInter_abs_lt`: product probability formula over finite sets of
  independent standard Gaussian variables.
- `Papers.«arxiv-2105.00449».integral_card_ignoredVerts`,
  `Papers.«arxiv-2105.00449».integral_sq_card_ignoredVerts`: first and second moments of
  $|V \setminus V_0(\delta)|$ on `cycleGraph (n + 3)`.
- `Papers.«arxiv-2105.00449».paleyZygmund_nonneg`: Paley–Zygmund lower tail bound.
- `Papers.«arxiv-2105.00449».sup_abs_sub_splice_lt_iff_forall`,
  `Papers.«arxiv-2105.00449».prob_cycleGraph_compression_inter`: conditional/intersection
  compression estimate (`thm4a`).
- `Papers.«arxiv-2105.00449».prob_cycleGraph_compression_pow_le`,
  `Papers.«arxiv-2105.00449».prob_cycleGraph_compression_pow_eventually`: finite-size and
  asymptotic power-law compression estimates (`thm4b`).
- `Papers.«arxiv-2105.00449».cycleGraph_four_thm4_sanity`: non-vacuity witness on `cycleGraph 4`.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 4.1 (`lem42`, lines 746–794): `gaussAbsLtProb`, `integral_card_ignoredVerts`,
  `integral_sq_card_ignoredVerts`.
- Section 4.1 (`thm4`, `thm4a`, `thm4b`, lines 659–675, 796–844): `paleyZygmund_nonneg`,
  `prob_cycleGraph_compression_inter`, `prob_cycleGraph_compression_pow_le`,
  `prob_cycleGraph_compression_pow_eventually`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset ProbabilityTheory SimpleGraph MeasureTheory Filter

section GaussianIntervalProb

/-- Standard Gaussian interval probability
$\theta(\delta) = \int_{-\delta}^{\delta} \frac{e^{-\xi^2 / 2}}{\sqrt{2\pi}}\,d\xi$. -/
noncomputable def gaussAbsLtProb (δ : ℝ) : ℝ :=
  ∫ ξ in (-δ)..δ, Real.exp (-ξ ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `gaussAbsLtProb`. -/
theorem gaussAbsLtProb_def (δ : ℝ) :
    gaussAbsLtProb δ =
      ∫ ξ in (-δ)..δ, Real.exp (-ξ ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rfl

/-- Closed form of `gaussAbsLtProb δ` in terms of `TauCeti.Real.erf`. -/
theorem gaussAbsLtProb_eq_erf (δ : ℝ) :
    gaussAbsLtProb δ = TauCeti.Real.erf (δ / Real.sqrt 2) := by
  rw [gaussAbsLtProb_def]
  have hfun :
      (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
        gaussianPDFReal 0 1 := by
    ext ξ
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, div_eq_inv_mul]
    congr 2
    ring
  rw [hfun, TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (-δ) δ]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div, TauCeti.Real.erf_neg]
  ring

/-- For `0 ≤ δ`, `gaussAbsLtProb δ` equals `(gaussianReal 0 1).real (Set.Ioo (-δ) δ)`. -/
theorem gaussAbsLtProb_eq_measureReal_Ioo {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussAbsLtProb δ = (gaussianReal 0 1).real (Set.Ioo (-δ) δ) := by
  rw [gaussAbsLtProb_eq_erf,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (m := 0) (v := 1)
      (l := -δ) (r := δ) (s := Set.Ioo (-δ) δ) one_ne_zero (by linarith)
      Set.Subset.rfl Set.Ioo_subset_Icc_self]
  simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg]
  ring

/-- `gaussAbsLtProb δ` is strictly positive for `0 < δ`. -/
theorem gaussAbsLtProb_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gaussAbsLtProb δ := by
  rw [gaussAbsLtProb_eq_erf]
  exact TauCeti.Real.erf_pos (by positivity)

/-- `gaussAbsLtProb δ` is nonnegative for `0 ≤ δ`. -/
theorem gaussAbsLtProb_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ gaussAbsLtProb δ := by
  rw [gaussAbsLtProb_eq_erf]
  exact TauCeti.Real.erf_nonneg (by positivity)

/-- `gaussAbsLtProb δ` is strictly less than `1` for every real `δ`. -/
theorem gaussAbsLtProb_lt_one (δ : ℝ) : gaussAbsLtProb δ < 1 := by
  rw [gaussAbsLtProb_eq_erf]
  exact TauCeti.Real.erf_lt_one _

/-- For a standard Gaussian random variable `X`, `P(|X| < δ) = gaussAbsLtProb δ` when `0 ≤ δ`. -/
theorem prob_abs_lt_eq_gaussAbsLtProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | |X ω| < δ} = gaussAbsLtProb δ := by
  have hset : {x : ℝ | |x| < δ} = Set.Ioo (-δ) δ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
  have hmeas : MeasurableSet {x : ℝ | |x| < δ} := by
    rw [hset]
    exact measurableSet_Ioo
  rw [hX.measureReal_eq hmeas, hset, gaussAbsLtProb_eq_measureReal_Ioo hδ]

/-- For mutually independent standard Gaussian random variables, the probability that all variables
in a finite set `S` satisfy `|X i| < δ` equals `(gaussAbsLtProb δ) ^ S.card`. -/
theorem prob_biInter_abs_lt {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (S : Finset ι) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real (⋂ i ∈ S, {ω | |X i ω| < δ}) = gaussAbsLtProb δ ^ S.card := by
  have hpre : ∀ i : ι, {ω | |X i ω| < δ} = X i ⁻¹' Set.Ioo (-δ) δ := fun i ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  simp_rw [hpre]
  have hmeas :
      P (⋂ i ∈ S, X i ⁻¹' Set.Ioo (-δ) δ) =
        ∏ i ∈ S, P (X i ⁻¹' Set.Ioo (-δ) δ) :=
    hindep.measure_inter_preimage_eq_mul S (fun _ _ ↦ measurableSet_Ioo)
  rw [Measure.real, hmeas, ENNReal.toReal_prod]
  calc ∏ i ∈ S, (P (X i ⁻¹' Set.Ioo (-δ) δ)).toReal
      = ∏ i ∈ S, P.real {ω | |X i ω| < δ} := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← hpre i, Measure.real]
    _ = ∏ _i ∈ S, gaussAbsLtProb δ :=
          Finset.prod_congr rfl fun i _ ↦ prob_abs_lt_eq_gaussAbsLtProb (hX i) hδ
    _ = gaussAbsLtProb δ ^ S.card := Finset.prod_const _

end GaussianIntervalProb

section Lemma42

private lemma nullMeasurableSet_abs_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (δ : ℝ) :
    NullMeasurableSet {ω | |X ω| < δ} P := by
  have hpre : {ω | |X ω| < δ} = X ⁻¹' Set.Ioo (-δ) δ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  rw [hpre]
  have hmeas : MeasurableSet (hX.mk X ⁻¹' Set.Ioo (-δ) δ) :=
    measurableSet_Ioo.preimage hX.measurable_mk
  refine hmeas.nullMeasurableSet.congr ?_
  filter_upwards [hX.ae_eq_mk] with ω hω
  simp only [Set.mem_preimage, hω]

private lemma nullMeasurableSet_biInter_abs_lt {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) (δ : ℝ) :
    NullMeasurableSet (⋂ i ∈ S, {ω | |X i ω| < δ}) P :=
  NullMeasurableSet.biInter S.countable_toSet fun i _ ↦ nullMeasurableSet_abs_lt (hX i) δ

private lemma integral_indicator_one_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s P) :
    ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
  obtain ⟨t, _, htm, hts⟩ := hs.exists_measurable_subset_ae_eq
  have h_ae : s.indicator (1 : Ω → ℝ) =ᵐ[P] t.indicator 1 := by
    filter_upwards [hts] with ω hω
    by_cases ht : ω ∈ t
    · simp [ht, hω.mp ht]
    · simp [ht, mt hω.mpr ht]
  rw [integral_congr_ae h_ae, integral_indicator_one htm, measureReal_congr hts]

private noncomputable def cycleIncidentEdges (n : ℕ) (x : Fin (n + 3)) :
    Finset (cycleGraph (n + 3)).edgeSet :=
  {cycleEdgeEquiv n (x - 1), cycleEdgeEquiv n x}

private lemma cycleEdgeEquiv_sub_one_ne (n : ℕ) (x : Fin (n + 3)) :
    cycleEdgeEquiv n (x - 1) ≠ cycleEdgeEquiv n x := by
  intro h
  have hx : x - 1 = x := (cycleEdgeEquiv n).injective h
  have h1 : (1 : Fin (n + 3)) = 0 := by
    have : (-1 : Fin (n + 3)) = 0 := by simpa using congrArg (· - x) hx
    exact neg_eq_zero.mp this
  have hv : (1 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h1
  change 1 % (n + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma card_cycleIncidentEdges (n : ℕ) (x : Fin (n + 3)) :
    (cycleIncidentEdges n x).card = 2 :=
  Finset.card_pair (cycleEdgeEquiv_sub_one_ne n x)

private lemma mem_ignoredVerts_cycleGraph_iff (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) (δ : ℝ) (x : Fin (n + 3)) :
    x ∈ ignoredVerts (cycleGraph (n + 3)) J δ ↔
      ∀ b ∈ cycleIncidentEdges n x, |J b| < δ := by
  rw [mem_ignoredVerts_iff]
  constructor
  · intro h b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · have hadj : (cycleGraph (n + 3)).Adj x (x - 1) := by
        rw [SimpleGraph.cycleGraph_adj]
        left
        simp
      have heq : cycleEdgeEquiv n (x - 1) = ⟨s(x, x - 1), hadj⟩ := by
        apply Subtype.ext
        rw [cycleEdgeEquiv_apply, sub_add_cancel]
        exact Sym2.eq_swap
      rw [heq]
      exact h (x - 1) hadj
    · rw [Finset.mem_singleton.mp hb']
      have hadj : (cycleGraph (n + 3)).Adj x (x + 1) := by
        rw [SimpleGraph.cycleGraph_adj]
        right
        simp
      have heq : cycleEdgeEquiv n x = ⟨s(x, x + 1), hadj⟩ :=
        Subtype.ext (cycleEdgeEquiv_apply n x)
      rw [heq]
      exact h (x + 1) hadj
  · intro h y hy
    rcases SimpleGraph.cycleGraph_adj.mp hy with hxy | hyx
    · have hy_eq : y = x - 1 := by
        calc y = x - (x - y) := (sub_sub_cancel x y).symm
          _ = x - 1 := by rw [hxy]
      subst hy_eq
      have heq : (⟨s(x, x - 1), hy⟩ : (cycleGraph (n + 3)).edgeSet) =
          cycleEdgeEquiv n (x - 1) := by
        apply Subtype.ext
        rw [cycleEdgeEquiv_apply, sub_add_cancel]
        exact Sym2.eq_swap
      rw [heq]
      exact h _ (Finset.mem_insert_self _ _)
    · have hy_eq : x + 1 = y := by
        calc x + 1 = x + (y - x) := by rw [hyx]
          _ = y := add_sub_cancel x y
      subst hy_eq
      have heq : (⟨s(x, x + 1), hy⟩ : (cycleGraph (n + 3)).edgeSet) =
          cycleEdgeEquiv n x :=
        Subtype.ext (cycleEdgeEquiv_apply n x).symm
      rw [heq]
      exact h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma fin_add_three_sub_one_ne_add_one (n : ℕ) (i : Fin (n + 3)) :
    i - 1 ≠ i + 1 := by
  intro h
  have h2 : (2 : Fin (n + 3)) = 0 := by
    calc (2 : Fin (n + 3)) = 1 + 1 := rfl
      _ = (i + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have hv : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h2
  change 2 % (n + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_add_three_sub_one_ne_self (n : ℕ) (i : Fin (n + 3)) :
    i - 1 ≠ i := fun h ↦
  cycleEdgeEquiv_sub_one_ne n i (congrArg (cycleEdgeEquiv n) h)

private lemma fin_add_three_self_ne_add_one (n : ℕ) (i : Fin (n + 3)) :
    i ≠ i + 1 := fun h ↦
  fin_add_three_sub_one_ne_self n (i + 1) (by rw [add_sub_cancel_right]; exact h)

private lemma card_union_cycleIncidentEdges_add_one (n : ℕ) (i : Fin (n + 3)) :
    (cycleIncidentEdges n i ∪ cycleIncidentEdges n (i + 1)).card = 3 := by
  have hunion :
      cycleIncidentEdges n i ∪ cycleIncidentEdges n (i + 1) =
        {cycleEdgeEquiv n (i - 1), cycleEdgeEquiv n i, cycleEdgeEquiv n (i + 1)} := by
    ext b
    simp only [cycleIncidentEdges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      add_sub_cancel_right]
    tauto
  rw [hunion]
  have h1 : cycleEdgeEquiv n (i - 1) ∉
      ({cycleEdgeEquiv n i, cycleEdgeEquiv n (i + 1)} :
        Finset (cycleGraph (n + 3)).edgeSet) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ fin_add_three_sub_one_ne_self n i ((cycleEdgeEquiv n).injective h),
      fun h ↦ fin_add_three_sub_one_ne_add_one n i ((cycleEdgeEquiv n).injective h)⟩
  have h2 : cycleEdgeEquiv n i ≠ cycleEdgeEquiv n (i + 1) :=
    fun h ↦ fin_add_three_self_ne_add_one n i ((cycleEdgeEquiv n).injective h)
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

private lemma card_union_cycleIncidentEdges_sub_one (n : ℕ) (i : Fin (n + 3)) :
    (cycleIncidentEdges n i ∪ cycleIncidentEdges n (i - 1)).card = 3 := by
  rw [Finset.union_comm]
  have h := card_union_cycleIncidentEdges_add_one n (i - 1)
  simpa [sub_add_cancel] using h

private lemma card_union_cycleIncidentEdges_of_ne (n : ℕ) {i j : Fin (n + 3)}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card = 4 := by
  have hdisj : Disjoint (cycleIncidentEdges n i) (cycleIncidentEdges n j) := by
    rw [Finset.disjoint_left]
    intro b hbi hbj
    simp only [cycleIncidentEdges, Finset.mem_insert, Finset.mem_singleton] at hbi hbj
    rcases hbi with rfl | rfl <;> rcases hbj with hb | hb
    · exact h0 (by
        have := congrArg (· + 1) ((cycleEdgeEquiv n).injective hb.symm)
        simpa [sub_add_cancel] using this)
    · exact h2 ((cycleEdgeEquiv n).injective hb.symm)
    · exact h1 (by
        calc j = (j - 1) + 1 := (sub_add_cancel j 1).symm
          _ = i + 1 := by rw [(cycleEdgeEquiv n).injective hb])
    · exact h0 ((cycleEdgeEquiv n).injective hb.symm)
  rw [Finset.card_union_of_disjoint hdisj, card_cycleIncidentEdges, card_cycleIncidentEdges]

private lemma card_cycle_triple (n : ℕ) (i : Fin (n + 3)) :
    ({i - 1, i, i + 1} : Finset (Fin (n + 3))).card = 3 := by
  have h1 : i - 1 ∉ ({i, i + 1} : Finset (Fin (n + 3))) := by
    simp [fin_add_three_sub_one_ne_self n i, fin_add_three_sub_one_ne_add_one n i]
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair (fin_add_three_self_ne_add_one n i)]

private lemma card_sdiff_cycle_triple (n : ℕ) (i : Fin (n + 3)) :
    (Finset.univ \ ({i - 1, i, i + 1} : Finset (Fin (n + 3)))).card = n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_cycle_triple]
  omega

private lemma card_ignoredVerts_eq_sum_omega {Ω : Type*} (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ) (δ : ℝ) (ω : Ω) :
    ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) =
      ∑ x : Fin (n + 3),
        (⋂ b ∈ cycleIncidentEdges n x, {ω' | |J b ω'| < δ}).indicator (1 : Ω → ℝ) ω := by
  classical
  have hcard :
      ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) =
        ∑ x : Fin (n + 3),
          if x ∈ ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx0 : x ∈ ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ
  · have hx := (mem_ignoredVerts_cycleGraph_iff n (fun b ↦ J b ω) δ x).mp hx0
    have hmem : ω ∈ ⋂ b ∈ cycleIncidentEdges n x, {ω' | |J b ω'| < δ} := by simpa using hx
    simp only [hx0, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  · have hnot_all : ¬ ∀ b ∈ cycleIncidentEdges n x, |J b ω| < δ := fun h ↦
      hx0 ((mem_ignoredVerts_cycleGraph_iff n (fun b ↦ J b ω) δ x).mpr h)
    have hnot : ω ∉ ⋂ b ∈ cycleIncidentEdges n x, {ω' | |J b ω'| < δ} := by simpa using hnot_all
    simp only [hx0, ↓reduceIte, Set.indicator_of_notMem hnot]

/-- The ignored-vertex count `((ignoredVerts ...).card : ℝ)` belongs to `L²(P)`. -/
theorem memLp_card_ignoredVerts_cycleGraph {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ)
    (hJ : ∀ b, AEMeasurable (J b) P) (δ : ℝ) :
    MemLp (fun ω ↦ ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ)) 2 P := by
  let X : Fin (n + 3) → Ω → ℝ := fun x ↦
    (⋂ b ∈ cycleIncidentEdges n x, {ω | |J b ω| < δ}).indicator (1 : Ω → ℝ)
  have hX : ∀ x : Fin (n + 3), MemLp (X x) 2 P := fun x ↦
    MeasureTheory.memLp_indicator_const 2
      (nullMeasurableSet_biInter_abs_lt hJ (cycleIncidentEdges n x) δ)
      (1 : ℝ) (Or.inr (measure_ne_top P _))
  have hsum : MemLp (fun ω ↦ ∑ x : Fin (n + 3), X x ω) 2 P := by
    simpa [Finset.sum_apply] using memLp_finsetSum Finset.univ fun x _ ↦ hX x
  refine hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (card_ignoredVerts_eq_sum_omega n J δ ω).symm

/-- First moment of the ignored vertex count on `cycleGraph (n + 3)`:
$\mathbb{E}[|V \setminus V_0(\delta)|] = (n + 3)\theta^2$. -/
theorem integral_card_ignoredVerts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ)
    (hindep : iIndepFun J P) (hJ : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) ∂P =
      ((n + 3 : ℕ) : ℝ) * gaussAbsLtProb δ ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X : Fin (n + 3) → Ω → ℝ := fun x ↦
    (⋂ b ∈ cycleIncidentEdges n x, {ω | |J b ω| < δ}).indicator (1 : Ω → ℝ)
  have hX_int : ∀ x ∈ (Finset.univ : Finset (Fin (n + 3))), Integrable (X x) P := fun x _ ↦
    (MeasureTheory.memLp_indicator_const 2
      (nullMeasurableSet_biInter_abs_lt (fun b ↦ (hJ b).aemeasurable)
        (cycleIncidentEdges n x) δ)
      (1 : ℝ) (Or.inr (measure_ne_top P _))).integrable one_le_two
  have hZ : (fun ω ↦ ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ)) =
      fun ω ↦ ∑ x : Fin (n + 3), X x ω := by
    ext ω
    exact card_ignoredVerts_eq_sum_omega n J δ ω
  rw [hZ, integral_finsetSum Finset.univ hX_int]
  have hterm : ∀ x : Fin (n + 3), ∫ ω, X x ω ∂P = gaussAbsLtProb δ ^ 2 := fun x ↦ by
    dsimp only [X]
    rw [integral_indicator_one_of_nullMeasurableSet
      (nullMeasurableSet_biInter_abs_lt (fun b ↦ (hJ b).aemeasurable)
        (cycleIncidentEdges n x) δ)]
    rw [prob_biInter_abs_lt (cycleIncidentEdges n x) hindep hJ hδ, card_cycleIncidentEdges]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Second moment of the ignored vertex count on `cycleGraph (n + 3)`:
$\mathbb{E}[|V \setminus V_0(\delta)|^2] = (n+3)\theta^2(1 + 2\theta - 3\theta^2 + (n+3)\theta^2)$.
-/
theorem integral_sq_card_ignoredVerts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ)
    (hindep : iIndepFun J P) (hJ : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) ^ 2 ∂P =
      ((n + 3 : ℕ) : ℝ) * gaussAbsLtProb δ ^ 2 *
        (1 + 2 * gaussAbsLtProb δ - 3 * gaussAbsLtProb δ ^ 2 +
          ((n + 3 : ℕ) : ℝ) * gaussAbsLtProb δ ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let E : Fin (n + 3) → Set Ω := fun x ↦ ⋂ b ∈ cycleIncidentEdges n x, {ω | |J b ω| < δ}
  let X : Fin (n + 3) → Ω → ℝ := fun x ↦ (E x).indicator (1 : Ω → ℝ)
  have hZ2 :
      (fun ω ↦ ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) ^ 2) =
        fun ω ↦ ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), X i ω * X j ω := by
    ext ω
    rw [card_ignoredVerts_eq_sum_omega n J δ ω, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hprod_ind : ∀ i j : Fin (n + 3),
      (fun ω ↦ X i ω * X j ω) =
        (⋂ b ∈ cycleIncidentEdges n i ∪ cycleIncidentEdges n j, {ω | |J b ω| < δ}).indicator
          (1 : Ω → ℝ) := by
    intro i j
    ext ω
    have hinter : E i ∩ E j =
        ⋂ b ∈ cycleIncidentEdges n i ∪ cycleIncidentEdges n j, {ω' | |J b ω'| < δ} := by
      ext ω'
      simp only [E, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ b hb ↦ hb.elim (h1 b) (h2 b),
        fun h ↦ ⟨fun b hb ↦ h b (Or.inl hb), fun b hb ↦ h b (Or.inr hb)⟩⟩
    rw [← hinter]
    dsimp only [X]
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [hi, hj]
  have hinner_int : ∀ i j : Fin (n + 3),
      Integrable (fun ω ↦ X i ω * X j ω) P := fun i j ↦ by
    rw [hprod_ind i j]
    exact (MeasureTheory.memLp_indicator_const 2
      (nullMeasurableSet_biInter_abs_lt (fun b ↦ (hJ b).aemeasurable)
        (cycleIncidentEdges n i ∪ cycleIncidentEdges n j) δ)
      (1 : ℝ) (Or.inr (measure_ne_top P _))).integrable one_le_two
  have hprod_int : ∀ i ∈ (Finset.univ : Finset (Fin (n + 3))),
      Integrable (fun ω ↦ ∑ j : Fin (n + 3), X i ω * X j ω) P := fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hinner_int i j
  rw [hZ2, integral_finsetSum Finset.univ hprod_int]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hinner_int _ j)]
  have hpair_val : ∀ i j : Fin (n + 3),
      ∫ ω, X i ω * X j ω ∂P =
        gaussAbsLtProb δ ^ (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card := fun i j ↦ by
    rw [hprod_ind i j, integral_indicator_one_of_nullMeasurableSet
      (nullMeasurableSet_biInter_abs_lt (fun b ↦ (hJ b).aemeasurable)
        (cycleIncidentEdges n i ∪ cycleIncidentEdges n j) δ)]
    exact prob_biInter_abs_lt (cycleIncidentEdges n i ∪ cycleIncidentEdges n j) hindep hJ hδ
  simp_rw [hpair_val]
  let θ := gaussAbsLtProb δ
  have hrow : ∀ i : Fin (n + 3),
      ∑ j : Fin (n + 3), gaussAbsLtProb δ ^ (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card =
        θ ^ 2 + 2 * θ ^ 3 + (n : ℝ) * θ ^ 4 := fun i ↦ by
    let T : Finset (Fin (n + 3)) := {i - 1, i, i + 1}
    rw [← Finset.sum_sdiff (Finset.subset_univ T)]
    have hT_sum :
        ∑ j ∈ T, θ ^ (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card =
          θ ^ 2 + 2 * θ ^ 3 := by
      have hm1 : i - 1 ∉ ({i, i + 1} : Finset (Fin (n + 3))) := by
        simp [fin_add_three_sub_one_ne_self n i, fin_add_three_sub_one_ne_add_one n i]
      rw [Finset.sum_insert hm1, Finset.sum_pair (fin_add_three_self_ne_add_one n i),
        card_union_cycleIncidentEdges_sub_one n i, Finset.union_idempotent,
        card_cycleIncidentEdges n i, card_union_cycleIncidentEdges_add_one n i]
      ring
    have hcomp_sum :
        ∑ j ∈ Finset.univ \ T, θ ^ (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card =
          (n : ℝ) * θ ^ 4 := by
      have hconst :
          ∑ j ∈ Finset.univ \ T, θ ^ (cycleIncidentEdges n i ∪ cycleIncidentEdges n j).card =
            ∑ _j ∈ Finset.univ \ T, θ ^ 4 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnot : j ∉ T := (Finset.mem_sdiff.mp hj).2
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [card_union_cycleIncidentEdges_of_ne n hnot.2.1 hnot.2.2 hnot.1]
      rw [hconst, Finset.sum_const, card_sdiff_cycle_triple n i, nsmul_eq_mul]
    rw [hcomp_sum, hT_sum]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [θ]
  push_cast
  ring

end Lemma42

section PaleyZygmund

private lemma sq_integral_mul_le_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf2_pos : 0 < ∫ ω, f ω ^ 2 ∂P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  let a := ∫ ω, f ω ^ 2 ∂P
  let b := ∫ ω, f ω * g ω ∂P
  let c := ∫ ω, g ω ^ 2 ∂P
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  have h1 : Integrable (fun ω ↦ a ^ 2 * g ω ^ 2 - 2 * a * b * (f ω * g ω)) P :=
    (hg2.const_mul (a ^ 2)).sub (hfg.const_mul (2 * a * b))
  have hnonneg : 0 ≤ ∫ ω, (a * g ω - b * f ω) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hfun : (fun ω ↦ (a * g ω - b * f ω) ^ 2) =
      fun ω ↦ (a ^ 2 * g ω ^ 2 - 2 * a * b * (f ω * g ω)) + b ^ 2 * f ω ^ 2 := by
    ext ω
    ring
  have hid : ∫ ω, (a * g ω - b * f ω) ^ 2 ∂P = a * (a * c - b ^ 2) := by
    rw [hfun, integral_add h1 (hf2.const_mul (b ^ 2)),
      integral_sub (hg2.const_mul (a ^ 2)) (hfg.const_mul (2 * a * b)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    change a ^ 2 * c - 2 * a * b * b + b ^ 2 * a = a * (a * c - b ^ 2)
    ring
  rw [hid] at hnonneg
  have hdiff : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hnonneg hf2_pos
  linarith

/-- Paley–Zygmund concentration inequality for a nonnegative $L^2$ random variable:
for $0 \le t \le \mathbb{E}[Z]$ and $\mathbb{E}[Z^2] > 0$,
$\left(1 - \frac{t}{\mathbb{E}[Z]}\right)^2 \frac{\mathbb{E}[Z]^2}{\mathbb{E}[Z^2]} \le
\mathbb{P}(Z \ge t)$. -/
theorem paleyZygmund_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hZ2_pos : 0 < ∫ ω, Z ω ^ 2 ∂P)
    {t : ℝ} (ht_nonneg : 0 ≤ t) (ht_le : t ≤ ∫ ω, Z ω ∂P) :
    (1 - t / ∫ ω, Z ω ∂P) ^ 2 * ((∫ ω, Z ω ∂P) ^ 2 / ∫ ω, Z ω ^ 2 ∂P) ≤
      P.real {ω | t ≤ Z ω} := by
  by_cases hEZ_zero : ∫ ω, Z ω ∂P = 0
  · rw [hEZ_zero, div_zero, zero_pow two_ne_zero, zero_div, mul_zero]
    exact ENNReal.toReal_nonneg
  let S : Set Ω := {ω | t ≤ Z ω}
  have hS_nm : NullMeasurableSet S P :=
    aestronglyMeasurable_const.nullMeasurableSet_le hZ.aestronglyMeasurable
  let ind : Ω → ℝ := S.indicator (1 : Ω → ℝ)
  have hind_Lp : MemLp ind 2 P :=
    MeasureTheory.memLp_indicator_const 2 hS_nm (1 : ℝ) (Or.inr (measure_ne_top P S))
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hZind_int : Integrable (fun ω ↦ Z ω * ind ω) P := hZ.integrable_mul hind_Lp
  have hpt : ∀ ω, Z ω ≤ Z ω * ind ω + t := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have htZ : t ≤ Z ω := hω
      simp only [ind, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      linarith
    · have hZt : Z ω < t := lt_of_not_ge hω
      simp only [ind, Set.indicator_of_notMem hω, mul_zero, zero_add]
      exact hZt.le
  have hint_le : ∫ ω, Z ω ∂P ≤ ∫ ω, Z ω * ind ω ∂P + t := by
    have hsum_int : Integrable (fun ω ↦ Z ω * ind ω + t) P :=
      hZind_int.add (integrable_const t)
    have h1 := integral_mono hZ_int hsum_int hpt
    have h2 : ∫ ω, (Z ω * ind ω + t) ∂P = ∫ ω, Z ω * ind ω ∂P + t := by
      rw [integral_add hZind_int (integrable_const t), integral_const, probReal_univ, one_smul]
    exact h1.trans_eq h2
  have hsub_nonneg : 0 ≤ ∫ ω, Z ω ∂P - t := sub_nonneg.mpr ht_le
  have hsub_le : ∫ ω, Z ω ∂P - t ≤ ∫ ω, Z ω * ind ω ∂P := by linarith
  have hZind_nonneg : 0 ≤ ∫ ω, Z ω * ind ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hZ_nonneg ω)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hsq_le : (∫ ω, Z ω ∂P - t) ^ 2 ≤ (∫ ω, Z ω * ind ω ∂P) ^ 2 := by
    nlinarith
  have hcs := sq_integral_mul_le_of_memLp hZ hind_Lp hZ2_pos
  have hind_sq : (fun ω ↦ ind ω ^ 2) = ind := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [ind, hω]
  have hind_int : ∫ ω, ind ω ^ 2 ∂P = P.real S := by
    rw [hind_sq]
    exact integral_indicator_one_of_nullMeasurableSet hS_nm
  rw [hind_int] at hcs
  have hcomb : (∫ ω, Z ω ∂P - t) ^ 2 ≤ (∫ ω, Z ω ^ 2 ∂P) * P.real S := hsq_le.trans hcs
  have hdiv : (∫ ω, Z ω ∂P - t) ^ 2 / ∫ ω, Z ω ^ 2 ∂P ≤ P.real S :=
    (div_le_iff₀' hZ2_pos).mpr hcomb
  have hid :
      (1 - t / ∫ ω, Z ω ∂P) ^ 2 * ((∫ ω, Z ω ∂P) ^ 2 / ∫ ω, Z ω ^ 2 ∂P) =
        (∫ ω, Z ω ∂P - t) ^ 2 / ∫ ω, Z ω ^ 2 ∂P := by
    field_simp [hEZ_zero, hZ2_pos.ne']
  rw [hid]
  exact hdiv

end PaleyZygmund

section Theorem4PartA

/-- Equivalence between `Finset.sup'` over `(σ, τ)` of energy compression errors and universal
quantification over all spin configuration pairs `(σ, τ)`. -/
theorem sup_abs_sub_splice_lt_iff_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (J : G.edgeSet → ℝ)
    (V₀ : Finset V) [DecidablePred (· ∈ V₀)] (B : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun p : (V → Bool) × (V → Bool) ↦
          |isingEnergy G J 0 p.1 - isingEnergy G J 0 (spliceConfig V₀ p.1 p.2)|) < B ↔
      ∀ σ τ : V → Bool,
        |isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig V₀ σ τ)| < B := by
  rw [Finset.sup'_lt_iff]
  constructor
  · intro h σ τ
    exact h (σ, τ) (Finset.mem_univ (σ, τ))
  · rintro h ⟨σ, τ⟩ _
    exact h σ τ

private lemma exists_edge_ge_and_card_le_of_card_ignoredVerts_lt (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) {δ : ℝ}
    (hcard : (ignoredVerts (cycleGraph (n + 3)) J δ).card < n + 3) :
    (∃ b : (cycleGraph (n + 3)).edgeSet, δ ≤ |J b|) ∧
      (ignoredVerts (cycleGraph (n + 3)) J δ).card ≤ n + 1 := by
  have hsub : ∃ x : Fin (n + 3), x ∉ ignoredVerts (cycleGraph (n + 3)) J δ := by
    by_contra hall
    push Not at hall
    have huniv : ignoredVerts (cycleGraph (n + 3)) J δ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨x, hx⟩ := hsub
  rw [mem_ignoredVerts_iff] at hx
  push Not at hx
  obtain ⟨y, hxy, hy⟩ := hx
  have hne : x ≠ y := (cycleGraph (n + 3)).ne_of_adj hxy
  have hx_ret : x ∈ retainedVerts (cycleGraph (n + 3)) J δ :=
    (mem_retainedVerts_iff (cycleGraph (n + 3)) J δ x).mpr ⟨y, hxy, hy⟩
  have hy_ret : y ∈ retainedVerts (cycleGraph (n + 3)) J δ := by
    refine (mem_retainedVerts_iff (cycleGraph (n + 3)) J δ y).mpr ⟨x, hxy.symm, ?_⟩
    have hswap : (⟨s(y, x), hxy.symm⟩ : (cycleGraph (n + 3)).edgeSet) = ⟨s(x, y), hxy⟩ :=
      Subtype.ext Sym2.eq_swap
    rwa [hswap]
  have hpair_sub : {x, y} ⊆ retainedVerts (cycleGraph (n + 3)) J δ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_ret
    · rw [Finset.mem_singleton.mp hz']
      exact hy_ret
  have hret_ge : 2 ≤ (retainedVerts (cycleGraph (n + 3)) J δ).card := by
    calc 2 = ({x, y} : Finset (Fin (n + 3))).card := (Finset.card_pair hne).symm
      _ ≤ (retainedVerts (cycleGraph (n + 3)) J δ).card := Finset.card_le_card hpair_sub
  have hign_eq :
      (ignoredVerts (cycleGraph (n + 3)) J δ).card =
        (n + 3) - (retainedVerts (cycleGraph (n + 3)) J δ).card := by
    rw [← compl_retainedVerts_eq_ignoredVerts, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨⟨s(x, y), hxy⟩, hy⟩, ?_⟩
  omega

private lemma two_mul_delta_le_totalMargin_of_card_lt (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) {δ : ℝ}
    (hcard : (ignoredVerts (cycleGraph (n + 3)) J δ).card < n + 3) :
    2 * δ ≤ totalMargin (isingEnergy (cycleGraph (n + 3)) J 0) := by
  obtain ⟨⟨b₀, hb₀⟩, _⟩ := exists_edge_ge_and_card_le_of_card_ignoredVerts_lt n J hcard
  have hbounds := lem41_bounds n J
  dsimp only at hbounds
  set m := Finset.univ.inf' (cycleGraph_edgeSet_univ_nonempty n)
    (fun b : (cycleGraph (n + 3)).edgeSet ↦ |J b|)
  have hm_le : ∀ b : (cycleGraph (n + 3)).edgeSet, m ≤ |J b| := fun b ↦
    Finset.inf'_le (fun b' : (cycleGraph (n + 3)).edgeSet ↦ |J b'|) (Finset.mem_univ b)
  have hm_nonneg : 0 ≤ m := Finset.le_inf' _ _ fun b _ ↦ abs_nonneg (J b)
  have hcard_erase : ((Finset.univ : Finset (cycleGraph (n + 3)).edgeSet).erase b₀).card =
      n + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, card_edgeSet_cycleGraph]
    omega
  have hsum : δ + 2 * m ≤ ∑ b : (cycleGraph (n + 3)).edgeSet, |J b| := by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ |J b|) (Finset.mem_univ b₀)]
    have hrest :
        (n + 2 : ℝ) * m ≤ ∑ b ∈ Finset.univ.erase b₀, |J b| := by
      calc (n + 2 : ℝ) * m
          = ∑ _b ∈ (Finset.univ : Finset (cycleGraph (n + 3)).edgeSet).erase b₀, m := by
              rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
              push_cast
              ring
        _ ≤ ∑ b ∈ Finset.univ.erase b₀, |J b| :=
              Finset.sum_le_sum fun b _ ↦ hm_le b
    nlinarith
  linarith [hbounds.1]

private lemma min_abs_le_delta_of_card_ignoredVerts_pos (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) {δ : ℝ}
    (hpos : 0 < (ignoredVerts (cycleGraph (n + 3)) J δ).card) :
    Finset.univ.inf' (cycleGraph_edgeSet_univ_nonempty n)
        (fun b : (cycleGraph (n + 3)).edgeSet ↦ |J b|) ≤ δ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [mem_ignoredVerts_iff] at hx
  have hadj : (cycleGraph (n + 3)).Adj x (x + 1) := by
    rw [SimpleGraph.cycleGraph_adj]
    right
    simp
  have hlt : |J ⟨s(x, x + 1), hadj⟩| < δ := hx (x + 1) hadj
  exact (Finset.inf'_le (fun b : (cycleGraph (n + 3)).edgeSet ↦ |J b|)
    (Finset.mem_univ ⟨s(x, x + 1), hadj⟩)).trans hlt.le

private lemma two_div_sqrt_two_pi :
    (2 : ℝ) / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (2 / Real.sqrt (2 * Real.pi)) ^ 2 = (Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have h1 : 0 ≤ 2 / Real.sqrt (2 * Real.pi) := by positivity
  have h2 : 0 ≤ Real.sqrt (2 / Real.pi) := by positivity
  nlinarith [sq_nonneg (2 / Real.sqrt (2 * Real.pi) - Real.sqrt (2 / Real.pi))]

/-- Conditional/intersection compression probability lower bound on the one-dimensional discrete
torus `cycleGraph (n + 3)` for every `0 < ε`, `0 < δ < ε / √(2π)`, and any event
`A ⊆ {0 < |V \ V_0(δ)| < n + 3}`. -/
theorem prob_cycleGraph_compression_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ)
    (hindep : iIndepFun J P) (hJ : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε / Real.sqrt (2 * Real.pi))
    {A : Set Ω}
    (hA : A ⊆ {ω | 0 < (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card ∧
      (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card < n + 3}) :
    P.real A -
        (1 - 2 / Real.pi) /
          (((n + 3 : ℕ) : ℝ) * (Real.sqrt (2 / Real.pi) - 2 * δ / ε) ^ 2) ≤
      P.real
        ({ω | ∀ σ τ : Fin (n + 3) → Bool,
            |isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0 σ -
                isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0
                  (spliceConfig (retainedVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ)
                    σ τ)| <
              ε * totalMargin (isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0)} ∩
          A) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let G := cycleGraph (n + 3)
  have hcardG : Fintype.card G.edgeSet = n + 3 := card_edgeSet_cycleGraph n
  let E_good : Set Ω := {ω | ∀ σ τ : Fin (n + 3) → Bool,
    |isingEnergy G (fun b ↦ J b ω) 0 σ -
        isingEnergy G (fun b ↦ J b ω) 0
          (spliceConfig (retainedVerts G (fun b ↦ J b ω) δ) σ τ)| <
      ε * totalMargin (isingEnergy G (fun b ↦ J b ω) 0)}
  have hpi2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hc_pos : 0 < Real.sqrt (2 / Real.pi) - 2 * δ / ε := by
    have h1 : 2 * δ / ε < 2 / Real.sqrt (2 * Real.pi) := by
      rw [div_lt_div_iff₀ hε (Real.sqrt_pos.mpr (by positivity))]
      have h2 := (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hδε
      linarith
    rw [two_div_sqrt_two_pi] at h1
    linarith
  have hcheb_nonneg :
      0 ≤ (1 - 2 / Real.pi) /
        (((n + 3 : ℕ) : ℝ) * (Real.sqrt (2 / Real.pi) - 2 * δ / ε) ^ 2) := by
    have hnum : 0 ≤ 1 - 2 / Real.pi := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hpi2.le
    positivity
  by_cases hε_gt : 1 < ε
  · have hsub : A ⊆ E_good ∩ A := fun ω hω ↦ by
      refine ⟨fun σ τ ↦ ?_, hω⟩
      have hAω := hA hω
      have hRH_pos : 0 < totalMargin (isingEnergy G (fun b ↦ J b ω) 0) :=
        lt_of_lt_of_le (by positivity)
          (two_mul_delta_le_totalMargin_of_card_lt n (fun b ↦ J b ω) hAω.2)
      calc |isingEnergy G (fun b ↦ J b ω) 0 σ -
              isingEnergy G (fun b ↦ J b ω) 0
                (spliceConfig (retainedVerts G (fun b ↦ J b ω) δ) σ τ)|
          ≤ totalMargin (isingEnergy G (fun b ↦ J b ω) 0) :=
            abs_sub_le_totalMargin _ _ _
        _ = 1 * totalMargin (isingEnergy G (fun b ↦ J b ω) 0) := (one_mul _).symm
        _ < ε * totalMargin (isingEnergy G (fun b ↦ J b ω) 0) :=
            mul_lt_mul_of_pos_right hε_gt hRH_pos
    have hmono : P.real A ≤ P.real (E_good ∩ A) := measureReal_mono hsub
    linarith
  · have hε_le : ε ≤ 2 := by linarith
    let c : ℝ := Real.sqrt (2 / Real.pi) - 2 * δ / ε
    let Y : G.edgeSet → Ω → ℝ := fun b ω ↦ |J b ω|
    let Ybar : Ω → ℝ := fun ω ↦ (∑ b : G.edgeSet, Y b ω) / ((n + 3 : ℕ) : ℝ)
    let C : Set Ω := {ω | |Ybar ω - Real.sqrt (2 / Real.pi)| < c}
    have hCA_sub : C ∩ A ⊆ E_good ∩ A := fun ω ⟨hωC, hωA⟩ ↦ by
      refine ⟨fun σ τ ↦ ?_, hωA⟩
      have hAω := hA hωA
      have hcard_le : (ignoredVerts G (fun b ↦ J b ω) δ).card ≤ n + 1 :=
        (exists_edge_ge_and_card_le_of_card_ignoredVerts_lt n (fun b ↦ J b ω) hAω.2).2
      have hm_le : Finset.univ.inf' (cycleGraph_edgeSet_univ_nonempty n)
          (fun b : G.edgeSet ↦ |J b ω|) ≤ δ :=
        min_abs_le_delta_of_card_ignoredVerts_pos n (fun b ↦ J b ω) hAω.1
      have hcomp := abs_isingEnergy_cycleGraph_sub_splice_le n (fun b ↦ J b ω) hδ.le σ τ
      have hbounds := lem41_bounds n (fun b ↦ J b ω)
      dsimp only at hbounds
      have hYbar_gt : 2 * δ / ε < Ybar ω := by
        have hlt : |Ybar ω - Real.sqrt (2 / Real.pi)| < Real.sqrt (2 / Real.pi) - 2 * δ / ε :=
          hωC
        linarith [(abs_lt.mp hlt).1]
      have hsum_gt : 2 * δ / ε * ((n + 3 : ℕ) : ℝ) < ∑ b : G.edgeSet, |J b ω| := by
        have hNpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        exact (lt_div_iff₀ hNpos).mp hYbar_gt
      have hign_eps : ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) + ε ≤ ((n + 3 : ℕ) : ℝ) := by
        have hcast : ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) ≤ (n + 1 : ℝ) := by
          exact_mod_cast hcard_le
        push_cast
        linarith
      have hstep1 :
          2 * δ * ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) + 2 * δ * ε ≤
            2 * δ * ((n + 3 : ℕ) : ℝ) := by
        nlinarith
      have hstep2 :
          2 * δ * ((n + 3 : ℕ) : ℝ) < ε * ∑ b : G.edgeSet, |J b ω| := by
        have : 2 * δ * ((n + 3 : ℕ) : ℝ) = ε * (2 * δ / ε * ((n + 3 : ℕ) : ℝ)) := by
          field_simp [hε.ne']
        rw [this]
        exact mul_lt_mul_of_pos_left hsum_gt hε
      have hstep3 :
          4 * δ * ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) <
            ε * (2 * ∑ b : G.edgeSet, |J b ω| - 4 * δ) := by
        linarith
      have hstep4 :
          ε * (2 * ∑ b : G.edgeSet, |J b ω| - 4 * δ) ≤
            ε * totalMargin (isingEnergy G (fun b ↦ J b ω) 0) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        linarith [hbounds.1, hm_le]
      exact hcomp.trans_lt (hstep3.trans_le hstep4)
    have hY_law : ∀ b : G.edgeSet,
        HasLaw (Y b) (TauCeti.Probability.foldedNormalMeasure 0 1) P := fun b ↦ by
      have h1 := (hJ b).abs_gaussianReal_foldedNormalMeasure (one_ne_zero : (1 : NNReal) ≠ 0)
      simpa [Y] using h1
    have hY_Lp : ∀ b : G.edgeSet, MemLp (Y b) 2 P := fun b ↦
      (hY_law b).memLp (TauCeti.Probability.memLp_id_foldedNormalMeasure 0 1 2)
    have hY_int : ∀ b ∈ (Finset.univ : Finset G.edgeSet), Integrable (Y b) P := fun b _ ↦
      (hY_Lp b).integrable one_le_two
    have hY_mean : ∀ b : G.edgeSet, ∫ ω, Y b ω ∂P = Real.sqrt (2 / Real.pi) := fun b ↦ by
      have h1 := (hY_law b).integral_foldedNormalMeasure zero_lt_one
      simpa using h1
    have hY_var : ∀ b : G.edgeSet, variance (Y b) P = 1 - 2 / Real.pi := fun b ↦ by
      have h1 := (hY_law b).variance_foldedNormalMeasure zero_lt_one
      have hsq : (Real.sqrt 2 / Real.sqrt Real.pi) ^ 2 = 2 / Real.pi := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
      simpa [hsq] using h1
    have hY_indep : iIndepFun Y P :=
      hindep.comp (fun _ x ↦ |x|) (fun _ ↦ continuous_abs.measurable)
    have hY_pw : Set.Pairwise (↑(Finset.univ : Finset G.edgeSet))
        fun b₁ b₂ ↦ Y b₁ ⟂ᵢ[P] Y b₂ := fun b₁ _ b₂ _ hne ↦ hY_indep.indepFun hne
    have hYbar_Lp : MemLp Ybar 2 P := by
      have hsum : MemLp (fun ω ↦ ∑ b : G.edgeSet, Y b ω) 2 P := by
        simpa [Finset.sum_apply] using memLp_finsetSum Finset.univ fun b _ ↦ hY_Lp b
      simpa [Ybar, div_eq_inv_mul] using hsum.const_mul (((n + 3 : ℕ) : ℝ)⁻¹)
    have hYbar_mean : ∫ ω, Ybar ω ∂P = Real.sqrt (2 / Real.pi) := by
      simp only [Ybar, div_eq_inv_mul, integral_const_mul]
      rw [integral_finsetSum Finset.univ hY_int]
      simp_rw [hY_mean, Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul]
      have hNne : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    have hYbar_var : variance Ybar P = (1 - 2 / Real.pi) / ((n + 3 : ℕ) : ℝ) := by
      have hsum_var :
          variance (∑ b : G.edgeSet, Y b) P =
            ((n + 3 : ℕ) : ℝ) * (1 - 2 / Real.pi) := by
        rw [IndepFun.variance_sum (fun b _ ↦ hY_Lp b) hY_pw]
        simp_rw [hY_var, Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul]
      have hYbar_eq : Ybar = fun ω ↦ ((n + 3 : ℕ) : ℝ)⁻¹ * (∑ b : G.edgeSet, Y b) ω := by
        ext ω
        simp only [Ybar, div_eq_inv_mul, Finset.sum_apply]
      rw [hYbar_eq, variance_const_mul, hsum_var]
      have hNne : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    have hcheb := meas_ge_le_variance_div_sq hYbar_Lp hc_pos
    rw [hYbar_mean, hYbar_var] at hcheb
    have hCc_eq : Cᶜ = {ω | c ≤ |Ybar ω - Real.sqrt (2 / Real.pi)|} := by
      ext ω
      simp [C]
    have hCc_le :
        P.real Cᶜ ≤
          (1 - 2 / Real.pi) / (((n + 3 : ℕ) : ℝ) * c ^ 2) := by
      have hreal : P.real Cᶜ ≤
          (ENNReal.ofReal ((1 - 2 / Real.pi) / ((n + 3 : ℕ) : ℝ) / c ^ 2)).toReal := by
        rw [Measure.real, hCc_eq]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      have hnonneg' : 0 ≤ (1 - 2 / Real.pi) / ((n + 3 : ℕ) : ℝ) / c ^ 2 := by
        have hnum : 0 ≤ 1 - 2 / Real.pi := by
          rw [sub_nonneg, div_le_one (by positivity)]
          exact hpi2.le
        positivity
      rw [ENNReal.toReal_ofReal hnonneg'] at hreal
      simpa [div_div] using hreal
    have hA_cov : A ⊆ (C ∩ A) ∪ Cᶜ := fun ω hω ↦ by
      by_cases hC : ω ∈ C
      · exact Or.inl ⟨hC, hω⟩
      · exact Or.inr hC
    have hA_le : P.real A ≤ P.real (C ∩ A) + P.real Cᶜ :=
      (measureReal_mono hA_cov).trans (measureReal_union_le (C ∩ A) Cᶜ)
    have hCA_le : P.real (C ∩ A) ≤ P.real (E_good ∩ A) := measureReal_mono hCA_sub
    linarith

end Theorem4PartA

section Theorem4PartB

private lemma card_ignoredVerts_eq_add_three_iff (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) (δ : ℝ) :
    (ignoredVerts (cycleGraph (n + 3)) J δ).card = n + 3 ↔
      ∀ b : (cycleGraph (n + 3)).edgeSet, |J b| < δ := by
  have huniv : (ignoredVerts (cycleGraph (n + 3)) J δ).card = n + 3 ↔
      ignoredVerts (cycleGraph (n + 3)) J δ = Finset.univ := by
    constructor
    · intro h
      exact Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using h)
    · intro h
      rw [h, Finset.card_univ, Fintype.card_fin]
  rw [huniv, Finset.eq_univ_iff_forall]
  constructor
  · intro h b
    obtain ⟨x, rfl⟩ := (cycleEdgeEquiv n).surjective b
    exact (mem_ignoredVerts_cycleGraph_iff n J δ x).mp (h x) _ (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))
  · intro h x
    exact (mem_ignoredVerts_cycleGraph_iff n J δ x).mpr fun b _ ↦ h b

/-- Explicit finite-size power-law compression lower bound on `cycleGraph (n + 3)`: for any
`0 < ε`, `0 < δ < ε / √(2π)`, `0 < C`, and `α : ℝ` satisfying
`C ≤ (n + 3) ^ (1 - α) * θ ^ 2` (with `θ = gaussAbsLtProb δ`), bounds the joint probability of
`ε`-compression and `C * (n + 3) ^ α ≤ |ignoredVerts| < n + 3` from below. -/
theorem prob_cycleGraph_compression_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → Ω → ℝ)
    (hindep : iIndepFun J P) (hJ : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    {ε δ C α : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε / Real.sqrt (2 * Real.pi))
    (hC : 0 < C) (hC_le : C ≤ ((n + 3 : ℕ) : ℝ) ^ (1 - α) * gaussAbsLtProb δ ^ 2) :
    let θ := gaussAbsLtProb δ
    (1 - C / (((n + 3 : ℕ) : ℝ) ^ (1 - α) * θ ^ 2)) ^ 2 *
        (1 / (1 + (1 + 2 * θ - 3 * θ ^ 2) / (((n + 3 : ℕ) : ℝ) * θ ^ 2))) -
      θ ^ (n + 3) -
      (1 - 2 / Real.pi) /
        (((n + 3 : ℕ) : ℝ) * (Real.sqrt (2 / Real.pi) - 2 * δ / ε) ^ 2) ≤
      P.real
        ({ω | ∀ σ τ : Fin (n + 3) → Bool,
            |isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0 σ -
                isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0
                  (spliceConfig (retainedVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ)
                    σ τ)| <
              ε * totalMargin (isingEnergy (cycleGraph (n + 3)) (fun b ↦ J b ω) 0)} ∩
          {ω | C * ((n + 3 : ℕ) : ℝ) ^ α ≤
              ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ) ∧
            (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card < n + 3}) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  dsimp only
  set θ := gaussAbsLtProb δ
  set N : ℝ := ((n + 3 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hθ_pos : 0 < θ := gaussAbsLtProb_pos hδ
  have hθ_lt : θ < 1 := gaussAbsLtProb_lt_one δ
  let Z : Ω → ℝ := fun ω ↦ ((ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card : ℝ)
  let t : ℝ := C * N ^ α
  let A : Set Ω := {ω | t ≤ Z ω ∧
    (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card < n + 3}
  have hA_sub : A ⊆ {ω | 0 < (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card ∧
      (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card < n + 3} := fun ω hω ↦ by
    have ht_pos : 0 < t := mul_pos hC (Real.rpow_pos_of_pos hN_pos α)
    have hZ_pos : (0 : ℝ) < Z ω := lt_of_lt_of_le ht_pos hω.1
    exact ⟨Nat.cast_pos.mp hZ_pos, hω.2⟩
  have hthm4a := prob_cycleGraph_compression_inter n J hindep hJ hε hδ hδε hA_sub
  have hZ_Lp : MemLp Z 2 P :=
    memLp_card_ignoredVerts_cycleGraph n J (fun b ↦ (hJ b).aemeasurable) δ
  have hEZ : ∫ ω, Z ω ∂P = N * θ ^ 2 :=
    integral_card_ignoredVerts n J hindep hJ hδ.le
  have hEZ2 : ∫ ω, Z ω ^ 2 ∂P = N * θ ^ 2 * (1 + 2 * θ - 3 * θ ^ 2 + N * θ ^ 2) :=
    integral_sq_card_ignoredVerts n J hindep hJ hδ.le
  have hquad_pos : 0 < 1 + 2 * θ - 3 * θ ^ 2 + N * θ ^ 2 := by
    have h3 : 3 ≤ N := by norm_num [N]
    have h3θ : 3 * θ ^ 2 ≤ N * θ ^ 2 := by nlinarith
    linarith
  have hEZ2_pos : 0 < ∫ ω, Z ω ^ 2 ∂P := by
    rw [hEZ2]
    positivity
  have ht_nonneg : 0 ≤ t := mul_nonneg hC.le (Real.rpow_nonneg hN_pos.le α)
  have hpow_mul : N ^ (1 - α) * N ^ α = N := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have ht_le : t ≤ ∫ ω, Z ω ∂P := by
    rw [hEZ]
    calc C * N ^ α
        ≤ (N ^ (1 - α) * θ ^ 2) * N ^ α :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le α)
      _ = (N ^ (1 - α) * N ^ α) * θ ^ 2 := by ring
      _ = N * θ ^ 2 := by rw [hpow_mul]
  have hpz := paleyZygmund_nonneg hZ_Lp (fun _ ↦ Nat.cast_nonneg _) hEZ2_pos ht_nonneg ht_le
  rw [hEZ, hEZ2] at hpz
  have hpz_eq :
      (1 - t / (N * θ ^ 2)) ^ 2 *
          ((N * θ ^ 2) ^ 2 / (N * θ ^ 2 * (1 + 2 * θ - 3 * θ ^ 2 + N * θ ^ 2))) =
        (1 - C / (N ^ (1 - α) * θ ^ 2)) ^ 2 *
          (1 / (1 + (1 + 2 * θ - 3 * θ ^ 2) / (N * θ ^ 2))) := by
    have hNa : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN_pos α).ne'
    have hN1a : N ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hN_pos (1 - α)).ne'
    have hNθ : N * θ ^ 2 ≠ 0 := by positivity
    have hden1 : 1 + 2 * θ - 3 * θ ^ 2 + N * θ ^ 2 ≠ 0 := hquad_pos.ne'
    have h1 : 1 - t / (N * θ ^ 2) = 1 - C / (N ^ (1 - α) * θ ^ 2) := by
      congr 1
      calc t / (N * θ ^ 2)
          = (C * N ^ α) / ((N ^ (1 - α) * N ^ α) * θ ^ 2) := by
              conv_lhs => rw [← hpow_mul]
        _ = C / (N ^ (1 - α) * θ ^ 2) := by field_simp [hNa, hN1a, hθ_pos.ne']
    have h2 : (N * θ ^ 2) ^ 2 / (N * θ ^ 2 * (1 + 2 * θ - 3 * θ ^ 2 + N * θ ^ 2)) =
        1 / (1 + (1 + 2 * θ - 3 * θ ^ 2) / (N * θ ^ 2)) := by
      field_simp [hNθ, hden1]
      ring
    rw [h1, h2]
  rw [hpz_eq] at hpz
  let E_full : Set Ω := {ω | (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card = n + 3}
  have hE_full_eq : E_full = ⋂ b ∈ (Finset.univ : Finset (cycleGraph (n + 3)).edgeSet),
      {ω | |J b ω| < δ} := by
    ext ω
    simp only [E_full, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies]
    exact card_ignoredVerts_eq_add_three_iff n (fun b ↦ J b ω) δ
  have hE_full_prob : P.real E_full = θ ^ (n + 3) := by
    rw [hE_full_eq, prob_biInter_abs_lt Finset.univ hindep hJ hδ.le,
      Finset.card_univ, card_edgeSet_cycleGraph]
  have hcov : {ω | t ≤ Z ω} ⊆ A ∪ E_full := fun ω hω ↦ by
    have hle : (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ).card ≤ n + 3 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ
        (ignoredVerts (cycleGraph (n + 3)) (fun b ↦ J b ω) δ)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hω, hlt⟩
    · exact Or.inr heq
  have hP_le : P.real {ω | t ≤ Z ω} ≤ P.real A + P.real E_full :=
    (measureReal_mono hcov).trans (measureReal_union_le A E_full)
  rw [hE_full_prob] at hP_le
  linarith

/-- Asymptotic power-law compression lower bound on `cycleGraph N`: for any `0 < ε`,
`0 < δ < ε / √(2π)`, `0 < C`, and `α < 1`, the lower bound on the joint probability of
`ε`-compression and `C * N ^ α ≤ |ignoredVerts| < N` holds for all sufficiently large `N`. -/
theorem prob_cycleGraph_compression_pow_eventually
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (J : ∀ N, (cycleGraph N).edgeSet → Ω N → ℝ)
    (hindep : ∀ N, 3 ≤ N → iIndepFun (J N) (P N))
    (hJ : ∀ N, 3 ≤ N → ∀ b, HasLaw (J N b) (gaussianReal 0 1) (P N))
    {ε δ C α : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε / Real.sqrt (2 * Real.pi))
    (hC : 0 < C) (hα1 : α < 1) :
    let θ := gaussAbsLtProb δ
    ∀ᶠ N : ℕ in atTop,
      (1 - C / ((N : ℝ) ^ (1 - α) * θ ^ 2)) ^ 2 *
          (1 / (1 + (1 + 2 * θ - 3 * θ ^ 2) / ((N : ℝ) * θ ^ 2))) -
        θ ^ N -
        (1 - 2 / Real.pi) / ((N : ℝ) * (Real.sqrt (2 / Real.pi) - 2 * δ / ε) ^ 2) ≤
        (P N).real
          ({ω | ∀ σ τ : Fin N → Bool,
              |isingEnergy (cycleGraph N) (fun b ↦ J N b ω) 0 σ -
                  isingEnergy (cycleGraph N) (fun b ↦ J N b ω) 0
                    (spliceConfig (retainedVerts (cycleGraph N) (fun b ↦ J N b ω) δ) σ τ)| <
                ε * totalMargin (isingEnergy (cycleGraph N) (fun b ↦ J N b ω) 0)} ∩
            {ω | C * (N : ℝ) ^ α ≤
                ((ignoredVerts (cycleGraph N) (fun b ↦ J N b ω) δ).card : ℝ) ∧
              (ignoredVerts (cycleGraph N) (fun b ↦ J N b ω) δ).card < N}) := by
  dsimp only
  have hθ_pos : 0 < gaussAbsLtProb δ := gaussAbsLtProb_pos hδ
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - α) * gaussAbsLtProb δ ^ 2) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (sq_pos_of_pos hθ_pos)
  have hC_ev : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ (1 - α) * gaussAbsLtProb δ ^ 2 :=
    htend.eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop 3, hC_ev] with N hN3 hCN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN3
  exact prob_cycleGraph_compression_pow_le n (J (n + 3)) (hindep (n + 3) hN3)
    (hJ (n + 3) hN3) hε hδ hδε hC hCN

end Theorem4PartB

section NonVacuity

/-- Intended-domain non-vacuity sanity check on the four-cycle `cycleGraph 4` with i.i.d.
standard Gaussian couplings on the canonical product probability space: verifies `gaussAbsLtProb`
positivity, the first and second moment identities of `ignoredVerts`, nontriviality `0 < P(A)`,
and the conditional compression probability bound. -/
theorem cycleGraph_four_thm4_sanity :
    let G := cycleGraph (1 + 3)
    let Ω := G.edgeSet → ℝ
    let P : Measure Ω := Measure.pi (fun _ : G.edgeSet ↦ gaussianReal 0 1)
    let J : G.edgeSet → Ω → ℝ := fun b ω ↦ ω b
    let ε : ℝ := 1
    let δ : ℝ := 1 / 4
    let A : Set Ω := {ω | 0 < (ignoredVerts G (fun b ↦ J b ω) δ).card ∧
      (ignoredVerts G (fun b ↦ J b ω) δ).card < 4}
    0 < gaussAbsLtProb δ ∧
      gaussAbsLtProb δ < 1 ∧
      0 < P.real A ∧
      (∫ ω, ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) ∂P =
        4 * gaussAbsLtProb δ ^ 2) ∧
      (∫ ω, ((ignoredVerts G (fun b ↦ J b ω) δ).card : ℝ) ^ 2 ∂P =
        4 * gaussAbsLtProb δ ^ 2 *
          (1 + 2 * gaussAbsLtProb δ - 3 * gaussAbsLtProb δ ^ 2 +
            4 * gaussAbsLtProb δ ^ 2)) ∧
      P.real A -
          (1 - 2 / Real.pi) /
            (4 * (Real.sqrt (2 / Real.pi) - 2 * δ / ε) ^ 2) ≤
        P.real
          ({ω | ∀ σ τ : Fin 4 → Bool,
              |isingEnergy G (fun b ↦ J b ω) 0 σ -
                  isingEnergy G (fun b ↦ J b ω) 0
                    (spliceConfig (retainedVerts G (fun b ↦ J b ω) δ) σ τ)| <
                ε * totalMargin (isingEnergy G (fun b ↦ J b ω) 0)} ∩
            A) := by
  intro G Ω P J ε δ A
  have hindep : iIndepFun J P :=
    iIndepFun_pi (fun _ : G.edgeSet ↦ measurable_id.aemeasurable)
  have hJ : ∀ b : G.edgeSet, HasLaw (J b) (gaussianReal 0 1) P := fun b ↦
    (MeasureTheory.measurePreserving_eval (fun _ : G.edgeSet ↦ gaussianReal 0 1) b).hasLaw
  have hε : 0 < ε := by norm_num [ε]
  have hδ : 0 < δ := by norm_num [δ]
  have hδε : δ < ε / Real.sqrt (2 * Real.pi) := by
    have hsqrt_lt : Real.sqrt (2 * Real.pi) < 4 := by
      have h2pi : 2 * Real.pi < (4 : ℝ) ^ 2 := by linarith [Real.pi_lt_four]
      calc Real.sqrt (2 * Real.pi) < Real.sqrt (4 ^ 2) := Real.sqrt_lt_sqrt (by positivity) h2pi
        _ = 4 := Real.sqrt_sq (by norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    dsimp only [ε, δ]
    linarith
  have hm1 := integral_card_ignoredVerts 1 J hindep hJ hδ.le
  have hm2 := integral_sq_card_ignoredVerts 1 J hindep hJ hδ.le
  have hthm := prob_cycleGraph_compression_inter 1 J hindep hJ hε hδ hδε (Set.Subset.rfl : A ⊆ A)
  have hA_pos : 0 < P.real A := by
    let e0 := cycleEdgeEquiv 1 0
    let e1 := cycleEdgeEquiv 1 1
    let e2 := cycleEdgeEquiv 1 2
    let B₀ : Set Ω := Set.univ.pi fun b ↦
      if b = e0 ∨ b = e1 then Set.Ioo (-δ) δ else Set.Ioi δ
    have hB_sub : B₀ ⊆ A := fun ω hω ↦ by
      have hmem : ∀ b, b ∈ (Set.univ : Set G.edgeSet) → ω b ∈
          (if b = e0 ∨ b = e1 then Set.Ioo (-δ) δ else Set.Ioi δ) := hω
      have h0 : |ω e0| < δ := by
        have := hmem e0 (Set.mem_univ _)
        simp only [true_or, ↓reduceIte, Set.mem_Ioo] at this
        exact abs_lt.mpr this
      have h1 : |ω e1| < δ := by
        have := hmem e1 (Set.mem_univ _)
        simp only [or_true, ↓reduceIte, Set.mem_Ioo] at this
        exact abs_lt.mpr this
      have he2_ne0 : e2 ≠ e0 := fun h ↦
        absurd ((cycleEdgeEquiv 1).injective h) (by decide)
      have he2_ne1 : e2 ≠ e1 := fun h ↦
        absurd ((cycleEdgeEquiv 1).injective h) (by decide)
      have h2 : δ < |ω e2| := by
        have := hmem e2 (Set.mem_univ _)
        simp only [he2_ne0, he2_ne1, or_self, ↓reduceIte, Set.mem_Ioi] at this
        exact lt_of_lt_of_le this (le_abs_self _)
      have hign1 : (1 : Fin 4) ∈ ignoredVerts G (fun b ↦ J b ω) δ := by
        rw [mem_ignoredVerts_cycleGraph_iff]
        intro b hb
        simp only [cycleIncidentEdges, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact h0
        · exact h1
      have hnot2 : (2 : Fin 4) ∉ ignoredVerts G (fun b ↦ J b ω) δ := by
        intro hmem2
        have h2' := (mem_ignoredVerts_cycleGraph_iff 1 (fun b ↦ J b ω) δ 2).mp hmem2 e2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        linarith
      refine ⟨Finset.card_pos.mpr ⟨1, hign1⟩, ?_⟩
      have hlt_univ : ignoredVerts G (fun b ↦ J b ω) δ ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq ↦ hnot2 (heq ▸ Finset.mem_univ _)
      simpa [Fintype.card_fin] using Finset.card_lt_card hlt_univ
    have hB_pos : 0 < P B₀ := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro b _
      split_ifs
      · have hIoo_pos : 0 < (gaussianReal 0 1).real (Set.Ioo (-δ) δ) :=
          TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
            (l := (-δ : EReal)) (r := (δ : EReal))
            (EReal.coe_lt_coe_iff.mpr (by norm_num [δ])) fun x hx ↦ by
              simpa [Set.mem_Ioo, ← EReal.coe_neg] using hx
        intro h0
        simp [Measure.real, h0] at hIoo_pos
      · have hIoi_pos : 0 < (gaussianReal 0 1).real (Set.Ioi δ) :=
          TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
            (l := (δ : EReal)) (r := ⊤) (EReal.coe_lt_top δ) fun x hx ↦ by
              simpa [Set.mem_Ioo, Set.mem_Ioi] using hx.1
        intro h0
        simp [Measure.real, h0] at hIoi_pos
    have hA_pos_enn : 0 < P A := hB_pos.trans_le (measure_mono hB_sub)
    exact ENNReal.toReal_pos hA_pos_enn.ne' (measure_ne_top P A)
  refine ⟨gaussAbsLtProb_pos hδ, gaussAbsLtProb_lt_one δ, hA_pos, ?_, ?_, hthm⟩
  · simpa [Nat.cast_ofNat] using hm1
  · simpa [Nat.cast_ofNat] using hm2

end NonVacuity

end Papers.arxiv_2105_00449
