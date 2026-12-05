module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07650.Defs
public import Papers.arxiv_2108_07650.AppendixLemmas
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 1: Mean, Variance, and Linear Lower Bounds (`arXiv:2108.07650v1`)

Formalizes Theorem 1 (parts (a) and (b)) of Ghurumuruhan Ganesan
(*"Strong and Weighted Matchings in Inhomogenous Random Graphs"*, `arXiv:2108.07650v1`),
generalized by omitting the paper's redundant isolated-edge assumption (`NoIsolatedEdges`),
which is not used in either proof:

1. **Maximum edge moments (Eq. (2.1))**:
   `maxEdgeMean` (`μ = max_{e ∈ E(H)} E[w(e)]`) and
   `maxEdgeSecondMoment` (`μ₂ = max_{e ∈ E(H)} E[w(e)^2]`) on any graph `H` with `E(H).Nonempty`.
2. **Expectation and variance upper bounds (Theorem 1(a), Eq. (2.2))**:
   - `integrable_minStrongMatchingWeight`: integrability of `M_k(H)` under integrable nonnegative
     weights.
   - `minStrongMatchingWeight_integral_le`: `E[M_k(H)] ≤ μ * ν_k(H)`.
   - `minStrongMatchingWeight_variance_le`: sharp Efron–Stein variance bound
     `Var[M_k(H)] ≤ μ₂ * ν_k(H)` (hence `Var[M_k(H)] ≤ 4 * μ₂ * ν_k(H)` in
     `minStrongMatchingWeight_variance_le_four_mul` and bundled in `weightedMatching_mean_var_le`).
3. **Exponential tail and linear lower bound (Theorem 1(b), Eqs. (2.3), (2.12), (2.4))**:
   - `minStrongMatchingWeight_tail_ge`: uniform exponential tail lower bound
     `P(M_k(H) ≥ γ₁ * ν_k(H)) ≥ 1 - exp (-γ₂ * |E(H)|)` via one-sided multiplicative Chernoff
     (`unitSum_ge_one_add_mul_le_of_le`) and the maximum-degree lower bound
     (`strongMatching_maxDegree_lower_bound`).
   - `minStrongMatchingWeight_linear_lower_bound`: linear expectation lower bound
     `C(Δ, k, F₁, F₂) * ν_k(H) ≤ E[M_k(H)]`.
4. **Joint-domain non-vacuity checks**:
   explicit instantiations on `SimpleGraph.pathGraph 3` with fair `{1, 2}`-valued coin weights
   on `Fin 2 → Bool` and uniform `[0, 1]` weights on `Fin 2 → ℝ`.

## Main declarations

- `Papers.arxiv_2108_07650.maxEdgeMean`
- `Papers.arxiv_2108_07650.maxEdgeSecondMoment`
- `Papers.arxiv_2108_07650.integrable_minStrongMatchingWeight`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_integral_le`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_variance_le`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_variance_le_four_mul`
- `Papers.arxiv_2108_07650.weightedMatching_mean_var_le`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_tail_ge`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight_linear_lower_bound`
- `Papers.arxiv_2108_07650.weightedMatching_pathGraph3_coin_witness`
- `Papers.arxiv_2108_07650.weightedMatching_pathGraph3_uniform_witness`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Theorem 1(a), Eqs. (2.1) and (2.2) (lines 208--216, proof lines 232--277).
- Theorem 1(b), Eqs. (2.3), (2.4), and (2.12) (lines 217--226, proof lines 280--302).

## Formalization notes

None in the formalized statements of Theorem 1(a) and (b) (the isolated-edge
hypothesis is not required in either part and is omitted, and using the one-sided multiplicative
Chernoff upper tail yields Eq. (2.12) for all `|E(H)| ≥ 1` without a factor-of-`2`
prefactor).
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory ProbabilityTheory
open scoped Topology

universe u v

/-! ### 1. Maximum Edge Moments (`mu_def`) -/

section EdgeMoments

/-- Maximum expected edge weight `μ := max_{e ∈ E(H)} E[w(e)]` (`mu_def`). -/
noncomputable def maxEdgeMean {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) : ℝ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  exact Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hE.to_subtype) fun e ↦ P[w e]

theorem maxEdgeMean_def {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) [inst : Fintype H.edgeSet] :
    maxEdgeMean H hE P w =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hE.to_subtype) fun e ↦ P[w e] := by
  classical
  unfold maxEdgeMean
  convert rfl

/-- Every edge expectation `E[w(e)]` is bounded above by `maxEdgeMean H hE P w`. -/
theorem integral_le_maxEdgeMean {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) (e : H.edgeSet) :
    P[w e] ≤ maxEdgeMean H hE P w := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [maxEdgeMean_def]
  exact Finset.le_sup' (fun e ↦ P[w e]) (Finset.mem_univ e)

/-- Characterization of upper bounds on `maxEdgeMean H hE P w`. -/
theorem maxEdgeMean_le_iff {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) {c : ℝ} :
    maxEdgeMean H hE P w ≤ c ↔ ∀ e : H.edgeSet, P[w e] ≤ c := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [maxEdgeMean_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Nonnegativity of `maxEdgeMean` for nonnegative edge weights. -/
theorem maxEdgeMean_nonneg {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    {w : H.edgeSet → Ω → ℝ} (hw_nn : ∀ e ω, 0 ≤ w e ω) :
    0 ≤ maxEdgeMean H hE P w := by
  obtain ⟨e₀, he₀⟩ := id hE
  exact (integral_nonneg (hw_nn ⟨e₀, he₀⟩)).trans
    (integral_le_maxEdgeMean H hE P w ⟨e₀, he₀⟩)

/-- Maximum expected squared edge weight `μ₂ := max_{e ∈ E(H)} E[w(e)^2]` (`mu_def`). -/
noncomputable def maxEdgeSecondMoment {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) : ℝ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  exact Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hE.to_subtype)
    fun e ↦ P[fun ω ↦ w e ω ^ 2]

theorem maxEdgeSecondMoment_def {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) [inst : Fintype H.edgeSet] :
    maxEdgeSecondMoment H hE P w =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hE.to_subtype)
        fun e ↦ P[fun ω ↦ w e ω ^ 2] := by
  classical
  unfold maxEdgeSecondMoment
  convert rfl

/-- Every edge second moment `E[w(e)^2]` is bounded above by `maxEdgeSecondMoment H hE P w`. -/
theorem integral_sq_le_maxEdgeSecondMoment {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) (e : H.edgeSet) :
    P[fun ω ↦ w e ω ^ 2] ≤ maxEdgeSecondMoment H hE P w := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [maxEdgeSecondMoment_def]
  exact Finset.le_sup' (fun e ↦ P[fun ω ↦ w e ω ^ 2]) (Finset.mem_univ e)

/-- Characterization of upper bounds on `maxEdgeSecondMoment H hE P w`. -/
theorem maxEdgeSecondMoment_le_iff {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) {c : ℝ} :
    maxEdgeSecondMoment H hE P w ≤ c ↔ ∀ e : H.edgeSet, P[fun ω ↦ w e ω ^ 2] ≤ c := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [maxEdgeSecondMoment_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- `maxEdgeSecondMoment` is always nonnegative. -/
theorem maxEdgeSecondMoment_nonneg {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
    (w : H.edgeSet → Ω → ℝ) :
    0 ≤ maxEdgeSecondMoment H hE P w := by
  obtain ⟨e₀, he₀⟩ := id hE
  exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (integral_sq_le_maxEdgeSecondMoment H hE P w ⟨e₀, he₀⟩)

end EdgeMoments

/-! ### 2. Theorem 1(a): Mean and Variance Upper Bounds (`thm_gen` (a), `mk_mean2`) -/

section MeanAndVariance

/-- If every edge weight `w e` is nonnegative, a.e. measurable, and integrable, then the minimum
weight `minStrongMatchingWeight H k (fun e ↦ w e ω)` of a maximum `k`-strong matching is
integrable. -/
theorem integrable_minStrongMatchingWeight {V : Type u} [Fintype V] (H : SimpleGraph V) (k : ℕ)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {w : H.edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, AEMeasurable (w e) P) (hw_nn : ∀ e ω, 0 ≤ w e ω)
    (hw_int : ∀ e, Integrable (w e) P) :
    Integrable (fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)) P := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hmeas : AEStronglyMeasurable (fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)) P :=
    ((measurable_minStrongMatchingWeight H k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hw_meas)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := maxStrongMatchings_nonempty H k
  have hbound : Integrable (fun ω ↦ ∑ e : H.edgeSet, w e ω) P :=
    integrable_finsetSum Finset.univ fun e _ ↦ hw_int e
  refine hbound.mono hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : 0 ≤ minStrongMatchingWeight H k (fun e ↦ w e ω) :=
    minStrongMatchingWeight_nonneg fun e ↦ hw_nn e ω
  have h2 : minStrongMatchingWeight H k (fun e ↦ w e ω) ≤ ∑ e : H.edgeSet, w e ω := by
    refine (minStrongMatchingWeight_le_of_mem hM _).trans ?_
    rw [matchingWeight_eq_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M
    · simp [hm]
    · simp [hm, hw_nn e ω]
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (Finset.sum_nonneg fun e _ ↦ hw_nn e ω)]
  exact h2

private lemma sum_indicator_edgeSet_const {V : Type*} (H : SimpleGraph V)
    [Fintype H.edgeSet] {M : Finset (Sym2 V)} (hsub : (M : Set (Sym2 V)) ⊆ H.edgeSet) (c : ℝ) :
    ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ c) e.1 = (M.card : ℝ) * c := by
  classical
  have hcard : M.card = ∑ e : H.edgeSet, if e.1 ∈ M then 1 else 0 := by
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    exact (Finset.mem_filter.mp he).2
  have hcard_real : (M.card : ℝ) = ∑ e : H.edgeSet, if e.1 ∈ M then (1 : ℝ) else 0 := by
    exact_mod_cast hcard
  calc ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ c) e.1
      = ∑ e : H.edgeSet, (if e.1 ∈ M then (1 : ℝ) else 0) * c := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hm : e.1 ∈ M
        · simp [hm]
        · simp [hm]
    _ = (∑ e : H.edgeSet, if e.1 ∈ M then (1 : ℝ) else 0) * c := (Finset.sum_mul _ _ _).symm
    _ = (M.card : ℝ) * c := by rw [← hcard_real]

/-- **Theorem 1(a), expectation bound (`thm_gen` (a), eq. `mk_mean2`)**:
for any finite graph `H` with `E(H).Nonempty` (without requiring `NoIsolatedEdges`) and
nonnegative integrable edge weights `w`,
`E[M_k(H)] ≤ max_{e ∈ E(H)} E[w(e)] * ν_k(H)`. -/
theorem minStrongMatchingWeight_integral_le {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) (k : ℕ) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {w : H.edgeSet → Ω → ℝ} (hw_meas : ∀ e, AEMeasurable (w e) P)
    (hw_nn : ∀ e ω, 0 ≤ w e ω) (hw_int : ∀ e, Integrable (w e) P) :
    P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)] ≤
      maxEdgeMean H hE P w * (H.strongMatchingNum k : ℝ) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  obtain ⟨M, hM⟩ := maxStrongMatchings_nonempty H k
  obtain ⟨hM_sm, hM_card⟩ := mem_maxStrongMatchings.mp hM
  have hMk_int : Integrable (fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)) P :=
    integrable_minStrongMatchingWeight H k hw_meas hw_nn hw_int
  have hterm_int : ∀ e : H.edgeSet,
      Integrable (fun ω ↦ (M : Set (Sym2 V)).indicator (fun _ ↦ w e ω) e.1) P := fun e ↦ by
    by_cases hm : e.1 ∈ M
    · simp [hm, hw_int e]
    · simp [hm]
  have hMW_int : Integrable (fun ω ↦ matchingWeight H M (fun e ↦ w e ω)) P := by
    have heq : (fun ω ↦ matchingWeight H M (fun e ↦ w e ω)) =
        fun ω ↦ ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e ω) e.1 :=
      funext fun ω ↦ matchingWeight_eq_sum H M _
    rw [heq]
    exact integrable_finsetSum Finset.univ fun e _ ↦ hterm_int e
  have hmono : P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)] ≤
      P[fun ω ↦ matchingWeight H M (fun e ↦ w e ω)] :=
    integral_mono hMk_int hMW_int fun ω ↦ minStrongMatchingWeight_le_of_mem hM _
  have hsum_int : P[fun ω ↦ matchingWeight H M (fun e ↦ w e ω)] =
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ P[w e]) e.1 := by
    have heq : (fun ω ↦ matchingWeight H M (fun e ↦ w e ω)) =
        fun ω ↦ ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e ω) e.1 :=
      funext fun ω ↦ matchingWeight_eq_sum H M _
    rw [heq, integral_finsetSum Finset.univ fun e _ ↦ hterm_int e]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M
    · simp [hm]
    · simp [hm]
  have hsum_le : ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ P[w e]) e.1 ≤
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ maxEdgeMean H hE P w) e.1 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M
    · simp [hm, integral_le_maxEdgeMean H hE P w e]
    · simp [hm]
  calc P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)]
      ≤ P[fun ω ↦ matchingWeight H M (fun e ↦ w e ω)] := hmono
    _ = ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ P[w e]) e.1 := hsum_int
    _ ≤ ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ maxEdgeMean H hE P w) e.1 :=
      hsum_le
    _ = (M.card : ℝ) * maxEdgeMean H hE P w :=
      sum_indicator_edgeSet_const H hM_sm.subset_edgeSet _
    _ = maxEdgeMean H hE P w * (H.strongMatchingNum k : ℝ) := by rw [hM_card, mul_comm]

/-- Updating coordinate `j` of a product-measure draw `x ~ Measure.pi μ` with an independent draw
`y ~ μ j` preserves `Measure.pi μ`. -/
private lemma measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    by_cases h : k = j
    · subst h; simpa using measurable_snd
    · convert (measurable_pi_apply k).comp (measurable_fst (α := ∀ i, α i) (β := α j)) using 1
      ext x; simp [Function.update_of_ne h]
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, by simpa using h j⟩
      by_cases hk : k = j
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨hx, hy⟩ k
      by_cases hk : k = j
      · subst hk; simpa using hy
      · simpa [Function.update_of_ne hk] using hx k
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]

private lemma minStrongMatchingWeight_update_sub_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    (x : H.edgeSet → ℝ) (e : H.edgeSet) (y₁ y₂ : ℝ) :
    minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂) ≤ |y₁ - y₂| := by
  obtain ⟨M, hM, hMeq⟩ :=
    exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight H k (Function.update x e y₂)
  have hle := minStrongMatchingWeight_le_of_mem hM (Function.update x e y₁)
  have hsub := matchingWeight_update_sub H M x e y₁ y₂
  have hind : (M : Set (Sym2 V)).indicator (fun _ ↦ y₁ - y₂) e.1 ≤ |y₁ - y₂| := by
    by_cases hm : e.1 ∈ M
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hm)]
      exact le_abs_self _
    · rw [Set.indicator_of_notMem (by simpa using hm)]
      exact abs_nonneg _
  linarith

private lemma abs_minStrongMatchingWeight_update_sub_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    (x : H.edgeSet → ℝ) (e : H.edgeSet) (y₁ y₂ : ℝ) :
    |minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂)| ≤ |y₁ - y₂| :=
  abs_sub_le_iff.mpr
    ⟨minStrongMatchingWeight_update_sub_le H k x e y₁ y₂,
      (abs_sub_comm y₁ y₂) ▸ minStrongMatchingWeight_update_sub_le H k x e y₂ y₁⟩

private lemma memLp_minStrongMatchingWeight_update {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ_id : MemLp id 2 μ)
    (x : H.edgeSet → ℝ) (e : H.edgeSet) :
    MemLp (fun y ↦ minStrongMatchingWeight H k (Function.update x e y)) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun y ↦ minStrongMatchingWeight H k (Function.update x e y)) μ :=
    ((measurable_minStrongMatchingWeight H k).comp (measurable_update x)).aestronglyMeasurable
  let c : ℝ := minStrongMatchingWeight H k (Function.update x e 0)
  have hbound : MemLp (fun y : ℝ ↦ |c| + |y|) 2 μ :=
    (memLp_const |c|).add hμ_id.abs
  refine hbound.mono hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hdiff := abs_minStrongMatchingWeight_update_sub_le H k x e y 0
  simp only [sub_zero] at hdiff
  have htri : |minStrongMatchingWeight H k (Function.update x e y)| ≤ |c| + |y| := by
    have := abs_sub_abs_le_abs_sub (minStrongMatchingWeight H k (Function.update x e y)) c
    linarith
  have hnorm_rhs : ‖|c| + |y|‖ = |c| + |y| :=
    Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [Real.norm_eq_abs, hnorm_rhs]
  exact htri

private lemma sq_minStrongMatchingWeight_update_sub_le_of_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    (x : H.edgeSet → ℝ) (e : H.edgeSet) {y₁ y₂ : ℝ} (hy₂ : 0 ≤ y₂) (hle : y₂ ≤ y₁) :
    (minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂)) ^ 2 ≤
      (canonicalMinMatching H k (Function.update x e y₂) : Set (Sym2 V)).indicator
        (fun _ ↦ y₁ ^ 2) e.1 := by
  have hmono : minStrongMatchingWeight H k (Function.update x e y₂) ≤
      minStrongMatchingWeight H k (Function.update x e y₁) := by
    refine minStrongMatchingWeight_mono H k fun e' ↦ ?_
    by_cases he : e' = e
    · subst he; simp [hle]
    · simp [Function.update_of_ne he]
  let W₂ := canonicalMinMatching H k (Function.update x e y₂)
  have hW₂_mem : W₂ ∈ maxStrongMatchings H k := canonicalMinMatching_mem H k _
  have hW₂_eq : matchingWeight H W₂ (Function.update x e y₂) =
      minStrongMatchingWeight H k (Function.update x e y₂) :=
    matchingWeight_canonicalMinMatching H k _
  have hW₂_le : minStrongMatchingWeight H k (Function.update x e y₁) ≤
      matchingWeight H W₂ (Function.update x e y₁) :=
    minStrongMatchingWeight_le_of_mem hW₂_mem _
  have hsub := matchingWeight_update_sub H W₂ x e y₁ y₂
  have hdiff_nn : 0 ≤ minStrongMatchingWeight H k (Function.update x e y₁) -
      minStrongMatchingWeight H k (Function.update x e y₂) := sub_nonneg.mpr hmono
  have hdiff_le : minStrongMatchingWeight H k (Function.update x e y₁) -
      minStrongMatchingWeight H k (Function.update x e y₂) ≤
        (W₂ : Set (Sym2 V)).indicator (fun _ ↦ y₁ - y₂) e.1 := by
    linarith
  classical
  by_cases hm : e.1 ∈ W₂
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hm)] at hdiff_le ⊢
    have hle_y₁ : minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂) ≤ y₁ := by linarith
    exact pow_le_pow_left₀ hdiff_nn hle_y₁ 2
  · rw [Set.indicator_of_notMem (by simpa using hm)] at hdiff_le ⊢
    have hzero : minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂) = 0 := le_antisymm hdiff_le hdiff_nn
    simp [hzero]

private lemma sq_minStrongMatchingWeight_update_sub_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    (x : H.edgeSet → ℝ) (e : H.edgeSet) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    (minStrongMatchingWeight H k (Function.update x e y₁) -
        minStrongMatchingWeight H k (Function.update x e y₂)) ^ 2 ≤
      y₁ ^ 2 * (canonicalMinMatching H k (Function.update x e y₂) : Set (Sym2 V)).indicator
          (fun _ ↦ 1) e.1 +
        (canonicalMinMatching H k (Function.update x e y₁) : Set (Sym2 V)).indicator
          (fun _ ↦ 1) e.1 * y₂ ^ 2 := by
  classical
  have hind_mul : ∀ (M : Finset (Sym2 V)) (r : ℝ),
      (M : Set (Sym2 V)).indicator (fun _ ↦ r ^ 2) e.1 =
        r ^ 2 * (M : Set (Sym2 V)).indicator (fun _ ↦ 1) e.1 := fun M r ↦ by
    by_cases hm : e.1 ∈ M <;> simp [hm]
  have hind_nn : ∀ (M : Finset (Sym2 V)) (r : ℝ),
      0 ≤ (M : Set (Sym2 V)).indicator (fun _ ↦ 1) e.1 * r ^ 2 := fun M r ↦ by
    by_cases hm : e.1 ∈ M <;> simp [hm, sq_nonneg]
  rcases le_total y₂ y₁ with hle | hle
  · have h1 := sq_minStrongMatchingWeight_update_sub_le_of_le H k x e hy₂ hle
    rw [hind_mul] at h1
    have h2 := hind_nn (canonicalMinMatching H k (Function.update x e y₁)) y₂
    linarith
  · have h1 := sq_minStrongMatchingWeight_update_sub_le_of_le H k x e hy₁ hle
    rw [hind_mul] at h1
    have h2 := hind_nn (canonicalMinMatching H k (Function.update x e y₂)) y₁
    have hsq_comm :
        (minStrongMatchingWeight H k (Function.update x e y₁) -
            minStrongMatchingWeight H k (Function.update x e y₂)) ^ 2 =
          (minStrongMatchingWeight H k (Function.update x e y₂) -
            minStrongMatchingWeight H k (Function.update x e y₁)) ^ 2 := by ring
    linarith

private lemma variance_minStrongMatchingWeight_update_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) [DecidableEq H.edgeSet]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y)
    (hν_id : MemLp id 2 ν) (x : H.edgeSet → ℝ) (e : H.edgeSet) :
    Var[fun y ↦ minStrongMatchingWeight H k (Function.update x e y); ν] ≤
      (∫ y, y ^ 2 ∂ν) *
        ∫ y, (canonicalMinMatching H k (Function.update x e y) : Set (Sym2 V)).indicator
          (fun _ ↦ (1 : ℝ)) e.1 ∂ν := by
  classical
  let g : ℝ → ℝ := fun y ↦ minStrongMatchingWeight H k (Function.update x e y)
  have hg_L2 : MemLp g 2 ν := memLp_minStrongMatchingWeight_update H k hν_id x e
  have hprod_id := TauCeti.integral_norm_sub_sq_prod hg_L2
  have htwo_var :
      2 * Var[g; ν] = ∫ z : ℝ × ℝ, (g z.1 - g z.2) ^ 2 ∂(ν.prod ν) := by
    have hnorm : (fun z : ℝ × ℝ ↦ ‖g z.1 - g z.2‖ ^ 2) = fun z ↦ (g z.1 - g z.2) ^ 2 := by
      ext z; rw [Real.norm_eq_abs, sq_abs]
    have hnorm_g : (fun y ↦ ‖g y‖ ^ 2) = fun y ↦ g y ^ 2 := by
      ext y; rw [Real.norm_eq_abs, sq_abs]
    have hnorm_mean : ‖∫ y, g y ∂ν‖ ^ 2 = (∫ y, g y ∂ν) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [← hnorm, hprod_id, probReal_univ, one_mul, hnorm_g, hnorm_mean, variance_eq_sub hg_L2]
    rfl
  let ind : (H.edgeSet → ℝ) → ℝ := fun u ↦
    (canonicalMinMatching H k u : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1
  have hind_eq_ite : ∀ u, ind u = if e.1 ∈ canonicalMinMatching H k u then (1 : ℝ) else 0 :=
    fun u ↦ by by_cases hm : e.1 ∈ canonicalMinMatching H k u <;> simp [ind, hm]
  have hind_meas : Measurable ind := by
    have hind_eq : ind = fun u ↦ if e.1 ∈ canonicalMinMatching H k u then (1 : ℝ) else 0 :=
      funext hind_eq_ite
    rw [hind_eq]
    exact measurable_const.ite (measurableSet_mem_canonicalMinMatching H k e) measurable_const
  have hind_upd_int : Integrable (fun y ↦ ind (Function.update x e y)) ν := by
    refine Integrable.of_bound (hind_meas.comp (measurable_update x)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [hind_eq_ite]
    split_ifs <;> simp
  have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
    have h := (memLp_two_iff_integrable_sq hν_id.aestronglyMeasurable).1 hν_id
    simpa using h
  have hf₁_int : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 * ind (Function.update x e z.2))
      (ν.prod ν) := hsq_int.mul_prod hind_upd_int
  have hf₂_int : Integrable (fun z : ℝ × ℝ ↦ ind (Function.update x e z.1) * z.2 ^ 2)
      (ν.prod ν) := hind_upd_int.mul_prod hsq_int
  have hdiff_int : Integrable (fun z : ℝ × ℝ ↦ (g z.1 - g z.2) ^ 2) (ν.prod ν) := by
    have h := hg_L2.integrable_norm_sub_sq_prod
    convert h using 2 with z
    rw [Real.norm_eq_abs, sq_abs]
  have hae : ∀ᵐ z ∂(ν.prod ν),
      (g z.1 - g z.2) ^ 2 ≤
        z.1 ^ 2 * ind (Function.update x e z.2) + ind (Function.update x e z.1) * z.2 ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν_nn,
      Measure.quasiMeasurePreserving_snd.ae hν_nn] with z hz1 hz2
    exact sq_minStrongMatchingWeight_update_sub_le H k x e hz1 hz2
  have hmono :
      ∫ z : ℝ × ℝ, (g z.1 - g z.2) ^ 2 ∂(ν.prod ν) ≤
        ∫ z : ℝ × ℝ,
          (z.1 ^ 2 * ind (Function.update x e z.2) + ind (Function.update x e z.1) * z.2 ^ 2)
          ∂(ν.prod ν) :=
    integral_mono_ae hdiff_int (hf₁_int.add hf₂_int) hae
  have hI₁ :
      ∫ z : ℝ × ℝ, z.1 ^ 2 * ind (Function.update x e z.2) ∂(ν.prod ν) =
        (∫ y, y ^ 2 ∂ν) * ∫ y, ind (Function.update x e y) ∂ν :=
    integral_prod_mul (fun y : ℝ ↦ y ^ 2) (fun y ↦ ind (Function.update x e y))
  have hI₂ :
      ∫ z : ℝ × ℝ, ind (Function.update x e z.1) * z.2 ^ 2 ∂(ν.prod ν) =
        (∫ y, y ^ 2 ∂ν) * ∫ y, ind (Function.update x e y) ∂ν := by
    rw [integral_prod_mul (fun y ↦ ind (Function.update x e y)) (fun y : ℝ ↦ y ^ 2), mul_comm]
  rw [integral_add hf₁_int hf₂_int, hI₁, hI₂] at hmono
  linarith

/-- **Sharp Efron–Stein variance bound for Theorem 1(a)**:
for any finite graph `H` with `E(H).Nonempty` and mutually independent nonnegative `L²` edge
weights `w`, `Var[M_k(H); P] ≤ max_{e ∈ E(H)} E[w(e)^2] * ν_k(H)`. -/
theorem minStrongMatchingWeight_variance_le {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) (k : ℕ) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {w : H.edgeSet → Ω → ℝ} (hw_nn : ∀ e ω, 0 ≤ w e ω)
    (hw_L2 : ∀ e, MemLp (w e) 2 P) (hindep : iIndepFun w P) :
    Var[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω); P] ≤
      maxEdgeSecondMoment H hE P w * (H.strongMatchingNum k : ℝ) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hw_meas : ∀ e, AEMeasurable (w e) P := fun e ↦
    (hw_L2 e).aestronglyMeasurable.aemeasurable
  let ν : H.edgeSet → Measure ℝ := fun e ↦ P.map (w e)
  let Wmap : Ω → (H.edgeSet → ℝ) := fun ω e ↦ w e ω
  have hW_meas : AEMeasurable Wmap P := aemeasurable_pi_iff.2 hw_meas
  have hpi : P.map Wmap = Measure.pi ν := hindep.map_fun_eq_pi_map hw_meas
  let M : (H.edgeSet → ℝ) → ℝ := minStrongMatchingWeight H k
  have hM_meas : Measurable M := measurable_minStrongMatchingWeight H k
  have hM_L2_P : MemLp (fun ω ↦ M (Wmap ω)) 2 P :=
    memLp_minStrongMatchingWeight k hw_meas hw_nn hw_L2
  have hM_L2_pi : MemLp M 2 (Measure.pi ν) := by
    rw [← hpi]
    exact (memLp_map_measure_iff hM_meas.aestronglyMeasurable hW_meas).2 hM_L2_P
  have hvar_eq : Var[fun ω ↦ M (Wmap ω); P] = Var[M; Measure.pi ν] := by
    rw [← hpi]
    exact (variance_map hM_meas.aemeasurable hW_meas).symm
  have hν_id : ∀ e, MemLp id 2 (ν e) := fun e ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hw_meas e)).2 (hw_L2 e)
  have hν_nn : ∀ e, ∀ᵐ y ∂(ν e), 0 ≤ y := fun e ↦
    (ae_map_iff (hw_meas e) measurableSet_Ici).2 (Filter.Eventually.of_forall fun ω ↦ hw_nn e ω)
  let v : H.edgeSet → (H.edgeSet → ℝ) → ℝ := fun e x ↦ Var[fun y ↦ M (Function.update x e y); ν e]
  have hv_meas : ∀ e, Measurable (v e) := fun e ↦
    (TauCeti.Probability.measurable_evariance_update ν e hM_meas).ennreal_toReal
  have hv_ofReal : ∀ e x,
      ENNReal.ofReal (v e x) = evariance (fun y ↦ M (Function.update x e y)) (ν e) := fun e x ↦
    ofReal_variance (memLp_minStrongMatchingWeight_update H k (hν_id e) x e)
  have hν_sq_eq : ∀ e : H.edgeSet, ∫ y, y ^ 2 ∂(ν e) = ∫ ω, w e ω ^ 2 ∂P := fun e ↦
    integral_map (hw_meas e) (measurable_id.pow_const 2).aestronglyMeasurable
  let ind : H.edgeSet → (H.edgeSet → ℝ) → ℝ := fun e u ↦
    (canonicalMinMatching H k u : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1
  have hind_eq_ite : ∀ e u, ind e u = if e.1 ∈ canonicalMinMatching H k u then (1 : ℝ) else 0 :=
    fun e u ↦ by by_cases hm : e.1 ∈ canonicalMinMatching H k u <;> simp [ind, hm]
  have hind_meas : ∀ e, Measurable (ind e) := fun e ↦ by
    have hind_eq : ind e = fun u ↦ if e.1 ∈ canonicalMinMatching H k u then (1 : ℝ) else 0 :=
      funext (hind_eq_ite e)
    rw [hind_eq]
    exact measurable_const.ite (measurableSet_mem_canonicalMinMatching H k e) measurable_const
  have hv_int : ∀ e : H.edgeSet, Integrable (v e) (Measure.pi ν) := fun e ↦ by
    have hbound_val : 0 ≤ (∫ y, y ^ 2 ∂(ν e)) := integral_nonneg fun _ ↦ sq_nonneg _
    refine Integrable.of_bound (hv_meas e).aestronglyMeasurable (∫ y, y ^ 2 ∂(ν e))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (variance_nonneg _ _)]
    have hv_le := variance_minStrongMatchingWeight_update_le H k (ν e) (hν_nn e) (hν_id e) x e
    have hind_le : ∫ y, ind e (Function.update x e y) ∂(ν e) ≤ 1 := by
      have hint_ind : Integrable (fun y ↦ ind e (Function.update x e y)) (ν e) :=
        Integrable.of_bound ((hind_meas e).comp (measurable_update x)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y ↦ by rw [hind_eq_ite]; split_ifs <;> simp)
      refine (integral_mono hint_ind (integrable_const (1 : ℝ)) fun y ↦ ?_).trans_eq (by simp)
      rw [hind_eq_ite]; split_ifs <;> norm_num
    exact hv_le.trans (mul_le_of_le_one_right hbound_val hind_le)
  have hev_sum :
      evariance M (Measure.pi ν) ≤ ENNReal.ofReal (∑ e : H.edgeSet, ∫ x, v e x ∂Measure.pi ν) := by
    have hEF := TauCeti.Probability.efronStein ν hM_meas hM_L2_pi
    refine hEF.trans_eq ?_
    have hterm_eq : ∀ e : H.edgeSet,
        ∫⁻ x, evariance (fun y ↦ M (Function.update x e y)) (ν e) ∂Measure.pi ν =
          ENNReal.ofReal (∫ x, v e x ∂Measure.pi ν) := fun e ↦ by
      simp_rw [← hv_ofReal e]
      exact (ofReal_integral_eq_lintegral_ofReal (hv_int e)
        (Filter.Eventually.of_forall fun _ ↦ variance_nonneg _ _)).symm
    simp_rw [hterm_eq]
    exact (ENNReal.ofReal_sum_of_nonneg fun e _ ↦
      integral_nonneg fun _ ↦ variance_nonneg _ _).symm
  have hvar_sum : Var[M; Measure.pi ν] ≤ ∑ e : H.edgeSet, ∫ x, v e x ∂Measure.pi ν := by
    have hev_eq : ENNReal.ofReal Var[M; Measure.pi ν] = evariance M (Measure.pi ν) :=
      ofReal_variance hM_L2_pi
    rw [← hev_eq] at hev_sum
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ variance_nonneg _ _)).mp hev_sum
  have hind_int_pi : ∀ e, Integrable (ind e) (Measure.pi ν) := fun e ↦
    Integrable.of_bound (hind_meas e).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u ↦ by
      rw [hind_eq_ite]; split_ifs <;> simp)
  have hterm_bound : ∀ e : H.edgeSet,
      ∫ x, v e x ∂Measure.pi ν ≤ maxEdgeSecondMoment H hE P w * ∫ x, ind e x ∂Measure.pi ν := by
    intro e
    have mp := measurePreserving_update_pi ν e
    have hind_upd_meas :
        Measurable (fun p : (H.edgeSet → ℝ) × ℝ ↦ ind e (Function.update p.1 e p.2)) :=
      (hind_meas e).comp mp.measurable
    have hind_upd_int :
        Integrable (fun p : (H.edgeSet → ℝ) × ℝ ↦ ind e (Function.update p.1 e p.2))
          ((Measure.pi ν).prod (ν e)) :=
      Integrable.of_bound hind_upd_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          rw [hind_eq_ite]; split_ifs <;> simp)
    have houter_int :
        Integrable (fun x ↦ ∫ y, ind e (Function.update x e y) ∂(ν e)) (Measure.pi ν) :=
      hind_upd_int.integral_prod_left
    have hslice_le : ∀ x,
        v e x ≤ maxEdgeSecondMoment H hE P w * ∫ y, ind e (Function.update x e y) ∂(ν e) := by
      intro x
      have hv1 := variance_minStrongMatchingWeight_update_le H k (ν e) (hν_nn e) (hν_id e) x e
      have hind_nn : 0 ≤ ∫ y, ind e (Function.update x e y) ∂(ν e) :=
        integral_nonneg fun y ↦ by rw [hind_eq_ite]; split_ifs <;> norm_num
      have hmoment_le : ∫ y, y ^ 2 ∂(ν e) ≤ maxEdgeSecondMoment H hE P w := by
        rw [hν_sq_eq e]
        exact integral_sq_le_maxEdgeSecondMoment H hE P w e
      exact hv1.trans (mul_le_mul_of_nonneg_right hmoment_le hind_nn)
    calc ∫ x, v e x ∂Measure.pi ν
        ≤ ∫ x, maxEdgeSecondMoment H hE P w *
            ∫ y, ind e (Function.update x e y) ∂(ν e) ∂Measure.pi ν :=
          integral_mono (hv_int e) (houter_int.const_mul _) hslice_le
      _ = maxEdgeSecondMoment H hE P w *
            ∫ x, ∫ y, ind e (Function.update x e y) ∂(ν e) ∂Measure.pi ν :=
          integral_const_mul _ _
      _ = maxEdgeSecondMoment H hE P w *
            ∫ p : (H.edgeSet → ℝ) × ℝ, ind e (Function.update p.1 e p.2)
              ∂((Measure.pi ν).prod (ν e)) := by
          rw [integral_prod _ hind_upd_int]
      _ = maxEdgeSecondMoment H hE P w * ∫ x, ind e x ∂Measure.pi ν := by
          rw [← integral_map mp.aemeasurable (hind_meas e).aestronglyMeasurable, mp.map_eq]
  have hsum_ind : ∀ u : H.edgeSet → ℝ,
      ∑ e : H.edgeSet, ind e u = (H.strongMatchingNum k : ℝ) := fun u ↦ by
    have hmem := canonicalMinMatching_mem H k u
    have hsub := (mem_maxStrongMatchings.mp hmem).1.subset_edgeSet
    have hcard := card_canonicalMinMatching H k u
    rw [sum_indicator_edgeSet_const H hsub 1, mul_one, hcard]
  calc Var[fun ω ↦ M (Wmap ω); P]
      = Var[M; Measure.pi ν] := hvar_eq
    _ ≤ ∑ e : H.edgeSet, ∫ x, v e x ∂Measure.pi ν := hvar_sum
    _ ≤ ∑ e : H.edgeSet, maxEdgeSecondMoment H hE P w * ∫ x, ind e x ∂Measure.pi ν :=
      Finset.sum_le_sum fun e _ ↦ hterm_bound e
    _ = maxEdgeSecondMoment H hE P w * ∑ e : H.edgeSet, ∫ x, ind e x ∂Measure.pi ν :=
      (Finset.mul_sum _ _ _).symm
    _ = maxEdgeSecondMoment H hE P w * ∫ x, (∑ e : H.edgeSet, ind e x) ∂Measure.pi ν := by
      rw [integral_finsetSum Finset.univ fun e _ ↦ hind_int_pi e]
    _ = maxEdgeSecondMoment H hE P w * ∫ _x, (H.strongMatchingNum k : ℝ) ∂Measure.pi ν := by
      simp_rw [hsum_ind]
    _ = maxEdgeSecondMoment H hE P w * (H.strongMatchingNum k : ℝ) := by simp

/-- **Theorem 1(a), variance bound (`thm_gen` (a), eq. `mk_mean2`)**:
for any finite graph `H` with `E(H).Nonempty` (without requiring `NoIsolatedEdges`) and mutually
independent nonnegative `L²` edge weights `w`,
`Var[M_k(H); P] ≤ 4 * max_{e ∈ E(H)} E[w(e)^2] * ν_k(H)`. -/
theorem minStrongMatchingWeight_variance_le_four_mul {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) (k : ℕ) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {w : H.edgeSet → Ω → ℝ} (hw_nn : ∀ e ω, 0 ≤ w e ω)
    (hw_L2 : ∀ e, MemLp (w e) 2 P) (hindep : iIndepFun w P) :
    Var[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω); P] ≤
      4 * maxEdgeSecondMoment H hE P w * (H.strongMatchingNum k : ℝ) := by
  have h1 := minStrongMatchingWeight_variance_le H hE k hw_nn hw_L2 hindep
  have hnn : 0 ≤ maxEdgeSecondMoment H hE P w * (H.strongMatchingNum k : ℝ) :=
    mul_nonneg (maxEdgeSecondMoment_nonneg H hE P w) (Nat.cast_nonneg _)
  linarith

/-- **Theorem 1(a) combined (`thm_gen` (a), eq. `mk_mean2`)**:
for any finite graph `H` with `E(H).Nonempty` and mutually independent nonnegative `L²` edge
weights `w`,
`E[M_k(H)] ≤ μ * ν_k(H)` and `Var[M_k(H); P] ≤ 4 * μ₂ * ν_k(H)`. -/
theorem weightedMatching_mean_var_le {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hE : H.edgeSet.Nonempty) (k : ℕ) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {w : H.edgeSet → Ω → ℝ} (hw_nn : ∀ e ω, 0 ≤ w e ω)
    (hw_L2 : ∀ e, MemLp (w e) 2 P) (hindep : iIndepFun w P) :
    P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)] ≤
        maxEdgeMean H hE P w * (H.strongMatchingNum k : ℝ) ∧
      Var[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω); P] ≤
        4 * maxEdgeSecondMoment H hE P w * (H.strongMatchingNum k : ℝ) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hw_meas : ∀ e, AEMeasurable (w e) P := fun e ↦
    (hw_L2 e).aestronglyMeasurable.aemeasurable
  have hw_int : ∀ e, Integrable (w e) P := fun e ↦ (hw_L2 e).integrable one_le_two
  exact ⟨minStrongMatchingWeight_integral_le H hE k hw_meas hw_nn hw_int,
    minStrongMatchingWeight_variance_le_four_mul H hE k hw_nn hw_L2 hindep⟩

end MeanAndVariance

/-! ### 3. Theorem 1(b): Exponential Tail and Linear Lower Bound (`thm_gen` (b), `mk_mean`) -/

section LinearLowerBound

private lemma exists_pos_lt_of_tendsto_nhdsWithin_zero {F₂ : ℝ → ℝ}
    (hF₂_tendsto : Filter.Tendsto F₂ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ F₂ γ ≤ ε := by
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), F₂ x ∈ Set.Iio ε :=
    hF₂_tendsto.eventually (Iio_mem_nhds hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ / 2, half_pos hδ_pos, le_of_lt (hδ ?_ ?_)⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  · exact half_pos hδ_pos

private lemma integral_indicator_le_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : Ω → ℝ) (hf : AEMeasurable f P) (γ : ℝ) :
    P[fun ω ↦ if f ω ≤ γ then (1 : ℝ) else 0] = P.real {ω | f ω ≤ γ} := by
  let f' : Ω → ℝ := hf.mk f
  have hmk : f =ᵐ[P] f' := hf.ae_eq_mk
  have hf'_meas : Measurable f' := hf.measurable_mk
  let S : Set Ω := {ω | f ω ≤ γ}
  let S' : Set Ω := {ω | f' ω ≤ γ}
  have hS'_meas : MeasurableSet S' := hf'_meas measurableSet_Iic
  have hset_ae : (S : Set Ω) =ᵐ[P] S' := by
    filter_upwards [hmk] with ω hω
    simp [S, S', hω]
  have hfun_ae : (fun ω ↦ if f ω ≤ γ then (1 : ℝ) else 0) =ᵐ[P] S'.indicator 1 := by
    filter_upwards [hmk] with ω hω
    by_cases h : f' ω ≤ γ
    · have h' : f ω ≤ γ := hω ▸ h
      simp [S', h, h']
    · have h' : ¬ f ω ≤ γ := fun hle ↦ h (hω ▸ hle)
      simp [S', h, h']
  rw [integral_congr_ae hfun_ae, integral_indicator_one hS'_meas,
    measureReal_congr hset_ae.symm]

/-- **Exponential tail bound (`dev_low`) for Theorem 1(b)**:
under the stochastic domination assumption `0 < F₁(x) ≤ P(w(e) ≤ x) ≤ F₂(x)` with
`F₂(x) → 0` as `x → 0⁺`, there exist constants `γ₁, γ₂ > 0` depending only on `Δ, k, F₁, F₂`
such that `P(M_k(H) ≥ γ₁ * ν_k(H)) ≥ 1 - exp (-γ₂ * |E(H)|)` for every graph `H` of maximum
degree `≤ Δ` with `E(H).Nonempty` (without requiring `NoIsolatedEdges`). -/
theorem minStrongMatchingWeight_tail_ge (Δ k : ℕ) (hΔ : 1 ≤ Δ) {F₁ F₂ : ℝ → ℝ}
    (hF₁_pos : ∀ {x : ℝ}, 0 < x → 0 < F₁ x)
    (hF₂_tendsto : Filter.Tendsto F₂ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ∃ γ₁ > 0, ∃ γ₂ > 0, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeSet.Nonempty → H.maxDegree ≤ Δ → ∀ {Ω : Type v} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (w : H.edgeSet → Ω → ℝ),
      (∀ e, AEMeasurable (w e) P) →
      (∀ e ω, 0 ≤ w e ω) →
      iIndepFun w P →
      (∀ {x : ℝ}, 0 < x → ∀ e : H.edgeSet,
        F₁ x ≤ P.real {ω | w e ω ≤ x} ∧ P.real {ω | w e ω ≤ x} ≤ F₂ x) →
      1 - Real.exp (-γ₂ * (H.edgeSet.ncard : ℝ)) ≤
        P.real {ω | γ₁ * (H.strongMatchingNum k : ℝ) ≤
          minStrongMatchingWeight H k (fun e ↦ w e ω)} := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hε_pos : (0 : ℝ) < 1 / (24 * (Δ : ℝ) ^ (k + 1)) := by positivity
  obtain ⟨γ, hγ_pos, hF₂γ⟩ := exists_pos_lt_of_tendsto_nhdsWithin_zero hF₂_tendsto hε_pos
  have hF₁γ : 0 < F₁ γ := hF₁_pos hγ_pos
  refine ⟨γ / 2, half_pos hγ_pos, F₁ γ / 12, by positivity, ?_⟩
  intro V _ H _ hE hdeg Ω _ P _ w hw_meas hw_nn hindep hsto
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let X : H.edgeSet → Ω → ℝ := fun e ω ↦ if w e ω ≤ γ then 1 else 0
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ y ↦ if y ≤ γ then (1 : ℝ) else 0)
      fun _ ↦ measurable_const.ite measurableSet_Iic measurable_const
  have hX_meas : ∀ e ∈ (Finset.univ : Finset H.edgeSet), AEMeasurable (X e) P := fun e _ ↦
    (measurable_const.ite measurableSet_Iic measurable_const).comp_aemeasurable (hw_meas e)
  have hX_01 : ∀ e ∈ (Finset.univ : Finset H.edgeSet), ∀ᵐ ω ∂P, X e ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun e _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X]
      split_ifs <;> simp
  have hP_X : ∀ e : H.edgeSet, P[X e] = P.real {ω | w e ω ≤ γ} := fun e ↦
    integral_indicator_le_eq_measureReal (w e) (hw_meas e) γ
  have hm_card : (Fintype.card H.edgeSet : ℝ) = (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast Set.fintypeCard_eq_ncard H.edgeSet
  have hsum_lo : (H.edgeSet.ncard : ℝ) * F₁ γ ≤ ∑ e : H.edgeSet, P[X e] := by
    calc (H.edgeSet.ncard : ℝ) * F₁ γ
        = ∑ _e : H.edgeSet, F₁ γ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm_card]
      _ ≤ ∑ e : H.edgeSet, P[X e] := Finset.sum_le_sum fun e _ ↦ by
          rw [hP_X e]
          exact (hsto hγ_pos e).1
  have hsum_hi : ∑ e : H.edgeSet, P[X e] ≤ (H.edgeSet.ncard : ℝ) * F₂ γ := by
    calc ∑ e : H.edgeSet, P[X e]
        ≤ ∑ _e : H.edgeSet, F₂ γ := Finset.sum_le_sum fun e _ ↦ by
          rw [hP_X e]
          exact (hsto hγ_pos e).2
      _ = (H.edgeSet.ncard : ℝ) * F₂ γ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm_card]
  have hchernoff := unitSum_ge_one_add_mul_le_of_le hindepX hX_meas hX_01 hsum_lo hsum_hi
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hexp_eq :
      -((H.edgeSet.ncard : ℝ) * F₁ γ) * (1 / 2 : ℝ) ^ 2 / 3 =
        -(F₁ γ / 12) * (H.edgeSet.ncard : ℝ) := by ring
  rw [hexp_eq] at hchernoff
  let badEvent : Set Ω :=
    {ω | (1 + 1 / 2 : ℝ) * ((H.edgeSet.ncard : ℝ) * F₂ γ) ≤ ∑ e : H.edgeSet, X e ω}
  let goodEvent : Set Ω :=
    {ω | (γ / 2) * (H.strongMatchingNum k : ℝ) ≤ minStrongMatchingWeight H k (fun e ↦ w e ω)}
  have hbad_null : NullMeasurableSet badEvent P := by
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ e : H.edgeSet, X e ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun e _ ↦ hX_meas e (Finset.mem_univ e)
    exact hsum_meas.nullMeasurable measurableSet_Ici
  have hsub : badEventᶜ ⊆ goodEvent := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, badEvent] at hω
    simp only [Set.mem_ofPred_eq, goodEvent]
    let U := canonicalMinMatching H k (fun e ↦ w e ω)
    have hU_mem : U ∈ maxStrongMatchings H k := canonicalMinMatching_mem H k _
    have hU_sub : (U : Set (Sym2 V)) ⊆ H.edgeSet :=
      (mem_maxStrongMatchings.mp hU_mem).1.subset_edgeSet
    have hU_card : U.card = H.strongMatchingNum k := card_canonicalMinMatching H k _
    have hMk_eq : minStrongMatchingWeight H k (fun e ↦ w e ω) =
        matchingWeight H U (fun e ↦ w e ω) :=
      (matchingWeight_canonicalMinMatching H k _).symm
    have hwt_lb :
        ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ (1 - X e ω) * γ) e.1 ≤
          matchingWeight H U (fun e ↦ w e ω) := by
      rw [matchingWeight_eq_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hm : e.1 ∈ U
      · simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hm), X]
        by_cases hle : w e ω ≤ γ
        · simp [hle, hw_nn e ω]
        · simp [hle, le_of_lt (not_le.mp hle)]
      · simp [hm]
    have hsum_ind_sub :
        ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ (1 - X e ω) * γ) e.1 =
          ((U.card : ℝ) - ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ X e ω) e.1) *
            γ := by
      have h1 :
          ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ (1 - X e ω) * γ) e.1 =
            (∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ 1 - X e ω) e.1) * γ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hm : e.1 ∈ U
        · simp [hm]
        · simp [hm]
      have h2 :
          ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ 1 - X e ω) e.1 =
            (∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1) -
              ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ X e ω) e.1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hm : e.1 ∈ U
        · simp [hm]
        · simp [hm]
      rw [h1, h2, sum_indicator_edgeSet_const H hU_sub 1, mul_one]
    have hX_U_le :
        ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ X e ω) e.1 ≤
          ∑ e : H.edgeSet, X e ω := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hm : e.1 ∈ U
      · simp [hm]
      · have hX_nn : 0 ≤ X e ω := by dsimp only [X]; split_ifs <;> norm_num
        simp [hm, hX_nn]
    have hsm_lb := strongMatching_maxDegree_lower_bound H hE k
    have hmax_pos : (0 : ℝ) < 8 * (H.maxDegree : ℝ) ^ (k + 1) := by
      obtain ⟨e₀, he₀⟩ := id hE
      have h1 : 1 ≤ H.maxDegree := by
        induction e₀ using Sym2.ind with
        | _ u v => exact (he₀ : H.Adj u v).degree_pos_left.trans_le (H.degree_le_maxDegree u)
      have h1r : (1 : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast h1
      positivity
    have hm_le : (H.edgeSet.ncard : ℝ) ≤
        8 * (Δ : ℝ) ^ (k + 1) * (H.strongMatchingNum k : ℝ) := by
      have hm1 : (H.edgeSet.ncard : ℝ) ≤
          (H.strongMatchingNum k : ℝ) * (8 * (H.maxDegree : ℝ) ^ (k + 1)) :=
        (div_le_iff₀ hmax_pos).mp hsm_lb
      have hpow : (H.maxDegree : ℝ) ^ (k + 1) ≤ (Δ : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg) _
      nlinarith [show (0 : ℝ) ≤ (H.strongMatchingNum k : ℝ) from Nat.cast_nonneg _]
    have hF₂_nn : 0 ≤ F₂ γ := by
      obtain ⟨e₀, he₀⟩ := id hE
      exact le_trans hF₁γ.le ((hsto hγ_pos ⟨e₀, he₀⟩).1.trans (hsto hγ_pos ⟨e₀, he₀⟩).2)
    have hbad_le : (1 + 1 / 2 : ℝ) * ((H.edgeSet.ncard : ℝ) * F₂ γ) ≤
        (1 / 2 : ℝ) * (H.strongMatchingNum k : ℝ) := by
      have hprod : 12 * (Δ : ℝ) ^ (k + 1) * F₂ γ ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hF₂γ (show (0 : ℝ) ≤ 12 * (Δ : ℝ) ^ (k + 1) by
          positivity)
        refine hmul.trans_eq ?_
        field_simp [hΔ_pos.ne']
        norm_num
      calc (1 + 1 / 2 : ℝ) * ((H.edgeSet.ncard : ℝ) * F₂ γ)
          ≤ (1 + 1 / 2 : ℝ) * ((8 * (Δ : ℝ) ^ (k + 1) * (H.strongMatchingNum k : ℝ)) * F₂ γ) := by
            gcongr
        _ = (12 * (Δ : ℝ) ^ (k + 1) * F₂ γ) * (H.strongMatchingNum k : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (H.strongMatchingNum k : ℝ) := by gcongr
    have hU_sub_le : (1 / 2 : ℝ) * (H.strongMatchingNum k : ℝ) ≤
        (U.card : ℝ) - ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ X e ω) e.1 := by
      rw [hU_card]
      linarith
    calc (γ / 2) * (H.strongMatchingNum k : ℝ)
        = ((1 / 2 : ℝ) * (H.strongMatchingNum k : ℝ)) * γ := by ring
      _ ≤ ((U.card : ℝ) -
            ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ X e ω) e.1) * γ :=
          mul_le_mul_of_nonneg_right hU_sub_le hγ_pos.le
      _ = ∑ e : H.edgeSet, (U : Set (Sym2 V)).indicator (fun _ ↦ (1 - X e ω) * γ) e.1 :=
          hsum_ind_sub.symm
      _ ≤ matchingWeight H U (fun e ↦ w e ω) := hwt_lb
      _ = minStrongMatchingWeight H k (fun e ↦ w e ω) := hMk_eq.symm
  have hcompl : 1 - Real.exp (-(F₁ γ / 12) * (H.edgeSet.ncard : ℝ)) ≤ P.real badEventᶜ := by
    rw [measureReal_compl₀ hbad_null, probReal_univ]
    exact sub_le_sub_left hchernoff 1
  exact hcompl.trans (measureReal_mono hsub)

/-- **Theorem 1(b) (`thm_gen` (b), eqs. `sto_dom` and `mk_mean`)**:
given `Δ ≥ 1`, `k : ℕ`, and bounding functions `F₁, F₂ : ℝ → ℝ` with `F₁ x > 0` for `x > 0`
and `F₂ x → 0` as `x → 0⁺`, there exists a constant `C > 0` (depending only on `Δ, k, F₁, F₂`)
such that for any finite graph `H` with `E(H).Nonempty` and `H.maxDegree ≤ Δ` (without requiring
`NoIsolatedEdges`) and any mutually independent nonnegative integrable edge weights `w`
satisfying `F₁ x ≤ P(w(e) ≤ x) ≤ F₂ x` for all `x > 0`,
`C * ν_k(H) ≤ E[M_k(H)]`. -/
theorem minStrongMatchingWeight_linear_lower_bound (Δ k : ℕ) (hΔ : 1 ≤ Δ) {F₁ F₂ : ℝ → ℝ}
    (hF₁_pos : ∀ {x : ℝ}, 0 < x → 0 < F₁ x)
    (hF₂_tendsto : Filter.Tendsto F₂ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ∃ C > 0, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeSet.Nonempty → H.maxDegree ≤ Δ → ∀ {Ω : Type v} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (w : H.edgeSet → Ω → ℝ),
      (∀ e, AEMeasurable (w e) P) →
      (∀ e ω, 0 ≤ w e ω) →
      (∀ e, Integrable (w e) P) →
      iIndepFun w P →
      (∀ {x : ℝ}, 0 < x → ∀ e : H.edgeSet,
        F₁ x ≤ P.real {ω | w e ω ≤ x} ∧ P.real {ω | w e ω ≤ x} ≤ F₂ x) →
      C * (H.strongMatchingNum k : ℝ) ≤
        P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)] := by
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, htail⟩ :=
    minStrongMatchingWeight_tail_ge Δ k hΔ hF₁_pos hF₂_tendsto
  have hC_pos : 0 < γ₁ * (1 - Real.exp (-γ₂)) := by
    have hexp_lt : Real.exp (-γ₂) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ₂)
    exact mul_pos hγ₁ (sub_pos.mpr hexp_lt)
  refine ⟨γ₁ * (1 - Real.exp (-γ₂)), hC_pos, ?_⟩
  intro V _ H _ hE hdeg Ω _ P _ w hw_meas hw_nn hw_int hindep hsto
  have hprob := htail H hE hdeg P w hw_meas hw_nn hindep hsto
  have hm_pos : 1 ≤ H.edgeSet.ncard := by
    classical
    let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
    rw [← Set.fintypeCard_eq_ncard H.edgeSet]
    exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hE.to_subtype)
  have hexp_le : Real.exp (-γ₂ * (H.edgeSet.ncard : ℝ)) ≤ Real.exp (-γ₂) := by
    refine Real.exp_le_exp.mpr ?_
    have hm1 : (1 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  have hprob1 : 1 - Real.exp (-γ₂) ≤
      P.real {ω | γ₁ * (H.strongMatchingNum k : ℝ) ≤
        minStrongMatchingWeight H k (fun e ↦ w e ω)} :=
    (sub_le_sub_left hexp_le 1).trans hprob
  have hMk_nn : 0 ≤ᵐ[P] fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω) :=
    Filter.Eventually.of_forall fun ω ↦ minStrongMatchingWeight_nonneg fun e ↦ hw_nn e ω
  have hMk_int := integrable_minStrongMatchingWeight H k hw_meas hw_nn hw_int
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg hMk_nn hMk_int (γ₁ * (H.strongMatchingNum k : ℝ))
  have hc_nn : 0 ≤ γ₁ * (H.strongMatchingNum k : ℝ) :=
    mul_nonneg hγ₁.le (Nat.cast_nonneg _)
  calc (γ₁ * (1 - Real.exp (-γ₂))) * (H.strongMatchingNum k : ℝ)
      = (γ₁ * (H.strongMatchingNum k : ℝ)) * (1 - Real.exp (-γ₂)) := by ring
    _ ≤ (γ₁ * (H.strongMatchingNum k : ℝ)) *
          P.real {ω | γ₁ * (H.strongMatchingNum k : ℝ) ≤
            minStrongMatchingWeight H k (fun e ↦ w e ω)} :=
        mul_le_mul_of_nonneg_left hprob1 hc_nn
    _ ≤ P[fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)] := hmarkov

end LinearLowerBound

/-! ### 4. Joint-Domain Non-Vacuity Witnesses (`SimpleGraph.pathGraph 3`) -/

section NonVacuity

private lemma pathGraph3_edge_eq (e : (SimpleGraph.pathGraph 3).edgeSet) :
    e.1 = s((0 : Fin 3), 1) ∨ e.1 = s((1 : Fin 3), 2) := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    have hadj : (SimpleGraph.pathGraph 3).Adj a b := he
    rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases a <;> fin_cases b <;> simp at hadj ⊢

private lemma pathGraph3_edge_ne : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide

private lemma pathGraph3EdgeIdx_injective :
    Function.Injective (fun e : (SimpleGraph.pathGraph 3).edgeSet ↦
      if e.1 = s((0 : Fin 3), 1) then (0 : Fin 2) else 1) := by
  intro e₁ e₂ h
  dsimp only at h
  rcases pathGraph3_edge_eq e₁ with h₁ | h₁ <;> rcases pathGraph3_edge_eq e₂ with h₂ | h₂
  · exact Subtype.ext (h₁.trans h₂.symm)
  · simp [h₁, h₂, pathGraph3_edge_ne.symm] at h
  · simp [h₁, h₂, pathGraph3_edge_ne.symm] at h
  · exact Subtype.ext (h₁.trans h₂.symm)

private lemma pathGraph3_maxDegree_le : (SimpleGraph.pathGraph 3).maxDegree ≤ 2 := by
  decide

private lemma pathGraph3_strongMatchingNum_zero :
    (SimpleGraph.pathGraph 3).strongMatchingNum 0 = 1 := by
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ :=
      (SimpleGraph.pathGraph 3).exists_finset_isStrongMatching_card_eq_strongMatchingNum 0
    rw [← hcard, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    have h1 : (1 : Fin 3) ∈ e₁ := by
      have hm := pathGraph3_edge_eq ⟨e₁, hM.subset_edgeSet he₁⟩
      dsimp only at hm
      rcases hm with h | h <;> rw [h] <;> simp
    have h2 : (1 : Fin 3) ∈ e₂ := by
      have hm := pathGraph3_edge_eq ⟨e₂, hM.subset_edgeSet he₂⟩
      dsimp only at hm
      rcases hm with h | h <;> rw [h] <;> simp
    exact Set.disjoint_left.mp (hM.disjoint_edges he₁ he₂ hne) h1 h2
  · have hsm : (SimpleGraph.pathGraph 3).IsStrongMatching 0
        (({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) := by
      rw [Finset.coe_singleton, SimpleGraph.isStrongMatching_singleton_iff]
      exact (by decide : (SimpleGraph.pathGraph 3).Adj 0 1)
    simpa using hsm.card_le_strongMatchingNum

/-- **Concrete Part (a) non-vacuity witness**: on `SimpleGraph.pathGraph 3` (`k = 0`,
`ν_0(P_3) = 1`) equipped with independent fair `{1, 2}`-valued coin edge weights on `Fin 2 → Bool`,
`weightedMatching_mean_var_le` holds with `E[M_0] ≤ 3 / 2` and `Var[M_0] ≤ 10`. -/
theorem weightedMatching_pathGraph3_coin_witness :
    let H := SimpleGraph.pathGraph 3
    let coin : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ coin
    let idx : H.edgeSet → Fin 2 := fun e ↦ if e.1 = s((0 : Fin 3), 1) then 0 else 1
    let w : H.edgeSet → (Fin 2 → Bool) → ℝ := fun e ω ↦ if ω (idx e) then 2 else 1
    (H.strongMatchingNum 0 = 1) ∧
      P[fun ω ↦ minStrongMatchingWeight H 0 (fun e ↦ w e ω)] ≤
        (3 / 2 : ℝ) * (H.strongMatchingNum 0 : ℝ) ∧
      Var[fun ω ↦ minStrongMatchingWeight H 0 (fun e ↦ w e ω); P] ≤
        4 * (5 / 2 : ℝ) * (H.strongMatchingNum 0 : ℝ) := by
  intro H coin P idx w
  have hE : H.edgeSet.Nonempty := ⟨s((0 : Fin 3), 1), by decide⟩
  have hw_meas : ∀ e, AEMeasurable (w e) P := fun e ↦ by
    refine Measurable.aemeasurable ?_
    exact measurable_const.ite
      (measurableSet_singleton true |>.preimage (measurable_pi_apply (idx e)))
      measurable_const
  have hw_nn : ∀ e ω, 0 ≤ w e ω := fun e ω ↦ by
    dsimp only [w]
    split_ifs <;> norm_num
  have hw_L2 : ∀ e, MemLp (w e) 2 P := fun e ↦
    MemLp.of_bound (hw_meas e).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [w]
      split_ifs <;> norm_num)
  have hindep : iIndepFun w P := by
    have hpi : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Bool) ↦ if ω i then (2 : ℝ) else 1) P :=
      iIndepFun_pi fun i ↦ (Measurable.of_discrete : Measurable fun b : Bool ↦
        if b then (2 : ℝ) else 1).aemeasurable
    exact hpi.precomp pathGraph3EdgeIdx_injective
  have hmain := weightedMatching_mean_var_le H hE 0 hw_nn hw_L2 hindep
  have hcoin_int :
      ∀ (f : Bool → ℝ), ∫ b, f b ∂coin = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false :=
    fun f ↦ by
      dsimp only [coin]
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      ring
  have heval_int : ∀ (e : H.edgeSet) (f : Bool → ℝ),
      P[fun ω ↦ f (ω (idx e))] = ∫ b, f b ∂coin := fun e f ↦ by
    have mp := measurePreserving_eval (fun _ : Fin 2 ↦ coin) (idx e)
    rw [← integral_map mp.aemeasurable (Measurable.of_discrete : Measurable f).aestronglyMeasurable,
      mp.map_eq]
  have hmean_eq : maxEdgeMean H hE P w = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxEdgeMean_le_iff]
      intro e
      have hcomp : P[w e] = ∫ b, (if b then (2 : ℝ) else 1) ∂coin :=
        heval_int e (fun b : Bool ↦ if b then (2 : ℝ) else 1)
      rw [hcomp, hcoin_int]
      norm_num
    · refine le_trans ?_ (integral_le_maxEdgeMean H hE P w ⟨s((0 : Fin 3), 1), by decide⟩)
      have hcomp : P[w ⟨s((0 : Fin 3), 1), by decide⟩] =
          ∫ b, (if b then (2 : ℝ) else 1) ∂coin :=
        heval_int ⟨s((0 : Fin 3), 1), by decide⟩ (fun b : Bool ↦ if b then (2 : ℝ) else 1)
      rw [hcomp, hcoin_int]
      norm_num
  have hsq_eq : maxEdgeSecondMoment H hE P w = 5 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxEdgeSecondMoment_le_iff]
      intro e
      have hcomp : P[fun ω ↦ w e ω ^ 2] = ∫ b, (if b then (2 : ℝ) else 1) ^ 2 ∂coin :=
        heval_int e (fun b : Bool ↦ (if b then (2 : ℝ) else 1) ^ 2)
      rw [hcomp, hcoin_int]
      norm_num
    · refine le_trans ?_ (integral_sq_le_maxEdgeSecondMoment H hE P w
        ⟨s((0 : Fin 3), 1), by decide⟩)
      have hcomp : P[fun ω ↦ w ⟨s((0 : Fin 3), 1), by decide⟩ ω ^ 2] =
          ∫ b, (if b then (2 : ℝ) else 1) ^ 2 ∂coin :=
        heval_int ⟨s((0 : Fin 3), 1), by decide⟩ (fun b : Bool ↦ (if b then (2 : ℝ) else 1) ^ 2)
      rw [hcomp, hcoin_int]
      norm_num
  rw [hmean_eq, hsq_eq] at hmain
  exact ⟨pathGraph3_strongMatchingNum_zero, hmain.1, hmain.2⟩

/-- **Concrete joint Part (a) and Part (b) non-vacuity witness**: on `SimpleGraph.pathGraph 3`
(`Δ = 2`, `k = 0`, `ν_0(P_3) = 1`) equipped with independent uniform `[0, 1]` edge weights on
`Fin 2 → ℝ`, both the upper bounds of Theorem 1(a) and the stochastic-domination hypotheses and
linear lower bound of Theorem 1(b) are jointly inhabited with `F₁(x) = F₂(x) = min x 1`. -/
theorem weightedMatching_pathGraph3_uniform_witness :
    let H := SimpleGraph.pathGraph 3
    let hE : H.edgeSet.Nonempty := ⟨s((0 : Fin 3), 1), by decide⟩
    let u : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have : IsProbabilityMeasure u := ⟨by simp [u, Real.volume_Icc]⟩
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ u
    let idx : H.edgeSet → Fin 2 := fun e ↦ if e.1 = s((0 : Fin 3), 1) then 0 else 1
    let w : H.edgeSet → (Fin 2 → ℝ) → ℝ := fun e ω ↦ max 0 (min 1 (ω (idx e)))
    (P[fun ω ↦ minStrongMatchingWeight H 0 (fun e ↦ w e ω)] ≤
        maxEdgeMean H hE P w * (H.strongMatchingNum 0 : ℝ) ∧
      Var[fun ω ↦ minStrongMatchingWeight H 0 (fun e ↦ w e ω); P] ≤
        4 * maxEdgeSecondMoment H hE P w * (H.strongMatchingNum 0 : ℝ)) ∧
      ∃ C > 0, C * (H.strongMatchingNum 0 : ℝ) ≤
        P[fun ω ↦ minStrongMatchingWeight H 0 (fun e ↦ w e ω)] := by
  intro H hE u _ P idx w
  have hclamp_meas : Measurable (fun y : ℝ ↦ max (0 : ℝ) (min 1 y)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hw_meas : ∀ e, AEMeasurable (w e) P := fun e ↦
    (hclamp_meas.comp (measurable_pi_apply (idx e))).aemeasurable
  have hw_nn : ∀ e ω, 0 ≤ w e ω := fun e ω ↦ le_max_left 0 _
  have hw_le1 : ∀ e ω, w e ω ≤ 1 := fun e ω ↦
    max_le (by norm_num) (min_le_left 1 _)
  have hw_int : ∀ e, Integrable (w e) P := fun e ↦
    Integrable.of_bound (hw_meas e).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nn e ω)]
      exact hw_le1 e ω)
  have hw_L2 : ∀ e, MemLp (w e) 2 P := fun e ↦
    MemLp.of_bound (hw_meas e).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nn e ω)]
      exact hw_le1 e ω)
  have hindep : iIndepFun w P := by
    have hpi : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ max (0 : ℝ) (min 1 (ω i))) P :=
      iIndepFun_pi fun _ ↦ hclamp_meas.aemeasurable
    exact hpi.precomp pathGraph3EdgeIdx_injective
  have hPartA := weightedMatching_mean_var_le H hE 0 hw_nn hw_L2 hindep
  let F : ℝ → ℝ := fun x ↦ min x 1
  have hF_pos : ∀ {x : ℝ}, 0 < x → 0 < F x := fun hx ↦ lt_min hx zero_lt_one
  have hF_tendsto : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : Continuous F := continuous_id.min continuous_const
    have h0 : F 0 = 0 := by simp [F]
    exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC_pos, hbound⟩ :=
    minStrongMatchingWeight_linear_lower_bound 2 0 (by decide) hF_pos hF_tendsto
  have hsto : ∀ {x : ℝ}, 0 < x → ∀ e : H.edgeSet,
      F x ≤ P.real {ω | w e ω ≤ x} ∧ P.real {ω | w e ω ≤ x} ≤ F x := by
    intro x hx e
    have hpre : {ω : Fin 2 → ℝ | w e ω ≤ x} =
        (fun ω : Fin 2 → ℝ ↦ ω (idx e)) ⁻¹' {y : ℝ | max 0 (min 1 y) ≤ x} := rfl
    have hset_meas : MeasurableSet {y : ℝ | max (0 : ℝ) (min 1 y) ≤ x} :=
      hclamp_meas measurableSet_Iic
    have mp := measurePreserving_eval (fun _ : Fin 2 ↦ u) (idx e)
    have hP_eq : P.real {ω | w e ω ≤ x} = u.real {y : ℝ | max 0 (min 1 y) ≤ x} := by
      rw [hpre]
      exact mp.measureReal_preimage hset_meas.nullMeasurableSet
    have hinter : {y : ℝ | max (0 : ℝ) (min 1 y) ≤ x} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc (0 : ℝ) (min x 1) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hy, hy0, hy1⟩
        have heq : max (0 : ℝ) (min 1 y) = y := by
          rw [min_eq_right hy1, max_eq_right hy0]
        rw [heq] at hy
        exact ⟨hy0, le_min hy hy1⟩
      · rintro ⟨hy0, hy_min⟩
        have hy1 : y ≤ 1 := hy_min.trans (min_le_right _ _)
        have heq : max (0 : ℝ) (min 1 y) = y := by
          rw [min_eq_right hy1, max_eq_right hy0]
        rw [heq]
        exact ⟨hy_min.trans (min_le_left _ _), hy0, hy1⟩
    have hu_eq : u.real {y : ℝ | max (0 : ℝ) (min 1 y) ≤ x} = F x := by
      rw [measureReal_def, Measure.restrict_apply hset_meas, hinter, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min hx.le zero_le_one))]
      simp [F]
    rw [hP_eq, hu_eq]
    exact ⟨le_rfl, le_rfl⟩
  have hPartB := hbound H hE pathGraph3_maxDegree_le P w hw_meas hw_nn hw_int hindep hsto
  exact ⟨hPartA, C, hC_pos, hPartB⟩

end NonVacuity

end Papers.arxiv_2108_07650
