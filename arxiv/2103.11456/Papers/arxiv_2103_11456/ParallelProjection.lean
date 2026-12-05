module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StringAveraging
public import «Papers».arxiv_2103_11456.NonnegConeProjection

/-!
# Parallel Projection Algorithm and Likelihood-Estimation Convergence

Formalizes the simultaneous parallel projection algorithm
`\varphi_{(n+1)} = \sum_{q=1}^{Q+2} \beta_q P_{C_q}(\varphi_{(n)})`, proves its norm
convergence in `\mathcal{G} \subset L^2(\mathbb{R})` to a feasible likelihood function
`\varphi^* \in \bigcap_{q=1}^{Q+2} C_q` when the intersection is nonempty, establishes its
convergence to a global minimizer of the weighted sum of squared projection residuals
`\phi(\varphi) = \sum_{q=1}^{Q+2} \beta_q \|\varphi - P_{C_q}(\varphi)\|_{\mathcal{G}}^2`
when the intersection may be empty, and proves the priority-weighting trade-off for
`\beta_{Q+1} = \beta_{Q+2} > \beta_q`.

## Main declarations

- `Papers.arxiv_2103_11456.parallelProjOp` and
  `Papers.arxiv_2103_11456.parallelProjSeq`: the simultaneous weighted projection operator
  `T(\varphi) = \sum_q \beta_q P_{C_q}(\varphi)` and its iteration sequence `\varphi_{(n)}`.
- `Papers.arxiv_2103_11456.tendsto_parallelProjSeq_of_iInter_nonempty`: convergence of
  `\varphi_{(n)}` in any finite-dimensional real Hilbert space to a point of `\bigcap_q C_q`
  whenever `\bigcap_q C_q \neq \emptyset`, `\beta_q > 0`, and `\sum_q \beta_q = 1`.
- `Papers.arxiv_2103_11456.likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.isClosed_likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.convex_likelihoodConstraintFamily`, and
  `Papers.arxiv_2103_11456.nonempty_likelihoodConstraintFamily`: the `Q + 2` nonempty closed
  convex likelihood constraint sets `C_1, \dots, C_Q, C_{Q+1}, C_{Q+2}` in `\mathcal{G}`.
- `Papers.arxiv_2103_11456.tendsto_likelihoodParallelProjSeq`: convergence of the parallel
  projection algorithm on `\mathcal{G} \subset L^2(\mathbb{R})` to a feasible solution
  `\varphi^* \in \bigcap_{q=1}^{Q+2} C_q` of the likelihood estimation problem.
- `Papers.arxiv_2103_11456.weightedSqDistObj`,
  `Papers.arxiv_2103_11456.weightedSqDistObj_parallelProjOp_le_sub`,
  `Papers.arxiv_2103_11456.parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj`,
  `Papers.arxiv_2103_11456.tendsto_parallelProjSeq_isMinOn_weightedSqDistObj`,
  `Papers.arxiv_2103_11456.weighted_priority_tradeoff_of_isMinOn`,
  `Papers.arxiv_2103_11456.weighted_priority_monotone_of_isMinOn`, and
  `Papers.arxiv_2103_11456.weighted_pair_priority_monotone_of_isMinOn`: descent, fixed-point
  optimality, norm convergence to a minimizer of
  `\phi(\varphi) = \sum_{q=1}^{Q+2} \beta_q \|\varphi - P_{C_q}(\varphi)\|_{\mathcal{G}}^2`
  without requiring `\bigcap_q C_q \neq \emptyset`, fixed-weight priority trade-off, and
  single-constraint and pair comparative-statics priority monotonicity.

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):

- ``, ``,
  ``, ``:
  `Papers.arxiv_2103_11456.parallelProjOp`,
  `Papers.arxiv_2103_11456.parallelProjSeq`,
  `Papers.arxiv_2103_11456.tendsto_parallelProjSeq_of_iInter_nonempty`,
  `Papers.arxiv_2103_11456.likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.nonempty_likelihoodConstraintFamily`,
  `Papers.arxiv_2103_11456.tendsto_likelihoodParallelProjSeq`.
- Remark 1 (`Empty Intersection and \beta_q`, lines 252–254):
  `Papers.arxiv_2103_11456.weightedSqDistObj`,
  `Papers.arxiv_2103_11456.weightedSqDistObj_parallelProjOp_le_sub`,
  `Papers.arxiv_2103_11456.parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj`,
  `Papers.arxiv_2103_11456.tendsto_parallelProjSeq_isMinOn_weightedSqDistObj`,
  `Papers.arxiv_2103_11456.weighted_priority_tradeoff_of_isMinOn`,
  `Papers.arxiv_2103_11456.weighted_priority_monotone_of_isMinOn`,
  `Papers.arxiv_2103_11456.weighted_pair_priority_monotone_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11456

open Filter MeasureTheory Optimization ProbabilityTheory Real Set
open scoped InnerProductSpace NNReal Topology

/-! ### Simultaneous Parallel Projection Operator and Sequence -/

/-- Simultaneous weighted parallel projection operator
`T(φ) = ∑ q, β q • Metric.nearestPointProj (Cfam q) φ`. -/
noncomputable def parallelProjOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ : H) : H :=
  ∑ q : ι, β q • Metric.nearestPointProj (Cfam q) φ

/-- Definitional unfolding for `parallelProjOp`. -/
theorem parallelProjOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ : H) :
    parallelProjOp Cfam β φ = ∑ q : ι, β q • Metric.nearestPointProj (Cfam q) φ :=
  rfl

/-- Sequence `φ_{(n)}` generated by the parallel projection recursion
`φ_{(0)} = φ₀`, `φ_{(n+1)} = ∑ q, β q • P_{C_q}(φ_{(n)})`. -/
noncomputable def parallelProjSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ₀ : H) : ℕ → H
  | 0 => φ₀
  | n + 1 => parallelProjOp Cfam β (parallelProjSeq Cfam β φ₀ n)

/-- Base step `parallelProjSeq Cfam β φ₀ 0 = φ₀`. -/
@[simp]
theorem parallelProjSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ₀ : H) :
    parallelProjSeq Cfam β φ₀ 0 = φ₀ :=
  rfl

/-- Inductive step `parallelProjSeq Cfam β φ₀ (n + 1) = parallelProjOp Cfam β (φ_{(n)})`. -/
@[simp]
theorem parallelProjSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ₀ : H) (n : ℕ) :
    parallelProjSeq Cfam β φ₀ (n + 1) =
      parallelProjOp Cfam β (parallelProjSeq Cfam β φ₀ n) :=
  rfl

/-- Singleton-string weight function encoding `β : ι → ℝ` on `Optimization.parallelStringSet ι`. -/
def singletonStringWeight {ι : Type*} (β : ι → ℝ) : List ι → ℝ
  | [q] => β q
  | _ => 0

/-- `parallelProjOp Cfam β φ` coincides with `Optimization.stringAvgProj` on
`Optimization.parallelStringSet ι` with `singletonStringWeight β`. -/
theorem parallelProjOp_eq_stringAvgProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
    (Cfam : ι → Set H) (β : ι → ℝ) (φ : H) :
    parallelProjOp Cfam β φ =
      stringAvgProj Cfam (parallelStringSet ι) (singletonStringWeight β) φ := by
  rw [parallelProjOp_def, stringAvgProj_def, parallelStringSet_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change β q • Metric.nearestPointProj (Cfam q) φ =
    singletonStringWeight β [q] • stringProj Cfam [q] φ
  simp [singletonStringWeight]

/-- Whenever `β : ι → ℝ` has positive entries summing to `1` over a finite nonempty index type `ι`,
`(parallelStringSet ι, singletonStringWeight β)` belongs to `boundedStringPairs ι Δ 1` where
`Δ = Finset.univ.inf' Finset.univ_nonempty β`. -/
theorem parallelStringSet_singletonWeight_mem_boundedStringPairs {ι : Type*} [Fintype ι]
    [Nonempty ι] {β : ι → ℝ} (hβ_pos : ∀ q : ι, 0 < β q) (hβ_sum : ∑ q : ι, β q = 1) :
    (parallelStringSet ι, singletonStringWeight β) ∈
      boundedStringPairs ι (Finset.univ.inf' Finset.univ_nonempty β) 1 := by
  rw [mem_boundedStringPairs_iff, isBoundedStringWeights_iff, isAdmissibleStringWeights_iff,
    isFitStringSet_iff]
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨q, rfl⟩ := mem_parallelStringSet_iff.mp ht
    exact List.cons_ne_nil q []
  · intro q
    exact ⟨[q], mem_parallelStringSet_iff.mpr ⟨q, rfl⟩, List.mem_singleton_self q⟩
  · intro t ht
    obtain ⟨q, rfl⟩ := mem_parallelStringSet_iff.mp ht
    exact hβ_pos q
  · rw [parallelStringSet_def, Finset.sum_map]
    exact hβ_sum
  · intro t ht
    obtain ⟨q, rfl⟩ := mem_parallelStringSet_iff.mp ht
    refine ⟨le_rfl, ?_⟩
    exact Finset.inf'_le β (Finset.mem_univ q)

/-! ### Convergence of the Parallel Projection Algorithm (Feasible Case) -/

/-- **Parallel Projection Algorithm convergence (feasible case)**: in any finite-dimensional real
Hilbert space `H`, for every family `Cfam : ι → Set H` of closed convex sets with nonempty
intersection, every choice of weights `β q > 0` with `∑ q, β q = 1`, and every initial point
`φ₀ : H`, the sequence `parallelProjSeq Cfam β φ₀` converges in norm to some
`φStar ∈ ⋂ q, Cfam q`. -/
theorem tendsto_parallelProjSeq_of_iInter_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι] [Nonempty ι]
    {Cfam : ι → Set H} (hC_closed : ∀ q : ι, IsClosed (Cfam q))
    (hC_conv : ∀ q : ι, Convex ℝ (Cfam q)) (hInter : (⋂ q : ι, Cfam q).Nonempty)
    {β : ι → ℝ} (hβ_pos : ∀ q : ι, 0 < β q) (hβ_sum : ∑ q : ι, β q = 1) (φ₀ : H) :
    ∃ φStar ∈ ⋂ q : ι, Cfam q,
      Filter.Tendsto (parallelProjSeq Cfam β φ₀) Filter.atTop (nhds φStar) := by
  set Δ : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  have hΔ : 0 < Δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hβ_pos q
  have hmem := parallelStringSet_singletonWeight_mem_boundedStringPairs hβ_pos hβ_sum
  refine dsap_perturbed_tendsto_finiteDimensional hC_closed hC_conv hInter hΔ
    (fun _ ↦ hmem) (isBoundedPerturbation_zero (X := H)) fun k ↦ ?_
  simp [parallelProjSeq_succ, parallelProjOp_eq_stringAvgProj]

/-- The `Q + 2` closed convex sets `C_1, ..., C_Q, C_{Q+1}, C_{Q+2}` in `𝒢` for set-theoretic
likelihood estimation: `Q` sample-interval probability slabs, the bounded-support normalization
hyperplane `C_{Q+1}`, and the non-negative Gaussian weight cone `C_{Q+2}`. -/
def likelihoodConstraintFamily {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    Fin (Q + 2) → Set (gaussianSubspace σ x) :=
  Fin.lastCases (nonnegConeSet σ x)
    (Fin.lastCases (normalizationSet σ x S hS_meas hS_bdd)
      fun q : Fin Q ↦ sampleIntervalSet σ x (a q) (b q) (pL q) (pH q))

/-- Every set in `likelihoodConstraintFamily` is closed in `𝒢` when `0 < σ`. -/
theorem isClosed_likelihoodConstraintFamily {N Q : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∀ q : Fin (Q + 2),
      IsClosed (likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
        S hS_meas hS_bdd q) := by
  intro q
  refine Fin.lastCases ?_ ?_ q
  · simpa [likelihoodConstraintFamily] using isClosed_nonnegConeSet hσ x
  · intro q'
    refine Fin.lastCases ?_ ?_ q'
    · simpa [likelihoodConstraintFamily] using isClosed_normalizationSet σ x S hS_meas hS_bdd
    · intro q₀
      simpa [likelihoodConstraintFamily] using
        isClosed_sampleIntervalSet σ x (a q₀) (b q₀) (pL q₀) (pH q₀)

/-- Every set in `likelihoodConstraintFamily` is convex in `𝒢`. -/
theorem convex_likelihoodConstraintFamily {N Q : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∀ q : Fin (Q + 2),
      Convex ℝ (likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
        S hS_meas hS_bdd q) := by
  intro q
  refine Fin.lastCases ?_ ?_ q
  · simpa [likelihoodConstraintFamily] using convex_nonnegConeSet σ x
  · intro q'
    refine Fin.lastCases ?_ ?_ q'
    · simpa [likelihoodConstraintFamily] using convex_normalizationSet σ x S hS_meas hS_bdd
    · intro q₀
      simpa [likelihoodConstraintFamily] using
        convex_sampleIntervalSet σ x (a q₀) (b q₀) (pL q₀) (pH q₀)

/-- Every set in `likelihoodConstraintFamily` is nonempty in `𝒢` when `0 < N`, `0 < σ`,
`a q < b q`, `pL q ≤ pH q`, and `0 < volume S`. -/
theorem nonempty_likelihoodConstraintFamily {N Q : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (a b pL pH : Fin Q → ℝ)
    (hab : ∀ q : Fin Q, a q < b q) (hp : ∀ q : Fin Q, pL q ≤ pH q)
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hS_vol : 0 < volume S) :
    ∀ q : Fin (Q + 2),
      (likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
        S hS_meas hS_bdd q).Nonempty := by
  intro q
  refine Fin.lastCases ?_ ?_ q
  · simpa [likelihoodConstraintFamily] using nonempty_nonnegConeSet σ x
  · intro q'
    refine Fin.lastCases ?_ ?_ q'
    · simpa [likelihoodConstraintFamily] using
        nonempty_normalizationSet
          (projGaussianSubspace_supportIndicatorL2_ne_zero hN hσ x S hS_meas hS_bdd hS_vol)
    · intro q₀
      simpa [likelihoodConstraintFamily] using
        nonempty_sampleIntervalSet (hp q₀)
          (projGaussianSubspace_intervalIndicatorL2_ne_zero hN hσ x (hab q₀))

/-- **Set-theoretic likelihood estimation convergence**: when `0 < σ` and the intersection
`⋂_{q=1}^{Q+2} C_q` is nonempty, for every starting point `φ_{(0)} ∈ 𝒢` and every choice of
weights `β_q > 0` with `∑_{q=1}^{Q+2} β_q = 1`, the parallel projection sequence `φ_{(n)}`
converges in `𝒢` (and in `L²(ℝ)`) to a feasible likelihood function
`φ^* ∈ ⋂_{q=1}^{Q+2} C_q`. -/
theorem tendsto_likelihoodParallelProjSeq {N Q : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (a b pL pH : Fin Q → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hInter :
      (⋂ q : Fin (Q + 2),
        likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
          S hS_meas hS_bdd q).Nonempty)
    {β : Fin (Q + 2) → ℝ} (hβ_pos : ∀ q : Fin (Q + 2), 0 < β q)
    (hβ_sum : ∑ q : Fin (Q + 2), β q = 1) (φ₀ : gaussianSubspace σ x) :
    ∃ φStar ∈ ⋂ q : Fin (Q + 2),
        likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
          S hS_meas hS_bdd q,
      Filter.Tendsto
        (parallelProjSeq
          (likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
            S hS_meas hS_bdd) β φ₀)
        Filter.atTop (nhds φStar) ∧
      Filter.Tendsto
        (fun n ↦
          ((parallelProjSeq
              (likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
                S hS_meas hS_bdd) β φ₀ n :
            gaussianSubspace σ x) : L2Real))
        Filter.atTop (nhds (φStar : L2Real)) := by
  obtain ⟨φStar, hφStar_mem, htend⟩ :=
    tendsto_parallelProjSeq_of_iInter_nonempty
      (isClosed_likelihoodConstraintFamily hσ x (a := a) (b := b) (pL := pL) (pH := pH)
        S hS_meas hS_bdd)
      (convex_likelihoodConstraintFamily σ x (a := a) (b := b) (pL := pL) (pH := pH)
        S hS_meas hS_bdd)
      hInter hβ_pos hβ_sum φ₀
  refine ⟨φStar, hφStar_mem, htend, ?_⟩
  exact (continuous_subtype_val.tendsto φStar).comp htend

/-! ### Inconsistent Feasibility (`⋂ C_q = ∅`), Proximity Minimization, and Priority Weights -/

/-- Weighted sum of squared minimum distances objective
`φ(x) = ∑ q, β q * ‖x - P_{C_q}(x)‖²`. -/
noncomputable def weightedSqDistObj {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ : H) : ℝ :=
  ∑ q : ι, β q * ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2

/-- Definitional unfolding for `weightedSqDistObj`. -/
theorem weightedSqDistObj_def {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) (β : ι → ℝ) (φ : H) :
    weightedSqDistObj Cfam β φ =
      ∑ q : ι, β q * ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 :=
  rfl

/-- Every `weightedSqDistObj Cfam β φ` is non-negative when `0 ≤ β q`. -/
theorem weightedSqDistObj_nonneg {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι] (Cfam : ι → Set H) {β : ι → ℝ} (hβ : ∀ q : ι, 0 ≤ β q) (φ : H) :
    0 ≤ weightedSqDistObj Cfam β φ :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hβ q) (sq_nonneg _)

/-- Quadratic majorization inequality for `weightedSqDistObj`:
`φ(ψ) ≤ φ(x) + 2 * ⟪ψ - x, x - T(x)⟫ + ‖ψ - x‖²`. -/
theorem weightedSqDistObj_le_add_inner_add_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q : ι, (Cfam q).Nonempty)
    (hC_closed : ∀ q : ι, IsClosed (Cfam q)) (hC_conv : ∀ q : ι, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_nn : ∀ q : ι, 0 ≤ β q) (hβ_sum : ∑ q : ι, β q = 1) (φ ψ : H) :
    weightedSqDistObj Cfam β ψ ≤
      weightedSqDistObj Cfam β φ +
        2 * ⟪ψ - φ, φ - parallelProjOp Cfam β φ⟫_ℝ + ‖ψ - φ‖ ^ 2 := by
  have hterm : ∀ q : ι,
      β q * ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 ≤
        β q * ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 +
          2 * ⟪ψ - φ, β q • (φ - Metric.nearestPointProj (Cfam q) φ)⟫_ℝ +
          β q * ‖ψ - φ‖ ^ 2 := by
    intro q
    have hmem_q : Metric.nearestPointProj (Cfam q) φ ∈ Cfam q :=
      Metric.nearestPointProj_mem_of_isClosed_convex (hC_ne q) (hC_closed q) (hC_conv q) φ
    have hdist_le :
        ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ≤ ‖ψ - Metric.nearestPointProj (Cfam q) φ‖ := by
      rw [Metric.norm_sub_nearestPointProj_eq_infDist (hC_ne q) (hC_closed q) (hC_conv q) ψ,
        ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem_q
    have hsq_le :
        ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 ≤
          ‖ψ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
    have hexpand :
        ‖ψ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 =
          ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 +
            2 * ⟪ψ - φ, φ - Metric.nearestPointProj (Cfam q) φ⟫_ℝ + ‖ψ - φ‖ ^ 2 := by
      have hsplit : ψ - Metric.nearestPointProj (Cfam q) φ =
          (ψ - φ) + (φ - Metric.nearestPointProj (Cfam q) φ) := by abel
      rw [hsplit, norm_add_sq_real]
      ring
    rw [inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (hsq_le.trans_eq hexpand) (hβ_nn q)
    linarith
  calc weightedSqDistObj Cfam β ψ
      = ∑ q : ι, β q * ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 := rfl
    _ ≤ ∑ q : ι,
          (β q * ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 +
            2 * ⟪ψ - φ, β q • (φ - Metric.nearestPointProj (Cfam q) φ)⟫_ℝ +
            β q * ‖ψ - φ‖ ^ 2) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ = weightedSqDistObj Cfam β φ +
          2 * ⟪ψ - φ, ∑ q : ι, β q • (φ - Metric.nearestPointProj (Cfam q) φ)⟫_ℝ +
          (∑ q : ι, β q) * ‖ψ - φ‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, inner_sum, weightedSqDistObj_def,
          Finset.sum_mul]
    _ = weightedSqDistObj Cfam β φ +
          2 * ⟪ψ - φ, φ - parallelProjOp Cfam β φ⟫_ℝ + ‖ψ - φ‖ ^ 2 := by
        have hdiff :
            ∑ q : ι, β q • (φ - Metric.nearestPointProj (Cfam q) φ) =
              φ - parallelProjOp Cfam β φ := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum, one_smul,
            parallelProjOp_def]
        rw [hdiff, hβ_sum, one_mul]

/-- Sufficient descent of `weightedSqDistObj` under one step of `parallelProjOp`:
`φ(T(x)) ≤ φ(x) - ‖x - T(x)‖²`. -/
theorem weightedSqDistObj_parallelProjOp_le_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q : ι, (Cfam q).Nonempty)
    (hC_closed : ∀ q : ι, IsClosed (Cfam q)) (hC_conv : ∀ q : ι, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_nn : ∀ q : ι, 0 ≤ β q) (hβ_sum : ∑ q : ι, β q = 1) (φ : H) :
    weightedSqDistObj Cfam β (parallelProjOp Cfam β φ) ≤
      weightedSqDistObj Cfam β φ - ‖φ - parallelProjOp Cfam β φ‖ ^ 2 := by
  have hmaj := weightedSqDistObj_le_add_inner_add_norm_sq hC_ne hC_closed hC_conv hβ_nn hβ_sum
    φ (parallelProjOp Cfam β φ)
  have hneg : parallelProjOp Cfam β φ - φ = -(φ - parallelProjOp Cfam β φ) := by abel
  rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, norm_neg] at hmaj
  linarith

/-- Fixed points of `parallelProjOp Cfam β` coincide with global minimizers of
`weightedSqDistObj Cfam β` on `H`. -/
theorem parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q : ι, (Cfam q).Nonempty)
    (hC_closed : ∀ q : ι, IsClosed (Cfam q)) (hC_conv : ∀ q : ι, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_nn : ∀ q : ι, 0 ≤ β q) (hβ_sum : ∑ q : ι, β q = 1) (z : H) :
    parallelProjOp Cfam β z = z ↔ IsMinOn (weightedSqDistObj Cfam β) Set.univ z := by
  constructor
  · intro hfix ψ _
    have hterm : ∀ q : ι,
        β q * ‖z - Metric.nearestPointProj (Cfam q) z‖ ^ 2 +
            2 * ⟪z - Metric.nearestPointProj (Cfam q) z, ψ - z⟫_ℝ * β q ≤
          β q * ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 := by
      intro q
      have hpψ : Metric.nearestPointProj (Cfam q) ψ ∈ Cfam q :=
        Metric.nearestPointProj_mem_of_isClosed_convex (hC_ne q) (hC_closed q) (hC_conv q) ψ
      have hobt :
          ⟪z - Metric.nearestPointProj (Cfam q) z,
            Metric.nearestPointProj (Cfam q) ψ - Metric.nearestPointProj (Cfam q) z⟫_ℝ ≤ 0 :=
        Metric.inner_sub_nearestPointProj_le_zero (hC_ne q) (hC_closed q) (hC_conv q) z hpψ
      have hdecomp :
          ψ - Metric.nearestPointProj (Cfam q) ψ =
            (z - Metric.nearestPointProj (Cfam q) z) +
              ((ψ - z) -
                (Metric.nearestPointProj (Cfam q) ψ - Metric.nearestPointProj (Cfam q) z)) := by
        abel
      have hsq :
          ‖z - Metric.nearestPointProj (Cfam q) z‖ ^ 2 +
              2 * ⟪z - Metric.nearestPointProj (Cfam q) z, ψ - z⟫_ℝ ≤
            ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 := by
        rw [hdecomp, norm_add_sq_real]
        have hinner :
            ⟪z - Metric.nearestPointProj (Cfam q) z,
              (ψ - z) -
                (Metric.nearestPointProj (Cfam q) ψ - Metric.nearestPointProj (Cfam q) z)⟫_ℝ =
              ⟪z - Metric.nearestPointProj (Cfam q) z, ψ - z⟫_ℝ -
                ⟪z - Metric.nearestPointProj (Cfam q) z,
                  Metric.nearestPointProj (Cfam q) ψ - Metric.nearestPointProj (Cfam q) z⟫_ℝ :=
          inner_sub_right _ _ _
        rw [hinner]
        linarith [sq_nonneg
          ‖(ψ - z) - (Metric.nearestPointProj (Cfam q) ψ - Metric.nearestPointProj (Cfam q) z)‖]
      have hmul := mul_le_mul_of_nonneg_left hsq (hβ_nn q)
      linarith
    have hsum_le := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hterm q
    rw [Finset.sum_add_distrib] at hsum_le
    have hcross :
        ∑ q : ι, 2 * ⟪z - Metric.nearestPointProj (Cfam q) z, ψ - z⟫_ℝ * β q =
          2 * ⟪z - parallelProjOp Cfam β z, ψ - z⟫_ℝ := by
      have hvec :
          ∑ q : ι, β q • (z - Metric.nearestPointProj (Cfam q) z) =
            z - parallelProjOp Cfam β z := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum, one_smul,
          parallelProjOp_def]
      calc ∑ q : ι, 2 * ⟪z - Metric.nearestPointProj (Cfam q) z, ψ - z⟫_ℝ * β q
          = 2 * ∑ q : ι, ⟪β q • (z - Metric.nearestPointProj (Cfam q) z), ψ - z⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [inner_smul_left, RCLike.conj_to_real]
              ring
        _ = 2 * ⟪∑ q : ι, β q • (z - Metric.nearestPointProj (Cfam q) z), ψ - z⟫_ℝ := by
              rw [sum_inner]
        _ = 2 * ⟪z - parallelProjOp Cfam β z, ψ - z⟫_ℝ := by rw [hvec]
    rw [hcross, hfix, sub_self, inner_zero_left, mul_zero, add_zero] at hsum_le
    exact hsum_le
  · intro hmin
    have hle_min :
        weightedSqDistObj Cfam β z ≤ weightedSqDistObj Cfam β (parallelProjOp Cfam β z) :=
      hmin (mem_univ _)
    have hdesc := weightedSqDistObj_parallelProjOp_le_sub hC_ne hC_closed hC_conv hβ_nn hβ_sum z
    have hsq_zero : ‖z - parallelProjOp Cfam β z‖ ^ 2 ≤ 0 := by linarith
    have hnorm_zero : ‖z - parallelProjOp Cfam β z‖ = 0 :=
      le_antisymm (nonneg_le_nonneg_of_sq_le_sq (le_rfl) (by simpa [sq] using hsq_zero))
        (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- `parallelProjOp Cfam β` is `1`-Lipschitz (nonexpansive) on `H`. -/
theorem lipschitzWith_one_parallelProjOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q : ι, (Cfam q).Nonempty)
    (hC_closed : ∀ q : ι, IsClosed (Cfam q)) (hC_conv : ∀ q : ι, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_nn : ∀ q : ι, 0 ≤ β q) (hβ_sum : ∑ q : ι, β q = 1) :
    LipschitzWith 1 (parallelProjOp Cfam β) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, parallelProjOp_def, ← Finset.sum_sub_distrib,
    ← smul_sub]
  calc ‖∑ q : ι, β q •
          (Metric.nearestPointProj (Cfam q) x - Metric.nearestPointProj (Cfam q) y)‖
      ≤ ∑ q : ι,
          ‖β q • (Metric.nearestPointProj (Cfam q) x - Metric.nearestPointProj (Cfam q) y)‖ :=
        norm_sum_le _ _
    _ = ∑ q : ι,
          β q * ‖Metric.nearestPointProj (Cfam q) x - Metric.nearestPointProj (Cfam q) y‖ := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hβ_nn q)]
    _ ≤ ∑ q : ι, β q * ‖x - y‖ := by
        refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (hβ_nn q)
        exact Metric.norm_nearestPointProj_sub_le (hC_ne q) (hC_closed q) (hC_conv q) x y
    _ = ‖x - y‖ := by
        rw [← Finset.sum_mul, hβ_sum, one_mul]

/-- **Parallel Projection Algorithm convergence (possibly empty intersection)**:
in any finite-dimensional real Hilbert space `H`, for any nonempty finite family `Cfam : ι → Set H`
of nonempty closed convex sets and weights `β q > 0` with `∑ q, β q = 1`, if
`weightedSqDistObj Cfam β` attains its global minimum (which holds even when `⋂ q, Cfam q = ∅`),
then for every starting point `φ₀ : H`, the parallel projection sequence `parallelProjSeq Cfam β φ₀`
converges in norm to a global minimizer `φStar` of `weightedSqDistObj Cfam β`. -/
theorem tendsto_parallelProjSeq_isMinOn_weightedSqDistObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q : ι, (Cfam q).Nonempty)
    (hC_closed : ∀ q : ι, IsClosed (Cfam q)) (hC_conv : ∀ q : ι, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_pos : ∀ q : ι, 0 < β q) (hβ_sum : ∑ q : ι, β q = 1)
    (hMinExists : ∃ z : H, IsMinOn (weightedSqDistObj Cfam β) Set.univ z) (φ₀ : H) :
    ∃ φStar : H, IsMinOn (weightedSqDistObj Cfam β) Set.univ φStar ∧
      Filter.Tendsto (parallelProjSeq Cfam β φ₀) Filter.atTop (nhds φStar) := by
  have hβ_nn : ∀ q : ι, 0 ≤ β q := fun q ↦ (hβ_pos q).le
  have hlip : LipschitzWith 1 (parallelProjOp Cfam β) :=
    lipschitzWith_one_parallelProjOp hC_ne hC_closed hC_conv hβ_nn hβ_sum
  have hfejer : ∀ z : H, IsMinOn (weightedSqDistObj Cfam β) Set.univ z →
      ∀ n : ℕ, ‖parallelProjSeq Cfam β φ₀ (n + 1) - z‖ ≤ ‖parallelProjSeq Cfam β φ₀ n - z‖ := by
    intro z hz n
    have hfix : parallelProjOp Cfam β z = z :=
      (parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj hC_ne hC_closed hC_conv hβ_nn hβ_sum
        z).mpr hz
    rw [parallelProjSeq_succ]
    conv_lhs => rw [← hfix]
    have hd := hlip.dist_le_mul (parallelProjSeq Cfam β φ₀ n) z
    simpa [dist_eq_norm] using hd
  have hfejer_le : ∀ z : H, IsMinOn (weightedSqDistObj Cfam β) Set.univ z →
      ∀ n : ℕ, ‖parallelProjSeq Cfam β φ₀ n - z‖ ≤ ‖φ₀ - z‖ := by
    intro z hz n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hfejer z hz n).trans ih
  obtain ⟨z₀, hz₀⟩ := hMinExists
  have hmem_ball : ∀ n : ℕ, parallelProjSeq Cfam β φ₀ n ∈ Metric.closedBall z₀ ‖φ₀ - z₀‖ := by
    intro n
    simp only [Metric.mem_closedBall, dist_eq_norm]
    exact hfejer_le z₀ hz₀ n
  obtain ⟨φStar, _, idx, hidx_mono, hsub⟩ :=
    (isCompact_closedBall z₀ ‖φ₀ - z₀‖).tendsto_subseq hmem_ball
  have hstep_sum :
      Summable fun n : ℕ ↦
        ‖parallelProjSeq Cfam β φ₀ n - parallelProjSeq Cfam β φ₀ (n + 1)‖ ^ 2 := by
    refine summable_of_sum_range_le (c := weightedSqDistObj Cfam β φ₀)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact weightedSqDistObj_nonneg Cfam hβ_nn φ₀
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hdesc_N := weightedSqDistObj_parallelProjOp_le_sub hC_ne hC_closed hC_conv hβ_nn hβ_sum
        (parallelProjSeq Cfam β φ₀ N)
      have htel :
          ∑ k ∈ Finset.range N,
              ‖parallelProjSeq Cfam β φ₀ k - parallelProjSeq Cfam β φ₀ (k + 1)‖ ^ 2 +
            weightedSqDistObj Cfam β (parallelProjSeq Cfam β φ₀ N) ≤
              weightedSqDistObj Cfam β φ₀ := by
        clear ih hdesc_N
        induction N with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ]
          have hdesc_M := weightedSqDistObj_parallelProjOp_le_sub hC_ne hC_closed hC_conv
            hβ_nn hβ_sum (parallelProjSeq Cfam β φ₀ M)
          rw [← parallelProjSeq_succ] at hdesc_M
          linarith
      rw [← parallelProjSeq_succ] at hdesc_N
      linarith [weightedSqDistObj_nonneg Cfam hβ_nn (parallelProjSeq Cfam β φ₀ (N + 1))]
  have hstep_zero :
      Tendsto (fun n : ℕ ↦ ‖parallelProjSeq Cfam β φ₀ n - parallelProjSeq Cfam β φ₀ (n + 1)‖)
        atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hstep_sum.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hsub_succ : Tendsto (fun k : ℕ ↦ parallelProjSeq Cfam β φ₀ (idx k + 1)) atTop (𝓝 φStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hsub ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero] using (hstep_zero.comp hidx_mono.tendsto_atTop).add hsub)
    have htri :
        ‖parallelProjSeq Cfam β φ₀ (idx k + 1) - φStar‖ ≤
          ‖parallelProjSeq Cfam β φ₀ (idx k) - parallelProjSeq Cfam β φ₀ (idx k + 1)‖ +
            ‖parallelProjSeq Cfam β φ₀ (idx k) - φStar‖ := by
      have hsub_eq :
          parallelProjSeq Cfam β φ₀ (idx k + 1) - φStar =
            -(parallelProjSeq Cfam β φ₀ (idx k) - parallelProjSeq Cfam β φ₀ (idx k + 1)) +
              (parallelProjSeq Cfam β φ₀ (idx k) - φStar) := by abel
      rw [hsub_eq]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    exact htri
  have hfix_star : parallelProjOp Cfam β φStar = φStar := by
    have h1 : Tendsto (fun k : ℕ ↦ parallelProjOp Cfam β (parallelProjSeq Cfam β φ₀ (idx k)))
        atTop (𝓝 (parallelProjOp Cfam β φStar)) :=
      (hlip.continuous.tendsto φStar).comp hsub
    have h2 : Tendsto (fun k : ℕ ↦ parallelProjOp Cfam β (parallelProjSeq Cfam β φ₀ (idx k)))
        atTop (𝓝 φStar) := by
      simpa only [← parallelProjSeq_succ] using hsub_succ
    exact tendsto_nhds_unique h1 h2
  have hstar_min : IsMinOn (weightedSqDistObj Cfam β) Set.univ φStar :=
    (parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj hC_ne hC_closed hC_conv hβ_nn hβ_sum
      φStar).mp hfix_star
  refine ⟨φStar, hstar_min, ?_⟩
  have hantitone : Antitone fun n : ℕ ↦ ‖parallelProjSeq Cfam β φ₀ n - φStar‖ :=
    antitone_nat_of_succ_le (hfejer φStar hstar_min)
  have hsub_norm :
      Tendsto (fun k : ℕ ↦ ‖parallelProjSeq Cfam β φ₀ (idx k) - φStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsub_norm) ε hε
  refine ⟨idx K, fun n hn ↦ ?_⟩
  have hle1 : ‖parallelProjSeq Cfam β φ₀ n - φStar‖ ≤
      ‖parallelProjSeq Cfam β φ₀ (idx K) - φStar‖ := hantitone hn
  have hlt2 : ‖parallelProjSeq Cfam β φ₀ (idx K) - φStar‖ < ε := by
    have hK0 := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK0
  rw [dist_eq_norm]
  exact hle1.trans_lt hlt2

/-- Priority-weight monotonicity (Remark 1): if `φStar` minimizes `weightedSqDistObj Cfam β`
and `β qHi > β qLo`, then for any competing point `ψ` having the same unweighted sum of squared
distances across all sets and matching residuals outside `{qHi, qLo}`, `φStar` incurs strictly
no larger squared distance to the higher-priority set `Cfam qHi` than `ψ`. -/
theorem weighted_priority_tradeoff_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} {β : ι → ℝ} {qHi qLo : ι} (hq : qHi ≠ qLo)
    (hβ_gt : β qLo < β qHi) {φStar ψ : H}
    (hmin : IsMinOn (weightedSqDistObj Cfam β) Set.univ φStar)
    (hsum_eq :
      ‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 +
          ‖φStar - Metric.nearestPointProj (Cfam qLo) φStar‖ ^ 2 =
        ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2 +
          ‖ψ - Metric.nearestPointProj (Cfam qLo) ψ‖ ^ 2)
    (hrest : ∀ q : ι, q ≠ qHi → q ≠ qLo →
      ‖φStar - Metric.nearestPointProj (Cfam q) φStar‖ ^ 2 =
        ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2) :
    ‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 ≤
      ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2 := by
  classical
  have hle : weightedSqDistObj Cfam β φStar ≤ weightedSqDistObj Cfam β ψ := hmin (mem_univ ψ)
  simp only [weightedSqDistObj_def] at hle
  have hsplit : ∀ x : H,
      ∑ q : ι, β q * ‖x - Metric.nearestPointProj (Cfam q) x‖ ^ 2 =
        β qHi * ‖x - Metric.nearestPointProj (Cfam qHi) x‖ ^ 2 +
          β qLo * ‖x - Metric.nearestPointProj (Cfam qLo) x‖ ^ 2 +
          ∑ q ∈ (Finset.univ.erase qHi).erase qLo,
            β q * ‖x - Metric.nearestPointProj (Cfam q) x‖ ^ 2 := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ qHi),
      ← Finset.add_sum_erase (Finset.univ.erase qHi) _
        (Finset.mem_erase.mpr ⟨hq.symm, Finset.mem_univ qLo⟩)]
    ring
  rw [hsplit φStar, hsplit ψ] at hle
  have hrest_sum :
      ∑ q ∈ (Finset.univ.erase qHi).erase qLo,
        β q * ‖φStar - Metric.nearestPointProj (Cfam q) φStar‖ ^ 2 =
      ∑ q ∈ (Finset.univ.erase qHi).erase qLo,
        β q * ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun q hq_mem ↦ ?_
    have hq₁ : q ≠ qLo := (Finset.mem_erase.mp hq_mem).1
    have hq₂ : q ≠ qHi := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
    rw [hrest q hq₂ hq₁]
  have hprod :
      (β qHi - β qLo) *
        (‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 -
          ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2) ≤ 0 := by
    calc (β qHi - β qLo) *
          (‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 -
            ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2)
        = (β qHi * ‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 +
            β qLo * ‖φStar - Metric.nearestPointProj (Cfam qLo) φStar‖ ^ 2) -
          (β qHi * ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2 +
            β qLo * ‖ψ - Metric.nearestPointProj (Cfam qLo) ψ‖ ^ 2) +
          β qLo *
            ((‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2 +
                ‖ψ - Metric.nearestPointProj (Cfam qLo) ψ‖ ^ 2) -
              (‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 +
                ‖φStar - Metric.nearestPointProj (Cfam qLo) φStar‖ ^ 2)) := by ring
      _ = (β qHi * ‖φStar - Metric.nearestPointProj (Cfam qHi) φStar‖ ^ 2 +
            β qLo * ‖φStar - Metric.nearestPointProj (Cfam qLo) φStar‖ ^ 2) -
          (β qHi * ‖ψ - Metric.nearestPointProj (Cfam qHi) ψ‖ ^ 2 +
            β qLo * ‖ψ - Metric.nearestPointProj (Cfam qLo) ψ‖ ^ 2) := by
          rw [hsum_eq, sub_self, mul_zero, add_zero]
      _ ≤ 0 := by linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hβ_gt))

/-- Single-constraint comparative statics for priority weights (Remark 1): increasing the relative
weight of constraint `qHi` (`β₂ q = c * β₁ q` for `q ≠ qHi` with `c > 0`, and
`c * β₁ qHi < β₂ qHi`) produces a global minimizer `φ₂` of `weightedSqDistObj Cfam β₂` whose
squared projection distance `‖φ₂ - P_{C_{qHi}}(φ₂)‖²` is no larger than that of any global
minimizer `φ₁` under `β₁`. -/
theorem weighted_priority_monotone_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι] {Cfam : ι → Set H} {β₁ β₂ : ι → ℝ} {qHi : ι} {c : ℝ}
    (hc : 0 < c) (hβ_eq : ∀ q : ι, q ≠ qHi → β₂ q = c * β₁ q)
    (hβ_gt : c * β₁ qHi < β₂ qHi) {φ₁ φ₂ : H}
    (hmin₁ : IsMinOn (weightedSqDistObj Cfam β₁) Set.univ φ₁)
    (hmin₂ : IsMinOn (weightedSqDistObj Cfam β₂) Set.univ φ₂) :
    ‖φ₂ - Metric.nearestPointProj (Cfam qHi) φ₂‖ ^ 2 ≤
      ‖φ₁ - Metric.nearestPointProj (Cfam qHi) φ₁‖ ^ 2 := by
  classical
  let d : H → ι → ℝ := fun x q ↦ ‖x - Metric.nearestPointProj (Cfam q) x‖ ^ 2
  have hdiff : ∀ x : H,
      weightedSqDistObj Cfam β₂ x - c * weightedSqDistObj Cfam β₁ x =
        (β₂ qHi - c * β₁ qHi) * d x qHi := by
    intro x
    simp only [weightedSqDistObj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ q : ι,
        β₂ q * d x q - c * (β₁ q * d x q) =
          if q = qHi then (β₂ qHi - c * β₁ qHi) * d x qHi else 0 := by
      intro q
      split_ifs with hq
      · subst hq
        ring
      · rw [hβ_eq q hq]
        ring
    calc ∑ q : ι, (β₂ q * d x q - c * (β₁ q * d x q))
        = ∑ q : ι, (if q = qHi then (β₂ qHi - c * β₁ qHi) * d x qHi else 0) :=
          Finset.sum_congr rfl fun q _ ↦ hterm q
      _ = (β₂ qHi - c * β₁ qHi) * d x qHi := by
          simp [Finset.sum_ite_eq']
  have h1 : c * weightedSqDistObj Cfam β₁ φ₁ ≤ c * weightedSqDistObj Cfam β₁ φ₂ :=
    mul_le_mul_of_nonneg_left (hmin₁ (mem_univ φ₂)) hc.le
  have h2 : weightedSqDistObj Cfam β₂ φ₂ ≤ weightedSqDistObj Cfam β₂ φ₁ :=
    hmin₂ (mem_univ φ₁)
  have hle_diff :
      weightedSqDistObj Cfam β₂ φ₂ - c * weightedSqDistObj Cfam β₁ φ₂ ≤
        weightedSqDistObj Cfam β₂ φ₁ - c * weightedSqDistObj Cfam β₁ φ₁ := by
    linarith
  rw [hdiff φ₂, hdiff φ₁] at hle_diff
  exact le_of_mul_le_mul_left hle_diff (sub_pos.mpr hβ_gt)

/-- Pairwise comparative statics for priority weights (Remark 1): increasing the relative weights
of two distinct constraints `q₁ ≠ q₂` by a common positive shift `δ > 0` after positive rescaling
(`β₂ q = c * β₁ q` for `q ∉ {q₁, q₂}` and `β₂ qᵢ = c * β₁ qᵢ + δ` for `i = 1, 2`, with `c > 0`)
produces a global minimizer `φ₂` of `weightedSqDistObj Cfam β₂` whose joint squared projection
distance `‖φ₂ - P_{C_{q₁}}(φ₂)‖² + ‖φ₂ - P_{C_{q₂}}(φ₂)‖²` is no larger than that of any global
minimizer `φ₁` under `β₁`. -/
theorem weighted_pair_priority_monotone_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} [Fintype ι] {Cfam : ι → Set H} {β₁ β₂ : ι → ℝ} {q₁ q₂ : ι}
    (hq : q₁ ≠ q₂) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hβ_eq : ∀ q : ι, q ≠ q₁ → q ≠ q₂ → β₂ q = c * β₁ q)
    (hβ₁ : β₂ q₁ = c * β₁ q₁ + δ) (hβ₂ : β₂ q₂ = c * β₁ q₂ + δ) {φ₁ φ₂ : H}
    (hmin₁ : IsMinOn (weightedSqDistObj Cfam β₁) Set.univ φ₁)
    (hmin₂ : IsMinOn (weightedSqDistObj Cfam β₂) Set.univ φ₂) :
    ‖φ₂ - Metric.nearestPointProj (Cfam q₁) φ₂‖ ^ 2 +
        ‖φ₂ - Metric.nearestPointProj (Cfam q₂) φ₂‖ ^ 2 ≤
      ‖φ₁ - Metric.nearestPointProj (Cfam q₁) φ₁‖ ^ 2 +
        ‖φ₁ - Metric.nearestPointProj (Cfam q₂) φ₁‖ ^ 2 := by
  classical
  let d : H → ι → ℝ := fun x q ↦ ‖x - Metric.nearestPointProj (Cfam q) x‖ ^ 2
  have hdiff : ∀ x : H,
      weightedSqDistObj Cfam β₂ x - c * weightedSqDistObj Cfam β₁ x =
        δ * (d x q₁ + d x q₂) := by
    intro x
    simp only [weightedSqDistObj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ q : ι,
        β₂ q * d x q - c * (β₁ q * d x q) =
          (if q = q₁ then δ * d x q₁ else 0) + (if q = q₂ then δ * d x q₂ else 0) := by
      intro q
      by_cases hq₁ : q = q₁
      · subst hq₁
        simp only [↓reduceIte, hq]
        rw [hβ₁]
        ring
      · by_cases hq₂ : q = q₂
        · subst hq₂
          simp only [hq₁, ↓reduceIte]
          rw [hβ₂]
          ring
        · simp only [hq₁, ↓reduceIte, hq₂, add_zero]
          rw [hβ_eq q hq₁ hq₂]
          ring
    calc ∑ q : ι, (β₂ q * d x q - c * (β₁ q * d x q))
        = ∑ q : ι, ((if q = q₁ then δ * d x q₁ else 0) +
            (if q = q₂ then δ * d x q₂ else 0)) :=
          Finset.sum_congr rfl fun q _ ↦ hterm q
      _ = (∑ q : ι, if q = q₁ then δ * d x q₁ else 0) +
            (∑ q : ι, if q = q₂ then δ * d x q₂ else 0) :=
          Finset.sum_add_distrib
      _ = δ * d x q₁ + δ * d x q₂ := by
          simp [Finset.sum_ite_eq']
      _ = δ * (d x q₁ + d x q₂) := by ring
  have h1 : c * weightedSqDistObj Cfam β₁ φ₁ ≤ c * weightedSqDistObj Cfam β₁ φ₂ :=
    mul_le_mul_of_nonneg_left (hmin₁ (mem_univ φ₂)) hc.le
  have h2 : weightedSqDistObj Cfam β₂ φ₂ ≤ weightedSqDistObj Cfam β₂ φ₁ :=
    hmin₂ (mem_univ φ₁)
  have hle_diff :
      weightedSqDistObj Cfam β₂ φ₂ - c * weightedSqDistObj Cfam β₁ φ₂ ≤
        weightedSqDistObj Cfam β₂ φ₁ - c * weightedSqDistObj Cfam β₁ φ₁ := by
    linarith
  rw [hdiff φ₂, hdiff φ₁] at hle_diff
  exact le_of_mul_le_mul_left hle_diff hδ

end Papers.arxiv_2103_11456
