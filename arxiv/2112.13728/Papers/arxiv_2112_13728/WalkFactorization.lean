module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.Defs
public import PaperLib.Probability.StochasticWishart.WalkClassification
public import PaperLib.Probability.StochasticWishart.WalkCount
public import PaperLib.Probability.StochasticWishart.WalkMomentBounds

import Mathlib.Probability.Independence.Integration

/-!
# Walk Expansion and Edge-Sharing Component Factorization

This module implements the bipartite walk expansion of centered Wishart trace linear combinations
and the factorization of expectations over edge-sharing components in arXiv:2112.13728v1
(Section 2).

## Main declarations

- `Papers.arxiv_2112_13728.embedWalk`: embeds `BipartiteClosedWalk (Fin m) (Fin n) p` into
  `BipartiteClosedWalk ℕ ℕ p` along row/column index embeddings `(ρ, γ)`.
- `Papers.arxiv_2112_13728.walkMonomial`,
  `Papers.arxiv_2112_13728.centeredWalkMonomial`: signed bipartite walk product and its
  centered counterpart `Z_w(t)`.
- `Papers.arxiv_2112_13728.inner_recenteredWishartTraceVector_eq_sum`: full multilinear walk
  expansion of `⟪\widetilde{X}_L, t⟫`.
- `Papers.arxiv_2112_13728.componentSet`: partition of `Fin N` into edge-sharing components.
- `Papers.arxiv_2112_13728.integral_prod_centeredWalkMonomial_eq_prod_componentSet`:
  factorization of `𝔼[∏_{s=1}^N Z_{w_s}]` over edge-sharing components.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, walk expansion
  `X_i^{(p)}(t) = ∑_{w ∈ S_p} Z_w(t)` and component factorization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Walk Embedding and Trace Expansion -/

section WalkExpansion

/-- Embed a closed bipartite walk on `Fin m × Fin n` into `ℕ × ℕ` via `(ρ, γ)`. -/
@[expose] def embedWalk {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk (Fin m) (Fin n) p) : BipartiteClosedWalk ℕ ℕ p where
  row t := ρ (w.row t)
  col t := γ (w.col t)

@[simp]
theorem embedWalk_row {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk (Fin m) (Fin n) p) (t : Fin p) :
    (embedWalk ρ γ w).row t = ρ (w.row t) := rfl

@[simp]
theorem embedWalk_col {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk (Fin m) (Fin n) p) (t : Fin p) :
    (embedWalk ρ γ w).col t = γ (w.col t) := rfl

@[simp]
theorem embedWalk_edgeAt {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk (Fin m) (Fin n) p) (k : Fin (2 * p)) :
    (embedWalk ρ γ w).edgeAt k = (ρ (w.edgeAt k).1, γ (w.edgeAt k).2) := by
  by_cases hpar : k.1 % 2 = 0 <;>
    simp [BipartiteClosedWalk.edgeAt_def, BipartiteClosedWalk.evenEdge_apply,
      BipartiteClosedWalk.oddEdge_apply, hpar]

theorem embedWalk_injective {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) :
    Function.Injective (embedWalk (p := p) ρ γ) := by
  intro w₁ w₂ h
  ext t
  · exact congrArg Fin.val (ρ.injective (congrFun (congrArg BipartiteClosedWalk.row h) t))
  · exact congrArg Fin.val (γ.injective (congrFun (congrArg BipartiteClosedWalk.col h) t))

theorem mem_walksOn_rowPool_colPool_iff {m n p : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (w : BipartiteClosedWalk ℕ ℕ p) :
    w ∈ walksOn (rowPool ρ) (colPool γ) p ↔ ∃ w₀, embedWalk ρ γ w₀ = w := by
  rw [mem_walksOn]
  constructor
  · rintro ⟨hrow, hcol⟩
    choose a ha using fun t : Fin p ↦
      (mem_rowPool ρ (w.row t)).mp (hrow ((BipartiteClosedWalk.mem_rowFinset w _).mpr ⟨t, rfl⟩))
    choose b hb using fun t : Fin p ↦
      (mem_colPool γ (w.col t)).mp (hcol ((BipartiteClosedWalk.mem_colFinset w _).mpr ⟨t, rfl⟩))
    refine ⟨⟨a, b⟩, ?_⟩
    ext t
    · exact ha t
    · exact hb t
  · rintro ⟨w₀, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (BipartiteClosedWalk.mem_rowFinset _ x).mp hx with ⟨t, rfl⟩
      exact (mem_rowPool ρ _).mpr ⟨w₀.row t, rfl⟩
    · intro y hy
      rcases (BipartiteClosedWalk.mem_colFinset _ y).mp hy with ⟨t, rfl⟩
      exact (mem_colPool γ _).mpr ⟨w₀.col t, rfl⟩

/-- Uncentered walk product `Re(∏_{k=1}^{2p} walkStep_k(A_{e_k}))` for a walk on `ℕ × ℕ`. -/
@[expose] noncomputable def walkMonomial {Ω 𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (A : ℕ → ℕ → Ω → 𝔽) {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) : ℝ :=
  dysonRe (List.ofFn fun k : Fin (2 * p) ↦
    walkStep (decide (k.1 % 2 = 0)) (A (w.edgeAt k).1 (w.edgeAt k).2 ω)).prod

theorem walkMonomial_def {Ω 𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (A : ℕ → ℕ → Ω → 𝔽) {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) :
    walkMonomial A w ω =
      dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (decide (k.1 % 2 = 0)) (A (w.edgeAt k).1 (w.edgeAt k).2 ω)).prod := rfl

/-- Centered walk random variable `Z_w(t) = walkMonomial - 𝔼[walkMonomial]`. -/
@[expose] noncomputable def centeredWalkMonomial {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) (A : ℕ → ℕ → Ω → 𝔽) {p : ℕ}
    (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) : ℝ :=
  walkMonomial A w ω - ∫ ω', walkMonomial A w ω' ∂P

theorem centeredWalkMonomial_def {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) (A : ℕ → ℕ → Ω → 𝔽) {p : ℕ}
    (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) :
    centeredWalkMonomial P A w ω = walkMonomial A w ω - ∫ ω', walkMonomial A w ω' ∂P := rfl

theorem measurable_walkMonomial {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {A : ℕ → ℕ → Ω → 𝔽} (hA : ∀ a b, Measurable (A a b))
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) :
    Measurable (walkMonomial A w) :=
  continuous_dysonRe.measurable.comp
    (measurable_list_ofFn_prod_dyson fun _ ↦ measurable_walkStep _ (hA _ _))

theorem measurable_centeredWalkMonomial {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] (P : Measure Ω)
    {A : ℕ → ℕ → Ω → 𝔽} (hA : ∀ a b, Measurable (A a b))
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) :
    Measurable (centeredWalkMonomial P A w) :=
  (measurable_walkMonomial hA w).sub measurable_const

theorem abs_walkMonomial_le {Ω 𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    {A : ℕ → ℕ → Ω → 𝔽} {B : ℝ} (hA : ∀ a b ω, ‖A a b ω‖ ≤ B)
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) :
    |walkMonomial A w ω| ≤ B ^ (2 * p) := by
  refine (abs_dysonRe_list_prod_le _).trans ?_
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
  calc
    ∏ k : Fin (2 * p), ‖A (w.edgeAt k).1 (w.edgeAt k).2 ω‖
        ≤ ∏ _k : Fin (2 * p), B :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hA _ _ ω
    _ = B ^ (2 * p) := by simp

theorem abs_centeredWalkMonomial_le {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {A : ℕ → ℕ → Ω → 𝔽} (hAm : ∀ a b, Measurable (A a b))
    {B : ℝ} (hA : ∀ a b ω, ‖A a b ω‖ ≤ B)
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) :
    |centeredWalkMonomial P A w ω| ≤ 2 * B ^ (2 * p) := by
  have hint : Integrable (walkMonomial A w) P :=
    Integrable.of_bound (measurable_walkMonomial hAm w).aestronglyMeasurable (B ^ (2 * p))
      (Filter.Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]; exact abs_walkMonomial_le hA w ω')
  have hint_bd : |∫ ω', walkMonomial A w ω' ∂P| ≤ B ^ (2 * p) := by
    calc
      |∫ ω', walkMonomial A w ω' ∂P| ≤ ∫ ω', |walkMonomial A w ω'| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ω' : Ω, B ^ (2 * p) ∂P :=
            integral_mono hint.abs (integrable_const _) (abs_walkMonomial_le hA w)
      _ = B ^ (2 * p) := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  calc
    |centeredWalkMonomial P A w ω|
        = |walkMonomial A w ω - ∫ ω', walkMonomial A w ω' ∂P| := rfl
    _ ≤ |walkMonomial A w ω| + |∫ ω', walkMonomial A w ω' ∂P| := abs_sub _ _
    _ ≤ B ^ (2 * p) + B ^ (2 * p) := add_le_add (abs_walkMonomial_le hA w ω) hint_bd
    _ = 2 * B ^ (2 * p) := by ring

theorem integral_centeredWalkMonomial_eq_zero {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {A : ℕ → ℕ → Ω → 𝔽} (hAm : ∀ a b, Measurable (A a b))
    {B : ℝ} (hA : ∀ a b ω, ‖A a b ω‖ ≤ B)
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) :
    ∫ ω, centeredWalkMonomial P A w ω ∂P = 0 := by
  have hint : Integrable (walkMonomial A w) P :=
    Integrable.of_bound (measurable_walkMonomial hAm w).aestronglyMeasurable (B ^ (2 * p))
      (Filter.Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]; exact abs_walkMonomial_le hA w ω')
  simp_rw [centeredWalkMonomial]
  rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
    one_mul, sub_self]

theorem wishartTraceStat_submatrixArray_eq_walksOn_sum {m n : ℕ} {Ω 𝔽 : Type*}
    [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → Ω → 𝔽) (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (L : ℝ) {p : ℕ} (hp : 0 < p) (ω : Ω) :
    wishartTraceStat L (submatrixArray A ρ γ ω) p =
      L⁻¹ ^ p * ∑ w ∈ walksOn (rowPool ρ) (colPool γ) p, walkMonomial A w ω := by
  have h_eq : ∑ w₀ : BipartiteClosedWalk (Fin m) (Fin n) p,
      walkMonomial A (embedWalk ρ γ w₀) ω =
      ∑ w ∈ walksOn (rowPool ρ) (colPool γ) p, walkMonomial A w ω := by
    refine Finset.sum_nbij (embedWalk ρ γ)
      (fun w _ ↦ ?_)
      (fun _ _ _ _ h ↦ embedWalk_injective ρ γ h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · exact (mem_walksOn_rowPool_colPool_iff ρ γ _).mpr ⟨w, rfl⟩
    · rcases (mem_walksOn_rowPool_colPool_iff ρ γ w).mp hw with ⟨w₀, rfl⟩
      exact ⟨w₀, Finset.mem_univ _, rfl⟩
  rw [wishartTraceStat_submatrixArray_eq_walk_sum A ρ γ L hp ω, ← h_eq]
  simp [walkMonomial]

theorem centeredWishartTraceStat_submatrixArray_eq_walksOn_sum {m n : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {A : ℕ → ℕ → Ω → 𝔽} (hAm : ∀ a b, Measurable (A a b))
    {B : ℝ} (hA : ∀ a b ω, ‖A a b ω‖ ≤ B)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (L : ℝ) {p : ℕ} (hp : 0 < p) (ω : Ω) :
    centeredWishartTraceStat P L (submatrixArray A ρ γ) p ω =
      L⁻¹ ^ p * ∑ w ∈ walksOn (rowPool ρ) (colPool γ) p, centeredWalkMonomial P A w ω := by
  have hint (w : BipartiteClosedWalk ℕ ℕ p) : Integrable (walkMonomial A w) P :=
    Integrable.of_bound (measurable_walkMonomial hAm w).aestronglyMeasurable (B ^ (2 * p))
      (Filter.Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]; exact abs_walkMonomial_le hA w ω')
  rw [centeredWishartTraceStat_def]
  simp_rw [wishartTraceStat_submatrixArray_eq_walksOn_sum A ρ γ L hp,
    integral_const_mul, integral_finsetSum _ fun w _ ↦ hint w,
    centeredWalkMonomial, Finset.sum_sub_distrib, mul_sub]

/-- Full bipartite walk expansion of `⟪\widetilde{X}_L, t⟫`. -/
theorem inner_recenteredWishartTraceVector_eq_sum {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    {p : Fin k → ℕ} (hp : ∀ i, 0 < p i) {L : ℕ} (hL : 1 ≤ L)
    (t : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    inner ℝ (recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω) t =
      ∑ i : Fin k, t i * (L : ℝ)⁻¹ ^ (p i) *
        ∑ w ∈ walksOn (rowPool (ρ i L)) (colPool (γ i L)) (p i),
          centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w ω := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [recenteredWishartTraceVector_def, inner_wishartTraceVector]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbd := (hZ_mom i).isBoundedDysonArray_recenteredTruncArray hL1 (truncTau_pos (hZ_mom i).1).le
  rw [centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hbd.2.1 hbd.2.2
    (ρ i L) (γ i L) (L : ℝ) (hp i) ω]
  ring

end WalkExpansion

/-! ### Joint Independence under Truncation and Component Factorization -/

section ComponentFactorization

/-- Joint entrywise independence is preserved by entrywise truncation and recentering. -/
theorem IsJointDysonEntryArray.recenteredTruncArray {ι Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ι → ℕ → ℕ → Ω → 𝔽} (hZ : IsJointDysonEntryArray Z P) (L τ : ℝ) :
    IsJointDysonEntryArray (fun i ↦ recenteredTruncArray (Z i) P L τ) P := by
  rcases hZ with ⟨hP, hm, hind⟩
  refine ⟨hP, fun i ↦ measurable_recenteredTruncArray (hm i) P L τ, ?_⟩
  let φ : (ℕ × ℕ) → (ι → 𝔽) → (ι → 𝔽) := fun e f i ↦
    (if ‖f i‖ ≤ L ^ τ then f i else 0) - truncShift (Z i) P L τ e.1 e.2
  have hφ : ∀ e, Measurable (φ e) := fun e ↦ by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    let _ := secondCountableTopology_dyson 𝔽
    have htr : Measurable fun f : ι → 𝔽 ↦ if ‖f i‖ ≤ L ^ τ then f i else 0 :=
      (measurable_pi_apply i).ite
        ((continuous_norm.measurable.comp (measurable_pi_apply i)) measurableSet_Iic)
        measurable_const
    exact htr.sub measurable_const
  have hcomp := hind.comp φ hφ
  convert hcomp using 2
  ext e ω
  simp [φ, truncArray_def]

/-- Partition of `Fin N` into maximal edge-sharing components of a walk family `w`. -/
noncomputable def componentSet {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) : Finset (Finset (Fin N)) :=
  Finset.univ.image (edgeSharingComponent w Finset.univ)

theorem mem_componentSet {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) (C : Finset (Fin N)) :
    C ∈ componentSet w ↔ ∃ s : Fin N, edgeSharingComponent w Finset.univ s = C := by
  simp [componentSet]

theorem isEdgeSharingComponent_of_mem_componentSet {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) {C : Finset (Fin N)}
    (hC : C ∈ componentSet w) :
    IsEdgeSharingComponent w Finset.univ C := by
  rcases (mem_componentSet w C).mp hC with ⟨s, rfl⟩
  exact isEdgeSharingComponent_edgeSharingComponent w (Finset.mem_univ s)

theorem componentSet_pairwiseDisjoint {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) :
    (componentSet w : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases (mem_componentSet w C₁).mp hC₁ with ⟨s₁, rfl⟩
  rcases (mem_componentSet w C₂).mp hC₂ with ⟨s₂, rfl⟩
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext y
  constructor
  · intro hy
    by_contra hy₂
    have h1 := ((mem_edgeSharingComponent w).mp hy).2
    have hx1 := ((mem_edgeSharingComponent w).mp hx₁).2
    have hx2 := ((mem_edgeSharingComponent w).mp hx₂).2
    let Rrel := fun a b : Fin N ↦ a ∈ (Finset.univ : Finset (Fin N)) ∧ b ∈ Finset.univ ∧
      edgeSharingRel w a b
    have hsymm : ∀ {a b}, Relation.ReflTransGen Rrel a b → Relation.ReflTransGen Rrel b a := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact (Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
          edgeSharingRel_symm w hstep.2.2⟩).trans ih
    have hy2' : y ∈ edgeSharingComponent w Finset.univ s₂ :=
      (mem_edgeSharingComponent w).mpr ⟨Finset.mem_univ _, (hx2.trans (hsymm hx1)).trans h1⟩
    exact hy₂ hy2'
  · intro hy
    by_contra hy₁
    have h2 := ((mem_edgeSharingComponent w).mp hy).2
    have hx1 := ((mem_edgeSharingComponent w).mp hx₁).2
    have hx2 := ((mem_edgeSharingComponent w).mp hx₂).2
    let Rrel := fun a b : Fin N ↦ a ∈ (Finset.univ : Finset (Fin N)) ∧ b ∈ Finset.univ ∧
      edgeSharingRel w a b
    have hsymm : ∀ {a b}, Relation.ReflTransGen Rrel a b → Relation.ReflTransGen Rrel b a := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact (Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
          edgeSharingRel_symm w hstep.2.2⟩).trans ih
    have hy1' : y ∈ edgeSharingComponent w Finset.univ s₁ :=
      (mem_edgeSharingComponent w).mpr ⟨Finset.mem_univ _, (hx1.trans (hsymm hx2)).trans h2⟩
    exact hy₁ hy1'

theorem componentSet_biUnion_eq_univ {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) :
    (componentSet w).biUnion id = Finset.univ := by
  ext s
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨edgeSharingComponent w Finset.univ s,
    (mem_componentSet w _).mpr ⟨s, rfl⟩,
    (mem_edgeSharingComponent w).mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩

theorem componentSet_edge_disjoint {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
    {C₁ C₂ : Finset (Fin N)} (hC₁ : C₁ ∈ componentSet w) (hC₂ : C₂ ∈ componentSet w)
    (hne : C₁ ≠ C₂) :
    Disjoint (unionEdgeFinset w C₁) (unionEdgeFinset w C₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases (mem_unionEdgeFinset w C₁ e).mp he₁ with ⟨s₁, hs₁, hes₁⟩
  rcases (mem_unionEdgeFinset w C₂ e).mp he₂ with ⟨s₂, hs₂, hes₂⟩
  have hcomp₁ := isEdgeSharingComponent_of_mem_componentSet w hC₁
  have hdisj := componentSet_pairwiseDisjoint w hC₁ hC₂ hne
  have hs₂_not : s₂ ∈ Finset.univ \ C₁ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hs₂⟩
  exact hcomp₁.2.2.2 s₁ hs₁ s₂ hs₂_not ((edgeSharingRel_iff w s₁ s₂).mpr ⟨e, hes₁, hes₂⟩)

/-- Expectation of a product of centered walk monomials factorizes over edge-sharing components. -/
theorem integral_prod_centeredWalkMonomial_eq_prod_componentSet {k N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {A : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hA_ind : IsJointDysonEntryArray A P)
    (idx : Fin N → Fin k) {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) :
    ∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P =
      ∏ C ∈ componentSet w, ∫ ω, (∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P := by
  let g : (ℕ × ℕ) → Ω → (Fin k → 𝔽) := fun e ω i ↦ A i e.1 e.2 ω
  have hg_meas : ∀ e, Measurable (g e) := fun e ↦
    measurable_pi_iff.mpr fun i ↦ hA_ind.2.1 i e.1 e.2
  let S_blk : componentSet w → Set (ℕ × ℕ) := fun C ↦ (unionEdgeFinset w C.1 : Set (ℕ × ℕ))
  let F_blk : componentSet w → Ω → ℝ := fun C ω ↦
    ∏ s ∈ C.1, centeredWalkMonomial P (A (idx s)) (w s) ω
  have hedge_mem {p : ℕ} (w₀ : BipartiteClosedWalk ℕ ℕ p) (j : Fin (2 * p)) :
      w₀.edgeAt j ∈ w₀.edgeFinset := by
    rw [BipartiteClosedWalk.mem_edgeFinset, BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hF_meas : ∀ C : componentSet w,
      Measurable[TauCeti.Probability.blockSigma g (S_blk C)] (F_blk C) := by
    intro C
    refine Finset.measurable_prod C.1 fun s hs ↦ ?_
    have hsub_meas : Measurable[TauCeti.Probability.blockSigma g (S_blk C)]
        (walkMonomial (A (idx s)) (w s)) := by
      refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun j ↦ ?_)
      refine (measurable_walkStep _ measurable_id).comp ?_
      have he_mem : (w s).edgeAt j ∈ unionEdgeFinset w C.1 :=
        (mem_unionEdgeFinset w C.1 _).mpr ⟨s, hs, hedge_mem (w s) j⟩
      exact (measurable_pi_apply (idx s)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g)
          (i := (w s).edgeAt j) (S := S_blk C) he_mem)
    exact hsub_meas.sub measurable_const
  have hind_blocks : iIndepFun F_blk P := by
    have hP := hA_ind.1
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    induction T using Finset.cons_induction with
    | empty => simp
    | cons C T hCT ih =>
      have hinter : (⋂ i ∈ Finset.cons C T hCT, F_blk i ⁻¹' sets i) =
          (F_blk C ⁻¹' sets C) ∩ (⋂ i ∈ T, F_blk i ⁻¹' sets i) := by
        ext ω; simp
      rw [hinter, Finset.prod_cons, ← ih fun i hi ↦ hsets i (Finset.mem_cons_of_mem hi)]
      have hdisj : Disjoint (S_blk C) (⋃ i ∈ T, S_blk i) := by
        rw [Set.disjoint_left]
        intro e heC hU
        rw [Set.mem_iUnion] at hU
        rcases hU with ⟨i, hU⟩
        rw [Set.mem_iUnion] at hU
        rcases hU with ⟨hiT, hei⟩
        have hne : C.1 ≠ i.1 := Subtype.coe_ne_coe.mpr fun h ↦ hCT (h ▸ hiT)
        exact Finset.disjoint_left.mp (componentSet_edge_disjoint w C.2 i.2 hne) heC hei
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hA_ind.2.2 hg_meas hdisj
      have hm1 : MeasurableSet[TauCeti.Probability.blockSigma g (S_blk C)]
          (F_blk C ⁻¹' sets C) := hF_meas C (hsets C (Finset.mem_cons_self C T))
      have hm2 : MeasurableSet[TauCeti.Probability.blockSigma g (⋃ i ∈ T, S_blk i)]
          (⋂ i ∈ T, F_blk i ⁻¹' sets i) := by
        refine MeasurableSet.biInter T.countable_toSet fun i hi ↦ ?_
        have hle : TauCeti.Probability.blockSigma g (S_blk i) ≤
            TauCeti.Probability.blockSigma g (⋃ j ∈ T, S_blk j) :=
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi)
        exact hle _ (hF_meas i (hsets i (Finset.mem_cons_of_mem hi)))
      exact (Indep_iff _ _ _).1 hind _ _ hm1 hm2
  have hprod_split : (fun ω ↦ ∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) =
      fun ω ↦ ∏ C : componentSet w, F_blk C ω := by
    ext1 ω
    rw [← componentSet_biUnion_eq_univ w,
      Finset.prod_biUnion (componentSet_pairwiseDisjoint w),
      ← Finset.prod_coe_sort (componentSet w)]
    rfl
  rw [hprod_split, hind_blocks.integral_fun_prod_comp (f := fun _ (y : ℝ) ↦ y)
    (fun C ↦ ((hF_meas C).mono
      (TauCeti.Probability.blockSigma_le (Z := g) (S := S_blk C) fun e _ ↦ hg_meas e)
      le_rfl).aemeasurable)
    (fun _ ↦ (measurable_id : Measurable (fun y : ℝ ↦ y)).aestronglyMeasurable)]
  dsimp [F_blk]
  exact Finset.prod_coe_sort (componentSet w)
    (fun C ↦ ∫ ω, ∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω ∂P)

end ComponentFactorization

end Papers.arxiv_2112_13728
