module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.AridMarkovBridge
public import Papers.arxiv_2106_07523.DirectedCorrelation
public import Papers.arxiv_2106_07523.DirectedBivariate
public import Papers.arxiv_2106_07523.FixingNecessity

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Pairwise Dependency Characterization in Hidden-Variable DAG Models

Combines dense-connectivity sufficiency (`DirectedCorrelation`, `DirectedBivariate`,
`PerfectCorrelation`) with standard-Borel interventional fixing necessity (`FixingNecessity`) to
establish all biconditional characterizations of pairwise dependency in hidden-variable DAG (ADMG)
marginal models (`arXiv:2106.07523v1`) under standard Lean axioms (zero megatheorems):

1. **Dense-connectivity sufficiency**: `realizesEqualIndep_zmod_of_denselyConnected`,
   `realizesEqualIndep_fintype_of_denselyConnected`, `realizesEqualIndep_bool_of_denselyConnected`,
   `realizesEqualIndep_cantor_of_denselyConnected`,
   `realizesEqualIndep_of_mod0_cantor_of_denselyConnected`, and
   `realizesBivariateIndep_of_denselyConnected_of_equiv`.
2. **Biconditional characterizations of MArG adjacency (`G.aridProjection.Adj v w`)**:
   - Binary (`Bool`, `fairCoinBit`): `realizesEqualIndep_bool_iff_aridProjection_adj` and
     `realizesEqualIndep_bool_iff_denselyConnected`.
   - Discrete (`ZMod m` with `2 ≤ m`, and finite nonempty discrete `α` with
     `2 ≤ Fintype.card α`): `realizesEqualIndep_zmod_iff_aridProjection_adj` and
     `realizesEqualIndep_fintype_iff_aridProjection_adj`.
   - Cantor space (`ℕ → Bool`, `fairCoinMeasure`) and general atomless standard Borel spaces:
     `realizesEqualIndep_cantor_iff_aridProjection_adj` and
     `realizesEqualIndep_mod0_cantor_iff_aridProjection_adj`.
   - Arbitrary bivariate distributions on standard Borel spaces (including uncountable
     intermediate spaces, `ℕ → Bool`, and `ℝ`):
     `forall_realizesBivariateIndep_iff_aridProjection_adj`,
     `forall_realizesBivariateIndep_iff_denselyConnected`,
     `forall_realizesBivariateIndep_of_uncountable_iff_aridProjection_adj`,
     `forall_realizesBivariateIndep_cantor_iff_aridProjection_adj`, and
     `forall_realizesBivariateIndep_real_iff_aridProjection_adj`.

## Main declarations

- `Papers.arxiv_2106_07523.realizesEqualIndep_zmod_of_denselyConnected`
- `Papers.arxiv_2106_07523.realizesEqualIndep_fintype_of_denselyConnected`
- `Papers.arxiv_2106_07523.realizesEqualIndep_bool_of_denselyConnected`
- `Papers.arxiv_2106_07523.realizesEqualIndep_cantor_of_denselyConnected`
- `Papers.arxiv_2106_07523.realizesEqualIndep_of_mod0_cantor_of_denselyConnected`
- `Papers.arxiv_2106_07523.realizesBivariateIndep_of_denselyConnected_of_equiv`
- `Papers.arxiv_2106_07523.realizesEqualIndep_bool_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.realizesEqualIndep_bool_iff_denselyConnected`
- `Papers.arxiv_2106_07523.realizesEqualIndep_zmod_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.realizesEqualIndep_fintype_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.realizesEqualIndep_cantor_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.realizesEqualIndep_mod0_cantor_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.forall_realizesBivariateIndep_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.forall_realizesBivariateIndep_iff_denselyConnected`
- `Papers.arxiv_2106_07523.forall_realizesBivariateIndep_of_uncountable_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.forall_realizesBivariateIndep_cantor_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.forall_realizesBivariateIndep_real_iff_aridProjection_adj`
- `Papers.arxiv_2106_07523.exists_nonproduct_realizesBivariateIndep_iff_aridProjection_adj`

## Source correspondence

- `` (Section 6, lines 1281–1294), Remark 6.5 (lines 1296–1306), and
  `` (Section 6.1, lines 1308–1324) of `arXiv:2106.07523v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07523

open Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Set
open scoped ENNReal ProbabilityTheory

universe u w

/-! ### 1. Dense-connectivity sufficiency across discrete, Cantor, and standard Borel spaces -/

/-- Uniform `ZMod m` (`[NeZero m]`) realization for any densely connected pair `(v, w)` in a
finite ADMG `G`.

Source correspondence: `` and Remark 6.5 (lines 1281–1306) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_zmod_of_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) (m : ℕ) [NeZero m] {v w : V} (hdc : G.DenselyConnected v w) :
    RealizesEqualIndep G (ZMod m) (unifZMod m) v w := by
  rcases G.denselyConnected_iff.mp hdc with ⟨hne, hvw | hwv | hconn⟩
  · exact (realizesEqualIndep_zmod_of_mem_parentSet_vertexClosure hG m hvw).symm
  · exact realizesEqualIndep_zmod_of_mem_parentSet_vertexClosure hG m hwv
  · exact realizesEqualIndep_zmod_of_isBidirectedConnected_closure hG m hne hconn

/-- Uniform finite discrete (`uniformFintypeMeasure α`) realization for any densely connected pair
`(v, w)` in a finite ADMG `G`.

Source correspondence: `` and Remark 6.5 (lines 1281–1306) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_fintype_of_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) (α : Type w) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {v w : V} (hdc : G.DenselyConnected v w) :
    RealizesEqualIndep G α (uniformFintypeMeasure α) v w := by
  rcases G.denselyConnected_iff.mp hdc with ⟨hne, hvw | hwv | hconn⟩
  · exact (realizesEqualIndep_fintype_of_mem_parentSet_vertexClosure hG α hvw).symm
  · exact realizesEqualIndep_fintype_of_mem_parentSet_vertexClosure hG α hwv
  · exact realizesEqualIndep_fintype_of_isBidirectedConnected_closure hG α hne hconn

/-- Binary (`fairCoinBit`) realization for any densely connected pair `(v, w)` in a finite ADMG
`G`.

Source correspondence: `` (lines 1281–1294) of `arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_bool_of_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hdc : G.DenselyConnected v w) :
    RealizesEqualIndep G Bool fairCoinBit v w := by
  rcases G.denselyConnected_iff.mp hdc with ⟨hne, hvw | hwv | hconn⟩
  · exact (realizesEqualIndep_bool_of_mem_parentSet_vertexClosure hG hvw).symm
  · exact realizesEqualIndep_bool_of_mem_parentSet_vertexClosure hG hwv
  · exact realizesEqualIndep_bool_of_isBidirectedConnected_closure hG hne hconn

/-- Cantor-space (`fairCoinMeasure`) realization for any densely connected pair `(v, w)` in a
finite ADMG `G`.

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_cantor_of_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hdc : G.DenselyConnected v w) :
    RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w := by
  rcases G.denselyConnected_iff.mp hdc with ⟨hne, hvw | hwv | hconn⟩
  · exact (realizesEqualIndep_cantor_of_mem_parentSet_vertexClosure hG hvw).symm
  · exact realizesEqualIndep_cantor_of_mem_parentSet_vertexClosure hG hwv
  · exact realizesEqualIndep_cantor_of_isBidirectedConnected_closure hG hne hconn

/-- Equal-variable realization on any probability space `(α, μ)` mod-zero isomorphic to
`(ℕ → Bool, fairCoinMeasure)` whenever `G.DenselyConnected v w` holds in a finite ADMG `G`. -/
theorem realizesEqualIndep_of_mod0_cantor_of_denselyConnected {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {α : Type w} [MeasurableSpace α] {μ : Measure α}
    (e : TauCeti.Mod0MeasureIso (ℕ → Bool) α fairCoinMeasure μ) {v w : V}
    (hdc : G.DenselyConnected v w) :
    RealizesEqualIndep G α μ v w :=
  realizesEqualIndep_map_mod0_type0 e (realizesEqualIndep_cantor_of_denselyConnected hG hdc)

/-- Arbitrary bivariate realization on standard Borel `𝒳 v × 𝒳 w` for any densely connected pair
`(v, w)` in a finite ADMG `G` when intermediate vertices in `denseSubgraphSet G v w \ {v, w}` are
measurably isomorphic to Cantor space `ℕ → Bool`.

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem realizesBivariateIndep_of_denselyConnected_of_equiv {V : Type u} {𝒳 : V → Type w}
    [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} [StandardBorelSpace (𝒳 v)] [StandardBorelSpace (𝒳 w)]
    (hdc : G.DenselyConnected v w)
    (hunc : ∀ u ∈ denseSubgraphSet G v w \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  rcases denseSubgraphSet_cases hdc with ⟨hwv, hS⟩ | ⟨_, hvw, hS⟩ | ⟨_, _, hconn, hS⟩
  · refine realizesBivariateIndep_of_mem_parentSet_vertexClosure_of_equiv hG hwv
      (fun u hu ↦ hunc u ?_) ν
    rw [hS]; exact ⟨.inl hu.1, hu.2⟩
  · let ν' : Measure (𝒳 w × 𝒳 v) := ν.map Prod.swap
    have _ : IsProbabilityMeasure ν' :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    have h_wv := realizesBivariateIndep_of_mem_parentSet_vertexClosure_of_equiv hG hvw
      (fun u hu ↦ hunc u (by rw [hS]; exact ⟨.inl hu.1, by rw [Set.pair_comm]; exact hu.2⟩)) ν'
    have h_sw := h_wv.swap
    dsimp only [ν'] at h_sw
    rwa [Measure.map_map measurable_swap measurable_swap,
      show Prod.swap ∘ Prod.swap = (id : 𝒳 v × 𝒳 w → 𝒳 v × 𝒳 w) from funext fun ⟨_, _⟩ ↦ rfl,
      Measure.map_id] at h_sw
  · refine realizesBivariateIndep_of_isBidirectedConnected_closure_of_equiv hG hdc.ne hconn
      (fun u hu ↦ hunc u ?_) ν
    rwa [hS]

/-! ### 2. Non-degeneracy witnesses and MArG biconditional characterizations -/

private lemma nondeg_fairCoinBit :
    ∃ s : Set Bool, MeasurableSet s ∧ fairCoinBit s ≠ 0 ∧ fairCoinBit s ≠ 1 := by
  refine ⟨{true}, MeasurableSet.of_discrete, ?_, ?_⟩
  · rw [fairCoinBit_singleton]; norm_num
  · rw [fairCoinBit_singleton]; norm_num

private lemma nondeg_unifZMod {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∃ s : Set (ZMod m), MeasurableSet s ∧ unifZMod m s ≠ 0 ∧ unifZMod m s ≠ 1 := by
  refine ⟨{0}, MeasurableSet.of_discrete, ?_, ?_⟩
  · rw [unifZMod_singleton]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)
  · rw [unifZMod_singleton]
    intro h1
    have hinv := ENNReal.inv_eq_one.mp h1
    have hm1 : m = 1 := Nat.cast_injective (R := ℝ≥0∞) (by simpa using hinv)
    omega

private lemma nondeg_uniformFintypeMeasure {α : Type w} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ s : Set α, MeasurableSet s ∧
      uniformFintypeMeasure α s ≠ 0 ∧ uniformFintypeMeasure α s ≠ 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨{a₀}, measurableSet_singleton a₀, ?_, ?_⟩
  · rw [uniformFintypeMeasure_singleton α a₀]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card α))
  · rw [uniformFintypeMeasure_singleton α a₀]
    intro h1
    have hinv := ENNReal.inv_eq_one.mp h1
    have hcard1 : Fintype.card α = 1 := Nat.cast_injective (R := ℝ≥0∞) (by simpa using hinv)
    omega

private lemma nondeg_fairCoinMeasure :
    ∃ s : Set (ℕ → Bool), MeasurableSet s ∧ fairCoinMeasure s ≠ 0 ∧ fairCoinMeasure s ≠ 1 := by
  let s : Set (ℕ → Bool) := (fun x : ℕ → Bool ↦ x 0) ⁻¹' {true}
  have hs : MeasurableSet s := (measurable_pi_apply 0) MeasurableSet.of_discrete
  have hpre : cantorXor (fun _ : ℕ ↦ true) ⁻¹' s = sᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, s, Set.mem_singleton_iff, cantorXor_apply]
    cases x 0 <;> decide
  have heq : fairCoinMeasure sᶜ = fairCoinMeasure s := by
    rw [← hpre, (measurePreserving_cantorXor_left (fun _ : ℕ ↦ true)).measure_preimage
      hs.nullMeasurableSet]
  have hsum : fairCoinMeasure s + fairCoinMeasure s = 1 := by
    have h := measure_add_measure_compl (μ := fairCoinMeasure) hs
    rwa [heq, measure_univ] at h
  refine ⟨s, hs, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, zero_add] at hsum; exact zero_ne_one hsum
  · rw [h1] at hsum; norm_num at hsum

private lemma nondeg_of_mod0_cantor {α : Type w} [MeasurableSpace α] {μ : Measure α}
    (e : TauCeti.Mod0MeasureIso (ℕ → Bool) α fairCoinMeasure μ) :
    ∃ s : Set α, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ 1 := by
  obtain ⟨t, ht, ht0, ht1⟩ := nondeg_fairCoinMeasure
  refine ⟨e.invFun ⁻¹' t, e.measurable_invFun ht, ?_⟩
  have hval : μ (e.invFun ⁻¹' t) = fairCoinMeasure t := by
    rw [← Measure.map_apply e.measurable_invFun ht, e.map_invFun]
  rw [hval]; exact ⟨ht0, ht1⟩

private lemma exists_prob_measure_ne_fst_prod_snd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β]
    [Nontrivial α] [Nontrivial β] :
    ∃ ν : Measure (α × β), IsProbabilityMeasure ν ∧ ν ≠ ν.fst.prod ν.snd := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
  let ν : Measure (α × β) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (a₀, b₀) + Measure.dirac (a₁, b₁))
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [(by norm_num : (1 : ℝ≥0∞) + 1 = 2)]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨ν, hprob, fun heq ↦ ?_⟩
  have hrect := congrArg (fun m ↦ m ({a₀} ×ˢ {b₀})) heq
  change ν ({a₀} ×ˢ {b₀}) = (ν.fst.prod ν.snd) ({a₀} ×ˢ {b₀}) at hrect
  have hs_ab : MeasurableSet ({a₀} ×ˢ {b₀} : Set (α × β)) :=
    (measurableSet_singleton a₀).prod (measurableSet_singleton b₀)
  have h_lhs : ν ({a₀} ×ˢ {b₀}) = (2 : ℝ≥0∞)⁻¹ := by
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ hs_ab, Set.mem_prod,
      Set.mem_singleton_iff, and_self, Set.indicator_of_mem, Pi.one_apply, ha.symm, false_and,
      not_false_eq_true, Set.indicator_of_notMem, add_zero, smul_eq_mul, mul_one]
  have h_fst : ν.fst {a₀} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.fst_apply (measurableSet_singleton a₀)]
    have hm : MeasurableSet (Prod.fst ⁻¹' ({a₀} : Set α) : Set (α × β)) :=
      measurable_fst (measurableSet_singleton a₀)
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ hm, Set.mem_preimage,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, ha.symm, not_false_eq_true,
      Set.indicator_of_notMem, add_zero, smul_eq_mul, mul_one]
  have h_snd : ν.snd {b₀} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.snd_apply (measurableSet_singleton b₀)]
    have hm : MeasurableSet (Prod.snd ⁻¹' ({b₀} : Set β) : Set (α × β)) :=
      measurable_snd (measurableSet_singleton b₀)
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ hm, Set.mem_preimage,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, hb.symm, not_false_eq_true,
      Set.indicator_of_notMem, add_zero, smul_eq_mul, mul_one]
  rw [Measure.prod_prod, h_lhs, h_fst, h_snd] at hrect
  have hreal := congrArg ENNReal.toReal hrect
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal

/-- **Binary pairwise dependency characterization**: for distinct vertices `v ≠ w` in a finite
ADMG `G`, `G` realizes equal fair-coin binary variables `X_v = X_w` independently of mutually
independent fair-coin remaining variables if and only if `v` and `w` are adjacent in
`G.aridProjection` (proved under standard Lean axioms, zero megatheorems).

Source correspondence: `` (lines 1281–1294) of `arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_bool_iff_aridProjection_adj {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G Bool fairCoinBit v w ↔ G.aridProjection.Adj v w :=
  ⟨fun h ↦ by_contra fun hnadj ↦
      not_realizesEqualIndep_of_not_aridProjection_adj nondeg_fairCoinBit hne hnadj h,
    fun hadj ↦ realizesEqualIndep_bool_of_denselyConnected hG
      (G.aridProjection_adj_iff_denselyConnected.mp hadj)⟩

/-- Dense-connectivity form of `realizesEqualIndep_bool_iff_aridProjection_adj`. -/
theorem realizesEqualIndep_bool_iff_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G Bool fairCoinBit v w ↔ G.DenselyConnected v w :=
  (realizesEqualIndep_bool_iff_aridProjection_adj hG hne).trans
    G.aridProjection_adj_iff_denselyConnected

/-- **Discrete `ZMod m` (`2 ≤ m`) pairwise dependency characterization**: for distinct vertices
`v ≠ w` in a finite ADMG `G` and `2 ≤ m`, `RealizesEqualIndep G (ZMod m) (unifZMod m) v w` holds
if and only if `G.aridProjection.Adj v w`.

Source correspondence: `` and Remark 6.5 (lines 1281–1306) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_zmod_iff_aridProjection_adj {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {m : ℕ} [NeZero m] (hm : 2 ≤ m) {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G (ZMod m) (unifZMod m) v w ↔ G.aridProjection.Adj v w :=
  ⟨fun h ↦ by_contra fun hnadj ↦
      not_realizesEqualIndep_of_not_aridProjection_adj (nondeg_unifZMod hm) hne hnadj h,
    fun hadj ↦ realizesEqualIndep_zmod_of_denselyConnected hG m
      (G.aridProjection_adj_iff_denselyConnected.mp hadj)⟩

/-- **Arbitrary finite discrete space (`2 ≤ Fintype.card α`) pairwise dependency
characterization**: for distinct vertices `v ≠ w` in a finite ADMG `G` and any finite nonempty
discrete measurable space `α` with `2 ≤ Fintype.card α`,
`RealizesEqualIndep G α (uniformFintypeMeasure α) v w` holds if and only if
`G.aridProjection.Adj v w`.

Source correspondence: `` and Remark 6.5 (lines 1281–1306) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_fintype_iff_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {α : Type w} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) [MeasurableSpace α] [MeasurableSingletonClass α]
    {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G α (uniformFintypeMeasure α) v w ↔ G.aridProjection.Adj v w :=
  ⟨fun h ↦ by_contra fun hnadj ↦
      not_realizesEqualIndep_of_not_aridProjection_adj
        (nondeg_uniformFintypeMeasure hcard) hne hnadj h,
    fun hadj ↦ realizesEqualIndep_fintype_of_denselyConnected hG α
      (G.aridProjection_adj_iff_denselyConnected.mp hadj)⟩

/-- **Cantor-space pairwise dependency characterization**: for distinct vertices `v ≠ w` in a
finite ADMG `G`, `RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w` holds if and only if
`G.aridProjection.Adj v w`.

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_cantor_iff_aridProjection_adj {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w ↔ G.aridProjection.Adj v w :=
  ⟨fun h ↦ by_contra fun hnadj ↦
      not_realizesEqualIndep_of_not_aridProjection_adj nondeg_fairCoinMeasure hne hnadj h,
    fun hadj ↦ realizesEqualIndep_cantor_of_denselyConnected hG
      (G.aridProjection_adj_iff_denselyConnected.mp hadj)⟩

/-- **Atomless standard-Borel pairwise equal-variable characterization**: on any standard Borel
space `(α, μ)` mod-zero isomorphic to `(ℕ → Bool, fairCoinMeasure)`, distinct vertices `v ≠ w` in
a finite ADMG `G` satisfy `RealizesEqualIndep G α μ v w` if and only if `G.aridProjection.Adj v w`.

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem realizesEqualIndep_mod0_cantor_iff_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {α : Type w} [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} (e : TauCeti.Mod0MeasureIso (ℕ → Bool) α fairCoinMeasure μ)
    {v w : V} (hne : v ≠ w) :
    RealizesEqualIndep G α μ v w ↔ G.aridProjection.Adj v w :=
  ⟨fun h ↦ by_contra fun hnadj ↦
      not_realizesEqualIndep_of_not_aridProjection_adj (nondeg_of_mod0_cantor e) hne hnadj h,
    fun hadj ↦ realizesEqualIndep_of_mod0_cantor_of_denselyConnected hG e
      (G.aridProjection_adj_iff_denselyConnected.mp hadj)⟩

/-- **Arbitrary bivariate distribution characterization on standard Borel spaces**: for distinct
vertices `v ≠ w` in a finite ADMG `G` with nontrivial standard Borel state spaces `𝒳 v, 𝒳 w` and
Cantor-isomorphic intermediate state spaces on `denseSubgraphSet G v w \ {v, w}`, every bivariate
probability distribution `ν` on `𝒳 v × 𝒳 w` is realizable independently of mutually independent
remaining variables if and only if `v` and `w` are adjacent in `G.aridProjection` (proved under
standard Lean axioms, zero megatheorems).

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem forall_realizesBivariateIndep_iff_aridProjection_adj {V : Type u} {𝒳 : V → Type w}
    [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    [Nontrivial (𝒳 v)] [Nontrivial (𝒳 w)]
    (hunc : ∀ u ∈ denseSubgraphSet G v w \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool)) :
    (∀ ν : Measure (𝒳 v × 𝒳 w), [IsProbabilityMeasure ν] → RealizesBivariateIndep G v w ν) ↔
      G.aridProjection.Adj v w := by
  refine ⟨fun hall ↦ by_contra fun hnadj ↦ ?_, fun hadj ν _ ↦
    realizesBivariateIndep_of_denselyConnected_of_equiv hG
      (G.aridProjection_adj_iff_denselyConnected.mp hadj) hunc ν⟩
  obtain ⟨ν, hprob, hne_prod⟩ := exists_prob_measure_ne_fst_prod_snd (α := 𝒳 v) (β := 𝒳 w)
  exact hne_prod ((hall ν).eq_fst_prod_snd_of_not_aridProjection_adj hne hnadj)

/-- Dense-connectivity form of `forall_realizesBivariateIndep_iff_aridProjection_adj`. -/
theorem forall_realizesBivariateIndep_iff_denselyConnected {V : Type u} {𝒳 : V → Type w}
    [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    [Nontrivial (𝒳 v)] [Nontrivial (𝒳 w)]
    (hunc : ∀ u ∈ denseSubgraphSet G v w \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool)) :
    (∀ ν : Measure (𝒳 v × 𝒳 w), [IsProbabilityMeasure ν] → RealizesBivariateIndep G v w ν) ↔
      G.DenselyConnected v w :=
  (forall_realizesBivariateIndep_iff_aridProjection_adj hG hne hunc).trans
    G.aridProjection_adj_iff_denselyConnected

/-- **Arbitrary bivariate distribution characterization on uncountable standard Borel spaces**:
for distinct vertices `v ≠ w` in a finite ADMG `G` with nontrivial standard Borel state spaces
`𝒳 v, 𝒳 w` and uncountable standard Borel intermediate state spaces on
`denseSubgraphSet G v w \ {v, w}`, every bivariate probability distribution `ν` on `𝒳 v × 𝒳 w` is
realizable independently of mutually independent remaining variables if and only if `v` and `w`
are adjacent in `G.aridProjection` (proved under standard Lean axioms, zero megatheorems).

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem forall_realizesBivariateIndep_of_uncountable_iff_aridProjection_adj {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    [Nontrivial (𝒳 v)] [Nontrivial (𝒳 w)]
    (hunc : ∀ u ∈ denseSubgraphSet G v w \ {v, w}, ¬ Countable (𝒳 u)) :
    (∀ ν : Measure (𝒳 v × 𝒳 w), [IsProbabilityMeasure ν] → RealizesBivariateIndep G v w ν) ↔
      G.aridProjection.Adj v w :=
  forall_realizesBivariateIndep_iff_aridProjection_adj hG hne
    fun u hu ↦ PolishSpace.measurableEquivNatBoolOfNotCountable (hunc u hu)

/-- **Homogeneous Cantor-space arbitrary bivariate characterization**: for distinct vertices
`v ≠ w` in a finite ADMG `G` on homogeneous Cantor state spaces `ℕ → Bool`, every bivariate
probability measure `ν` on `(ℕ → Bool) × (ℕ → Bool)` satisfies `RealizesBivariateIndep G v w ν`
if and only if `G.aridProjection.Adj v w`. -/
theorem forall_realizesBivariateIndep_cantor_iff_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    (∀ ν : Measure ((ℕ → Bool) × (ℕ → Bool)), [IsProbabilityMeasure ν] →
      RealizesBivariateIndep (𝒳 := fun _ ↦ ℕ → Bool) G v w ν) ↔
      G.aridProjection.Adj v w :=
  have _ : Nontrivial (ℕ → Bool) := ⟨fun _ ↦ false, fun _ ↦ true,
    fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  forall_realizesBivariateIndep_iff_aridProjection_adj (𝒳 := fun _ ↦ ℕ → Bool) hG hne
    fun _ _ ↦ MeasurableEquiv.refl (ℕ → Bool)

/-- **Homogeneous real-valued arbitrary bivariate characterization**: for distinct vertices `v ≠ w`
in a finite ADMG `G` on real-valued observed variables `V → ℝ`, every bivariate probability
distribution `ν` on `ℝ × ℝ` is realizable independently of mutually independent remaining real
variables if and only if `G.aridProjection.Adj v w` (proved under standard Lean axioms, zero
megatheorems).

Source correspondence: `` and `` (lines 1281–1324) of
`arXiv:2106.07523v1`. -/
theorem forall_realizesBivariateIndep_real_iff_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    (∀ ν : Measure (ℝ × ℝ), [IsProbabilityMeasure ν] →
      RealizesBivariateIndep (𝒳 := fun _ ↦ ℝ) G v w ν) ↔
      G.aridProjection.Adj v w :=
  forall_realizesBivariateIndep_iff_aridProjection_adj (𝒳 := fun _ ↦ ℝ) hG hne fun _ _ ↦
    (MeasurableEquiv.Set.univ ℝ).symm.trans
      (PolishSpace.measurableEquivNatBoolOfNotCountable Cardinal.not_countable_real)

/-- **Joint-hypothesis non-vacuity witness for `RealizesBivariateIndep` and `MainTheorem`**:
for any finite ADMG `G` and distinct vertices `v ≠ w` with `G.aridProjection.Adj v w`, `G` realizes
the genuinely non-product probability measure `correlatedRealLaw` (`≠ μ.prod η`) on `ℝ × ℝ`
independently of mutually independent remaining variables, whereas `¬ G.aridProjection.Adj v w`
forbids `correlatedRealLaw` (proved under standard Lean axioms, zero megatheorems). -/
theorem exists_nonproduct_realizesBivariateIndep_iff_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    (RealizesBivariateIndep (𝒳 := fun _ ↦ ℝ) G v w correlatedRealLaw ∧
        ∀ μ η : Measure ℝ, correlatedRealLaw ≠ μ.prod η) ↔
      G.aridProjection.Adj v w := by
  refine ⟨fun ⟨hreal, hnonprod⟩ ↦ by_contra fun hnadj ↦ ?_, fun hadj ↦
    ⟨(forall_realizesBivariateIndep_real_iff_aridProjection_adj hG hne).mpr hadj correlatedRealLaw,
      correlatedRealLaw_ne_prod⟩⟩
  exact hnonprod _ _ (hreal.eq_fst_prod_snd_of_not_aridProjection_adj hne hnadj)

end Papers.arxiv_2106_07523
