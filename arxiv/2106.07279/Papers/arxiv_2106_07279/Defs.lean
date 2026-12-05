module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Core Model Definitions for the Nonhierarchical Perceptron GREM

Index sets, maximal inclusion chains, canonical marginals on `ProbabilityMeasure`, and the
nonhierarchical and coarse-grained Perceptron GREM disorder, Hamiltonians, partition functions,
and free energies.

## Main declarations

- `PSet`, `subPSet`, `Chain`, `canonicalChain`, `levelSet`, `prefixPSet`, `levelIndex`:
  nonempty species subsets, maximal inclusion chains, and level partitions.
- `coordProj`, `marginal`, `psetMarginal`, `productPSet`, `marginalProd`, `coordSplitEquiv`:
  canonical marginals and coordinate-split product measures on `ProbabilityMeasure`.
- `Config`, `empMeasure`, `hamiltonian`, `partitionFunction`, `freeEnergy`, `countEmpirical`:
  nonhierarchical disorder, empirical measure, Hamiltonian, partition function, free energy.
- `chainDisorderVec`, `chainEmpMeasure`, `chainHamiltonian`, `chainPartitionFunction`,
  `chainFreeEnergy`: coarse-grained Perceptron GREM along a chain `T`.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: eqs. (2.1)–(2.4), (2.8)–(2.9), (2.11)–(2.14).
- Section 3: counting random variable `M_N(U)`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Species subsets and inclusion chains -/

section Combinatorics

/-- Nonempty subsets of the species index set `Fin n`, representing `\mathcal{P}_n`. -/
abbrev PSet (n : ℕ) : Type := { J : Finset (Fin n) // J.Nonempty }

/-- Nonempty subsets of `J : Finset (Fin n)`, as a finset in `PSet n`. -/
def subPSet {n : ℕ} (J : Finset (Fin n)) : Finset (PSet n) :=
  Finset.univ.filter fun A : PSet n ↦ A.1 ⊆ J

theorem subPSet_def {n : ℕ} (J : Finset (Fin n)) :
    subPSet J = Finset.univ.filter fun A : PSet n ↦ A.1 ⊆ J := by rfl

@[simp]
theorem mem_subPSet {n : ℕ} {J : Finset (Fin n)} {A : PSet n} :
    A ∈ subPSet J ↔ A.1 ⊆ J := by
  simp [subPSet_def]

@[simp]
theorem subPSet_univ {n : ℕ} : subPSet (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext A; simp

@[simp]
theorem subPSet_empty {n : ℕ} : subPSet (∅ : Finset (Fin n)) = ∅ := by
  ext A
  simp only [mem_subPSet, Finset.subset_empty, Finset.notMem_empty, iff_false]
  exact A.2.ne_empty

theorem subPSet_mono {n : ℕ} {J K : Finset (Fin n)} (hJK : J ⊆ K) :
    subPSet J ⊆ subPSet K := fun _ hA ↦
  mem_subPSet.2 ((mem_subPSet.1 hA).trans hJK)

theorem card_PSet (n : ℕ) : Fintype.card (PSet n) = 2 ^ n - 1 := by
  have h1 : Fintype.card (PSet n) =
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.Nonempty)).card := by
    rw [Fintype.card_subtype]
  have h2 : (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.Nonempty)) =
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    ext s; simp [Finset.nonempty_iff_ne_empty]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

theorem card_subPSet {n : ℕ} (J : Finset (Fin n)) :
    (subPSet J).card = 2 ^ J.card - 1 := by
  have hbij : (subPSet J).card = (J.powerset.erase ∅).card := by
    refine Finset.card_bij (fun A _ ↦ A.1) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_erase.2 ⟨A.2.ne_empty, Finset.mem_powerset.2 (mem_subPSet.1 hA)⟩
    · intro A _ B _ h; exact Subtype.ext h
    · intro s hs
      have hs0 := (Finset.mem_erase.1 hs).1
      have hsJ := Finset.mem_powerset.1 (Finset.mem_erase.1 hs).2
      exact ⟨⟨s, Finset.nonempty_iff_ne_empty.2 hs0⟩, mem_subPSet.2 hsJ, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_powerset.2 (Finset.empty_subset J)),
    Finset.card_powerset]

/-- Maximal inclusion chains `\mathcal{C}_n` of subsets of `Fin n`. -/
@[ext]
structure Chain (n : ℕ) : Type where
  /-- The `k`-th set `A_k^T` along the chain, for `0 ≤ k ≤ n`. -/
  level : Fin (n + 1) → Finset (Fin n)
  /-- Base level is empty: `A_0^T = ∅`. -/
  level_zero : level 0 = ∅
  /-- Top level is the full species set: `A_n^T = I`. -/
  level_last : level (Fin.last n) = Finset.univ
  /-- Strict inclusion monotonicity along the chain. -/
  strictMono : StrictMono level
  /-- Exact cardinality `|A_k^T| = k`. -/
  card_level : ∀ k : Fin (n + 1), (level k).card = k.1

instance instFintypeChain (n : ℕ) : Fintype (Chain n) :=
  Fintype.ofInjective (fun T : Chain n ↦ T.level) fun _ _ h ↦ Chain.ext h

/-- The canonical chain `{∅ ⊂ {0} ⊂ {0, 1} ⊂ ... ⊂ Fin n}`. -/
def canonicalChain (n : ℕ) : Chain n where
  level k := Finset.univ.filter fun j : Fin n ↦ j.1 < k.1
  level_zero := by ext j; simp
  level_last := by ext j; simp
  strictMono a b hab := by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < a.1) ⊆
        Finset.univ.filter fun j : Fin n ↦ j.1 < b.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_trans hj hab
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, by simp⟩
  card_level k := by
    have hbij : (Finset.univ.filter fun j : Fin n ↦ j.1 < k.1).card =
        (Finset.univ : Finset (Fin k.1)).card := by
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.1, (Finset.mem_filter.1 hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _
        have hi : i.1 < n := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)
        exact ⟨⟨i.1, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    simpa using hbij

instance instNonemptyChain (n : ℕ) : Nonempty (Chain n) := ⟨canonicalChain n⟩

@[simp]
theorem canonicalChain_level (n : ℕ) (k : Fin (n + 1)) :
    (canonicalChain n).level k = Finset.univ.filter fun j : Fin n ↦ j.1 < k.1 := by rfl

/-- The `k`-th level increment `T_{k+1} = { J ⊆ A_{k+1}^T | J ⊈ A_k^T }` in `\mathcal{P}_n`. -/
def levelSet {n : ℕ} (T : Chain n) (k : Fin n) : Finset (PSet n) :=
  Finset.univ.filter fun J : PSet n ↦ J.1 ⊆ T.level k.succ ∧ ¬ J.1 ⊆ T.level k.castSucc

theorem levelSet_def {n : ℕ} (T : Chain n) (k : Fin n) :
    levelSet T k =
      Finset.univ.filter fun J : PSet n ↦ J.1 ⊆ T.level k.succ ∧ ¬ J.1 ⊆ T.level k.castSucc := by
  rfl

@[simp]
theorem mem_levelSet {n : ℕ} {T : Chain n} {k : Fin n} {J : PSet n} :
    J ∈ levelSet T k ↔ J.1 ⊆ T.level k.succ ∧ ¬ J.1 ⊆ T.level k.castSucc := by
  simp [levelSet_def]

/-- The prefix subset `\mathcal{P}_k^T = \mathcal{P}_{A_k^T}`. -/
def prefixPSet {n : ℕ} (T : Chain n) (k : Fin (n + 1)) : Finset (PSet n) :=
  subPSet (T.level k)

theorem prefixPSet_def {n : ℕ} (T : Chain n) (k : Fin (n + 1)) :
    prefixPSet T k = subPSet (T.level k) := by rfl

@[simp]
theorem mem_prefixPSet {n : ℕ} {T : Chain n} {k : Fin (n + 1)} {J : PSet n} :
    J ∈ prefixPSet T k ↔ J.1 ⊆ T.level k := by
  simp [prefixPSet_def]

@[simp]
theorem prefixPSet_zero {n : ℕ} (T : Chain n) : prefixPSet T 0 = ∅ := by
  simp [prefixPSet_def, T.level_zero]

@[simp]
theorem prefixPSet_last {n : ℕ} (T : Chain n) : prefixPSet T (Fin.last n) = Finset.univ := by
  simp [prefixPSet_def, T.level_last]

theorem prefixPSet_succ {n : ℕ} (T : Chain n) (k : Fin n) :
    prefixPSet T k.succ = prefixPSet T k.castSucc ∪ levelSet T k := by
  ext J
  simp only [mem_prefixPSet, Finset.mem_union, mem_levelSet]
  constructor
  · intro hJ
    by_cases hprev : J.1 ⊆ T.level k.castSucc
    · exact Or.inl hprev
    · exact Or.inr ⟨hJ, hprev⟩
  · rintro (hJ | ⟨hJ, _⟩)
    · exact hJ.trans (T.strictMono.monotone (Fin.castSucc_le_succ k))
    · exact hJ

theorem disjoint_prefixPSet_levelSet {n : ℕ} (T : Chain n) (k : Fin n) :
    Disjoint (prefixPSet T k.castSucc) (levelSet T k) := by
  rw [Finset.disjoint_left]
  intro J h1 h2
  exact (mem_levelSet.1 h2).2 (mem_prefixPSet.1 h1)

theorem pairwiseDisjoint_levelSet {n : ℕ} (T : Chain n) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (levelSet T) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · intro J hJi hJj
    have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.2 hlt
    exact (mem_levelSet.1 hJj).2
      ((mem_levelSet.1 hJi).1.trans (T.strictMono.monotone hle))
  · exact absurd rfl hij
  · intro J hJi hJj
    have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.2 hgt
    exact (mem_levelSet.1 hJi).2
      ((mem_levelSet.1 hJj).1.trans (T.strictMono.monotone hle))

theorem exists_unique_mem_levelSet {n : ℕ} (T : Chain n) (J : PSet n) :
    ∃! k : Fin n, J ∈ levelSet T k := by
  classical
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    have hcard := Finset.card_le_univ J.1
    rw [Fintype.card_fin] at hcard
    exact absurd (Finset.card_pos.2 J.2) (by omega)
  let s : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ J.1 ⊆ T.level k.succ
  have hs : s.Nonempty := by
    let klast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
    have hklast : klast.succ = Fin.last n :=
      Fin.ext (by simp [klast]; omega)
    refine ⟨klast, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hklast, T.level_last]
    exact Finset.subset_univ _
  let k0 : Fin n := s.min' hs
  have hk0_mem : k0 ∈ s := Finset.min'_mem s hs
  have hk0_sub : J.1 ⊆ T.level k0.succ := (Finset.mem_filter.1 hk0_mem).2
  have hk0_not : ¬ J.1 ⊆ T.level k0.castSucc := by
    by_cases hk0_zero : k0.1 = 0
    · have hk0_eq : k0.castSucc = 0 := Fin.ext hk0_zero
      rw [hk0_eq, T.level_zero, Finset.subset_empty]
      exact J.2.ne_empty
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0_zero
      let k' : Fin n := ⟨m, by omega⟩
      have hk'_lt : k' < k0 := Fin.lt_def.2 (by simp [k', hm])
      have hk'_succ : k'.succ = k0.castSucc := Fin.ext (by simp [k', hm])
      intro hsub
      have hk'_mem : k' ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'_succ ▸ hsub⟩
      exact (Finset.min'_le s k' hk'_mem).not_gt hk'_lt
  refine ⟨k0, mem_levelSet.2 ⟨hk0_sub, hk0_not⟩, ?_⟩
  intro k hk
  by_contra hne
  exact Finset.disjoint_left.1
    (pairwiseDisjoint_levelSet T (Set.mem_univ k) (Set.mem_univ k0) hne)
    hk (mem_levelSet.2 ⟨hk0_sub, hk0_not⟩)

/-- Unique level `k_J(T)` such that `J ∈ T_{k_J(T)}`. -/
noncomputable def levelIndex {n : ℕ} (T : Chain n) (J : PSet n) : Fin n :=
  Classical.choose (exists_unique_mem_levelSet T J)

theorem levelIndex_spec {n : ℕ} (T : Chain n) (J : PSet n) :
    J ∈ levelSet T (levelIndex T J) :=
  (Classical.choose_spec (exists_unique_mem_levelSet T J)).1

theorem levelIndex_eq_iff {n : ℕ} (T : Chain n) (J : PSet n) (k : Fin n) :
    levelIndex T J = k ↔ J ∈ levelSet T k := by
  constructor
  · rintro rfl; exact levelIndex_spec T J
  · intro hk
    exact ((Classical.choose_spec (exists_unique_mem_levelSet T J)).2 k hk).symm

theorem card_levelSet {n : ℕ} (T : Chain n) (k : Fin n) :
    (levelSet T k).card = 2 ^ k.1 := by
  have h1 : (prefixPSet T k.succ).card = (prefixPSet T k.castSucc).card + (levelSet T k).card := by
    rw [prefixPSet_succ, Finset.card_union_of_disjoint (disjoint_prefixPSet_levelSet T k)]
  have h2 : (prefixPSet T k.succ).card = 2 ^ (k.1 + 1) - 1 := by
    rw [prefixPSet_def, card_subPSet, T.card_level]; rfl
  have h3 : (prefixPSet T k.castSucc).card = 2 ^ k.1 - 1 := by
    rw [prefixPSet_def, card_subPSet, T.card_level]; rfl
  have hpow : 1 ≤ 2 ^ k.1 := Nat.one_le_two_pow
  omega

end Combinatorics

/-! ### 2. Marginals and coordinate splits on `ProbabilityMeasure` -/

section Marginals

variable {ι : Type*} {S : Type*}

/-- Projection from `ι → S` onto the coordinates in `B : Finset ι`. -/
def coordProj (B : Finset ι) (x : ι → S) : B → S := fun i ↦ x i.1

theorem coordProj_def (B : Finset ι) : coordProj (S := S) B = fun x i ↦ x i.1 := by rfl

@[simp]
theorem coordProj_apply (B : Finset ι) (x : ι → S) (i : B) : coordProj B x i = x i.1 := by rfl

theorem continuous_coordProj [TopologicalSpace S] (B : Finset ι) :
    Continuous (coordProj (S := S) B) :=
  continuous_pi fun i ↦ continuous_apply i.1

theorem measurable_coordProj [MeasurableSpace S] (B : Finset ι) :
    Measurable (coordProj (S := S) B) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

/-- Marginal `\nu^{(B)}` of a probability measure `\nu` on `ι → S`. -/
def marginal [MeasurableSpace S] (ν : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    ProbabilityMeasure (B → S) :=
  ν.map (coordProj B)

theorem marginal_def [MeasurableSpace S] (ν : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    marginal ν B = ν.map (coordProj B) := by rfl

@[simp]
theorem toMeasure_marginal [MeasurableSpace S] (ν : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    (marginal ν B : Measure (B → S)) = (ν : Measure (ι → S)).map (coordProj B) := by
  rw [marginal_def, ProbabilityMeasure.toMeasure_map]

theorem continuous_marginal [Finite ι] [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (B : Finset ι) :
    Continuous (fun ν : ProbabilityMeasure (ι → S) ↦ marginal ν B) := by
  simpa only [marginal_def] using ProbabilityMeasure.continuous_map (continuous_coordProj B)

/-- Marginal `\nu^{(\mathcal{P}_J)}` on the sub-coordinates indexed by `J : Finset (Fin n)`. -/
def psetMarginal {n : ℕ} [MeasurableSpace S] (ν : ProbabilityMeasure (PSet n → S))
    (J : Finset (Fin n)) : ProbabilityMeasure (subPSet J → S) :=
  marginal ν (subPSet J)

theorem psetMarginal_def {n : ℕ} [MeasurableSpace S] (ν : ProbabilityMeasure (PSet n → S))
    (J : Finset (Fin n)) : psetMarginal ν J = marginal ν (subPSet J) := by rfl

@[simp]
theorem toMeasure_psetMarginal {n : ℕ} [MeasurableSpace S]
    (ν : ProbabilityMeasure (PSet n → S)) (J : Finset (Fin n)) :
    (psetMarginal ν J : Measure (subPSet J → S)) =
      (ν : Measure (PSet n → S)).map (coordProj (subPSet J)) := by
  rw [psetMarginal_def, toMeasure_marginal]

/-- Product measure `\bigotimes_{J \in \mathcal{P}_n} \mu_J` on `PSet n → S`. -/
def productPSet {n : ℕ} [MeasurableSpace S] (μ : PSet n → ProbabilityMeasure S) :
    ProbabilityMeasure (PSet n → S) :=
  ProbabilityMeasure.pi μ

theorem productPSet_def {n : ℕ} [MeasurableSpace S] (μ : PSet n → ProbabilityMeasure S) :
    productPSet μ = ProbabilityMeasure.pi μ := by rfl

@[simp]
theorem toMeasure_productPSet {n : ℕ} [MeasurableSpace S] (μ : PSet n → ProbabilityMeasure S) :
    (productPSet μ : Measure (PSet n → S)) = Measure.pi fun J ↦ (μ J : Measure S) := by
  rw [productPSet_def, ProbabilityMeasure.toMeasure_pi]

section Split

variable [Fintype ι] [DecidableEq ι]

/-- Canonical equivalence splitting `ι → S` along `B` and `Bᶜ`. -/
def coordSplitEquiv (B : Finset ι) : (ι → S) ≃ (B → S) × (↥Bᶜ → S) where
  toFun x := (coordProj B x, coordProj Bᶜ x)
  invFun p i := if hi : i ∈ B then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.2 hi⟩
  left_inv x := funext fun i ↦ by
    by_cases hi : i ∈ B <;> simp [hi]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hi : ¬ i.1 ∈ B := Finset.mem_compl.1 i.2
      simp [hi]

@[simp]
theorem coordSplitEquiv_apply (B : Finset ι) (x : ι → S) :
    coordSplitEquiv B x = (coordProj B x, coordProj Bᶜ x) := by rfl

@[simp]
theorem coordSplitEquiv_symm_apply_mem (B : Finset ι) (p : (B → S) × (↥Bᶜ → S))
    {i : ι} (hi : i ∈ B) : (coordSplitEquiv B).symm p i = p.1 ⟨i, hi⟩ := by
  simp [coordSplitEquiv, hi]

@[simp]
theorem coordSplitEquiv_symm_apply_not_mem (B : Finset ι) (p : (B → S) × (↥Bᶜ → S))
    {i : ι} (hi : i ∉ B) :
    (coordSplitEquiv B).symm p i = p.2 ⟨i, Finset.mem_compl.2 hi⟩ := by
  simp [coordSplitEquiv, hi]

theorem continuous_coordSplitEquiv [TopologicalSpace S] (B : Finset ι) :
    Continuous (coordSplitEquiv (S := S) B) :=
  (continuous_coordProj B).prodMk (continuous_coordProj Bᶜ)

theorem continuous_coordSplitEquiv_symm [TopologicalSpace S] (B : Finset ι) :
    Continuous (coordSplitEquiv (S := S) B).symm := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ B
  · have hfn : (fun p : (B → S) × (↥Bᶜ → S) ↦ (coordSplitEquiv (S := S) B).symm p i) =
        (fun q : B → S ↦ q ⟨i, hi⟩) ∘ Prod.fst := by
      ext p; simp [coordSplitEquiv, hi]
    rw [hfn]
    exact (continuous_apply (⟨i, hi⟩ : B)).comp continuous_fst
  · have hfn : (fun p : (B → S) × (↥Bᶜ → S) ↦ (coordSplitEquiv (S := S) B).symm p i) =
        (fun q : ↥Bᶜ → S ↦ q ⟨i, Finset.mem_compl.2 hi⟩) ∘ Prod.snd := by
      ext p; simp [coordSplitEquiv, hi]
    rw [hfn]
    exact (continuous_apply (⟨i, Finset.mem_compl.2 hi⟩ : ↥Bᶜ)).comp continuous_snd

/-- Homeomorphism version of `coordSplitEquiv` on topological spaces. -/
def coordSplitHomeomorph [TopologicalSpace S] (B : Finset ι) :
    (ι → S) ≃ₜ (B → S) × (↥Bᶜ → S) where
  toEquiv := coordSplitEquiv B
  continuous_toFun := continuous_coordSplitEquiv B
  continuous_invFun := continuous_coordSplitEquiv_symm B

@[simp]
theorem coordSplitHomeomorph_apply [TopologicalSpace S] (B : Finset ι) (x : ι → S) :
    coordSplitHomeomorph B x = coordSplitEquiv B x := by rfl

@[simp]
theorem coordSplitHomeomorph_symm_apply [TopologicalSpace S] (B : Finset ι)
    (p : (B → S) × (↥Bᶜ → S)) :
    (coordSplitHomeomorph B).symm p = (coordSplitEquiv B).symm p := by rfl

/-- Measurable equivalence version of `coordSplitEquiv`. -/
def coordSplitMeasurableEquiv [MeasurableSpace S] (B : Finset ι) :
    (ι → S) ≃ᵐ (B → S) × (↥Bᶜ → S) where
  toEquiv := coordSplitEquiv B
  measurable_toFun := (measurable_coordProj B).prodMk (measurable_coordProj Bᶜ)
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ B
    · have hfn : (fun p : (B → S) × (↥Bᶜ → S) ↦ (coordSplitEquiv (S := S) B).symm p i) =
          (fun q : B → S ↦ q ⟨i, hi⟩) ∘ Prod.fst := by
        ext p; simp [coordSplitEquiv, hi]
      rw [hfn]
      exact (measurable_pi_apply (⟨i, hi⟩ : B)).comp measurable_fst
    · have hfn : (fun p : (B → S) × (↥Bᶜ → S) ↦ (coordSplitEquiv (S := S) B).symm p i) =
          (fun q : ↥Bᶜ → S ↦ q ⟨i, Finset.mem_compl.2 hi⟩) ∘ Prod.snd := by
        ext p; simp [coordSplitEquiv, hi]
      rw [hfn]
      exact (measurable_pi_apply (⟨i, Finset.mem_compl.2 hi⟩ : ↥Bᶜ)).comp measurable_snd

@[simp]
theorem coordSplitMeasurableEquiv_apply [MeasurableSpace S] (B : Finset ι) (x : ι → S) :
    coordSplitMeasurableEquiv B x = coordSplitEquiv B x := by rfl

@[simp]
theorem coordSplitMeasurableEquiv_symm_apply [MeasurableSpace S] (B : Finset ι)
    (p : (B → S) × (↥Bᶜ → S)) :
    (coordSplitMeasurableEquiv B).symm p = (coordSplitEquiv B).symm p := by rfl

/-- Semidirect product `\nu^{(B)} \otimes \mu^{(B^c)}` assembled back on `ι → S`. -/
def marginalProd [MeasurableSpace S] (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    ProbabilityMeasure (ι → S) :=
  ((marginal ν B).prod (marginal μ Bᶜ)).map (coordSplitEquiv B).symm

theorem marginalProd_def [MeasurableSpace S] (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    marginalProd ν μ B =
      ((marginal ν B).prod (marginal μ Bᶜ)).map (coordSplitEquiv B).symm := by
  rfl

theorem toMeasure_marginalProd [MeasurableSpace S] (ν μ : ProbabilityMeasure (ι → S))
    (B : Finset ι) :
    (marginalProd ν μ B : Measure (ι → S)) =
      ((marginal ν B : Measure (B → S)).prod (marginal μ Bᶜ : Measure (↥Bᶜ → S))).map
        (coordSplitEquiv B).symm := by
  rw [marginalProd_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]

theorem continuous_marginalProd [TopologicalSpace S] [SecondCountableTopology S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    Continuous (fun ν : ProbabilityMeasure (ι → S) ↦ marginalProd ν μ B) := by
  have h1 : Continuous (fun ν : ProbabilityMeasure (ι → S) ↦ (marginal ν B, marginal μ Bᶜ)) :=
    (continuous_marginal B).prodMk continuous_const
  have h2 : Continuous (fun p : ProbabilityMeasure (B → S) × ProbabilityMeasure (↥Bᶜ → S) ↦
      p.1.prod p.2) :=
    ProbabilityMeasure.continuous_prod
  have h3 : Continuous (fun ρ : ProbabilityMeasure ((B → S) × (↥Bᶜ → S)) ↦
      ρ.map (coordSplitEquiv B).symm) :=
    ProbabilityMeasure.continuous_map (continuous_coordSplitEquiv_symm B)
  simpa only [marginalProd_def, Function.comp_def] using h3.comp (h2.comp h1)

end Split

end Marginals

/-! ### 3. Nonhierarchical and hierarchical Perceptron GREM models -/

section Models

/-- Spin configurations `\alpha = (\alpha_1, \dots, \alpha_n)` for volume `N = n * M`. -/
abbrev Config (n M : ℕ) : Type := Fin n → Fin (2 ^ M)

theorem card_config (n M : ℕ) : Fintype.card (Config n M) = 2 ^ (n * M) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Spin restriction `\alpha_J = (\alpha_j)_{j \in J}` embedded into `(j : J) → ℕ`. -/
def restrictSpin {n M : ℕ} (α : Config n M) (J : PSet n) : (j : J.1) → ℕ :=
  fun j ↦ (α j.1).1

theorem restrictSpin_def {n M : ℕ} (α : Config n M) (J : PSet n) :
    restrictSpin α J = fun j ↦ (α j.1).1 := by rfl

@[simp]
theorem restrictSpin_apply {n M : ℕ} (α : Config n M) (J : PSet n) (j : J.1) :
    restrictSpin α J j = (α j.1).1 := by rfl

/-- Disorder vector `X_{\alpha, i} = (X^J_{\alpha_J, i})_{J \in \mathcal{P}_n}`. -/
def disorderVec {n : ℕ} {S Ω : Type*}
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) : PSet n → S :=
  fun J ↦ X J (restrictSpin α J) i ω

theorem disorderVec_def {n : ℕ} {S Ω : Type*}
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) :
    disorderVec X α i ω = fun J ↦ X J (restrictSpin α J) i ω := by rfl

@[simp]
theorem disorderVec_apply {n : ℕ} {S Ω : Type*}
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) (J : PSet n) :
    disorderVec X α i ω J = X J (restrictSpin α J) i ω := by rfl

/-- Empirical distribution `L_{N, \alpha}` for volume `N = n * M` (`0 < n`, `0 < M`). -/
def empMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (α : Config n M) (ω : Ω) : ProbabilityMeasure (PSet n → S) :=
  TauCeti.Probability.empiricalMeasure (fun i ↦ disorderVec X α i ω) (n * M - 1)

theorem empMeasure_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (α : Config n M) (ω : Ω) :
    empMeasure X M α ω =
      TauCeti.Probability.empiricalMeasure (fun i ↦ disorderVec X α i ω) (n * M - 1) := by rfl

/-- Nonhierarchical Hamiltonian `H_N(\alpha) = \sum_{i=0}^{N-1} \phi(X_{\alpha, i})`
for `N = n * M`. -/
def hamiltonian {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n * M), φ (disorderVec X α i ω)

theorem hamiltonian_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) :
    hamiltonian X M φ α ω = ∑ i ∈ Finset.range (n * M), φ (disorderVec X α i ω) := by rfl

theorem hamiltonian_eq_mul_integral {n : ℕ} {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [SecondCountableTopology S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (hn : 0 < n) (hM : 0 < M) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) :
    hamiltonian X M φ α ω =
      (n * M : ℝ) * ∫ x, φ x ∂(empMeasure X M α ω : Measure (PSet n → S)) := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.mul_pos hn hM)
  rw [empMeasure_def, TauCeti.Probability.integral_empiricalMeasure
    (φ.continuous.stronglyMeasurable), smul_eq_mul, hN, hamiltonian_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  push_cast
  field_simp

/-- Partition function `Z_N(\phi) = 2^{-N} \sum_\alpha \exp(H_N(\alpha))` for `N = n * M`. -/
def partitionFunction {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (-(n * M : ℤ)) * ∑ α : Config n M, Real.exp (hamiltonian X M φ α ω)

theorem partitionFunction_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    partitionFunction X M φ ω =
      (2 : ℝ) ^ (-(n * M : ℤ)) * ∑ α : Config n M, Real.exp (hamiltonian X M φ α ω) := by rfl

theorem partitionFunction_pos {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    0 < partitionFunction X M φ ω := by
  rw [partitionFunction_def]
  refine mul_pos (zpow_pos (by norm_num) _) ?_
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Finite-volume free energy `F_N(\phi) = N^{-1} \log Z_N(\phi)` for `N = n * M`. -/
def freeEnergy {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) : ℝ :=
  ((n * M : ℝ)⁻¹) * Real.log (partitionFunction X M φ ω)

theorem freeEnergy_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    freeEnergy X M φ ω = ((n * M : ℝ)⁻¹) * Real.log (partitionFunction X M φ ω) := by rfl

/-- Counting random variable `M_N(U) = \# \{ \alpha : L_{N, \alpha} \in U \}`. -/
def countEmpirical {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun α : Config n M ↦ empMeasure X M α ω ∈ U).card

theorem countEmpirical_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    countEmpirical X M U ω =
      (let _ := Classical.decPred (fun α : Config n M ↦ empMeasure X M α ω ∈ U)
       (Finset.univ.filter fun α : Config n M ↦ empMeasure X M α ω ∈ U).card) := by
  classical
  rfl

/-- Coarse-grained disorder vector `Y^T_{\alpha, i}` for a chain `T : Chain n`. -/
def chainDisorderVec {n : ℕ} {S Ω : Type*} (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) : PSet n → S :=
  fun J ↦ Y J (fun k ↦ (α k.1).1) i ω

theorem chainDisorderVec_def {n : ℕ} {S Ω : Type*} (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) :
    chainDisorderVec T Y α i ω = fun J ↦ Y J (fun k ↦ (α k.1).1) i ω := by rfl

@[simp]
theorem chainDisorderVec_apply {n : ℕ} {S Ω : Type*} (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (α : Config n M) (i : ℕ) (ω : Ω) (J : PSet n) :
    chainDisorderVec T Y α i ω J = Y J (fun k ↦ (α k.1).1) i ω := by rfl

/-- Coarse-grained empirical measure `L^T_{N, \alpha}` for `N = n * M`. -/
def chainEmpMeasure {n : ℕ} {S Ω : Type*} [MeasurableSpace S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (α : Config n M) (ω : Ω) : ProbabilityMeasure (PSet n → S) :=
  TauCeti.Probability.empiricalMeasure (fun i ↦ chainDisorderVec T Y α i ω) (n * M - 1)

theorem chainEmpMeasure_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (α : Config n M) (ω : Ω) :
    chainEmpMeasure T Y M α ω =
      TauCeti.Probability.empiricalMeasure (fun i ↦ chainDisorderVec T Y α i ω) (n * M - 1) := by
  rfl

/-- Coarse-grained Perceptron GREM Hamiltonian `H^T_N(\alpha)` for `N = n * M`. -/
def chainHamiltonian {n : ℕ} {S Ω : Type*} [TopologicalSpace S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n * M), φ (chainDisorderVec T Y α i ω)

theorem chainHamiltonian_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) :
    chainHamiltonian T Y M φ α ω =
      ∑ i ∈ Finset.range (n * M), φ (chainDisorderVec T Y α i ω) := by rfl

theorem chainHamiltonian_eq_mul_integral {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    {M : ℕ} (hn : 0 < n) (hM : 0 < M) (φ : (PSet n → S) →ᵇ ℝ) (α : Config n M) (ω : Ω) :
    chainHamiltonian T Y M φ α ω =
      (n * M : ℝ) * ∫ x, φ x ∂(chainEmpMeasure T Y M α ω : Measure (PSet n → S)) := by
  have hN : n * M - 1 + 1 = n * M := Nat.sub_add_cancel (Nat.mul_pos hn hM)
  rw [chainEmpMeasure_def, TauCeti.Probability.integral_empiricalMeasure
    (φ.continuous.stronglyMeasurable), smul_eq_mul, hN, chainHamiltonian_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  push_cast
  field_simp

/-- Coarse-grained partition function `Z^T_N(\phi) = 2^{-N} \sum_\alpha \exp(H^T_N(\alpha))`. -/
def chainPartitionFunction {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (-(n * M : ℤ)) * ∑ α : Config n M, Real.exp (chainHamiltonian T Y M φ α ω)

theorem chainPartitionFunction_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    chainPartitionFunction T Y M φ ω =
      (2 : ℝ) ^ (-(n * M : ℤ)) * ∑ α : Config n M, Real.exp (chainHamiltonian T Y M φ α ω) := by
  rfl

theorem chainPartitionFunction_pos {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    0 < chainPartitionFunction T Y M φ ω := by
  rw [chainPartitionFunction_def]
  refine mul_pos (zpow_pos (by norm_num) _) ?_
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Coarse-grained finite-volume free energy `F^T_N(\phi) = N^{-1} \log Z^T_N(\phi)`. -/
def chainFreeEnergy {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) : ℝ :=
  ((n * M : ℝ)⁻¹) * Real.log (chainPartitionFunction T Y M φ ω)

theorem chainFreeEnergy_def {n : ℕ} {S Ω : Type*} [TopologicalSpace S]
    (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (φ : (PSet n → S) →ᵇ ℝ) (ω : Ω) :
    chainFreeEnergy T Y M φ ω = ((n * M : ℝ)⁻¹) * Real.log (chainPartitionFunction T Y M φ ω) := by
  rfl

end Models

end Papers.arxiv_2106_07279
