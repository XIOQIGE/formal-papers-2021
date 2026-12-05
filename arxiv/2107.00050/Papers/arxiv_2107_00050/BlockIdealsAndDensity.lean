module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manoranjan Singha, Sima Roy, "Compactness
   with ideals", arXiv:2107.00050v1, https://arxiv.org/abs/2107.00050. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2107_00050.Defs

/-!
# Concrete Block Ideals, Asymptotic Density Zero, and Product Counterexample

This module formalizes the concrete ideal constructions, shrinking-condition witnesses and
counterexamples, and the infinite-product $\mathcal{I}^*$-convergence counterexample from
Manoranjan Singha and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **Infinite partitions of `ℕ` and concrete block ideals** (`Papers.arxiv_2107_00050`):
  `IsInfiniteNatPartition`, `natUnpairPartition`, `isInfiniteNatPartition_natUnpairPartition`,
  `finiteBlockIdeal`, `IsInfiniteNatPartition.isAdmissible_finiteBlockIdeal`,
  `instIsAdmissibleFiniteBlockIdealNatUnpair`,
  `IsInfiniteNatPartition.hasShrinkingCondA_finiteBlockIdeal`, `infiniteBlockIdeal`,
  `mem_infiniteBlockIdeal_iff_paper`, `IsInfiniteNatPartition.block_mem_infiniteBlockIdeal`,
  `IsInfiniteNatPartition.isAdmissible_infiniteBlockIdeal`,
  `instIsAdmissibleInfiniteBlockIdealNatUnpair`,
  `IsInfiniteNatPartition.hasShrinkingCondB_infiniteBlockIdeal`,
  `IsInfiniteNatPartition.not_hasShrinkingCondA_infiniteBlockIdeal`.
- **Asymptotic density zero ideal $\mathcal{I}_d$**: `asymptoticDensityZero`,
  `mem_asymptoticDensityZero_of_forall_pos`, `mem_asymptoticDensityZero_iff_tendsto_Iic`,
  `mem_asymptoticDensityZero_iff_tendsto_Icc`, `instIsAdmissibleAsymptoticDensityZero`,
  `not_hasShrinkingCondB_asymptoticDensityZero`, `not_hasShrinkingCondA_asymptoticDensityZero`.
- **Infinite-product $\mathcal{I}^*$-convergence counterexample**: `blockIndicatorSeq`,
  `erratum_product_tendstoStar_counterexample`, `not_tendstoStar_pi_of_forall_coord_natUnpair`.

## Source correspondence

- `main.tex`:
  - Section 2, Example 2.17 (block ideal $\mathcal{I}_1$):
    `IsInfiniteNatPartition`, `infiniteBlockIdeal`, `mem_infiniteBlockIdeal_iff_paper`.
  - Section 2, Example 2.20 (asymptotic density zero ideal $\mathcal{I}_d$):
    `asymptoticDensityZero`, `mem_asymptoticDensityZero_iff_tendsto_Iic`,
    `mem_asymptoticDensityZero_iff_tendsto_Icc`.
  - Section 2, Theorem 2.25 (infinite-product sufficiency counterexample):
    `blockIndicatorSeq`, `erratum_product_tendstoStar_counterexample`,
    `not_tendstoStar_pi_of_forall_coord_natUnpair`.
  - Section 3, Example 3.2 (witness for shrinking condition (A)):
    `finiteBlockIdeal`, `IsInfiniteNatPartition.isAdmissible_finiteBlockIdeal`,
    `IsInfiniteNatPartition.hasShrinkingCondA_finiteBlockIdeal`.
  - Section 3, Example 3.4 and Example 3.10 ($\mathcal{I}_1$ satisfies shrinking condition (B)
    and fails shrinking condition (A)):
    `IsInfiniteNatPartition.hasShrinkingCondB_infiniteBlockIdeal`,
    `IsInfiniteNatPartition.not_hasShrinkingCondA_infiniteBlockIdeal`.
  - Section 3, Example 3.5 ($\mathcal{I}_d$ satisfies neither shrinking condition (A) nor (B)):
    `instIsAdmissibleAsymptoticDensityZero`, `not_hasShrinkingCondB_asymptoticDensityZero`,
    `not_hasShrinkingCondA_asymptoticDensityZero`.

## Formalization notes

- **Scope refinement for Theorem 2.25**: The paper states without proof that a sequence in an
  arbitrary product $\prod_{\lambda \in \Lambda} X_\lambda$ $\mathcal{I}^*$-converges to $x$ if
  and only if every coordinate projection $\mathcal{I}^*$-converges to $\pi_\lambda(x)$. While
  necessity holds unconditionally and sufficiency holds when $\Lambda$ is finite or
  $\mathcal{I} = \mathrm{cofinal}\,\mathbb{N}$, sufficiency fails for infinite index sets
  $\Lambda$ over admissible ideals lacking the $\mathrm{AP}$ (pseudo-intersection) property—even
  for ideals satisfying shrinking condition (A) such as `finiteBlockIdeal Δ` (Example 3.2), where
  the same block-indicator sequence refutes Theorem 2.25. Note that for any admissible ideal
  $\mathcal{I}$ on $\mathbb{N}$, the dual filter $\mathcal{F}(\mathcal{I})$ is never closed under
  countable intersections ($\bigcap_{n \in \mathbb{N}} (\mathbb{N} \setminus \{n\}) = \emptyset
  \notin \mathcal{F}(\mathcal{I})$); combining countably many coordinate witnesses requires a
  pseudo-intersection (the $\mathrm{AP}$ property). For
  $\mathcal{I}_1 = \mathrm{infiniteBlockIdeal}\ \Delta$ and
  $s_n(j) = \mathbf{1}_{n \in \Delta_j}$ in $\{0, 1\}^{\mathbb{N}}$, each coordinate
  $\mathcal{I}_1^*$-converges to $0$ on $\mathbb{N} \setminus \Delta_j \in
  \mathcal{F}(\mathcal{I}_1)$, whereas any $M \in \mathcal{F}(\mathcal{I}_1)$ meets at least one
  block $\Delta_{j_0}$ in an infinite set so $(s_n)_{n \in M}$ cannot converge to the zero
  sequence (`erratum_product_tendstoStar_counterexample`,
  `not_tendstoStar_pi_of_forall_coord_natUnpair`).
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

private lemma biUnion_finset_mem_ideal {α ι : Type*} (I : Order.Ideal (Set α)) (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, f i ∈ I) : (⋃ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), f i) = ∅ by simp, ← Set.bot_eq_empty]
    exact I.bot_mem
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact I.sup_mem (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_gt_of_infinite {A : Set ℕ} (hA : A.Infinite) (N : ℕ) : ∃ n ∈ A, N < n := by
  obtain ⟨n, hn⟩ := (hA.sdiff (Set.finite_Iic N)).nonempty
  exact ⟨n, hn.1, not_le.mp hn.2⟩

private lemma exists_strictMono_mem_of_infinite {S : ℕ → Set ℕ} (hS : ∀ i, (S i).Infinite) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ i, j i ∈ S i := by
  classical
  let j : ℕ → ℕ := Nat.rec (hS 0).nonempty.choose fun i prev ↦
    (exists_gt_of_infinite (hS (i + 1)) prev).choose
  have hj_mem : ∀ i, j i ∈ S i := fun i ↦ by
    cases i with
    | zero => exact (hS 0).nonempty.choose_spec
    | succ i => exact (exists_gt_of_infinite (hS (i + 1)) (j i)).choose_spec.1
  have hj_lt : ∀ i, j i < j (i + 1) := fun i ↦
    (exists_gt_of_infinite (hS (i + 1)) (j i)).choose_spec.2
  exact ⟨j, strictMono_nat_of_lt_succ hj_lt, hj_mem⟩

private lemma not_infinite_inter_of_tendsto_atTop_subtype {X : Type*} [TopologicalSpace X]
    {P S : Set ℕ} {f : ℕ → X} {ξ : X} {U : Set X} (hU : U ∈ 𝓝 ξ)
    (hlim : Filter.Tendsto (fun k : P ↦ f k.1) Filter.atTop (𝓝 ξ))
    (hout : ∀ n ∈ P ∩ S, f n ∉ U) : ¬ (P ∩ S).Infinite := by
  intro hinf
  obtain ⟨m₀, hm₀P, _⟩ := hinf.nonempty
  have : Nonempty P := ⟨⟨m₀, hm₀P⟩⟩
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hlim hU)
  obtain ⟨n, hnPS, hlt⟩ := exists_gt_of_infinite hinf N.1
  exact hout n hnPS (hN ⟨n, hnPS.1⟩ hlt.le)

/-! ### Infinite decompositions of `ℕ` and concrete block ideals -/

/-- A countable family `Δ : ℕ → Set ℕ` is an *infinite partition of `ℕ`* if each block `Δ j` is
infinite, distinct blocks are disjoint, and `(⋃ j, Δ j) = Set.univ`. -/
def IsInfiniteNatPartition (Δ : ℕ → Set ℕ) : Prop :=
  (∀ j, (Δ j).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j)) ∧ (⋃ j, Δ j) = Set.univ

/-- Definitional unfolding of `IsInfiniteNatPartition`. -/
theorem isInfiniteNatPartition_def (Δ : ℕ → Set ℕ) :
    IsInfiniteNatPartition Δ ↔
      (∀ j, (Δ j).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j)) ∧
        (⋃ j, Δ j) = Set.univ := by
  rfl

/-- Characterization of `IsInfiniteNatPartition`. -/
@[simp, grind =]
theorem isInfiniteNatPartition_iff {Δ : ℕ → Set ℕ} :
    IsInfiniteNatPartition Δ ↔
      (∀ j, (Δ j).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j)) ∧
        (⋃ j, Δ j) = Set.univ :=
  Iff.rfl

/-- Every block `Δ j` of an infinite partition of `ℕ` is infinite. -/
theorem IsInfiniteNatPartition.infinite {Δ : ℕ → Set ℕ} (hΔ : IsInfiniteNatPartition Δ) (j : ℕ) :
    (Δ j).Infinite :=
  hΔ.1 j

/-- Distinct blocks of an infinite partition of `ℕ` are disjoint. -/
theorem IsInfiniteNatPartition.pairwise_disjoint {Δ : ℕ → Set ℕ} (hΔ : IsInfiniteNatPartition Δ) :
    Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j)) :=
  hΔ.2.1

/-- The blocks of an infinite partition of `ℕ` cover `Set.univ`. -/
theorem IsInfiniteNatPartition.iUnion_eq_univ {Δ : ℕ → Set ℕ} (hΔ : IsInfiniteNatPartition Δ) :
    (⋃ j, Δ j) = Set.univ :=
  hΔ.2.2

/-- Every natural number belongs to some block of `Δ`. -/
theorem IsInfiniteNatPartition.exists_mem {Δ : ℕ → Set ℕ} (hΔ : IsInfiniteNatPartition Δ)
    (n : ℕ) : ∃ j : ℕ, n ∈ Δ j :=
  Set.mem_iUnion.mp (hΔ.iUnion_eq_univ.symm ▸ Set.mem_univ n)

/-- Blocks of an infinite partition of `ℕ` containing a common element have equal indices. -/
theorem IsInfiniteNatPartition.eq_of_mem {Δ : ℕ → Set ℕ} (hΔ : IsInfiniteNatPartition Δ)
    {i j n : ℕ} (hi : n ∈ Δ i) (hj : n ∈ Δ j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hΔ.pairwise_disjoint hne) hi hj

/-- Concrete infinite partition of `ℕ` defined by the first coordinate of `Nat.unpair`. -/
def natUnpairPartition (j : ℕ) : Set ℕ := {n : ℕ | n.unpair.1 = j}

/-- Definitional formula for `natUnpairPartition`. -/
theorem natUnpairPartition_def (j : ℕ) : natUnpairPartition j = {n : ℕ | n.unpair.1 = j} := by
  rfl

/-- Membership characterization for `natUnpairPartition`. -/
@[simp, grind =]
theorem mem_natUnpairPartition_iff {j n : ℕ} :
    n ∈ natUnpairPartition j ↔ n.unpair.1 = j :=
  Iff.rfl

/-- Computable decidability of membership in `natUnpairPartition j`. -/
scoped instance instDecidableMemNatUnpairPartition (j n : ℕ) :
    Decidable (n ∈ natUnpairPartition j) :=
  decidable_of_iff (n.unpair.1 = j) mem_natUnpairPartition_iff.symm

/-- `natUnpairPartition` is an infinite partition of `ℕ`. -/
theorem isInfiniteNatPartition_natUnpairPartition :
    IsInfiniteNatPartition natUnpairPartition := by
  refine ⟨fun j ↦ ?_,
    fun i j hne ↦ Set.disjoint_left.mpr fun n hi hj ↦ hne (hi.symm.trans hj),
    Set.eq_univ_of_forall fun n ↦ Set.mem_iUnion.mpr ⟨n.unpair.1, rfl⟩⟩
  refine (Set.infinite_range_of_injective (f := Nat.pair j)
    fun a b hab ↦ (Nat.pair_eq_pair.mp hab).2).mono ?_
  rintro _ ⟨k, rfl⟩
  simp

/-- The order ideal of subsets `A : Set ℕ` meeting only finitely many blocks of `Δ : ℕ → Set ℕ`.
-/
def finiteBlockIdeal (Δ : ℕ → Set ℕ) : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | {j : ℕ | (A ∩ Δ j).Nonempty}.Finite}
  lower' A B hAB hB := hB.subset fun j hj ↦ hj.mono (Set.inter_subset_inter_left (Δ j) hAB)
  nonempty' := ⟨∅, by simp⟩
  directed' A hA B hB := by
    refine ⟨A ∪ B, (hA.union hB).subset fun j hj ↦ ?_, Set.subset_union_left,
      Set.subset_union_right⟩
    rcases hj with ⟨x, hxA | hxB, hxΔ⟩
    · exact Or.inl ⟨x, hxA, hxΔ⟩
    · exact Or.inr ⟨x, hxB, hxΔ⟩

/-- Definitional formula for the carrier of `finiteBlockIdeal`. -/
theorem finiteBlockIdeal_def (Δ : ℕ → Set ℕ) :
    ((finiteBlockIdeal Δ : Order.Ideal (Set ℕ)) : Set (Set ℕ)) =
      {A : Set ℕ | {j : ℕ | (A ∩ Δ j).Nonempty}.Finite} := by
  rfl

/-- Membership characterization for `finiteBlockIdeal`. -/
@[simp, grind =]
theorem mem_finiteBlockIdeal_iff {Δ : ℕ → Set ℕ} {A : Set ℕ} :
    A ∈ finiteBlockIdeal Δ ↔ {j : ℕ | (A ∩ Δ j).Nonempty}.Finite :=
  Iff.rfl

/-- For any infinite partition `Δ` of `ℕ`, `finiteBlockIdeal Δ` is admissible. -/
theorem IsInfiniteNatPartition.isAdmissible_finiteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) : IsAdmissible (finiteBlockIdeal Δ) := by
  rw [isAdmissible_nat_iff, Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ]
  refine ⟨fun huniv ↦ ?_, fun n ↦ ?_⟩
  · have hall : {j : ℕ | (Set.univ ∩ Δ j).Nonempty} = Set.univ :=
      Set.eq_univ_of_forall fun j ↦ by simpa using (hΔ.infinite j).nonempty
    exact Set.infinite_univ (hall ▸ mem_finiteBlockIdeal_iff.mp huniv)
  · obtain ⟨j₀, hj₀⟩ := hΔ.exists_mem n
    refine mem_finiteBlockIdeal_iff.mpr
      ((Set.finite_singleton j₀).subset fun j ⟨m, hm₁, hm₂⟩ ↦ ?_)
    rw [Set.mem_singleton_iff] at hm₁ ⊢
    exact hΔ.eq_of_mem (hm₁ ▸ hm₂) hj₀

/-- Concrete admissibility instance for `finiteBlockIdeal natUnpairPartition`. -/
instance instIsAdmissibleFiniteBlockIdealNatUnpair :
    IsAdmissible (finiteBlockIdeal natUnpairPartition) :=
  isInfiniteNatPartition_natUnpairPartition.isAdmissible_finiteBlockIdeal

/-- For any infinite partition `Δ` of `ℕ`, `finiteBlockIdeal Δ` satisfies shrinking condition
(A). -/
theorem IsInfiniteNatPartition.hasShrinkingCondA_finiteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) : HasShrinkingCondA (finiteBlockIdeal Δ) := by
  have hAdm := hΔ.isAdmissible_finiteBlockIdeal
  rw [hasShrinkingCondA_iff]
  intro A hA
  obtain ⟨j, hj_mono, hj_mem⟩ := exists_strictMono_mem_of_infinite fun i hfin ↦
    hA i (mem_finiteBlockIdeal_iff.mpr hfin)
  classical
  let x : ℕ → ℕ := fun i ↦ (hj_mem i).choose
  have hx : ∀ i, x i ∈ A i ∧ x i ∈ Δ (j i) := fun i ↦ (hj_mem i).choose_spec
  refine ⟨fun i ↦ {x i}, fun i ↦ ⟨hAdm.singleton_mem (x i), Set.finite_singleton (x i),
    Set.singleton_subset_iff.mpr (hx i).1⟩, fun hfin ↦ ?_⟩
  refine (Set.infinite_range_of_injective hj_mono.injective)
    ((mem_finiteBlockIdeal_iff.mp hfin).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, Set.mem_iUnion.mpr ⟨i, Set.mem_singleton (x i)⟩, (hx i).2⟩

/-- The order ideal $\mathcal{I}_1$ of subsets `A : Set ℕ` whose intersections `A ∩ Δ j` are
infinite for at most finitely many block indices `j : ℕ`. -/
def infiniteBlockIdeal (Δ : ℕ → Set ℕ) : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | {j : ℕ | (A ∩ Δ j).Infinite}.Finite}
  lower' A B hAB hB := hB.subset fun j hj ↦ hj.mono (Set.inter_subset_inter_left (Δ j) hAB)
  nonempty' := ⟨∅, by simp⟩
  directed' A hA B hB := by
    refine ⟨A ∪ B, (hA.union hB).subset fun j hj ↦ ?_, Set.subset_union_left,
      Set.subset_union_right⟩
    rwa [Set.mem_ofPred_eq, Set.union_inter_distrib_right, Set.infinite_union] at hj

/-- Definitional formula for the carrier of `infiniteBlockIdeal`. -/
theorem infiniteBlockIdeal_def (Δ : ℕ → Set ℕ) :
    ((infiniteBlockIdeal Δ : Order.Ideal (Set ℕ)) : Set (Set ℕ)) =
      {A : Set ℕ | {j : ℕ | (A ∩ Δ j).Infinite}.Finite} := by
  rfl

/-- Membership characterization for `infiniteBlockIdeal`. -/
@[simp, grind =]
theorem mem_infiniteBlockIdeal_iff {Δ : ℕ → Set ℕ} {A : Set ℕ} :
    A ∈ infiniteBlockIdeal Δ ↔ {j : ℕ | (A ∩ Δ j).Infinite}.Finite :=
  Iff.rfl

/-- Equivalence between `infiniteBlockIdeal Δ` and the union presentation
`{B | ∃ F : Finset ℕ, (∀ j ∈ F, (B ∩ Δ j).Infinite) ∧ (∀ j ∉ F, (B ∩ Δ j).Finite)} ∪
Order.Ideal.cofinal ℕ`. -/
theorem mem_infiniteBlockIdeal_iff_paper {Δ : ℕ → Set ℕ} {A : Set ℕ} :
    A ∈ infiniteBlockIdeal Δ ↔
      A ∈ ({B : Set ℕ | ∃ F : Finset ℕ,
          (∀ j ∈ F, (B ∩ Δ j).Infinite) ∧ ∀ j ∉ F, (B ∩ Δ j).Finite} ∪
        (Order.Ideal.cofinal ℕ : Set (Set ℕ))) := by
  classical
  rw [mem_infiniteBlockIdeal_iff, Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe,
    Order.Ideal.mem_cofinal_nat_iff]
  refine ⟨fun hfin ↦ Or.inl ⟨hfin.toFinset, fun j hj ↦ hfin.mem_toFinset.mp hj,
    fun j hj ↦ Set.not_infinite.mp fun hinf ↦ hj (hfin.mem_toFinset.mpr hinf)⟩, ?_⟩
  rintro (⟨F, _, hFout⟩ | hAfin)
  · exact F.finite_toSet.subset fun j hj ↦ Finset.mem_coe.mpr
      (by_contra fun hjF ↦ hj (hFout j hjF))
  · exact Set.finite_empty.subset fun j hj ↦ (hj (hAfin.subset Set.inter_subset_left)).elim

/-- Every single block `Δ i` of an infinite partition `Δ` belongs to `infiniteBlockIdeal Δ`. -/
theorem IsInfiniteNatPartition.block_mem_infiniteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) (i : ℕ) : Δ i ∈ infiniteBlockIdeal Δ := by
  rw [mem_infiniteBlockIdeal_iff]
  refine (Set.finite_singleton i).subset fun j hj ↦ Set.mem_singleton_iff.mpr ?_
  by_contra hji
  exact hj (by simp [(hΔ.pairwise_disjoint hji).symm.eq_bot])

/-- For any infinite partition `Δ` of `ℕ`, `infiniteBlockIdeal Δ` is admissible. -/
theorem IsInfiniteNatPartition.isAdmissible_infiniteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) : IsAdmissible (infiniteBlockIdeal Δ) := by
  rw [isAdmissible_nat_iff, Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ]
  refine ⟨fun huniv ↦ ?_, fun n ↦ mem_infiniteBlockIdeal_iff.mpr <|
    Set.finite_empty.subset fun j hj ↦
      (hj ((Set.finite_singleton n).subset Set.inter_subset_left)).elim⟩
  have hall : {j : ℕ | (Set.univ ∩ Δ j).Infinite} = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ by simpa using hΔ.infinite j
  exact Set.infinite_univ (hall ▸ mem_infiniteBlockIdeal_iff.mp huniv)

/-- Concrete admissibility instance for `infiniteBlockIdeal natUnpairPartition`. -/
instance instIsAdmissibleInfiniteBlockIdealNatUnpair :
    IsAdmissible (infiniteBlockIdeal natUnpairPartition) :=
  isInfiniteNatPartition_natUnpairPartition.isAdmissible_infiniteBlockIdeal

/-- For any infinite partition `Δ` of `ℕ`, `infiniteBlockIdeal Δ` satisfies shrinking condition
(B). -/
theorem IsInfiniteNatPartition.hasShrinkingCondB_infiniteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) : HasShrinkingCondB (infiniteBlockIdeal Δ) := by
  rw [hasShrinkingCondB_iff]
  intro A hA
  obtain ⟨j, hj_mono, hj_mem⟩ := exists_strictMono_mem_of_infinite fun i hfin ↦
    hA i (mem_infiniteBlockIdeal_iff.mpr hfin)
  refine ⟨fun i ↦ A i ∩ Δ (j i), fun i ↦ ⟨(infiniteBlockIdeal Δ).lower Set.inter_subset_right
    (hΔ.block_mem_infiniteBlockIdeal (j i)), Set.inter_subset_left⟩, fun hfin ↦ ?_⟩
  refine (Set.infinite_range_of_injective hj_mono.injective)
    ((mem_infiniteBlockIdeal_iff.mp hfin).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact (hj_mem i).mono fun n hn ↦ ⟨Set.mem_iUnion.mpr ⟨i, hn⟩, hn.2⟩

/-- For any infinite partition `Δ` of `ℕ`, `infiniteBlockIdeal Δ` does not satisfy shrinking
condition (A). -/
theorem IsInfiniteNatPartition.not_hasShrinkingCondA_infiniteBlockIdeal {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) : ¬ HasShrinkingCondA (infiniteBlockIdeal Δ) := by
  rw [hasShrinkingCondA_iff]
  intro hA
  let A : ℕ → Set ℕ := fun i ↦ ⋃ j ≥ i, Δ j
  have hA_notMem : ∀ i, A i ∉ infiniteBlockIdeal Δ := fun i hmem ↦
    (Set.Ici_infinite i) ((mem_infiniteBlockIdeal_iff.mp hmem).subset fun k hk ↦
      (hΔ.infinite k).mono fun n hn ↦ ⟨Set.mem_biUnion hk hn, hn⟩)
  obtain ⟨B, hB, hU⟩ := hA A hA_notMem
  refine hU (mem_infiniteBlockIdeal_iff.mpr (Set.finite_empty.subset fun k hk ↦ ?_))
  have hsub : (⋃ i, B i) ∩ Δ k ⊆ ⋃ i ∈ Finset.range (k + 1), B i := by
    rintro n ⟨hnB, hnΔ⟩
    obtain ⟨i, hiB⟩ := Set.mem_iUnion.mp hnB
    refine Set.mem_biUnion (Finset.mem_range.mpr ?_) hiB
    by_contra hge
    obtain ⟨j, hji, hnΔj⟩ := Set.mem_iUnion₂.mp ((hB i).2.2 hiB)
    have := hΔ.eq_of_mem hnΔj hnΔ
    omega
  exact (hk (((Finset.range (k + 1)).finite_toSet.biUnion
    fun i _ ↦ (hB i).2.1).subset hsub)).elim

/-! ### Asymptotic density zero ideal $\mathcal{I}_d$ -/

private lemma hasAsymptoticDensity_zero_of_subset {A B : Set ℕ} (hAB : A ⊆ B)
    (hB : ProbabilityTheory.HasAsymptoticDensity B 0) :
    ProbabilityTheory.HasAsymptoticDensity A 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (ProbabilityTheory.natInitialDensity_nonneg A)
    (ProbabilityTheory.natInitialDensity_mono_set hAB)

private lemma natInitialDensity_union_le (A B : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialDensity (A ∪ B) n ≤
      ProbabilityTheory.natInitialDensity A n + ProbabilityTheory.natInitialDensity B n := by
  rw [← Set.union_sdiff_self (s := A) (t := B),
    ProbabilityTheory.natInitialDensity_union_disjoint Set.disjoint_sdiff_right]
  exact add_le_add_right (ProbabilityTheory.natInitialDensity_mono_set Set.sdiff_subset n) _

/-- The order ideal $\mathcal{I}_d$ of subsets `A : Set ℕ` of asymptotic natural density zero. -/
def asymptoticDensityZero : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 0}
  lower' _ _ hAB hB := by exact hasAsymptoticDensity_zero_of_subset hAB hB
  nonempty' := ⟨∅, ProbabilityTheory.hasAsymptoticDensity_empty⟩
  directed' A hA B hB := by
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    have hBA : ProbabilityTheory.HasAsymptoticDensity (B \ A) 0 :=
      hasAsymptoticDensity_zero_of_subset Set.sdiff_subset hB
    simpa [Set.union_sdiff_self] using hA.union_disjoint Set.disjoint_sdiff_right hBA

/-- Definitional formula for the carrier of `asymptoticDensityZero`. -/
theorem asymptoticDensityZero_def :
    ((asymptoticDensityZero : Order.Ideal (Set ℕ)) : Set (Set ℕ)) =
      {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 0} := by
  rfl

/-- Membership characterization for `asymptoticDensityZero`. -/
@[simp, grind =]
theorem mem_asymptoticDensityZero_iff {A : Set ℕ} :
    A ∈ asymptoticDensityZero ↔ ProbabilityTheory.HasAsymptoticDensity A 0 :=
  Iff.rfl

/-- If for every `ε > 0` a set `U : Set ℕ` is covered by `F ∪ R` with `F ∈ asymptoticDensityZero`
and `R` having asymptotic density `d < ε / 2`, then `U ∈ asymptoticDensityZero`. -/
theorem mem_asymptoticDensityZero_of_forall_pos {U : Set ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ F ∈ asymptoticDensityZero, ∃ R : Set ℕ, ∃ d : ℝ,
      d < ε / 2 ∧ ProbabilityTheory.HasAsymptoticDensity R d ∧ U ⊆ F ∪ R) :
    U ∈ asymptoticDensityZero := by
  rw [mem_asymptoticDensityZero_iff, ProbabilityTheory.hasAsymptoticDensity_iff,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF, R, d, hd_lt, hR_dens, hsub⟩ := h ε hε
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ProbabilityTheory.natInitialDensity F n +
        ProbabilityTheory.natInitialDensity R n) Filter.atTop (𝓝 d) := by
    simpa only [zero_add] using
      (ProbabilityTheory.hasAsymptoticDensity_iff.mp (mem_asymptoticDensityZero_iff.mp hF)).add
        (ProbabilityTheory.hasAsymptoticDensity_iff.mp hR_dens)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h0 := ProbabilityTheory.natInitialDensity_nonneg U n
  have hle := (ProbabilityTheory.natInitialDensity_mono_set hsub n).trans
    (natInitialDensity_union_le F R n)
  have hdist := hN₀ n hn
  rw [Real.dist_eq] at hdist ⊢
  rw [sub_zero, abs_of_nonneg h0]
  linarith [(abs_lt.mp hdist).2]

private lemma abs_card_filter_sub_le_one {S T : Finset ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hST : S ⊆ T) {a : ℕ} (hTS : T ⊆ insert a S) :
    |((S.filter P).card : ℝ) - ((T.filter P).card : ℝ)| ≤ 1 := by
  have h1 : ((S.filter P).card : ℝ) ≤ ((T.filter P).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter P hST))
  have h2 : ((T.filter P).card : ℝ) ≤ ((S.filter P).card : ℝ) + 1 := by
    have hsub : T.filter P ⊆ insert a (S.filter P) := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      rcases Finset.mem_insert.mp (hTS hk.1) with hka | hkS
      · exact Finset.mem_insert.mpr (Or.inl hka)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hkS, hk.2⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_of_abs_sub_le_one_div_nat {f g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (𝓝 L)) (hfg : ∀ n : ℕ, |f n - g n| ≤ 1 / (n : ℝ)) :
    Filter.Tendsto f Filter.atTop (𝓝 L) := by
  have hdiff : Filter.Tendsto (fun n : ℕ ↦ f n - g n) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnpos : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact (hfg n).trans_lt ((one_div_le_one_div_of_le (by positivity) hnpos).trans_lt hN)
  simpa only [add_zero, add_sub_cancel] using hg.add hdiff

private lemma abs_natInitialDensity_sub_div_Iic_le (K : Set ℕ) [DecidablePred (· ∈ K)] (n : ℕ) :
    |ProbabilityTheory.natInitialDensity K n -
      (((Finset.Iic n).filter (· ∈ K)).card : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter,
    ← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right (abs_card_filter_sub_le_one (· ∈ K)
    (fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_range.mp hk).le) (a := n) fun k hk ↦ ?_)
    hn_pos.le
  rcases eq_or_lt_of_le (Finset.mem_Iic.mp hk) with hkn | hlt
  · exact Finset.mem_insert.mpr (Or.inl hkn)
  · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr hlt)

private lemma abs_div_Icc_sub_div_Iic_le (K : Set ℕ) [DecidablePred (· ∈ K)] (n : ℕ) :
    |(((Finset.Icc 1 n).filter (· ∈ K)).card : ℝ) / (n : ℝ) -
      (((Finset.Iic n).filter (· ∈ K)).card : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right (abs_card_filter_sub_le_one (· ∈ K)
    (fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2) (a := 0) fun k hk ↦ ?_)
    hn_pos.le
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Finset.mem_insert_self 0 _
  · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hkpos, Finset.mem_Iic.mp hk⟩)

/-- Prefix characterization of `asymptoticDensityZero` via `Finset.Iic n`
(`|{p ∈ K : p ≤ n}| / n → 0`). -/
theorem mem_asymptoticDensityZero_iff_tendsto_Iic {K : Set ℕ} [DecidablePred (· ∈ K)] :
    K ∈ asymptoticDensityZero ↔
      Filter.Tendsto (fun n : ℕ ↦ (((Finset.Iic n).filter (· ∈ K)).card : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 0) := by
  rw [mem_asymptoticDensityZero_iff, ProbabilityTheory.hasAsymptoticDensity_iff]
  exact ⟨fun h ↦ tendsto_of_abs_sub_le_one_div_nat h fun n ↦ by
      rw [abs_sub_comm]; exact abs_natInitialDensity_sub_div_Iic_le K n,
    fun h ↦ tendsto_of_abs_sub_le_one_div_nat h (abs_natInitialDensity_sub_div_Iic_le K)⟩

/-- `1`-based prefix characterization of `asymptoticDensityZero` via `Finset.Icc 1 n`
(`|{p ∈ K : 1 ≤ p ≤ n}| / n → 0`). -/
theorem mem_asymptoticDensityZero_iff_tendsto_Icc {K : Set ℕ} [DecidablePred (· ∈ K)] :
    K ∈ asymptoticDensityZero ↔
      Filter.Tendsto (fun n : ℕ ↦ (((Finset.Icc 1 n).filter (· ∈ K)).card : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 0) := by
  rw [mem_asymptoticDensityZero_iff_tendsto_Iic]
  exact ⟨fun h ↦ tendsto_of_abs_sub_le_one_div_nat h (abs_div_Icc_sub_div_Iic_le K),
    fun h ↦ tendsto_of_abs_sub_le_one_div_nat h fun n ↦ by
      rw [abs_sub_comm]; exact abs_div_Icc_sub_div_Iic_le K n⟩

/-- The asymptotic-density-zero ideal `asymptoticDensityZero` is admissible. -/
instance instIsAdmissibleAsymptoticDensityZero : IsAdmissible asymptoticDensityZero := by
  rw [isAdmissible_nat_iff, Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ]
  refine ⟨fun huniv ↦ ?_, fun n ↦
    mem_asymptoticDensityZero_iff.mpr (ProbabilityTheory.hasAsymptoticDensity_singleton n)⟩
  have h01 := ProbabilityTheory.hasAsymptoticDensity_univ.unique
    (mem_asymptoticDensityZero_iff.mp huniv)
  norm_num at h01

/-- `asymptoticDensityZero` does not satisfy shrinking condition (B). -/
theorem not_hasShrinkingCondB_asymptoticDensityZero :
    ¬ HasShrinkingCondB asymptoticDensityZero := by
  rw [hasShrinkingCondB_iff]
  intro hB
  let A : ℕ → Set ℕ := fun i ↦ Set.range (2 ^ i * · : ℕ → ℕ)
  have hA_dens : ∀ i, ProbabilityTheory.HasAsymptoticDensity (A i) (1 / (2 ^ i : ℝ)) :=
    fun i ↦ by
      have heq : A i = {k : ℕ | k % 2 ^ i = 0 % 2 ^ i} := by
        ext k
        simp only [A, Set.mem_range, Set.mem_ofPred_eq, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩
      rw [heq]
      simpa using ProbabilityTheory.hasAsymptoticDensity_mod (pow_ne_zero i two_ne_zero) 0
  have hA_notMem : ∀ i, A i ∉ asymptoticDensityZero := fun i hmem ↦ by
    have heq := (hA_dens i).unique (mem_asymptoticDensityZero_iff.mp hmem)
    have hpos : (0 : ℝ) < 1 / (2 ^ i : ℝ) := by positivity
    linarith
  obtain ⟨B, hB_props, hU⟩ := hB A hA_notMem
  refine hU (mem_asymptoticDensityZero_of_forall_pos fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨⋃ i ∈ Finset.range m, B i,
    biUnion_finset_mem_ideal asymptoticDensityZero (Finset.range m) B
      (fun i _ ↦ (hB_props i).1),
    A m, 1 / (2 ^ m : ℝ), by simpa [one_div, inv_pow] using hm, hA_dens m, ?_⟩
  rintro k hk
  obtain ⟨i, hiB⟩ := Set.mem_iUnion.mp hk
  rcases lt_or_ge i m with him | hmi
  · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr him) hiB)
  · obtain ⟨q, rfl⟩ := (hB_props i).2 hiB
    exact Or.inr
      ⟨2 ^ (i - m) * q, by dsimp only; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmi]⟩

/-- `asymptoticDensityZero` does not satisfy shrinking condition (A). -/
theorem not_hasShrinkingCondA_asymptoticDensityZero :
    ¬ HasShrinkingCondA asymptoticDensityZero :=
  fun hA ↦ not_hasShrinkingCondB_asymptoticDensityZero hA.hasShrinkingCondB

/-! ### Counterexample to infinite-product sufficiency for $\mathcal{I}^*$-convergence -/

/-- Block-membership indicator sequence `s n j = true ↔ n ∈ Δ j` in `ℕ → Bool`. -/
noncomputable def blockIndicatorSeq (Δ : ℕ → Set ℕ) (n j : ℕ) : Bool := by
  classical exact decide (n ∈ Δ j)

/-- Definitional formula for `blockIndicatorSeq`. -/
theorem blockIndicatorSeq_def (Δ : ℕ → Set ℕ) (n j : ℕ) :
    blockIndicatorSeq Δ n j = (by classical exact decide (n ∈ Δ j)) := by
  rfl

/-- `blockIndicatorSeq Δ n j = true` if and only if `n ∈ Δ j`. -/
@[simp, grind =]
theorem blockIndicatorSeq_eq_true_iff {Δ : ℕ → Set ℕ} {n j : ℕ} :
    blockIndicatorSeq Δ n j = true ↔ n ∈ Δ j := by
  rw [blockIndicatorSeq_def]; classical exact decide_eq_true_iff

/-- `blockIndicatorSeq Δ n j = false` if and only if `n ∉ Δ j`. -/
@[simp, grind =]
theorem blockIndicatorSeq_eq_false_iff {Δ : ℕ → Set ℕ} {n j : ℕ} :
    blockIndicatorSeq Δ n j = false ↔ n ∉ Δ j := by
  rw [blockIndicatorSeq_def]; classical exact decide_eq_false_iff_not

/-- Counterexample to the infinite-product sufficiency direction of $\mathcal{I}^*$-convergence:
for any infinite partition `Δ` of `ℕ`, every coordinate of `blockIndicatorSeq Δ`
`(infiniteBlockIdeal Δ)`-star converges to `false`, yet `blockIndicatorSeq Δ` does not
`(infiniteBlockIdeal Δ)`-star converge to `fun _ ↦ false` in `ℕ → Bool`. -/
theorem erratum_product_tendstoStar_counterexample {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) :
    IsAdmissible (infiniteBlockIdeal Δ) ∧
      (∀ j : ℕ,
        TendstoStar (infiniteBlockIdeal Δ) (fun n ↦ blockIndicatorSeq Δ n j) false) ∧
      ¬ TendstoStar (infiniteBlockIdeal Δ) (blockIndicatorSeq Δ) (fun _ ↦ false) := by
  have hAdm := hΔ.isAdmissible_infiniteBlockIdeal
  refine ⟨hAdm, fun j ↦ ?_, fun hstar ↦ ?_⟩
  · rw [tendstoStar_nat_iff]
    refine ⟨(Δ j)ᶜ,
      Order.Ideal.mem_toFilter_iff.mpr (by simpa using hΔ.block_mem_infiniteBlockIdeal j), ?_⟩
    have hconst : (fun k : ((Δ j)ᶜ : Set ℕ) ↦ blockIndicatorSeq Δ k.1 j) = fun _ ↦ false :=
      funext fun k ↦ blockIndicatorSeq_eq_false_iff.mpr k.2
    exact hconst ▸ tendsto_const_nhds
  · obtain ⟨M, hM_filt, hlim⟩ := tendstoStar_nat_iff.mp hstar
    have hM_notMem : M ∉ infiniteBlockIdeal Δ := fun hMI ↦
      hAdm.isProper.top_notMem <| by
        rw [Set.top_eq_univ, ← Set.union_compl_self M]
        exact (infiniteBlockIdeal Δ).sup_mem hMI (Order.Ideal.mem_toFilter_iff.mp hM_filt)
    have hinf_blocks : {j : ℕ | (M ∩ Δ j).Infinite}.Infinite := fun hfin ↦
      hM_notMem (mem_infiniteBlockIdeal_iff.mpr hfin)
    obtain ⟨j₀, hj₀⟩ := hinf_blocks.nonempty
    exact not_infinite_inter_of_tendsto_atTop_subtype
      (IsOpen.mem_nhds (isOpen_discrete {false}) rfl)
      ((continuous_apply j₀).tendsto _ |>.comp hlim)
      (fun _ hn hfalse ↦ (blockIndicatorSeq_eq_false_iff.mp hfalse) hn.2) hj₀

/-- Concrete computable specialization of `erratum_product_tendstoStar_counterexample` to
`natUnpairPartition`. -/
theorem not_tendstoStar_pi_of_forall_coord_natUnpair :
    IsAdmissible (infiniteBlockIdeal natUnpairPartition) ∧
      (∀ j : ℕ, TendstoStar (infiniteBlockIdeal natUnpairPartition)
        (fun n ↦ decide (n ∈ natUnpairPartition j)) false) ∧
      ¬ TendstoStar (infiniteBlockIdeal natUnpairPartition)
        (fun n j ↦ decide (n ∈ natUnpairPartition j)) (fun _ ↦ false) := by
  have heq : blockIndicatorSeq natUnpairPartition =
      fun n j ↦ decide (n ∈ natUnpairPartition j) := by
    ext n j
    cases h : decide (n ∈ natUnpairPartition j)
    · exact blockIndicatorSeq_eq_false_iff.mpr (of_decide_eq_false h)
    · exact blockIndicatorSeq_eq_true_iff.mpr (of_decide_eq_true h)
  simpa only [heq] using
    erratum_product_tendstoStar_counterexample isInfiniteNatPartition_natUnpairPartition

end Papers.arxiv_2107_00050
