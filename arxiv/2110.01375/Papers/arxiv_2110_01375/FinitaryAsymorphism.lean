module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Protasov, "On asymorphisms of
   finitary coarse spaces", arXiv:2110.01375, https://arxiv.org/abs/2110.01375. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.Perm.BoundedSupport
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.GroupAction
public import Papers.arxiv_2110_01375.DiscreteBornologous

import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Finitary Coarse Spaces and Permutation Asymorphisms

This module formalizes Section 1 (locally finite and finitary coarse spaces) and Section 2
(crowded subsets, auxiliary statement `(*)`, and Theorem 2) of I. V. Protasov's *On asymorphisms of
finitary coarse spaces* (`arXiv:2110.01375`), together with positive and negative witnesses on `ℕ`.

## Main declarations

- `Papers.arxiv_2110_01375.IsLocallyFiniteCoarseSpace`,
  `Papers.arxiv_2110_01375.isLocallyFiniteCoarseSpace_def`,
  `Papers.arxiv_2110_01375.isLocallyFiniteCoarseSpace_iff`,
  `Papers.arxiv_2110_01375.isLocallyFiniteCoarseSpace_iff_isBounded_iff_finite`:
  locally finite coarse spaces and their characterization by finiteness of bounded subsets.
- `Papers.arxiv_2110_01375.IsFinitaryCoarseSpace`,
  `Papers.arxiv_2110_01375.isFinitaryCoarseSpace_def`,
  `Papers.arxiv_2110_01375.isFinitaryCoarseSpace_iff`,
  `Papers.arxiv_2110_01375.isFinitaryCoarseSpace_iff_exists_card_lt`:
  finitary (uniformly locally finite) coarse spaces and uniform strict upper bounds on ball sizes.
- `Papers.arxiv_2110_01375.IsCrowded`, `Papers.arxiv_2110_01375.isCrowded_def`,
  `Papers.arxiv_2110_01375.isCrowded_iff`, `Papers.arxiv_2110_01375.crowdedThreshold`,
  `Papers.arxiv_2110_01375.crowdedThreshold_def`,
  `Papers.arxiv_2110_01375.crowdedThreshold_le_succ_card`,
  `Papers.arxiv_2110_01375.exists_isCrowded_of_lt_crowdedThreshold`,
  `Papers.arxiv_2110_01375.card_lt_crowdedThreshold_of_isCrowded`,
  `Papers.arxiv_2110_01375.aleph0_le_crowdedThreshold`:
  crowded subsets and the critical cardinality threshold $\kappa$.
- `Papers.arxiv_2110_01375.auxiliary_star`:
  Protasov's auxiliary statement `(*)` extracting disjoint controlled $\lambda$-sequences inside
  any full-cardinality subset $Y \subseteq X$ for $\lambda < \kappa$.
- `Papers.arxiv_2110_01375.theorem_two`:
  Protasov's Theorem 2: every permutation of an infinite coarsely connected finitary coarse space
  $(X, \mathcal{E})$ is an asymorphism if and only if
  $(X, \mathcal{E}) = X_{\mathcal{S}_X^{<\kappa}}$ for some infinite cardinal
  $\kappa \leq |X|^+$.
- `Papers.arxiv_2110_01375.isFinitaryCoarseSpace_minConnected_nat`,
  `Papers.arxiv_2110_01375.minConnected_nat_eq_ofPermSubgroup_boundedSupport_aleph0`,
  `Papers.arxiv_2110_01375.forall_isAsymorphism_minConnected_nat`,
  `Papers.arxiv_2110_01375.isFinitaryCoarseSpace_ofPseudoMetricSpace_nat`,
  `Papers.arxiv_2110_01375.blockReverseNat`,
  `Papers.arxiv_2110_01375.not_isMacroUniform_blockReverseNat`,
  `Papers.arxiv_2110_01375.not_isAsymorphism_blockReverseNat`:
  positive and negative witnesses on `ℕ`.

## Source correspondence

- `main.tex`:
  - Section 1 (locally finite coarse spaces, finitary coarse spaces):
    `IsLocallyFiniteCoarseSpace`, `isLocallyFiniteCoarseSpace_iff_isBounded_iff_finite`,
    `IsFinitaryCoarseSpace`, `isFinitaryCoarseSpace_iff_exists_card_lt`.
  - Section 1 & Section 2 (`Theorem 2` and `Proof of Theorem 2`):
    `IsCrowded`, `crowdedThreshold`, `crowdedThreshold_le_succ_card`,
    `exists_isCrowded_of_lt_crowdedThreshold`, `card_lt_crowdedThreshold_of_isCrowded`,
    `aleph0_le_crowdedThreshold`, `auxiliary_star`, `theorem_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01375

universe u

open Filter Function Set
open scoped Cardinal SetRel

section LocallyFiniteAndFinitary

/-- A coarse space $(X, \mathcal{E})$ is **locally finite** if every coarse ball $E[x]$ is
finite. -/
def IsLocallyFiniteCoarseSpace (X : Type*) [CoarseSpace X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E → ∀ x : X, (ball E x).Finite

/-- Unfolding characterization of `IsLocallyFiniteCoarseSpace`. -/
theorem isLocallyFiniteCoarseSpace_def (X : Type*) [CoarseSpace X] :
    IsLocallyFiniteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E → ∀ x : X, (ball E x).Finite :=
  Iff.rfl

/-- Equivalence characterization of `IsLocallyFiniteCoarseSpace`. -/
theorem isLocallyFiniteCoarseSpace_iff {X : Type*} [CoarseSpace X] :
    IsLocallyFiniteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E → ∀ x : X, (ball E x).Finite :=
  Iff.rfl

/-- A coarse space $X$ is locally finite if and only if its bounded subsets are precisely its
finite subsets ($\mathcal{B}_{(X,\mathcal{E})} = [X]^{<\omega}$). -/
theorem isLocallyFiniteCoarseSpace_iff_isBounded_iff_finite (X : Type*) [CoarseSpace X] :
    IsLocallyFiniteCoarseSpace X ↔ ∀ B : Set X, CoarseSpace.IsBounded B ↔ B.Finite := by
  refine ⟨fun hlf B ↦ ⟨?_, fun hBfin ↦ CoarseSpace.IsBounded.of_finite hBfin⟩, fun hbnd E hE x ↦ ?_⟩
  · rintro ⟨F, hF, E, hE, hsub⟩
    have hunion : (⋃ x ∈ F, ball E x).Finite := hF.biUnion fun x _ ↦ hlf hE x
    refine hunion.subset fun y hy ↦ ?_
    rcases hsub hy with ⟨x, hxF, hxy⟩
    exact mem_biUnion hxF (mem_ball_iff.mpr hxy)
  · exact (hbnd (ball E x)).mp ((CoarseSpace.isBounded_singleton x).image_isControlled hE)

/-- A coarse space $(X, \mathcal{E})$ is **finitary** if it is uniformly locally finite
(`CoarseSpace.IsUniformlyLocallyFinite X`). -/
abbrev IsFinitaryCoarseSpace (X : Type*) [CoarseSpace X] : Prop :=
  CoarseSpace.IsUniformlyLocallyFinite X

/-- Unfolding characterization of `IsFinitaryCoarseSpace`. -/
theorem isFinitaryCoarseSpace_def (X : Type*) [CoarseSpace X] :
    IsFinitaryCoarseSpace X ↔ CoarseSpace.IsUniformlyLocallyFinite X :=
  Iff.rfl

/-- Equivalence characterization of `IsFinitaryCoarseSpace`. -/
theorem isFinitaryCoarseSpace_iff {X : Type*} [CoarseSpace X] :
    IsFinitaryCoarseSpace X ↔ CoarseSpace.IsUniformlyLocallyFinite X :=
  Iff.rfl

/-- A coarse space $(X, \mathcal{E})$ is finitary if and only if for every controlled relation $E$
there exists $n \in \mathbb{N}$ such that $|E[x]| < n$ for all $x \in X$. -/
theorem isFinitaryCoarseSpace_iff_exists_card_lt (X : Type*) [CoarseSpace X] :
    IsFinitaryCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
        ∃ n : ℕ, ∀ x : X, (ball E x).Finite ∧ (ball E x).ncard < n := by
  rw [isFinitaryCoarseSpace_def, CoarseSpace.isUniformlyLocallyFinite_iff]
  refine ⟨fun hulf E hE ↦ ?_, fun hlt E hE ↦ ?_⟩
  · obtain ⟨m, hcap⟩ := hulf hE
    rw [CoarseSpace.hasCapacityLE_iff_finite_ncard_le] at hcap
    refine ⟨m + 1, fun x ↦ ?_⟩
    obtain ⟨hfin, hle⟩ := hcap x
    rw [univ_inter] at hfin hle
    exact ⟨hfin, Nat.lt_succ_of_le hle⟩
  · obtain ⟨n, hn⟩ := hlt hE
    refine ⟨n, CoarseSpace.hasCapacityLE_iff_finite_ncard_le.mpr fun x ↦ ?_⟩
    rw [univ_inter]
    exact ⟨(hn x).1, Nat.le_of_lt (hn x).2⟩

end LocallyFiniteAndFinitary

section CrowdedSubsets

/-- A subset $Y \subseteq X$ of a coarse space $(X, \mathcal{E})$ is **crowded** if there exists a
controlled relation $E$ such that $|E[y]| > 1$ (equivalently, some $z \in E[y]$ with $z \neq y$)
for every $y \in Y$. -/
def IsCrowded {X : Type*} [CoarseSpace X] (Y : Set X) : Prop :=
  ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ y ∈ Y, ∃ z ∈ ball E y, z ≠ y

/-- Unfolding characterization of `IsCrowded`. -/
theorem isCrowded_def {X : Type*} [CoarseSpace X] (Y : Set X) :
    IsCrowded Y ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ y ∈ Y, ∃ z ∈ ball E y, z ≠ y :=
  Iff.rfl

/-- Equivalence characterization of `IsCrowded`. -/
theorem isCrowded_iff {X : Type*} [CoarseSpace X] {Y : Set X} :
    IsCrowded Y ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ y ∈ Y, ∃ z ∈ ball E y, z ≠ y :=
  Iff.rfl

/-- Any subset of a crowded set is crowded. -/
theorem IsCrowded.mono {X : Type*} [CoarseSpace X] {Y₁ Y₂ : Set X} (h : IsCrowded Y₂)
    (hsub : Y₁ ⊆ Y₂) : IsCrowded Y₁ := by
  obtain ⟨E, hE, hball⟩ := h
  exact ⟨E, hE, fun y hy ↦ hball y (hsub hy)⟩

/-- The moved-point set `{x : X | g x ≠ x}` of any compatible permutation `g` is crowded. -/
private lemma isCrowded_setOf_ne_of_mem_compatiblePerm {X : Type*} [CoarseSpace X]
    {g : Equiv.Perm X} (hg : g ∈ CoarseSpace.compatiblePerm X) :
    IsCrowded {x : X | g x ≠ x} := by
  refine ⟨Set.range fun x : X ↦ (x, g x), CoarseSpace.mem_compatiblePerm_iff.mp hg, ?_⟩
  intro y hy
  exact ⟨g y, mem_ball_iff.mpr ⟨y, rfl⟩, hy⟩

/-- The minimal cardinal $\kappa$ such that $(X, \mathcal{E})$ has no crowded subset of
cardinality $\kappa$. -/
noncomputable def crowdedThreshold (X : Type u) [CoarseSpace X] : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ¬ ∃ Y : Set X, IsCrowded Y ∧ #Y = μ}

/-- Unfolding equation for `crowdedThreshold`. -/
theorem crowdedThreshold_def (X : Type u) [CoarseSpace X] :
    crowdedThreshold X = sInf {μ : Cardinal.{u} | ¬ ∃ Y : Set X, IsCrowded Y ∧ #Y = μ} := by
  unfold crowdedThreshold
  rfl

/-- The crowdedness threshold satisfies $\kappa \leq |X|^+$. -/
theorem crowdedThreshold_le_succ_card (X : Type u) [CoarseSpace X] :
    crowdedThreshold X ≤ Order.succ #X := by
  refine csInf_le' ?_
  rintro ⟨Y, _, hY⟩
  have hle : #Y ≤ #X := by
    calc
      #Y ≤ #(Set.univ : Set X) := Cardinal.mk_le_mk_of_subset (Set.subset_univ Y)
      _ = #X := Cardinal.mk_univ
  exact not_lt_of_ge hle (hY ▸ Order.lt_succ #X)

/-- Every cardinal $\mu < \mathrm{crowdedThreshold}(X)$ is the cardinality of some crowded
subset of $X$. -/
theorem exists_isCrowded_of_lt_crowdedThreshold {X : Type u} [CoarseSpace X] {μ : Cardinal.{u}}
    (hμ : μ < crowdedThreshold X) :
    ∃ Y : Set X, IsCrowded Y ∧ #Y = μ := by
  by_contra hnot
  exact not_le_of_gt hμ (csInf_le' hnot)

/-- Every crowded subset $Y \subseteq X$ has cardinality strictly less than
$\mathrm{crowdedThreshold}(X)$. -/
theorem card_lt_crowdedThreshold_of_isCrowded {X : Type u} [CoarseSpace X] {Y : Set X}
    (hY : IsCrowded Y) :
    #Y < crowdedThreshold X := by
  by_contra hnot
  have hle : crowdedThreshold X ≤ #Y := le_of_not_gt hnot
  have hne : {μ : Cardinal.{u} | ¬ ∃ Z : Set X, IsCrowded Z ∧ #Z = μ}.Nonempty := by
    refine ⟨Order.succ #X, ?_⟩
    rintro ⟨Z, _, hZ⟩
    have hZle : #Z ≤ #X :=
      (Cardinal.mk_le_mk_of_subset (Set.subset_univ Z)).trans_eq Cardinal.mk_univ
    exact not_lt_of_ge hZle (hZ ▸ Order.lt_succ #X)
  have hmem : crowdedThreshold X ∈ {μ : Cardinal.{u} | ¬ ∃ Z : Set X, IsCrowded Z ∧ #Z = μ} :=
    csInf_mem hne
  obtain ⟨Z, hZY, hZcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hle
  exact hmem ⟨Z, hY.mono hZY, hZcard⟩

/-- In any infinite coarsely connected coarse space $X$,
$\aleph_0 \leq \mathrm{crowdedThreshold}(X)$. -/
theorem aleph0_le_crowdedThreshold (X : Type u) [CoarseSpace X] [CoarseSpace.IsConnected X]
    [Infinite X] :
    Cardinal.aleph0 ≤ crowdedThreshold X := by
  classical
  by_contra hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (lt_of_not_ge hlt)
  obtain ⟨Y, -, hYfin, hYncard⟩ := (Set.infinite_univ (α := X)).exists_subset_ncard_eq n
  have hYcard : #Y = (n : Cardinal.{u}) := by
    rw [← hYfin.coe_toFinset, Cardinal.mk_fintype, ← hYncard, Set.ncard_eq_toFinset_card _ hYfin]
    simp [Fintype.card_coe]
  let partner : X → X := fun y ↦ Classical.choose (exists_ne y)
  have hpartner_ne : ∀ y : X, partner y ≠ y := fun y ↦ Classical.choose_spec (exists_ne y)
  let E : SetRel X X := ⋃ y ∈ hYfin.toFinset, {(y, partner y)}
  have hE : CoarseSpace.IsControlled E := by
    refine CoarseSpace.IsControlled.biUnion_finset hYfin.toFinset fun y _ ↦ ?_
    exact ‹CoarseSpace.IsConnected X›.isControlled_pair y (partner y)
  have hYcrowded : IsCrowded Y := by
    refine ⟨E, hE, fun y hy ↦ ⟨partner y, mem_ball_iff.mpr ?_, hpartner_ne y⟩⟩
    exact mem_biUnion (hYfin.mem_toFinset.mpr hy) (mem_singleton (y, partner y))
  have hlt_n : (n : Cardinal.{u}) < (n : Cardinal.{u}) := by
    calc
      (n : Cardinal.{u}) = #Y := hYcard.symm
      _ < crowdedThreshold X := card_lt_crowdedThreshold_of_isCrowded hYcrowded
      _ = (n : Cardinal.{u}) := hn
  exact lt_irrefl _ hlt_n

end CrowdedSubsets

section AuxiliaryStar

private lemma infinite_of_card_eq {X : Type u} [Infinite X] {Y : Set X} (hY : #Y = #X) :
    Infinite Y :=
  Cardinal.infinite_iff.mpr (hY ▸ Cardinal.aleph0_le_mk X)

private lemma exists_two_partition_card_eq {X : Type u} [Infinite X] {Y : Set X} (hY : #Y = #X) :
    ∃ Y₁ Y₂ : Set X,
      Y₁ ⊆ Y ∧ Y₂ ⊆ Y ∧ Y₁ ∪ Y₂ = Y ∧ Disjoint Y₁ Y₂ ∧ #Y₁ = #X ∧ #Y₂ = #X := by
  have hsum : #(X ⊕ X) = #Y := by
    rw [Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.add_eq_self (Cardinal.aleph0_le_mk X), hY]
  obtain ⟨e⟩ := Cardinal.eq.mp hsum
  refine ⟨Set.range (fun x : X ↦ (e (Sum.inl x)).1),
    Set.range (fun x : X ↦ (e (Sum.inr x)).1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact (e (Sum.inl x)).2
  · rintro _ ⟨x, rfl⟩; exact (e (Sum.inr x)).2
  · ext z
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact (e (Sum.inl x)).2
      · exact (e (Sum.inr x)).2
    · intro hz
      obtain ⟨s, hs⟩ := e.surjective ⟨z, hz⟩
      cases s with
      | inl x => exact Or.inl ⟨x, congrArg Subtype.val hs⟩
      | inr x => exact Or.inr ⟨x, congrArg Subtype.val hs⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    have hinj := e.injective (Subtype.ext hx₂)
    cases hinj
  · have hinj : Function.Injective (fun x : X ↦ (e (Sum.inl x)).1) :=
      Subtype.val_injective.comp (e.injective.comp Sum.inl_injective)
    exact Cardinal.mk_range_eq _ hinj
  · have hinj : Function.Injective (fun x : X ↦ (e (Sum.inr x)).1) :=
      Subtype.val_injective.comp (e.injective.comp Sum.inr_injective)
    exact Cardinal.mk_range_eq _ hinj

private lemma exists_three_partition_card_eq {X : Type u} [Infinite X] {Y : Set X}
    (hY : #Y = #X) :
    ∃ Y₀ Y₁ Y₂ : Set X,
      Y₀ ⊆ Y ∧ Y₁ ⊆ Y ∧ Y₂ ⊆ Y ∧
      Disjoint Y₀ Y₁ ∧ Disjoint Y₀ Y₂ ∧ Disjoint Y₁ Y₂ ∧
      #Y₀ = #X ∧ #Y₁ = #X ∧ #Y₂ = #X := by
  obtain ⟨Y₀, Y₁₂, hY₀, hY₁₂, _, hdisj₀, hcard₀, hcard₁₂⟩ := exists_two_partition_card_eq hY
  obtain ⟨Y₁, Y₂, hY₁, hY₂, _, hdisj₁₂, hcard₁, hcard₂⟩ := exists_two_partition_card_eq hcard₁₂
  exact ⟨Y₀, Y₁, Y₂, hY₀, hY₁.trans hY₁₂, hY₂.trans hY₁₂,
    hdisj₀.mono_right hY₁, hdisj₀.mono_right hY₂, hdisj₁₂, hcard₀, hcard₁, hcard₂⟩

private lemma exists_fin_inj_of_infinite {X : Type*} [Infinite X] (m : ℕ) :
    ∃ p : Fin m → X, Function.Injective p := by
  classical
  induction m with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (Finset.univ.image p)
    refine ⟨Fin.cases x₀ p, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hij
        exact False.elim (hx₀ (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hij.symm⟩))
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cases_succ, Fin.cases_zero] at hij
        exact False.elim (hx₀ (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hij⟩))
      | succ j' =>
        simp only [Fin.cases_succ] at hij
        exact congrArg Fin.succ (hp hij)

private noncomputable def fourWaySwapFun {ι X : Type*} (a b x y : ι → X) (z : X) : X := by
  classical
  exact if ha : ∃ i, a i = z then x (Classical.choose ha)
    else if hb : ∃ i, b i = z then y (Classical.choose hb)
    else if hx : ∃ i, x i = z then a (Classical.choose hx)
    else if hy : ∃ i, y i = z then b (Classical.choose hy)
    else z

private lemma fourWaySwapFun_apply_a {ι X : Type*} {a b x y : ι → X}
    (ha : Function.Injective a) (i : ι) :
    fourWaySwapFun a b x y (a i) = x i := by
  classical
  dsimp only [fourWaySwapFun]
  have hex : ∃ j, a j = a i := ⟨i, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg x (ha (Classical.choose_spec hex))

private lemma fourWaySwapFun_apply_b {ι X : Type*} {a b x y : ι → X}
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b)) (i : ι) :
    fourWaySwapFun a b x y (b i) = y i := by
  classical
  dsimp only [fourWaySwapFun]
  have hna : ¬ ∃ j, a j = b i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hab ⟨j, hj⟩ ⟨i, rfl⟩
  have hex : ∃ j, b j = b i := ⟨i, rfl⟩
  rw [dite_eq_right_of_eq_false (eq_false hna), dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg y (hb (Classical.choose_spec hex))

private lemma fourWaySwapFun_apply_x {ι X : Type*} {a b x y : ι → X}
    (hx : Function.Injective x)
    (hax : Disjoint (Set.range a) (Set.range x))
    (hbx : Disjoint (Set.range b) (Set.range x)) (i : ι) :
    fourWaySwapFun a b x y (x i) = a i := by
  classical
  dsimp only [fourWaySwapFun]
  have hna : ¬ ∃ j, a j = x i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hax ⟨j, hj⟩ ⟨i, rfl⟩
  have hnb : ¬ ∃ j, b j = x i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hbx ⟨j, hj⟩ ⟨i, rfl⟩
  have hex : ∃ j, x j = x i := ⟨i, rfl⟩
  rw [dite_eq_right_of_eq_false (eq_false hna), dite_eq_right_of_eq_false (eq_false hnb),
    dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg a (hx (Classical.choose_spec hex))

private lemma fourWaySwapFun_apply_y {ι X : Type*} {a b x y : ι → X}
    (hy : Function.Injective y)
    (hay : Disjoint (Set.range a) (Set.range y))
    (hby : Disjoint (Set.range b) (Set.range y))
    (hxy : Disjoint (Set.range x) (Set.range y)) (i : ι) :
    fourWaySwapFun a b x y (y i) = b i := by
  classical
  dsimp only [fourWaySwapFun]
  have hna : ¬ ∃ j, a j = y i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hay ⟨j, hj⟩ ⟨i, rfl⟩
  have hnb : ¬ ∃ j, b j = y i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hby ⟨j, hj⟩ ⟨i, rfl⟩
  have hnx : ¬ ∃ j, x j = y i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hxy ⟨j, hj⟩ ⟨i, rfl⟩
  have hex : ∃ j, y j = y i := ⟨i, rfl⟩
  rw [dite_eq_right_of_eq_false (eq_false hna), dite_eq_right_of_eq_false (eq_false hnb),
    dite_eq_right_of_eq_false (eq_false hnx), dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg b (hy (Classical.choose_spec hex))

private noncomputable def fourWaySwapInvolution {ι X : Type*} {a b x y : ι → X}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hax : Disjoint (Set.range a) (Set.range x))
    (hay : Disjoint (Set.range a) (Set.range y))
    (hbx : Disjoint (Set.range b) (Set.range x))
    (hby : Disjoint (Set.range b) (Set.range y))
    (hxy : Disjoint (Set.range x) (Set.range y)) : Equiv.Perm X where
  toFun := fourWaySwapFun a b x y
  invFun := fourWaySwapFun a b x y
  left_inv z := by
    classical
    by_cases hza : ∃ i, a i = z
    · obtain ⟨i, rfl⟩ := hza
      rw [fourWaySwapFun_apply_a ha, fourWaySwapFun_apply_x hx hax hbx]
    · by_cases hzb : ∃ i, b i = z
      · obtain ⟨i, rfl⟩ := hzb
        rw [fourWaySwapFun_apply_b hb hab, fourWaySwapFun_apply_y hy hay hby hxy]
      · by_cases hzx : ∃ i, x i = z
        · obtain ⟨i, rfl⟩ := hzx
          rw [fourWaySwapFun_apply_x hx hax hbx, fourWaySwapFun_apply_a ha]
        · by_cases hzy : ∃ i, y i = z
          · obtain ⟨i, rfl⟩ := hzy
            rw [fourWaySwapFun_apply_y hy hay hby hxy, fourWaySwapFun_apply_b hb hab]
          · have hfix : fourWaySwapFun a b x y z = z := by
              dsimp only [fourWaySwapFun]
              rw [dite_eq_right_of_eq_false (eq_false hza),
                dite_eq_right_of_eq_false (eq_false hzb),
                dite_eq_right_of_eq_false (eq_false hzx),
                dite_eq_right_of_eq_false (eq_false hzy)]
            rw [hfix, hfix]
  right_inv z := by
    classical
    by_cases hza : ∃ i, a i = z
    · obtain ⟨i, rfl⟩ := hza
      rw [fourWaySwapFun_apply_a ha, fourWaySwapFun_apply_x hx hax hbx]
    · by_cases hzb : ∃ i, b i = z
      · obtain ⟨i, rfl⟩ := hzb
        rw [fourWaySwapFun_apply_b hb hab, fourWaySwapFun_apply_y hy hay hby hxy]
      · by_cases hzx : ∃ i, x i = z
        · obtain ⟨i, rfl⟩ := hzx
          rw [fourWaySwapFun_apply_x hx hax hbx, fourWaySwapFun_apply_a ha]
        · by_cases hzy : ∃ i, y i = z
          · obtain ⟨i, rfl⟩ := hzy
            rw [fourWaySwapFun_apply_y hy hay hby hxy, fourWaySwapFun_apply_b hb hab]
          · have hfix : fourWaySwapFun a b x y z = z := by
              dsimp only [fourWaySwapFun]
              rw [dite_eq_right_of_eq_false (eq_false hza),
                dite_eq_right_of_eq_false (eq_false hzb),
                dite_eq_right_of_eq_false (eq_false hzx),
                dite_eq_right_of_eq_false (eq_false hzy)]
            rw [hfix, hfix]

private def IsIndependentChoice {X : Type*} (C : Set X) (φ : C → X) (S : Set C) : Prop :=
  Set.InjOn φ S ∧ Disjoint ((fun c : C ↦ c.1) '' S) (φ '' S)

private lemma exists_maximal_isIndependentChoice {X : Type*} (C : Set X) (φ : C → X) :
    ∃ S : Set C, Maximal (IsIndependentChoice C φ) S := by
  refine zorn_subset {S : Set C | IsIndependentChoice C φ S} fun 𝒞 h𝒞 hchain ↦ ?_
  refine ⟨⋃₀ 𝒞, ⟨?_, ?_⟩, fun _ hS ↦ subset_sUnion_of_mem hS⟩
  · rintro c₁ ⟨S₁, hS₁, hc₁⟩ c₂ ⟨S₂, hS₂, hc₂⟩ hφ
    by_cases h12 : S₁ = S₂
    · subst h12; exact (h𝒞 hS₁).1 hc₁ hc₂ hφ
    · rcases hchain hS₁ hS₂ h12 with hsub | hsub
      · exact (h𝒞 hS₂).1 (hsub hc₁) hc₂ hφ
      · exact (h𝒞 hS₁).1 hc₁ (hsub hc₂) hφ
  · rw [Set.disjoint_left]
    rintro z ⟨c₁, ⟨S₁, hS₁, hc₁⟩, rfl⟩ ⟨c₂, ⟨S₂, hS₂, hc₂⟩, hc₂_eq⟩
    by_cases h12 : S₁ = S₂
    · subst h12
      exact Set.disjoint_left.mp (h𝒞 hS₁).2 ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, hc₂_eq⟩
    · rcases hchain hS₁ hS₂ h12 with hsub | hsub
      · exact Set.disjoint_left.mp (h𝒞 hS₂).2 ⟨c₁, hsub hc₁, rfl⟩ ⟨c₂, hc₂, hc₂_eq⟩
      · exact Set.disjoint_left.mp (h𝒞 hS₁).2 ⟨c₁, hc₁, rfl⟩ ⟨c₂, hsub hc₂, hc₂_eq⟩

private lemma insert_isIndependentChoice {X : Type*} {C : Set X} {φ : C → X}
    (hφ_ne : ∀ c : C, φ c ≠ c.1) {S : Set C} (hS : IsIndependentChoice C φ S)
    {c₀ : C} (hc₀_not_img : φ c₀ ∉ φ '' S) (hc₀_not_dom : c₀.1 ∉ φ '' S)
    (hφc₀_not_dom : φ c₀ ∉ (fun c : C ↦ c.1) '' S) :
    IsIndependentChoice C φ (insert c₀ S) := by
  refine ⟨?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂ hφ
    rcases mem_insert_iff.mp hc₁ with rfl | hc₁S <;>
      rcases mem_insert_iff.mp hc₂ with rfl | hc₂S
    · rfl
    · exact False.elim (hc₀_not_img ⟨c₂, hc₂S, hφ.symm⟩)
    · exact False.elim (hc₀_not_img ⟨c₁, hc₁S, hφ⟩)
    · exact hS.1 hc₁S hc₂S hφ
  · rw [image_insert_eq, image_insert_eq, disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | hmem)
      · exact hφ_ne c₀ h.symm
      · exact hc₀_not_dom hmem
    · exact hφc₀_not_dom
    · exact hS.2

private lemma exists_independent_matching_of_isCrowded_infinite {X : Type u} [CoarseSpace X]
    [IsFinitaryCoarseSpace X] {C : Set X} (hC : IsCrowded C) (hCinf : Cardinal.aleph0 ≤ #C) :
    ∃ (E : SetRel X X) (φ : C → X) (S : Set C),
      CoarseSpace.IsControlled E ∧ (∀ c : C, (c.1, φ c) ∈ E ∧ φ c ≠ c.1) ∧
      IsIndependentChoice C φ S ∧ #S = #C := by
  classical
  obtain ⟨E, hE, hball⟩ := hC
  let φ : C → X := fun c ↦ Classical.choose (hball c.1 c.2)
  have hφ : ∀ c : C, (c.1, φ c) ∈ E ∧ φ c ≠ c.1 := fun c ↦ by
    have hspec := Classical.choose_spec (hball c.1 c.2)
    exact ⟨mem_ball_iff.mp hspec.1, hspec.2⟩
  let E' : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hE' : CoarseSpace.IsControlled E' := hE.symm_refl_superset
  obtain ⟨m, hcap⟩ := CoarseSpace.IsUniformlyLocallyFinite.exists_hasCapacityLE hE'
  have hball_fin : ∀ v : X, (ball E' v).Finite := by
    intro v
    have hfin := hcap.finite_slice v
    rwa [univ_inter] at hfin
  obtain ⟨S, hmax⟩ := exists_maximal_isIndependentChoice C φ
  have hS : IsIndependentChoice C φ S := hmax.prop
  refine ⟨E, φ, S, hE, hφ, hS, ?_⟩
  refine le_antisymm (Cardinal.mk_subtype_le (· ∈ S)) ?_
  by_contra hlt
  have hSlt : #S < #C := lt_of_not_ge hlt
  let F : S → Set X := fun s ↦ {s.1.1, φ s.1} ∪ ball E' s.1.1 ∪ ball E' (φ s.1)
  have hF_fin : ∀ s : S, (F s).Finite := fun s ↦
    (((finite_singleton (φ s.1)).insert s.1.1).union (hball_fin s.1.1)).union (hball_fin (φ s.1))
  have hF_card_le : ∀ s : S, #(F s) ≤ Cardinal.aleph0 := fun s ↦
    (Cardinal.lt_aleph0_iff_set_finite.mpr (hF_fin s)).le
  have hunion_lt : #(⋃ s : S, F s) < #C := by
    by_cases hSfin : #S < Cardinal.aleph0
    · have : Finite S := (Cardinal.lt_aleph0_iff_set_finite.mp hSfin).to_subtype
      exact (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_iUnion hF_fin)).trans_le hCinf
    · have hSinf : Cardinal.aleph0 ≤ #S := le_of_not_gt hSfin
      have hsup_le : (⨆ s : S, #(F s)) ≤ Cardinal.aleph0 := ciSup_le' hF_card_le
      calc
        #(⋃ s : S, F s) ≤ #S * ⨆ s : S, #(F s) := Cardinal.mk_iUnion_le F
        _ ≤ #S * Cardinal.aleph0 := mul_le_mul_right hsup_le #S
        _ = #S := Cardinal.mul_aleph0_eq hSinf
        _ < #C := hSlt
  let badC : Set C := {c : C | c.1 ∈ ⋃ s : S, F s}
  have hbad_le : #badC ≤ #(⋃ s : S, F s) :=
    Cardinal.mk_le_of_injective (f := fun c : badC ↦ (⟨c.1.1, c.2⟩ : ⋃ s : S, F s))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ⋃ s : S, F s ↦ z.1) h))
  have hbad_lt : #badC < #C := hbad_le.trans_lt hunion_lt
  have hnot_univ : badC ≠ Set.univ := fun huniv ↦
    not_lt_of_ge (by simp [huniv]) hbad_lt
  obtain ⟨c₀, hc₀_not_bad⟩ : ∃ c₀ : C, c₀ ∉ badC := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_of_forall hall)
  have hc₀_not_F : ∀ s : S, c₀.1 ∉ F s := fun s hmem ↦
    hc₀_not_bad (mem_iUnion.mpr ⟨s, hmem⟩)
  have hc₀_not_S : c₀ ∉ S := fun hc₀S ↦
    hc₀_not_F ⟨c₀, hc₀S⟩ (Or.inl (Or.inl (Or.inl rfl)))
  have hc₀_not_img : φ c₀ ∉ φ '' S := by
    rintro ⟨s, hsS, hφeq⟩
    refine hc₀_not_F ⟨s, hsS⟩ (Or.inr (mem_ball_iff.mpr (Or.inr ?_)))
    dsimp only
    rw [SetRel.mem_inv, hφeq]
    exact (hφ c₀).1
  have hc₀_not_dom : c₀.1 ∉ φ '' S := by
    rintro ⟨s, hsS, hφeq⟩
    exact hc₀_not_F ⟨s, hsS⟩ (Or.inl (Or.inl (Or.inr hφeq.symm)))
  have hφc₀_not_dom : φ c₀ ∉ (fun c : C ↦ c.1) '' S := by
    rintro ⟨s, hsS, hφeq⟩
    refine hc₀_not_F ⟨s, hsS⟩ (Or.inl (Or.inr (mem_ball_iff.mpr (Or.inr ?_))))
    dsimp only at hφeq ⊢
    rw [SetRel.mem_inv, hφeq]
    exact (hφ c₀).1
  have hS' := insert_isIndependentChoice (fun c ↦ (hφ c).2) hS hc₀_not_img hc₀_not_dom
    hφc₀_not_dom
  exact hc₀_not_S (hmax.le_of_ge hS' (subset_insert c₀ S) (mem_insert c₀ S))

private lemma exists_disjoint_pairs_and_subset {X : Type u} [CoarseSpace X]
    [CoarseSpace.IsConnected X] [IsFinitaryCoarseSpace X] [Infinite X]
    {Y : Set X} (hY : #Y = #X) {μ : Cardinal.{u}} (hμ : μ < crowdedThreshold X) :
    ∃ (ι : Type u) (a b : ι → X) (E₀ : SetRel X X) (Y' : Set X),
      #ι = μ ∧ Function.Injective a ∧ Function.Injective b ∧
      Disjoint (Set.range a) (Set.range b) ∧
      CoarseSpace.IsControlled E₀ ∧ (∀ i : ι, (a i, b i) ∈ E₀) ∧
      Y' ⊆ Y ∧ #Y' = #X ∧ Disjoint (Set.range a ∪ Set.range b) Y' := by
  classical
  by_cases hfin : μ < Cardinal.aleph0
  · obtain ⟨C, _, hC⟩ := exists_isCrowded_of_lt_crowdedThreshold hμ
    have hCfin : C.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hC ▸ hfin)
    let n : ℕ := C.ncard
    have hn : (n : Cardinal.{u}) = μ := by
      have h1 : #C = (n : Cardinal.{u}) := by
        dsimp only [n]
        rw [← hCfin.coe_toFinset, Cardinal.mk_fintype, Set.ncard_coe_finset]
        simp [Fintype.card_coe]
      exact h1.symm.trans hC
    obtain ⟨p, hp⟩ := exists_fin_inj_of_infinite (X := X) (2 * n)
    let a : ULift.{u} (Fin n) → X := fun i ↦ p ⟨i.down.1, by omega⟩
    let b : ULift.{u} (Fin n) → X := fun i ↦ p ⟨n + i.down.1, by omega⟩
    have ha : Function.Injective a := fun i j hij ↦ by
      have heq := congrArg Fin.val (hp hij)
      dsimp only at heq
      exact ULift.ext (Fin.ext (by omega))
    have hb : Function.Injective b := fun i j hij ↦ by
      have heq := congrArg Fin.val (hp hij)
      dsimp only at heq
      exact ULift.ext (Fin.ext (by omega))
    have hab : Disjoint (Set.range a) (Set.range b) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have heq := congrArg Fin.val (hp hj)
      dsimp only at heq
      omega
    let E₀ : SetRel X X := ⋃ i : ULift.{u} (Fin n), {(a i, b i)}
    have hE₀ : CoarseSpace.IsControlled E₀ := by
      have hEq : E₀ = ⋃ i ∈ (Finset.univ : Finset (ULift.{u} (Fin n))), {(a i, b i)} := by
        simp only [E₀, Finset.mem_univ, iUnion_true]
      rw [hEq]
      refine CoarseSpace.IsControlled.biUnion_finset Finset.univ fun i _ ↦ ?_
      exact ‹CoarseSpace.IsConnected X›.isControlled_pair (a i) (b i)
    let F_ab : Set X := Set.range a ∪ Set.range b
    have hdiff_fin : F_ab.Finite := (Set.finite_range a).union (Set.finite_range b)
    have hF_lt : #F_ab < #X :=
      (Cardinal.lt_aleph0_iff_set_finite.mpr hdiff_fin).trans_le (Cardinal.aleph0_le_mk X)
    have hY'card : #(Y \ F_ab : Set X) = #X := by
      refine le_antisymm
        ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hY) ?_
      by_contra hlt
      have hdiff_lt : #(Y \ F_ab : Set X) < #X := lt_of_not_ge hlt
      have hcov : #Y ≤ #(Y \ F_ab : Set X) + #F_ab :=
        (Cardinal.mk_le_mk_of_subset (by simp)).trans (Cardinal.mk_union_le _ _)
      exact not_lt_of_ge (hY ▸ hcov)
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hdiff_lt hF_lt)
    refine ⟨ULift.{u} (Fin n), a, b, E₀, Y \ F_ab, ?_, ha, hb, hab, hE₀,
      fun i ↦ mem_iUnion.mpr ⟨i, mem_singleton _⟩, Set.sdiff_subset, hY'card,
      disjoint_sdiff_self_right⟩
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, hn]
  · have hμinf : Cardinal.aleph0 ≤ μ := le_of_not_gt hfin
    obtain ⟨C, hCcrowded, hCcard⟩ := exists_isCrowded_of_lt_crowdedThreshold hμ
    obtain ⟨E, φ, S, hE, hφ, hS, hScard⟩ :=
      exists_independent_matching_of_isCrowded_infinite hCcrowded (hCcard ▸ hμinf)
    obtain ⟨Y₀, Y₁, Y₂, hY₀, hY₁, hY₂, hdisj₀₁, hdisj₀₂, hdisj₁₂, hcard₀, hcard₁, hcard₂⟩ :=
      exists_three_partition_card_eq hY
    let S₀ : Set C := {s ∈ S | s.1 ∉ Y₀ ∧ φ s ∉ Y₀}
    let S₁ : Set C := {s ∈ S | s.1 ∉ Y₁ ∧ φ s ∉ Y₁}
    let S₂ : Set C := {s ∈ S | s.1 ∉ Y₂ ∧ φ s ∉ Y₂}
    have hScover : S ⊆ S₀ ∪ S₁ ∪ S₂ := by
      intro s hsS
      by_cases h0 : s.1 ∉ Y₀ ∧ φ s ∉ Y₀
      · exact Or.inl (Or.inl ⟨hsS, h0⟩)
      · by_cases h1 : s.1 ∉ Y₁ ∧ φ s ∉ Y₁
        · exact Or.inl (Or.inr ⟨hsS, h1⟩)
        · refine Or.inr ⟨hsS, ?_, ?_⟩
          · intro hsY₂
            by_cases hφY₂ : φ s ∈ Y₂
            · have hs_not₀ : s.1 ∉ Y₀ := fun h ↦ Set.disjoint_left.mp hdisj₀₂ h hsY₂
              have hφ_not₀ : φ s ∉ Y₀ := fun h ↦ Set.disjoint_left.mp hdisj₀₂ h hφY₂
              exact h0 ⟨hs_not₀, hφ_not₀⟩
            · by_cases hsY₀ : s.1 ∈ Y₀
              · exact Set.disjoint_left.mp hdisj₀₂ hsY₀ hsY₂
              · by_cases hφY₀ : φ s ∈ Y₀
                · by_cases hsY₁ : s.1 ∈ Y₁
                  · exact Set.disjoint_left.mp hdisj₁₂ hsY₁ hsY₂
                  · have hφ_not₁ : φ s ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj₀₁ hφY₀ h
                    exact h1 ⟨hsY₁, hφ_not₁⟩
                · exact h0 ⟨hsY₀, hφY₀⟩
          · intro hφY₂
            by_cases hsY₀ : s.1 ∈ Y₀
            · have hs_not₁ : s.1 ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj₀₁ hsY₀ h
              have hφ_not₁ : φ s ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj₁₂ h hφY₂
              exact h1 ⟨hs_not₁, hφ_not₁⟩
            · by_cases hφY₀ : φ s ∈ Y₀
              · exact Set.disjoint_left.mp hdisj₀₂ hφY₀ hφY₂
              · exact h0 ⟨hsY₀, hφY₀⟩
    have hS_le : #S ≤ #S₀ + #S₁ + #S₂ := by
      calc
        #S ≤ #((S₀ ∪ S₁) ∪ S₂ : Set C) := Cardinal.mk_le_mk_of_subset hScover
        _ ≤ #(S₀ ∪ S₁ : Set C) + #S₂ := Cardinal.mk_union_le _ _
        _ ≤ (#S₀ + #S₁) + #S₂ := add_le_add_left (Cardinal.mk_union_le _ _) #S₂
    have hSinf : Cardinal.aleph0 ≤ #S := by rw [hScard, hCcard]; exact hμinf
    have hpick : ∃ (S' : Set C) (Y' : Set X),
        S' ⊆ S ∧ #S' = μ ∧ Y' ⊆ Y ∧ #Y' = #X ∧ ∀ s ∈ S', s.1 ∉ Y' ∧ φ s ∉ Y' := by
      by_cases h0 : #S ≤ #S₀
      · have hS₀_sub : S₀ ⊆ S := fun _ h ↦ h.1
        have heq : #S₀ = μ :=
          (le_antisymm (Cardinal.mk_le_mk_of_subset hS₀_sub) h0).trans (hScard.trans hCcard)
        exact ⟨S₀, Y₀, hS₀_sub, heq, hY₀, hcard₀, fun _ h ↦ h.2⟩
      · by_cases h1 : #S ≤ #S₁
        · have hS₁_sub : S₁ ⊆ S := fun _ h ↦ h.1
          have heq : #S₁ = μ :=
            (le_antisymm (Cardinal.mk_le_mk_of_subset hS₁_sub) h1).trans (hScard.trans hCcard)
          exact ⟨S₁, Y₁, hS₁_sub, heq, hY₁, hcard₁, fun _ h ↦ h.2⟩
        · by_cases h2 : #S ≤ #S₂
          · have hS₂_sub : S₂ ⊆ S := fun _ h ↦ h.1
            have heq : #S₂ = μ :=
              (le_antisymm (Cardinal.mk_le_mk_of_subset hS₂_sub) h2).trans (hScard.trans hCcard)
            exact ⟨S₂, Y₂, hS₂_sub, heq, hY₂, hcard₂, fun _ h ↦ h.2⟩
          · have hsum_lt : #S₀ + #S₁ + #S₂ < #S :=
              Cardinal.add_lt_of_lt hSinf
                (Cardinal.add_lt_of_lt hSinf (lt_of_not_ge h0) (lt_of_not_ge h1))
                (lt_of_not_ge h2)
            exact False.elim (not_lt_of_ge hS_le hsum_lt)
    obtain ⟨S', Y', hS'S, hS'card, hY'Y, hY'card, hS'disj⟩ := hpick
    let a : S' → X := fun s ↦ s.1.1
    let b : S' → X := fun s ↦ φ s.1
    have ha : Function.Injective a := fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext h)
    have hb : Function.Injective b := fun s₁ s₂ h ↦
      Subtype.ext (hS.1 (hS'S s₁.2) (hS'S s₂.2) h)
    have hab : Disjoint (Set.range a) (Set.range b) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s₁, rfl⟩ ⟨s₂, hs₂⟩
      exact Set.disjoint_left.mp hS.2 ⟨s₁.1, hS'S s₁.2, rfl⟩ ⟨s₂.1, hS'S s₂.2, hs₂⟩
    have hdisjY' : Disjoint (Set.range a ∪ Set.range b) Y' := by
      rw [Set.disjoint_left]
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) hzY'
      · exact (hS'disj s s.2).1 hzY'
      · exact (hS'disj s s.2).2 hzY'
    exact ⟨S', a, b, E, Y', hS'card, ha, hb, hab, hE, fun s ↦ (hφ s.1).1, hY'Y, hY'card, hdisjY'⟩

/-- **Protasov's Auxiliary Statement `(*)`**: if every permutation of an infinite coarsely
connected finitary coarse space $X$ is an asymorphism, $Y \subseteq X$ satisfies $|Y| = |X|$, and
$\mu < \mathrm{crowdedThreshold}(X)$, then there exist an index type $\iota$ of cardinality $\mu$,
two injective families $x, y : \iota \to Y$ with disjoint ranges, and a controlled relation $H$
such that $(x_i, y_i) \in H$ for every $i \in \iota$. -/
theorem auxiliary_star {X : Type u} [CoarseSpace X] [CoarseSpace.IsConnected X]
    [IsFinitaryCoarseSpace X] [Infinite X]
    (hAll : ∀ h : Equiv.Perm X, IsAsymorphism h)
    {Y : Set X} (hY : #Y = #X) {μ : Cardinal.{u}} (hμ : μ < crowdedThreshold X) :
    ∃ (ι : Type u) (x y : ι → X) (H : SetRel X X),
      #ι = μ ∧ Function.Injective x ∧ Function.Injective y ∧
      Set.range x ⊆ Y ∧ Set.range y ⊆ Y ∧ Disjoint (Set.range x) (Set.range y) ∧
      CoarseSpace.IsControlled H ∧ ∀ i : ι, (x i, y i) ∈ H := by
  obtain ⟨ι, a, b, E₀, Y', hι, ha, hb, hab, hE₀, habE₀, hY'Y, hY'card, hdisj_ab_Y'⟩ :=
    exists_disjoint_pairs_and_subset hY hμ
  obtain ⟨Y'₁, Y'₂, hY'₁, hY'₂, _, hdisj₁₂, hcard₁, hcard₂⟩ := exists_two_partition_card_eq hY'card
  have hμ_le_X : μ ≤ #X :=
    Order.lt_succ_iff.mp (hμ.trans_le (crowdedThreshold_le_succ_card X))
  have hι_le₁ : #ι ≤ #Y'₁ := by rw [hι, hcard₁]; exact hμ_le_X
  have hι_le₂ : #ι ≤ #Y'₂ := by rw [hι, hcard₂]; exact hμ_le_X
  obtain ⟨Z₁, hZ₁_sub, hZ₁_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hι_le₁
  obtain ⟨Z₂, hZ₂_sub, hZ₂_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hι_le₂
  obtain ⟨ex⟩ := Cardinal.eq.mp hZ₁_card.symm
  obtain ⟨ey⟩ := Cardinal.eq.mp hZ₂_card.symm
  let x : ι → X := fun i ↦ (ex i).1
  let y : ι → X := fun i ↦ (ey i).1
  have hx : Function.Injective x := Subtype.val_injective.comp ex.injective
  have hy : Function.Injective y := Subtype.val_injective.comp ey.injective
  have hxY' : Set.range x ⊆ Y' := by rintro _ ⟨i, rfl⟩; exact hY'₁ (hZ₁_sub (ex i).2)
  have hyY' : Set.range y ⊆ Y' := by rintro _ ⟨i, rfl⟩; exact hY'₂ (hZ₂_sub (ey i).2)
  have hxY : Set.range x ⊆ Y := hxY'.trans hY'Y
  have hyY : Set.range y ⊆ Y := hyY'.trans hY'Y
  have hxy : Disjoint (Set.range x) (Set.range y) := by
    refine hdisj₁₂.mono ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact hZ₁_sub (ex i).2
    · rintro _ ⟨i, rfl⟩; exact hZ₂_sub (ey i).2
  have hax : Disjoint (Set.range a) (Set.range x) :=
    (hdisj_ab_Y'.mono_left subset_union_left).mono_right hxY'
  have hay : Disjoint (Set.range a) (Set.range y) :=
    (hdisj_ab_Y'.mono_left subset_union_left).mono_right hyY'
  have hbx : Disjoint (Set.range b) (Set.range x) :=
    (hdisj_ab_Y'.mono_left subset_union_right).mono_right hxY'
  have hby : Disjoint (Set.range b) (Set.range y) :=
    (hdisj_ab_Y'.mono_left subset_union_right).mono_right hyY'
  let f : Equiv.Perm X := fourWaySwapInvolution ha hb hx hy hab hax hay hbx hby hxy
  have hf_mu : IsMacroUniform f := (isAsymorphism_iff.mp (hAll f)).2.1
  refine ⟨ι, x, y, Prod.map f f '' E₀, hι, hx, hy, hxY, hyY, hxy, isMacroUniform_iff.mp hf_mu hE₀,
    fun i ↦ ?_⟩
  refine ⟨(a i, b i), habE₀ i, Prod.ext ?_ ?_⟩
  · exact fourWaySwapFun_apply_a ha i
  · exact fourWaySwapFun_apply_b hb hab i

end AuxiliaryStar

section TheoremTwo

private lemma controlled_graph_on_of_large_compl {X : Type u} [CoarseSpace X]
    [CoarseSpace.IsConnected X] [IsFinitaryCoarseSpace X] [Infinite X]
    (hAll : ∀ h : Equiv.Perm X, IsAsymorphism h)
    (g : Equiv.Perm X) {B : Set X} (hBcard : #B < crowdedThreshold X)
    (hBdisj : Disjoint B (g '' B)) (hcompl : #((B ∪ g '' B)ᶜ : Set X) = #X) :
    CoarseSpace.IsControlled ((fun z : X ↦ (z, g z)) '' B) := by
  obtain ⟨ι, x, y, H, hι, hx, hy, hxY, hyY, hxy, hH, hxyH⟩ :=
    auxiliary_star hAll hcompl hBcard
  obtain ⟨e⟩ := Cardinal.eq.mp hι
  let a : ι → X := fun i ↦ (e i).1
  let b : ι → X := fun i ↦ g (a i)
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have hb : Function.Injective b := g.injective.comp ha
  have hra : Set.range a = B := by
    ext z
    refine ⟨?_, fun hzB ↦ ⟨e.symm ⟨z, hzB⟩, ?_⟩⟩
    · rintro ⟨i, rfl⟩; exact (e i).2
    · dsimp only [a]; rw [e.apply_symm_apply]
  have hrb : Set.range b = g '' B := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨a i, hra ▸ mem_range_self i, rfl⟩
    · rintro ⟨w, hwB, rfl⟩
      have hw_range : w ∈ Set.range a := hra.symm ▸ hwB
      obtain ⟨i, rfl⟩ := hw_range
      exact ⟨i, rfl⟩
  have hab : Disjoint (Set.range a) (Set.range b) := by
    rw [hra, hrb]; exact hBdisj
  have hxa : Disjoint (Set.range x) (Set.range a) := by
    rw [hra, Set.disjoint_left]
    intro z hzx hzB
    exact hxY hzx (Or.inl hzB)
  have hxb : Disjoint (Set.range x) (Set.range b) := by
    rw [hrb, Set.disjoint_left]
    intro z hzx hzgB
    exact hxY hzx (Or.inr hzgB)
  have hya : Disjoint (Set.range y) (Set.range a) := by
    rw [hra, Set.disjoint_left]
    intro z hzy hzB
    exact hyY hzy (Or.inl hzB)
  have hyb : Disjoint (Set.range y) (Set.range b) := by
    rw [hrb, Set.disjoint_left]
    intro z hzy hzgB
    exact hyY hzy (Or.inr hzgB)
  let h : Equiv.Perm X := fourWaySwapInvolution hx hy ha hb hxy hxa hxb hya hyb hab
  have hh_mu : IsMacroUniform h := (isAsymorphism_iff.mp (hAll h)).2.1
  refine (isMacroUniform_iff.mp hh_mu hH).mono ?_
  rintro _ ⟨z, hzB, rfl⟩
  let i : ι := e.symm ⟨z, hzB⟩
  have hai : a i = z := by dsimp only [a, i]; rw [e.apply_symm_apply]
  have hbi : b i = g z := by dsimp only [b]; rw [hai]
  refine ⟨(x i, y i), hxyH i, Prod.ext ?_ ?_⟩
  · exact (fourWaySwapFun_apply_a hx i).trans hai
  · exact (fourWaySwapFun_apply_b hy hxy i).trans hbi

private lemma controlled_graph_on_of_disjoint_image {X : Type u} [CoarseSpace X]
    [CoarseSpace.IsConnected X] [IsFinitaryCoarseSpace X] [Infinite X]
    (hAll : ∀ h : Equiv.Perm X, IsAsymorphism h)
    (g : Equiv.Perm X) {A : Set X} (hAcard : #A < crowdedThreshold X)
    (hAdisj : Disjoint A (g '' A)) :
    CoarseSpace.IsControlled ((fun z : X ↦ (z, g z)) '' A) := by
  by_cases hcompl : #((A ∪ g '' A)ᶜ : Set X) = #X
  · exact controlled_graph_on_of_large_compl hAll g hAcard hAdisj hcompl
  · have hcompl_lt : #((A ∪ g '' A)ᶜ : Set X) < #X :=
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
        hcompl
    have hunion_eq : #(A ∪ g '' A : Set X) = #X := by
      refine le_antisymm
        ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_eq Cardinal.mk_univ) ?_
      by_contra hlt
      have hunion_lt : #(A ∪ g '' A : Set X) < #X := lt_of_not_ge hlt
      have hsum : #(A ∪ g '' A : Set X) + #((A ∪ g '' A)ᶜ : Set X) = #X :=
        Cardinal.mk_sum_compl (A ∪ g '' A)
      exact not_lt_of_ge hsum.ge
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hunion_lt hcompl_lt)
    have hA_eq_X : #A = #X := by
      refine le_antisymm
        ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_eq Cardinal.mk_univ) ?_
      by_contra hAlt
      have hA_lt_X : #A < #X := lt_of_not_ge hAlt
      have hgA_lt_X : #(g '' A) < #X := by rwa [Cardinal.mk_image_eq g.injective]
      have hle : #(A ∪ g '' A : Set X) ≤ #A + #(g '' A) := Cardinal.mk_union_le A (g '' A)
      exact not_lt_of_ge (hunion_eq ▸ hle)
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hA_lt_X hgA_lt_X)
    obtain ⟨B, C, hBA, hCA, hBC_union, hBC_disj, hB_eq_X, hC_eq_X⟩ :=
      exists_two_partition_card_eq hA_eq_X
    have hBcard : #B < crowdedThreshold X := (Cardinal.mk_le_mk_of_subset hBA).trans_lt hAcard
    have hCcard : #C < crowdedThreshold X := (Cardinal.mk_le_mk_of_subset hCA).trans_lt hAcard
    have hBdisj : Disjoint B (g '' B) :=
      hAdisj.mono hBA (Set.image_mono hBA)
    have hCdisj : Disjoint C (g '' C) :=
      hAdisj.mono hCA (Set.image_mono hCA)
    have hC_sub_compl : C ⊆ (B ∪ g '' B)ᶜ := by
      intro z hzC hmem
      rcases hmem with hzB | ⟨b, hbB, rfl⟩
      · exact Set.disjoint_left.mp hBC_disj hzB hzC
      · exact Set.disjoint_left.mp hAdisj (hCA hzC) ⟨b, hBA hbB, rfl⟩
    have hB_sub_compl : B ⊆ (C ∪ g '' C)ᶜ := by
      intro z hzB hmem
      rcases hmem with hzC | ⟨c, hcC, rfl⟩
      · exact Set.disjoint_left.mp hBC_disj hzB hzC
      · exact Set.disjoint_left.mp hAdisj (hBA hzB) ⟨c, hCA hcC, rfl⟩
    have hBcompl : #((B ∪ g '' B)ᶜ : Set X) = #X :=
      le_antisymm ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
        (hC_eq_X ▸ Cardinal.mk_le_mk_of_subset hC_sub_compl)
    have hCcompl : #((C ∪ g '' C)ᶜ : Set X) = #X :=
      le_antisymm ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
        (hB_eq_X ▸ Cardinal.mk_le_mk_of_subset hB_sub_compl)
    have hKB := controlled_graph_on_of_large_compl hAll g hBcard hBdisj hBcompl
    have hKC := controlled_graph_on_of_large_compl hAll g hCcard hCdisj hCcompl
    rw [← hBC_union, Set.image_union]
    exact hKB.union hKC

private theorem compatiblePerm_eq_boundedSupport (X : Type u) [CoarseSpace X]
    [CoarseSpace.IsConnected X] [IsFinitaryCoarseSpace X] [Infinite X]
    (hAll : ∀ h : Equiv.Perm X, IsAsymorphism h) :
    CoarseSpace.compatiblePerm X = Equiv.Perm.boundedSupport X (crowdedThreshold X) := by
  refine le_antisymm ?_ ?_
  · intro g hg
    exact Equiv.Perm.mem_boundedSupport_of_card_setOf_ne_lt
      (card_lt_crowdedThreshold_of_isCrowded (isCrowded_setOf_ne_of_mem_compatiblePerm hg))
  · rw [Equiv.Perm.boundedSupport_def, Subgroup.closure_le]
    intro g hg
    change #((MulAction.fixedBy X g)ᶜ : Set X) < crowdedThreshold X at hg
    have hsupp : #{x : X | g x ≠ x} < crowdedThreshold X := hg
    obtain ⟨A₁, A₂, A₃, _, _, _, hunion, hdisj₁, hdisj₂, hdisj₃⟩ :=
      Equiv.Perm.exists_three_partition_disjoint_image g
    have hA₁_sub : A₁ ⊆ {x : X | g x ≠ x} := by
      rw [← hunion]; exact subset_union_left.trans subset_union_left
    have hA₂_sub : A₂ ⊆ {x : X | g x ≠ x} := by
      rw [← hunion]; exact subset_union_right.trans subset_union_left
    have hA₃_sub : A₃ ⊆ {x : X | g x ≠ x} := by
      rw [← hunion]; exact subset_union_right
    have hK₁ := controlled_graph_on_of_disjoint_image hAll g
      ((Cardinal.mk_le_mk_of_subset hA₁_sub).trans_lt hsupp) hdisj₁
    have hK₂ := controlled_graph_on_of_disjoint_image hAll g
      ((Cardinal.mk_le_mk_of_subset hA₂_sub).trans_lt hsupp) hdisj₂
    have hK₃ := controlled_graph_on_of_disjoint_image hAll g
      ((Cardinal.mk_le_mk_of_subset hA₃_sub).trans_lt hsupp) hdisj₃
    rw [SetLike.mem_coe, CoarseSpace.mem_compatiblePerm_iff]
    refine (((CoarseSpace.isControlled_id.union hK₁).union hK₂).union hK₃).mono ?_
    rintro _ ⟨x, rfl⟩
    by_cases hgx : g x = x
    · exact Or.inl (Or.inl (Or.inl (SetRel.mem_id.mpr hgx.symm)))
    · have hx_mem : x ∈ A₁ ∪ A₂ ∪ A₃ := by rw [hunion]; exact hgx
      rcases hx_mem with (hx₁ | hx₂) | hx₃
      · exact Or.inl (Or.inl (Or.inr ⟨x, hx₁, rfl⟩))
      · exact Or.inl (Or.inr ⟨x, hx₂, rfl⟩)
      · exact Or.inr ⟨x, hx₃, rfl⟩

/-- **Protasov's Theorem 2**: let $(X, \mathcal{E})$ be an infinite coarsely connected finitary
coarse space. Then every permutation of $X$ is an asymorphism of $(X, \mathcal{E})$ if and only if
there exists an infinite cardinal $\kappa \leq |X|^+$ such that
$(X, \mathcal{E}) = X_{\mathcal{S}_X^{<\kappa}}$. -/
theorem theorem_two (X : Type u) [CoarseSpace X] [CoarseSpace.IsConnected X]
    [IsFinitaryCoarseSpace X] [Infinite X] :
    (∀ h : Equiv.Perm X, IsAsymorphism h) ↔
      ∃ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ ∧ κ ≤ Order.succ #X ∧
        ‹CoarseSpace X› = CoarseSpace.ofPermSubgroup (Equiv.Perm.boundedSupport X κ) := by
  refine ⟨fun hAll ↦ ?_, fun ⟨κ, _, _, hEq⟩ h ↦ ?_⟩
  · refine ⟨crowdedThreshold X, aleph0_le_crowdedThreshold X, crowdedThreshold_le_succ_card X, ?_⟩
    have h1 := CoarseSpace.eq_ofPermSubgroup_compatiblePerm X
    rwa [compatiblePerm_eq_boundedSupport X hAll] at h1
  · rw [isAsymorphism_perm_iff, isMacroUniform_def, isMacroUniform_def, hEq]
    refine ⟨CoarseSpace.isBornologous_of_conj_mem_ofPermSubgroup fun g hg ↦
        (Equiv.Perm.instNormalBoundedSupport X κ).conj_mem g hg h,
      CoarseSpace.isBornologous_of_conj_mem_ofPermSubgroup fun g hg ↦ ?_⟩
    simpa [Equiv.Perm.inv_def] using
      (Equiv.Perm.instNormalBoundedSupport X κ).conj_mem g hg h.symm

end TheoremTwo

section Witnesses

/-- Positive witness: `CoarseSpace.minConnected ℕ` is a finitary coarse space. -/
theorem isFinitaryCoarseSpace_minConnected_nat :
    @IsFinitaryCoarseSpace ℕ (CoarseSpace.minConnected ℕ) := by
  rw [@isFinitaryCoarseSpace_def ℕ (CoarseSpace.minConnected ℕ),
    @CoarseSpace.isUniformlyLocallyFinite_iff ℕ (CoarseSpace.minConnected ℕ)]
  intro E hE
  have hfin : (E \ SetRel.id).Finite := CoarseSpace.isControlled_minConnected_iff.mp hE
  refine ⟨(E \ SetRel.id).ncard + 1, CoarseSpace.hasCapacityLE_iff_finite_ncard_le.mpr fun x ↦ ?_⟩
  rw [univ_inter]
  have hsub : E.image {x} ⊆ {x} ∪ Prod.snd '' (E \ SetRel.id) := by
    rintro y ⟨z, hz, hzy⟩
    rw [mem_singleton_iff.mp hz] at hzy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨(x, y), ⟨hzy, Ne.symm hyx⟩, rfl⟩
  have hdom_fin : ({x} ∪ Prod.snd '' (E \ SetRel.id)).Finite :=
    (finite_singleton x).union (hfin.image Prod.snd)
  refine ⟨hdom_fin.subset hsub, ?_⟩
  calc
    (E.image {x}).ncard ≤ ({x} ∪ Prod.snd '' (E \ SetRel.id)).ncard :=
      Set.ncard_le_ncard hsub hdom_fin
    _ ≤ ({x} : Set ℕ).ncard + (Prod.snd '' (E \ SetRel.id)).ncard :=
      Set.ncard_union_le _ _
    _ ≤ 1 + (E \ SetRel.id).ncard := by
      rw [Set.ncard_singleton]
      exact Nat.add_le_add_left (Set.ncard_image_le hfin) 1
    _ = (E \ SetRel.id).ncard + 1 := Nat.add_comm 1 _

/-- Positive witness: `CoarseSpace.minConnected ℕ` coincides with the coarse structure induced by
the finitary symmetric subgroup `Equiv.Perm.boundedSupport ℕ Cardinal.aleph0`. -/
theorem minConnected_nat_eq_ofPermSubgroup_boundedSupport_aleph0 :
    CoarseSpace.minConnected ℕ =
      CoarseSpace.ofPermSubgroup (Equiv.Perm.boundedSupport ℕ Cardinal.aleph0) := by
  classical
  ext E
  rw [CoarseSpace.isControlled_minConnected_iff, CoarseSpace.isControlled_ofPermSubgroup_iff_subset]
  refine ⟨fun hfin ↦ ?_, fun ⟨F, hFsub, hF⟩ ↦ ?_⟩
  · let S : Finset (ℕ × ℕ) := hfin.toFinset
    refine ⟨insert 1 (S.image fun p ↦ Equiv.swap p.1 p.2), ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact Subgroup.one_mem _
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg'
        exact Equiv.Perm.swap_mem_boundedSupport (by norm_num) p.1 p.2
    · intro ⟨x, y⟩ hxy
      by_cases hxy_eq : x = y
      · exact ⟨1, Finset.mem_insert_self 1 _, hxy_eq⟩
      · have hpS : (x, y) ∈ S := hfin.mem_toFinset.mpr ⟨hxy, hxy_eq⟩
        exact ⟨Equiv.swap x y,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpS),
          Equiv.swap_apply_left x y⟩
  · have hsupp_fin : ∀ g ∈ F, {x : ℕ | g x ≠ x}.Finite := by
      intro g hgF
      have hgmem : g ∈ Equiv.Perm.boundedSupport ℕ Cardinal.aleph0 := hFsub hgF
      rw [Equiv.Perm.mem_boundedSupport_iff_setOf_ne le_rfl,
        Cardinal.lt_aleph0_iff_set_finite] at hgmem
      exact hgmem
    have hsub : E \ SetRel.id ⊆ ⋃ g ∈ F, (fun x : ℕ ↦ (x, g x)) '' {x : ℕ | g x ≠ x} := by
      rintro ⟨x, y⟩ ⟨hxyE, hxy_ne⟩
      obtain ⟨g, hgF, hgx⟩ := hF (x, y) hxyE
      refine mem_biUnion hgF ⟨x, ?_, Prod.ext rfl hgx⟩
      dsimp only at hgx
      rw [Set.mem_ofPred_eq, hgx]
      exact Ne.symm hxy_ne
    exact (F.finite_toSet.biUnion fun g hgF ↦ (hsupp_fin g hgF).image _).subset hsub

/-- Positive witness: every permutation of `ℕ` is an asymorphism of
`CoarseSpace.minConnected ℕ`. -/
theorem forall_isAsymorphism_minConnected_nat :
    ∀ h : Equiv.Perm ℕ,
      @IsAsymorphism ℕ ℕ (CoarseSpace.minConnected ℕ) (CoarseSpace.minConnected ℕ) h := by
  refine (@theorem_two ℕ (CoarseSpace.minConnected ℕ) (CoarseSpace.isConnected_minConnected ℕ)
    isFinitaryCoarseSpace_minConnected_nat inferInstance).mpr
    ⟨Cardinal.aleph0, le_rfl, ?_, minConnected_nat_eq_ofPermSubgroup_boundedSupport_aleph0⟩
  rw [Cardinal.mk_nat]
  exact Order.le_succ Cardinal.aleph0

/-- Negative witness: `CoarseSpace.ofPseudoMetricSpace ℕ` is a finitary coarse space. -/
theorem isFinitaryCoarseSpace_ofPseudoMetricSpace_nat :
    @IsFinitaryCoarseSpace ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) := by
  rw [@isFinitaryCoarseSpace_def ℕ (CoarseSpace.ofPseudoMetricSpace ℕ),
    @CoarseSpace.isUniformlyLocallyFinite_iff ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)]
  intro E hE
  obtain ⟨R, _, hR⟩ := CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE
  let N : ℕ := ⌊R⌋₊
  refine ⟨2 * N + 2, CoarseSpace.hasCapacityLE_iff_finite_ncard_le.mpr fun x ↦ ?_⟩
  rw [univ_inter]
  have hsub : E.image {x} ⊆ (Finset.Icc (x - N) (x + N) : Set ℕ) := by
    rintro y ⟨z, hz, hzy⟩
    rw [mem_singleton_iff.mp hz] at hzy
    have hdist : dist x y ≤ R := hR (x, y) hzy
    rw [Nat.dist_eq] at hdist
    have hR_lt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
    rcases abs_le.mp hdist with ⟨hlo, hhi⟩
    have h1 : (x : ℤ) - (y : ℤ) ≤ (N : ℤ) := by
      have : ((x : ℤ) - (y : ℤ) : ℝ) < (N : ℝ) + 1 := by push_cast; linarith
      exact Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp (by push_cast; linarith))
    have h2 : (y : ℤ) - (x : ℤ) ≤ (N : ℤ) := by
      have : ((y : ℤ) - (x : ℤ) : ℝ) < (N : ℝ) + 1 := by push_cast; linarith
      exact Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp (by push_cast; linarith))
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  refine ⟨(Finset.Icc (x - N) (x + N)).finite_toSet.subset hsub, ?_⟩
  calc
    (E.image {x}).ncard ≤ (Finset.Icc (x - N) (x + N) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.Icc (x - N) (x + N)).finite_toSet
    _ = (Finset.Icc (x - N) (x + N)).card := Set.ncard_coe_finset _
    _ = x + N + 1 - (x - N) := Nat.card_Icc (x - N) (x + N)
    _ ≤ 2 * N + 2 := by omega

private def blockReverseFun (n : ℕ) : ℕ :=
  let k := Nat.sqrt n
  2 * k ^ 2 + 2 * k - n

private lemma blockReverseFun_sq_add {k j : ℕ} (hj : j < 2 * k + 1) :
    blockReverseFun (k ^ 2 + j) = (k + 1) ^ 2 - 1 - j := by
  have hle : k * k ≤ k ^ 2 + j := by rw [← sq]; exact Nat.le_add_right _ _
  have hlt : k ^ 2 + j < k.succ * k.succ := by
    have : k.succ * k.succ = k ^ 2 + 2 * k + 1 := by rw [Nat.succ_eq_add_one]; ring
    omega
  have hsqrt : Nat.sqrt (k ^ 2 + j) = k :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hlt)) (Nat.le_sqrt.mpr hle)
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  dsimp only [blockReverseFun]
  rw [hsqrt]
  omega

private lemma blockReverseFun_involutive : Function.Involutive blockReverseFun := by
  intro n
  set k := Nat.sqrt n
  have hle : k ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hlt : n < (k + 1) ^ 2 := by
    have : (k + 1) ^ 2 = k.succ * k.succ := by rw [Nat.succ_eq_add_one]; ring
    rw [this]
    exact Nat.lt_succ_sqrt n
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  set j := n - k ^ 2
  have hn : n = k ^ 2 + j := (Nat.add_sub_of_le hle).symm
  have hj : j < 2 * k + 1 := by omega
  rw [hn, blockReverseFun_sq_add hj]
  have hrev : (k + 1) ^ 2 - 1 - j = k ^ 2 + (2 * k - j) := by omega
  rw [hrev, blockReverseFun_sq_add (by omega)]
  omega

/-- Explicit block-reversal involution on `ℕ`, reversing each square block
`[k^2, (k+1)^2 - 1]` by `k^2 + j ↦ (k+1)^2 - 1 - j` for `0 ≤ j < 2 * k + 1`. -/
def blockReverseNat : Equiv.Perm ℕ where
  toFun := blockReverseFun
  invFun := blockReverseFun
  left_inv := blockReverseFun_involutive
  right_inv := blockReverseFun_involutive

/-- Unfolding formula for `blockReverseNat` on the `k`-th square block. -/
theorem blockReverseNat_def (k j : ℕ) (hj : j < 2 * k + 1) :
    blockReverseNat (k ^ 2 + j) = (k + 1) ^ 2 - 1 - j :=
  blockReverseFun_sq_add hj

/-- Evaluation of `blockReverseNat` at the right endpoint `k^2 + 2 * k` of the `k`-th block. -/
@[simp] theorem blockReverseNat_block_end (k : ℕ) :
    blockReverseNat (k ^ 2 + 2 * k) = k ^ 2 := by
  rw [blockReverseNat_def k (2 * k) (by omega)]
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  omega

/-- Evaluation of `blockReverseNat` at the left endpoint `(k + 1)^2` of the `(k + 1)`-st block. -/
@[simp] theorem blockReverseNat_next_block_start (k : ℕ) :
    blockReverseNat ((k + 1) ^ 2) = (k + 1) ^ 2 + 2 * (k + 1) := by
  have h := blockReverseNat_def (k + 1) 0 (by omega)
  rw [add_zero] at h
  rw [h]
  have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
  omega

/-- Negative witness: `blockReverseNat` is not macro-uniform on
`(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)`. -/
theorem not_isMacroUniform_blockReverseNat :
    ¬ @IsMacroUniform ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
      (CoarseSpace.ofPseudoMetricSpace ℕ) blockReverseNat := by
  intro hmu
  let E : SetRel ℕ ℕ := Set.range fun k : ℕ ↦ (k ^ 2 + 2 * k, (k + 1) ^ 2)
  have hE : @CoarseSpace.IsControlled ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) E := by
    refine CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Nat.dist_eq]
    push_cast
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp
      ((@isMacroUniform_iff ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
        (CoarseSpace.ofPseudoMetricSpace ℕ) blockReverseNat).mp hmu hE) with ⟨R, _, hR⟩
  let k : ℕ := ⌊R⌋₊ + 1
  have hmem : (k ^ 2, (k + 1) ^ 2 + 2 * (k + 1)) ∈
      Prod.map blockReverseNat blockReverseNat '' E := by
    refine ⟨(k ^ 2 + 2 * k, (k + 1) ^ 2), ⟨k, rfl⟩, Prod.ext ?_ ?_⟩
    · exact blockReverseNat_block_end k
    · exact blockReverseNat_next_block_start k
  have hdist : dist (k ^ 2) ((k + 1) ^ 2 + 2 * (k + 1)) ≤ R := hR _ hmem
  rw [Nat.dist_eq] at hdist
  push_cast at hdist
  rw [abs_of_nonpos (by nlinarith)] at hdist
  have hR_lt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
  have hk_cast : (k : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by dsimp [k]; push_cast; ring
  nlinarith

/-- Negative witness: `blockReverseNat` is not an asymorphism of
`(ℕ, CoarseSpace.ofPseudoMetricSpace ℕ)`. -/
theorem not_isAsymorphism_blockReverseNat :
    ¬ @IsAsymorphism ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
      (CoarseSpace.ofPseudoMetricSpace ℕ) blockReverseNat :=
  fun hasym ↦ not_isMacroUniform_blockReverseNat
    ((@isAsymorphism_iff ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
      (CoarseSpace.ofPseudoMetricSpace ℕ) blockReverseNat).mp hasym).2.1

end Witnesses

end Papers.arxiv_2110_01375
