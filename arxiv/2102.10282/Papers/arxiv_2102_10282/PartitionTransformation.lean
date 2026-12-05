module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "On
   unit-regular elements in various monoids of transformations", arXiv:2102.10282,
   https://arxiv.org/abs/2102.10282. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.EquivalenceTransformation
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2102_10282.FullTransformation

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Partition-Preserving Transformation Monoids, Character Maps, and Unit-Regularity

This module formalizes under standard Lean axioms the partition-preserving transformation monoid
$T(X, \mathcal{P})$ (`partitionMonoid`), its classic submonoids $\Sigma(X, \mathcal{P})$,
$\Gamma(X, \mathcal{P})$, $T_{E^*}(X)$, $\Omega(X, \mathcal{P})$, and $S(X, \mathcal{P})$, the
character homomorphism $\chi^{(f)}$ and induced block-map family $B(f, I)$, and the elementwise
unit-regularity theory of $T(X, \mathcal{P})$ over arbitrary universe-polymorphic indexed
partitions `(hP : IndexedPartition P)`:

1. **Partition-preserving monoid $T(X, \mathcal{P})$ and its submonoids**:
   - `partitionMonoid hP`, its bridge `partitionMonoid_eq_equivPreserving` to
     `Semigroup.equivPreserving hP.setoid`, the trivial-partition predicate `IsTrivialPartition hP`,
     and Pei's global regularity criterion `isRegular_partitionMonoid_iff_isTrivialPartition`.
   - The submonoids `sigmaMonoid hP` ($\Sigma(X, \mathcal{P})$), `gammaMonoid hP`
     ($\Gamma(X, \mathcal{P})$), `doubleEquivMonoid hP` ($T_{E^*}(X)$, together with
     `doubleEquivMonoidMulEquiv`), and `omegaMonoid hP` ($\Omega(X, \mathcal{P})$, together with
     the discrete and universal specializations `omegaMonoid_eq_top_of_setoid_eq_bot` and
     `omegaMonoid_eq_injectiveMonoid_of_setoid_eq_top`).
   - The unit submonoid `partitionPermMonoid hP` ($S(X, \mathcal{P})$), its characterization as
     bijective transformations in `doubleEquivMonoid hP`, lattice inclusions into all five
     partition submonoids, and the unified unit-regularity transfer theorem
     `isUnitRegularElem_iff_in_partitionMonoid` for any intermediate submonoid
     $S(X, \mathcal{P}) \le M \le T(X, \mathcal{P})$.
2. **Character map $\chi^{(f)}$ and induced block maps $B(f, I)$**:
   - `charMap hP f` and the monoid homomorphism `charHom hP : partitionMonoid hP →* EndRight I`,
     characterizations of $\Sigma(X, \mathcal{P})$ and $T_{E^*}(X)$ via surjectivity and
     injectivity of $\chi^{(f)}$, and preservation of unit-regularity by `charHom hP`
     (`isUnitRegularElem_charHom`).
   - Induced block maps `blockMap hP hf i : P i → P ((charMap hP f).unop i)`, unique
     block-family characterization of $T(X, \mathcal{P})$
     (`mem_partitionMonoid_iff_existsUnique_blockFamily`), and blockwise characterizations of
     $\Gamma(X, \mathcal{P})$, $\Omega(X, \mathcal{P})$, and $S(X, \mathcal{P})$.
3. **Unit-regular elements in $T(X, \mathcal{P})$**:
   - Unconditional necessity of the character and block semi-balance conditions
     (`isUnitRegularElem_partitionMonoid_imp`).
   - Sharp general characterization `isUnitRegularElem_partitionMonoid_iff` for arbitrary
     infinite index sets and non-uniform partitions via a kernel transversal $T$ of $\chi^{(f)}$
     equipollent on every block-cardinality fiber between $I \setminus T$ and
     $I \setminus \mathrm{im}(\chi^{(f)})$.
   - Exact equivalence with the two-condition characterization under `[Finite I]`
     (`isUnitRegularElem_partitionMonoid_iff_of_finite_index`), `[Finite X]`
     (`isUnitRegularElem_partitionMonoid_iff_of_finite`), and `hP.setoid.IsUniform`
     (`isUnitRegularElem_partitionMonoid_iff_of_isUniform`), together with an explicit
     infinite non-uniform counterexample to the unamended converse
     (`exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond`).

## Main declarations

- `Papers.arxiv_2102_10282.partitionMonoid`,
  `Papers.arxiv_2102_10282.partitionMonoid_eq_equivPreserving`,
  `Papers.arxiv_2102_10282.IsTrivialPartition`,
  `Papers.arxiv_2102_10282.isTrivialPartition_iff_setoid_eq_bot_or_top`,
  `Papers.arxiv_2102_10282.isRegular_partitionMonoid_iff_isTrivialPartition`.
- `Papers.arxiv_2102_10282.sigmaMonoid`, `Papers.arxiv_2102_10282.gammaMonoid`,
  `Papers.arxiv_2102_10282.doubleEquivMonoid`,
  `Papers.arxiv_2102_10282.doubleEquivMonoidMulEquiv`,
  `Papers.arxiv_2102_10282.omegaMonoid`,
  `Papers.arxiv_2102_10282.omegaMonoid_eq_top_of_setoid_eq_bot`,
  `Papers.arxiv_2102_10282.omegaMonoid_eq_injectiveMonoid_of_setoid_eq_top`,
  `Papers.arxiv_2102_10282.partitionPermMonoid`,
  `Papers.arxiv_2102_10282.mem_partitionPermMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_iff_in_partitionMonoid`.
- `Papers.arxiv_2102_10282.charMap`, `Papers.arxiv_2102_10282.charMap_apply_eq_iff`,
  `Papers.arxiv_2102_10282.charHom`,
  `Papers.arxiv_2102_10282.mem_sigmaMonoid_iff_surjective_charMap`,
  `Papers.arxiv_2102_10282.mem_doubleEquivMonoid_iff_injective_charMap`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_charHom`,
  `Papers.arxiv_2102_10282.blockMap`,
  `Papers.arxiv_2102_10282.mem_partitionMonoid_iff_existsUnique_blockFamily`,
  `Papers.arxiv_2102_10282.mem_gammaMonoid_iff_forall_surjective_blockMap`,
  `Papers.arxiv_2102_10282.mem_omegaMonoid_iff_forall_injective_blockMap`,
  `Papers.arxiv_2102_10282.mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap`,
  `Papers.arxiv_2102_10282.image_block_eq_of_mem_partitionPermMonoid`,
  `Papers.arxiv_2102_10282.cardinal_block_eq_of_mem_partitionPermMonoid`.
- `Papers.arxiv_2102_10282.isUnitRegularElem_partitionMonoid_imp`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_partitionMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_partitionMonoid_iff_of_finite_index`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_partitionMonoid_iff_of_finite`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_partitionMonoid_iff_of_isUniform`,
  `Papers.arxiv_2102_10282.exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond`.

## Source correspondence

From `main.tex` (`arXiv:2102.10282`):
- Section 1, Introduction, and Section 2, Preliminaries and Notation:
  - Partition-preserving monoid $T(X, \mathcal{P})$ and equivalence formulation (lines 72–75):
    `partitionMonoid`, `partitionMonoid_eq_equivPreserving`, `mem_partitionMonoid_iff_setoid_rel`.
  - Trivial partitions and Pei's regularity theorem (lines 76, 127):
    `IsTrivialPartition`, `isTrivialPartition_iff_setoid_eq_bot_or_top`,
    `isRegular_partitionMonoid_iff_isTrivialPartition`.
  - Submonoids $\Sigma(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$, $T_{E^*}(X)$, and
    $\Omega(X, \mathcal{P})$ with discrete/universal specializations (lines 85–103):
    `sigmaMonoid`, `gammaMonoid`, `doubleEquivMonoid`, `doubleEquivMonoidMulEquiv`,
    `omegaMonoid`, `omegaMonoid_eq_top_of_setoid_eq_bot`,
    `omegaMonoid_eq_injectiveMonoid_of_setoid_eq_top`.
  - Group of units $S(X, \mathcal{P})$ and Remark 5.3 (``, lines 520–526):
    `partitionPermMonoid`, `mem_partitionPermMonoid_iff`,
    `isUnitRegularElem_iff_in_partitionMonoid`.
- Section 4, Unit-regular elements in $T(X, \mathcal{P})$:
  - Definition 4.1 (lines 359–361) and character characterizations (lines 365–366):
    `charMap`, `charMap_apply_eq_iff`, `charHom`,
    `mem_sigmaMonoid_iff_surjective_charMap`, `mem_doubleEquivMonoid_iff_injective_charMap`.
  - Lemma 4.2 (``): `isUnitRegularElem_charHom`.
  - Lemma 4.3 (``): `blockMap`,
    `mem_partitionMonoid_iff_existsUnique_blockFamily`,
    `mem_gammaMonoid_iff_forall_surjective_blockMap`,
    `mem_omegaMonoid_iff_forall_injective_blockMap`,
    `mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap`,
    `image_block_eq_of_mem_partitionPermMonoid`,
    `cardinal_block_eq_of_mem_partitionPermMonoid`.
  - Theorem 4.4 (``):
    `isUnitRegularElem_partitionMonoid_imp`, `isUnitRegularElem_partitionMonoid_iff`,
    `isUnitRegularElem_partitionMonoid_iff_of_finite_index`,
    `isUnitRegularElem_partitionMonoid_iff_of_finite`,
    `isUnitRegularElem_partitionMonoid_iff_of_isUniform`,
    `exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond`.

## Formalization notes

In `main.tex` (`arXiv:2102.10282`), Section 4, Theorem 4.4
(``, lines 401–472), the forward implication holds unconditionally
(`isUnitRegularElem_partitionMonoid_imp`), as does the full equivalence whenever the index set $I$
is finite (`isUnitRegularElem_partitionMonoid_iff_of_finite_index`), $X$ is finite
(`isUnitRegularElem_partitionMonoid_iff_of_finite`), or $\mathcal{P}$ is uniform
(`isUnitRegularElem_partitionMonoid_iff_of_isUniform`). For an infinite index set $I$ with
blocks of varying cardinalities, however, the converse proof at line 451 selects a bijection
$I \setminus I\chi^{(f)} \to I \setminus T_{\chi^{(f)}}$ satisfying $|X_i| = |X_j|$; unit-regularity
of $\chi^{(f)}$ in $T(I)$ guarantees $|I \setminus I\chi^{(f)}| = |I \setminus T_{\chi^{(f)}}|$
overall, which does not automatically preserve the cardinalities of individual block-size fibers.
Theorem `exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond` exhibits a partition of a
countable set into singleton and two-element blocks satisfying conditions (1) and (2) of Theorem 4.4
for which $f \notin \mathrm{ureg}(T(X, \mathcal{P}))$, and `isUnitRegularElem_partitionMonoid_iff`
establishes the exact fiberwise condition for arbitrary partitions.
-/

@[expose] public section

namespace Papers.arxiv_2102_10282

universe u v

/-! ### 1. Partition-Preserving Monoid $T(X, \mathcal{P})$ and Its Submonoids -/

section PartitionSubmonoids

/-- The partition-preserving transformation monoid $T(X, \mathcal{P})$ on a type $X$ equipped with
an indexed partition $\mathcal{P} = \{P_i \mid i \in I\}$, realized as a submonoid of
`Semigroup.EndRight X`. -/
def partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) where
  carrier := {f : Semigroup.EndRight X | ∀ i : I, ∃ j : I, f.unop '' (P i) ⊆ P j}
  one_mem' i := ⟨hP.index (hP.some i), by
    rw [hP.index_some]
    rintro _ ⟨x, hx, rfl⟩
    exact hx⟩
  mul_mem' {f g} hf hg i := by
    obtain ⟨j, hj⟩ := hf i
    obtain ⟨k, hk⟩ := hg j
    refine ⟨k, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hk ⟨f.unop x, hj ⟨x, hx, rfl⟩, rfl⟩

/-- Definitional unfolding of the carrier of `partitionMonoid`. -/
lemma partitionMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    (partitionMonoid hP : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X | ∀ i : I, ∃ j : I, f.unop '' (P i) ⊆ P j} := rfl

/-- Membership characterization for `partitionMonoid`. -/
@[simp, grind =]
theorem mem_partitionMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ partitionMonoid hP ↔ ∀ i : I, ∃ j : I, f.unop '' (P i) ⊆ P j := Iff.rfl

/-- A self-map $f \in T(X)$ preserves the indexed partition $\mathcal{P}$ if and only if $f$
preserves the induced equivalence relation `hP.setoid`. -/
theorem mem_partitionMonoid_iff_setoid_rel {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ partitionMonoid hP ↔
      ∀ ⦃x y : X⦄, hP.setoid x y → hP.setoid (f.unop x) (f.unop y) := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf i ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hf (hP.index x)
    have hx : f.unop x ∈ P j := hj ⟨x, hP.mem_index x, rfl⟩
    have hy_mem : y ∈ P (hP.index x) := hP.mem_iff_index_eq.mpr hxy.symm
    have hy : f.unop y ∈ P j := hj ⟨y, hy_mem, rfl⟩
    exact (hP.mem_iff_index_eq.mp hx).trans (hP.mem_iff_index_eq.mp hy).symm
  · refine ⟨hP.index (f.unop (hP.some i)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hrel : hP.setoid x (hP.some i) :=
      (hP.mem_iff_index_eq.mp hx).trans (hP.index_some i).symm
    exact hP.mem_iff_index_eq.mpr (hf hrel)

/-- The partition-preserving monoid $T(X, \mathcal{P})$ coincides as a submonoid of
`Semigroup.EndRight X` with `Semigroup.equivPreserving hP.setoid`. -/
theorem partitionMonoid_eq_equivPreserving {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionMonoid hP = Semigroup.equivPreserving hP.setoid := by
  ext f
  rw [mem_partitionMonoid_iff_setoid_rel, Semigroup.mem_equivPreserving_iff]

/-- An indexed partition $\mathcal{P}$ is *trivial* if every block is a subsingleton or there is at
most one block. -/
def IsTrivialPartition {X : Type u} {I : Type v} {P : I → Set X} :
    IndexedPartition P → Prop :=
  fun _ ↦ (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I

/-- Definitional unfolding of `IsTrivialPartition`. -/
lemma isTrivialPartition_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    IsTrivialPartition hP = ((∀ i : I, (P i).Subsingleton) ∨ Subsingleton I) := rfl

/-- Characterization of `IsTrivialPartition`. -/
@[simp, grind =]
theorem isTrivialPartition_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    IsTrivialPartition hP ↔ (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I := Iff.rfl

/-- An indexed partition $\mathcal{P}$ is trivial if and only if its induced equivalence relation
`hP.setoid` is either $\bot$ or $\top$. -/
theorem isTrivialPartition_iff_setoid_eq_bot_or_top {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    IsTrivialPartition hP ↔ hP.setoid = ⊥ ∨ hP.setoid = ⊤ := by
  rw [isTrivialPartition_iff]
  refine or_congr ⟨fun h ↦ ?_, fun hbot i x hx y hy ↦ ?_⟩ ⟨fun _ ↦ ?_, fun htop ↦ ?_⟩
  · refine Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ hP.setoid.refl' x⟩
    exact h (hP.index x) (hP.mem_index x) (hP.mem_iff_index_eq.mpr hxy.symm)
  · have hrel : hP.setoid x y :=
      (hP.mem_iff_index_eq.mp hx).trans (hP.mem_iff_index_eq.mp hy).symm
    change (⊥ : Setoid X) x y
    rwa [← hbot]
  · exact Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim (hP.index x) _⟩
  · refine ⟨fun i j ↦ ?_⟩
    have hrel : hP.setoid (hP.some i) (hP.some j) := by
      rw [htop]
      trivial
    exact (hP.index_some i).symm.trans (hrel.trans (hP.index_some j))

/-- The partition-preserving transformation monoid $T(X, \mathcal{P})$ is regular if and only if
the partition $\mathcal{P}$ is trivial. -/
theorem isRegular_partitionMonoid_iff_isTrivialPartition {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) :
    Semigroup.IsRegular (partitionMonoid hP) ↔ IsTrivialPartition hP := by
  rw [partitionMonoid_eq_equivPreserving, Semigroup.isRegular_equivPreserving_iff,
    isTrivialPartition_iff_setoid_eq_bot_or_top]

/-- The submonoid $\Sigma(X, \mathcal{P}) \le T(X, \mathcal{P})$ consisting of partition-preserving
transformations whose image intersects every block of $\mathcal{P}$. -/
def sigmaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) where
  carrier :=
    {f : Semigroup.EndRight X |
      f ∈ partitionMonoid hP ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty}
  one_mem' :=
    ⟨(partitionMonoid hP).one_mem,
      fun i ↦ ⟨hP.some i, ⟨hP.some i, rfl⟩, hP.some_mem i⟩⟩
  mul_mem' {f g} hf hg := by
    refine ⟨(partitionMonoid hP).mul_mem hf.1 hg.1, fun i ↦ ?_⟩
    obtain ⟨z, ⟨y, rfl⟩, hzPi⟩ := hg.2 i
    obtain ⟨m, hm⟩ := hg.1 (hP.index y)
    have hgyPm : g.unop y ∈ P m := hm ⟨y, hP.mem_index y, rfl⟩
    have hmi : m = i := hP.eq_of_mem hgyPm hzPi
    obtain ⟨_, ⟨x, rfl⟩, hwPy⟩ := hf.2 (hP.index y)
    exact ⟨g.unop (f.unop x), ⟨x, rfl⟩, hmi ▸ hm ⟨f.unop x, hwPy, rfl⟩⟩

/-- Definitional unfolding of the carrier of `sigmaMonoid`. -/
lemma sigmaMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    (sigmaMonoid hP : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X |
        f ∈ partitionMonoid hP ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty} := rfl

/-- Membership characterization for `sigmaMonoid`. -/
@[simp, grind =]
theorem mem_sigmaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ sigmaMonoid hP ↔
      f ∈ partitionMonoid hP ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty := Iff.rfl

/-- $\Sigma(X, \mathcal{P})$ is a submonoid of $T(X, \mathcal{P})$. -/
theorem sigmaMonoid_le_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    sigmaMonoid hP ≤ partitionMonoid hP :=
  fun _ hf ↦ hf.1

/-- The submonoid $\Gamma(X, \mathcal{P}) \le T(X, \mathcal{P})$ consisting of partition-preserving
transformations mapping every block onto some block. -/
def gammaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) where
  carrier :=
    {f : Semigroup.EndRight X |
      f ∈ partitionMonoid hP ∧ ∀ i : I, ∃ j : I, f.unop '' (P i) = P j}
  one_mem' := ⟨(partitionMonoid hP).one_mem, fun i ↦ ⟨i, Set.image_id (P i)⟩⟩
  mul_mem' {f g} hf hg := by
    refine ⟨(partitionMonoid hP).mul_mem hf.1 hg.1, fun i ↦ ?_⟩
    obtain ⟨j, hj⟩ := hf.2 i
    obtain ⟨k, hk⟩ := hg.2 j
    refine ⟨k, Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hk ▸ ⟨f.unop x, hj ▸ ⟨x, hx, rfl⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hk.symm ▸ hz
      obtain ⟨x, hx, rfl⟩ := hj.symm ▸ hy
      exact ⟨x, hx, rfl⟩

/-- Definitional unfolding of the carrier of `gammaMonoid`. -/
lemma gammaMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    (gammaMonoid hP : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X |
        f ∈ partitionMonoid hP ∧ ∀ i : I, ∃ j : I, f.unop '' (P i) = P j} := rfl

/-- Membership characterization for `gammaMonoid`. -/
@[simp, grind =]
theorem mem_gammaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ gammaMonoid hP ↔
      f ∈ partitionMonoid hP ∧ ∀ i : I, ∃ j : I, f.unop '' (P i) = P j := Iff.rfl

/-- $\Gamma(X, \mathcal{P})$ is a submonoid of $T(X, \mathcal{P})$. -/
theorem gammaMonoid_le_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    gammaMonoid hP ≤ partitionMonoid hP :=
  fun _ hf ↦ hf.1

/-- The double-direction equivalence-preserving submonoid $T_{E^*}(X)$ associated to an indexed
partition $\mathcal{P}$, realized directly as a submonoid of `Semigroup.EndRight X`. -/
def doubleEquivMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) where
  carrier :=
    {f : Semigroup.EndRight X |
      ∀ ⦃x y : X⦄, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y)}
  one_mem' _ _ := Iff.rfl
  mul_mem' hf hg x y := (@hf x y).trans (@hg _ _)

/-- Definitional unfolding of the carrier of `doubleEquivMonoid`. -/
lemma doubleEquivMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    (doubleEquivMonoid hP : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X |
        ∀ ⦃x y : X⦄, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y)} := rfl

/-- Membership characterization for `doubleEquivMonoid`. -/
@[simp, grind =]
theorem mem_doubleEquivMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ doubleEquivMonoid hP ↔
      ∀ ⦃x y : X⦄, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y) := Iff.rfl

/-- $T_{E^*}(X)$ is a submonoid of $T(X, \mathcal{P})$. -/
theorem doubleEquivMonoid_le_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    doubleEquivMonoid hP ≤ partitionMonoid hP :=
  fun _ hf ↦ (mem_partitionMonoid_iff_setoid_rel hP).mpr fun _ _ hxy ↦ hf.mp hxy

/-- Canonical multiplicative equivalence between `doubleEquivMonoid hP` and
`Semigroup.doubleEquivPreserving hP.setoid`. -/
def doubleEquivMonoidMulEquiv {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    doubleEquivMonoid hP ≃* Semigroup.doubleEquivPreserving hP.setoid where
  toFun f := ⟨⟨f.1, fun _ _ hxy ↦ f.2.mp hxy⟩, f.2⟩
  invFun g := ⟨g.1.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Forward evaluation of `doubleEquivMonoidMulEquiv`. -/
@[simp, grind =]
theorem doubleEquivMonoidMulEquiv_apply_coe {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : doubleEquivMonoid hP) :
    ((doubleEquivMonoidMulEquiv hP f : Semigroup.equivPreserving hP.setoid) :
      Semigroup.EndRight X) = f.1 := rfl

/-- Inverse evaluation of `doubleEquivMonoidMulEquiv`. -/
@[simp, grind =]
theorem doubleEquivMonoidMulEquiv_symm_apply_coe {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (g : Semigroup.doubleEquivPreserving hP.setoid) :
    ((doubleEquivMonoidMulEquiv hP).symm g : Semigroup.EndRight X) = g.1.1 := rfl

/-- The submonoid $\Omega(X, \mathcal{P}) \le T(X, \mathcal{P})$ consisting of partition-preserving
transformations that are injective on every block of $\mathcal{P}$. -/
def omegaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) where
  carrier :=
    {f : Semigroup.EndRight X |
      f ∈ partitionMonoid hP ∧
        ∀ ⦃x y : X⦄, x ≠ y → hP.setoid x y → f.unop x ≠ f.unop y}
  one_mem' := ⟨(partitionMonoid hP).one_mem, fun _ _ hne _ ↦ hne⟩
  mul_mem' {f g} hf hg := by
    refine ⟨(partitionMonoid hP).mul_mem hf.1 hg.1, fun x y hne hxy ↦ ?_⟩
    exact hg.2 (hf.2 hne hxy) ((mem_partitionMonoid_iff_setoid_rel hP).mp hf.1 hxy)

/-- Definitional unfolding of the carrier of `omegaMonoid`. -/
lemma omegaMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    (omegaMonoid hP : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X |
        f ∈ partitionMonoid hP ∧
          ∀ ⦃x y : X⦄, x ≠ y → hP.setoid x y → f.unop x ≠ f.unop y} := rfl

/-- Membership characterization for `omegaMonoid`. -/
@[simp, grind =]
theorem mem_omegaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ omegaMonoid hP ↔
      f ∈ partitionMonoid hP ∧
        ∀ ⦃x y : X⦄, x ≠ y → hP.setoid x y → f.unop x ≠ f.unop y := Iff.rfl

/-- $\Omega(X, \mathcal{P})$ is a submonoid of $T(X, \mathcal{P})$. -/
theorem omegaMonoid_le_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    omegaMonoid hP ≤ partitionMonoid hP :=
  fun _ hf ↦ hf.1

/-- When the equivalence relation induced by $\mathcal{P}$ is discrete ($E = \bot$),
$\Omega(X, \mathcal{P})$ equals the full transformation monoid $T(X)$. -/
theorem omegaMonoid_eq_top_of_setoid_eq_bot {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (hbot : hP.setoid = ⊥) :
    omegaMonoid hP = ⊤ := by
  ext f
  simp only [mem_omegaMonoid_iff, mem_partitionMonoid_iff_setoid_rel, Submonoid.mem_top, iff_true]
  refine ⟨fun x y hxy ↦ ?_, fun x y hne hxy ↦ ?_⟩
  · have heq : x = y := by
      change (⊥ : Setoid X) x y
      rwa [← hbot]
    exact heq ▸ hP.setoid.refl' (f.unop x)
  · apply False.elim (hne _)
    change (⊥ : Setoid X) x y
    rwa [← hbot]

/-- When the equivalence relation induced by $\mathcal{P}$ is universal ($E = \top$),
$\Omega(X, \mathcal{P})$ equals the injective transformation submonoid $\Omega(X)$. -/
theorem omegaMonoid_eq_injectiveMonoid_of_setoid_eq_top {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (htop : hP.setoid = ⊤) :
    omegaMonoid hP = injectiveMonoid X := by
  ext f
  simp only [mem_omegaMonoid_iff, mem_partitionMonoid_iff_setoid_rel, mem_injectiveMonoid_iff]
  refine ⟨fun ⟨_, hinj⟩ x y heq ↦ ?_, fun hf ↦ ⟨fun _ _ _ ↦ by rw [htop]; trivial, ?_⟩⟩
  · by_contra hne
    have hrel : hP.setoid x y := by rw [htop]; trivial
    exact hinj hne hrel heq
  · exact fun _ _ hne _ heq ↦ hne (hf heq)

/-- The group of units $S(X, \mathcal{P})$ of $T(X, \mathcal{P})$ viewed as a submonoid of
`Semigroup.EndRight X`. -/
def partitionPermMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : Submonoid (Semigroup.EndRight X) :=
  (IsUnit.submonoid (partitionMonoid hP)).map (partitionMonoid hP).subtype

/-- Definitional unfolding of `partitionPermMonoid`. -/
lemma partitionPermMonoid_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP =
      (IsUnit.submonoid (partitionMonoid hP)).map (partitionMonoid hP).subtype := rfl

/-- An element $f \in T(X)$ lies in $S(X, \mathcal{P})$ if and only if $f \in T_{E^*}(X)$ and $f$
is bijective. -/
@[simp, grind =]
theorem mem_partitionPermMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ partitionPermMonoid hP ↔ f ∈ doubleEquivMonoid hP ∧ Function.Bijective f.unop := by
  rw [partitionPermMonoid_def, Submonoid.mem_map]
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_, fun ⟨hf_double, hbij⟩ ↦ ?_⟩
  · subst hgf
    obtain ⟨u, rfl⟩ := (IsUnit.mem_submonoid_iff g).mp hg
    have hleft : ∀ x : X,
        (↑u⁻¹ : partitionMonoid hP).1.unop ((u : partitionMonoid hP).1.unop x) = x := fun x ↦
      congrArg (fun k : partitionMonoid hP ↦ k.1.unop x) u.val_inv
    have hright : ∀ x : X,
        (u : partitionMonoid hP).1.unop ((↑u⁻¹ : partitionMonoid hP).1.unop x) = x := fun x ↦
      congrArg (fun k : partitionMonoid hP ↦ k.1.unop x) u.inv_val
    have hu_rel := (mem_partitionMonoid_iff_setoid_rel hP).mp (u : partitionMonoid hP).2
    have hinv_rel := (mem_partitionMonoid_iff_setoid_rel hP).mp (↑u⁻¹ : partitionMonoid hP).2
    refine ⟨fun x y ↦ ⟨fun hxy ↦ hu_rel hxy, fun hxy ↦ ?_⟩,
      Function.bijective_iff_has_inverse.mpr
        ⟨(↑u⁻¹ : partitionMonoid hP).1.unop, hleft, hright⟩⟩
    have hinv_xy :
        hP.setoid ((↑u⁻¹ : partitionMonoid hP).1.unop ((u : partitionMonoid hP).1.unop x))
          ((↑u⁻¹ : partitionMonoid hP).1.unop ((u : partitionMonoid hP).1.unop y)) :=
      hinv_rel hxy
    rwa [hleft x, hleft y] at hinv_xy
  · let e : X ≃ X := Equiv.ofBijective f.unop hbij
    have he_right : ∀ z : X, f.unop (e.symm z) = z := e.apply_symm_apply
    have hf_part : f ∈ partitionMonoid hP := doubleEquivMonoid_le_partitionMonoid hP hf_double
    have hg_part : Semigroup.EndRight.of X e.symm ∈ partitionMonoid hP :=
      (mem_partitionMonoid_iff_setoid_rel hP).mpr fun x y hxy ↦
        (@hf_double (e.symm x) (e.symm y)).mpr (by rwa [he_right x, he_right y])
    let u : (partitionMonoid hP)ˣ :=
      { val := ⟨f, hf_part⟩
        inv := ⟨Semigroup.EndRight.of X e.symm, hg_part⟩
        val_inv := Subtype.ext (Semigroup.EndRight.ext e.symm_apply_apply)
        inv_val := Subtype.ext (Semigroup.EndRight.ext e.apply_symm_apply) }
    exact ⟨⟨f, hf_part⟩, (IsUnit.mem_submonoid_iff _).mpr u.isUnit, rfl⟩

/-- $S(X, \mathcal{P})$ is a submonoid of $T(X, \mathcal{P})$. -/
theorem partitionPermMonoid_le_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP ≤ partitionMonoid hP :=
  fun _ hf ↦ doubleEquivMonoid_le_partitionMonoid hP ((mem_partitionPermMonoid_iff hP).mp hf).1

/-- $S(X, \mathcal{P})$ is a submonoid of $T_{E^*}(X)$. -/
theorem partitionPermMonoid_le_doubleEquivMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP ≤ doubleEquivMonoid hP :=
  fun _ hf ↦ ((mem_partitionPermMonoid_iff hP).mp hf).1

/-- $S(X, \mathcal{P})$ is a submonoid of $\Sigma(X, \mathcal{P})$. -/
theorem partitionPermMonoid_le_sigmaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP ≤ sigmaMonoid hP := by
  intro f hf
  obtain ⟨hf_double, hbij⟩ := (mem_partitionPermMonoid_iff hP).mp hf
  refine ⟨doubleEquivMonoid_le_partitionMonoid hP hf_double, fun i ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij.2 (hP.some i)
  exact ⟨hP.some i, ⟨x, hx⟩, hP.some_mem i⟩

/-- $S(X, \mathcal{P})$ is a submonoid of $\Gamma(X, \mathcal{P})$. -/
theorem partitionPermMonoid_le_gammaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP ≤ gammaMonoid hP := by
  intro f hf
  obtain ⟨hf_double, hbij⟩ := (mem_partitionPermMonoid_iff hP).mp hf
  refine ⟨doubleEquivMonoid_le_partitionMonoid hP hf_double, fun i ↦ ?_⟩
  refine ⟨hP.index (f.unop (hP.some i)), Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hrel : hP.setoid x (hP.some i) :=
      (hP.mem_iff_index_eq.mp hx).trans (hP.index_some i).symm
    exact hP.mem_iff_index_eq.mpr (hf_double.mp hrel)
  · obtain ⟨x, rfl⟩ := hbij.2 y
    have hrel : hP.setoid (f.unop x) (f.unop (hP.some i)) := hP.mem_iff_index_eq.mp hy
    exact ⟨x, hP.mem_iff_index_eq.mpr ((hf_double.mpr hrel).trans (hP.index_some i)), rfl⟩

/-- $S(X, \mathcal{P})$ is a submonoid of $\Omega(X, \mathcal{P})$. -/
theorem partitionPermMonoid_le_omegaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    partitionPermMonoid hP ≤ omegaMonoid hP := by
  intro f hf
  obtain ⟨hf_double, hbij⟩ := (mem_partitionPermMonoid_iff hP).mp hf
  exact ⟨doubleEquivMonoid_le_partitionMonoid hP hf_double,
    fun _ _ hne _ heq ↦ hne (hbij.1 heq)⟩

/-- For any intermediate submonoid $S(X, \mathcal{P}) \le M \le T(X, \mathcal{P})$, an element of
$M$ is unit-regular in $M$ if and only if its image is unit-regular in $T(X, \mathcal{P})$. -/
theorem isUnitRegularElem_iff_in_partitionMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {M : Submonoid (Semigroup.EndRight X)}
    (hU : partitionPermMonoid hP ≤ M) (hM : M ≤ partitionMonoid hP) {f : M} :
    Monoid.IsUnitRegularElem f ↔ Monoid.IsUnitRegularElem (Submonoid.inclusion hM f) := by
  refine ⟨isUnitRegularElem_submonoid_mono hM, fun ⟨u, hu⟩ ↦ ?_⟩
  have huM : (u : partitionMonoid hP).1 ∈ M :=
    hU (by
      rw [partitionPermMonoid_def, Submonoid.mem_map]
      exact ⟨(u : partitionMonoid hP), (IsUnit.mem_submonoid_iff _).mpr u.isUnit, rfl⟩)
  have hinvM : (↑u⁻¹ : partitionMonoid hP).1 ∈ M :=
    hU (by
      rw [partitionPermMonoid_def, Submonoid.mem_map]
      exact ⟨(↑u⁻¹ : partitionMonoid hP), (IsUnit.mem_submonoid_iff _).mpr u⁻¹.isUnit, rfl⟩)
  have hval_inv : (u : partitionMonoid hP).1 * (↑u⁻¹ : partitionMonoid hP).1 = 1 :=
    congrArg (Subtype.val : partitionMonoid hP → Semigroup.EndRight X) u.val_inv
  have hinv_val : (↑u⁻¹ : partitionMonoid hP).1 * (u : partitionMonoid hP).1 = 1 :=
    congrArg (Subtype.val : partitionMonoid hP → Semigroup.EndRight X) u.inv_val
  refine ⟨⟨⟨(u : partitionMonoid hP).1, huM⟩, ⟨(↑u⁻¹ : partitionMonoid hP).1, hinvM⟩,
    Subtype.ext hval_inv, Subtype.ext hinv_val⟩, Subtype.ext ?_⟩
  exact congrArg (Subtype.val : partitionMonoid hP → Semigroup.EndRight X) hu

end PartitionSubmonoids

/-! ### 2. Character Map $\chi^{(f)}$ and Induced Block Maps $B(f, I)$ -/

section CharacterAndBlockMaps

/-- The character self-map $\chi^{(f)} \in T(I)$ associated to $f \in T(X)$ and an indexed
partition $\mathcal{P}$, sending each block index $i \in I$ to the block index of
$f(\mathrm{some}(i))$. -/
def charMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : Semigroup.EndRight X) : Semigroup.EndRight I :=
  Semigroup.EndRight.of I (fun i ↦ hP.index (f.unop (hP.some i)))

/-- Definitional unfolding of `charMap`. -/
lemma charMap_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : Semigroup.EndRight X) :
    charMap hP f = Semigroup.EndRight.of I (fun i ↦ hP.index (f.unop (hP.some i))) := rfl

/-- Pointwise evaluation of `(charMap hP f).unop`. -/
@[simp, grind =]
theorem charMap_unop_apply {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : Semigroup.EndRight X) (i : I) :
    (charMap hP f).unop i = hP.index (f.unop (hP.some i)) := rfl

/-- For $f \in T(X, \mathcal{P})$ and any representative $x \in P_i$, $\chi^{(f)}(i)$ equals the
block index of $f(x)$. -/
theorem charMap_apply_of_mem {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP)
    {i : I} {x : X} (hx : x ∈ P i) :
    (charMap hP f).unop i = hP.index (f.unop x) := by
  have hrel : hP.setoid (hP.some i) x :=
    (hP.index_some i).trans (hP.mem_iff_index_eq.mp hx).symm
  exact (mem_partitionMonoid_iff_setoid_rel hP).mp hf hrel

/-- Every $f \in T(X, \mathcal{P})$ maps the block $P_i$ into $P_{\chi^{(f)}(i)}$. -/
theorem image_block_subset_charMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) (i : I) :
    f.unop '' (P i) ⊆ P ((charMap hP f).unop i) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [charMap_apply_of_mem hP hf hx]
  exact hP.mem_index (f.unop x)

/-- Defining property of the character $\chi^{(f)}$ of $f \in T(X, \mathcal{P})$:
$\chi^{(f)}(i) = j$ if and only if $f(P_i) \subseteq P_j$. -/
theorem charMap_apply_eq_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP)
    {i j : I} :
    (charMap hP f).unop i = j ↔ f.unop '' (P i) ⊆ P j := by
  refine ⟨fun heq ↦ heq ▸ image_block_subset_charMap hP hf i, fun hsub ↦ ?_⟩
  exact hP.mem_iff_index_eq.mp (hsub ⟨hP.some i, hP.some_mem i, rfl⟩)

/-- The character of the identity transformation is the identity on $I$. -/
@[simp, grind =]
theorem charMap_one {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) :
    charMap hP 1 = 1 :=
  Semigroup.EndRight.ext fun i ↦ hP.index_some i

/-- On $T(X, \mathcal{P})$, the character map preserves diagram-order multiplication:
$\chi^{(f g)} = \chi^{(f)} \chi^{(g)}$. -/
theorem charMap_mul {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f g : Semigroup.EndRight X}
    (hf : f ∈ partitionMonoid hP) (hg : g ∈ partitionMonoid hP) :
    charMap hP (f * g) = charMap hP f * charMap hP g := by
  apply Semigroup.EndRight.ext
  intro i
  have hmem : f.unop (hP.some i) ∈ P ((charMap hP f).unop i) :=
    image_block_subset_charMap hP hf i ⟨hP.some i, hP.some_mem i, rfl⟩
  exact (charMap_apply_of_mem hP hg hmem).symm

/-- The character monoid homomorphism $\chi : T(X, \mathcal{P}) \to T(I)$. -/
def charHom {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : partitionMonoid hP →* Semigroup.EndRight I where
  toFun f := charMap hP f.1
  map_one' := charMap_one hP
  map_mul' f g := charMap_mul hP f.2 g.2

/-- Definitional unfolding of `charHom`. -/
lemma charHom_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : partitionMonoid hP) :
    charHom hP f = charMap hP f.1 := rfl

/-- Evaluation of `charHom` on an element of `partitionMonoid hP`. -/
@[simp, grind =]
theorem charHom_apply {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : partitionMonoid hP) :
    charHom hP f = charMap hP f.1 := rfl

/-- A partition-preserving transformation $f \in T(X, \mathcal{P})$ belongs to
$\Sigma(X, \mathcal{P})$ if and only if its character $\chi^{(f)}$ is surjective on $I$. -/
theorem mem_sigmaMonoid_iff_surjective_charMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) :
    f ∈ sigmaMonoid hP ↔ Function.Surjective (charMap hP f).unop := by
  rw [mem_sigmaMonoid_iff]
  refine ⟨fun ⟨_, hmeet⟩ j ↦ ?_, fun hsurj ↦ ⟨hf, fun j ↦ ?_⟩⟩
  · obtain ⟨y, ⟨x, rfl⟩, hyPj⟩ := hmeet j
    refine ⟨hP.index x, ?_⟩
    rw [charMap_apply_of_mem hP hf (hP.mem_index x)]
    exact hP.mem_iff_index_eq.mp hyPj
  · obtain ⟨i, hi⟩ := hsurj j
    refine ⟨f.unop (hP.some i), ⟨hP.some i, rfl⟩, ?_⟩
    exact hi ▸ image_block_subset_charMap hP hf i ⟨hP.some i, hP.some_mem i, rfl⟩

/-- A partition-preserving transformation $f \in T(X, \mathcal{P})$ belongs to $T_{E^*}(X)$ if and
only if its character $\chi^{(f)}$ is injective on $I$. -/
theorem mem_doubleEquivMonoid_iff_injective_charMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) :
    f ∈ doubleEquivMonoid hP ↔ Function.Injective (charMap hP f).unop := by
  rw [mem_doubleEquivMonoid_iff]
  refine ⟨fun hdouble i₁ i₂ heq ↦ ?_, fun hinj x y ↦ ?_⟩
  · have hrel : hP.setoid (hP.some i₁) (hP.some i₂) := hdouble.mpr heq
    exact (hP.index_some i₁).symm.trans (hrel.trans (hP.index_some i₂))
  · refine ⟨fun hxy ↦ (mem_partitionMonoid_iff_setoid_rel hP).mp hf hxy, fun hxy ↦ ?_⟩
    apply hinj
    rw [charMap_apply_of_mem hP hf (hP.mem_index x), charMap_apply_of_mem hP hf (hP.mem_index y)]
    exact hxy

/-- If $f \in T(X, \mathcal{P})$ is unit-regular in $T(X, \mathcal{P})$, then its character
$\chi^{(f)}$ is unit-regular in $T(I)$. -/
theorem isUnitRegularElem_charHom {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : partitionMonoid hP} (hf : Monoid.IsUnitRegularElem f) :
    Monoid.IsUnitRegularElem (charHom hP f) :=
  hf.map (charHom hP)

/-- The block map $f_i : P_i \to P_{\chi^{(f)}(i)}$ in $B(f, I)$ induced by a partition-preserving
transformation $f \in T(X, \mathcal{P})$ on the $i$-th block. -/
def blockMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) (i : I) :
    P i → P ((charMap hP f).unop i) :=
  fun x ↦ ⟨f.unop x.1, image_block_subset_charMap hP hf i ⟨x.1, x.2, rfl⟩⟩

/-- Definitional unfolding of `blockMap`. -/
lemma blockMap_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP)
    (i : I) (x : P i) :
    blockMap hP hf i x =
      ⟨f.unop x.1, image_block_subset_charMap hP hf i ⟨x.1, x.2, rfl⟩⟩ := rfl

/-- Underlying element of `blockMap hP hf i x` in $X$. -/
@[simp, grind =]
theorem blockMap_coe_apply {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP)
    (i : I) (x : P i) :
    (blockMap hP hf i x : X) = f.unop x.1 := rfl

/-- A self-map $f \in T(X)$ belongs to $T(X, \mathcal{P})$ if and only if there exists a unique
indexed family $B(f, I) = \{(j_i, f_i : P_i \to P_{j_i})\}_{i \in I}$ of block maps induced by
$f$. -/
theorem mem_partitionMonoid_iff_existsUnique_blockFamily {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : Semigroup.EndRight X} :
    f ∈ partitionMonoid hP ↔
      ∃! fam : ∀ i : I, Σ j : I, P i → P j,
        ∀ (i : I) (x : P i), ((fam i).2 x : X) = f.unop x.1 := by
  refine ⟨fun hf ↦ ?_, fun ⟨fam, hfam, _⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ ⟨(charMap hP f).unop i, blockMap hP hf i⟩, fun _ _ ↦ rfl, fun fam hfam ↦ ?_⟩
    funext i
    have hfam_i : ∀ x : P i, ((fam i).2 x : X) = f.unop x.1 := hfam i
    generalize fam i = p at hfam_i ⊢
    rcases p with ⟨j, g⟩
    have hj : j = (charMap hP f).unop i := by
      have hmem : f.unop (hP.some i) ∈ P j := by
        rw [← hfam_i ⟨hP.some i, hP.some_mem i⟩]
        exact (g ⟨hP.some i, hP.some_mem i⟩).2
      exact (hP.mem_iff_index_eq.mp hmem).symm
    subst hj
    congr
    funext x
    exact Subtype.ext (hfam_i x)
  · rw [mem_partitionMonoid_iff]
    intro i
    refine ⟨(fam i).1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfam i ⟨x, hx⟩]
    exact ((fam i).2 ⟨x, hx⟩).2

/-- The induced block map $f_i : P_i \to P_{\chi^{(f)}(i)}$ is injective if and only if $f$ is
injective on $P_i$. -/
theorem injective_blockMap_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) {i : I} :
    Function.Injective (blockMap hP hf i) ↔ Set.InjOn f.unop (P i) := by
  refine ⟨fun hinj x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun hinj x₁ x₂ heq ↦ ?_⟩
  · exact congrArg Subtype.val (@hinj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (Subtype.ext heq))
  · exact Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val heq))

/-- The induced block map $f_i : P_i \to P_{\chi^{(f)}(i)}$ is surjective if and only if
$f(P_i) = P_{\chi^{(f)}(i)}$. -/
theorem surjective_blockMap_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) {i : I} :
    Function.Surjective (blockMap hP hf i) ↔
      f.unop '' (P i) = P ((charMap hP f).unop i) := by
  refine ⟨fun hsurj ↦ Set.Subset.antisymm (image_block_subset_charMap hP hf i) fun y hy ↦ ?_,
    fun heq ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  · obtain ⟨x, hx, hxy⟩ := heq.symm ▸ hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The induced block map $f_i : P_i \to P_{\chi^{(f)}(i)}$ is bijective if and only if $f$ maps
$P_i$ bijectively onto $P_{\chi^{(f)}(i)}$. -/
theorem bijective_blockMap_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) {i : I} :
    Function.Bijective (blockMap hP hf i) ↔
      Set.BijOn f.unop (P i) (P ((charMap hP f).unop i)) := by
  rw [Function.Bijective, injective_blockMap_iff, surjective_blockMap_iff]
  refine ⟨fun ⟨hinj, himg⟩ ↦ ⟨fun x hx ↦ himg ▸ ⟨x, hx, rfl⟩, hinj, fun y hy ↦ himg.symm ▸ hy⟩,
    fun hbij ↦ ⟨hbij.injOn, hbij.image_eq⟩⟩

/-- A partition-preserving transformation $f \in T(X, \mathcal{P})$ belongs to
$\Gamma(X, \mathcal{P})$ if and only if every induced block map $f_i \in B(f, I)$ is surjective. -/
theorem mem_gammaMonoid_iff_forall_surjective_blockMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) :
    f ∈ gammaMonoid hP ↔ ∀ i : I, Function.Surjective (blockMap hP hf i) := by
  rw [mem_gammaMonoid_iff]
  refine ⟨fun ⟨_, hγ⟩ i ↦ ?_, fun hsurj ↦ ⟨hf, fun i ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := hγ i
    have hchar : (charMap hP f).unop i = j := (charMap_apply_eq_iff hP hf).mpr hj.le
    exact (surjective_blockMap_iff hP hf).mpr (hchar.symm ▸ hj)
  · exact ⟨(charMap hP f).unop i, (surjective_blockMap_iff hP hf).mp (hsurj i)⟩

/-- A partition-preserving transformation $f \in T(X, \mathcal{P})$ belongs to
$\Omega(X, \mathcal{P})$ if and only if every induced block map $f_i \in B(f, I)$ is injective. -/
theorem mem_omegaMonoid_iff_forall_injective_blockMap {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP) :
    f ∈ omegaMonoid hP ↔ ∀ i : I, Function.Injective (blockMap hP hf i) := by
  rw [mem_omegaMonoid_iff]
  refine ⟨fun ⟨_, hω⟩ i ↦ (injective_blockMap_iff hP hf).mpr fun x hx y hy heq ↦ ?_,
    fun hinj ↦ ⟨hf, fun x y hne hxy heq ↦ hne ?_⟩⟩
  · by_contra hne
    have hrel : hP.setoid x y :=
      (hP.mem_iff_index_eq.mp hx).trans (hP.mem_iff_index_eq.mp hy).symm
    exact hω hne hrel heq
  · exact (injective_blockMap_iff hP hf).mp (hinj (hP.index x))
      (hP.mem_index x) (hP.mem_iff_index_eq.mpr hxy.symm) heq

/-- A partition-preserving transformation $f \in T(X, \mathcal{P})$ belongs to
$S(X, \mathcal{P})$ if and only if $\chi^{(f)}$ is bijective on $I$ and every block map
$f_i \in B(f, I)$ is bijective. -/
theorem mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : Semigroup.EndRight X}
    (hf : f ∈ partitionMonoid hP) :
    f ∈ partitionPermMonoid hP ↔
      Function.Bijective (charMap hP f).unop ∧
        ∀ i : I, Function.Bijective (blockMap hP hf i) := by
  refine ⟨fun hperm ↦ ⟨⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩, fun ⟨hchar, hblock⟩ ↦ ?_⟩
  · exact (mem_doubleEquivMonoid_iff_injective_charMap hP hf).mp
      (partitionPermMonoid_le_doubleEquivMonoid hP hperm)
  · exact (mem_sigmaMonoid_iff_surjective_charMap hP hf).mp
      (partitionPermMonoid_le_sigmaMonoid hP hperm)
  · exact (mem_omegaMonoid_iff_forall_injective_blockMap hP hf).mp
      (partitionPermMonoid_le_omegaMonoid hP hperm) i
  · exact (mem_gammaMonoid_iff_forall_surjective_blockMap hP hf).mp
      (partitionPermMonoid_le_gammaMonoid hP hperm) i
  · have hdouble : f ∈ doubleEquivMonoid hP :=
      (mem_doubleEquivMonoid_iff_injective_charMap hP hf).mpr hchar.1
    rw [mem_partitionPermMonoid_iff]
    refine ⟨hdouble, ⟨fun x y heq ↦ ?_, fun y ↦ ?_⟩⟩
    · have hrel : hP.setoid x y := hdouble.mpr (by rw [heq])
      exact (injective_blockMap_iff hP hf).mp (hblock (hP.index x)).1
        (hP.mem_index x) (hP.mem_iff_index_eq.mpr hrel.symm) heq
    · obtain ⟨i, hi⟩ := hchar.2 (hP.index y)
      have hy : y ∈ P ((charMap hP f).unop i) := hi.symm ▸ hP.mem_index y
      obtain ⟨x, hx⟩ := (hblock i).2 ⟨y, hy⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩

/-- Every unit $g \in S(X, \mathcal{P})$ maps each block $P_j$ onto $P_{\chi^{(g)}(j)}$. -/
theorem image_block_eq_of_mem_partitionPermMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {g : Semigroup.EndRight X} (hg : g ∈ partitionPermMonoid hP)
    (j : I) :
    g.unop '' (P j) = P ((charMap hP g).unop j) := by
  have hgP : g ∈ partitionMonoid hP := partitionPermMonoid_le_partitionMonoid hP hg
  exact (surjective_blockMap_iff hP hgP).mp
    (((mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap hP hgP).mp hg).2 j).2

/-- Every unit $g \in S(X, \mathcal{P})$ preserves block cardinalities:
$|P_{\chi^{(g)}(j)}| = |P_j|$. -/
theorem cardinal_block_eq_of_mem_partitionPermMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {g : Semigroup.EndRight X} (hg : g ∈ partitionPermMonoid hP)
    (j : I) :
    Cardinal.mk (P ((charMap hP g).unop j)) = Cardinal.mk (P j) := by
  have hgP : g ∈ partitionMonoid hP := partitionPermMonoid_le_partitionMonoid hP hg
  have hbij := ((mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap hP hgP).mp hg).2 j
  exact Cardinal.mk_congr (Equiv.ofBijective (blockMap hP hgP j) hbij).symm

end CharacterAndBlockMaps

/-! ### 3. Unit-Regular Elements in $T(X, \mathcal{P})$ -/

section UnitRegularPartitionMonoid

private lemma charMap_eq_of_image_eq_inter_range {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : Semigroup.EndRight X} (hf : f ∈ partitionMonoid hP)
    {i j : I} (hj : j ∈ Set.range (charMap hP f).unop)
    (himg : f.unop '' (P i) = P j ∩ Set.range f.unop) :
    (charMap hP f).unop i = j := by
  obtain ⟨k, rfl⟩ := hj
  have hyP : f.unop (hP.some k) ∈ P ((charMap hP f).unop k) :=
    image_block_subset_charMap hP hf k ⟨hP.some k, hP.some_mem k, rfl⟩
  have hyImg : f.unop (hP.some k) ∈ f.unop '' (P i) :=
    himg.symm ▸ ⟨hyP, hP.some k, rfl⟩
  exact hP.eq_of_mem (image_block_subset_charMap hP hf i hyImg) hyP

/-- Sharp general characterization of unit-regular elements in $T(X, \mathcal{P})$ for arbitrary
$X$, $I$, and $\mathcal{P}$: an element $f \in T(X, \mathcal{P})$ is unit-regular if and only if
there exists a transversal $T \subseteq I$ of $\ker(\chi^{(f)})$ such that every $i \in T$
satisfies $|P_i| = |P_{\chi^{(f)}(i)}|$, $f(P_i) = P_{\chi^{(f)}(i)} \cap \mathrm{im}(f)$, and
$\mathrm{c}(f_i) = \mathrm{d}(f_i)$, and the complements $I \setminus T$ and
$I \setminus \mathrm{im}(\chi^{(f)})$ have equal cardinality on every block-size fiber. -/
theorem isUnitRegularElem_partitionMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : partitionMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      ∃ T : Set I,
        (Setoid.ker (charHom hP f).unop).IsTransversal T ∧
          (∀ i ∈ T,
            Cardinal.mk (P i) = Cardinal.mk (P ((charHom hP f).unop i)) ∧
              f.1.unop '' (P i) = P ((charHom hP f).unop i) ∩ Set.range f.1.unop ∧
                Function.collapseCard (blockMap hP f.2 i) =
                  Function.deficitCard (blockMap hP f.2 i)) ∧
          ∀ k : I,
            Cardinal.mk {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} =
              Cardinal.mk {j : I | j ∉ Set.range (charHom hP f).unop ∧
                Cardinal.mk (P j) = Cardinal.mk (P k)} := by
  classical
  let χf : I → I := (charHom hP f).unop
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨T, hT, hblocks, hfiber⟩ ↦ ?_⟩
  · let g : Semigroup.EndRight X := (u : partitionMonoid hP).1
    have hgP : g ∈ partitionMonoid hP := (u : partitionMonoid hP).2
    have hgPerm : g ∈ partitionPermMonoid hP := by
      rw [partitionPermMonoid_def, Submonoid.mem_map]
      exact ⟨(u : partitionMonoid hP), (IsUnit.mem_submonoid_iff _).mpr u.isUnit, rfl⟩
    have hg_bij := (mem_partitionPermMonoid_iff_bijective_charMap_and_blockMap hP hgP).mp hgPerm
    let χg : I → I := (charMap hP g).unop
    have hfgf_x : ∀ x : X, f.1.unop (g.unop (f.1.unop x)) = f.1.unop x := fun x ↦
      congrArg (fun m : partitionMonoid hP ↦ m.1.unop x) hu
    have hχ_eq : ∀ i : I, χf (χg (χf i)) = χf i := fun i ↦ by
      have hchar := congrArg (charHom hP) hu
      simp only [map_mul, charHom_apply] at hchar
      exact congrArg (fun m : Semigroup.EndRight I ↦ m.unop i) hchar
    let T : Set I := Set.range (χg ∘ χf)
    have hT : (Setoid.ker χf).IsTransversal T := isTransversal_ker_range_comp hχ_eq
    have hT_mem_iff : ∀ j : I, χg j ∈ T ↔ j ∈ Set.range χf := fun j ↦ by
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, hg_bij.1.1 hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
      change χg (χf m) = χg j
      rw [hm]
    refine ⟨T, hT, fun i hiT ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hiT
      have hχfi : χf i = χf m := by
        rw [← hm]
        exact hχ_eq m
      let j : I := χf i
      have hχgj : χg j = i := by
        dsimp only [j]
        rw [hχfi]
        exact hm
      have hcard : Cardinal.mk (P i) = Cardinal.mk (P j) := by
        have hc := cardinal_block_eq_of_mem_partitionPermMonoid hP hgPerm j
        change Cardinal.mk (P (χg j)) = Cardinal.mk (P j) at hc
        rwa [hχgj] at hc
      have himg : f.1.unop '' (P i) = P j ∩ Set.range f.1.unop := by
        refine Set.Subset.antisymm ?_ ?_
        · intro y hy
          exact ⟨image_block_subset_charMap hP f.2 i hy,
            let ⟨x, _, hxy⟩ := hy; ⟨x, hxy⟩⟩
        · rintro y ⟨hyPj, x, rfl⟩
          have hgy : g.unop (f.1.unop x) ∈ P i := by
            have hmem : g.unop (f.1.unop x) ∈ g.unop '' (P j) := ⟨f.1.unop x, hyPj, rfl⟩
            rw [image_block_eq_of_mem_partitionPermMonoid hP hgPerm j] at hmem
            change g.unop (f.1.unop x) ∈ P (χg j) at hmem
            rwa [hχgj] at hmem
          exact ⟨g.unop (f.1.unop x), hgy, hfgf_x x⟩
      have hcol :
          Function.collapseCard (blockMap hP f.2 i) =
            Function.deficitCard (blockMap hP f.2 i) := by
        let ej : P j ≃ P (χg j) := Equiv.ofBijective (blockMap hP hgP j) (hg_bij.2 j)
        let castP : P (χg j) ≃ P i :=
          { toFun := fun z ↦ ⟨z.1, hχgj ▸ z.2⟩
            invFun := fun z ↦ ⟨z.1, hχgj.symm ▸ z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        refine collapseCard_eq_deficitCard_iff_exists_equiv.mpr ⟨ej.trans castP, fun x ↦ ?_⟩
        exact Subtype.ext (hfgf_x x.1)
      exact ⟨hcard, himg, hcol⟩
    · symm
      let eI : I ≃ I := Equiv.ofBijective χg hg_bij.1
      refine Cardinal.mk_congr
        { toFun := fun j ↦
            ⟨eI j.1, fun hmem ↦ j.2.1 ((hT_mem_iff j.1).mp hmem),
              (cardinal_block_eq_of_mem_partitionPermMonoid hP hgPerm j.1).trans j.2.2⟩
          invFun := fun i ↦
            ⟨eI.symm i.1, fun hmem ↦ i.2.1 (by
                have hmemT : χg (eI.symm i.1) ∈ T := (hT_mem_iff _).mpr hmem
                have heq : χg (eI.symm i.1) = i.1 := eI.apply_symm_apply i.1
                exact heq ▸ hmemT),
              by
                have hc := cardinal_block_eq_of_mem_partitionPermMonoid hP hgPerm (eI.symm i.1)
                change Cardinal.mk (P (χg (eI.symm i.1))) = Cardinal.mk (P (eI.symm i.1)) at hc
                have heq : χg (eI.symm i.1) = i.1 := eI.apply_symm_apply i.1
                rw [heq] at hc
                exact hc.symm.trans i.2.2⟩
          left_inv := fun j ↦ Subtype.ext (eI.symm_apply_apply j.1)
          right_inv := fun i ↦ Subtype.ext (eI.apply_symm_apply i.1) }
  · let R : Set I := Set.range χf
    have hT_rel := Setoid.isTransversal_iff_existsUnique_rel.mp hT
    let πT : T → R := fun i ↦ ⟨χf i.1, i.1, rfl⟩
    have hπT_bij : Function.Bijective πT := by
      refine ⟨fun i₁ i₂ heq ↦ Subtype.ext ?_, ?_⟩
      · exact (hT_rel i₂.1).unique ⟨congrArg Subtype.val heq, i₁.2⟩ ⟨rfl, i₂.2⟩
      · rintro ⟨_, m, rfl⟩
        obtain ⟨i, ⟨him, hiT⟩, _⟩ := hT_rel m
        exact ⟨⟨i, hiT⟩, Subtype.ext him⟩
    let eRT : R ≃ T := (Equiv.ofBijective πT hπT_bij).symm
    have heRT_spec : ∀ j : R, χf (eRT j).1 = j.1 := fun j ↦
      congrArg Subtype.val ((Equiv.ofBijective πT hπT_bij).apply_symm_apply j)
    let rCard : Setoid I := Setoid.ker (fun j : I ↦ Cardinal.mk (P j))
    let qCard : I → Quotient rCard := Quotient.mk rCard
    have hfiber_equiv : ∀ c : Quotient rCard,
        Nonempty ({j : ↑(Rᶜ) // qCard j.1 = c} ≃ {i : ↑(Tᶜ) // qCard i.1 = c}) := fun c ↦ by
      let k : I := c.out
      have hk : qCard k = c := Quotient.out_eq c
      have hcard_eq :
          Cardinal.mk {j : ↑(Rᶜ) // qCard j.1 = c} =
            Cardinal.mk {i : ↑(Tᶜ) // qCard i.1 = c} := by
        let eL : {j : ↑(Rᶜ) // qCard j.1 = c} ≃
            {j : I | j ∉ R ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} :=
          { toFun := fun j ↦ ⟨j.1.1, j.1.2, Quotient.exact (j.2.trans hk.symm)⟩
            invFun := fun j ↦ ⟨⟨j.1, j.2.1⟩, (Quotient.sound j.2.2).trans hk⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eR : {i : ↑(Tᶜ) // qCard i.1 = c} ≃
            {i : I | i ∉ T ∧ Cardinal.mk (P i) = Cardinal.mk (P k)} :=
          { toFun := fun i ↦ ⟨i.1.1, i.1.2, Quotient.exact (i.2.trans hk.symm)⟩
            invFun := fun i ↦ ⟨⟨i.1, i.2.1⟩, (Quotient.sound i.2.2).trans hk⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact (Cardinal.mk_congr eL).trans ((hfiber k).symm.trans (Cardinal.mk_congr eR).symm)
      exact Cardinal.eq.mp hcard_eq
    let eCompl : ↑(Rᶜ) ≃ ↑(Tᶜ) :=
      (Equiv.sigmaFiberEquiv (fun j : ↑(Rᶜ) ↦ qCard j.1)).symm.trans
        ((Equiv.sigmaCongrRight fun c ↦ Classical.choice (hfiber_equiv c)).trans
          (Equiv.sigmaFiberEquiv (fun i : ↑(Tᶜ) ↦ qCard i.1)))
    have heCompl_card : ∀ j : ↑(Rᶜ), Cardinal.mk (P (eCompl j).1) = Cardinal.mk (P j.1) := by
      intro j
      have hq : qCard (eCompl j).1 = qCard j.1 :=
        (Classical.choice (hfiber_equiv (qCard j.1)) ⟨j, rfl⟩).2
      exact Quotient.exact hq
    let ψ : I ≃ I :=
      (Equiv.Set.sumCompl R).symm.trans
        ((Equiv.sumCongr eRT eCompl).trans (Equiv.Set.sumCompl T))
    have hψ_on : ∀ (j : I) (hj : j ∈ R), ψ j = (eRT ⟨j, hj⟩).1 := fun j hj ↦ by
      have hsum : (Equiv.Set.sumCompl R).symm j = Sum.inl ⟨j, hj⟩ :=
        Equiv.Set.sumCompl_symm_apply_of_mem hj
      simp only [ψ, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    have hψ_off : ∀ (j : I) (hj : j ∉ R), ψ j = (eCompl ⟨j, hj⟩).1 := fun j hj ↦ by
      have hsum : (Equiv.Set.sumCompl R).symm j = Sum.inr ⟨j, hj⟩ :=
        Equiv.Set.sumCompl_symm_apply_of_notMem hj
      simp only [ψ, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.Set.sumCompl_apply_inr]
    let gBlock : ∀ j : I, P j ≃ P (ψ j) := fun j ↦
      if hj : j ∈ R then
        let i : I := (eRT ⟨j, hj⟩).1
        have hiT : i ∈ T := (eRT ⟨j, hj⟩).2
        have hχi : χf i = j := heRT_spec ⟨j, hj⟩
        have hψj : ψ j = i := hψ_on j hj
        let e_i : P (χf i) ≃ P i :=
          Classical.choose
            (collapseCard_eq_deficitCard_iff_exists_equiv.mp (hblocks i hiT).2.2)
        let castL : P j ≃ P (χf i) :=
          { toFun := fun y ↦ ⟨y.1, hχi.symm ▸ y.2⟩
            invFun := fun y ↦ ⟨y.1, hχi ▸ y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let castR : P i ≃ P (ψ j) :=
          { toFun := fun x ↦ ⟨x.1, hψj.symm ▸ x.2⟩
            invFun := fun x ↦ ⟨x.1, hψj ▸ x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        castL.trans (e_i.trans castR)
      else
        have hcard : Cardinal.mk (P j) = Cardinal.mk (P (ψ j)) := by
          rw [hψ_off j hj]
          exact (heCompl_card ⟨j, hj⟩).symm
        Classical.choice (Cardinal.eq.mp hcard)
    let gFun : X → X := fun x ↦ (gBlock (hP.index x) ⟨x, hP.mem_index x⟩).1
    have hgFun_apply : ∀ {j : I} (x : P j), gFun x.1 = (gBlock j x).1 := by
      intro j ⟨x, hx⟩
      have hj : hP.index x = j := hP.mem_iff_index_eq.mp hx
      subst hj
      rfl
    have hgFun_index : ∀ x : X, hP.index (gFun x) = ψ (hP.index x) := fun x ↦
      hP.mem_iff_index_eq.mp (gBlock (hP.index x) ⟨x, hP.mem_index x⟩).2
    have hgFun_double : ∀ ⦃x y : X⦄, hP.setoid x y ↔ hP.setoid (gFun x) (gFun y) := fun x y ↦ by
      change hP.index x = hP.index y ↔ hP.index (gFun x) = hP.index (gFun y)
      rw [hgFun_index, hgFun_index]
      exact ψ.injective.eq_iff.symm
    have hgFun_bij : Function.Bijective gFun := by
      refine ⟨fun x₁ x₂ heq ↦ ?_, fun y ↦ ?_⟩
      · have hj : hP.index x₁ = hP.index x₂ := hgFun_double.mpr (by rw [heq])
        let j : I := hP.index x₁
        have hx₁ : gFun x₁ = (gBlock j ⟨x₁, hP.mem_index x₁⟩).1 :=
          hgFun_apply ⟨x₁, hP.mem_index x₁⟩
        have hx₂_mem : x₂ ∈ P j := hP.mem_iff_index_eq.mpr hj.symm
        have hx₂ : gFun x₂ = (gBlock j ⟨x₂, hx₂_mem⟩).1 := hgFun_apply ⟨x₂, hx₂_mem⟩
        have hsub : gBlock j ⟨x₁, hP.mem_index x₁⟩ = gBlock j ⟨x₂, hx₂_mem⟩ :=
          Subtype.ext (hx₁.symm.trans (heq.trans hx₂))
        exact congrArg Subtype.val ((gBlock j).injective hsub)
      · let j : I := ψ.symm (hP.index y)
        have hy : y ∈ P (ψ j) := by
          rw [ψ.apply_symm_apply]
          exact hP.mem_index y
        let x : P j := (gBlock j).symm ⟨y, hy⟩
        refine ⟨x.1, ?_⟩
        rw [hgFun_apply x]
        exact congrArg Subtype.val ((gBlock j).apply_symm_apply ⟨y, hy⟩)
    let g : Semigroup.EndRight X := Semigroup.EndRight.of X gFun
    have hgPerm : g ∈ partitionPermMonoid hP :=
      (mem_partitionPermMonoid_iff hP).mpr ⟨hgFun_double, hgFun_bij⟩
    rw [partitionPermMonoid_def, Submonoid.mem_map] at hgPerm
    obtain ⟨gSub, hgUnit, hgEq⟩ := hgPerm
    obtain ⟨u, rfl⟩ := (IsUnit.mem_submonoid_iff gSub).mp hgUnit
    refine ⟨u, Subtype.ext (Semigroup.EndRight.ext fun z ↦ ?_)⟩
    have hu_apply : (u : partitionMonoid hP).1.unop (f.1.unop z) = gFun (f.1.unop z) :=
      congrArg (fun m : Semigroup.EndRight X ↦ m.unop (f.1.unop z)) hgEq
    change f.1.unop ((u : partitionMonoid hP).1.unop (f.1.unop z)) = f.1.unop z
    rw [hu_apply]
    let j : I := χf (hP.index z)
    have hjR : j ∈ R := ⟨hP.index z, rfl⟩
    have hfz_mem : f.1.unop z ∈ P j :=
      image_block_subset_charMap hP f.2 (hP.index z) ⟨z, hP.mem_index z, rfl⟩
    rw [hgFun_apply ⟨f.1.unop z, hfz_mem⟩]
    let i : I := (eRT ⟨j, hjR⟩).1
    have hiT : i ∈ T := (eRT ⟨j, hjR⟩).2
    have hχi : χf i = j := heRT_spec ⟨j, hjR⟩
    have himg := (hblocks i hiT).2.1
    have hfz_in_img : f.1.unop z ∈ f.1.unop '' (P i) := by
      rw [himg]
      refine ⟨?_, z, rfl⟩
      change f.1.unop z ∈ P (χf i)
      rwa [hχi]
    obtain ⟨x', hx'Pi, hx'eq⟩ := hfz_in_img
    have he_spec :=
      Classical.choose_spec
        (collapseCard_eq_deficitCard_iff_exists_equiv.mp (hblocks i hiT).2.2)
        ⟨x', hx'Pi⟩
    let e_i : P (χf i) ≃ P i :=
      Classical.choose
        (collapseCard_eq_deficitCard_iff_exists_equiv.mp (hblocks i hiT).2.2)
    have hgBlock_eq :
        (gBlock j ⟨f.1.unop z, hfz_mem⟩).1 = (e_i (blockMap hP f.2 i ⟨x', hx'Pi⟩)).1 := by
      dsimp only [gBlock]
      rw [dite_eq_left hjR]
      have harg :
          (⟨f.1.unop z, hχi.symm ▸ hfz_mem⟩ : P (χf i)) = blockMap hP f.2 i ⟨x', hx'Pi⟩ :=
        Subtype.ext hx'eq.symm
      change (e_i ⟨f.1.unop z, hχi.symm ▸ hfz_mem⟩).1 =
        (e_i (blockMap hP f.2 i ⟨x', hx'Pi⟩)).1
      rw [harg]
    rw [hgBlock_eq]
    exact (congrArg Subtype.val he_spec).trans hx'eq

/-- Forward necessity for unit-regular elements in $T(X, \mathcal{P})$: if $f$ is unit-regular in
$T(X, \mathcal{P})$, then $\chi^{(f)}$ is unit-regular in $T(I)$ and for every
$j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $|P_i| = |P_j|$,
$f(P_i) = P_j \cap \mathrm{im}(f)$, and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_partitionMonoid_imp {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : partitionMonoid hP} (hf : Monoid.IsUnitRegularElem f) :
    Monoid.IsUnitRegularElem (charHom hP f) ∧
      ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
        Cardinal.mk (P i) = Cardinal.mk (P j) ∧
          f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
            Function.collapseCard (blockMap hP f.2 i) =
              Function.deficitCard (blockMap hP f.2 i) := by
  refine ⟨isUnitRegularElem_charHom hP hf, fun j ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨T, hT, hblocks, _⟩ := (isUnitRegularElem_partitionMonoid_iff hP).mp hf
  obtain ⟨i, hik, hiT⟩ := (Setoid.isTransversal_iff_existsUnique_rel.mp hT k).exists
  have hij : (charHom hP f).unop i = j := hik.trans hk
  obtain ⟨hcard, himg, hcol⟩ := hblocks i hiT
  refine ⟨i, ?_, ?_, hcol⟩
  · rwa [hij] at hcard
  · rwa [hij] at himg

private lemma exists_transversal_of_range_cond {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : partitionMonoid hP}
    (hcond : ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
      Cardinal.mk (P i) = Cardinal.mk (P j) ∧
        f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
          Function.collapseCard (blockMap hP f.2 i) =
            Function.deficitCard (blockMap hP f.2 i)) :
    ∃ T : Set I,
      (Setoid.ker (charHom hP f).unop).IsTransversal T ∧
        ∀ i ∈ T,
          Cardinal.mk (P i) = Cardinal.mk (P ((charHom hP f).unop i)) ∧
            f.1.unop '' (P i) = P ((charHom hP f).unop i) ∩ Set.range f.1.unop ∧
              Function.collapseCard (blockMap hP f.2 i) =
                Function.deficitCard (blockMap hP f.2 i) := by
  classical
  let R : Set I := Set.range (charHom hP f).unop
  let sec : R → I := fun j ↦ Classical.choose (hcond j.1 j.2)
  have hsec_spec : ∀ j : R,
      Cardinal.mk (P (sec j)) = Cardinal.mk (P j.1) ∧
        f.1.unop '' (P (sec j)) = P j.1 ∩ Set.range f.1.unop ∧
          Function.collapseCard (blockMap hP f.2 (sec j)) =
            Function.deficitCard (blockMap hP f.2 (sec j)) :=
    fun j ↦ Classical.choose_spec (hcond j.1 j.2)
  have hsec_char : ∀ j : R, (charHom hP f).unop (sec j) = j.1 := fun j ↦
    charMap_eq_of_image_eq_inter_range hP f.2 j.2 (hsec_spec j).2.1
  let T : Set I := Set.range sec
  have hT : (Setoid.ker (charHom hP f).unop).IsTransversal T := by
    rw [Setoid.isTransversal_iff_existsUnique_rel]
    intro m
    let jm : R := ⟨(charHom hP f).unop m, m, rfl⟩
    refine ⟨sec jm, ⟨hsec_char jm, jm, rfl⟩, ?_⟩
    rintro i ⟨him, j, rfl⟩
    have hj : j = jm := Subtype.ext ((hsec_char j).symm.trans him)
    rw [hj]
  refine ⟨T, hT, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨hcard, himg, hcol⟩ := hsec_spec j
  have hj_eq : (charHom hP f).unop (sec j) = j.1 := hsec_char j
  refine ⟨?_, ?_, hcol⟩
  · rwa [hj_eq]
  · rwa [hj_eq]

/-- When the index type $I$ is finite, an element $f \in T(X, \mathcal{P})$ is unit-regular if and
only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for each $j \in \mathrm{im}(\chi^{(f)})$ there
exists $i \in I$ with $|P_i| = |P_j|$, $f(P_i) = P_j \cap \mathrm{im}(f)$, and
$\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_partitionMonoid_iff_of_finite_index {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite I] {f : partitionMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charHom hP f) ∧
        ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P j) ∧
            f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
              Function.collapseCard (blockMap hP f.2 i) =
                Function.deficitCard (blockMap hP f.2 i) := by
  refine ⟨isUnitRegularElem_partitionMonoid_imp hP, fun ⟨_, hcond⟩ ↦ ?_⟩
  obtain ⟨T, hT, hblocks⟩ := exists_transversal_of_range_cond hP hcond
  refine (isUnitRegularElem_partitionMonoid_iff hP).mpr ⟨T, hT, hblocks, fun k ↦ ?_⟩
  let R : Set I := Set.range (charHom hP f).unop
  let Fc : Type v := {j : I // Cardinal.mk (P j) = Cardinal.mk (P k)}
  let A : Set Fc := {x : Fc | x.1 ∈ T}
  let B : Set Fc := {x : Fc | x.1 ∈ R}
  have hT_rel := Setoid.isTransversal_iff_existsUnique_rel.mp hT
  let φ : A → B := fun x ↦
    ⟨⟨(charHom hP f).unop x.1.1, (hblocks x.1.1 x.2).1.symm.trans x.1.2⟩, x.1.1, rfl⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ heq ↦ ?_, fun ⟨⟨j, hjc⟩, m, hjm⟩ ↦ ?_⟩
    · have hχ : (charHom hP f).unop x₁.1.1 = (charHom hP f).unop x₂.1.1 :=
        congrArg (fun b : B ↦ b.1.1) heq
      exact Subtype.ext (Subtype.ext ((hT_rel x₂.1.1).unique ⟨hχ, x₁.2⟩ ⟨rfl, x₂.2⟩))
    · obtain ⟨i, ⟨him, hiT⟩, _⟩ := hT_rel m
      have hij : (charHom hP f).unop i = j := him.trans hjm
      have hic : Cardinal.mk (P i) = Cardinal.mk (P k) := by
        have hbi := (hblocks i hiT).1
        rw [hij] at hbi
        exact hbi.trans hjc
      exact ⟨⟨⟨i, hic⟩, hiT⟩, Subtype.ext (Subtype.ext hij)⟩
  have hAB : Cardinal.mk A = Cardinal.mk B := Cardinal.mk_congr (Equiv.ofBijective φ hφ_bij)
  have hcompl : Cardinal.mk ↑(Aᶜ : Set Fc) = Cardinal.mk ↑(Bᶜ : Set Fc) :=
    Cardinal.mk_compl_eq_mk_compl_finite_same hAB
  let eL : ↑(Aᶜ : Set Fc) ≃ {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} :=
    ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun j ↦ ⟨⟨j.1, j.2.2⟩, j.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : ↑(Bᶜ : Set Fc) ≃ {j : I | j ∉ R ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} :=
    ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun j ↦ ⟨⟨j.1, j.2.2⟩, j.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Cardinal.mk_congr eL).symm.trans (hcompl.trans (Cardinal.mk_congr eR))

/-- When the underlying set $X$ is finite, an element $f \in T(X, \mathcal{P})$ is unit-regular if
and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for each $j \in \mathrm{im}(\chi^{(f)})$
there exists $i \in I$ with $|P_i| = |P_j|$, $f(P_i) = P_j \cap \mathrm{im}(f)$, and
$\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_partitionMonoid_iff_of_finite {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite X] {f : partitionMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charHom hP f) ∧
        ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P j) ∧
            f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
              Function.collapseCard (blockMap hP f.2 i) =
                Function.deficitCard (blockMap hP f.2 i) := by
  let : Finite I := Finite.of_injective hP.some (Function.LeftInverse.injective hP.index_some)
  exact isUnitRegularElem_partitionMonoid_iff_of_finite_index hP

/-- When the partition $\mathcal{P}$ is uniform (all blocks have equal cardinality), an element
$f \in T(X, \mathcal{P})$ is unit-regular if and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and
for each $j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $|P_i| = |P_j|$,
$f(P_i) = P_j \cap \mathrm{im}(f)$, and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_partitionMonoid_iff_of_isUniform {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (hunif : hP.setoid.IsUniform)
    {f : partitionMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charHom hP f) ∧
        ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P j) ∧
            f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
              Function.collapseCard (blockMap hP f.2 i) =
                Function.deficitCard (blockMap hP f.2 i) := by
  refine ⟨isUnitRegularElem_partitionMonoid_imp hP, fun ⟨hchar, hcond⟩ ↦ ?_⟩
  obtain ⟨T, hT, hblocks⟩ := exists_transversal_of_range_cond hP hcond
  refine (isUnitRegularElem_partitionMonoid_iff hP).mpr ⟨T, hT, hblocks, fun k ↦ ?_⟩
  have hmem_classes : ∀ m : I, P m ∈ hP.setoid.classes := fun m ↦ by
    refine ⟨hP.some m, Set.ext fun x ↦ ?_⟩
    change x ∈ P m ↔ hP.index x = hP.index (hP.some m)
    rw [hP.index_some, hP.mem_iff_index_eq]
  have hunif_card : ∀ m : I, Cardinal.mk (P m) = Cardinal.mk (P k) := fun m ↦
    Setoid.isUniform_iff_cardinal_eq.mp hunif (hmem_classes m) (hmem_classes k)
  let χf : I → I := fun i ↦ (charHom hP f).unop i
  have hsemi : Function.collapseCard χf = Function.deficitCard χf :=
    isSemiBalanced_iff.mp (isUnitRegularElem_endRight_iff_isSemiBalanced.mp hchar)
  have hT' : (Setoid.ker χf).IsTransversal T := hT
  rw [Function.collapseCard_eq_cardinal_compl hT', Function.deficitCard_def] at hsemi
  have hsetL : {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} = Tᶜ :=
    Set.ext fun j ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hunif_card j⟩⟩
  have hsetR :
      {j : I | j ∉ Set.range (charHom hP f).unop ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} =
        (Set.range χf)ᶜ :=
    Set.ext fun j ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hunif_card j⟩⟩
  rw [hsetL, hsetR]
  exact hsemi

/-- Explicit counterexample showing that on an infinite index set with non-uniform block sizes
($X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$ partitioned into singleton blocks and
two-element blocks), a transformation $f \in T(X, \mathcal{P})$ can satisfy both
$\chi^{(f)} \in \mathrm{ureg}(T(I))$ and the block condition on $\mathrm{im}(\chi^{(f)})$ while
failing to be unit-regular in $T(X, \mathcal{P})$. -/
theorem exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond :
    ∃ (X I : Type) (P : I → Set X) (hP : IndexedPartition P) (f : partitionMonoid hP),
      Nonempty X ∧
        Monoid.IsUnitRegularElem (charHom hP f) ∧
        (∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P j) ∧
            f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
              Function.collapseCard (blockMap hP f.2 i) =
                Function.deficitCard (blockMap hP f.2 i)) ∧
        ¬ Monoid.IsUnitRegularElem f := by
  let X : Type := ℕ ⊕ (ℕ × Bool)
  let I : Type := ℕ ⊕ ℕ
  let idx : X → I := Sum.elim Sum.inl (fun p ↦ Sum.inr p.1)
  let sm : I → X := Sum.elim Sum.inl (fun n ↦ Sum.inr (n, false))
  let P : I → Set X := fun i ↦ {x : X | idx x = i}
  let hP : IndexedPartition P :=
    ⟨fun hx₁ hx₂ ↦ hx₁.symm.trans hx₂, sm, fun i ↦ by cases i <;> rfl, idx, fun _ ↦ rfl⟩
  let fn : X → X := fun
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl (n + 1) => Sum.inl n
    | Sum.inr (n, b) => Sum.inr (n + 1, b)
  have hfn_mem : Semigroup.EndRight.of X fn ∈ partitionMonoid hP := by
    rw [mem_partitionMonoid_iff]
    rintro ((_ | n) | n)
    · refine ⟨Sum.inl 0, ?_⟩
      rintro _ ⟨k | p, hx, rfl⟩
      · have hk : k = 0 := Sum.inl.inj hx; subst hk; rfl
      · cases hx
    · refine ⟨Sum.inl n, ?_⟩
      rintro _ ⟨k | p, hx, rfl⟩
      · have hk : k = n + 1 := Sum.inl.inj hx; subst hk; rfl
      · cases hx
    · refine ⟨Sum.inr (n + 1), ?_⟩
      rintro _ ⟨k | ⟨k, b⟩, hx, rfl⟩
      · cases hx
      · have hk : k = n := Sum.inr.inj hx; subst hk; rfl
  let f : partitionMonoid hP := ⟨Semigroup.EndRight.of X fn, hfn_mem⟩
  let χf : I → I := fun i ↦ (charHom hP f).unop i
  have hrange_χ : Set.range χf = {Sum.inr 0}ᶜ := by
    ext j
    refine ⟨fun ⟨i, hi⟩ hj ↦ ?_, fun hj ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hj; subst hj
      rcases i with (_ | n) | n <;> cases hi
    · rcases j with m | (_ | m)
      · exact ⟨Sum.inl (m + 1), rfl⟩
      · exact (hj rfl).elim
      · exact ⟨Sum.inr m, rfl⟩
  let T₀ : Set I := {Sum.inl 0}ᶜ
  have hT₀ : (Setoid.ker χf).IsTransversal T₀ := by
    rw [Setoid.isTransversal_iff_existsUnique_rel]
    rintro ((_ | m) | m)
    · refine ⟨Sum.inl 1, ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | (_ | n)) | n) ⟨hrel, hmem⟩
      · exact (hmem rfl).elim
      · rfl
      · cases hrel
      · cases hrel
    · refine ⟨Sum.inl (m + 1), ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | n) | n) ⟨hrel, hmem⟩
      · exact (hmem rfl).elim
      · exact congrArg Sum.inl (congrArg Nat.succ (Sum.inl.inj hrel))
      · cases hrel
    · refine ⟨Sum.inr m, ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | n) | n) ⟨hrel, _⟩
      · cases hrel
      · cases hrel
      · exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj hrel))
  have hchar_ureg : Monoid.IsUnitRegularElem (charHom hP f) := by
    rw [isUnitRegularElem_endRight_iff_isSemiBalanced, isSemiBalanced_iff]
    change Function.collapseCard χf = Function.deficitCard χf
    rw [Function.collapseCard_eq_cardinal_compl hT₀, Function.deficitCard_def, hrange_χ,
      compl_compl, compl_compl, Cardinal.mk_singleton, Cardinal.mk_singleton]
  have hPinl_equiv : ∀ m : ℕ, P (Sum.inl m) ≃ Unit := fun m ↦
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨Sum.inl m, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | p
        · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj hx).symm)
        · cases hx
      right_inv := fun _ ↦ rfl }
  have hPinr_equiv : ∀ m : ℕ, P (Sum.inr m) ≃ Bool := fun m ↦
    { toFun := fun x ↦ Sum.elim (fun _ ↦ false) Prod.snd x.1
      invFun := fun b ↦ ⟨Sum.inr (m, b), rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | ⟨k, b⟩
        · cases hx
        · have hk : k = m := Sum.inr.inj hx
          exact Subtype.ext (congrArg (fun n ↦ Sum.inr (n, b)) hk.symm)
      right_inv := fun _ ↦ rfl }
  refine ⟨X, I, P, hP, f, ⟨Sum.inl 0⟩, hchar_ureg, ?_, ?_⟩
  · intro j hj
    have hj' : j ∈ Set.range χf := hj
    rw [hrange_χ] at hj'
    rcases j with m | (_ | m)
    · refine ⟨Sum.inl (m + 1),
        (Cardinal.mk_congr (hPinl_equiv (m + 1))).trans (Cardinal.mk_congr (hPinl_equiv m)).symm,
        Set.ext fun y ↦ ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨k | p, hx, rfl⟩
        · have hk : k = m + 1 := Sum.inl.inj hx
          rw [hk]
          exact ⟨rfl, Sum.inl (m + 1), rfl⟩
        · cases hx
      · rintro ⟨hy, _⟩
        rcases y with k | p
        · have hk : k = m := Sum.inl.inj hy
          rw [hk]
          exact ⟨Sum.inl (m + 1), rfl, rfl⟩
        · cases hy
      · let : Finite (P (Sum.inl (m + 1))) := Finite.of_equiv Unit (hPinl_equiv (m + 1)).symm
        exact Function.collapseCard_eq_deficitCard_of_finite
          ((Cardinal.mk_congr (hPinl_equiv (m + 1))).trans
            (Cardinal.mk_congr (hPinl_equiv m)).symm) _
    · exact (hj' rfl).elim
    · refine ⟨Sum.inr m,
        (Cardinal.mk_congr (hPinr_equiv m)).trans (Cardinal.mk_congr (hPinr_equiv (m + 1))).symm,
        Set.ext fun y ↦ ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨k | ⟨k, b⟩, hx, rfl⟩
        · cases hx
        · have hk : k = m := Sum.inr.inj hx
          rw [hk]
          exact ⟨rfl, Sum.inr (m, b), rfl⟩
      · rintro ⟨hy, _⟩
        rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = m + 1 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (m, b), rfl, rfl⟩
      · let : Finite (P (Sum.inr m)) := Finite.of_equiv Bool (hPinr_equiv m).symm
        exact Function.collapseCard_eq_deficitCard_of_finite
          ((Cardinal.mk_congr (hPinr_equiv m)).trans
            (Cardinal.mk_congr (hPinr_equiv (m + 1))).symm) _
  · intro hf_ureg
    obtain ⟨T, hT, _, hfiber⟩ := (isUnitRegularElem_partitionMonoid_iff hP).mp hf_ureg
    have hT_inr : ∀ n : ℕ, Sum.inr n ∈ T := fun n ↦ by
      obtain ⟨i, hi_eq, hiT⟩ :=
        (Setoid.isTransversal_iff_existsUnique_rel.mp hT (Sum.inr n)).exists
      have hi_eq' : χf i = χf (Sum.inr n) := hi_eq
      have hinr : i = Sum.inr n := by
        rcases i with (_ | m) | m
        · cases hi_eq'
        · cases hi_eq'
        · exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj hi_eq'))
      exact hinr ▸ hiT
    have hcard_ne : ∀ m : ℕ, Cardinal.mk (P (Sum.inl m)) ≠ Cardinal.mk (P (Sum.inr 0)) := by
      intro m heq
      obtain ⟨e⟩ := Cardinal.eq.mp heq
      let eBU : Bool ≃ Unit := (hPinr_equiv 0).symm.trans (e.symm.trans (hPinl_equiv m))
      exact Bool.false_ne_true (eBU.injective (Subsingleton.elim _ _))
    have hemptyL :
        IsEmpty ↑{j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} := by
      refine ⟨fun ⟨j, hjT, hjc⟩ ↦ ?_⟩
      rcases j with m | m
      · exact hcard_ne m hjc
      · exact hjT (hT_inr m)
    have hzeroL :
        Cardinal.mk {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} = 0 :=
      Cardinal.mk_eq_zero _
    have hneR :
        Cardinal.mk {j : I | j ∉ Set.range (charHom hP f).unop ∧
          Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} ≠ 0 := by
      rw [Cardinal.mk_ne_zero_iff]
      refine ⟨⟨Sum.inr 0, fun hmem ↦ ?_, rfl⟩⟩
      have hmem' : Sum.inr 0 ∈ Set.range χf := hmem
      rw [hrange_χ] at hmem'
      exact hmem' rfl
    exact hneR ((hfiber (Sum.inr 0)).symm.trans hzeroL)

end UnitRegularPartitionMonoid

end Papers.arxiv_2102_10282
