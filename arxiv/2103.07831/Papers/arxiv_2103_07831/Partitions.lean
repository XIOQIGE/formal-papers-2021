module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots

/-!
# Ordered Set Partitions, Multiset Partitions, Compositions, and Binomial Identities

This module develops the combinatorial infrastructure and polynomial/binomial lemmas from Section 2
of Mario DeFranco, "On Taylor series of zeros with general base function" (`arXiv:2103.07831v1`):

- **Ordered set partitions $S(H, k)$ and $S(N, k)$ (`OrderedSetPartition`)**:
  Ordered tuples of `k` nonempty pairwise-disjoint finsets covering `H : Finset ℕ` ordered
  strictly by their minimum elements, with `Fintype` structure, bijection
  `orderedSetPartitionEquivFinpartition` onto `{ P : Finpartition H // P.parts.card = k }`,
  specializations `setPartitionsNat` ($S(N, k)$ on $[1, N]$) and `setPartitionsFin` (on
  `Finset.range N`) related by `setPartitionsNatEquivFin`, the splitting equivalence
  `orderedSetPartitionRangeSuccEquiv` isolating the block containing `N` in `Finset.range (N + 1)`,
  and the $k$-fold splitting identity `nsmul_sum_finpartition_insert_eq` for `Finpartition`.
- **Multiset partitions $\mathrm{Parts}(I, k)$ and equivalence (`multisetPartOfSetPart`,
  `PartsEquiv`)**:
  Mapping `s : OrderedSetPartition (Finset.range I.length) k` to the `k`-tuple of sublists
  extracted from `I : List (Fin d)`, the permutation equivalence relation `PartsEquiv` on
  `Fin k → List (Fin d)`, and the exact factorial counting formula
  `card_filter_partsEquiv_mul`.
- **Weak compositions $C(r)$ (`CompSeq`, `compSeqFinset`)**:
  Finitely supported sequences `μ : ℕ →₀ ℕ` with `μ 0 = 0` and total sum `r`, finite support
  truncation `compSeqFinset r` inside `Finset.Icc 1 (r + 1)`, tail sum `compTailSum`, tail weight
  `compTailWeight`, and membership criteria `mem_compSeqFinset_iff` and
  `compTailWeight_le_imp_mem_compSeqFinset`.
- **Falling factorial addition and Newton interpolation (`fallingFactorial_add`, `ringChoose_add`,
  `newton_series_eval`)**:
  The Chu--Vandermonde identities for descending Pochhammer polynomials and binomial-ring
  coefficients, and Newton's forward-difference interpolation formula at $1, 2, \dots, m + 1$
  for polynomials of degree at most $m$ over any field of characteristic zero.

## Main declarations

- `Papers.arxiv_2103_07831.OrderedSetPartition`, `orderedSetPartitionEquivFinpartition`,
  `setPartitionsNat`, `setPartitionsFin`, `setPartitionsNatEquivFin`,
  `orderedSetPartitionRangeSuccEquiv`, `nsmul_sum_finpartition_insert_eq`
- `Papers.arxiv_2103_07831.multisetPartOfSetPart`, `PartsEquiv`, `partsEquiv_equivalence`,
  `partClassFinset`, `partClassMult`, `card_filter_partsEquiv_mul`
- `Papers.arxiv_2103_07831.CompSeq`, `compSeqFinset`, `compTailSum`, `compTailWeight`,
  `mem_compSeqFinset_iff`, `compTailWeight_le_imp_mem_compSeqFinset`
- `Papers.arxiv_2103_07831.fallingFactorial_add`, `ringChoose_add`, `newton_series_eval`

## Source correspondence

Source file: `main.tex` (`arXiv:2103.07831v1`, Section 2):

- Section 2.1 (`S(H, k)` and `S(N, k)`): `OrderedSetPartition`,
  `orderedSetPartitionEquivFinpartition`, `setPartitionsNat`, `setPartitionsFin`,
  `setPartitionsNatEquivFin`, `orderedSetPartitionRangeSuccEquiv`,
  `nsmul_sum_finpartition_insert_eq`.
- Section 2.1 ($\mathrm{Parts}(I, k)$ and equivalence): `multisetPartOfSetPart`, `PartsEquiv`,
  `partsEquiv_equivalence`, `partClassFinset`, `partClassMult`, `card_filter_partsEquiv_mul`.
- Section 2.1 ($C(r)$): `CompSeq`, `compSeqFinset`, `compTailSum`, `compTailWeight`,
  `mem_compSeqFinset_iff`, `compTailWeight_le_imp_mem_compSeqFinset`.
- ``: `fallingFactorial_add`, `ringChoose_add`.
- ``: `newton_series_eval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open scoped Finset

/-! ### Ordered set partitions `S(H, k)` and `S(N, k)` -/

/-- An ordered set partition of `H : Finset ℕ` into `k` nonempty pairwise-disjoint parts ordered
strictly by their minimum elements. -/
@[ext]
structure OrderedSetPartition (H : Finset ℕ) (k : ℕ) where
  /-- The `k`-tuple of parts. -/
  parts : Fin k → Finset ℕ
  /-- Every part is nonempty. -/
  nonempty : ∀ i, (parts i).Nonempty
  /-- Distinct indices give disjoint parts. -/
  pairwiseDisjoint : Pairwise (fun i j ↦ Disjoint (parts i) (parts j))
  /-- The union of all parts equals `H`. -/
  biUnion_eq : Finset.univ.biUnion parts = H
  /-- Parts are strictly increasing in their minimum element. -/
  min_strictMono : StrictMono (fun i ↦ (parts i).min' (nonempty i))

/-- Decidable equality on `OrderedSetPartition H k` induced by extensionality on `parts`. -/
instance instDecidableEqOrderedSetPartition (H : Finset ℕ) (k : ℕ) :
    DecidableEq (OrderedSetPartition H k) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.parts = s₂.parts) OrderedSetPartition.ext_iff.symm

namespace OrderedSetPartition

variable {H : Finset ℕ} {k : ℕ}

/-- The parts map `s.parts : Fin k → Finset ℕ` is injective. -/
theorem parts_injective (s : OrderedSetPartition H k) : Function.Injective s.parts :=
  fun _ _ hij ↦ s.min_strictMono.injective (by simp [hij])

@[simp]
theorem parts_inj (s : OrderedSetPartition H k) {i j : Fin k} : s.parts i = s.parts j ↔ i = j :=
  s.parts_injective.eq_iff

/-- Every part of `s` is a subset of `H`. -/
theorem subset (s : OrderedSetPartition H k) (i : Fin k) : s.parts i ⊆ H := by
  intro x hx; rw [← s.biUnion_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

/-- Any element of a part of `s` belongs to `H`. -/
theorem mem_of_mem_parts (s : OrderedSetPartition H k) {i : Fin k} {x : ℕ}
    (hx : x ∈ s.parts i) : x ∈ H := s.subset i hx

/-- Two parts sharing an element have the same index. -/
theorem eq_of_mem (s : OrderedSetPartition H k) {i j : Fin k} {x : ℕ}
    (hi : x ∈ s.parts i) (hj : x ∈ s.parts j) : i = j := by
  by_contra hij; exact Finset.disjoint_left.mp (s.pairwiseDisjoint hij) hi hj

/-- Every element of `H` belongs to a unique part of `s`. -/
theorem existsUnique_part (s : OrderedSetPartition H k) {x : ℕ} (hx : x ∈ H) :
    ∃! i : Fin k, x ∈ s.parts i := by
  rw [← s.biUnion_eq, Finset.mem_biUnion] at hx
  obtain ⟨i, _, hi⟩ := hx; exact ⟨i, hi, fun j hj ↦ s.eq_of_mem hj hi⟩

/-- The cardinalities of the parts of `s` sum to `H.card`. -/
theorem sum_card_parts (s : OrderedSetPartition H k) : ∑ i : Fin k, (s.parts i).card = H.card := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ s.pairwiseDisjoint hij), s.biUnion_eq]

/-- An ordered partition into `k` nonempty parts satisfies `k ≤ H.card`. -/
theorem le_card (s : OrderedSetPartition H k) : k ≤ H.card := by
  calc
    k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (s.parts i).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (s.nonempty i)
    _ = H.card := s.sum_card_parts

/-- If `H.card < k`, there are no ordered set partitions of `H` into `k` parts. -/
theorem isEmpty_of_card_lt {H : Finset ℕ} {k : ℕ} (h : H.card < k) :
    IsEmpty (OrderedSetPartition H k) := ⟨fun s ↦ Nat.not_le_of_lt h s.le_card⟩

/-- A nonempty finset has no ordered partition into `0` parts. -/
theorem isEmpty_zero_of_nonempty {H : Finset ℕ} (h : H.Nonempty) :
    IsEmpty (OrderedSetPartition H 0) :=
  ⟨fun s ↦ by have hbi := s.biUnion_eq; simp at hbi; exact h.ne_empty hbi.symm⟩

/-- The unique ordered set partition of `∅` into `0` parts. -/
def empty : OrderedSetPartition ∅ 0 where
  parts := Fin.elim0
  nonempty i := Fin.elim0 i
  pairwiseDisjoint i := Fin.elim0 i
  biUnion_eq := by simp
  min_strictMono i := Fin.elim0 i

/-- Unique ordered set partition of the empty finset into `0` parts. -/
instance : Unique (OrderedSetPartition ∅ 0) where
  default := empty
  uniq s := by ext i; exact Fin.elim0 i

end OrderedSetPartition

/-- Equivalence between ordered set partitions of `H` with `k` parts and unordered `Finpartition H`
objects having `k` parts. -/
def orderedSetPartitionEquivFinpartition (H : Finset ℕ) (k : ℕ) :
    OrderedSetPartition H k ≃ { P : Finpartition H // P.parts.card = k } :=
  let toFinp (s : OrderedSetPartition H k) : Finpartition H :=
    { parts := Finset.univ.image s.parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
        rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
        exact s.pairwiseDisjoint fun hij ↦ hAB (congrArg s.parts hij)
      sup_parts := by
        rw [Finset.sup_image]; change Finset.univ.sup s.parts = H
        rw [Finset.sup_eq_biUnion]; simpa using s.biUnion_eq
      bot_notMem h := by
        rw [Finset.bot_eq_empty, Finset.mem_image] at h
        rcases h with ⟨i, _, hi⟩; exact (s.nonempty i).ne_empty hi }
  let partMins (P : Finpartition H) : Finset ℕ :=
    P.parts.attach.image fun A ↦ A.1.min' (P.nonempty_of_mem_parts A.2)
  let memPartMins (P : Finpartition H) (m : ℕ) :
      m ∈ partMins P ↔ ∃ A ∈ P.parts, ∃ hA : A.Nonempty, A.min' hA = m := by
    simp only [partMins, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, P.nonempty_of_mem_parts hA, h⟩, fun ⟨A, hA, _, h⟩ ↦ ⟨A, hA, h⟩⟩
  let cardPartMins (P : Finpartition H) : (partMins P).card = P.parts.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro A _ B _ hAB; dsimp only at hAB; apply Subtype.ext
    have hm : A.1.min' (P.nonempty_of_mem_parts A.2) ∈ B.1 :=
      hAB ▸ B.1.min'_mem (P.nonempty_of_mem_parts B.2)
    exact P.eq_of_mem_parts A.2 B.2 (A.1.min'_mem (P.nonempty_of_mem_parts A.2)) hm
  let partEmbMin (P : Finpartition H) (hP : P.parts.card = k) (i : Fin k) :
      ∃ (A : Finset ℕ) (hA : A ∈ P.parts),
        P.part ((partMins P).orderEmbOfFin ((cardPartMins P).trans hP) i) = A ∧
          A.min' (P.nonempty_of_mem_parts hA) =
            (partMins P).orderEmbOfFin ((cardPartMins P).trans hP) i := by
    have hmem := Finset.orderEmbOfFin_mem (partMins P) ((cardPartMins P).trans hP) i
    obtain ⟨A, hA, hne, hmin⟩ := (memPartMins P _).mp hmem
    exact ⟨A, hA, P.part_eq_of_mem hA (hmin ▸ A.min'_mem hne), hmin⟩
  let minEq {A B : Finset ℕ} (h : A = B) (hA : A.Nonempty) (hB : B.Nonempty) :
      A.min' hA = B.min' hB := by subst h; rfl
  { toFun := fun s ↦ ⟨toFinp s, by
      change (Finset.univ.image s.parts).card = k
      rw [Finset.card_image_of_injective _ s.parts_injective, Finset.card_univ, Fintype.card_fin]⟩
    invFun := fun P ↦
      let emb := (partMins P.1).orderEmbOfFin ((cardPartMins P.1).trans P.2)
      { parts := fun i ↦ P.1.part (emb i)
        nonempty := fun i ↦ by
          obtain ⟨A, hA, hpart, _⟩ := partEmbMin P.1 P.2 i
          exact hpart ▸ P.1.nonempty_of_mem_parts hA
        pairwiseDisjoint := fun i j hij ↦ by
          obtain ⟨A, hA, hpartA, hminA⟩ := partEmbMin P.1 P.2 i
          obtain ⟨B, hB, hpartB, hminB⟩ := partEmbMin P.1 P.2 j
          rw [hpartA, hpartB]
          exact P.1.disjoint hA hB fun hAB ↦
            hij (emb.injective (by rw [← hminA, ← hminB]; subst hAB; rfl))
        biUnion_eq := by
          have himg : Finset.univ.image (fun i ↦ P.1.part (emb i)) = P.1.parts := by
            ext B; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
            · rintro ⟨i, rfl⟩; obtain ⟨_, _, hpart, _⟩ := partEmbMin P.1 P.2 i; rwa [hpart]
            · intro hB
              have hr : B.min' (P.1.nonempty_of_mem_parts hB) ∈ Set.range emb := by
                rw [Finset.range_orderEmbOfFin]
                exact (memPartMins P.1 _).mpr ⟨B, hB, P.1.nonempty_of_mem_parts hB, rfl⟩
              obtain ⟨i, hi⟩ := hr
              exact ⟨i, by rw [hi]; exact P.1.part_eq_of_mem hB (B.min'_mem _)⟩
          calc
            Finset.univ.biUnion (fun i ↦ P.1.part (emb i))
                = Finset.univ.sup (fun i ↦ P.1.part (emb i)) := (Finset.sup_eq_biUnion _ _).symm
            _ = (Finset.univ.image (fun i ↦ P.1.part (emb i))).sup id := by
              rw [Finset.sup_image]; rfl
            _ = P.1.parts.sup id := by rw [himg]
            _ = H := P.1.sup_parts
        min_strictMono := fun i j hij ↦ by
          obtain ⟨A, hA, hpartA, hminA⟩ := partEmbMin P.1 P.2 i
          obtain ⟨B, hB, hpartB, hminB⟩ := partEmbMin P.1 P.2 j
          change (P.1.part (emb i)).min' _ < (P.1.part (emb j)).min' _
          rw [minEq hpartA _ (P.1.nonempty_of_mem_parts hA),
            minEq hpartB _ (P.1.nonempty_of_mem_parts hB), hminA, hminB]
          exact emb.strictMono hij }
    left_inv := fun s ↦ by
      apply OrderedSetPartition.ext; funext i; dsimp only
      have hmins : partMins (toFinp s) =
          Finset.univ.image (fun j ↦ (s.parts j).min' (s.nonempty j)) := by
        ext m; rw [memPartMins]; simp only [toFinp, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨j, hj⟩, _, h⟩ ↦ ⟨j, hj ▸ h⟩,
          fun ⟨j, h⟩ ↦ ⟨s.parts j, ⟨j, rfl⟩, s.nonempty j, h⟩⟩
      have hcard : (partMins (toFinp s)).card = k := by
        rw [cardPartMins]; simp [toFinp, Finset.card_image_of_injective _ s.parts_injective]
      have hemb : (fun j ↦ (s.parts j).min' (s.nonempty j)) =
          (partMins (toFinp s)).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun j ↦ hmins ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) s.min_strictMono
      have heq : (toFinp s).part ((partMins (toFinp s)).orderEmbOfFin _ i) =
          (toFinp s).part ((s.parts i).min' (s.nonempty i)) :=
        congrArg (fun f ↦ (toFinp s).part (f i)) hemb.symm
      exact heq.trans ((toFinp s).part_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        ((s.parts i).min'_mem (s.nonempty i)))
    right_inv := fun P ↦ by
      apply Subtype.ext; ext B; dsimp only [toFinp]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
      · rintro ⟨i, rfl⟩; obtain ⟨_, _, hpart, _⟩ := partEmbMin P.1 P.2 i; rwa [hpart]
      · intro hB
        have hr : B.min' (P.1.nonempty_of_mem_parts hB) ∈
            Set.range ((partMins P.1).orderEmbOfFin ((cardPartMins P.1).trans P.2)) := by
          rw [Finset.range_orderEmbOfFin]
          exact (memPartMins P.1 _).mpr ⟨B, hB, P.1.nonempty_of_mem_parts hB, rfl⟩
        obtain ⟨i, hi⟩ := hr
        exact ⟨i, by rw [hi]; exact P.1.part_eq_of_mem hB (B.min'_mem _)⟩ }

@[simp]
theorem orderedSetPartitionEquivFinpartition_apply_parts {H : Finset ℕ} {k : ℕ}
    (s : OrderedSetPartition H k) :
    (orderedSetPartitionEquivFinpartition H k s).1.parts = Finset.univ.image s.parts :=
  rfl

@[simp]
theorem image_parts_orderedSetPartitionEquivFinpartition_symm {H : Finset ℕ} {k : ℕ}
    (P : { P : Finpartition H // P.parts.card = k }) :
    Finset.univ.image ((orderedSetPartitionEquivFinpartition H k).symm P).parts = P.1.parts := by
  have h := congrArg (fun Q : { Q : Finpartition H // Q.parts.card = k } ↦ Q.1.parts)
    ((orderedSetPartitionEquivFinpartition H k).apply_symm_apply P)
  simpa only [orderedSetPartitionEquivFinpartition_apply_parts] using h

/-- A product over the ordered parts of `s` equals the product over the unordered parts of its
associated `Finpartition`. -/
@[to_additive /-- A sum over the ordered parts of `s` equals the sum over the unordered parts of
its associated `Finpartition`. -/]
theorem prod_parts_orderedSetPartitionEquivFinpartition {H : Finset ℕ} {k : ℕ} {M : Type*}
    [CommMonoid M] (s : OrderedSetPartition H k) (f : Finset ℕ → M) :
    ∏ i : Fin k, f (s.parts i) =
      ∏ B ∈ (orderedSetPartitionEquivFinpartition H k s).1.parts, f B := by
  rw [orderedSetPartitionEquivFinpartition_apply_parts, Finset.prod_image]
  exact fun _ _ _ _ hij ↦ s.parts_injective hij

/-- `Fintype` instance on `OrderedSetPartition H k`. -/
noncomputable instance (H : Finset ℕ) (k : ℕ) : Fintype (OrderedSetPartition H k) :=
  Fintype.ofEquiv { P : Finpartition H // P.parts.card = k }
    (orderedSetPartitionEquivFinpartition H k).symm

/-- Ordered set partitions `S(N, k)` of `{1, ..., N}` into `k` nonempty parts. -/
abbrev setPartitionsNat (N k : ℕ) : Type := OrderedSetPartition (Finset.Icc 1 N) k

/-- Ordered set partitions of `Finset.range N = {0, ..., N - 1}` into `k` nonempty parts. -/
abbrev setPartitionsFin (N k : ℕ) : Type := OrderedSetPartition (Finset.range N) k

private lemma min'_image_sub_one {A : Finset ℕ} (hA : A.Nonempty) :
    (A.image (· - 1)).min' (hA.image _) = A.min' hA - 1 := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (A.min'_mem hA))
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.sub_le_sub_right (A.min'_le a ha) 1

private lemma min'_image_add_one {A : Finset ℕ} (hA : A.Nonempty) :
    (A.image (· + 1)).min' (hA.image _) = A.min' hA + 1 := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (A.min'_mem hA))
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.add_le_add_right (A.min'_le a ha) 1

/-- Canonical bijection `S(N, k) ≃ OrderedSetPartition (Finset.range N) k` via `n ↦ n - 1`. -/
def setPartitionsNatEquivFin (N k : ℕ) : setPartitionsNat N k ≃ setPartitionsFin N k where
  toFun s :=
    { parts := fun i ↦ (s.parts i).image (· - 1)
      nonempty := fun i ↦ (s.nonempty i).image _
      pairwiseDisjoint := fun i j hij ↦ by
        dsimp only; rw [Finset.disjoint_left]; intro z hzi hzj
        obtain ⟨a, hai, _⟩ := Finset.mem_image.mp hzi
        obtain ⟨b, hbj, _⟩ := Finset.mem_image.mp hzj
        have ha1 := (Finset.mem_Icc.mp (s.mem_of_mem_parts hai)).1
        have hb1 := (Finset.mem_Icc.mp (s.mem_of_mem_parts hbj)).1
        exact Finset.disjoint_left.mp (s.pairwiseDisjoint hij) hai ((by omega : a = b) ▸ hbj)
      biUnion_eq := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨i, a, ha, rfl⟩; have := Finset.mem_Icc.mp (s.mem_of_mem_parts ha); omega
        · intro hz
          have hz1 : z + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← s.biUnion_eq, Finset.mem_biUnion] at hz1
          obtain ⟨i, _, hi⟩ := hz1; exact ⟨i, z + 1, hi, Nat.add_sub_cancel z 1⟩
      min_strictMono := fun i j hij ↦ by
        dsimp only; rw [min'_image_sub_one (s.nonempty i), min'_image_sub_one (s.nonempty j)]
        have hi1 := (Finset.mem_Icc.mp (s.mem_of_mem_parts ((s.parts i).min'_mem (s.nonempty i)))).1
        have hlt := s.min_strictMono hij; dsimp only at hlt; omega }
  invFun t :=
    { parts := fun i ↦ (t.parts i).image (· + 1)
      nonempty := fun i ↦ (t.nonempty i).image _
      pairwiseDisjoint := fun i j hij ↦ by
        dsimp only; rw [Finset.disjoint_left]; intro z hzi hzj
        obtain ⟨a, hai, _⟩ := Finset.mem_image.mp hzi
        obtain ⟨b, hbj, _⟩ := Finset.mem_image.mp hzj
        exact Finset.disjoint_left.mp (t.pairwiseDisjoint hij) hai ((by omega : a = b) ▸ hbj)
      biUnion_eq := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · rintro ⟨i, a, ha, rfl⟩; have := Finset.mem_range.mp (t.mem_of_mem_parts ha); omega
        · rintro ⟨hz1, hzN⟩
          have hzR : z - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          rw [← t.biUnion_eq, Finset.mem_biUnion] at hzR
          obtain ⟨i, _, hi⟩ := hzR; exact ⟨i, z - 1, hi, Nat.sub_add_cancel hz1⟩
      min_strictMono := fun i j hij ↦ by
        dsimp only; rw [min'_image_add_one (t.nonempty i), min'_image_add_one (t.nonempty j)]
        exact Nat.add_lt_add_right (t.min_strictMono hij) 1 }
  left_inv s := by
    ext i x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦
        h ▸ (Nat.sub_add_cancel (Finset.mem_Icc.mp (s.mem_of_mem_parts ha)).1).symm ▸ ha,
      fun hx ↦ ⟨x - 1, ⟨x, hx, rfl⟩,
        Nat.sub_add_cancel (Finset.mem_Icc.mp (s.mem_of_mem_parts hx)).1⟩⟩
  right_inv t := by ext i x; simp

@[simp]
theorem setPartitionsNatEquivFin_apply_parts (N k : ℕ) (s : setPartitionsNat N k) (i : Fin k) :
    (setPartitionsNatEquivFin N k s).parts i = (s.parts i).image (· - 1) :=
  rfl

@[simp]
theorem setPartitionsNatEquivFin_symm_apply_parts (N k : ℕ) (t : setPartitionsFin N k)
    (i : Fin k) :
    ((setPartitionsNatEquivFin N k).symm t).parts i = (t.parts i).image (· + 1) :=
  rfl

private lemma finpartition_sup_erase_part {H : Finset ℕ} (P : Finpartition H) {B : Finset ℕ}
    (hB : B ∈ P.parts) : (P.parts.erase B).sup id = H \ B := by
  ext x
  simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff]
  exact ⟨fun ⟨_, ⟨hCB, hCP⟩, hxC⟩ ↦
      ⟨P.le hCP hxC, fun hxB ↦ hCB (P.eq_of_mem_parts hCP hB hxC hxB)⟩,
    fun ⟨hxH, hxB⟩ ↦
      ⟨P.part x, ⟨fun hPB ↦ hxB (hPB ▸ P.mem_part hxH), P.part_mem.mpr hxH⟩, P.mem_part hxH⟩⟩

/-- Splitting an ordered set partition of `Finset.range (N + 1)` into `k + 1` parts at the part
containing `N`. -/
def orderedSetPartitionRangeSuccEquiv (N k : ℕ) :
    OrderedSetPartition (Finset.range (N + 1)) (k + 1) ≃
      Σ w : { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w },
        OrderedSetPartition (Finset.range (N + 1) \ w.1) k :=
  let H := Finset.range (N + 1)
  let hN : N ∈ H := Finset.mem_range.mpr (Nat.lt_succ_self N)
  let supErase (P : Finpartition H) {B : Finset ℕ} (hB : B ∈ P.parts) :
      (P.parts.erase B).sup id = H \ B := by
    ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_erase, id_eq,
      Finset.mem_sdiff]
    exact ⟨fun ⟨_, ⟨hCB, hCP⟩, hxC⟩ ↦
        ⟨P.le hCP hxC, fun hxB ↦ hCB (P.eq_of_mem_parts hCP hB hxC hxB)⟩,
      fun ⟨hxH, hxB⟩ ↦
        ⟨P.part x, ⟨fun hPB ↦ hxB (hPB ▸ P.mem_part hxH), P.part_mem.mpr hxH⟩, P.mem_part hxH⟩⟩
  let heqSub {H₁ H₂ : Finset ℕ} (hH : H₁ = H₂)
      {P₁ : { P : Finpartition H₁ // P.parts.card = k }}
      {P₂ : { P : Finpartition H₂ // P.parts.card = k }} (hp : P₁.1.parts = P₂.1.parts) :
      HEq P₁ P₂ := by subst hH; exact heq_of_eq (Subtype.ext (Finpartition.ext hp))
  let splitEquiv :
      { P : Finpartition H // P.parts.card = k + 1 } ≃
        Σ w : { w : Finset ℕ // w ⊆ H ∧ N ∈ w },
          { Q : Finpartition (H \ w.1) // Q.parts.card = k } :=
    { toFun := fun P ↦ ⟨⟨P.1.part N, P.1.part_subset N, P.1.mem_part hN⟩,
        ⟨P.1.ofSubset (Finset.erase_subset _ P.1.parts) (supErase P.1 (P.1.part_mem.mpr hN)),
          by simp [Finset.card_erase_of_mem (P.1.part_mem.mpr hN), P.2]⟩⟩
      invFun := fun x ↦ ⟨x.2.1.extend (Finset.Nonempty.ne_empty ⟨N, x.1.2.2⟩) Finset.sdiff_disjoint
        (Finset.sdiff_union_of_subset x.1.2.1), by rw [Finpartition.card_extend, x.2.2]⟩
      left_inv := fun P ↦ by
        apply Subtype.ext; ext B
        simp only [Finpartition.extend_parts, Finpartition.ofSubset_parts, Finset.mem_insert,
          Finset.mem_erase]
        have hpa : P.1.part N ∈ P.1.parts := P.1.part_mem.mpr hN
        exact ⟨by rintro (rfl | ⟨_, hB⟩); exacts [hpa, hB], fun hB ↦ by
          rcases eq_or_ne B (P.1.part N) with rfl | hne; exacts [Or.inl rfl, Or.inr ⟨hne, hB⟩]⟩
      right_inv := fun ⟨⟨w, hwH, hNw⟩, ⟨Q, _⟩⟩ ↦ by
        let P' := Q.extend (Finset.Nonempty.ne_empty ⟨N, hNw⟩) Finset.sdiff_disjoint
          (Finset.sdiff_union_of_subset hwH)
        have hPa : P'.part N = w := Finpartition.part_eq_of_mem _ (by simp [P']) hNw
        have hw_notMem : w ∉ Q.parts := fun hwQ ↦ (Finset.mem_sdiff.mp (Q.le hwQ hNw)).2 hNw
        refine Sigma.ext (Subtype.ext hPa) (heqSub (congrArg (H \ ·) hPa) ?_)
        ext B; simp only [Finpartition.ofSubset_parts, P', Finpartition.extend_parts, hPa,
          Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hne, hm⟩ ↦ hm.resolve_left hne,
          fun hB ↦ ⟨fun h ↦ hw_notMem (h ▸ hB), .inr hB⟩⟩ }
  (orderedSetPartitionEquivFinpartition H (k + 1)).trans (splitEquiv.trans
    (Equiv.sigmaCongrRight fun w ↦ (orderedSetPartitionEquivFinpartition (H \ w.1) k).symm))

theorem orderedSetPartitionRangeSuccEquiv_fst_val (N k : ℕ)
    (s : OrderedSetPartition (Finset.range (N + 1)) (k + 1)) :
    (orderedSetPartitionRangeSuccEquiv N k s).1.1 =
      (orderedSetPartitionEquivFinpartition (Finset.range (N + 1)) (k + 1) s).1.part N :=
  rfl

theorem image_parts_orderedSetPartitionRangeSuccEquiv_symm (N k : ℕ)
    (w : { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w })
    (t : OrderedSetPartition (Finset.range (N + 1) \ w.1) k) :
    Finset.univ.image ((orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩).parts =
      insert w.1 (Finset.univ.image t.parts) := by
  dsimp only [orderedSetPartitionRangeSuccEquiv, Equiv.symm_trans_apply,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  rw [image_parts_orderedSetPartitionEquivFinpartition_symm]
  simp [Finpartition.extend_parts]

/-- Splitting a product over the `k + 1` parts of
`(orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩` into the factor `f w.1` and the product
over the `k` parts of `t`. -/
@[to_additive /-- Splitting a sum over the `k + 1` parts of
`(orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩` into `f w.1` and the sum over the `k` parts
of `t`. -/]
theorem prod_parts_orderedSetPartitionRangeSuccEquiv_symm {N k : ℕ} {M : Type*} [CommMonoid M]
    (f : Finset ℕ → M)
    (w : { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w })
    (t : OrderedSetPartition (Finset.range (N + 1) \ w.1) k) :
    ∏ i : Fin (k + 1), f (((orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩).parts i) =
      f w.1 * ∏ j : Fin k, f (t.parts j) := by
  let s := (orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩
  rw [prod_parts_orderedSetPartitionEquivFinpartition s f,
    orderedSetPartitionEquivFinpartition_apply_parts,
    image_parts_orderedSetPartitionRangeSuccEquiv_symm]
  have hw_notMem : w.1 ∉ Finset.univ.image t.parts := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
    have hNw : N ∈ t.parts j := by rw [hj]; exact w.2.2
    exact (Finset.mem_sdiff.mp (t.mem_of_mem_parts hNw)).2 w.2.2
  rw [Finset.prod_insert hw_notMem, Finset.prod_image (fun i _ j _ hij ↦ t.parts_injective hij)]

/-- Sum-splitting formula over `OrderedSetPartition (Finset.range (N + 1)) (k + 1)` obtained by
isolating the part containing `N`. -/
theorem sum_prod_orderedSetPartition_range_succ {N k : ℕ} {K : Type*} [CommSemiring K]
    (g : Finset ℕ → K) :
    ∑ s : OrderedSetPartition (Finset.range (N + 1)) (k + 1), ∏ i : Fin (k + 1), g (s.parts i) =
      ∑ w ∈ (Finset.range (N + 1)).powerset.filter (N ∈ ·),
        g w * ∑ t : OrderedSetPartition (Finset.range (N + 1) \ w) k,
          ∏ j : Fin k, g (t.parts j) := by
  let _ : Fintype { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w } :=
    Fintype.subtype ((Finset.range (N + 1)).powerset.filter (N ∈ ·))
      fun w ↦ by simp [Finset.mem_powerset]
  rw [← (orderedSetPartitionRangeSuccEquiv N k).symm.sum_comp, Fintype.sum_sigma]
  have hsub :
      (∑ w : { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w },
        ∑ t : OrderedSetPartition (Finset.range (N + 1) \ w.1) k,
          ∏ i : Fin (k + 1), g (((orderedSetPartitionRangeSuccEquiv N k).symm ⟨w, t⟩).parts i)) =
      ∑ w : { w : Finset ℕ // w ⊆ Finset.range (N + 1) ∧ N ∈ w },
        g w.1 * ∑ t : OrderedSetPartition (Finset.range (N + 1) \ w.1) k,
          ∏ j : Fin k, g (t.parts j) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ prod_parts_orderedSetPartitionRangeSuccEquiv_symm g w t
  rw [hsub]; symm
  rw [← Finset.sum_coe_sort ((Finset.range (N + 1)).powerset.filter (N ∈ ·))]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp [Finset.mem_powerset])
    _ _ fun _ ↦ rfl

/-- The $k$-fold splitting identity for `Finpartition (insert a H)` with `k + 1` parts: scaling the
sum over `(k + 1)`-partitions of `insert a H` by `k` splits off each nonempty block `B ⊆ H` not
containing `a`. -/
theorem nsmul_sum_finpartition_insert_eq {H : Finset ℕ} {a : ℕ} (ha : a ∉ H) (k : ℕ)
    {K : Type*} [AddCommMonoid K] (f : Finset (Finset ℕ) → K) :
    k • ∑ P : { P : Finpartition (insert a H) // P.parts.card = k + 1 }, f P.1.parts =
      ∑ B ∈ H.powerset.filter Finset.Nonempty,
        ∑ Q : { Q : Finpartition (insert a H \ B) // Q.parts.card = k },
          f (insert B Q.1.parts) := by
  rw [Finset.smul_sum]
  have hcard : ∀ P : { P : Finpartition (insert a H) // P.parts.card = k + 1 },
      (P.1.parts.erase (P.1.part a)).card = k := fun P ↦ by
    simp [Finset.card_erase_of_mem (P.1.part_mem.mpr (Finset.mem_insert_self a H)), P.2]
  have hlhs :
      ∑ P : { P : Finpartition (insert a H) // P.parts.card = k + 1 }, k • f P.1.parts =
        ∑ x ∈ (Finset.univ : Finset { P : Finpartition (insert a H) // P.parts.card = k + 1 }).sigma
          (fun P ↦ P.1.parts.erase (P.1.part a)), f x.1.1.parts :=
    (Finset.sum_congr rfl fun P _ ↦ by rw [Finset.sum_const, hcard P]).trans
      (Finset.sum_sigma' (Finset.univ : Finset
          { P : Finpartition (insert a H) // P.parts.card = k + 1 })
        (fun P ↦ P.1.parts.erase (P.1.part a)) (fun P _ ↦ f P.1.parts))
  have hrhs :
      ∑ B ∈ H.powerset.filter Finset.Nonempty,
          ∑ Q : { Q : Finpartition (insert a H \ B) // Q.parts.card = k },
            f (insert B Q.1.parts) =
        ∑ y ∈ (H.powerset.filter Finset.Nonempty).sigma (fun B ↦
          (Finset.univ : Finset { Q : Finpartition (insert a H \ B) // Q.parts.card = k })),
          f (insert y.1 y.2.1.parts) :=
    Finset.sum_sigma' _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x hx ↦
      ⟨x.2, ⟨x.1.1.ofSubset (Finset.erase_subset x.2 x.1.1.parts)
          (finpartition_sup_erase_part x.1.1
            (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hx).2)),
        by simp [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hx).2),
            x.1.2]⟩⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powerset,
      true_and] at hx ⊢
    rcases Finset.mem_erase.mp hx with ⟨hBne, hBP⟩
    refine ⟨⟨fun y hy ↦ ?_, x.1.1.nonempty_of_mem_parts hBP⟩, trivial⟩
    rcases Finset.mem_insert.mp (x.1.1.le hBP hy) with rfl | hyH
    · exact absurd (x.1.1.part_eq_of_mem hBP hy).symm hBne
    · exact hyH
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁B := Finset.mem_of_mem_erase (Finset.mem_sigma.mp hx₁).2
    have hx₂B := Finset.mem_of_mem_erase (Finset.mem_sigma.mp hx₂).2
    have hB : x₁.2 = x₂.2 := congrArg Sigma.fst heq
    have hQ : x₁.1.1.parts.erase x₁.2 = x₂.1.1.parts.erase x₂.2 := by
      simpa using eq_of_heq (congr_arg_heq
        (fun z : (B : Finset ℕ) × { Q : Finpartition (insert a H \ B) // Q.parts.card = k } ↦
          z.2.1.parts) heq)
    have hP : x₁.1 = x₂.1 := by
      apply Subtype.ext; ext C
      rw [← Finset.insert_erase hx₁B, ← Finset.insert_erase hx₂B, hQ, hB]
    exact Sigma.ext hP (heq_of_eq hB)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
      and_true] at hy
    rcases hy with ⟨hBH, hBne⟩
    have haB : a ∉ y.1 := fun ha' ↦ ha (hBH ha')
    let P : Finpartition (insert a H) :=
      y.2.1.extend hBne.ne_empty Finset.sdiff_disjoint
        (Finset.sdiff_union_of_subset (hBH.trans (Finset.subset_insert a H)))
    have hyB_erase : y.1 ∈ P.parts.erase (P.part a) := by
      rw [Finset.mem_erase]
      refine ⟨fun hPa ↦ haB (hPa ▸ P.mem_part (Finset.mem_insert_self a H)), by simp [P]⟩
    have hy_notMem : y.1 ∉ y.2.1.parts := fun hyQ ↦ by
      obtain ⟨z, hz⟩ := hBne
      exact (Finset.mem_sdiff.mp (y.2.1.le hyQ hz)).2 hz
    refine ⟨⟨⟨P, by rw [Finpartition.card_extend, y.2.2]⟩, y.1⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hyB_erase⟩, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Finpartition.ext ?_)))
    simp only [Finpartition.ofSubset_parts, P, Finpartition.extend_parts]
    exact Finset.erase_insert hy_notMem
  · intro x hx
    simp [Finset.insert_erase (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hx).2)]

/-! ### Multiset partitions `Parts(I, k)` and equivalence counting -/

/-- The multiset partition (represented as a `k`-tuple of lists in `Fin d`) associated to an
ordered set partition `s : OrderedSetPartition (Finset.range I.length) k`. -/
def multisetPartOfSetPart {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) : Fin k → List (Fin d) :=
  fun i ↦ ((s.parts i).sort (· ≤ ·)).attach.map
    (fun ⟨j, hj⟩ ↦ I[j]'(Finset.mem_range.mp
      (s.subset i ((Finset.mem_sort (· ≤ ·)).mp hj))))

theorem multisetPartOfSetPart_def {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) :
    multisetPartOfSetPart I s i = ((s.parts i).sort (· ≤ ·)).attach.map
      (fun ⟨j, hj⟩ ↦ I[j]'(Finset.mem_range.mp
        (s.subset i ((Finset.mem_sort (· ≤ ·)).mp hj)))) :=
  rfl

/-- The sublist of `I` extracted at the positions of `s.parts i` equals `s.parts i` in length. -/
@[simp]
theorem length_multisetPartOfSetPart {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) :
    (multisetPartOfSetPart I s i).length = (s.parts i).card := by
  simp [multisetPartOfSetPart_def]

/-- Every part of `multisetPartOfSetPart I s` is nonempty. -/
theorem multisetPartOfSetPart_ne_nil {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) :
    multisetPartOfSetPart I s i ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, length_multisetPartOfSetPart]
  exact (s.nonempty i).card_pos

private lemma list_map_attach {α β : Type*} (L : List α) (f : {x // x ∈ L} → β) (g : α → β)
    (h : ∀ x hx, f ⟨x, hx⟩ = g x) : L.attach.map f = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg₂ List.cons (h a (by simp))
      (ih (fun ⟨x, hx⟩ ↦ f ⟨x, by simp [hx]⟩) (fun x hx ↦ h x (by simp [hx])))

private lemma multisetPartOfSetPart_coe_multiset {d : ℕ} (I : List (Fin d)) (d0 : Fin d) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) :
    (multisetPartOfSetPart I s i : Multiset (Fin d)) =
      (s.parts i).val.map (fun j : ℕ ↦ if h : j < I.length then I[j]'h else d0) := by
  let g : ℕ → Fin d := fun j ↦ if h : j < I.length then I[j]'h else d0
  have hl : multisetPartOfSetPart I s i = ((s.parts i).sort (· ≤ ·)).map g := by
    rw [multisetPartOfSetPart_def]
    refine list_map_attach _ _ g fun j hj ↦ ?_
    simp [g, Finset.mem_range.mp (s.subset i ((Finset.mem_sort (· ≤ ·)).mp hj))]
  have hcoe : ((((s.parts i).sort (· ≤ ·)).map g : List (Fin d)) : Multiset (Fin d)) =
      (((s.parts i).sort (· ≤ ·) : List ℕ) : Multiset ℕ).map g := rfl
  rw [hl, hcoe, Finset.sort_eq]

/-- Multiplicity of `l : Fin d` in the `i`-th part of `multisetPartOfSetPart I s`. -/
theorem count_multisetPartOfSetPart {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) (l : Fin d) :
    (multisetPartOfSetPart I s i).count l =
      #{j ∈ s.parts i | ∃ h : j < I.length, I[j]'h = l} := by
  rw [← Multiset.coe_count, multisetPartOfSetPart_coe_multiset I l s i, Multiset.count_map]
  change #{j ∈ s.parts i | _} = #{j ∈ s.parts i | _}
  congr 1; ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro hj
  simp [Finset.mem_range.mp (s.subset i hj), eq_comm]

/-- Total multiplicity of `l : Fin d` across all parts of `multisetPartOfSetPart I s` equals
`I.count l`. -/
theorem sum_count_multisetPartOfSetPart {d : ℕ} (I : List (Fin d)) {k : ℕ}
    (s : OrderedSetPartition (Finset.range I.length) k) (l : Fin d) :
    ∑ i : Fin k, (multisetPartOfSetPart I s i).count l = I.count l := by
  simp_rw [count_multisetPartOfSetPart]
  have hdisj : Pairwise (fun i₁ i₂ : Fin k ↦
      Disjoint {j ∈ s.parts i₁ | ∃ h : j < I.length, I[j]'h = l}
        {j ∈ s.parts i₂ | ∃ h : j < I.length, I[j]'h = l}) := fun i₁ i₂ hij ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro x hxi hxj
    exact Finset.disjoint_left.mp (s.pairwiseDisjoint hij)
      (Finset.mem_filter.mp hxi).1 (Finset.mem_filter.mp hxj).1
  rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hij ↦ hdisj hij)]
  have hbi : Finset.univ.biUnion (fun i : Fin k ↦
        {j ∈ s.parts i | ∃ h : j < I.length, I[j]'h = l}) =
      (Finset.univ.filter (fun j : Fin I.length ↦ I[j] = l)).map Fin.valEmbedding := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, Finset.mem_map,
      Fin.valEmbedding_apply, true_and]
    refine ⟨fun ⟨i, _, hlt, hval⟩ ↦ ⟨⟨x, hlt⟩, hval, rfl⟩, fun ⟨⟨j, hj⟩, hval, hjx⟩ ↦ ?_⟩
    subst hjx; have hjR : j ∈ Finset.range I.length := Finset.mem_range.mpr hj
    rw [← s.biUnion_eq, Finset.mem_biUnion] at hjR
    obtain ⟨i, _, hi⟩ := hjR; exact ⟨i, hi, hj, hval⟩
  rw [hbi, Finset.card_map]
  conv_rhs => rw [(List.map_getElem_finRange I).symm]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange I.length).filter _)]
  congr 1; ext x; simp [Function.comp_apply]

/-- Two `k`-tuples of lists over `Fin d` are `PartsEquiv` if a permutation of `Fin k` matches
their element multiplicities. -/
def PartsEquiv {d k : ℕ} (J J' : Fin k → List (Fin d)) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ i l, (J' (σ i)).count l = (J i).count l

theorem partsEquiv_def {d k : ℕ} (J J' : Fin k → List (Fin d)) :
    PartsEquiv J J' = (∃ σ : Equiv.Perm (Fin k), ∀ i l, (J' (σ i)).count l = (J i).count l) := rfl

/-- Decidability of `PartsEquiv`. -/
instance {d k : ℕ} : DecidableRel (@PartsEquiv d k) :=
  fun J J' ↦ decidable_of_iff
    (∃ σ : Equiv.Perm (Fin k), ∀ i l, (J' (σ i)).count l = (J i).count l)
    (Iff.of_eq (partsEquiv_def J J').symm)

theorem partsEquiv_iff_multiset {d k : ℕ} (J J' : Fin k → List (Fin d)) :
    PartsEquiv J J' ↔ ∃ σ : Equiv.Perm (Fin k),
      ∀ i : Fin k, (J' (σ i) : Multiset (Fin d)) = (J i : Multiset (Fin d)) := by
  rw [partsEquiv_def]; refine exists_congr fun σ ↦ forall_congr' fun i ↦ ?_
  rw [Multiset.ext]; simp only [Multiset.coe_count]

/-- `PartsEquiv` is an equivalence relation on `Fin k → List (Fin d)`. -/
theorem partsEquiv_equivalence (d k : ℕ) : Equivalence (@PartsEquiv d k) where
  refl _ := ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
  symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, fun i l ↦ by simpa using (hσ (σ.symm i) l).symm⟩
  trans := fun {J₁ J₂ J₃} ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁.trans σ₂, fun i l ↦ by
    change (J₃ (σ₂ (σ₁ i))).count l = (J₁ i).count l; rw [h₂ (σ₁ i) l, h₁ i l]⟩

/-- The finite set of distinct multiset classes appearing among the parts of `J`. -/
def partClassFinset {d k : ℕ} (J : Fin k → List (Fin d)) : Finset (Multiset (Fin d)) :=
  Finset.univ.image (fun i ↦ (J i : Multiset (Fin d)))

theorem partClassFinset_def {d k : ℕ} (J : Fin k → List (Fin d)) :
    partClassFinset J = Finset.univ.image (fun i ↦ (J i : Multiset (Fin d))) := rfl

@[simp]
theorem mem_partClassFinset_iff {d k : ℕ} (J : Fin k → List (Fin d)) (c : Multiset (Fin d)) :
    c ∈ partClassFinset J ↔ ∃ i : Fin k, (J i : Multiset (Fin d)) = c := by
  simp [partClassFinset_def]

/-- The multiplicity with which a multiset class `c` appears among the parts of `J`. -/
def partClassMult {d k : ℕ} (J : Fin k → List (Fin d)) (c : Multiset (Fin d)) : ℕ :=
  #{i : Fin k | (J i : Multiset (Fin d)) = c}

theorem partClassMult_def {d k : ℕ} (J : Fin k → List (Fin d)) (c : Multiset (Fin d)) :
    partClassMult J c = #{i : Fin k | (J i : Multiset (Fin d)) = c} := rfl

/-- The class multiplicities of `J : Fin k → List (Fin d)` sum to `k`. -/
theorem sum_partClassMult {d k : ℕ} (J : Fin k → List (Fin d)) :
    ∑ c ∈ partClassFinset J, partClassMult J c = k := by
  simp only [partClassFinset_def, partClassMult_def]
  calc
    ∑ c ∈ Finset.univ.image (fun i ↦ (J i : Multiset (Fin d))),
        #{i : Fin k | (J i : Multiset (Fin d)) = c}
        = (Finset.univ : Finset (Fin k)).card := by
          symm
          exact Finset.card_eq_sum_card_fiberwise (f := fun i : Fin k ↦ (J i : Multiset (Fin d)))
            (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    _ = k := Finset.card_fin k

private abbrev FiberPerm {d : ℕ} (I : List (Fin d)) : Type :=
  Π l : Fin d, Equiv.Perm { j : Fin I.length // I[j] = l }

private def fiberSigmaEquiv {d : ℕ} (I : List (Fin d)) :
    Fin I.length ≃ Σ l : Fin d, { j : Fin I.length // I[j] = l } where
  toFun j := ⟨I[j], ⟨j, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hj⟩⟩ ↦ by subst hj; rfl

private lemma fiberPerm_comp_helper {d : ℕ} (I : List (Fin d)) (g₁ g₂ : FiberPerm I)
    (j : Fin I.length) :
    ((g₁ I[(g₂ I[j] ⟨j, rfl⟩).1] ⟨(g₂ I[j] ⟨j, rfl⟩).1, rfl⟩).1 : ℕ) =
      ((g₁ I[j] (g₂ I[j] ⟨j, rfl⟩)).1 : ℕ) := by
  have h2 := (g₂ I[j] ⟨j, rfl⟩).2
  set y := g₂ I[j] ⟨j, rfl⟩
  have hcast : ∀ {l₁ l₂ : Fin d} (hl : l₁ = l₂) (a₁ : { m : Fin I.length // I[m] = l₁ })
      (a₂ : { m : Fin I.length // I[m] = l₂ }), a₁.1 = a₂.1 → (g₁ l₁ a₁).1 = (g₁ l₂ a₂).1 := by
    intro l₁ l₂ hl a₁ a₂ ha; subst hl
    exact congrArg Subtype.val (congrArg (g₁ l₁) (Subtype.ext ha))
  exact congrArg Fin.val (hcast h2 ⟨y.1, rfl⟩ y rfl)

private def fiberPermToPermFin {d : ℕ} (I : List (Fin d)) :
    FiberPerm I →* Equiv.Perm (Fin I.length) where
  toFun g := (fiberSigmaEquiv I).trans ((Equiv.sigmaCongrRight g).trans (fiberSigmaEquiv I).symm)
  map_one' := by ext j; rfl
  map_mul' g₁ g₂ := by
    ext j
    change (((g₁ * g₂) I[j] ⟨j, rfl⟩).1 : ℕ) = _
    rw [Pi.mul_apply, Equiv.Perm.mul_apply]
    exact (fiberPerm_comp_helper I g₁ g₂ j).symm

private def extendPermNat (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm ℕ where
  toFun σ :=
    { toFun := fun m ↦ if h : m < n then (σ ⟨m, h⟩ : ℕ) else m
      invFun := fun m ↦ if h : m < n then (σ.symm ⟨m, h⟩ : ℕ) else m
      left_inv := fun m ↦ by dsimp only; by_cases hm : m < n <;> simp [hm]
      right_inv := fun m ↦ by dsimp only; by_cases hm : m < n <;> simp [hm] }
  map_one' := by
    ext m
    change (if h : m < n then ((1 : Equiv.Perm (Fin n)) ⟨m, h⟩ : ℕ) else m) = m
    by_cases hm : m < n <;> simp [hm]
  map_mul' σ₁ σ₂ := by
    ext m
    change (if h : m < n then ((σ₁ * σ₂) ⟨m, h⟩ : ℕ) else m) =
      (if h : (if h' : m < n then (σ₂ ⟨m, h'⟩ : ℕ) else m) < n then (σ₁ ⟨_, h⟩ : ℕ) else _)
    by_cases hm : m < n <;> simp [hm, Equiv.Perm.mul_apply]

private def fiberPermToPermNat {d : ℕ} (I : List (Fin d)) : FiberPerm I →* Equiv.Perm ℕ :=
  (extendPermNat I.length).comp (fiberPermToPermFin I)

private lemma fiberPermToPermNat_apply_fin {d : ℕ} (I : List (Fin d)) (g : FiberPerm I)
    (j : Fin I.length) : fiberPermToPermNat I g j = ((g I[j] ⟨j, rfl⟩).1 : ℕ) := by
  simp [fiberPermToPermNat, extendPermNat, j.isLt]; rfl

private lemma getElem_fiberPermToPermNat {d : ℕ} (I : List (Fin d)) (g : FiberPerm I)
    {m : ℕ} (hm : m < I.length) :
    ∃ h' : fiberPermToPermNat I g m < I.length,
      I[fiberPermToPermNat I g m]'h' = I[m]'hm := by
  rw [fiberPermToPermNat_apply_fin I g ⟨m, hm⟩]
  exact ⟨Fin.isLt _, (g I[(⟨m, hm⟩ : Fin I.length)] ⟨⟨m, hm⟩, rfl⟩).2⟩

private def mapFinpartitionPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.range n)) : Finpartition (Finset.range n) where
  parts := P.parts.image (Finset.map (extendPermNat n σ).toEmbedding)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
    exact (Finset.disjoint_map _).mpr (P.disjoint hA' hB' fun heq ↦ hAB (congrArg _ heq))
  sup_parts := by
    rw [Finset.sup_image, Finset.sup_eq_biUnion]
    ext m; rw [Finset.mem_biUnion, Finset.mem_range]; constructor
    · rintro ⟨A', hA', hm⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm
      have ha_lt := Finset.mem_range.mp (P.le hA' ha)
      simp [extendPermNat, ha_lt]
    · intro hm
      obtain ⟨A', hA', ha'⟩ := P.exists_mem (Finset.mem_range.mpr (σ.symm ⟨m, hm⟩).isLt)
      refine ⟨A', hA', Finset.mem_map.mpr ⟨(σ.symm ⟨m, hm⟩ : ℕ), ha', ?_⟩⟩
      simp [extendPermNat]
  bot_notMem h := by
    rw [Finset.bot_eq_empty, Finset.mem_image] at h
    rcases h with ⟨A', hA', h0⟩
    rw [Finset.map_eq_empty] at h0
    exact P.ne_empty hA' h0

private instance permRangeFinpartitionMulAction (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Finpartition (Finset.range n)) where
  smul := mapFinpartitionPerm
  one_smul P := by
    refine Finpartition.ext (Finset.ext fun B ↦ ?_)
    change B ∈ P.parts.image (Finset.map (extendPermNat n 1).toEmbedding) ↔ B ∈ P.parts
    have h1 : ∀ A : Finset ℕ, A.map (1 : Equiv.Perm ℕ).toEmbedding = A := fun A ↦ by
      rw [Equiv.Perm.one_def]; ext x; simp
    rw [map_one, Finset.mem_image]
    exact ⟨fun ⟨A, hA, hAB⟩ ↦ by rwa [← hAB, h1], fun hB ↦ ⟨B, hB, h1 B⟩⟩
  mul_smul σ₁ σ₂ P := by
    refine Finpartition.ext (Finset.ext fun B ↦ ?_)
    change B ∈ P.parts.image (Finset.map (extendPermNat n (σ₁ * σ₂)).toEmbedding) ↔
      B ∈ (P.parts.image (Finset.map (extendPermNat n σ₂).toEmbedding)).image
        (Finset.map (extendPermNat n σ₁).toEmbedding)
    have hmap : ∀ A : Finset ℕ, A.map (extendPermNat n (σ₁ * σ₂)).toEmbedding =
        (A.map (extendPermNat n σ₂).toEmbedding).map (extendPermNat n σ₁).toEmbedding :=
      fun A ↦ by rw [map_mul, Finset.map_map]; rfl
    simp only [Finset.mem_image]
    exact ⟨fun ⟨A, hA, hAB⟩ ↦ ⟨A.map (extendPermNat n σ₂).toEmbedding, ⟨A, hA, rfl⟩,
        (hmap A).symm.trans hAB⟩, fun ⟨_, ⟨A, hA, rfl⟩, hAB⟩ ↦ ⟨A, hA, (hmap A).trans hAB⟩⟩

private instance fiberPermRangeMulAction {d : ℕ} (I : List (Fin d)) :
    MulAction (FiberPerm I) (Finpartition (Finset.range I.length)) :=
  MulAction.compHom _ (fiberPermToPermFin I)

private lemma card_fiberPerm {d : ℕ} (I : List (Fin d)) :
    Fintype.card (FiberPerm I) = ∏ l : Fin d, (I.count l).factorial := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Fintype.card_perm]
  congr 1
  have hI : I = (List.finRange I.length).map (fun j : Fin I.length ↦ I[j]) :=
    (List.map_getElem_finRange I).symm
  conv_rhs => rw [hI]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange I.length).filter _), Fintype.card_subtype]
  congr 1; ext j; simp [Function.comp_apply]

private noncomputable def partFiberEquiv₀ {d k : ℕ} (I : List (Fin d))
    (s : OrderedSetPartition (Finset.range I.length) k) (l : Fin d) :
    { j : Fin I.length // I[j] = l } ≃
      Σ i : Fin k, { j : Fin I.length // (j : ℕ) ∈ s.parts i ∧ I[j] = l } where
  toFun x :=
    let i' := (s.existsUnique_part (Finset.mem_range.mpr x.1.isLt)).choose
    ⟨i', ⟨x.1, (s.existsUnique_part (Finset.mem_range.mpr x.1.isLt)).choose_spec.1, x.2⟩⟩
  invFun y := ⟨y.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨i, ⟨j, hjB, _⟩⟩ ↦ by
    have hchoose : (s.existsUnique_part (Finset.mem_range.mpr j.isLt)).choose = i :=
      ((s.existsUnique_part (Finset.mem_range.mpr j.isLt)).choose_spec.2 i hjB).symm
    exact Sigma.ext hchoose (by subst hchoose; rfl)

private lemma partFiberEquiv₀_apply_of_mem {d k : ℕ} (I : List (Fin d))
    (s : OrderedSetPartition (Finset.range I.length) k) (l : Fin d)
    {j : Fin I.length} (hjl : I[j] = l) {i : Fin k} (hj : (j : ℕ) ∈ s.parts i) :
    partFiberEquiv₀ I s l ⟨j, hjl⟩ = ⟨i, ⟨j, hj, hjl⟩⟩ := by
  have hchoose : (s.existsUnique_part (Finset.mem_range.mpr j.isLt)).choose = i :=
    ((s.existsUnique_part (Finset.mem_range.mpr j.isLt)).choose_spec.2 i hj).symm
  exact Sigma.ext hchoose (by subst hchoose; rfl)

private noncomputable def assembleFiberPerm {d k : ℕ} (I : List (Fin d))
    (s₀ s : OrderedSetPartition (Finset.range I.length) k) (σ : Equiv.Perm (Fin k))
    (e : ∀ l : Fin d, ∀ i : Fin k,
      { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
        { j : Fin I.length // (j : ℕ) ∈ s.parts (σ i) ∧ I[j] = l }) : FiberPerm I :=
  fun l ↦ (partFiberEquiv₀ I s₀ l).trans
    ((Equiv.sigmaCongr σ (e l)).trans (partFiberEquiv₀ I s l).symm)

private lemma assembleFiberPerm_apply {d k : ℕ} (I : List (Fin d))
    (s₀ s : OrderedSetPartition (Finset.range I.length) k) (σ : Equiv.Perm (Fin k))
    (e : ∀ l : Fin d, ∀ i : Fin k,
      { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
        { j : Fin I.length // (j : ℕ) ∈ s.parts (σ i) ∧ I[j] = l })
    {l : Fin d} {i : Fin k} {j : Fin I.length} (hj : (j : ℕ) ∈ s₀.parts i) (hjl : I[j] = l) :
    assembleFiberPerm I s₀ s σ e l ⟨j, hjl⟩ =
      ⟨(e l i ⟨j, hj, hjl⟩).1, (e l i ⟨j, hj, hjl⟩).2.2⟩ := by
  simp only [assembleFiberPerm, Equiv.trans_apply]
  rw [partFiberEquiv₀_apply_of_mem I s₀ l hjl hj]
  rfl

private lemma equiv_coe_of_eq {d k : ℕ} {I : List (Fin d)}
    {s₀ s : OrderedSetPartition (Finset.range I.length) k} {σ : Equiv.Perm (Fin k)}
    (e : ∀ l : Fin d, ∀ i : Fin k,
      { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
        { j : Fin I.length // (j : ℕ) ∈ s.parts (σ i) ∧ I[j] = l })
    {l₁ l₂ : Fin d} (hl : l₁ = l₂) (i : Fin k) {j : Fin I.length}
    (hj : (j : ℕ) ∈ s₀.parts i) (h₁ : I[j] = l₁) (h₂ : I[j] = l₂) :
    (e l₁ i ⟨j, hj, h₁⟩).1 = (e l₂ i ⟨j, hj, h₂⟩).1 := by subst hl; rfl

private lemma map_assembleFiberPerm {d k : ℕ} (I : List (Fin d))
    (s₀ s : OrderedSetPartition (Finset.range I.length) k) (σ : Equiv.Perm (Fin k))
    (e : ∀ l : Fin d, ∀ i : Fin k,
      { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
        { j : Fin I.length // (j : ℕ) ∈ s.parts (σ i) ∧ I[j] = l })
    (i : Fin k) :
    (s₀.parts i).map (fiberPermToPermNat I (assembleFiberPerm I s₀ s σ e)).toEmbedding =
      s.parts (σ i) := by
  ext m'
  rw [Finset.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hmlt := Finset.mem_range.mp (s₀.subset i hm)
    rw [Equiv.coe_toEmbedding, fiberPermToPermNat_apply_fin I _ ⟨m, hmlt⟩,
      assembleFiberPerm_apply I s₀ s σ e (j := ⟨m, hmlt⟩) hm rfl]
    exact (e I[(⟨m, hmlt⟩ : Fin I.length)] i ⟨⟨m, hmlt⟩, hm, rfl⟩).2.1
  · intro hm'
    have hm'lt := Finset.mem_range.mp (s.subset (σ i) hm')
    let l := I[(⟨m', hm'lt⟩ : Fin I.length)]
    let y := (e l i).symm ⟨⟨m', hm'lt⟩, hm', rfl⟩
    refine ⟨y.1, y.2.1, ?_⟩
    rw [Equiv.coe_toEmbedding, fiberPermToPermNat_apply_fin I _ y.1,
      assembleFiberPerm_apply I s₀ s σ e (j := y.1) y.2.1 rfl,
      equiv_coe_of_eq e y.2.2 i y.2.1 rfl y.2.2]
    simp [y]

private lemma smul_eq_of_map_parts {d k : ℕ} (I : List (Fin d))
    (s₀ s : OrderedSetPartition (Finset.range I.length) k)
    (g : FiberPerm I) (σ : Equiv.Perm (Fin k))
    (hmap : ∀ i : Fin k, (s₀.parts i).map (fiberPermToPermNat I g).toEmbedding = s.parts (σ i)) :
    g • (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1 =
      (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1 := by
  refine Finpartition.ext (Finset.ext fun B ↦ ?_)
  change B ∈ (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1.parts.image
      (Finset.map (fiberPermToPermNat I g).toEmbedding) ↔
    B ∈ (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1.parts
  simp only [orderedSetPartitionEquivFinpartition_apply_parts, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨σ i, (hmap i).symm⟩
  · rintro ⟨i', rfl⟩
    exact ⟨s₀.parts (σ.symm i'), ⟨σ.symm i', rfl⟩, by simpa using hmap (σ.symm i')⟩

private lemma exists_perm_of_smul_parts {d k : ℕ} (I : List (Fin d))
    {s₀ s : OrderedSetPartition (Finset.range I.length) k} {g : FiberPerm I}
    (hg : g • (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1 =
      (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
      (s₀.parts i).map (fiberPermToPermNat I g).toEmbedding = s.parts (σ i) := by
  classical
  have hg_parts := congrArg Finpartition.parts hg
  have hbij : ∀ i : Fin k, ∃ i' : Fin k,
      (s₀.parts i).map (fiberPermToPermNat I g).toEmbedding = s.parts i' := fun i ↦ by
    have hmem : (s₀.parts i).map (fiberPermToPermNat I g).toEmbedding ∈
        (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1.parts := by
      rw [← hg_parts]
      exact Finset.mem_image_of_mem _ (orderedSetPartitionEquivFinpartition_apply_parts s₀ ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [orderedSetPartitionEquivFinpartition_apply_parts, Finset.mem_image] at hmem
    obtain ⟨i', _, hi'⟩ := hmem; exact ⟨i', hi'.symm⟩
  choose f hf using hbij
  have hinj : Function.Injective f := fun i₁ i₂ hfi ↦
    s₀.parts_injective (Finset.map_injective _ ((hf i₁).trans (by rw [hfi, ← hf i₂])))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hf⟩

private lemma card_subtype_mem_parts {d k : ℕ} (I : List (Fin d))
    (t : OrderedSetPartition (Finset.range I.length) k) (i : Fin k) (l : Fin d) :
    Fintype.card { j : Fin I.length // (j : ℕ) ∈ t.parts i ∧ I[j] = l } =
      (multisetPartOfSetPart I t i).count l := by
  classical
  rw [Fintype.card_subtype, count_multisetPartOfSetPart]
  refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_filter.mpr ⟨hj.1, j.isLt, hj.2⟩
  · simp only [Finset.mem_filter] at hm
    exact ⟨⟨m, hm.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.2⟩, rfl⟩

private lemma orbit_mem_iff_partsEquiv {d k : ℕ} (I : List (Fin d))
    (s₀ s : OrderedSetPartition (Finset.range I.length) k) :
    (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1 ∈
        MulAction.orbit (FiberPerm I)
          (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1 ↔
      PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s) := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_smul_parts I hg
    rw [partsEquiv_iff_multiset]
    refine ⟨σ, fun i ↦ ?_⟩
    obtain ⟨y, hy⟩ := s₀.nonempty i
    let d0 : Fin d := I[0]'(Nat.zero_lt_of_lt (Finset.mem_range.mp (s₀.subset i hy)))
    rw [multisetPartOfSetPart_coe_multiset I d0 s (σ i),
      multisetPartOfSetPart_coe_multiset I d0 s₀ i, ← hσ i, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun m hm ↦ ?_
    obtain ⟨h', hval⟩ := getElem_fiberPermToPermNat I g (Finset.mem_range.mp (s₀.subset i hm))
    simp [Function.comp_apply, Finset.mem_range.mp (s₀.subset i hm), h', hval]
  · intro hpe
    rw [partsEquiv_iff_multiset] at hpe
    obtain ⟨σ, hσ⟩ := hpe
    have hcard_eq : ∀ l : Fin d, ∀ i : Fin k,
        Fintype.card { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } =
          Fintype.card { j : Fin I.length // (j : ℕ) ∈ s.parts (σ i) ∧ I[j] = l } := by
      intro l i; rw [card_subtype_mem_parts, card_subtype_mem_parts]
      simpa [Multiset.coe_count] using (congrArg (Multiset.count l) (hσ i)).symm
    exact ⟨assembleFiberPerm I s₀ s σ (fun l i ↦ Fintype.equivOfCardEq (hcard_eq l i)),
      smul_eq_of_map_parts I s₀ s _ σ
        (map_assembleFiberPerm I s₀ s σ (fun l i ↦ Fintype.equivOfCardEq (hcard_eq l i)))⟩

private lemma card_orbit_eq_card_filter_partsEquiv {d k : ℕ} (I : List (Fin d))
    (s₀ : OrderedSetPartition (Finset.range I.length) k)
    [Fintype (MulAction.orbit (FiberPerm I)
      (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1)] :
    Fintype.card (MulAction.orbit (FiberPerm I)
        (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1) =
      #{s : OrderedSetPartition (Finset.range I.length) k |
        PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s)} := by
  classical
  have hsub :
      Fintype.card (MulAction.orbit (FiberPerm I)
        (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1) =
      Fintype.card { s : OrderedSetPartition (Finset.range I.length) k //
        PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s) } := by
    refine Fintype.card_congr
      { toFun := fun ⟨P, hP⟩ ↦
          have hcard : P.parts.card = k := by
            obtain ⟨g, rfl⟩ := hP
            change ((orderedSetPartitionEquivFinpartition
              (Finset.range I.length) k s₀).1.parts.image
                (Finset.map (fiberPermToPermNat I g).toEmbedding)).card = k
            rw [Finset.card_image_of_injective _ (Finset.map_injective _)]
            exact (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).2
          ⟨(orderedSetPartitionEquivFinpartition (Finset.range I.length) k).symm ⟨P, hcard⟩, by
            rw [← orbit_mem_iff_partsEquiv I s₀]; simpa using hP⟩
        invFun := fun ⟨s, hs⟩ ↦
          ⟨(orderedSetPartitionEquivFinpartition (Finset.range I.length) k s).1,
            (orbit_mem_iff_partsEquiv I s₀ s).mpr hs⟩
        left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (by
          change ((orderedSetPartitionEquivFinpartition (Finset.range I.length) k)
            ((orderedSetPartitionEquivFinpartition (Finset.range I.length) k).symm
              ⟨P, _⟩)).1 = P
          rw [Equiv.apply_symm_apply])
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext
          ((orderedSetPartitionEquivFinpartition (Finset.range I.length) k).left_inv s) }
  rw [hsub, Fintype.card_subtype]

private lemma card_perm_preserving_class {k : ℕ} {α : Type*} [DecidableEq α] (cls : Fin k → α) :
    Fintype.card { σ : Equiv.Perm (Fin k) // ∀ i, cls (σ i) = cls i } =
      ∏ c ∈ Finset.univ.image cls, (#{i : Fin k | cls i = c}).factorial := by
  classical
  have htau : ∀ {S : Finset α}
      (τ : ∀ c : S, { i : Fin k // cls i = c.1 } → { i : Fin k // cls i = c.1 })
      {c₁ c₂ : S} (hc : c₁ = c₂) {i₁ : { i : Fin k // cls i = c₁.1 }}
      {i₂ : { i : Fin k // cls i = c₂.1 }} (hi : i₁.1 = i₂.1),
      (τ c₁ i₁).1 = (τ c₂ i₂).1 := by
    intro S τ c₁ c₂ hc i₁ i₂ hi; subst hc
    exact congrArg Subtype.val (congrArg (τ c₁) (Subtype.ext hi))
  let e : { σ : Equiv.Perm (Fin k) // ∀ i, cls (σ i) = cls i } ≃
      Π c : Finset.univ.image cls, Equiv.Perm { i : Fin k // cls i = c.1 } :=
    { toFun := fun ⟨σ, hσ⟩ c ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, (hσ i).trans hi⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, (hσ (σ.symm i)).symm.trans (by simpa using hi)⟩
          left_inv := fun ⟨_, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      invFun := fun τ ↦
        ⟨{ toFun := fun i ↦ (τ ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨i, rfl⟩).1
           invFun := fun i ↦ ((τ ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).symm
             ⟨i, rfl⟩).1
           left_inv := fun i ↦ by
             let c : Finset.univ.image cls := ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
             have hc : (⟨cls (τ c ⟨i, rfl⟩).1,
                 Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : Finset.univ.image cls) = c :=
               Subtype.ext (τ c ⟨i, rfl⟩).2
             exact (htau (fun x ↦ (τ x).symm) hc rfl).trans
               (congrArg Subtype.val ((τ c).symm_apply_apply ⟨i, rfl⟩))
           right_inv := fun i ↦ by
             let c : Finset.univ.image cls := ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
             have hc : (⟨cls ((τ c).symm ⟨i, rfl⟩).1,
                 Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : Finset.univ.image cls) = c :=
               Subtype.ext ((τ c).symm ⟨i, rfl⟩).2
             exact (htau (fun x ↦ τ x) hc rfl).trans
               (congrArg Subtype.val ((τ c).apply_symm_apply ⟨i, rfl⟩)) },
         fun i ↦ (τ ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ by ext ⟨_, _⟩ ⟨_, hi⟩; dsimp only at hi ⊢; subst hi; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  trans ∏ c : Finset.univ.image cls, (#{i : Fin k | cls i = c.1}).factorial
  · exact Fintype.prod_congr _ _ fun c ↦ by rw [Fintype.card_perm, Fintype.card_subtype]
  · exact Finset.prod_coe_sort (Finset.univ.image cls)
      (fun c ↦ (#{i : Fin k | cls i = c}).factorial)

private lemma fiberPerm_eval_at {d : ℕ} (I : List (Fin d)) (g : FiberPerm I)
    {j : Fin I.length} {l : Fin d} (hjl : I[j] = l) :
    (g l ⟨j, hjl⟩).1 = fiberPermToPermFin I g j := by subst hjl; rfl

private lemma fiberPermToPermNat_lt_iff {d : ℕ} (I : List (Fin d)) (g : FiberPerm I)
    (j : Fin I.length) :
    (fiberPermToPermNat I g j : ℕ) = (fiberPermToPermFin I g j : ℕ) := by
  simp [fiberPermToPermNat, extendPermNat, j.isLt]

private noncomputable def stabModelEquiv {d k : ℕ} (I : List (Fin d))
    (s₀ : OrderedSetPartition (Finset.range I.length) k) :
    let J := multisetPartOfSetPart I s₀
    MulAction.stabilizer (FiberPerm I)
        (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1 ≃
      Σ σ : { σ : Equiv.Perm (Fin k) //
          ∀ i, (J (σ i) : Multiset (Fin d)) = (J i : Multiset (Fin d)) },
        Π l : Fin d, Π i : Fin k,
          { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
            { j : Fin I.length // (j : ℕ) ∈ s₀.parts (σ.1 i) ∧ I[j] = l } := by
  classical
  let J := multisetPartOfSetPart I s₀
  exact
    { toFun := fun x ↦
        let σ := (exists_perm_of_smul_parts I x.2).choose
        have hσ := (exists_perm_of_smul_parts I x.2).choose_spec
        have hσ_cls : ∀ i, (J (σ i) : Multiset (Fin d)) = (J i : Multiset (Fin d)) := fun i ↦ by
          obtain ⟨y, hy⟩ := s₀.nonempty i
          let d0 : Fin d := I[0]'(Nat.zero_lt_of_lt (Finset.mem_range.mp (s₀.subset i hy)))
          simp only [J]
          rw [multisetPartOfSetPart_coe_multiset I d0 s₀ (σ i),
            multisetPartOfSetPart_coe_multiset I d0 s₀ i, ← hσ i, Finset.map_val, Multiset.map_map]
          refine Multiset.map_congr rfl fun m hm ↦ ?_
          have hmlt := Finset.mem_range.mp (s₀.subset i hm)
          obtain ⟨h', hval⟩ := getElem_fiberPermToPermNat I x.1 hmlt
          simp [Function.comp_apply, hmlt, h', hval]
        ⟨⟨σ, hσ_cls⟩, fun l i ↦
          { toFun := fun ⟨j, hjA, hjl⟩ ↦ ⟨(x.1 l ⟨j, hjl⟩).1, by
              have hmem : ((x.1 l ⟨j, hjl⟩).1 : ℕ) ∈
                  (s₀.parts i).map (fiberPermToPermNat I x.1).toEmbedding :=
                Finset.mem_map.mpr ⟨(j : ℕ), hjA, by
                  rw [Equiv.coe_toEmbedding, fiberPermToPermNat_lt_iff I x.1 j,
                    ← fiberPerm_eval_at I x.1 hjl]⟩
              exact hσ i ▸ hmem, (x.1 l ⟨j, hjl⟩).2⟩
            invFun := fun ⟨j', hj'A, hj'l⟩ ↦ ⟨((x.1 l).symm ⟨j', hj'l⟩).1, by
              have hm := (hσ i).symm ▸ hj'A
              rw [Finset.mem_map] at hm
              obtain ⟨m, hmA, hm_eq⟩ := hm
              have hmlt := Finset.mem_range.mp (s₀.subset i hmA)
              obtain ⟨_, hval⟩ := getElem_fiberPermToPermNat I x.1 hmlt
              have hval' : I[(j' : ℕ)]'j'.isLt = I[m]'hmlt :=
                (show ∀ {a b : ℕ} (ha : a < I.length) (hb : b < I.length),
                  a = b → I[a]'ha = I[b]'hb from fun _ _ hab ↦ by subst hab; rfl)
                  _ _ hm_eq.symm |>.trans hval
              have hjl : I[(⟨m, hmlt⟩ : Fin I.length)] = l := hval'.symm.trans hj'l
              have hgj : x.1 l ⟨⟨m, hmlt⟩, hjl⟩ = ⟨j', hj'l⟩ := Subtype.ext (Fin.ext (by
                rw [fiberPerm_eval_at I x.1 hjl, ← fiberPermToPermNat_lt_iff I x.1 ⟨m, hmlt⟩]
                exact hm_eq))
              rw [(x.1 l).symm_apply_eq.mpr hgj.symm]
              exact hmA, ((x.1 l).symm ⟨j', hj'l⟩).2⟩
            left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp)
            right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp) }⟩
      invFun := fun ⟨⟨σ, _⟩, e⟩ ↦
        ⟨assembleFiberPerm I s₀ s₀ σ e,
          smul_eq_of_map_parts I s₀ s₀ _ σ (map_assembleFiberPerm I s₀ s₀ σ e)⟩
      left_inv := fun ⟨_, _⟩ ↦
        Subtype.ext (funext fun _ ↦ Equiv.ext fun ⟨_, hj⟩ ↦ by subst hj; rfl)
      right_inv := fun ⟨⟨σ, _⟩, e⟩ ↦ by
        let g := assembleFiberPerm I s₀ s₀ σ e
        have hg := smul_eq_of_map_parts I s₀ s₀ g σ (map_assembleFiberPerm I s₀ s₀ σ e)
        have hσ_eq : (exists_perm_of_smul_parts I hg).choose = σ := Equiv.ext fun i ↦
          s₀.parts_injective ((exists_perm_of_smul_parts I hg).choose_spec i |>.symm.trans
            (map_assembleFiberPerm I s₀ s₀ σ e i))
        refine Sigma.ext (Subtype.ext hσ_eq) ?_
        have hcast : ∀ {σ₁ σ₂ : { σ : Equiv.Perm (Fin k) //
              ∀ i, (J (σ i) : Multiset (Fin d)) = (J i : Multiset (Fin d)) }}
            (hσ : σ₁.1 = σ₂.1)
            (e₁ : Π l i, { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
              { j : Fin I.length // (j : ℕ) ∈ s₀.parts (σ₁.1 i) ∧ I[j] = l })
            (e₂ : Π l i, { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
              { j : Fin I.length // (j : ℕ) ∈ s₀.parts (σ₂.1 i) ∧ I[j] = l }),
            (∀ l i x, (e₁ l i x).1 = (e₂ l i x).1) → HEq e₁ e₂ := by
          intro ⟨σ₁, _⟩ ⟨σ₂, _⟩ hσ e₁ e₂ he; dsimp only at hσ; subst hσ
          exact heq_of_eq (funext fun l ↦ funext fun i ↦ Equiv.ext fun x ↦ Subtype.ext (he l i x))
        refine hcast hσ_eq _ e fun l i ⟨j, hj, hjl⟩ ↦ ?_
        change (g l ⟨j, hjl⟩).1 = (e l i ⟨j, hj, hjl⟩).1
        rw [assembleFiberPerm_apply I s₀ s₀ σ e hj hjl] }

private lemma card_stabilizer_eq {d k : ℕ} (I : List (Fin d))
    (s₀ : OrderedSetPartition (Finset.range I.length) k)
    [Fintype (MulAction.stabilizer (FiberPerm I)
      (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1)] :
    let J := multisetPartOfSetPart I s₀
    Fintype.card (MulAction.stabilizer (FiberPerm I)
        (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1) =
      (∏ c ∈ partClassFinset J, (partClassMult J c).factorial) *
        (∏ l : Fin d, ∏ m : Fin k, ((J m).count l).factorial) := by
  classical
  let J := multisetPartOfSetPart I s₀
  let cls : Fin k → Multiset (Fin d) := fun i ↦ (J i : Multiset (Fin d))
  rw [Fintype.card_congr (stabModelEquiv I s₀), Fintype.card_sigma]
  have hinner : ∀ σ : { σ : Equiv.Perm (Fin k) // ∀ i, cls (σ i) = cls i },
      Fintype.card (Π l : Fin d, Π i : Fin k,
        { j : Fin I.length // (j : ℕ) ∈ s₀.parts i ∧ I[j] = l } ≃
          { j : Fin I.length // (j : ℕ) ∈ s₀.parts (σ.1 i) ∧ I[j] = l }) =
        ∏ l : Fin d, ∏ m : Fin k, ((J m).count l).factorial := fun σ ↦ by
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hsm : Fintype.card { j : Fin I.length // (j : ℕ) ∈ s₀.parts (σ.1 m) ∧ I[j] = l } =
        (J m).count l := by
      rw [card_subtype_mem_parts]
      simpa [cls, J, Multiset.coe_count] using congrArg (Multiset.count l) (σ.2 m)
    rw [Fintype.card_equiv (Fintype.equivOfCardEq
      ((card_subtype_mem_parts I s₀ m l).trans hsm.symm)), card_subtype_mem_parts]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  change Fintype.card { σ : Equiv.Perm (Fin k) // ∀ i, cls (σ i) = cls i } * _ = _
  rw [card_perm_preserving_class cls]; rfl

/-- Exact factorial counting formula for the number of ordered set partitions `s` whose multiset
partition `multisetPartOfSetPart I s` is `PartsEquiv` to `J = multisetPartOfSetPart I s₀`. -/
theorem card_filter_partsEquiv_mul {d k : ℕ} (I : List (Fin d))
    (s₀ : OrderedSetPartition (Finset.range I.length) k) :
    (∏ c ∈ partClassFinset (multisetPartOfSetPart I s₀),
        (partClassMult (multisetPartOfSetPart I s₀) c).factorial) *
      (∏ l : Fin d, ∏ m : Fin k, (((multisetPartOfSetPart I s₀) m).count l).factorial) *
      #{s : OrderedSetPartition (Finset.range I.length) k |
        PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s)} =
      ∏ l : Fin d, (I.count l).factorial := by
  classical
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (FiberPerm I)
    (orderedSetPartitionEquivFinpartition (Finset.range I.length) k s₀).1
  rw [card_orbit_eq_card_filter_partsEquiv I s₀, card_stabilizer_eq I s₀, card_fiberPerm I] at horb
  linarith only [horb]

/-! ### Compositions `C(r)` (`CompSeq`) -/

/-- The type of compositions `μ : ℕ →₀ ℕ` of `r` with `μ 0 = 0`. -/
abbrev CompSeq (r : ℕ) : Type :=
  { μ : ℕ →₀ ℕ // μ 0 = 0 ∧ μ.sum (fun _ v ↦ v) = r }

namespace CompSeq

/-- A composition `μ : CompSeq r` vanishes at `0`. -/
@[simp]
theorem apply_zero {r : ℕ} (μ : CompSeq r) : μ.1 0 = 0 :=
  μ.2.1

/-- The parts of a composition `μ : CompSeq r` sum to `r`. -/
@[simp]
theorem sum_eq {r : ℕ} (μ : CompSeq r) : μ.1.sum (fun _ v ↦ v) = r :=
  μ.2.2

end CompSeq

/-- Tail sum $\sum_{i \ge 2} \mu_i$ of a finitely supported sequence `μ : ℕ →₀ ℕ`. -/
def compTailSum (μ : ℕ →₀ ℕ) : ℕ :=
  μ.sum (fun i v ↦ if 2 ≤ i then v else 0)

theorem compTailSum_def (μ : ℕ →₀ ℕ) :
    compTailSum μ = μ.sum (fun i v ↦ if 2 ≤ i then v else 0) :=
  rfl

/-- Tail weight $\sum_{i \ge 2} (i - 1) \mu_i$ of a finitely supported sequence `μ : ℕ →₀ ℕ`. -/
def compTailWeight (μ : ℕ →₀ ℕ) : ℕ :=
  μ.sum (fun i v ↦ if 2 ≤ i then (i - 1) * v else 0)

theorem compTailWeight_def (μ : ℕ →₀ ℕ) :
    compTailWeight μ = μ.sum (fun i v ↦ if 2 ≤ i then (i - 1) * v else 0) :=
  rfl

/-- Expresses `compTailWeight μ` as an unguarded sum of `(i - 1) * μ i`. -/
theorem compTailWeight_eq_sum_sub_one (μ : ℕ →₀ ℕ) :
    compTailWeight μ = μ.sum (fun i v ↦ (i - 1) * v) := by
  rw [compTailWeight_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · rw [show i - 1 = 0 by omega, zero_mul]

/-- Splits `μ.sum` into `μ 1` and `compTailSum μ` when `μ 0 = 0`. -/
theorem apply_one_add_compTailSum {μ : ℕ →₀ ℕ} (h0 : μ 0 = 0) :
    μ 1 + compTailSum μ = μ.sum (fun _ v ↦ v) := by
  rw [compTailSum_def, Finsupp.sum, Finsupp.sum]
  have hsplit : ∀ i ∈ μ.support,
      μ i = (if i = 1 then μ i else 0) + (if 2 ≤ i then μ i else 0) := fun i hi ↦ by
    have hi0 : i ≠ 0 := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ h0)
    rcases eq_or_ne i 1 with rfl | hi1
    · simp
    · simp [hi1, show 2 ≤ i by omega]
  have h1sum : μ 1 = ∑ i ∈ μ.support, (if i = 1 then μ i else 0) := by
    by_cases h1 : 1 ∈ μ.support
    · simp [Finset.sum_ite_eq', h1]
    · simp [Finset.sum_ite_eq', h1, Finsupp.notMem_support_iff.mp h1]
  rw [h1sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (hsplit i hi).symm

/-- The finite set of compositions `μ : ℕ →₀ ℕ` of `r` whose support lies in
`Finset.Icc 1 (r + 1)`. -/
noncomputable def compSeqFinset (r : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.univ : Finset (Finset.Icc 1 (r + 1) → Fin (r + 1))).image
    (fun f ↦ Finsupp.onFinset (Finset.Icc 1 (r + 1))
      (fun i ↦ if h : i ∈ Finset.Icc 1 (r + 1) then (f ⟨i, h⟩ : ℕ) else 0)
      (fun i hi ↦ by by_contra hnot; simp [hnot] at hi))).filter
    (fun μ ↦ μ.sum (fun _ v ↦ v) = r)

theorem compSeqFinset_def (r : ℕ) :
    compSeqFinset r =
      ((Finset.univ : Finset (Finset.Icc 1 (r + 1) → Fin (r + 1))).image
        (fun f ↦ Finsupp.onFinset (Finset.Icc 1 (r + 1))
          (fun i ↦ if h : i ∈ Finset.Icc 1 (r + 1) then (f ⟨i, h⟩ : ℕ) else 0)
          (fun i hi ↦ by by_contra hnot; simp [hnot] at hi))).filter
        (fun μ ↦ μ.sum (fun _ v ↦ v) = r) := rfl

/-- Characterization of membership in `compSeqFinset r`. -/
theorem mem_compSeqFinset_iff {r : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ compSeqFinset r ↔ μ.support ⊆ Finset.Icc 1 (r + 1) ∧ μ.sum (fun _ v ↦ v) = r := by
  simp only [compSeqFinset_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hsum⟩; refine ⟨fun i hi ↦ ?_, hsum⟩
    rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hi; by_contra hnot; simp [hnot] at hi
  · rintro ⟨hsupp, hsum⟩; refine ⟨⟨fun i ↦ ⟨μ i.1, ?_⟩, ?_⟩, hsum⟩
    · have hle : μ i.1 ≤ μ.sum (fun _ v ↦ v) := by
        by_cases hm : i.1 ∈ μ.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _
      omega
    · ext j; rw [Finsupp.onFinset_apply]
      by_cases hj : j ∈ Finset.Icc 1 (r + 1)
      · simp [hj]
      · simp [hj, Finsupp.notMem_support_iff.mp (fun hs ↦ hj (hsupp hs))]

/-- A composition `μ` with `μ 0 = 0`, `μ.sum (fun _ v ↦ v) = r`, and `compTailWeight μ ≤ r`
lies in `compSeqFinset r`. -/
theorem compTailWeight_le_imp_mem_compSeqFinset {r : ℕ} {μ : ℕ →₀ ℕ}
    (h0 : μ 0 = 0) (hsum : μ.sum (fun _ v ↦ v) = r) (hw : compTailWeight μ ≤ r) :
    μ ∈ compSeqFinset r := by
  rw [mem_compSeqFinset_iff]; refine ⟨fun i hi ↦ ?_, hsum⟩
  have hpos : 1 ≤ μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hi0 : i ≠ 0 := fun h ↦ by rw [h, h0] at hpos; omega
  rw [Finset.mem_Icc]; refine ⟨Nat.pos_of_ne_zero hi0, ?_⟩
  rcases eq_or_ne i 1 with rfl | hi1
  · omega
  · have hi2 : 2 ≤ i := by omega
    let f : ℕ → ℕ := fun x ↦ if 2 ≤ x then (x - 1) * μ x else 0
    have hsingle : f i ≤ ∑ x ∈ μ.support, f x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    change f i ≤ compTailWeight μ at hsingle; simp only [f, hi2, ↓reduceIte] at hsingle
    have hterm : i - 1 ≤ compTailWeight μ :=
      (Nat.mul_one (i - 1)).symm.trans_le ((Nat.mul_le_mul_left _ hpos).trans hsingle)
    omega

theorem CompSeq.mem_compSeqFinset {r : ℕ} (μ : CompSeq r) (hw : compTailWeight μ.1 ≤ r) :
    μ.1 ∈ compSeqFinset r := compTailWeight_le_imp_mem_compSeqFinset μ.2.1 μ.2.2 hw

@[simp]
theorem compSeqFinset_zero : compSeqFinset 0 = {0} := by
  ext μ; rw [mem_compSeqFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp [Finsupp.support_zero]⟩
  ext i
  by_cases hi : i ∈ μ.support
  · have hle : μ i ≤ μ.sum (fun _ v ↦ v) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    rw [hsum] at hle; simpa using Nat.le_zero.mp hle
  · exact Finsupp.notMem_support_iff.mp hi

/-! ### Falling factorial addition identity and Newton interpolation series -/

private lemma smeval_descPochhammer_int {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer ℤ n).smeval x = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

/-- Falling-factorial Chu--Vandermonde identity:
`(a + b)_n = ∑ i ∈ range (n + 1), n.choose i * (a)_i * (b)_{n - i}`. -/
theorem fallingFactorial_add {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (descPochhammer R n).eval (a + b) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : R) * (descPochhammer R i).eval a *
          (descPochhammer R (n - i)).eval b := by
  rw [← smeval_descPochhammer_int, Ring.descPochhammer_smeval_add n (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (n.choose i : R) * ((descPochhammer ℤ i).smeval a * (descPochhammer ℤ j).smeval b))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smeval_descPochhammer_int, smeval_descPochhammer_int, mul_assoc]

/-- Binomial-ring Chu--Vandermonde identity:
`Ring.choose (a + b) n = ∑ i ∈ range (n + 1), Ring.choose a i * Ring.choose b (n - i)`. -/
theorem ringChoose_add {R : Type*} [CommRing R] [BinomialRing R] (a b : R) (n : ℕ) :
    Ring.choose (a + b) n =
      ∑ i ∈ Finset.range (n + 1), Ring.choose a i * Ring.choose b (n - i) := by
  rw [Ring.add_choose_eq n (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ring.choose a i * Ring.choose b j)]

open scoped fwdDiff in
/-- Newton forward-difference interpolation series for polynomials `P : Polynomial K` of degree at
most `m` over a field `K` of characteristic zero. -/
theorem newton_series_eval {K : Type*} [Field K] [CharZero K] (P : Polynomial K) {m : ℕ}
    (hm : P.natDegree ≤ m) (x : K) :
    P.eval x =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        ((descPochhammer K (k - 1)).eval (x - 1) / ((k - 1).factorial : K)) *
          ∑ r ∈ Finset.range k,
            (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) * P.eval ((r : K) + 1) := by
  let c : ℕ → K := fun j ↦
    ∑ r ∈ Finset.range (j + 1), (-1 : K) ^ (j - r) * (j.choose r : K) * P.eval ((r : K) + 1)
  let Q : Polynomial K := ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (c j / (j.factorial : K)) * (descPochhammer K j).comp (Polynomial.X - 1)
  have hQ_eval : ∀ y : K,
      Q.eval y =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          ((descPochhammer K (k - 1)).eval (y - 1) / ((k - 1).factorial : K)) *
            ∑ r ∈ Finset.range k,
              (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) * P.eval ((r : K) + 1) := by
    intro y
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h₁ := Finset.mem_Icc.mp hk₁; have h₂ := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
        ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 1⟩)
      (fun k hk ↦ by
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1
        simp only [c, hk1]; ring)
  rw [← hQ_eval x]
  suffices hPQ : P = Q by rw [hPQ]
  refine Polynomial.eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1 : ℕ) : K))
    (fun _ _ hab ↦ Nat.succ.inj (Nat.cast_injective hab)) fun n ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hn_cast : ((n + 1 : ℕ) : K) - 1 = (n : K) := by push_cast; ring
  have hQ_n : Q.eval ((n + 1 : ℕ) : K) =
      ∑ j ∈ Finset.range (m + 1), (n.choose j : K) * c j := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, hn_cast,
      descPochhammer_eval_eq_descFactorial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjfac : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; field_simp [hjfac]
  let P1 : Polynomial K := P.comp (Polynomial.X + 1)
  have hP1_deg : P1.natDegree ≤ m := (Polynomial.natDegree_comp_le.trans (by simp)).trans hm
  have hc_fwd : ∀ j : ℕ, c j = Δ_[1]^[j] P1.eval 0 := fun j ↦ by
    rw [fwdDiff_iter_eq_sum_shift (1 : K) P1.eval j 0]
    simp only [zero_add, nsmul_eq_mul, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [P1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    push_cast; simp
  have hP_shift : P.eval ((n + 1 : ℕ) : K) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : K) * Δ_[1]^[j] P1.eval 0 := by
    have hshift := shift_eq_sum_fwdDiff_iter (1 : K) P1.eval n 0
    have hP1_n : P1.eval (0 + n • (1 : K)) = P.eval ((n + 1 : ℕ) : K) := by
      simp [P1, Nat.cast_add, Nat.cast_one]
    rw [hP1_n] at hshift; simpa only [nsmul_eq_mul] using hshift
  rw [hP_shift, hQ_n]; simp_rw [hc_fwd]
  have hzero_tail : ∀ j : ℕ, m < j → Δ_[1]^[j] P1.eval 0 = 0 := fun j hj ↦
    congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hP1_deg hj)) 0
  have htrunc : ∀ a b : ℕ,
      (∀ j, b ≤ j → j < a → (n.choose j : K) * Δ_[1]^[j] P1.eval 0 = 0) →
      ∑ j ∈ Finset.range a, (n.choose j : K) * Δ_[1]^[j] P1.eval 0 =
        ∑ j ∈ Finset.range (min a b), (n.choose j : K) * Δ_[1]^[j] P1.eval 0 := fun a b hz ↦ by
    rcases le_or_gt a b with hab | hba
    · rw [Nat.min_eq_left hab]
    · rw [Nat.min_eq_right hba.le]; symm
      refine Finset.sum_subset (Finset.range_mono hba.le) fun j hj hnmem ↦ ?_
      simp only [Finset.mem_range, not_lt] at hj hnmem; exact hz j hnmem hj
  rw [htrunc (n + 1) (m + 1) (fun j h1 _ ↦ by rw [hzero_tail j (by omega), mul_zero]),
    htrunc (m + 1) (n + 1) (fun j h1 _ ↦ by
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]), min_comm]

end Papers.arxiv_2103_07831
