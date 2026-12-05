module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# M-Distance Spaces, Null Sequences, and E-Convergence

This module formalizes the foundational definitions and lemmas on partially ordered monoids,
families of null sequences, convergent and Cauchy series, monoid differences, monoid-valued
distance spaces, the Fréchet-Wilson and strong Fréchet-Wilson (`FM`-space) properties, and
`E`-convergence from Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko,
*Fixed Point Theorems in M-distance Spaces*, `arXiv:2103.13914v1`.

Because later applications (such as metrization of uniform spaces by reflexive relations under
composition) use non-commutative monoids, partially ordered monoids, null-sequence families,
ordered range sums, Cauchy series, `M`-distances, and `E`-convergence are developed without
requiring commutativity of addition. Commutativity and right cancellation are assumed only for
monoid partial differences and the implication from convergent series to Cauchy series.

## Main declarations

- `Papers.arxiv_2103_13914.IsPartiallyOrderedMonoid`: partially ordered (not necessarily
  commutative) additive monoid with two-sided monotone addition and non-trivial positive cone.
- `Papers.arxiv_2103_13914.posCone`: the positive cone `{x : M | 0 ≤ x}` of `M`.
- `Papers.arxiv_2103_13914.HasUpperRiesz`, `Papers.arxiv_2103_13914.HasLowerRiesz`: upper and
  lower Riesz binary supremum/infimum properties and equivalences with `SemilatticeSup` /
  `SemilatticeInf`.
- `Papers.arxiv_2103_13914.NullSeqFamily`: axiomatic family `N(M)` of nonnegative null sequences
  in `M`.
- `Papers.arxiv_2103_13914.orderedSum`, `Papers.arxiv_2103_13914.partialSum`: index-ordered
  finite range sums in an arbitrary `AddMonoid`, agreeing with `∑ k ∈ Finset.Icc a b, u k` when
  `M` is commutative.
- `Papers.arxiv_2103_13914.SeriesConvergesTo`, `Papers.arxiv_2103_13914.IsConvergentSeries`,
  `Papers.arxiv_2103_13914.IsCauchySeries`: series convergence and Cauchy series with respect to
  a null-sequence family.
- `Papers.arxiv_2103_13914.HasMonoidDiff`, `Papers.arxiv_2103_13914.monoidDiff`,
  `Papers.arxiv_2103_13914.isCauchySeries_of_isConvergentSeries`: monoid partial difference
  `x ⊖ y` and proof that every convergent series in a right-cancellative commutative partially
  ordered monoid is a Cauchy series.
- `Papers.arxiv_2103_13914.MDistance`: `M`-valued distance space `(X, d)` with convergence,
  Cauchy sequences, completeness (`MDistance.IsComplete`), Fréchet-Wilson property
  (`MDistance.HasFrechetWilson`), and strong Fréchet-Wilson / `FM`-space property
  (`MDistance.IsFMSpace`).
- `Papers.arxiv_2103_13914.ValidEpsilonSet`, `Papers.arxiv_2103_13914.epsilonNullSeqFamily`:
  threshold sets `E ⊆ M_+ \ {0}`, associated null-sequence families `N_E(M)`, concrete instances on
  `ℝ` and `C(T, ℝ)`, and characterizations of `E`-convergence, `E`-Cauchy series, `FM`-spaces,
  and `E`-Cauchy sequences.

## Source correspondence

- Section 2.1, Definitions 1–3: `IsPartiallyOrderedMonoid`, `posCone`, and instances on `ℝ`,
  `ι → M` (`Fin m → M`), and `C(T, ℝ)`.
- Section 2.1, Definition 4: `HasUpperRiesz`, `HasLowerRiesz`, `hasUpperRiesz_iff_semilatticeSup`,
  `hasLowerRiesz_iff_semilatticeInf`.
- Section 2.1, Definition 5 (`def::nullSequences`): `NullSeqFamily` and finite-edit closure API.
- Section 2.1, Definition 6 (`seriesDef`): `orderedSum`, `partialSum`, `SeriesConvergesTo`,
  `IsConvergentSeries`, `IsCauchySeries`.
- Section 2.1, eq. (`hukuharuDiffsSum`) and Lemma 1: `HasMonoidDiff`, `monoidDiff_trans_add`,
  `seriesConvergesTo_iff_monoidDiff`, `isCauchySeries_of_isConvergentSeries`.
- Section 2.2, Definitions 7–11, Remark 2, and Lemmas 2–3 (`lem::connection`): `MDistance`,
  `MDistance.ConvergesTo`, `MDistance.IsCauchySeq`, `MDistance.HasFrechetWilson`,
  `MDistance.convergesTo_unique`, `MDistance.ConvergesTo.comp_strictMono`,
  `MDistance.ConvergesTo.isCauchySeq`, `MDistance.IsFMSpace`,
  `MDistance.IsFMSpace.hasFrechetWilson`, `MDistance.IsFMSpace.isCauchySeq_of_isCauchySeries_step`.
- Section 3.1, Definition 13: `MDistance.IsComplete`.
- Section 2.3 & Appendix A, Definition 12 (`def::solidM+`) and Lemmas 4–7 (`l::econvergence`,
  `l::eCauchySeries`, `l::eFMCondition`): `ValidEpsilonSet`, `epsilonNullSeqFamily`,
  `MDistance.convergesTo_epsilonNullSeqFamily_iff`, `isCauchySeries_epsilonNullSeqFamily_iff`,
  `MDistance.isFMSpace_of_epsilon_chain`, `MDistance.isFMSpace_epsilonNullSeqFamily_iff`,
  `MDistance.isCauchySeq_epsilonNullSeqFamily_iff`.
-/

public section

namespace Papers.arxiv_2103_13914

/-! ### Section 2.1: Partially ordered monoids, Riesz properties, and positive cones -/

/-- A partially ordered additive monoid `(M, +, 0, ≤)` in which addition is monotone in both
arguments and the positive cone `M_+ = {x | 0 ≤ x}` contains at least one strictly positive
element. Addition is not assumed commutative. -/
class IsPartiallyOrderedMonoid (M : Type*) [AddMonoid M] [PartialOrder M] : Prop where
  /-- Left-addition preserves the partial order: `a ≤ b → c + a ≤ c + b`. -/
  addLeftMono : AddLeftMono M
  /-- Right-addition preserves the partial order: `a ≤ b → a + c ≤ b + c`. -/
  addRightMono : AddRightMono M
  /-- Non-triviality of the positive cone (`M_+ ≠ {0}`). -/
  exists_pos : ∃ x : M, 0 < x

/-- Left-monotonicity of addition extracted from `IsPartiallyOrderedMonoid`. -/
scoped instance instAddLeftMonoOfIsPartiallyOrderedMonoid (M : Type*) [AddMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] : AddLeftMono M :=
  IsPartiallyOrderedMonoid.addLeftMono

/-- Right-monotonicity of addition extracted from `IsPartiallyOrderedMonoid`. -/
scoped instance instAddRightMonoOfIsPartiallyOrderedMonoid (M : Type*) [AddMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] : AddRightMono M :=
  IsPartiallyOrderedMonoid.addRightMono

/-- Construct `IsPartiallyOrderedMonoid M` from joint monotonicity `x₁ ≤ y₁ → x₂ ≤ y₂ →
x₁ + x₂ ≤ y₁ + y₂` and existence of a strictly positive element. -/
theorem IsPartiallyOrderedMonoid.of_add_le_add {M : Type*} [AddMonoid M] [PartialOrder M]
    (hmono : ∀ ⦃x₁ y₁ x₂ y₂ : M⦄, x₁ ≤ y₁ → x₂ ≤ y₂ → x₁ + x₂ ≤ y₁ + y₂)
    (hpos : ∃ x : M, 0 < x) : IsPartiallyOrderedMonoid M where
  addLeftMono := ⟨fun _ _ _ hab ↦ hmono le_rfl hab⟩
  addRightMono := ⟨fun _ _ _ hab ↦ hmono hab le_rfl⟩
  exists_pos := hpos

/-- The real numbers form a partially ordered additive monoid. -/
instance instIsPartiallyOrderedMonoidReal : IsPartiallyOrderedMonoid ℝ where
  addLeftMono := inferInstance
  addRightMono := inferInstance
  exists_pos := ⟨1, zero_lt_one⟩

/-- Any nonempty product `ι → M` (in particular `Fin m → M` for `[NeZero m]`) of a partially
ordered monoid with coordinatewise addition and order is a partially ordered monoid. -/
instance instIsPartiallyOrderedMonoidPi {ι : Type*} [Nonempty ι] {M : Type*}
    [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M] :
    IsPartiallyOrderedMonoid (ι → M) where
  addLeftMono := ⟨fun c a b hab i ↦ add_le_add_right (hab i) (c i)⟩
  addRightMono := ⟨fun c a b hab i ↦ add_le_add_left (hab i) (c i)⟩
  exists_pos := by
    obtain ⟨x, hx⟩ := IsPartiallyOrderedMonoid.exists_pos (M := M)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨fun _ ↦ x, lt_of_le_of_ne (fun _ ↦ le_of_lt hx) fun h ↦
      ne_of_gt hx (congr_fun h.symm i₀)⟩

private theorem instIsPartiallyOrderedMonoidFinCheck (m : ℕ) [NeZero m] (M : Type*)
    [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M] :
    IsPartiallyOrderedMonoid (Fin m → M) := inferInstance

/-- Continuous real-valued functions `C(T, ℝ)` on a nonempty topological space form a partially
ordered additive monoid under pointwise addition and order. -/
instance instIsPartiallyOrderedMonoidContinuousMap (T : Type*) [TopologicalSpace T] [Nonempty T] :
    IsPartiallyOrderedMonoid C(T, ℝ) where
  addLeftMono := ⟨fun c a b hab t ↦ add_le_add_right (hab t) (c t)⟩
  addRightMono := ⟨fun c a b hab t ↦ add_le_add_left (hab t) (c t)⟩
  exists_pos := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact ⟨ContinuousMap.const T (1 : ℝ),
      ContinuousMap.lt_def.mpr ⟨fun _ ↦ zero_le_one, t₀, zero_lt_one⟩⟩

/-- The positive cone `M_+ = {x : M | 0 ≤ x}` of a type with zero and order. -/
def posCone (M : Type*) [Zero M] [LE M] : Set M :=
  {x : M | 0 ≤ x}

theorem posCone_def (M : Type*) [Zero M] [LE M] : posCone M = {x : M | 0 ≤ x} := by rfl

@[simp]
theorem mem_posCone_iff {M : Type*} [Zero M] [LE M] {x : M} :
    x ∈ posCone M ↔ 0 ≤ x := by rfl

/-- Zero belongs to the positive cone of any preordered type with zero. -/
theorem zero_mem_posCone {M : Type*} [Zero M] [Preorder M] :
    (0 : M) ∈ posCone M := le_rfl

/-- The positive cone is closed under addition. -/
theorem add_mem_posCone {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M]
    {x y : M} (hx : x ∈ posCone M) (hy : y ∈ posCone M) :
    x + y ∈ posCone M :=
  add_nonneg hx hy

/-- Finite commutative sums of elements in `posCone M` remain in `posCone M`. -/
theorem sum_mem_posCone {ι M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {s : Finset ι} {f : ι → M} (hf : ∀ i ∈ s, f i ∈ posCone M) :
    (∑ i ∈ s, f i) ∈ posCone M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_posCone (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Adding an element of the positive cone on the right does not decrease an element. -/
theorem le_add_of_mem_posCone_right {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M]
    {x y : M} (hy : y ∈ posCone M) : x ≤ x + y :=
  le_add_of_nonneg_right hy

/-- Adding an element of the positive cone on the left does not decrease an element. -/
theorem le_add_of_mem_posCone_left {M : Type*} [AddMonoid M] [Preorder M] [AddRightMono M]
    {x y : M} (hx : x ∈ posCone M) : y ≤ x + y :=
  le_add_of_nonneg_left hx

/-- Non-triviality `M_+ ≠ {0}` is equivalent to the existence of a strictly positive element. -/
theorem posCone_ne_singleton_zero_iff {M : Type*} [Zero M] [PartialOrder M] :
    posCone M ≠ {0} ↔ ∃ x : M, 0 < x := by
  constructor
  · intro hne
    by_contra! h
    apply hne
    ext x
    simp only [mem_posCone_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ (eq_of_le_of_not_lt hx (h x)).symm, fun hx ↦ hx ▸ le_rfl⟩
  · rintro ⟨x, hx⟩ hEq
    have hxmem : x ∈ posCone M := le_of_lt hx
    rw [hEq, Set.mem_singleton_iff] at hxmem
    exact ne_of_gt hx hxmem

/-- The upper Riesz property on a partially ordered set: every pair admits a least upper bound. -/
def HasUpperRiesz (X : Type*) [PartialOrder X] : Prop :=
  ∀ x y : X, ∃ z : X, x ≤ z ∧ y ≤ z ∧ ∀ w : X, x ≤ w → y ≤ w → z ≤ w

/-- The lower Riesz property on a partially ordered set: every pair admits a greatest lower bound.
-/
def HasLowerRiesz (X : Type*) [PartialOrder X] : Prop :=
  ∀ x y : X, ∃ z : X, z ≤ x ∧ z ≤ y ∧ ∀ w : X, w ≤ x → w ≤ y → w ≤ z

/-- Every `SemilatticeSup` satisfies the upper Riesz property. -/
theorem SemilatticeSup.hasUpperRiesz (X : Type*) [SemilatticeSup X] : HasUpperRiesz X :=
  fun x y ↦ ⟨x ⊔ y, le_sup_left, le_sup_right, fun _ ↦ sup_le⟩

/-- Every `SemilatticeInf` satisfies the lower Riesz property. -/
theorem SemilatticeInf.hasLowerRiesz (X : Type*) [SemilatticeInf X] : HasLowerRiesz X :=
  fun x y ↦ ⟨x ⊓ y, inf_le_left, inf_le_right, fun _ ↦ le_inf⟩

/-- Reconstruct a `SemilatticeSup` structure on `X` from `HasUpperRiesz X`. -/
@[instance_reducible]
noncomputable def HasUpperRiesz.toSemilatticeSup {X : Type*} [PartialOrder X]
    (h : HasUpperRiesz X) : SemilatticeSup X where
  sup x y := Classical.choose (h x y)
  le_sup_left x y := (Classical.choose_spec (h x y)).1
  le_sup_right x y := (Classical.choose_spec (h x y)).2.1
  sup_le x y _ hxw hyw := (Classical.choose_spec (h x y)).2.2 _ hxw hyw

/-- Reconstruct a `SemilatticeInf` structure on `X` from `HasLowerRiesz X`. -/
@[instance_reducible]
noncomputable def HasLowerRiesz.toSemilatticeInf {X : Type*} [PartialOrder X]
    (h : HasLowerRiesz X) : SemilatticeInf X where
  inf x y := Classical.choose (h x y)
  inf_le_left x y := (Classical.choose_spec (h x y)).1
  inf_le_right x y := (Classical.choose_spec (h x y)).2.1
  le_inf _ x y hwx hwy := (Classical.choose_spec (h x y)).2.2 _ hwx hwy

/-- `HasUpperRiesz X` holds if and only if `X` admits a `SemilatticeSup` extending its order. -/
theorem hasUpperRiesz_iff_semilatticeSup {X : Type*} [p : PartialOrder X] :
    HasUpperRiesz X ↔ ∃ s : SemilatticeSup X, s.toPartialOrder = p :=
  ⟨fun h ↦ ⟨h.toSemilatticeSup, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ @SemilatticeSup.hasUpperRiesz X s⟩

/-- `HasLowerRiesz X` holds if and only if `X` admits a `SemilatticeInf` extending its order. -/
theorem hasLowerRiesz_iff_semilatticeInf {X : Type*} [p : PartialOrder X] :
    HasLowerRiesz X ↔ ∃ s : SemilatticeInf X, s.toPartialOrder = p :=
  ⟨fun h ↦ ⟨h.toSemilatticeInf, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ @SemilatticeInf.hasLowerRiesz X s⟩

/-! ### Section 2.1: Families of null sequences -/

/-- A family `N(M)` of null sequences in a partially ordered monoid `M`: sequences in `M_+`
containing `0`, separating nonzero constants, and closed under pointwise addition, order-squeezing,
finite substitution/insertion/removal in `M_+`, and subsequences. -/
@[ext]
structure NullSeqFamily (M : Type*) [AddMonoid M] [PartialOrder M] where
  /-- The underlying set of nonnegative null sequences `ℕ → M`. -/
  carrier : Set (ℕ → M)
  /-- Every sequence in the family takes values in `M_+`. -/
  nonneg_of_mem' : ∀ ⦃u : ℕ → M⦄, u ∈ carrier → ∀ n, 0 ≤ u n
  /-- The constant zero sequence belongs to the family. -/
  zero_mem' : (fun _ ↦ (0 : M)) ∈ carrier
  /-- A nonnegative constant sequence in the family must be zero. -/
  eq_zero_of_const_mem' : ∀ ⦃x : M⦄, 0 ≤ x → (fun _ ↦ x) ∈ carrier → x = 0
  /-- Pointwise sum of two null sequences belongs to the family. -/
  add_mem' : ∀ ⦃u v : ℕ → M⦄, u ∈ carrier → v ∈ carrier → (fun n ↦ u n + v n) ∈ carrier
  /-- Squeeze closure: if `u ∈ N` and `0 ≤ v_n ≤ u_n` for all `n`, then `v ∈ N`. -/
  mem_of_le' : ∀ ⦃u v : ℕ → M⦄, u ∈ carrier → (∀ n, 0 ≤ v n) → (∀ n, v n ≤ u n) → v ∈ carrier
  /-- Closure under modifying finitely many terms within `M_+`. -/
  mem_of_eventuallyEq' :
    ∀ ⦃u v : ℕ → M⦄, u ∈ carrier → (∀ n, 0 ≤ v n) → v =ᶠ[Filter.atTop] u → v ∈ carrier
  /-- Closure under prepending a single element of `M_+`. -/
  prepend_mem' : ∀ ⦃u : ℕ → M⦄, u ∈ carrier → ∀ ⦃x : M⦄, 0 ≤ x →
    (fun n ↦ if n = 0 then x else u (n - 1)) ∈ carrier
  /-- Closure under arbitrary strictly monotone subsequences. -/
  subseq_mem' : ∀ ⦃u : ℕ → M⦄, u ∈ carrier → ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → (u ∘ φ) ∈ carrier

/-- Membership of sequences `ℕ → M` in a `NullSeqFamily M`. -/
instance instSetLikeNullSeqFamily (M : Type*) [AddMonoid M] [PartialOrder M] :
    SetLike (NullSeqFamily M) (ℕ → M) where
  coe := NullSeqFamily.carrier
  coe_injective _ _ h := NullSeqFamily.ext h

private theorem strictMono_shift_sub {a : ℕ → ℕ} (ha : StrictMono a) (m c : ℕ)
    (h0 : ∀ k, c ≤ a (k + m)) : StrictMono (fun k ↦ a (k + m) - c) := by
  intro i j hij
  dsimp only
  have hi : c ≤ a (i + m) := h0 i
  have hj : a (i + m) < a (j + m) := ha (Nat.add_lt_add_right hij m)
  omega

namespace NullSeqFamily

section General

variable {M : Type*} [AddMonoid M] [PartialOrder M] (N : NullSeqFamily M)

@[simp]
theorem mem_carrier {u : ℕ → M} : u ∈ N.carrier ↔ u ∈ N := by rfl

/-- Every null sequence is pointwise nonnegative. -/
theorem nonneg {u : ℕ → M} (hu : u ∈ N) (n : ℕ) : 0 ≤ u n :=
  N.nonneg_of_mem' hu n

@[simp]
theorem zero_mem : (0 : ℕ → M) ∈ N :=
  N.zero_mem'

@[simp]
theorem zero_fun_mem : (fun _ ↦ (0 : M)) ∈ N :=
  N.zero_mem'

/-- A constant sequence belongs to `N` if and only if the constant is `0`. -/
@[simp]
theorem const_mem_iff {x : M} : (fun _ ↦ x) ∈ N ↔ x = 0 :=
  ⟨fun hx ↦ N.eq_zero_of_const_mem' (N.nonneg hx 0) hx, fun h ↦ h ▸ N.zero_fun_mem⟩

theorem eq_zero_of_const_mem {x : M} (h : (fun _ ↦ x) ∈ N) : x = 0 :=
  N.const_mem_iff.mp h

/-- Pointwise sum `(fun n ↦ u n + v n)` of two null sequences is a null sequence. -/
theorem add_mem {u v : ℕ → M} (hu : u ∈ N) (hv : v ∈ N) : (fun n ↦ u n + v n) ∈ N :=
  N.add_mem' hu hv

/-- Pointwise sum `u + v` of two null sequences is a null sequence. -/
theorem add_mem_pi {u v : ℕ → M} (hu : u ∈ N) (hv : v ∈ N) : u + v ∈ N :=
  N.add_mem' hu hv

/-- Squeeze principle for null sequences. -/
theorem mem_of_le {u v : ℕ → M} (hu : u ∈ N) (hv0 : ∀ n, 0 ≤ v n) (hvu : ∀ n, v n ≤ u n) :
    v ∈ N :=
  N.mem_of_le' hu hv0 hvu

/-- Closure under eventual equality at infinity for nonnegative sequences. -/
theorem mem_of_eventuallyEq {u v : ℕ → M} (hu : u ∈ N) (hv0 : ∀ n, 0 ≤ v n)
    (h : v =ᶠ[Filter.atTop] u) : v ∈ N :=
  N.mem_of_eventuallyEq' hu hv0 h

/-- Two nonnegative sequences that agree eventually belong to `N` simultaneously. -/
theorem congr_eventually {u v : ℕ → M} (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n)
    (h : u =ᶠ[Filter.atTop] v) : u ∈ N ↔ v ∈ N :=
  ⟨fun hu ↦ N.mem_of_eventuallyEq hu hv0 h.symm, fun hv ↦ N.mem_of_eventuallyEq hv hu0 h⟩

/-- Substituting finitely many elements of a null sequence within `M_+` preserves membership. -/
theorem mem_of_finite_ne {u v : ℕ → M} (hu : u ∈ N) (hv0 : ∀ n, 0 ≤ v n)
    (hfin : {n : ℕ | v n ≠ u n}.Finite) : v ∈ N := by
  apply N.mem_of_eventuallyEq hu hv0
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  obtain ⟨B, hB⟩ := hfin.bddAbove
  exact ⟨B + 1, fun n hn ↦ Classical.not_not.mp fun hne ↦ absurd (hB hne) (by omega)⟩

/-- Every strictly monotone subsequence of a null sequence is a null sequence. -/
theorem subseq_mem {u : ℕ → M} (hu : u ∈ N) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (u ∘ φ) ∈ N :=
  N.subseq_mem' hu hφ

/-- Dropping the first `k` elements of a null sequence yields a null sequence. -/
theorem drop_mem {u : ℕ → M} (hu : u ∈ N) (k : ℕ) : (fun n ↦ u (n + k)) ∈ N :=
  N.subseq_mem hu (fun _ _ hab ↦ Nat.add_lt_add_right hab k)

/-- Prepending a single nonnegative element to a null sequence yields a null sequence. -/
theorem prepend_one_mem {u : ℕ → M} (hu : u ∈ N) {x : M} (hx : 0 ≤ x) :
    (fun n ↦ if n = 0 then x else u (n - 1)) ∈ N :=
  N.prepend_mem' hu hx

/-- Prepending `k` nonnegative elements to a null sequence yields a null sequence. -/
theorem prepend_mem {u : ℕ → M} (hu : u ∈ N) (k : ℕ) {c : ℕ → M} (hc : ∀ i < k, 0 ≤ c i) :
    (fun n ↦ if n < k then c n else u (n - k)) ∈ N := by
  induction k generalizing c with
  | zero => simpa using hu
  | succ k ih =>
    have hstep := N.prepend_one_mem
      (ih (c := fun m ↦ c (m + 1)) fun i hi ↦ hc (i + 1) (by omega)) (hc 0 (by omega))
    refine N.mem_of_eventuallyEq hstep (fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
    · split_ifs with hnk
      · exact hc n hnk
      · exact N.nonneg hu (n - (k + 1))
    · cases n with
      | zero => simp
      | succ m =>
        have hlt : (m + 1 < k + 1) ↔ (m < k) := by omega
        have hsub : m + 1 - (k + 1) = m - k := by omega
        simp [hlt, hsub]

/-- Inserting a nonnegative element at an arbitrary index `i` preserves membership in `N`. -/
theorem insertAt_mem {u : ℕ → M} (hu : u ∈ N) (i : ℕ) {x : M} (hx : 0 ≤ x) :
    (fun n ↦ if n < i then u n else if n = i then x else u (n - 1)) ∈ N := by
  refine N.mem_of_eventuallyEq (N.prepend_one_mem hu hx) (fun n ↦ ?_) ?_
  · split_ifs
    · exact N.nonneg hu n
    · exact hx
    · exact N.nonneg hu (n - 1)
  · rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨i + 1, fun n hn ↦ ?_⟩
    have h1 : ¬ n < i := by omega
    have h2 : n ≠ i := by omega
    have h3 : n ≠ 0 := by omega
    simp [h1, h2, h3]

/-- Removing an element at an arbitrary index `i` preserves membership in `N`. -/
theorem eraseAt_mem {u : ℕ → M} (hu : u ∈ N) (i : ℕ) :
    (fun n ↦ if n < i then u n else u (n + 1)) ∈ N := by
  let φ : ℕ → ℕ := fun n ↦ if n < i then n else n + 1
  have hφ : StrictMono φ := fun a b hab ↦ by dsimp [φ]; split_ifs <;> omega
  simpa [φ, Function.comp_def, apply_ite u] using N.subseq_mem hu hφ

/-- Shifting a sequence by `k` preserves membership in `N` in both directions provided the dropped
initial `k` terms lie in `M_+`. -/
theorem shift_mem_iff {u : ℕ → M} {k : ℕ} (hu0 : ∀ i < k, 0 ≤ u i) :
    (fun n ↦ u (n + k)) ∈ N ↔ u ∈ N := by
  refine ⟨fun hshift ↦ ?_, fun hu ↦ N.drop_mem hu k⟩
  refine N.mem_of_eventuallyEq (N.prepend_mem hshift k hu0) (fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  · by_cases hnk : n < k
    · exact hu0 n hnk
    · simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hnk)] using N.nonneg hshift (n - k)
  · dsimp only
    split_ifs with hnk
    · rfl
    · rw [Nat.sub_add_cancel (Nat.le_of_not_lt hnk)]

/-- Shifting by `1` is equivalent to membership in `N` whenever `0 ≤ u 0`. -/
theorem shift_one_mem_iff {u : ℕ → M} (hu0 : 0 ≤ u 0) :
    (fun n ↦ u (n + 1)) ∈ N ↔ u ∈ N :=
  N.shift_mem_iff (k := 1) fun _ hi ↦ (Nat.lt_one_iff.mp hi).symm ▸ hu0

end General

/-- Finite pointwise commutative sums of null sequences belong to `N`. -/
theorem sum_mem {ι : Type*} {M : Type*} [AddCommMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) {s : Finset ι} {f : ι → ℕ → M} (hf : ∀ i ∈ s, f i ∈ N) :
    (fun n ↦ ∑ i ∈ s, f i n) ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun n ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n := by
      ext n; exact Finset.sum_insert ha
    rw [hsum]
    exact N.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Equivalence of the finite-edit axioms for a set `S` of nonnegative sequences closed under
subsequences: closure under eventual equality plus prepending a single `0` is equivalent to
closure under finite substitution, `k`-element prepending, and `k`-element dropping. -/
theorem finiteEdit_closure_iff {M : Type*} [AddMonoid M] [PartialOrder M]
    (S : Set (ℕ → M)) (hnonneg : ∀ ⦃u⦄, u ∈ S → ∀ n, 0 ≤ u n)
    (hsubseq : ∀ ⦃u⦄, u ∈ S → ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → (u ∘ φ) ∈ S) :
    ((∀ ⦃u v⦄, u ∈ S → (∀ n, 0 ≤ v n) → v =ᶠ[Filter.atTop] u → v ∈ S) ∧
        ∀ ⦃u⦄, u ∈ S → (fun n ↦ if n = 0 then (0 : M) else u (n - 1)) ∈ S) ↔
      ((∀ ⦃u v⦄, u ∈ S → (∀ n, 0 ≤ v n) → {n | v n ≠ u n}.Finite → v ∈ S) ∧
        (∀ ⦃u⦄, u ∈ S → ∀ (k : ℕ) (c : ℕ → M), (∀ i < k, 0 ≤ c i) →
          (fun n ↦ if n < k then c n else u (n - k)) ∈ S) ∧
        ∀ ⦃u⦄, u ∈ S → ∀ k : ℕ, (fun n ↦ u (n + k)) ∈ S) := by
  constructor
  · rintro ⟨hev, hprep0⟩
    have hprep1 : ∀ ⦃u⦄, u ∈ S → ∀ ⦃x : M⦄, 0 ≤ x →
        (fun n ↦ if n = 0 then x else u (n - 1)) ∈ S := fun u hu x hx ↦ by
      refine hev (hprep0 hu) (fun n ↦ ?_) ?_
      · split_ifs <;> [exact hx; exact hnonneg hu (n - 1)]
      · rw [Filter.EventuallyEq, Filter.eventually_atTop]
        exact ⟨1, fun n hn ↦ by simp [Nat.ne_of_gt hn]⟩
    refine ⟨?_, ?_, fun u hu k ↦ hsubseq hu (fun _ _ h ↦ Nat.add_lt_add_right h k)⟩
    · intro u v hu hv0 hfin
      apply hev hu hv0
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      obtain ⟨B, hB⟩ := hfin.bddAbove
      exact ⟨B + 1, fun n hn ↦ Classical.not_not.mp fun hne ↦ absurd (hB hne) (by omega)⟩
    · intro u hu k c hc
      induction k generalizing c with
      | zero => simpa using hu
      | succ k ih =>
        have hstep := hprep1 (ih (fun m ↦ c (m + 1)) (fun i hi ↦ hc (i + 1) (by omega)))
          (hc 0 (by omega))
        refine hev hstep (fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
        · split_ifs with hnk
          · exact hc n hnk
          · exact hnonneg hu (n - (k + 1))
        · cases n with
          | zero => simp
          | succ m =>
            have hlt : (m + 1 < k + 1) ↔ (m < k) := by omega
            have hsub : m + 1 - (k + 1) = m - k := by omega
            simp [hlt, hsub]
  · rintro ⟨hfin, hprep, _⟩
    refine ⟨?_, fun u hu ↦ by simpa using hprep hu 1 (fun _ ↦ 0) (fun _ _ ↦ le_rfl)⟩
    intro u v hu hv0 hev
    rw [Filter.EventuallyEq, Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine hfin hu hv0 ((Set.finite_lt_nat K).subset fun n hn ↦ ?_)
    change n < K
    by_contra hge
    exact hn (hK n (Nat.le_of_not_lt hge))

end NullSeqFamily

/-! ### Section 2.1: Ordered range sums, partial sums, and series -/

/-- Index-ordered finite sum `u a + u (a + 1) + ⋯ + u b` for `a ≤ b` in a (possibly
non-commutative) additive monoid `M`, returning `0` when `b < a`. -/
def orderedSum {M : Type*} [AddMonoid M] (u : ℕ → M) (a b : ℕ) : M :=
  ((List.range' a (b + 1 - a)).map u).sum

theorem orderedSum_def {M : Type*} [AddMonoid M] (u : ℕ → M) (a b : ℕ) :
    orderedSum u a b = ((List.range' a (b + 1 - a)).map u).sum := by rfl

/-- When `b < a`, `orderedSum u a b = 0`. -/
theorem orderedSum_of_lt {M : Type*} [AddMonoid M] (u : ℕ → M) {a b : ℕ} (h : b < a) :
    orderedSum u a b = 0 := by
  have hsub : b + 1 - a = 0 := by omega
  simp [orderedSum, hsub]

@[simp]
theorem orderedSum_self {M : Type*} [AddMonoid M] (u : ℕ → M) (a : ℕ) :
    orderedSum u a a = u a := by
  have hsub : a + 1 - a = 1 := by omega
  simp [orderedSum, hsub]

/-- Two-term ordered sum `orderedSum u a (a + 1) = u a + u (a + 1)`. -/
theorem orderedSum_pair {M : Type*} [AddMonoid M] (u : ℕ → M) (a : ℕ) :
    orderedSum u a (a + 1) = u a + u (a + 1) := by
  have hsub : a + 1 + 1 - a = 2 := by omega
  simp [orderedSum, hsub, List.range']

/-- Splitting an ordered range sum at an intermediate index `m` (`a ≤ m + 1` and `m ≤ b`). -/
theorem orderedSum_split {M : Type*} [AddMonoid M] (u : ℕ → M) {a m b : ℕ}
    (ham : a ≤ m + 1) (hmb : m ≤ b) :
    orderedSum u a b = orderedSum u a m + orderedSum u (m + 1) b := by
  have hlen : b + 1 - a = (m + 1 - a) + (b - m) := by omega
  have hmid : a + 1 * (m + 1 - a) = m + 1 := by omega
  have hright : b + 1 - (m + 1) = b - m := by omega
  rw [orderedSum, hlen, ← List.range'_append, hmid, List.map_append, List.sum_append,
    ← orderedSum, ← hright, ← orderedSum]

theorem orderedSum_succ_right {M : Type*} [AddMonoid M] (u : ℕ → M) {a b : ℕ} (h : a ≤ b + 1) :
    orderedSum u a (b + 1) = orderedSum u a b + u (b + 1) := by
  rw [orderedSum_split u h (Nat.le_succ b), orderedSum_self]

theorem orderedSum_succ_left {M : Type*} [AddMonoid M] (u : ℕ → M) {a b : ℕ} (h : a ≤ b) :
    orderedSum u a b = u a + orderedSum u (a + 1) b := by
  rw [orderedSum_split u (Nat.le_succ a) h, orderedSum_self]

private theorem list_map_range'_shift {M : Type*} (u : ℕ → M) (k : ℕ) :
    ∀ n a : ℕ, (List.range' a n).map (fun m ↦ u (m + k)) = (List.range' (a + k) n).map u
  | 0, _ => rfl
  | n + 1, a => by
    simp only [List.range'_succ, List.map_cons]
    rw [list_map_range'_shift u k n (a + 1), Nat.add_right_comm a 1 k]

/-- Shifting the sequence index in `orderedSum`. -/
theorem orderedSum_shift {M : Type*} [AddMonoid M] (u : ℕ → M) (a b k : ℕ) :
    orderedSum (fun n ↦ u (n + k)) a b = orderedSum u (a + k) (b + k) := by
  have hlen : b + k + 1 - (a + k) = b + 1 - a := by omega
  rw [orderedSum, orderedSum, hlen, list_map_range'_shift]

/-- Pointwise congruence of `orderedSum` on `[a, b]`. -/
theorem orderedSum_congr {M : Type*} [AddMonoid M] {u v : ℕ → M} {a b : ℕ}
    (h : ∀ k, a ≤ k → k ≤ b → u k = v k) :
    orderedSum u a b = orderedSum v a b := by
  rw [orderedSum, orderedSum]
  congr 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
  exact h (a + 1 * i) (by omega) (by omega)

/-- In a commutative monoid, `orderedSum u a b` agrees with `∑ k ∈ Finset.Icc a b, u k`. -/
@[simp]
theorem orderedSum_eq_sum_Icc {M : Type*} [AddCommMonoid M] (u : ℕ → M) (a b : ℕ) :
    orderedSum u a b = ∑ k ∈ Finset.Icc a b, u k := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => rw [Nat.add_zero, orderedSum_self, Finset.Icc_self, Finset.sum_singleton]
    | succ d ih =>
      rw [Nat.add_succ, orderedSum_succ_right u (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
  · rw [orderedSum_of_lt u (Nat.lt_of_not_ge hab), Finset.Icc_eq_empty hab, Finset.sum_empty]

/-- Nonnegativity of `orderedSum` for sequences nonnegative on `[a, b]`. -/
theorem orderedSum_nonneg {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M]
    {u : ℕ → M} {a b : ℕ} (hu : ∀ k, a ≤ k → k ≤ b → 0 ≤ u k) :
    0 ≤ orderedSum u a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simpa using hu a le_rfl (by omega)
    | succ d ih =>
      rw [Nat.add_succ, orderedSum_succ_right u (by omega)]
      exact add_nonneg (ih fun k h1 h2 ↦ hu k h1 (by omega)) (hu (a + d + 1) (by omega) le_rfl)
  · rw [orderedSum_of_lt u (Nat.lt_of_not_ge hab)]

/-- Monotonicity of `orderedSum` with respect to pointwise inequalities on `[a, b]`. -/
theorem orderedSum_mono {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M] [AddRightMono M]
    {u v : ℕ → M} {a b : ℕ} (h : ∀ k, a ≤ k → k ≤ b → u k ≤ v k) :
    orderedSum u a b ≤ orderedSum v a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simpa using h a le_rfl (by omega)
    | succ d ih =>
      rw [Nat.add_succ, orderedSum_succ_right u (by omega), orderedSum_succ_right v (by omega)]
      exact add_le_add (ih fun k h1 h2 ↦ h k h1 (by omega)) (h (a + d + 1) (by omega) le_rfl)
  · rw [orderedSum_of_lt u (Nat.lt_of_not_ge hab), orderedSum_of_lt v (Nat.lt_of_not_ge hab)]

/-- Ordered sum of null sequences is again a null sequence. -/
theorem NullSeqFamily.orderedSum_mem {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) {f : ℕ → ℕ → M} (a b : ℕ) (hf : ∀ k, a ≤ k → k ≤ b → f k ∈ N) :
    (fun n ↦ orderedSum (fun k ↦ f k n) a b) ∈ N := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero =>
      have h0 : (fun n ↦ orderedSum (fun k ↦ f k n) a (a + 0)) = f a :=
        funext fun n ↦ orderedSum_self (fun k ↦ f k n) a
      exact h0 ▸ hf a le_rfl (by omega)
    | succ d ih =>
      have hstep : (fun n ↦ orderedSum (fun k ↦ f k n) a (a + d + 1)) =
          fun n ↦ orderedSum (fun k ↦ f k n) a (a + d) + f (a + d + 1) n :=
        funext fun n ↦ orderedSum_succ_right (fun k ↦ f k n) (Nat.le_add_right a (d + 1))
      change (fun n ↦ orderedSum (fun k ↦ f k n) a (a + d + 1)) ∈ N
      rw [hstep]
      exact N.add_mem (ih fun k h1 h2 ↦ hf k h1 (by omega))
        (hf (a + d + 1) (Nat.le_add_right a (d + 1)) le_rfl)
  · have hlt : (fun n ↦ orderedSum (fun k ↦ f k n) a b) = fun _ ↦ 0 :=
      funext fun n ↦ orderedSum_of_lt (fun k ↦ f k n) (Nat.lt_of_not_ge hab)
    exact hlt ▸ N.zero_fun_mem

/-- The `n`-th partial sum `u 0 + u 1 + ⋯ + u n` of a `0`-indexed sequence `u : ℕ → M`. -/
def partialSum {M : Type*} [AddMonoid M] (u : ℕ → M) (n : ℕ) : M :=
  orderedSum u 0 n

theorem partialSum_def {M : Type*} [AddMonoid M] (u : ℕ → M) (n : ℕ) :
    partialSum u n = orderedSum u 0 n := by rfl

@[simp]
theorem partialSum_zero {M : Type*} [AddMonoid M] (u : ℕ → M) :
    partialSum u 0 = u 0 :=
  orderedSum_self u 0

theorem partialSum_succ {M : Type*} [AddMonoid M] (u : ℕ → M) (n : ℕ) :
    partialSum u (n + 1) = partialSum u n + u (n + 1) :=
  orderedSum_succ_right u (Nat.zero_le (n + 1))

theorem partialSum_split {M : Type*} [AddMonoid M] (u : ℕ → M) {n m : ℕ} (hnm : n ≤ m) :
    partialSum u m = partialSum u n + orderedSum u (n + 1) m :=
  orderedSum_split u (Nat.zero_le (n + 1)) hnm

/-- A nonnegative series `∑ u_k` converges to `s ∈ M_+` with respect to `N` if there exists `r ∈ N`
such that `s = partialSum u n + r n` for every `n : ℕ`. -/
def SeriesConvergesTo {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) (s : M) : Prop :=
  0 ≤ s ∧ (∀ n, 0 ≤ u n) ∧ ∃ r ∈ N, ∀ n, s = partialSum u n + r n

theorem seriesConvergesTo_def {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) (s : M) :
    SeriesConvergesTo N u s ↔
      0 ≤ s ∧ (∀ n, 0 ≤ u n) ∧ ∃ r ∈ N, ∀ n, s = partialSum u n + r n := by rfl

/-- A nonnegative series `∑ u_k` converges in `M` with respect to `N` if it converges to some sum
`s ∈ M_+`. -/
def IsConvergentSeries {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) : Prop :=
  ∃ s : M, SeriesConvergesTo N u s

theorem isConvergentSeries_def {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) :
    IsConvergentSeries N u ↔ ∃ s : M, SeriesConvergesTo N u s := by rfl

/-- A nonnegative series `∑ u_k` is a Cauchy series with respect to `N` if for all strictly
increasing sequences `a, b : ℕ → ℕ` with `a k ≤ b k`, `(fun k ↦ orderedSum u (a k) (b k)) ∈ N`. -/
def IsCauchySeries {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) : Prop :=
  (∀ n, 0 ≤ u n) ∧ ∀ ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k ≤ b k) →
    (fun k ↦ orderedSum u (a k) (b k)) ∈ N

theorem isCauchySeries_def {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (u : ℕ → M) :
    IsCauchySeries N u ↔
      (∀ n, 0 ≤ u n) ∧ ∀ ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k ≤ b k) →
        (fun k ↦ orderedSum u (a k) (b k)) ∈ N := by rfl

/-- The general term of a Cauchy series is itself a null sequence in `N`. -/
theorem IsCauchySeries.term_mem {M : Type*} [AddMonoid M] [PartialOrder M]
    {N : NullSeqFamily M} {u : ℕ → M} (h : IsCauchySeries N u) : u ∈ N := by
  simpa using h.2 strictMono_id strictMono_id (fun _ ↦ le_rfl)

/-- Comparison test for Cauchy series in a partially ordered monoid. -/
theorem IsCauchySeries.of_le {M : Type*} [AddMonoid M] [PartialOrder M]
    [AddLeftMono M] [AddRightMono M] {N : NullSeqFamily M} {u v : ℕ → M}
    (hu : IsCauchySeries N u) (hv0 : ∀ n, 0 ≤ v n) (hvu : ∀ n, v n ≤ u n) :
    IsCauchySeries N v :=
  ⟨hv0, fun _ _ ha hb hab ↦ N.mem_of_le (hu.2 ha hb hab)
    (fun _ ↦ orderedSum_nonneg fun i _ _ ↦ hv0 i)
    (fun _ ↦ orderedSum_mono fun i _ _ ↦ hvu i)⟩

/-- Shifting a nonnegative sequence by `1` (e.g. starting at index `1` instead of `0`) preserves
the Cauchy-series property in both directions. -/
@[simp]
theorem isCauchySeries_succ_iff {M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M]
    (N : NullSeqFamily M) {u : ℕ → M} (hu0 : 0 ≤ u 0) :
    IsCauchySeries N (fun n ↦ u (n + 1)) ↔ IsCauchySeries N u := by
  constructor
  · rintro ⟨hu1, hcauchy⟩
    have hunonneg : ∀ n, 0 ≤ u n := fun n ↦ by
      cases n with
      | zero => exact hu0
      | succ m => exact hu1 m
    refine ⟨hunonneg, fun a b ha hb hab ↦ ?_⟩
    have ha1 : ∀ k, 1 ≤ a (k + 1) := fun k ↦
      le_trans (Nat.le_add_left 1 k) (ha.id_le (k + 1))
    have hb1 : ∀ k, 1 ≤ b (k + 1) := fun k ↦ le_trans (ha1 k) (hab (k + 1))
    have ha' : StrictMono (fun k ↦ a (k + 1) - 1) := strictMono_shift_sub ha 1 1 ha1
    have hb' : StrictMono (fun k ↦ b (k + 1) - 1) := strictMono_shift_sub hb 1 1 hb1
    have hmem := hcauchy ha' hb' fun k ↦ Nat.sub_le_sub_right (hab (k + 1)) 1
    have heq : (fun k ↦ orderedSum (fun n ↦ u (n + 1)) (a (k + 1) - 1) (b (k + 1) - 1)) =
        fun k ↦ orderedSum u (a (k + 1)) (b (k + 1)) := funext fun k ↦ by
      rw [orderedSum_shift, Nat.sub_add_cancel (ha1 k), Nat.sub_add_cancel (hb1 k)]
    rw [heq] at hmem
    exact (N.shift_one_mem_iff (u := fun k ↦ orderedSum u (a k) (b k))
      (orderedSum_nonneg fun i _ _ ↦ hunonneg i)).mp hmem
  · rintro ⟨hunonneg, hcauchy⟩
    refine ⟨fun n ↦ hunonneg (n + 1), fun a b ha hb hab ↦ ?_⟩
    have hmem := hcauchy (fun _ _ h ↦ Nat.add_lt_add_right (ha h) 1)
      (fun _ _ h ↦ Nat.add_lt_add_right (hb h) 1) (fun k ↦ Nat.add_le_add_right (hab k) 1)
    have heq : (fun k ↦ orderedSum (fun n ↦ u (n + 1)) (a k) (b k)) =
        fun k ↦ orderedSum u (a k + 1) (b k + 1) := funext fun k ↦ orderedSum_shift u (a k) (b k) 1
    rwa [heq]

/-- Shifting a nonnegative sequence by `k` preserves the Cauchy-series property in both
directions. -/
theorem isCauchySeries_shift_iff {M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M]
    (N : NullSeqFamily M) {u : ℕ → M} {k : ℕ} (hu0 : ∀ i < k, 0 ≤ u i) :
    IsCauchySeries N (fun n ↦ u (n + k)) ↔ IsCauchySeries N u := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w : ℕ → M := fun m ↦ u (m + k)
    have hstep : (fun n ↦ u (n + (k + 1))) = fun n ↦ w (n + 1) :=
      funext fun n ↦ congrArg u (by omega)
    have hw0 : 0 ≤ w 0 := by simpa [w] using hu0 k (by omega)
    rw [hstep, isCauchySeries_succ_iff N hw0, ih (fun i hi ↦ hu0 i (by omega))]

/-! ### Section 2.1: Monoid partial difference and convergence implies Cauchy -/

/-- The partial monoid difference relation: `HasMonoidDiff x y z` means `x = y + z` (`z = x ⊖ y`).
-/
def HasMonoidDiff {M : Type*} [AddMonoid M] (x y z : M) : Prop :=
  x = y + z

theorem hasMonoidDiff_def {M : Type*} [AddMonoid M] (x y z : M) :
    HasMonoidDiff x y z ↔ x = y + z := by rfl

@[simp]
theorem hasMonoidDiff_iff {M : Type*} [AddMonoid M] {x y z : M} :
    HasMonoidDiff x y z ↔ x = y + z := by rfl

/-- Uniqueness of the monoid difference in a commutative right-cancellative monoid. -/
theorem HasMonoidDiff.unique {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M]
    {x y z₁ z₂ : M} (h₁ : HasMonoidDiff x y z₁) (h₂ : HasMonoidDiff x y z₂) : z₁ = z₂ := by
  apply add_right_cancel (b := y)
  rw [add_comm z₁ y, ← h₁, h₂, add_comm y z₂]

/-- Additivity of successive monoid differences: `(x ⊖ y) + (y ⊖ z) = x ⊖ z`. -/
theorem HasMonoidDiff.trans_add {M : Type*} [AddCommMonoid M]
    {x y z d₁ d₂ : M} (hxy : HasMonoidDiff x y d₁) (hyz : HasMonoidDiff y z d₂) :
    HasMonoidDiff x z (d₁ + d₂) := by
  rw [HasMonoidDiff, hxy, hyz, add_assoc, add_comm d₂ d₁]

/-- Partial monoid difference `x ⊖ y`, equal to the witness `z` satisfying `x = y + z` when such an
element exists (and `0` otherwise). Always use under an explicit existence guard
`∃ z, HasMonoidDiff x y z`. -/
noncomputable def monoidDiff {M : Type*} [AddMonoid M] (x y : M) : M := by
  classical
  exact if h : ∃ z : M, HasMonoidDiff x y z then Classical.choose h else 0

/-- Specification of `monoidDiff`: when `x ⊖ y` exists, `x = y + monoidDiff x y`. -/
theorem monoidDiff_spec {M : Type*} [AddMonoid M] {x y : M}
    (h : ∃ z : M, HasMonoidDiff x y z) : HasMonoidDiff x y (monoidDiff x y) := by
  classical
  dsimp [monoidDiff]
  split_ifs
  exact Classical.choose_spec h

/-- In a commutative right-cancellative monoid, `monoidDiff x y` equals any witness `z` satisfying
`HasMonoidDiff x y z`. -/
theorem monoidDiff_eq_of_hasMonoidDiff {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M]
    {x y z : M} (h : HasMonoidDiff x y z) : monoidDiff x y = z :=
  (monoidDiff_spec ⟨z, h⟩).unique h

/-- Telescoping identity `(x ⊖ y) + (y ⊖ z) = x ⊖ z` for `monoidDiff` when both differences
exist. -/
theorem monoidDiff_trans_add {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M]
    {x y z : M} (hxy : ∃ d, HasMonoidDiff x y d) (hyz : ∃ d, HasMonoidDiff y z d) :
    monoidDiff x z = monoidDiff x y + monoidDiff y z :=
  monoidDiff_eq_of_hasMonoidDiff ((monoidDiff_spec hxy).trans_add (monoidDiff_spec hyz))

/-- The difference `partialSum u m ⊖ partialSum u n` for `n ≤ m` exists and equals
`orderedSum u (n + 1) m`. -/
theorem hasMonoidDiff_partialSum {M : Type*} [AddMonoid M] (u : ℕ → M) {n m : ℕ} (hnm : n ≤ m) :
    HasMonoidDiff (partialSum u m) (partialSum u n) (orderedSum u (n + 1) m) :=
  partialSum_split u hnm

theorem monoidDiff_partialSum {M : Type*} [AddCommMonoid M] [IsRightCancelAdd M]
    (u : ℕ → M) {n m : ℕ} (hnm : n ≤ m) :
    monoidDiff (partialSum u m) (partialSum u n) = orderedSum u (n + 1) m :=
  monoidDiff_eq_of_hasMonoidDiff (hasMonoidDiff_partialSum u hnm)

/-- Restatement of series convergence via `monoidDiff` in a commutative right-cancellative
partially ordered monoid. -/
theorem seriesConvergesTo_iff_monoidDiff {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] [IsRightCancelAdd M]
    (N : NullSeqFamily M) {u : ℕ → M} (hu : ∀ n, 0 ≤ u n) (s : M) :
    SeriesConvergesTo N u s ↔
      (∀ n, ∃ d : M, 0 ≤ d ∧ HasMonoidDiff s (partialSum u n) d) ∧
        (fun n ↦ monoidDiff s (partialSum u n)) ∈ N := by
  constructor
  · rintro ⟨_, _, r, hrN, hrs⟩
    have heq : (fun n ↦ monoidDiff s (partialSum u n)) = r :=
      funext fun n ↦ monoidDiff_eq_of_hasMonoidDiff (hrs n)
    exact ⟨fun n ↦ ⟨r n, N.nonneg hrN n, hrs n⟩, heq.symm ▸ hrN⟩
  · rintro ⟨hdiff, hmem⟩
    obtain ⟨d₀, hd₀, hs₀⟩ := hdiff 0
    have hs_nonneg : 0 ≤ s := by rw [hs₀, partialSum_zero]; exact add_nonneg (hu 0) hd₀
    exact ⟨hs_nonneg, hu, fun n ↦ monoidDiff s (partialSum u n), hmem,
      fun n ↦ let ⟨d, _, hd⟩ := hdiff n; monoidDiff_spec ⟨d, hd⟩⟩

/-- In a commutative right-cancellative partially ordered monoid, every convergent series is a
Cauchy series. -/
theorem isCauchySeries_of_isConvergentSeries {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] [IsRightCancelAdd M]
    {N : NullSeqFamily M} {u : ℕ → M} (hconv : IsConvergentSeries N u) :
    IsCauchySeries N u := by
  obtain ⟨s, _, hu, r, hrN, hrs⟩ := hconv
  refine ⟨hu, fun a b ha hb hab ↦ ?_⟩
  have ha1 : ∀ k, 1 ≤ a (k + 1) := fun k ↦
    le_trans (Nat.le_add_left 1 k) (ha.id_le (k + 1))
  have hrsub : (fun k ↦ r (a (k + 1) - 1)) ∈ N :=
    N.subseq_mem hrN (strictMono_shift_sub ha 1 1 ha1)
  have hle : ∀ k, orderedSum u (a (k + 1)) (b (k + 1)) ≤ r (a (k + 1) - 1) := by
    intro k
    have hk1 := ha1 k
    set n := a (k + 1) - 1
    set m := b (k + 1)
    have hnm : n ≤ m := le_trans (Nat.sub_le (a (k + 1)) 1) (hab (k + 1))
    have hsplit : partialSum u m = partialSum u n + orderedSum u (a (k + 1)) m := by
      rw [← Nat.sub_add_cancel hk1]
      exact partialSum_split u hnm
    have hcancel : r n = orderedSum u (a (k + 1)) m + r m := by
      apply add_right_cancel (b := partialSum u n)
      rw [add_comm (r n), ← hrs n, hrs m, hsplit, add_assoc,
        add_comm (orderedSum u (a (k + 1)) m + r m)]
    rw [hcancel]
    exact le_add_of_nonneg_right (N.nonneg hrN m)
  have hshifted : (fun k ↦ orderedSum u (a (k + 1)) (b (k + 1))) ∈ N :=
    N.mem_of_le hrsub (fun _ ↦ orderedSum_nonneg fun i _ _ ↦ hu i) hle
  exact (N.shift_one_mem_iff (u := fun k ↦ orderedSum u (a k) (b k))
    (orderedSum_nonneg fun i _ _ ↦ hu i)).mp hshifted

/-- A series converging to a specific sum `s` in a commutative right-cancellative partially ordered
monoid is a Cauchy series. -/
theorem SeriesConvergesTo.isCauchySeries {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] [IsRightCancelAdd M]
    {N : NullSeqFamily M} {u : ℕ → M} {s : M} (h : SeriesConvergesTo N u s) :
    IsCauchySeries N u :=
  isCauchySeries_of_isConvergentSeries ⟨s, h⟩

/-! ### Section 2.2: M-valued distances, Fréchet-Wilson property, and FM-spaces -/

/-- An `M`-valued distance on `X` taking values in `M_+`: symmetric and separating points
(`dist x y = 0 ↔ x = y`), without assuming a triangle inequality. -/
@[ext]
structure MDistance (X M : Type*) [AddMonoid M] [PartialOrder M] where
  /-- The monoid-valued distance function `X → X → M`. -/
  dist : X → X → M
  /-- Nonnegativity (`dist x y ∈ M_+`). -/
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  /-- Symmetry (`dist x y = dist y x`). -/
  dist_comm : ∀ x y : X, dist x y = dist y x
  /-- Point separation (`dist x y = 0 ↔ x = y`). -/
  dist_eq_zero_iff : ∀ {x y : X}, dist x y = 0 ↔ x = y

namespace MDistance

section Definitions

variable {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)

@[simp]
theorem dist_self (x : X) : d.dist x x = 0 :=
  d.dist_eq_zero_iff.mpr rfl

@[simp]
theorem dist_eq_zero {x y : X} : d.dist x y = 0 ↔ x = y :=
  d.dist_eq_zero_iff

theorem dist_ne_zero {x y : X} : d.dist x y ≠ 0 ↔ x ≠ y :=
  d.dist_eq_zero_iff.not

/-- Convergence of `u : ℕ → X` to `x : X` with respect to `N`: `(fun n ↦ d.dist (u n) x) ∈ N`. -/
def ConvergesTo (N : NullSeqFamily M) (u : ℕ → X) (x : X) : Prop :=
  (fun n ↦ d.dist (u n) x) ∈ N

theorem convergesTo_def (N : NullSeqFamily M) (u : ℕ → X) (x : X) :
    d.ConvergesTo N u x ↔ (fun n ↦ d.dist (u n) x) ∈ N := by rfl

@[simp]
theorem convergesTo_const (N : NullSeqFamily M) (x : X) :
    d.ConvergesTo N (fun _ ↦ x) x := by
  simp [ConvergesTo]

/-- Convergence is invariant under shifting the sequence index by `k`. -/
@[simp]
theorem convergesTo_shift_iff (N : NullSeqFamily M) (u : ℕ → X) (x : X) (k : ℕ) :
    d.ConvergesTo N (fun n ↦ u (n + k)) x ↔ d.ConvergesTo N u x :=
  N.shift_mem_iff fun i _ ↦ d.dist_nonneg (u i) x

/-- A sequence `u : ℕ → X` is Cauchy with respect to `N` if for all strictly increasing `a, b` with
`a k < b k`, `(fun k ↦ d.dist (u (a k)) (u (b k))) ∈ N`. -/
def IsCauchySeq (N : NullSeqFamily M) (u : ℕ → X) : Prop :=
  ∀ ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k < b k) →
    (fun k ↦ d.dist (u (a k)) (u (b k))) ∈ N

theorem isCauchySeq_def (N : NullSeqFamily M) (u : ℕ → X) :
    d.IsCauchySeq N u ↔
      ∀ ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k < b k) →
        (fun k ↦ d.dist (u (a k)) (u (b k))) ∈ N := by rfl

@[simp]
theorem isCauchySeq_const (N : NullSeqFamily M) (x : X) :
    d.IsCauchySeq N (fun _ ↦ x) := fun _ _ _ _ _ ↦ by simp

/-- Shifting a sequence by `m` preserves the Cauchy-sequence property in both directions. -/
@[simp]
theorem isCauchySeq_shift_iff (N : NullSeqFamily M) (u : ℕ → X) (m : ℕ) :
    d.IsCauchySeq N (fun n ↦ u (n + m)) ↔ d.IsCauchySeq N u := by
  constructor
  · intro hcauchy a b ha hb hab
    have ham : ∀ k, m ≤ a (k + m) := fun k ↦
      le_trans (Nat.le_add_left m k) (ha.id_le (k + m))
    have hbm : ∀ k, m ≤ b (k + m) := fun k ↦ le_trans (ham k) (le_of_lt (hab (k + m)))
    have ha' := strictMono_shift_sub ha m m ham
    have hb' := strictMono_shift_sub hb m m hbm
    have hab' : ∀ k, a (k + m) - m < b (k + m) - m := fun k ↦ by
      have h1 := ham k; have h2 := hab (k + m); omega
    have hmem := hcauchy ha' hb' hab'
    have heq : (fun k ↦ d.dist (u (a (k + m) - m + m)) (u (b (k + m) - m + m))) =
        fun k ↦ d.dist (u (a (k + m))) (u (b (k + m))) := funext fun k ↦ by
      rw [Nat.sub_add_cancel (ham k), Nat.sub_add_cancel (hbm k)]
    rw [heq] at hmem
    exact (N.shift_mem_iff (u := fun k ↦ d.dist (u (a k)) (u (b k)))
      fun i _ ↦ d.dist_nonneg (u (a i)) (u (b i))).mp hmem
  · exact fun hcauchy _ _ ha hb hab ↦
      hcauchy (fun _ _ h ↦ Nat.add_lt_add_right (ha h) m)
        (fun _ _ h ↦ Nat.add_lt_add_right (hb h) m)
        (fun k ↦ Nat.add_lt_add_right (hab k) m)

/-- Completeness of an `M`-distance space with respect to `N`: every Cauchy sequence converges. -/
def IsComplete (N : NullSeqFamily M) : Prop :=
  ∀ ⦃u : ℕ → X⦄, d.IsCauchySeq N u → ∃ x : X, d.ConvergesTo N u x

theorem isComplete_def (N : NullSeqFamily M) :
    d.IsComplete N ↔ ∀ ⦃u : ℕ → X⦄, d.IsCauchySeq N u → ∃ x : X, d.ConvergesTo N u x := by rfl

/-- The Fréchet-Wilson property on `(X, d)` with respect to `N`. -/
def HasFrechetWilson (N : NullSeqFamily M) : Prop :=
  ∀ ⦃x y z : ℕ → X⦄,
    (fun n ↦ d.dist (x n) (z n) + d.dist (z n) (y n)) ∈ N →
      (fun n ↦ d.dist (x n) (y n)) ∈ N

theorem hasFrechetWilson_def (N : NullSeqFamily M) :
    d.HasFrechetWilson N ↔
      ∀ ⦃x y z : ℕ → X⦄,
        (fun n ↦ d.dist (x n) (z n) + d.dist (z n) (y n)) ∈ N →
          (fun n ↦ d.dist (x n) (y n)) ∈ N := by rfl

/-- The strong Fréchet-Wilson property (`FM`-space). -/
def IsFMSpace (N : NullSeqFamily M) : Prop :=
  ∀ (u : ℕ → X) ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k < b k) →
    (fun k ↦ orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) (a k) (b k - 1)) ∈ N →
      (fun k ↦ d.dist (u (a k)) (u (b k))) ∈ N

theorem isFMSpace_def (N : NullSeqFamily M) :
    d.IsFMSpace N ↔
      ∀ (u : ℕ → X) ⦃a b : ℕ → ℕ⦄, StrictMono a → StrictMono b → (∀ k, a k < b k) →
        (fun k ↦ orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) (a k) (b k - 1)) ∈ N →
          (fun k ↦ d.dist (u (a k)) (u (b k))) ∈ N := by rfl

end Definitions

section Properties

variable {X M : Type*} [AddMonoid M] [PartialOrder M] {d : MDistance X M}

/-- Every subsequence of a converging sequence converges to the same limit. -/
theorem ConvergesTo.comp_strictMono {N : NullSeqFamily M} {u : ℕ → X} {x : X}
    (h : d.ConvergesTo N u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    d.ConvergesTo N (u ∘ φ) x :=
  N.subseq_mem h hφ

/-- By symmetry of `d`, `ConvergesTo` also gives `(fun n ↦ d.dist x (u n)) ∈ N`. -/
theorem ConvergesTo.dist_symm_mem {N : NullSeqFamily M} {u : ℕ → X} {x : X}
    (h : d.ConvergesTo N u x) : (fun n ↦ d.dist x (u n)) ∈ N := by
  rw [ConvergesTo] at h
  simpa [d.dist_comm] using h

/-- Every subsequence of a Cauchy sequence is Cauchy. -/
theorem IsCauchySeq.comp_strictMono {N : NullSeqFamily M} {u : ℕ → X}
    (hu : d.IsCauchySeq N u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    d.IsCauchySeq N (u ∘ φ) :=
  fun _ _ ha hb hab ↦ hu (hφ.comp ha) (hφ.comp hb) fun k ↦ hφ (hab k)

/-- Under `HasFrechetWilson`, if `(fun n ↦ d.dist (x n) (z n)) ∈ N` and
`(fun n ↦ d.dist (z n) (y n)) ∈ N`, then `(fun n ↦ d.dist (x n) (y n)) ∈ N`. -/
theorem HasFrechetWilson.dist_mem_of_mem {N : NullSeqFamily M} (hd : d.HasFrechetWilson N)
    {x y z : ℕ → X} (hxz : (fun n ↦ d.dist (x n) (z n)) ∈ N)
    (hzy : (fun n ↦ d.dist (z n) (y n)) ∈ N) :
    (fun n ↦ d.dist (x n) (y n)) ∈ N :=
  hd (N.add_mem hxz hzy)

/-- Under the Fréchet-Wilson property, limits of convergent sequences are unique. -/
theorem convergesTo_unique (d : MDistance X M) {N : NullSeqFamily M} (hd : d.HasFrechetWilson N)
    {u : ℕ → X} {x y : X} (hx : d.ConvergesTo N u x) (hy : d.ConvergesTo N u y) :
    x = y :=
  d.dist_eq_zero_iff.mp (N.eq_zero_of_const_mem (hd.dist_mem_of_mem hx.dist_symm_mem hy))

/-- Under the Fréchet-Wilson property, every convergent sequence is a Cauchy sequence. -/
theorem ConvergesTo.isCauchySeq {N : NullSeqFamily M} {u : ℕ → X} {x : X}
    (hx : d.ConvergesTo N u x) (hd : d.HasFrechetWilson N) :
    d.IsCauchySeq N u :=
  fun _ _ ha hb _ ↦ hd.dist_mem_of_mem (hx.comp_strictMono ha) (hx.comp_strictMono hb).dist_symm_mem

/-- Every `FM`-space satisfies the Fréchet-Wilson property, proved via the interleaved sequence
`x₀, z₀, y₀, x₁, z₁, y₁, …` with `a k = 3 * k` and `b k = 3 * k + 2`. -/
theorem IsFMSpace.hasFrechetWilson {N : NullSeqFamily M} (hFM : d.IsFMSpace N) :
    d.HasFrechetWilson N := by
  intro x y z hsum
  let u : ℕ → X := fun n ↦
    if n % 3 = 0 then x (n / 3) else if n % 3 = 1 then z (n / 3) else y (n / 3)
  have hu0 : ∀ k, u (3 * k) = x k := fun k ↦ by
    have hd : 3 * k / 3 = k := by omega
    simp [u, hd]
  have hu1 : ∀ k, u (3 * k + 1) = z k := fun k ↦ by
    have hm1 : (3 * k + 1) % 3 = 1 := by omega
    have hd : (3 * k + 1) / 3 = k := by omega
    simp [u, hm1, hd]
  have hu2 : ∀ k, u (3 * k + 2) = y k := fun k ↦ by
    dsimp [u]
    split_ifs with h0 h1
    · omega
    · omega
    · exact congrArg y (by omega)
  have ha : StrictMono (fun k ↦ 3 * k) := fun i j hij ↦ by dsimp only; omega
  have hb : StrictMono (fun k ↦ 3 * k + 2) := fun i j hij ↦ by dsimp only; omega
  have hab : ∀ k, 3 * k < 3 * k + 2 := fun _ ↦ by omega
  have hstep :
      (fun k ↦ orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) (3 * k) (3 * k + 2 - 1)) =
        fun k ↦ d.dist (x k) (z k) + d.dist (z k) (y k) := funext fun k ↦ by
    have hsub : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    have hadd : 3 * k + 1 + 1 = 3 * k + 2 := by omega
    rw [hsub, orderedSum_pair, hu0, hu1, hadd, hu2]
  simpa [hu0, hu2] using hFM u ha hb hab (hstep.symm ▸ hsum)

/-- In an `FM`-space, any sequence `u : ℕ → X` whose consecutive step distances
`d.dist (u k) (u (k + 1))` form a Cauchy series is a Cauchy sequence. -/
theorem IsFMSpace.isCauchySeq_of_isCauchySeries_step {N : NullSeqFamily M}
    (hFM : d.IsFMSpace N) {u : ℕ → X}
    (hser : IsCauchySeries N (fun k ↦ d.dist (u k) (u (k + 1)))) :
    d.IsCauchySeq N u := by
  intro a b ha hb hab
  have hb' : StrictMono (fun k ↦ b k - 1) := fun i j hij ↦ by
    dsimp only
    have hi : 1 ≤ b i := Nat.one_le_of_lt (hab i)
    have hj : b i < b j := hb hij
    omega
  exact hFM u ha hb hab (hser.2 ha hb' fun k ↦ Nat.le_sub_one_of_lt (hab k))

end Properties

end MDistance

/-! ### Section 2.3 & Appendix A: E-convergence and E-null sequence families -/

/-- A valid family `E ⊆ M_+ \ {0}` of positive thresholds on a partially ordered monoid `M`:
nonempty, strictly positive, separating `0` among nonnegative elements, and closed under halving. -/
structure ValidEpsilonSet (M : Type*) [AddMonoid M] [PartialOrder M] (E : Set M) : Prop where
  /-- The threshold set `E` is nonempty. -/
  nonempty : E.Nonempty
  /-- Every threshold `e ∈ E` is strictly positive. -/
  subset_pos : ∀ ⦃e : M⦄, e ∈ E → 0 < e
  /-- Only `0` in `M_+` lies below every `e ∈ E`. -/
  eq_zero_of_forall_le : ∀ ⦃x : M⦄, 0 ≤ x → (∀ e ∈ E, x ≤ e) → x = 0
  /-- Every threshold `e ∈ E` dominates `δ + δ` for some `δ ∈ E`. -/
  exists_double_le : ∀ e ∈ E, ∃ δ ∈ E, δ + δ ≤ e

/-- The family `N_E(M)` of `E`-null sequences associated to `hE : ValidEpsilonSet M E`. -/
def epsilonNullSeqFamily {M : Type*} [AddMonoid M] [PartialOrder M]
    [AddLeftMono M] [AddRightMono M] {E : Set M} (hE : ValidEpsilonSet M E) :
    NullSeqFamily M where
  carrier := {u : ℕ → M | (∀ n, 0 ≤ u n) ∧ ∀ e ∈ E, ∃ K : ℕ, ∀ n ≥ K, u n < e}
  nonneg_of_mem' _ hu := hu.1
  zero_mem' := ⟨fun _ ↦ le_rfl, fun _ he ↦ ⟨0, fun _ _ ↦ hE.subset_pos he⟩⟩
  eq_zero_of_const_mem' _ hx hu :=
    hE.eq_zero_of_forall_le hx fun e he ↦
      let ⟨K, hK⟩ := hu.2 e he; le_of_lt (hK K le_rfl)
  add_mem' u v hu hv := by
    refine ⟨fun n ↦ add_nonneg (hu.1 n) (hv.1 n), fun e he ↦ ?_⟩
    have he_pos : 0 < e := hE.subset_pos he
    have hex_not_le : ∃ η ∈ E, ¬ e ≤ η := by
      by_contra! hall
      exact ne_of_gt he_pos (hE.eq_zero_of_forall_le (le_of_lt he_pos) hall)
    obtain ⟨η, hηE, hne_le⟩ := hex_not_le
    obtain ⟨δ₁, hδ₁E, hδ₁⟩ := hE.exists_double_le e he
    obtain ⟨δ₂, hδ₂E, hδ₂⟩ := hE.exists_double_le η hηE
    obtain ⟨K₁, hK₁⟩ := hu.2 δ₁ hδ₁E
    obtain ⟨K₂, hK₂⟩ := hu.2 δ₂ hδ₂E
    obtain ⟨K₃, hK₃⟩ := hv.2 δ₁ hδ₁E
    obtain ⟨K₄, hK₄⟩ := hv.2 δ₂ hδ₂E
    refine ⟨max (max K₁ K₂) (max K₃ K₄), fun n hn ↦ ?_⟩
    have hn₁ : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₂ : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn₃ : K₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn₄ : K₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hle_e : u n + v n ≤ e :=
      le_trans (add_le_add (le_of_lt (hK₁ n hn₁)) (le_of_lt (hK₃ n hn₃))) hδ₁
    have hle_η : u n + v n ≤ η :=
      le_trans (add_le_add (le_of_lt (hK₂ n hn₂)) (le_of_lt (hK₄ n hn₄))) hδ₂
    exact lt_of_le_of_ne hle_e fun hEq ↦ hne_le (hEq ▸ hle_η)
  mem_of_le' _ _ hu hv0 hvu :=
    ⟨hv0, fun e he ↦
      let ⟨K, hK⟩ := hu.2 e he; ⟨K, fun n hn ↦ lt_of_le_of_lt (hvu n) (hK n hn)⟩⟩
  mem_of_eventuallyEq' _ _ hu hv0 hev := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop] at hev
    obtain ⟨K₀, hK₀⟩ := hev
    refine ⟨hv0, fun e he ↦ ?_⟩
    obtain ⟨K₁, hK₁⟩ := hu.2 e he
    exact ⟨max K₀ K₁, fun n hn ↦
      (hK₀ n (le_trans (le_max_left _ _) hn)).symm ▸ hK₁ n (le_trans (le_max_right _ _) hn)⟩
  prepend_mem' u hu x hx := by
    refine ⟨fun n ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only; split_ifs <;> [exact hx; exact hu.1 (n - 1)]
    · obtain ⟨K, hK⟩ := hu.2 e he
      refine ⟨K + 1, fun n hn ↦ ?_⟩
      have hne : n ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact hK (n - 1) (by omega)
  subseq_mem' u hu φ hφ :=
    ⟨fun n ↦ hu.1 (φ n), fun e he ↦
      let ⟨K, hK⟩ := hu.2 e he; ⟨K, fun n hn ↦ hK (φ n) (le_trans hn (hφ.id_le n))⟩⟩

@[simp]
theorem mem_epsilonNullSeqFamily_iff {M : Type*} [AddMonoid M] [PartialOrder M]
    [AddLeftMono M] [AddRightMono M] {E : Set M} (hE : ValidEpsilonSet M E) {u : ℕ → M} :
    u ∈ epsilonNullSeqFamily hE ↔ (∀ n, 0 ≤ u n) ∧ ∀ e ∈ E, ∃ K : ℕ, ∀ n ≥ K, u n < e := by rfl

/-- Strictly positive real numbers `(0, ∞)` form a valid threshold set in `ℝ`. -/
theorem realPosEpsilonSet : ValidEpsilonSet ℝ (Set.Ioi 0) where
  nonempty := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  subset_pos _ he := he
  eq_zero_of_forall_le x hx hall := by
    by_contra hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hle := hall (x / 2) (half_pos hxpos)
    linarith
  exists_double_le e he := ⟨e / 2, half_pos he, by linarith⟩

/-- Standard null-sequence family on `ℝ` induced by `Set.Ioi 0`. -/
def realNullSeqFamily : NullSeqFamily ℝ :=
  epsilonNullSeqFamily realPosEpsilonSet

/-- Membership in `realNullSeqFamily` is equivalent to nonnegativity and convergence to `0`. -/
theorem mem_realNullSeqFamily_iff {u : ℕ → ℝ} :
    u ∈ realNullSeqFamily ↔ (∀ n, 0 ≤ u n) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [realNullSeqFamily, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ forall₂_congr fun n _ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]

/-- Strictly positive continuous functions `{f : C(T, ℝ) | ∀ t, 0 < f t}` on a nonempty space `T`
form a valid threshold set in `C(T, ℝ)`. -/
theorem contMapPosEpsilonSet (T : Type*) [TopologicalSpace T] [Nonempty T] :
    ValidEpsilonSet C(T, ℝ) {f : C(T, ℝ) | ∀ t, 0 < f t} where
  nonempty := ⟨ContinuousMap.const T 1, fun _ ↦ zero_lt_one⟩
  subset_pos f hf := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact ContinuousMap.lt_def.mpr ⟨fun t ↦ le_of_lt (hf t), t₀, hf t₀⟩
  eq_zero_of_forall_le f hf hall := by
    ext t
    change f t = 0
    have ht0 : 0 ≤ f t := hf t
    by_contra hne
    have hpos : 0 < f t := lt_of_le_of_ne ht0 (Ne.symm hne)
    have hle : f t ≤ f t / 2 := hall (ContinuousMap.const T (f t / 2)) (fun _ ↦ half_pos hpos) t
    linarith
  exists_double_le e he := by
    refine ⟨⟨fun t ↦ e t / 2, e.continuous.div_const 2⟩, fun t ↦ half_pos (he t), fun t ↦ ?_⟩
    change e t / 2 + e t / 2 ≤ e t
    linarith

/-- Standard `E`-null sequence family on `C(T, ℝ)` induced by strictly positive functions. -/
def contMapNullSeqFamily (T : Type*) [TopologicalSpace T] [Nonempty T] : NullSeqFamily C(T, ℝ) :=
  epsilonNullSeqFamily (contMapPosEpsilonSet T)

/-- On a compact nonempty space `T`, membership in `contMapNullSeqFamily T` is equivalent to
pointwise nonnegativity together with convergence `Tendsto u atTop (nhds 0)` in the uniform norm
topology on `C(T, ℝ)`. -/
theorem mem_contMapNullSeqFamily_iff (T : Type*) [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {u : ℕ → C(T, ℝ)} :
    u ∈ contMapNullSeqFamily T ↔
      (∀ n, 0 ≤ u n) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [contMapNullSeqFamily, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := h (ContinuousMap.const T (ε / 2)) (fun _ ↦ half_pos hε)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hle : u n ≤ ContinuousMap.const T (ε / 2) := le_of_lt (hK n hn)
    have hnorm : ‖u n‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (le_of_lt (half_pos hε))).mpr fun t ↦ by
      have hut : 0 ≤ (u n) t := hu n t
      rw [Real.norm_eq_abs, abs_of_nonneg hut]
      exact hle t
    linarith
  · intro h e he
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty e.continuous.continuousOn
    have hm : 0 < e t₀ := he t₀
    obtain ⟨K, hK⟩ := h (e t₀ / 2) (half_pos hm)
    refine ⟨K, fun n hn ↦ ContinuousMap.lt_def.mpr ?_⟩
    have hnorm : ‖u n‖ < e t₀ / 2 := by simpa [dist_zero_right] using hK n hn
    have hpt : ∀ t, u n t < e t := fun t ↦ by
      have h1 : u n t ≤ ‖u n‖ := ContinuousMap.apply_le_norm (u n) t
      have h2 : e t₀ ≤ e t := ht₀ (Set.mem_univ t)
      linarith
    exact ⟨fun t ↦ le_of_lt (hpt t), t₀, hpt t₀⟩

/-- Characterization of `E`-convergence: `u` converges to `x` with respect to
`epsilonNullSeqFamily hE` if and only if for every `e ∈ E`, `d.dist (u n) x < e` eventually. -/
@[simp]
theorem MDistance.convergesTo_epsilonNullSeqFamily_iff
    {X M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M] [AddRightMono M]
    (d : MDistance X M) {E : Set M} (hE : ValidEpsilonSet M E) (u : ℕ → X) (x : X) :
    d.ConvergesTo (epsilonNullSeqFamily hE) u x ↔
      ∀ e ∈ E, ∃ K : ℕ, ∀ n ≥ K, d.dist (u n) x < e := by
  simp [MDistance.ConvergesTo, d.dist_nonneg]

private theorem exists_strictMono_block_counterexample {P : ℕ → ℕ → Prop}
    (h : ∀ K : ℕ, ∃ n m : ℕ, K ≤ n ∧ n ≤ m ∧ P n m) :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧ (∀ k, a k ≤ b k) ∧ ∀ k, P (a k) (b k) := by
  classical
  let pick : ℕ → ℕ × ℕ := fun K ↦
    (Classical.choose (h K), Classical.choose (Classical.choose_spec (h K)))
  have hpick : ∀ K, K ≤ (pick K).1 ∧ (pick K).1 ≤ (pick K).2 ∧ P (pick K).1 (pick K).2 := fun K ↦
    Classical.choose_spec (Classical.choose_spec (h K))
  let pairSeq : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (pick 0) (fun _ prev ↦ pick (prev.2 + 1)) k
  have hp : ∀ k, (pairSeq k).1 ≤ (pairSeq k).2 ∧ P (pairSeq k).1 (pairSeq k).2 := fun k ↦ by
    cases k with
    | zero => exact (hpick 0).2
    | succ j => exact (hpick ((pairSeq j).2 + 1)).2
  refine ⟨fun k ↦ (pairSeq k).1, fun k ↦ (pairSeq k).2,
    strictMono_nat_of_lt_succ fun k ↦ ?_, strictMono_nat_of_lt_succ fun k ↦ ?_,
    fun k ↦ (hp k).1, fun k ↦ (hp k).2⟩
  · have hk := (hpick ((pairSeq k).2 + 1)).1
    have hle := (hp k).1
    change (pairSeq k).1 < (pick ((pairSeq k).2 + 1)).1; omega
  · have hk1 := (hpick ((pairSeq k).2 + 1)).1
    have hk2 := (hpick ((pairSeq k).2 + 1)).2.1
    change (pairSeq k).2 < (pick ((pairSeq k).2 + 1)).2; omega

/-- Characterization of `E`-Cauchy series: a nonnegative series `∑ u_k` is a Cauchy series with
respect to `epsilonNullSeqFamily hE` if and only if for every `e ∈ E`, `orderedSum u n m < e` for
all sufficiently large `n ≤ m`. -/
theorem isCauchySeries_epsilonNullSeqFamily_iff
    {M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M] [AddRightMono M]
    {E : Set M} (hE : ValidEpsilonSet M E) {u : ℕ → M} (hu : ∀ n, 0 ≤ u n) :
    IsCauchySeries (epsilonNullSeqFamily hE) u ↔
      ∀ e ∈ E, ∃ K : ℕ, ∀ ⦃n m : ℕ⦄, K ≤ n → n ≤ m → orderedSum u n m < e := by
  constructor
  · intro hcauchy e he
    by_contra! hnot
    obtain ⟨a, b, ha, hb, hab, hbad⟩ := exists_strictMono_block_counterexample hnot
    obtain ⟨K, hK⟩ := (hcauchy.2 ha hb hab).2 e he
    exact hbad K (hK K le_rfl)
  · exact fun htail ↦ ⟨hu, fun _ _ ha _ hab ↦
      ⟨fun _ ↦ orderedSum_nonneg fun i _ _ ↦ hu i, fun e he ↦
        let ⟨K, hK⟩ := htail e he
        ⟨K, fun k hk ↦ hK (le_trans hk (ha.id_le k)) (hab k)⟩⟩⟩

/-- Sufficiency direction of the `E`-characterization of `FM`-spaces. -/
theorem MDistance.isFMSpace_of_epsilon_chain
    {X M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M] [AddRightMono M]
    (d : MDistance X M) {E : Set M} (hE : ValidEpsilonSet M E)
    (hchain : ∀ e ∈ E, ∃ δ ∈ E, ∀ (m : ℕ) (c : ℕ → X), 1 ≤ m →
      orderedSum (fun k ↦ d.dist (c k) (c (k + 1))) 0 (m - 1) < δ → d.dist (c 0) (c m) < e) :
    d.IsFMSpace (epsilonNullSeqFamily hE) := by
  intro u a b ha hb hab hstep
  refine ⟨fun k ↦ d.dist_nonneg (u (a k)) (u (b k)), fun e he ↦ ?_⟩
  obtain ⟨δ, hδE, hδ⟩ := hchain e he
  obtain ⟨K, hK⟩ := hstep.2 δ hδE
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt := hab k
  have hm : 1 ≤ b k - a k := by omega
  have hsum : orderedSum (fun j ↦ d.dist (u (j + a k)) (u ((j + 1) + a k))) 0 (b k - a k - 1) =
      orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) (a k) (b k - 1) := by
    have hshift := orderedSum_shift (fun s ↦ d.dist (u s) (u (s + 1))) 0 (b k - a k - 1) (a k)
    have htop : b k - a k - 1 + a k = b k - 1 := by omega
    rw [Nat.zero_add, htop] at hshift
    exact (orderedSum_congr fun j _ _ ↦ by rw [Nat.add_right_comm j 1 (a k)]).trans hshift
  have hlt_δ : orderedSum (fun j ↦ d.dist (u (j + a k)) (u ((j + 1) + a k))) 0 (b k - a k - 1) <
      δ := hsum.symm ▸ hK k hk
  have hres := hδ (b k - a k) (fun j ↦ u (j + a k)) hm hlt_δ
  rwa [Nat.zero_add, Nat.sub_add_cancel (le_of_lt hlt)] at hres

/-- Full `E`-characterization of `FM`-spaces when `E` contains at least one null sequence
`δseq ∈ epsilonNullSeqFamily hE`. -/
theorem MDistance.isFMSpace_epsilonNullSeqFamily_iff
    {X M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M] [AddRightMono M]
    (d : MDistance X M) {E : Set M} (hE : ValidEpsilonSet M E)
    (hnull : ∃ δseq : ℕ → M, (∀ k, δseq k ∈ E) ∧ δseq ∈ epsilonNullSeqFamily hE) :
    d.IsFMSpace (epsilonNullSeqFamily hE) ↔
      ∀ e ∈ E, ∃ δ ∈ E, ∀ (m : ℕ) (c : ℕ → X), 1 ≤ m →
        orderedSum (fun k ↦ d.dist (c k) (c (k + 1))) 0 (m - 1) < δ → d.dist (c 0) (c m) < e := by
  refine ⟨fun hFM e he ↦ ?_, d.isFMSpace_of_epsilon_chain hE⟩
  by_contra! hbad
  classical
  obtain ⟨δseq, hδE, hδN⟩ := hnull
  have hex : ∀ k : ℕ, ∃ (m : ℕ) (c : ℕ → X), 1 ≤ m ∧
      orderedSum (fun j ↦ d.dist (c j) (c (j + 1))) 0 (m - 1) < δseq k ∧
      ¬ d.dist (c 0) (c m) < e := fun k ↦ hbad (δseq k) (hδE k)
  let m : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  let c : ℕ → ℕ → X := fun k ↦ Classical.choose (Classical.choose_spec (hex k))
  have hm : ∀ k, 1 ≤ m k := fun k ↦ (Classical.choose_spec (Classical.choose_spec (hex k))).1
  have hsum_lt : ∀ k, orderedSum (fun j ↦ d.dist (c k j) (c k (j + 1))) 0 (m k - 1) < δseq k :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hex k))).2.1
  have hnot_lt : ∀ k, ¬ d.dist (c k 0) (c k (m k)) < e :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hex k))).2.2
  let start : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun j acc ↦ acc + (m j + 1)) k
  have start_succ : ∀ k, start (k + 1) = start k + (m k + 1) := fun _ ↦ rfl
  have hstart_mono : StrictMono start :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [start_succ]; omega
  let stop : ℕ → ℕ := fun k ↦ start k + m k
  have hstop_mono : StrictMono stop := strictMono_nat_of_lt_succ fun k ↦ by
    have hk1 := hm (k + 1); dsimp [stop]; rw [start_succ]; omega
  have hstart_lt_stop : ∀ k, start k < stop k := fun k ↦ by
    have hk := hm k; dsimp [stop]; omega
  have hex_block : ∀ s : ℕ, ∃ k : ℕ, s < start (k + 1) := fun s ↦
    ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (hstart_mono.id_le (s + 1))⟩
  let kOf : ℕ → ℕ := fun s ↦ Nat.find (hex_block s)
  have hkOf_eq : ∀ k j, j ≤ m k → kOf (start k + j) = k := by
    intro k j hj
    have hlt : start k + j < start (k + 1) := by rw [start_succ]; omega
    have hle_k : kOf (start k + j) ≤ k := Nat.find_min' (hex_block (start k + j)) hlt
    have hfind : start k + j < start (kOf (start k + j) + 1) :=
      Nat.find_spec (hex_block (start k + j))
    set k₀ := kOf (start k + j)
    apply le_antisymm hle_k
    by_contra hlt_k
    have hle1 : k₀ + 1 ≤ k := by omega
    have hmono : start (k₀ + 1) ≤ start k := hstart_mono.monotone hle1
    omega
  let y : ℕ → X := fun s ↦ c (kOf s) (s - start (kOf s))
  have hy_eq : ∀ k j, j ≤ m k → y (start k + j) = c k j := fun k j hj ↦ by
    dsimp [y]; rw [hkOf_eq k j hj, Nat.add_sub_cancel_left]
  have hstep_le : ∀ k,
      orderedSum (fun s ↦ d.dist (y s) (y (s + 1))) (start k) (stop k - 1) ≤ δseq k := by
    intro k
    have hk := hm k
    have hshift := orderedSum_shift (fun s ↦ d.dist (y s) (y (s + 1))) 0 (m k - 1) (start k)
    have htop : m k - 1 + start k = stop k - 1 := by dsimp [stop]; omega
    rw [Nat.zero_add, htop] at hshift
    rw [← hshift]
    have hcongr : orderedSum (fun j ↦ d.dist (y (j + start k)) (y (j + start k + 1))) 0 (m k - 1) =
        orderedSum (fun j ↦ d.dist (c k j) (c k (j + 1))) 0 (m k - 1) :=
      orderedSum_congr fun j _ hj ↦ by
        rw [Nat.add_comm j (start k), Nat.add_assoc (start k) j 1,
          hy_eq k j (by omega), hy_eq k (j + 1) (by omega)]
    exact hcongr ▸ le_of_lt (hsum_lt k)
  have hstep_mem :
      (fun k ↦ orderedSum (fun s ↦ d.dist (y s) (y (s + 1))) (start k) (stop k - 1)) ∈
        epsilonNullSeqFamily hE :=
    (epsilonNullSeqFamily hE).mem_of_le hδN
      (fun _ ↦ orderedSum_nonneg fun s _ _ ↦ d.dist_nonneg (y s) (y (s + 1))) hstep_le
  have hend_mem := hFM y hstart_mono hstop_mono hstart_lt_stop hstep_mem
  obtain ⟨K, hK⟩ := hend_mem.2 e he
  have hlt_e : d.dist (y (start K)) (y (stop K)) < e := hK K le_rfl
  have hy0 : y (start K) = c K 0 := by simpa using hy_eq K 0 (Nat.zero_le (m K))
  have hym : y (stop K) = c K (m K) := hy_eq K (m K) le_rfl
  rw [hy0, hym] at hlt_e
  exact hnot_lt K hlt_e

/-- Characterization of `E`-Cauchy sequences in an `M`-distance space (including every `FM`-space):
`u : ℕ → X` is Cauchy with respect to `epsilonNullSeqFamily hE` if and only if for every `e ∈ E`,
`d.dist (u n) (u m) < e` for all sufficiently large `n ≤ m`. -/
theorem MDistance.isCauchySeq_epsilonNullSeqFamily_iff
    {X M : Type*} [AddMonoid M] [PartialOrder M] [AddLeftMono M] [AddRightMono M]
    (d : MDistance X M) {E : Set M} (hE : ValidEpsilonSet M E) (u : ℕ → X) :
    d.IsCauchySeq (epsilonNullSeqFamily hE) u ↔
      ∀ e ∈ E, ∃ K : ℕ, ∀ ⦃n m : ℕ⦄, K ≤ n → n ≤ m → d.dist (u n) (u m) < e := by
  constructor
  · intro hcauchy e he
    by_contra! hnot
    obtain ⟨a, b, ha, hb, hab, hbad⟩ := exists_strictMono_block_counterexample hnot
    have hab_lt : ∀ k, a k < b k := fun k ↦
      (eq_or_lt_of_le (hab k)).resolve_left fun heq ↦
        hbad k (by rw [heq, d.dist_self]; exact hE.subset_pos he)
    obtain ⟨K, hK⟩ := (hcauchy ha hb hab_lt).2 e he
    exact hbad K (hK K le_rfl)
  · exact fun htail a b ha _ hab ↦
      ⟨fun k ↦ d.dist_nonneg (u (a k)) (u (b k)), fun e he ↦
        let ⟨K, hK⟩ := htail e he
        ⟨K, fun k hk ↦ hK (le_trans hk (ha.id_le k)) (le_of_lt (hab k))⟩⟩

end Papers.arxiv_2103_13914
