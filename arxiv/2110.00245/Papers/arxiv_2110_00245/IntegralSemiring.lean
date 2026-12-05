module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
"Integration in semirings", arXiv:2110.00245 (v1), https://arxiv.org/abs/2110.00245.
Original paper copyright (c) 2021 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2110_00245.Defs

/-!
# The Semiring of Integral Sets of a Semiring Derivation

Given a derivation `d` on a semiring `S`, this module constructs the family
$I_d(S) = \{\emptyset\} \cup \{I_d(x) \mid x \in S\}$ of `d`-integral sets of `S` (with the empty
set adjoined so that `∅` belongs to $I_d(S)$ even when `d` is surjective) and equips the bundled
carrier `d.IntegralFamily` with binary operations `+` ($\oplus$) and `*` ($\odot$) and zero element
`0` ($\emptyset$):
- $I_d(x) \oplus I_d(y) = I_d(x + y)$ when $I_d(x)$ and $I_d(y)$ are nonempty, and
  $z \oplus \emptyset = \emptyset \oplus z = z$;
- $I_d(x) \odot I_d(y) = I_d(x \cdot y)$ when $I_d(x)$ and $I_d(y)$ are nonempty, and
  $z \odot \emptyset = \emptyset \odot z = \emptyset$.

Unconditionally, `d.IntegralFamily` forms an `AddCommMonoid` and a `MulZeroClass`. When the set
$\mathrm{Int}_d(S)$ of `d`-integrable elements is closed under multiplication
(`d.integrableSet * d.integrableSet ⊆ d.integrableSet`), `d.IntegralFamily` forms a
(not necessarily unital) semiring (`NonUnitalSemiring`). In particular, this multiplicative closure
condition holds whenever `d x * d y = 0` for all `x, y : S`.

## Main declarations

- `SemiringDerivation.integralFamily`: the set $I_d(S) = \{\emptyset\} \cup \mathrm{range}(I_d)$
  of `d`-integral subsets of `S`.
- `SemiringDerivation.integralSet_eq_integralSet_iff_of_nonempty`,
  `SemiringDerivation.existsUnique_integrable_of_mem_integralFamily_of_nonempty`: uniqueness of the
  `d`-integrable index representing a nonempty member of $I_d(S)$.
- `SemiringDerivation.IntegralFamily`, `SemiringDerivation.mkIntegralSet`,
  `SemiringDerivation.integrableIndex`: the bundled carrier type of $I_d(S)$, its constructor
  $x \mapsto I_d(x)$, and the canonical `d`-integrable index of a nonzero element.
- `SemiringDerivation.instAddIntegralFamily`, `SemiringDerivation.instMulIntegralFamily`,
  `SemiringDerivation.instAddCommMonoidIntegralFamily`,
  `SemiringDerivation.instMulZeroClassIntegralFamily`,
  `SemiringDerivation.mkIntegralSet_add_mkIntegralSet`,
  `SemiringDerivation.mkIntegralSet_mul_mkIntegralSet`: the operations $\oplus$ and $\odot$ on
  `d.IntegralFamily` and their unconditional additive-monoid and zero-multiplication laws.
- `SemiringDerivation.integralFamilyNonUnitalSemiring`,
  `SemiringDerivation.integralFamily_mul_assoc`,
  `SemiringDerivation.integralFamily_left_distrib`,
  `SemiringDerivation.integralFamily_right_distrib`: the `NonUnitalSemiring` structure and
  equational laws on `d.IntegralFamily` when $\mathrm{Int}_d(S)$ is closed under multiplication.
- `SemiringDerivation.integrableSet_mul_subset_of_map_mul_map_eq_zero`,
  `SemiringDerivation.integralFamilyNonUnitalSemiringOfMulZero`: sufficient condition
  `∀ x y, d x * d y = 0` for multiplicative closure of $\mathrm{Int}_d(S)$ and the induced
  `NonUnitalSemiring` structure on `d.IntegralFamily`.

## Source correspondence

- Family $I_d(S)$ and binary operations $\oplus$, $\odot$ (`main.tex`, lines 435–451):
  `SemiringDerivation.integralFamily`, `SemiringDerivation.IntegralFamily`,
  `SemiringDerivation.mkIntegralSet`, `SemiringDerivation.instAddIntegralFamily`,
  `SemiringDerivation.instMulIntegralFamily`,
  `SemiringDerivation.mkIntegralSet_add_mkIntegralSet`,
  `SemiringDerivation.mkIntegralSet_mul_mkIntegralSet`.
- Theorem 16 and condition (1) (`main.tex`, lines 434–507):
  `SemiringDerivation.instAddCommMonoidIntegralFamily`,
  `SemiringDerivation.instMulZeroClassIntegralFamily`,
  `SemiringDerivation.integralFamily_mul_assoc`,
  `SemiringDerivation.integralFamily_left_distrib`,
  `SemiringDerivation.integralFamily_right_distrib`,
  `SemiringDerivation.integralFamilyNonUnitalSemiring`.
- Sufficient condition $d(x) \cdot d(y) = 0$ (`main.tex`, Remark 17, lines 511–513):
  `SemiringDerivation.integrableSet_mul_subset_of_map_mul_map_eq_zero`,
  `SemiringDerivation.integralFamilyNonUnitalSemiringOfMulZero`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2110_00245

namespace SemiringDerivation

section Family

variable {S : Type*} [Semiring S]

/-- Zero is `d`-integrable for every semiring derivation `d`, since `d 0 = 0`. -/
theorem zero_mem_integrableSet (d : SemiringDerivation S) : (0 : S) ∈ d.integrableSet := by
  simpa only [map_zero] using d.apply_mem_integrableSet 0

/-- If `x` and `y` have nonempty `d`-integral sets, then `x + y` also has a nonempty `d`-integral
set. -/
theorem integralSet_add_nonempty (d : SemiringDerivation S) {x y : S}
    (hx : (d.integralSet x).Nonempty) (hy : (d.integralSet y).Nonempty) :
    (d.integralSet (x + y)).Nonempty :=
  (hx.add hy).mono (d.integralSet_add_subset x y)

/-- If `x` and `y` are `d`-integrable, then `x + y` is `d`-integrable. -/
theorem add_mem_integrableSet (d : SemiringDerivation S) {x y : S}
    (hx : x ∈ d.integrableSet) (hy : y ∈ d.integrableSet) :
    x + y ∈ d.integrableSet :=
  mem_integrableSet_iff.mpr <|
    d.integralSet_add_nonempty (mem_integrableSet_iff.mp hx) (mem_integrableSet_iff.mp hy)

/-- The set $\mathrm{Int}_d(S)$ of `d`-integrable elements is closed under addition:
$\mathrm{Int}_d(S) + \mathrm{Int}_d(S) \subseteq \mathrm{Int}_d(S)$. -/
theorem integrableSet_add_subset (d : SemiringDerivation S) :
    d.integrableSet + d.integrableSet ⊆ d.integrableSet := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact d.add_mem_integrableSet hx hy

/-- The family $I_d(S) = \{\emptyset\} \cup \{I_d(x) \mid x \in S\}$ of all `d`-integral sets of
`S`, together with the empty set. -/
def integralFamily (d : SemiringDerivation S) : Set (Set S) :=
  {∅} ∪ Set.range d.integralSet

/-- Explicit definition of `SemiringDerivation.integralFamily`. -/
theorem integralFamily_def (d : SemiringDerivation S) :
    d.integralFamily = {∅} ∪ Set.range d.integralSet :=
  rfl

/-- Characterization of membership in $I_d(S)$: a subset `A : Set S` belongs to `d.integralFamily`
if and only if `A = ∅` or `d.integralSet x = A` for some `x : S`. -/
@[simp, grind =]
theorem mem_integralFamily_iff {d : SemiringDerivation S} {A : Set S} :
    A ∈ d.integralFamily ↔ A = ∅ ∨ ∃ x : S, d.integralSet x = A := by
  simp [integralFamily]

/-- The empty set belongs to $I_d(S)$ for every semiring derivation `d`. -/
theorem empty_mem_integralFamily (d : SemiringDerivation S) : ∅ ∈ d.integralFamily :=
  Set.mem_union_left _ (Set.mem_singleton ∅)

/-- For every `x : S`, the `d`-integral set $I_d(x)$ belongs to $I_d(S)$. -/
theorem integralSet_mem_integralFamily (d : SemiringDerivation S) (x : S) :
    d.integralSet x ∈ d.integralFamily :=
  Set.mem_union_right _ ⟨x, rfl⟩

/-- When $I_d(x)$ is nonempty, $I_d(x) = I_d(y)$ holds if and only if `x = y`. -/
theorem integralSet_eq_integralSet_iff_of_nonempty (d : SemiringDerivation S) {x y : S}
    (hx : (d.integralSet x).Nonempty) :
    d.integralSet x = d.integralSet y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨u, hu⟩ := hx
  have huy : u ∈ d.integralSet y := h ▸ hu
  exact (mem_integralSet_iff.mp hu).symm.trans (mem_integralSet_iff.mp huy)

/-- Every nonempty member `A` of $I_d(S)$ is of the form $I_d(x)$ for a unique `d`-integrable
element `x ∈ d.integrableSet`. -/
theorem existsUnique_integrable_of_mem_integralFamily_of_nonempty (d : SemiringDerivation S)
    {A : Set S} (hA : A ∈ d.integralFamily) (hne : A.Nonempty) :
    ∃! x : S, x ∈ d.integrableSet ∧ d.integralSet x = A := by
  rcases mem_integralFamily_iff.mp hA with rfl | ⟨x, rfl⟩
  · exact False.elim (Set.not_nonempty_empty hne)
  · refine ⟨x, ⟨mem_integrableSet_iff.mpr hne, rfl⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
    exact ((d.integralSet_eq_integralSet_iff_of_nonempty hne).mp hy.symm).symm

/-- If `A ∈ d.integralFamily` and `u ∈ A`, then `A` is the `d`-integral set $I_d(d(u))$. -/
theorem integralSet_apply_eq_of_mem_integralFamily (d : SemiringDerivation S) {A : Set S}
    (hA : A ∈ d.integralFamily) {u : S} (hu : u ∈ A) :
    d.integralSet (d u) = A := by
  rcases mem_integralFamily_iff.mp hA with rfl | ⟨x, rfl⟩
  · exact False.elim (Set.notMem_empty u hu)
  · rw [mem_integralSet_iff.mp hu]

/-- Bundled carrier type for the family $I_d(S) = \{\emptyset\} \cup \{I_d(x) \mid x \in S\}$ of
`d`-integral sets of a semiring `S`. -/
@[ext]
structure IntegralFamily (d : SemiringDerivation S) where
  /-- The underlying subset of `S` belonging to $I_d(S)$. -/
  carrier : Set S
  /-- Proof that `carrier` is either `∅` or $I_d(x)$ for some `x : S`. -/
  mem_integralFamily : carrier ∈ d.integralFamily

/-- `SetLike` instance identifying each element of `d.IntegralFamily` with its underlying subset of
`S`. -/
instance instSetLikeIntegralFamily (d : SemiringDerivation S) :
    SetLike d.IntegralFamily S where
  coe z := z.carrier
  coe_injective _ _ := IntegralFamily.ext

/-- Coercing a constructed element of `d.IntegralFamily` to `Set S` recovers its carrier. -/
@[simp]
theorem IntegralFamily.coe_mk {d : SemiringDerivation S} (s : Set S)
    (hs : s ∈ d.integralFamily) :
    ((⟨s, hs⟩ : d.IntegralFamily) : Set S) = s :=
  rfl

/-- Membership in `z.carrier` coincides with `SetLike` membership in `z : d.IntegralFamily`. -/
@[simp]
theorem IntegralFamily.mem_carrier {d : SemiringDerivation S} {z : d.IntegralFamily} {x : S} :
    x ∈ z.carrier ↔ x ∈ z :=
  Iff.rfl

/-- Extensionality of elements of `d.IntegralFamily` via elementwise membership in `S`. -/
theorem IntegralFamily.ext_mem {d : SemiringDerivation S} {z₁ z₂ : d.IntegralFamily}
    (h : ∀ x : S, x ∈ z₁ ↔ x ∈ z₂) : z₁ = z₂ :=
  SetLike.ext h

/-- The zero element of `d.IntegralFamily` is the empty set `∅`. -/
instance instZeroIntegralFamily (d : SemiringDerivation S) : Zero d.IntegralFamily where
  zero := ⟨∅, d.empty_mem_integralFamily⟩

/-- `d.IntegralFamily` is inhabited by its zero element `∅`. -/
instance instInhabitedIntegralFamily (d : SemiringDerivation S) : Inhabited d.IntegralFamily :=
  ⟨0⟩

/-- The underlying subset of `0 : d.IntegralFamily` is the empty set `∅`. -/
@[simp, grind =]
theorem carrier_zero {d : SemiringDerivation S} : (0 : d.IntegralFamily).carrier = ∅ :=
  rfl

/-- Coercing `0 : d.IntegralFamily` to `Set S` yields the empty set `∅`. -/
@[simp, norm_cast, grind =]
theorem coe_zero {d : SemiringDerivation S} : ((0 : d.IntegralFamily) : Set S) = ∅ :=
  rfl

/-- No element of `S` belongs to `0 : d.IntegralFamily`. -/
@[simp]
theorem notMem_zero {d : SemiringDerivation S} (x : S) : x ∉ (0 : d.IntegralFamily) :=
  Set.notMem_empty x

/-- An element of `d.IntegralFamily` equals `0` if and only if its carrier is empty. -/
theorem IntegralFamily.eq_zero_iff {d : SemiringDerivation S} {z : d.IntegralFamily} :
    z = 0 ↔ z.carrier = ∅ :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ IntegralFamily.ext h⟩

/-- An element of `d.IntegralFamily` is nonzero if and only if its carrier is nonempty. -/
theorem IntegralFamily.ne_zero_iff {d : SemiringDerivation S} {z : d.IntegralFamily} :
    z ≠ 0 ↔ z.carrier.Nonempty :=
  IntegralFamily.eq_zero_iff.not.trans Set.nonempty_iff_ne_empty.symm

/-- Construct the element of `d.IntegralFamily` corresponding to the `d`-integral set $I_d(x)$. -/
def mkIntegralSet (d : SemiringDerivation S) (x : S) : d.IntegralFamily :=
  ⟨d.integralSet x, d.integralSet_mem_integralFamily x⟩

/-- Explicit definition of `SemiringDerivation.mkIntegralSet`. -/
theorem mkIntegralSet_def (d : SemiringDerivation S) (x : S) :
    d.mkIntegralSet x = ⟨d.integralSet x, d.integralSet_mem_integralFamily x⟩ :=
  rfl

/-- The carrier of `d.mkIntegralSet x` is `d.integralSet x`. -/
@[simp, grind =]
theorem carrier_mkIntegralSet {d : SemiringDerivation S} (x : S) :
    (d.mkIntegralSet x).carrier = d.integralSet x :=
  rfl

/-- Coercing `d.mkIntegralSet x` to `Set S` yields `d.integralSet x`. -/
@[simp, norm_cast, grind =]
theorem coe_mkIntegralSet {d : SemiringDerivation S} (x : S) :
    ((d.mkIntegralSet x : d.IntegralFamily) : Set S) = d.integralSet x :=
  rfl

/-- Membership in `d.mkIntegralSet x`: `y ∈ d.mkIntegralSet x` holds if and only if `d y = x`. -/
@[simp, grind =]
theorem mem_mkIntegralSet_iff {d : SemiringDerivation S} {x y : S} :
    y ∈ d.mkIntegralSet x ↔ d y = x :=
  Iff.rfl

/-- `d.mkIntegralSet x` equals `0` if and only if $I_d(x)$ is empty. -/
@[simp]
theorem mkIntegralSet_eq_zero_iff {d : SemiringDerivation S} {x : S} :
    d.mkIntegralSet x = 0 ↔ d.integralSet x = ∅ :=
  IntegralFamily.eq_zero_iff

/-- `d.mkIntegralSet x` is nonzero if and only if $I_d(x)$ is nonempty. -/
theorem mkIntegralSet_ne_zero_iff {d : SemiringDerivation S} {x : S} :
    d.mkIntegralSet x ≠ 0 ↔ (d.integralSet x).Nonempty :=
  IntegralFamily.ne_zero_iff

/-- `d.mkIntegralSet x` is nonzero if and only if `x` belongs to `d.integrableSet`. -/
theorem mkIntegralSet_ne_zero_iff_mem_integrableSet {d : SemiringDerivation S} {x : S} :
    d.mkIntegralSet x ≠ 0 ↔ x ∈ d.integrableSet :=
  mkIntegralSet_ne_zero_iff.trans mem_integrableSet_iff.symm

/-- The constant set $I_d(0)$ is always nonempty (`d.integralSet 0 ≠ ∅`), since `0 ∈ I_d(0)`. -/
@[simp]
theorem integralSet_zero_ne_empty (d : SemiringDerivation S) : d.integralSet 0 ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp (mem_integrableSet_iff.mp d.zero_mem_integrableSet)

/-- The constant set $I_d(0)$ is always nonzero in `d.IntegralFamily` because `0 ∈ I_d(0)`. -/
theorem mkIntegralSet_zero_ne_zero (d : SemiringDerivation S) : d.mkIntegralSet 0 ≠ 0 :=
  mkIntegralSet_ne_zero_iff_mem_integrableSet.mpr d.zero_mem_integrableSet

/-- When $I_d(x)$ is nonempty, `d.mkIntegralSet x = d.mkIntegralSet y` holds if and only if
`x = y`. -/
theorem mkIntegralSet_eq_mkIntegralSet_iff_of_nonempty (d : SemiringDerivation S) {x y : S}
    (hx : (d.integralSet x).Nonempty) :
    d.mkIntegralSet x = d.mkIntegralSet y ↔ x = y :=
  (IntegralFamily.ext_iff.trans (d.integralSet_eq_integralSet_iff_of_nonempty hx))

/-- Every element of `d.IntegralFamily` is either `0` or `d.mkIntegralSet x` for some `x : S` with
$I_d(x)$ nonempty. -/
theorem eq_zero_or_exists_mkIntegralSet (d : SemiringDerivation S) (z : d.IntegralFamily) :
    z = 0 ∨ ∃ x : S, (d.integralSet x).Nonempty ∧ z = d.mkIntegralSet x := by
  rcases mem_integralFamily_iff.mp z.mem_integralFamily with h | ⟨x, hx⟩
  · exact Or.inl (IntegralFamily.ext h)
  · by_cases hne : (d.integralSet x).Nonempty
    · exact Or.inr ⟨x, hne, IntegralFamily.ext hx.symm⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Or.inl (IntegralFamily.ext (hx.symm.trans hne))

/-- The unique `d`-integrable element `x ∈ d.integrableSet` such that $I_d(x)$ is the carrier of a
nonzero element `z : d.IntegralFamily`. -/
noncomputable def integrableIndex (d : SemiringDerivation S) (z : d.IntegralFamily)
    (hz : z ≠ 0) : S :=
  (d.existsUnique_integrable_of_mem_integralFamily_of_nonempty z.mem_integralFamily
    (IntegralFamily.ne_zero_iff.mp hz)).choose

/-- Explicit definition of `SemiringDerivation.integrableIndex`. -/
theorem integrableIndex_def (d : SemiringDerivation S) (z : d.IntegralFamily) (hz : z ≠ 0) :
    d.integrableIndex z hz =
      (d.existsUnique_integrable_of_mem_integralFamily_of_nonempty z.mem_integralFamily
        (IntegralFamily.ne_zero_iff.mp hz)).choose :=
  rfl

/-- Defining specification of `d.integrableIndex z hz`: it belongs to `d.integrableSet` and its
`d`-integral set equals `z.carrier`. -/
theorem integrableIndex_spec (d : SemiringDerivation S) (z : d.IntegralFamily) (hz : z ≠ 0) :
    d.integrableIndex z hz ∈ d.integrableSet ∧
      d.integralSet (d.integrableIndex z hz) = z.carrier :=
  (d.existsUnique_integrable_of_mem_integralFamily_of_nonempty z.mem_integralFamily
    (IntegralFamily.ne_zero_iff.mp hz)).choose_spec.1

/-- For any nonzero `z : d.IntegralFamily`, `d.integrableIndex z hz` is `d`-integrable. -/
theorem integrableIndex_mem_integrableSet (d : SemiringDerivation S) (z : d.IntegralFamily)
    (hz : z ≠ 0) : d.integrableIndex z hz ∈ d.integrableSet :=
  (d.integrableIndex_spec z hz).1

/-- The `d`-integral set of `d.integrableIndex z hz` is `z.carrier`. -/
@[simp, grind =]
theorem integralSet_integrableIndex {d : SemiringDerivation S} (z : d.IntegralFamily)
    (hz : z ≠ 0) : d.integralSet (d.integrableIndex z hz) = z.carrier :=
  (d.integrableIndex_spec z hz).2

/-- Reconstructing an element of `d.IntegralFamily` from `d.integrableIndex z hz` recovers `z`. -/
@[simp, grind =]
theorem mkIntegralSet_integrableIndex {d : SemiringDerivation S} (z : d.IntegralFamily)
    (hz : z ≠ 0) : d.mkIntegralSet (d.integrableIndex z hz) = z :=
  IntegralFamily.ext (d.integralSet_integrableIndex z hz)

/-- Uniqueness of `d.integrableIndex`: if `d.mkIntegralSet x = z` for a nonzero `z`, then
`d.integrableIndex z hz = x`. -/
theorem integrableIndex_eq_of_mkIntegralSet_eq (d : SemiringDerivation S) {z : d.IntegralFamily}
    (hz : z ≠ 0) {x : S} (h : d.mkIntegralSet x = z) :
    d.integrableIndex z hz = x := by
  have hne : z.carrier.Nonempty := IntegralFamily.ne_zero_iff.mp hz
  have hx_car : d.integralSet x = z.carrier := congrArg IntegralFamily.carrier h
  have hx_int : x ∈ d.integrableSet := mem_integrableSet_iff.mpr (hx_car.symm ▸ hne)
  exact ((d.existsUnique_integrable_of_mem_integralFamily_of_nonempty z.mem_integralFamily
    hne).choose_spec.2 x ⟨hx_int, hx_car⟩).symm

/-- For every nonzero `d.mkIntegralSet x`, its `d`-integrable index is `x`. -/
@[simp, grind =]
theorem integrableIndex_mkIntegralSet {d : SemiringDerivation S} {x : S}
    (hz : d.mkIntegralSet x ≠ 0) :
    d.integrableIndex (d.mkIntegralSet x) hz = x :=
  d.integrableIndex_eq_of_mkIntegralSet_eq hz rfl

/-- For every element `u` belonging to a nonzero `z : d.IntegralFamily`, the canonical index
`d.integrableIndex z hz` coincides with `d u`. -/
theorem integrableIndex_eq_apply_of_mem (d : SemiringDerivation S) {z : d.IntegralFamily}
    (hz : z ≠ 0) {u : S} (hu : u ∈ z) :
    d.integrableIndex z hz = d u :=
  d.integrableIndex_eq_of_mkIntegralSet_eq hz
    (IntegralFamily.ext (d.integralSet_apply_eq_of_mem_integralFamily z.mem_integralFamily hu))

end Family

section Operations

variable {S : Type*} [Semiring S]

/-- Binary addition $\oplus$ on `d.IntegralFamily`: `0` ($\emptyset$) is the two-sided identity,
and for nonzero $I_d(x)$ and $I_d(y)$, $I_d(x) \oplus I_d(y) = I_d(x + y)$. -/
noncomputable instance instAddIntegralFamily (d : SemiringDerivation S) :
    Add d.IntegralFamily where
  add z₁ z₂ := by
    classical
    exact if h₁ : z₁ = 0 then z₂
      else if h₂ : z₂ = 0 then z₁
      else d.mkIntegralSet (d.integrableIndex z₁ h₁ + d.integrableIndex z₂ h₂)

/-- Binary multiplication $\odot$ on `d.IntegralFamily`: `0` ($\emptyset$) is a two-sided absorbing
element, and for nonzero $I_d(x)$ and $I_d(y)$, $I_d(x) \odot I_d(y) = I_d(x \cdot y)$. -/
noncomputable instance instMulIntegralFamily (d : SemiringDerivation S) :
    Mul d.IntegralFamily where
  mul z₁ z₂ := by
    classical
    exact if h₁ : z₁ = 0 then 0
      else if h₂ : z₂ = 0 then 0
      else d.mkIntegralSet (d.integrableIndex z₁ h₁ * d.integrableIndex z₂ h₂)

/-- Addition of two nonempty `d`-integral sets in `d.IntegralFamily` satisfies
$I_d(x) \oplus I_d(y) = I_d(x + y)$. -/
@[simp, grind =]
theorem mkIntegralSet_add_mkIntegralSet (d : SemiringDerivation S) {x y : S}
    (hx : (d.integralSet x).Nonempty) (hy : (d.integralSet y).Nonempty) :
    d.mkIntegralSet x + d.mkIntegralSet y = d.mkIntegralSet (x + y) := by
  classical
  have h₁ : d.mkIntegralSet x ≠ 0 := mkIntegralSet_ne_zero_iff.mpr hx
  have h₂ : d.mkIntegralSet y ≠ 0 := mkIntegralSet_ne_zero_iff.mpr hy
  change (if h₁' : d.mkIntegralSet x = 0 then d.mkIntegralSet y
    else if h₂' : d.mkIntegralSet y = 0 then d.mkIntegralSet x
    else d.mkIntegralSet (d.integrableIndex (d.mkIntegralSet x) h₁' +
      d.integrableIndex (d.mkIntegralSet y) h₂')) = d.mkIntegralSet (x + y)
  rw [dite_eq_right h₁, dite_eq_right h₂, integrableIndex_mkIntegralSet,
    integrableIndex_mkIntegralSet]

/-- Multiplication of two nonempty `d`-integral sets in `d.IntegralFamily` satisfies
$I_d(x) \odot I_d(y) = I_d(x \cdot y)$. -/
@[simp, grind =]
theorem mkIntegralSet_mul_mkIntegralSet (d : SemiringDerivation S) {x y : S}
    (hx : (d.integralSet x).Nonempty) (hy : (d.integralSet y).Nonempty) :
    d.mkIntegralSet x * d.mkIntegralSet y = d.mkIntegralSet (x * y) := by
  classical
  have h₁ : d.mkIntegralSet x ≠ 0 := mkIntegralSet_ne_zero_iff.mpr hx
  have h₂ : d.mkIntegralSet y ≠ 0 := mkIntegralSet_ne_zero_iff.mpr hy
  change (if h₁' : d.mkIntegralSet x = 0 then 0
    else if h₂' : d.mkIntegralSet y = 0 then 0
    else d.mkIntegralSet (d.integrableIndex (d.mkIntegralSet x) h₁' *
      d.integrableIndex (d.mkIntegralSet y) h₂')) = d.mkIntegralSet (x * y)
  rw [dite_eq_right h₁, dite_eq_right h₂, integrableIndex_mkIntegralSet,
    integrableIndex_mkIntegralSet]

private theorem integralFamily_zero_add (d : SemiringDerivation S) (z : d.IntegralFamily) :
    0 + z = z := by
  classical
  change (if h₁ : (0 : d.IntegralFamily) = 0 then z else _) = z
  exact dite_eq_left rfl

private theorem integralFamily_add_zero (d : SemiringDerivation S) (z : d.IntegralFamily) :
    z + 0 = z := by
  classical
  change (if h₁ : z = 0 then 0 else if h₂ : (0 : d.IntegralFamily) = 0 then z else _) = z
  by_cases h₁ : z = 0
  · rw [dite_eq_left h₁, h₁]
  · rw [dite_eq_right h₁, dite_eq_left rfl]

/-- Unconditional `AddCommMonoid` structure on `d.IntegralFamily` with neutral element `0`
($\emptyset$) and addition $\oplus$. -/
noncomputable instance instAddCommMonoidIntegralFamily (d : SemiringDerivation S) :
    AddCommMonoid d.IntegralFamily where
  zero_add z := by exact integralFamily_zero_add d z
  add_zero z := by exact integralFamily_add_zero d z
  add_comm z₁ z₂ := by
    rcases d.eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
    · rw [integralFamily_zero_add, integralFamily_add_zero]
    · rcases d.eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
      · rw [integralFamily_add_zero, integralFamily_zero_add]
      · rw [d.mkIntegralSet_add_mkIntegralSet ha hb, d.mkIntegralSet_add_mkIntegralSet hb ha,
          add_comm]
  add_assoc z₁ z₂ z₃ := by
    rcases d.eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
    · simp only [integralFamily_zero_add]
    · rcases d.eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
      · simp only [integralFamily_add_zero, integralFamily_zero_add]
      · rcases d.eq_zero_or_exists_mkIntegralSet z₃ with rfl | ⟨c, hc, rfl⟩
        · simp only [integralFamily_add_zero]
        · rw [d.mkIntegralSet_add_mkIntegralSet ha hb,
            d.mkIntegralSet_add_mkIntegralSet (d.integralSet_add_nonempty ha hb) hc,
            add_assoc,
            d.mkIntegralSet_add_mkIntegralSet hb hc,
            d.mkIntegralSet_add_mkIntegralSet ha (d.integralSet_add_nonempty hb hc)]
  nsmul := nsmulRec

/-- Unconditional `MulZeroClass` structure on `d.IntegralFamily` with absorbing element `0`
($\emptyset$) and multiplication $\odot$. -/
noncomputable instance instMulZeroClassIntegralFamily (d : SemiringDerivation S) :
    MulZeroClass d.IntegralFamily where
  zero_mul z := by
    classical
    change (if h₁ : (0 : d.IntegralFamily) = 0 then 0 else _) = 0
    exact dite_eq_left rfl
  mul_zero z := by
    classical
    change (if h₁ : z = 0 then 0 else if h₂ : (0 : d.IntegralFamily) = 0 then 0 else _) = 0
    by_cases h₁ : z = 0
    · exact dite_eq_left h₁
    · rw [dite_eq_right h₁, dite_eq_left rfl]

end Operations

section NonUnitalSemiring

variable {S : Type*} [Semiring S]

/-- When `d.integrableSet` is closed under multiplication, the product of any two elements with
nonempty `d`-integral sets also has a nonempty `d`-integral set. -/
theorem integralSet_mul_nonempty_of_subset (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet) {x y : S}
    (hx : (d.integralSet x).Nonempty) (hy : (d.integralSet y).Nonempty) :
    (d.integralSet (x * y)).Nonempty :=
  mem_integrableSet_iff.mp <|
    hMul (Set.mul_mem_mul (mem_integrableSet_iff.mpr hx) (mem_integrableSet_iff.mpr hy))

/-- Associativity of $\odot$ on `d.IntegralFamily` when $\mathrm{Int}_d(S)$ is closed under
multiplication (`d.integrableSet * d.integrableSet ⊆ d.integrableSet`). -/
theorem integralFamily_mul_assoc (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet)
    (z₁ z₂ z₃ : d.IntegralFamily) :
    z₁ * z₂ * z₃ = z₁ * (z₂ * z₃) := by
  rcases d.eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
  · simp only [zero_mul]
  · rcases d.eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
    · simp only [mul_zero, zero_mul]
    · rcases d.eq_zero_or_exists_mkIntegralSet z₃ with rfl | ⟨c, hc, rfl⟩
      · simp only [mul_zero]
      · rw [d.mkIntegralSet_mul_mkIntegralSet ha hb,
          d.mkIntegralSet_mul_mkIntegralSet (d.integralSet_mul_nonempty_of_subset hMul ha hb) hc,
          mul_assoc,
          d.mkIntegralSet_mul_mkIntegralSet hb hc,
          d.mkIntegralSet_mul_mkIntegralSet ha (d.integralSet_mul_nonempty_of_subset hMul hb hc)]

/-- Left distributivity of $\odot$ over $\oplus$ on `d.IntegralFamily` when $\mathrm{Int}_d(S)$ is
closed under multiplication (`d.integrableSet * d.integrableSet ⊆ d.integrableSet`). -/
theorem integralFamily_left_distrib (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet)
    (z₁ z₂ z₃ : d.IntegralFamily) :
    z₁ * (z₂ + z₃) = z₁ * z₂ + z₁ * z₃ := by
  rcases d.eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
  · simp only [zero_mul, add_zero]
  · rcases d.eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
    · simp only [zero_add, mul_zero]
    · rcases d.eq_zero_or_exists_mkIntegralSet z₃ with rfl | ⟨c, hc, rfl⟩
      · simp only [add_zero, mul_zero]
      · rw [d.mkIntegralSet_add_mkIntegralSet hb hc,
          d.mkIntegralSet_mul_mkIntegralSet ha (d.integralSet_add_nonempty hb hc),
          mul_add,
          d.mkIntegralSet_mul_mkIntegralSet ha hb,
          d.mkIntegralSet_mul_mkIntegralSet ha hc,
          d.mkIntegralSet_add_mkIntegralSet (d.integralSet_mul_nonempty_of_subset hMul ha hb)
            (d.integralSet_mul_nonempty_of_subset hMul ha hc)]

/-- Right distributivity of $\odot$ over $\oplus$ on `d.IntegralFamily` when $\mathrm{Int}_d(S)$ is
closed under multiplication (`d.integrableSet * d.integrableSet ⊆ d.integrableSet`). -/
theorem integralFamily_right_distrib (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet)
    (z₁ z₂ z₃ : d.IntegralFamily) :
    (z₁ + z₂) * z₃ = z₁ * z₃ + z₂ * z₃ := by
  rcases d.eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
  · simp only [zero_add, zero_mul]
  · rcases d.eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
    · simp only [add_zero, zero_mul]
    · rcases d.eq_zero_or_exists_mkIntegralSet z₃ with rfl | ⟨c, hc, rfl⟩
      · simp only [mul_zero, add_zero]
      · rw [d.mkIntegralSet_add_mkIntegralSet ha hb,
          d.mkIntegralSet_mul_mkIntegralSet (d.integralSet_add_nonempty ha hb) hc,
          add_mul,
          d.mkIntegralSet_mul_mkIntegralSet ha hc,
          d.mkIntegralSet_mul_mkIntegralSet hb hc,
          d.mkIntegralSet_add_mkIntegralSet (d.integralSet_mul_nonempty_of_subset hMul ha hc)
            (d.integralSet_mul_nonempty_of_subset hMul hb hc)]

/-- When the set $\mathrm{Int}_d(S)$ of `d`-integrable elements is closed under multiplication
(`d.integrableSet * d.integrableSet ⊆ d.integrableSet`), `(d.IntegralFamily, +, *, 0)` forms a
(not necessarily unital) semiring. -/
@[instance_reducible]
noncomputable def integralFamilyNonUnitalSemiring (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet) :
    NonUnitalSemiring d.IntegralFamily where
  toAddCommMonoid := inferInstance
  mul := (· * ·)
  left_distrib := d.integralFamily_left_distrib hMul
  right_distrib := d.integralFamily_right_distrib hMul
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := d.integralFamily_mul_assoc hMul

/-- Explicit definition of `SemiringDerivation.integralFamilyNonUnitalSemiring`. -/
theorem integralFamilyNonUnitalSemiring_def (d : SemiringDerivation S)
    (hMul : d.integrableSet * d.integrableSet ⊆ d.integrableSet) :
    d.integralFamilyNonUnitalSemiring hMul =
      { toAddCommMonoid := inferInstance
        mul := (· * ·)
        left_distrib := d.integralFamily_left_distrib hMul
        right_distrib := d.integralFamily_right_distrib hMul
        zero_mul := zero_mul
        mul_zero := mul_zero
        mul_assoc := d.integralFamily_mul_assoc hMul } :=
  rfl

/-- If `d x * d y = 0` for all `x, y : S`, then $\mathrm{Int}_d(S)$ is closed under multiplication:
`d.integrableSet * d.integrableSet ⊆ d.integrableSet`. -/
theorem integrableSet_mul_subset_of_map_mul_map_eq_zero (d : SemiringDerivation S)
    (h : ∀ x y : S, d x * d y = 0) :
    d.integrableSet * d.integrableSet ⊆ d.integrableSet := by
  intro z hz
  rcases Set.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨x, rfl⟩ := mem_integrableSet_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := mem_integrableSet_iff_exists.mp hb
  rw [h x y]
  exact d.zero_mem_integrableSet

/-- Induced `NonUnitalSemiring` structure on `d.IntegralFamily` when `d x * d y = 0` for all
`x, y : S`. -/
@[instance_reducible]
noncomputable def integralFamilyNonUnitalSemiringOfMulZero (d : SemiringDerivation S)
    (h : ∀ x y : S, d x * d y = 0) :
    NonUnitalSemiring d.IntegralFamily :=
  d.integralFamilyNonUnitalSemiring (d.integrableSet_mul_subset_of_map_mul_map_eq_zero h)

/-- Explicit definition of `SemiringDerivation.integralFamilyNonUnitalSemiringOfMulZero`. -/
theorem integralFamilyNonUnitalSemiringOfMulZero_def (d : SemiringDerivation S)
    (h : ∀ x y : S, d x * d y = 0) :
    d.integralFamilyNonUnitalSemiringOfMulZero h =
      d.integralFamilyNonUnitalSemiring (d.integrableSet_mul_subset_of_map_mul_map_eq_zero h) :=
  rfl

end NonUnitalSemiring

end SemiringDerivation

end Papers.arxiv_2110_00245
