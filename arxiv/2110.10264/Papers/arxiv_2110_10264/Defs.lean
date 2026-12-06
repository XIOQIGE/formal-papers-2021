module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Xu, Melis Bolat, Elif Kaya, Serkan
   Onar, Bayram Ali Ersoy, Kostaq Hila, "$r$-Hyperideals and Generalizations of $r$-Hyperideals
   in Krasner Hyperrings", arXiv:2110.10264 (v2), https://arxiv.org/abs/2110.10264. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Localization

/-!
# Core Definitions for $r$-Hyperideals in Commutative Krasner Hyperrings

This module defines annihilators, colon hyperideals, regular elements, zero divisors, the
quotient hyperring of regular fractions, $r$-hyperideals, $pr$-hyperideals, $z^0$-hyperideals,
pure and von Neumann regular hyperideals, reduced hyperrings, Property A, annihilator
conditions, minimal prime hyperideals over a hyperideal, and the socle of a Krasner hyperring.

## Main declarations
- `Papers.arxiv_2110_10264.ann`, `Papers.arxiv_2110_10264.annSet`: annihilator hyperideals
  of elements and subsets.
- `Papers.arxiv_2110_10264.colonElem`, `Papers.arxiv_2110_10264.colonSet`: colon
  hyperideals `(N : a)` and `(N : S)`.
- `Papers.arxiv_2110_10264.regularSet`, `Papers.arxiv_2110_10264.regularSubmonoid`,
  `Papers.arxiv_2110_10264.zeroDivisorSet`, `Papers.arxiv_2110_10264.quotientHyperring`:
  regular elements `r(R)`, zero divisors `zd(R)`, and total quotient hyperring `Q(R)`.
- `Papers.arxiv_2110_10264.IsRHyperideal`, `Papers.arxiv_2110_10264.IsPRHyperideal`:
  $r$-hyperideals and $pr$-hyperideals of a commutative Krasner hyperring.
- `Papers.arxiv_2110_10264.IsZZeroHyperideal`, `Papers.arxiv_2110_10264.IsPureHyperideal`,
  `Papers.arxiv_2110_10264.IsVNRegularHyperideal`,
  `Papers.arxiv_2110_10264.IsReducedHyperring`,
  `Papers.arxiv_2110_10264.SatisfiesPropertyA`,
  `Papers.arxiv_2110_10264.SatisfiesAC`, `Papers.arxiv_2110_10264.SatisfiesSAC`,
  `Papers.arxiv_2110_10264.MinPrimeOver`, `Papers.arxiv_2110_10264.socle`:
  structural predicates and invariants from Section 2.

## Source correspondence
- Paper: Peng Xu, Melis Bolat, Elif Kaya, Serkan Onar, Bayram Ali Ersoy, Kostaq Hila,
  "$r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings",
  `arXiv:2110.10264v2`, Section 2 (`main.tex:108-347`).

## Formalization Notes
None in this module; see `README.md#formalization-notes` for discrepancies in Section 2
Example 3 and Sections 3–4.
-/

namespace Papers.arxiv_2110_10264

public section

/-! ### Section 1: Annihilators and Colon Hyperideals -/

section AnnColon
variable {R : Type*} [CommKrasnerHyperring R]

/-- The annihilator hyperideal `ann(a) = {r ∈ R | r * a = 0}` of an element `a : R`. -/
@[expose] def ann (a : R) : Hyperideal R where
  carrier := {r : R | r * a = 0}
  zero_mem' := zero_mul a
  hadd_subset' {x y} hx hy z hz := by
    have hmem : z * a ∈ (· * a) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul, hx, hy, Polygroup.zero_hadd,
      Set.mem_singleton_iff] at hmem
    exact hmem
  neg_mem' {x} hx := by
    change (-x) * a = 0
    rw [NonUnitalKrasnerHyperring.neg_mul, hx, Polygroup.neg_zero]
  mul_left_mem' r {x} hx := by
    change r * x * a = 0
    rw [mul_assoc, hx, mul_zero]
  mul_right_mem' {x} r hx := by
    change x * r * a = 0
    rw [mul_comm x r, mul_assoc, hx, mul_zero]

/-- Membership characterization for `ann a`. -/
@[simp, grind =] theorem mem_ann {x a : R} : x ∈ ann a ↔ x * a = 0 := by rfl

/-- `ann 0 = ⊤`. -/
@[simp] theorem ann_zero : ann (0 : R) = ⊤ := by
  ext x; simp

/-- `ann 1 = ⊥`. -/
@[simp] theorem ann_one : ann (1 : R) = ⊥ := by
  ext x; simp

/-- `ann a = ⊥` holds iff `a` is left-cancellative at `0`. -/
theorem ann_eq_bot_iff {a : R} : ann a = ⊥ ↔ ∀ r : R, r * a = 0 → r = 0 := by
  simp only [SetLike.ext_iff, mem_ann, Hyperideal.mem_bot]
  exact ⟨fun h r hr ↦ (h r).mp hr, fun h r ↦ ⟨h r, fun hr ↦ hr ▸ zero_mul a⟩⟩

/-- If `ann a = ⊥` and `n ≠ 0`, then `ann (a ^ n) = ⊥`. -/
theorem ann_pow_eq_bot {a : R} (ha : ann a = ⊥) {n : ℕ} (hn : n ≠ 0) :
    ann (a ^ n) = ⊥ := by
  rw [ann_eq_bot_iff] at ha ⊢
  intro r
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    intro hr
    rw [pow_succ, ← mul_assoc] at hr
    have hrk : r * a ^ k = 0 := ha _ hr
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hrk
    · exact ih hk hrk

/-- Cancellation of a regular left factor: if `ann a = ⊥` and `a * x = a * y`, then `x = y`. -/
theorem eq_of_mul_eq_of_ann_eq_bot {a x y : R} (ha : ann a = ⊥) (hxy : a * x = a * y) :
    x = y := by
  have h0 : (0 : R) ∈ (a * ·) '' HyperAdd.hadd x (-y) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, NonUnitalKrasnerHyperring.mul_neg, hxy]
    exact Polygroup.zero_mem_hadd_neg (a * y)
  rcases h0 with ⟨z, hz, haz⟩
  dsimp only at haz
  rw [mul_comm] at haz
  have hz0 : z = 0 := (ann_eq_bot_iff.mp ha) z haz
  rw [hz0, Polygroup.zero_mem_hadd_iff, neg_eq_iff_eq_neg, neg_neg] at hz
  exact hz.symm

/-- The annihilator hyperideal `ann(S) = {r ∈ R | ∀ s ∈ S, r * s = 0}` of a subset `S : Set R`. -/
@[expose] def annSet (S : Set R) : Hyperideal R where
  carrier := {r : R | ∀ s ∈ S, r * s = 0}
  zero_mem' s _ := zero_mul s
  hadd_subset' {x y} hx hy z hz s hs := by
    have hmem : z * s ∈ (· * s) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul, hx s hs, hy s hs, Polygroup.zero_hadd,
      Set.mem_singleton_iff] at hmem
    exact hmem
  neg_mem' {x} hx s hs := by
    rw [NonUnitalKrasnerHyperring.neg_mul, hx s hs, Polygroup.neg_zero]
  mul_left_mem' r {x} hx s hs := by
    change r * x * s = 0
    rw [mul_assoc, hx s hs, mul_zero]
  mul_right_mem' {x} r hx s hs := by
    change x * r * s = 0
    rw [mul_comm x r, mul_assoc, hx s hs, mul_zero]

/-- Membership characterization for `annSet S`. -/
@[simp, grind =] theorem mem_annSet {x : R} {S : Set R} :
    x ∈ annSet S ↔ ∀ s ∈ S, x * s = 0 := by rfl

/-- `annSet {a} = ann a`. -/
@[simp] theorem annSet_singleton (a : R) : annSet ({a} : Set R) = ann a := by
  ext x; simp

/-- `annSet` reverses inclusion. -/
theorem annSet_anti {S T : Set R} (h : S ⊆ T) : annSet T ≤ annSet S :=
  fun _ hx s hs ↦ hx s (h hs)

/-- `annSet (span S) = annSet S`. -/
@[simp] theorem annSet_span (S : Set R) : annSet (Hyperideal.span S : Set R) = annSet S := by
  refine le_antisymm (annSet_anti Hyperideal.subset_span) fun r hr x hx ↦ ?_
  have hle : Hyperideal.span S ≤ ann r := Hyperideal.span_le.mpr fun s hs ↦ by
    rw [SetLike.mem_coe, mem_ann, mul_comm]; exact hr s hs
  rw [mul_comm]; exact hle hx

/-- The colon hyperideal `(N : a) = {x ∈ R | x * a ∈ N}` of a hyperideal `N` by `a : R`. -/
@[expose] def colonElem (N : Hyperideal R) (a : R) : Hyperideal R where
  carrier := {x : R | x * a ∈ N}
  zero_mem' := by change 0 * a ∈ N; rw [zero_mul]; exact N.zero_mem
  hadd_subset' {x y} hx hy z hz := by
    change z * a ∈ N
    have hmem : z * a ∈ (· * a) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
    exact N.hadd_subset hx hy hmem
  neg_mem' {x} hx := by
    change (-x) * a ∈ N
    rw [NonUnitalKrasnerHyperring.neg_mul]
    exact N.neg_mem hx
  mul_left_mem' r {x} hx := by
    change r * x * a ∈ N
    rw [mul_assoc]
    exact N.mul_left_mem r hx
  mul_right_mem' {x} r hx := by
    change x * r * a ∈ N
    rw [mul_comm x r, mul_assoc]
    exact N.mul_left_mem r hx

/-- Membership characterization for `colonElem N a`. -/
@[simp, grind =] theorem mem_colonElem {N : Hyperideal R} {x a : R} :
    x ∈ colonElem N a ↔ x * a ∈ N := by rfl

/-- `N ≤ colonElem N a` for any element `a : R`. -/
theorem le_colonElem (N : Hyperideal R) (a : R) : N ≤ colonElem N a :=
  fun _ hx ↦ N.mul_right_mem a hx

/-- The colon hyperideal `(N : S) = {x ∈ R | ∀ s ∈ S, x * s ∈ N}` of `N` by `S : Set R`. -/
@[expose] def colonSet (N : Hyperideal R) (S : Set R) : Hyperideal R where
  carrier := {x : R | ∀ s ∈ S, x * s ∈ N}
  zero_mem' s _ := by rw [zero_mul]; exact N.zero_mem
  hadd_subset' {x y} hx hy z hz s hs := by
    have hmem : z * s ∈ (· * s) '' HyperAdd.hadd x y := ⟨z, hz, rfl⟩
    rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
    exact N.hadd_subset (hx s hs) (hy s hs) hmem
  neg_mem' {x} hx s hs := by
    rw [NonUnitalKrasnerHyperring.neg_mul]
    exact N.neg_mem (hx s hs)
  mul_left_mem' r {x} hx s hs := by
    change r * x * s ∈ N
    rw [mul_assoc]
    exact N.mul_left_mem r (hx s hs)
  mul_right_mem' {x} r hx s hs := by
    change x * r * s ∈ N
    rw [mul_comm x r, mul_assoc]
    exact N.mul_left_mem r (hx s hs)

/-- Membership characterization for `colonSet N S`. -/
@[simp, grind =] theorem mem_colonSet {N : Hyperideal R} {x : R} {S : Set R} :
    x ∈ colonSet N S ↔ ∀ s ∈ S, x * s ∈ N := by rfl

/-- `N ≤ colonSet N S` for any subset `S : Set R`. -/
theorem le_colonSet (N : Hyperideal R) (S : Set R) : N ≤ colonSet N S :=
  fun _ hx s _ ↦ N.mul_right_mem s hx

/-- `colonSet N {a} = colonElem N a`. -/
@[simp] theorem colonSet_singleton (N : Hyperideal R) (a : R) :
    colonSet N ({a} : Set R) = colonElem N a := by
  ext x; simp

/-- `colonSet ⊥ S = annSet S`. -/
@[simp] theorem colonSet_bot (S : Set R) : colonSet (⊥ : Hyperideal R) S = annSet S := by
  ext x; simp

/-- `colonElem ⊥ a = ann a`. -/
@[simp] theorem colonElem_bot (a : R) : colonElem (⊥ : Hyperideal R) a = ann a := by
  ext x; simp

end AnnColon

/-! ### Section 2: Regular Elements, Zero Divisors, and Total Quotient Hyperring -/

section RegularZeroDivExplicit
variable (R : Type*) [CommKrasnerHyperring R]

/-- The set `r(R) = {a ∈ R | ann(a) = ⊥}` of regular elements of `R`. -/
@[expose] def regularSet : Set R :=
  {a : R | ann a = ⊥}

/-- The set `zd(R) = {a ∈ R | ann(a) ≠ ⊥}` of zero divisors of `R`. -/
@[expose] def zeroDivisorSet : Set R :=
  {a : R | ann a ≠ ⊥}

/-- The multiplicative submonoid `r(R)` of regular elements of `R`. -/
@[expose] def regularSubmonoid : Submonoid R where
  carrier := regularSet R
  one_mem' := by simp [regularSet]
  mul_mem' {a b} ha hb := by
    simp only [regularSet, Set.mem_ofPred_eq, ann_eq_bot_iff] at ha hb ⊢
    intro r hr
    rw [← mul_assoc] at hr
    exact ha r (hb (r * a) hr)

/-- The total quotient hyperring `Q(R) = r(R)⁻¹ R` of `R`. -/
abbrev quotientHyperring : Type _ :=
  KrasnerLocalization (regularSubmonoid R)

/-- The canonical Krasner homomorphism `R → Q(R)` into the total quotient hyperring. -/
@[expose] def quotientHyperringHom :
    KrasnerHom R (quotientHyperring R) :=
  KrasnerLocalization.locKrasnerHom (regularSubmonoid R)

/-- Unital version of `quotientHyperringHom R`. -/
@[expose] def quotientHyperringUnitalHom :
    UnitalKrasnerHom R (quotientHyperring R) :=
  KrasnerLocalization.mkHom (regularSubmonoid R)

end RegularZeroDivExplicit

section RegularZeroDiv
variable {R : Type*} [CommKrasnerHyperring R]

/-- Membership characterization for `regularSet R`. -/
@[simp, grind =] theorem mem_regularSet {a : R} : a ∈ regularSet R ↔ ann a = ⊥ := by rfl

/-- Membership characterization for `zeroDivisorSet R`. -/
@[simp, grind =] theorem mem_zeroDivisorSet {a : R} : a ∈ zeroDivisorSet R ↔ ann a ≠ ⊥ := by rfl

/-- Every element is either regular or a zero divisor. -/
theorem regularSet_compl : (regularSet R)ᶜ = zeroDivisorSet R := by
  ext x; simp [regularSet, zeroDivisorSet]

/-- `0` is a zero divisor in any nontrivial commutative Krasner hyperring. -/
theorem zero_mem_zeroDivisorSet [Nontrivial R] : (0 : R) ∈ zeroDivisorSet R := by
  simp only [mem_zeroDivisorSet, ann_zero, ne_eq, SetLike.ext_iff, Hyperideal.mem_top,
    Hyperideal.mem_bot, true_iff, not_forall]
  exact ⟨1, one_ne_zero⟩

/-- `1` is a regular element in any commutative Krasner hyperring. -/
theorem one_mem_regularSet : (1 : R) ∈ regularSet R := by
  simp

/-- Products of regular elements are regular. -/
theorem mul_mem_regularSet {a b : R} (ha : a ∈ regularSet R) (hb : b ∈ regularSet R) :
    a * b ∈ regularSet R :=
  (regularSubmonoid R).mul_mem ha hb

/-- If `a * b` is regular, then `a` is regular. -/
theorem left_mem_regularSet_of_mul {a b : R} (hab : a * b ∈ regularSet R) :
    a ∈ regularSet R := by
  rw [mem_regularSet, ann_eq_bot_iff] at hab ⊢
  intro r hr
  apply hab r
  rw [← mul_assoc, hr, zero_mul]

/-- Membership in `regularSubmonoid R`. -/
@[simp, grind =] theorem mem_regularSubmonoid {a : R} :
    a ∈ regularSubmonoid R ↔ ann a = ⊥ := by rfl

/-- Evaluation of `quotientHyperringHom R`. -/
@[simp] theorem quotientHyperringHom_apply (r : R) :
    quotientHyperringHom R r = KrasnerLocalization.mk (regularSubmonoid R) r 1 := by rfl

end RegularZeroDiv

/-! ### Section 3: `$r$-Hyperideals`, `$pr$-Hyperideals`, and Related Classes -/

section HyperidealPredicates
variable {R : Type*} [CommKrasnerHyperring R]

/-- A proper hyperideal `N` of `R` is an `$r$-hyperideal` if `a * b ∈ N` and `ann(a) = ⊥`
imply `b ∈ N`. -/
@[expose] def IsRHyperideal (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → b ∈ N

/-- Unfolding lemma for `IsRHyperideal`. -/
lemma isRHyperideal_def (N : Hyperideal R) :
    IsRHyperideal N = (N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → b ∈ N) := by rfl

/-- Characterization of `IsRHyperideal`. -/
@[grind =] theorem isRHyperideal_iff {N : Hyperideal R} :
    IsRHyperideal N ↔ N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → b ∈ N := by rfl

/-- An `$r$-hyperideal` is proper. -/
theorem IsRHyperideal.ne_top {N : Hyperideal R} (hN : IsRHyperideal N) : N ≠ ⊤ := hN.1

/-- Elimination rule for `IsRHyperideal`. -/
theorem IsRHyperideal.mem_of_mul_mem {N : Hyperideal R} (hN : IsRHyperideal N)
    {a b : R} (hab : a * b ∈ N) (ha : ann a = ⊥) : b ∈ N := hN.2 a b hab ha

/-- A proper hyperideal `N` of `R` is a `$pr$-hyperideal` if `a * b ∈ N` and `ann(a) = ⊥`
imply `b ∈ √N` (equivalently `∃ n : ℕ, b ^ n ∈ N`). -/
@[expose] def IsPRHyperideal (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → b ∈ N.radical

/-- Unfolding lemma for `IsPRHyperideal`. -/
lemma isPRHyperideal_def (N : Hyperideal R) :
    IsPRHyperideal N = (N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → b ∈ N.radical) := by rfl

/-- Characterization of `IsPRHyperideal` using powers `b ^ n ∈ N`. -/
theorem isPRHyperideal_iff {N : Hyperideal R} :
    IsPRHyperideal N ↔ N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → ann a = ⊥ → ∃ n : ℕ, b ^ n ∈ N := by
  simp [IsPRHyperideal, Hyperideal.mem_radical_iff]

/-- A `$pr$-hyperideal` is proper. -/
theorem IsPRHyperideal.ne_top {N : Hyperideal R} (hN : IsPRHyperideal N) : N ≠ ⊤ := hN.1

/-- Elimination rule for `IsPRHyperideal`. -/
theorem IsPRHyperideal.mem_radical_of_mul_mem {N : Hyperideal R} (hN : IsPRHyperideal N)
    {a b : R} (hab : a * b ∈ N) (ha : ann a = ⊥) : b ∈ N.radical := hN.2 a b hab ha

/-- A proper hyperideal `N` of `R` is a `$z^0$-hyperideal` if `a ∈ N` and `ann(a) = ann(b)`
imply `b ∈ N`. -/
@[expose] def IsZZeroHyperideal (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a ∈ N → ann a = ann b → b ∈ N

/-- Characterization of `IsZZeroHyperideal`. -/
@[grind =] theorem isZZeroHyperideal_iff {N : Hyperideal R} :
    IsZZeroHyperideal N ↔ N ≠ ⊤ ∧ ∀ a b : R, a ∈ N → ann a = ann b → b ∈ N := by rfl

/-- A proper hyperideal `N` of `R` is a `pure hyperideal` if for every `a ∈ N`, there exists
`b ∈ N` such that `a = a * b`. -/
@[expose] def IsPureHyperideal (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a ∈ N, ∃ b ∈ N, a = a * b

/-- Characterization of `IsPureHyperideal`. -/
@[grind =] theorem isPureHyperideal_iff {N : Hyperideal R} :
    IsPureHyperideal N ↔ N ≠ ⊤ ∧ ∀ a ∈ N, ∃ b ∈ N, a = a * b := by rfl

/-- A proper hyperideal `N` of `R` is a `von Neumann regular hyperideal` if for every `a ∈ N`,
there exists `x ∈ R` such that `a = a * x * a`. -/
@[expose] def IsVNRegularHyperideal (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a ∈ N, ∃ x : R, a = a * x * a

/-- Characterization of `IsVNRegularHyperideal`. -/
@[grind =] theorem isVNRegularHyperideal_iff {N : Hyperideal R} :
    IsVNRegularHyperideal N ↔ N ≠ ⊤ ∧ ∀ a ∈ N, ∃ x : R, a = a * x * a := by rfl

/-- A proper hyperideal `M` of `R` is `primary` if `a * b ∈ M` implies `a ∈ M` or `b ∈ √M`. -/
@[expose] def IsPrimaryHyperideal (M : Hyperideal R) : Prop :=
  M ≠ ⊤ ∧ ∀ a b : R, a * b ∈ M → a ∈ M ∨ b ∈ M.radical

/-- Characterization of `IsPrimaryHyperideal`. -/
@[grind =] theorem isPrimaryHyperideal_iff {M : Hyperideal R} :
    IsPrimaryHyperideal M ↔ M ≠ ⊤ ∧ ∀ a b : R, a * b ∈ M → a ∈ M ∨ b ∈ M.radical := by rfl

/-- A Krasner hyperring `R` is `reduced` if it has no nonzero nilpotent elements. -/
@[expose] def IsReducedHyperring (R : Type*) [KrasnerHyperring R] : Prop :=
  ∀ (x : R) (n : ℕ), x ^ n = 0 → x = 0

/-- Characterization of `IsReducedHyperring`. -/
@[grind =] theorem isReducedHyperring_iff (R : Type*) [KrasnerHyperring R] :
    IsReducedHyperring R ↔ ∀ (x : R) (n : ℕ), x ^ n = 0 → x = 0 := by rfl

/-- A hyperideal `I` is `finitely generated` if `I = span S` for some `S : Finset R`. -/
@[expose] def IsFGHyperideal {S : Type*} [NonUnitalKrasnerHyperring S] (I : Hyperideal S) : Prop :=
  ∃ F : Finset S, Hyperideal.span (F : Set S) = I

end HyperidealPredicates

section RingConditions
variable (R : Type*) [CommKrasnerHyperring R]

/-- `Property A`: every finitely generated hyperideal contained in `zd(R)` has nonzero
annihilator. -/
@[expose] def SatisfiesPropertyA : Prop :=
  ∀ I : Hyperideal R, IsFGHyperideal I → (I : Set R) ⊆ zeroDivisorSet R →
    annSet (I : Set R) ≠ ⊥

/-- The `annihilator condition` (a.c.): for every finitely generated hyperideal `I`, there
exists `a ∈ R` with `ann(I) = ann(a)`. -/
@[expose] def SatisfiesAC : Prop :=
  ∀ I : Hyperideal R, IsFGHyperideal I → ∃ a : R, annSet (I : Set R) = ann a

/-- The `strong annihilator condition` (s.a.c.): for every finitely generated hyperideal `I`,
there exists `a ∈ I` with `ann(I) = ann(a)`. -/
@[expose] def SatisfiesSAC : Prop :=
  ∀ I : Hyperideal R, IsFGHyperideal I → ∃ a ∈ I, annSet (I : Set R) = ann a

end RingConditions

section MinPrimeSocle

/-- The set `Min(N)` of minimal prime hyperideals containing `N`. -/
@[expose] def MinPrimeOver {S : Type*} [NonUnitalKrasnerHyperring S] (N : Hyperideal S) :
    Set (Hyperideal S) :=
  {I : Hyperideal S | Minimal (fun P : Hyperideal S ↦ P.IsPrime ∧ N ≤ P) I}

/-- Membership in `MinPrimeOver N`. -/
theorem mem_minPrimeOver_iff {S : Type*} [NonUnitalKrasnerHyperring S]
    {N I : Hyperideal S} :
    I ∈ MinPrimeOver N ↔
      (I.IsPrime ∧ N ≤ I) ∧ ∀ ⦃P : Hyperideal S⦄, P.IsPrime → N ≤ P → P ≤ I → I ≤ P := by
  simp [MinPrimeOver, Minimal]

/-- The `socle` `soc(R)` of `R`, defined as the sum of all minimal nonzero hyperideals. -/
@[expose] def socle (S : Type*) [NonUnitalKrasnerHyperring S] : Hyperideal S :=
  sSup {I : Hyperideal S | IsAtom I}

end MinPrimeSocle

/-! ### Section 4: Discrete Ring Bridge -/

section DiscreteBridge
variable {A : Type*} [CommRing A]

/-- Annihilator membership in `DiscreteHyper A` reduces to ring multiplication. -/
theorem discrete_mem_ann (x a : A) :
    (⟨x⟩ : DiscreteHyper A) ∈ ann (⟨a⟩ : DiscreteHyper A) ↔ x * a = 0 := by
  simp [DiscreteHyper.ext_iff]

/-- Regularity in `DiscreteHyper A` reduces to non-zero-divisor condition in `A`. -/
theorem discrete_ann_eq_bot_iff (a : A) :
    ann (⟨a⟩ : DiscreteHyper A) = ⊥ ↔ ∀ r : A, r * a = 0 → r = 0 := by
  rw [ann_eq_bot_iff]
  exact ⟨fun h r hr ↦ DiscreteHyper.mk.inj (h ⟨r⟩ (DiscreteHyper.ext hr)),
    fun h ⟨r⟩ hr ↦ DiscreteHyper.ext (h r (DiscreteHyper.mk.inj hr))⟩

/-- `hyperidealOrderIso I` is an `$r$-hyperideal` of `DiscreteHyper A` iff `1 ∉ I` and
`a * b ∈ I` with `ann(a) = 0` implies `b ∈ I`. -/
theorem discrete_isRHyperideal_iff (I : Ideal A) :
    IsRHyperideal (DiscreteHyper.hyperidealOrderIso I) ↔
      (1 : A) ∉ I ∧ ∀ a b : A, a * b ∈ I → (∀ r : A, r * a = 0 → r = 0) → b ∈ I := by
  simp only [isRHyperideal_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun h1 ↦ hne (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
      (DiscreteHyper.mem_hyperidealOrderIso I x).mpr
        (mul_one x.val ▸ Ideal.mul_mem_left I x.val h1)⟩),
      fun a b hab ha ↦ ?_⟩
    exact h ⟨a⟩ ⟨b⟩ hab ((discrete_ann_eq_bot_iff a).mpr ha)
  · rintro ⟨hne, h⟩
    refine ⟨fun htop ↦ hne (SetLike.ext_iff.mp htop (1 : DiscreteHyper A) |>.mpr trivial), ?_⟩
    rintro ⟨a⟩ ⟨b⟩ hab ha
    exact h a b hab ((discrete_ann_eq_bot_iff a).mp ha)

end DiscreteBridge

end

end Papers.arxiv_2110_10264
