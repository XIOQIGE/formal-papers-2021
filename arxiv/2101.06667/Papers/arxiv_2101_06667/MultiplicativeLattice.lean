module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Vinayak Joshi,
   "$\mathfrak{X}$-elements in multiplicative lattices -- A generalization of $J$-ideals,
   $n$-ideals and $r$-ideals in rings", arXiv:2101.06667, https://arxiv.org/abs/2101.06667.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Multiplicative Lattices, $c$-Lattices, and Ideal Lattice Instantiation

This module formalizes Section 1 (`Definition 1.1`, ``) of Sachin Sarode and Vinayak
Joshi, *$\mathfrak{X}$-elements in multiplicative lattices — A generalization of $J$-ideals,
$n$-ideals and $r$-ideals in rings* (`arXiv:2101.06667`):

* Lattice semi-ideals, ideals, proper ideals, prime and minimal prime lattice ideals, and principal
  lattice ideals `(a] = Set.Iic a`.
* Ward–Dilworth multiplicative lattices (`IsMultiplicativeLattice`), residuation `(a : b)`
  (`latticeColon`), annihilators (`latticeAnnihilator`), compact elements (`compactElements`),
  $1$-compactness (`IsOneCompact`), compact multiplicative lattices (`IsCompactLattice`), and
  $c$-lattices (`IsCLattice`).
* Prime elements (`IsPrimeElement`), minimal prime elements (`IsMinimalPrimeElement`,
  `IsMinimalPrimeOver`), radicals (`latticeRadical`), radical elements (`IsRadicalElement`),
  domain $c$-lattices (`IsDomainLattice`), primary elements (`IsPrimaryElement`), maximal elements
  (`IsMaximalElement`), the Jacobson radical (`jacobsonRadical`), and local $c$-lattices
  (`IsLocalLattice`).
* Multiplicatively closed subsets of `L_*` (`IsMultiplicativelyClosed`), $M$-closed subsets of `L`
  (`IsMClosed`), nilpotent elements (`IsNilpotentElement`), reduced multiplicative lattices
  (`IsReducedLattice`), and zero-divisors (`zeroDivisors`).
* Canonical scoped `IsCLattice (Ideal R)` instance for any commutative semiring `R`, together with
  the dictionary identifying compact elements with finitely generated ideals, prime/maximal elements
  with prime/maximal ideals, lattice residuation with `Submodule.colon`, `latticeRadical` with
  `Ideal.radical`, and `jacobsonRadical (Ideal R)` with `Ring.jacobson R`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06667

section LatticeIdeals

variable {L : Type*}

/-- `Definition 1.1` (``): A nonempty subset `I` of a lattice `L` is a *semi-ideal* if
`x ≤ a` and `a ∈ I` imply `x ∈ I`. -/
def IsSemiIdeal [Preorder L] (I : Set L) : Prop :=
  I.Nonempty ∧ IsLowerSet I

/-- `Definition 1.1` (``): A semi-ideal `I` of a lattice `L` is an *ideal* if
`a ⊔ b ∈ I` whenever `a ∈ I` and `b ∈ I`. -/
def IsLatticeIdeal [SemilatticeSup L] (I : Set L) : Prop :=
  IsSemiIdeal I ∧ ∀ ⦃a b : L⦄, a ∈ I → b ∈ I → a ⊔ b ∈ I

/-- `Definition 1.1` (``): A subset `I` of `L` is *proper* if `I ≠ Set.univ`. -/
def IsProperSubset (I : Set L) : Prop :=
  I ≠ Set.univ

/-- `Definition 1.1` (``): A proper semi-ideal `I` of a lattice `L` is *prime* if
`a ⊓ b ∈ I` implies `a ∈ I` or `b ∈ I`. -/
def IsPrimeSemiIdeal [Lattice L] (I : Set L) : Prop :=
  IsSemiIdeal I ∧ IsProperSubset I ∧ ∀ ⦃a b : L⦄, a ⊓ b ∈ I → a ∈ I ∨ b ∈ I

/-- `Definition 1.1` (``): A proper lattice ideal `I` of `L` is *prime* if
`a ⊓ b ∈ I` implies `a ∈ I` or `b ∈ I`. -/
def IsPrimeLatticeIdeal [Lattice L] (I : Set L) : Prop :=
  IsLatticeIdeal I ∧ IsProperSubset I ∧ ∀ ⦃a b : L⦄, a ⊓ b ∈ I → a ∈ I ∨ b ∈ I

/-- `Definition 1.1` (``): Minimal prime semi-ideal of a lattice `L`. -/
def IsMinimalPrimeSemiIdeal [Lattice L] (I : Set L) : Prop :=
  Minimal IsPrimeSemiIdeal I

/-- `Definition 1.1` (``): Minimal prime lattice ideal of a lattice `L`. -/
def IsMinimalPrimeLatticeIdeal [Lattice L] (I : Set L) : Prop :=
  Minimal IsPrimeLatticeIdeal I

/-- `Definition 1.1` (``): The principal lattice ideal `(a] = {x ∈ L | x ≤ a}` generated
by `a ∈ L`. -/
def principalLatticeIdeal [Preorder L] (a : L) : Set L :=
  Set.Iic a

@[simp]
theorem mem_principalLatticeIdeal [Preorder L] {a x : L} :
    x ∈ principalLatticeIdeal a ↔ x ≤ a :=
  Iff.rfl

theorem isLatticeIdeal_principalLatticeIdeal [SemilatticeSup L] (a : L) :
    IsLatticeIdeal (principalLatticeIdeal a) :=
  ⟨⟨⟨a, le_rfl⟩, IsLowerSet.Iic a⟩, fun _ _ hx hy => sup_le hx hy⟩

end LatticeIdeals

/-- `Definition 1.1` (``): A complete lattice `L` equipped with a commutative monoid
multiplication `· * ·` is a Ward–Dilworth *multiplicative lattice* if `1` coincides with the top
element `⊤` (`a * ⊤ = a`) and multiplication distributes over arbitrary joins `sSup`. -/
class IsMultiplicativeLattice (L : Type*) [CompleteLattice L] [CommMonoid L] : Prop where
  /-- Multiplication distributes over arbitrary suprema `sSup`. -/
  mul_sSup_distrib : ∀ (a : L) (s : Set L), a * sSup s = ⨆ b ∈ s, a * b
  /-- The multiplicative identity `1` is the greatest element `⊤` of `L`. -/
  one_eq_top : (1 : L) = ⊤

section MultiplicativeLatticeBasic

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsMultiplicativeLattice L]

theorem top_eq_one : (⊤ : L) = 1 :=
  IsMultiplicativeLattice.one_eq_top.symm

@[simp]
theorem mul_top (a : L) : a * ⊤ = a := by
  rw [← IsMultiplicativeLattice.one_eq_top, mul_one]

@[simp]
theorem top_mul (a : L) : ⊤ * a = a := by
  rw [← IsMultiplicativeLattice.one_eq_top, one_mul]

theorem sSup_mul_distrib (s : Set L) (a : L) : sSup s * a = ⨆ b ∈ s, b * a := by
  rw [mul_comm, IsMultiplicativeLattice.mul_sSup_distrib]
  simp_rw [mul_comm]

theorem mul_iSup_distrib {ι : Sort*} (a : L) (f : ι → L) :
    a * (⨆ i, f i) = ⨆ i, a * f i := by
  rw [iSup, IsMultiplicativeLattice.mul_sSup_distrib, iSup_range]

theorem iSup_mul_distrib {ι : Sort*} (f : ι → L) (a : L) :
    (⨆ i, f i) * a = ⨆ i, f i * a := by
  rw [mul_comm, mul_iSup_distrib]
  simp_rw [mul_comm]

theorem mul_sup_distrib (a b c : L) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [← sSup_pair, IsMultiplicativeLattice.mul_sSup_distrib, iSup_pair]

theorem sup_mul_distrib (a b c : L) : (a ⊔ b) * c = a * c ⊔ b * c := by
  rw [mul_comm, mul_sup_distrib, mul_comm a c, mul_comm b c]

@[simp]
theorem mul_bot (a : L) : a * ⊥ = ⊥ := by
  simpa using IsMultiplicativeLattice.mul_sSup_distrib a ∅

@[simp]
theorem bot_mul (a : L) : ⊥ * a = ⊥ := by
  rw [mul_comm, mul_bot]

/-- `Definition 1.1` (``): In any multiplicative lattice, `a * b ≤ a`. -/
theorem mul_le_left (a b : L) : a * b ≤ a := by
  have h : a * b ⊔ a = a := by
    calc
      a * b ⊔ a = a * b ⊔ a * ⊤ := by rw [mul_top]
      _ = a * (b ⊔ ⊤) := (mul_sup_distrib a b ⊤).symm
      _ = a * ⊤ := by rw [sup_top_eq]
      _ = a := mul_top a
  exact le_sup_left.trans_eq h

/-- `Definition 1.1` (``): In any multiplicative lattice, `a * b ≤ b`. -/
theorem mul_le_right (a b : L) : a * b ≤ b := by
  rw [mul_comm]
  exact mul_le_left b a

/-- `Definition 1.1` (``): In any multiplicative lattice, `a * b ≤ a ⊓ b`. -/
theorem mul_le_inf (a b : L) : a * b ≤ a ⊓ b :=
  le_inf (mul_le_left a b) (mul_le_right a b)

/-- `Definition 1.1` (``): Monotonicity of multiplication on the left. -/
theorem mul_le_mul_of_le_left {a b : L} (h : a ≤ b) (c : L) : a * c ≤ b * c := by
  have hsup : a * c ⊔ b * c = b * c := by
    rw [← sup_mul_distrib, sup_eq_right.mpr h]
  exact le_sup_left.trans_eq hsup

/-- `Definition 1.1` (``): Monotonicity of multiplication on the right. -/
theorem mul_le_mul_left (a : L) {b c : L} (h : b ≤ c) : a * b ≤ a * c := by
  rw [mul_comm a b, mul_comm a c]
  exact mul_le_mul_of_le_left h a

/-- `Definition 1.1` (``): Joint monotonicity of multiplication in a multiplicative
lattice. -/
theorem mul_mono {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_of_le_left hab c).trans (mul_le_mul_left b hcd)

theorem pow_mono {a b : L} (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact mul_mono (pow_mono hab n) hab

theorem pow_le_self {a : L} : ∀ {n : ℕ}, 0 < n → a ^ n ≤ a
  | 0, h => (Nat.lt_irrefl 0 h).elim
  | 1, _ => by rw [pow_one]
  | n + 2, _ => by
      rw [pow_succ]
      exact (mul_le_left (a ^ (n + 1)) a).trans (pow_le_self (Nat.succ_pos n))

@[simp]
theorem bot_pow_eq {n : ℕ} (hn : 0 < n) : (⊥ : L) ^ n = ⊥ :=
  le_bot_iff.mp (pow_le_self hn)

/-- Key binomial-free power bound `(u ⊔ v) ^ (m + n) ≤ u ^ m ⊔ v ^ n` in any multiplicative
lattice. -/
theorem sup_pow_le : ∀ (m n : ℕ) (u v : L), (u ⊔ v) ^ (m + n) ≤ u ^ m ⊔ v ^ n
  | 0, n, u, v => by
      rw [pow_zero (a := u), IsMultiplicativeLattice.one_eq_top (L := L), top_sup_eq]
      exact le_top
  | m + 1, 0, u, v => by
      rw [pow_zero (a := v), IsMultiplicativeLattice.one_eq_top (L := L), sup_top_eq]
      exact le_top
  | m + 1, n + 1, u, v => by
      have hexp : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [hexp, pow_succ', sup_mul_distrib]
      have h1 : u * (u ⊔ v) ^ (m + (n + 1)) ≤ u ^ (m + 1) ⊔ v ^ (n + 1) := by
        calc
          u * (u ⊔ v) ^ (m + (n + 1)) ≤ u * (u ^ m ⊔ v ^ (n + 1)) :=
            mul_le_mul_left u (sup_pow_le m (n + 1) u v)
          _ = u * u ^ m ⊔ u * v ^ (n + 1) := mul_sup_distrib u (u ^ m) (v ^ (n + 1))
          _ ≤ u ^ (m + 1) ⊔ v ^ (n + 1) := by
            rw [← pow_succ']
            exact sup_le_sup_left (mul_le_right u (v ^ (n + 1))) _
      have h2 : v * (u ⊔ v) ^ ((m + 1) + n) ≤ u ^ (m + 1) ⊔ v ^ (n + 1) := by
        calc
          v * (u ⊔ v) ^ ((m + 1) + n) ≤ v * (u ^ (m + 1) ⊔ v ^ n) :=
            mul_le_mul_left v (sup_pow_le (m + 1) n u v)
          _ = v * u ^ (m + 1) ⊔ v * v ^ n := mul_sup_distrib v (u ^ (m + 1)) (v ^ n)
          _ ≤ u ^ (m + 1) ⊔ v ^ (n + 1) := by
            rw [← pow_succ']
            exact sup_le_sup_right (mul_le_right v (u ^ (m + 1))) _
      have heq1 : m + n + 1 = m + (n + 1) := by omega
      have heq2 : m + n + 1 = m + 1 + n := by omega
      refine sup_le ?_ ?_
      · rw [heq1]
        exact h1
      · rw [heq2]
        exact h2

theorem exists_finsetSup_pow_le {ι : Type*} (s : Finset ι) (f : ι → L) (a : L)
    (h : ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ f i ^ n ≤ a) :
    ∃ m : ℕ, 0 < m ∧ (s.sup f) ^ m ≤ a := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, Nat.one_pos, ?_⟩
    simp
  | insert i s _ ih =>
    obtain ⟨n₁, hn₁, hle₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨n₂, hn₂, hle₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨n₁ + n₂, by omega, ?_⟩
    rw [Finset.sup_insert]
    exact (sup_pow_le n₁ n₂ (f i) (s.sup f)).trans (sup_le hle₁ hle₂)

/-- `Definition 1.1` (``): The set `L_*` of all compact elements of `L`. -/
def compactElements (M : Type*) [Preorder M] : Set M :=
  { c : M | IsCompactElement c }

@[simp]
theorem mem_compactElements {α : Type*} [Preorder α] {c : α} :
    c ∈ compactElements α ↔ IsCompactElement c :=
  Iff.rfl

/-- `Definition 1.1` (``): A multiplicative lattice `L` is *$1$-compact* if the top
element `⊤` (`1`) is compact. -/
def IsOneCompact (M : Type*) [CompleteLattice M] : Prop :=
  IsCompactElement (⊤ : M)

/-- `Definition 1.1` (``): A multiplicative lattice `L` is *compact* if every element of
`L` is compact (`L = L_*`). -/
class IsCompactLattice (M : Type*) [CompleteLattice M] [CommMonoid M] : Prop extends
    IsMultiplicativeLattice M where
  /-- Every element of `L` is compact. -/
  isCompactElement_all : ∀ x : M, IsCompactElement x

/-- `Definition 1.1` (``): A *$c$-lattice* is a $1$-compact, compactly generated
multiplicative lattice in which the product of two compact elements is compact. -/
class IsCLattice (M : Type*) [CompleteLattice M] [CommMonoid M] : Prop extends
    IsMultiplicativeLattice M, IsCompactlyGenerated M where
  /-- `1` (`⊤`) is compact in `L`. -/
  isCompactElement_top : IsCompactElement (⊤ : M)
  /-- The product of two compact elements is compact. -/
  isCompactElement_mul : ∀ ⦃a b : M⦄,
    IsCompactElement a → IsCompactElement b → IsCompactElement (a * b)

/-- `Definition 1.1` (``): Every compact multiplicative lattice is a $c$-lattice with
`L_* = Set.univ`. -/
theorem IsCompactLattice.toIsCLattice {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCompactLattice K] : IsCLattice K where
  exists_isLUB a :=
    ⟨{a}, fun _ hx => hx ▸ IsCompactLattice.isCompactElement_all a, isLUB_singleton⟩
  isCompactElement_top := IsCompactLattice.isCompactElement_all ⊤
  isCompactElement_mul _ _ _ _ := IsCompactLattice.isCompactElement_all _

theorem compactElements_eq_univ_of_isCompactLattice {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCompactLattice K] : compactElements K = Set.univ :=
  Set.eq_univ_of_forall IsCompactLattice.isCompactElement_all

/-- `Definition 1.1` (``): In a compactly generated complete lattice, `a ≰ b` iff there
exists a nonzero compact element `c ∈ L_*` with `c ≤ a` and `c ≰ b`. -/
theorem exists_nonzero_compact_le_not_le {α : Type*} [CompleteLattice α] [IsCompactlyGenerated α]
    {a b : α} (hab : ¬ a ≤ b) :
    ∃ c ∈ compactElements α, c ≠ ⊥ ∧ c ≤ a ∧ ¬ c ≤ b := by
  by_contra! h
  apply hab
  rw [le_iff_forall_isCompactElement]
  intro c hc hca
  by_cases hcbot : c = ⊥
  · subst hcbot
    exact bot_le
  · exact h c hc hcbot hca

theorem IsCLattice.isCompactElement_pow {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCLattice K] {c : K} (hc : IsCompactElement c) :
    ∀ n : ℕ, IsCompactElement (c ^ n)
  | 0 => by
      rw [pow_zero, IsMultiplicativeLattice.one_eq_top]
      exact IsCLattice.isCompactElement_top
  | n + 1 => by
      rw [pow_succ]
      exact IsCLattice.isCompactElement_mul (IsCLattice.isCompactElement_pow hc n) hc

/-- `Definition 1.1` (``): Residual `(a : b) = sSup {x | x * b ≤ a}`. -/
def latticeColon (a b : L) : L :=
  sSup { x : L | x * b ≤ a }

/-- `Definition 1.1` (``): Galois adjunction `x * b ≤ a ↔ x ≤ (a : b)`. -/
@[simp]
theorem le_latticeColon_iff {x a b : L} : x ≤ latticeColon a b ↔ x * b ≤ a := by
  constructor
  · intro hx
    calc
      x * b ≤ latticeColon a b * b := mul_le_mul_of_le_left hx b
      _ = ⨆ y ∈ { z : L | z * b ≤ a }, y * b := sSup_mul_distrib _ b
      _ ≤ a := iSup₂_le fun _ hy => hy
  · exact fun h => le_sSup h

theorem mul_le_iff_right_le_latticeColon {a b i : L} : a * b ≤ i ↔ b ≤ latticeColon i a := by
  rw [le_latticeColon_iff, mul_comm]

/-- `Definition 1.1` (``): `a ≤ (a : b)` for all `a, b ∈ L`. -/
theorem self_le_latticeColon (a b : L) : a ≤ latticeColon a b :=
  le_latticeColon_iff.mpr (mul_le_left a b)

/-- `Definition 1.1` (``): `(a : b) * b ≤ a` for all `a, b ∈ L`. -/
theorem latticeColon_mul_le (a b : L) : latticeColon a b * b ≤ a :=
  le_latticeColon_iff.mp le_rfl

@[simp]
theorem latticeColon_eq_top_iff {a b : L} : latticeColon a b = ⊤ ↔ b ≤ a := by
  rw [← top_le_iff, le_latticeColon_iff, top_mul]

/-- `Definition 1.1` (``): Annihilator `ann_L(a) = sSup {x ∈ L | a * x = ⊥}`. -/
def latticeAnnihilator (a : L) : L :=
  sSup { x : L | a * x = ⊥ }

omit [IsMultiplicativeLattice L] in
theorem latticeAnnihilator_eq_latticeColon_bot (a : L) :
    latticeAnnihilator a = latticeColon ⊥ a := by
  unfold latticeAnnihilator latticeColon
  congr 1
  ext x
  simp [mul_comm, le_bot_iff]

@[simp]
theorem le_latticeAnnihilator_iff {x a : L} :
    x ≤ latticeAnnihilator a ↔ a * x = ⊥ := by
  rw [latticeAnnihilator_eq_latticeColon_bot, le_latticeColon_iff, mul_comm, le_bot_iff]

/-- `Definition 1.1` (``): An element `p ≠ ⊤` of a multiplicative lattice `L` is *prime*
if `a * b ≤ p` implies `a ≤ p` or `b ≤ p`. -/
def IsPrimeElement (p : L) : Prop :=
  p ≠ ⊤ ∧ ∀ ⦃a b : L⦄, a * b ≤ p → a ≤ p ∨ b ≤ p

omit [IsMultiplicativeLattice L] in
theorem IsPrimeElement.ne_top {p : L} (hp : IsPrimeElement p) : p ≠ ⊤ :=
  hp.1

omit [IsMultiplicativeLattice L] in
theorem IsPrimeElement.mul_le {p a b : L} (hp : IsPrimeElement p) (h : a * b ≤ p) :
    a ≤ p ∨ b ≤ p :=
  hp.2 h

theorem IsPrimeElement.pow_le_iff {p a : L} (hp : IsPrimeElement p) :
    ∀ {n : ℕ}, 0 < n → (a ^ n ≤ p ↔ a ≤ p)
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => by rw [pow_one]
  | n + 2, _ => by
      refine ⟨fun h => ?_, fun h => (pow_le_self (by omega)).trans h⟩
      rw [pow_succ] at h
      rcases hp.mul_le h with h1 | h2
      · exact (hp.pow_le_iff (Nat.succ_pos n)).mp h1
      · exact h2

/-- `Definition 1.1` (``): Compact-element characterization of prime elements in a
$c$-lattice. -/
theorem isPrimeElement_iff_compact {K : Type*} [CompleteLattice K] [CommMonoid K] [IsCLattice K]
    {p : K} :
    IsPrimeElement p ↔
      p ≠ ⊤ ∧ ∀ ⦃a b : K⦄, IsCompactElement a → IsCompactElement b →
        a * b ≤ p → a ≤ p ∨ b ≤ p := by
  refine ⟨fun hp => ⟨hp.1, fun a b _ _ hab => hp.2 hab⟩, fun ⟨hp, hcomp⟩ => ⟨hp, ?_⟩⟩
  intro a b hab
  by_contra! hnot
  obtain ⟨x, hx, -, hxa, hxp⟩ := exists_nonzero_compact_le_not_le hnot.1
  obtain ⟨y, hy, -, hyb, hyp⟩ := exists_nonzero_compact_le_not_le hnot.2
  rcases hcomp hx hy ((mul_mono hxa hyb).trans hab) with hxp' | hyp'
  · exact hxp hxp'
  · exact hyp hyp'

omit [IsMultiplicativeLattice L] in
/-- The infimum of any nonempty chain of prime elements in a multiplicative lattice is prime. -/
theorem isPrimeElement_sInf_of_isChain {C : Set L} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (hp : ∀ p ∈ C, IsPrimeElement p) : IsPrimeElement (sInf C) := by
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨fun htop => (hp p₀ hp₀).ne_top (top_le_iff.mp (htop ▸ sInf_le hp₀)), ?_⟩
  intro a b hab
  by_contra! hnot
  have ha : ∃ p₁ ∈ C, ¬ a ≤ p₁ := by
    by_contra! ha'
    exact hnot.1 (le_sInf ha')
  have hb : ∃ p₂ ∈ C, ¬ b ≤ p₂ := by
    by_contra! hb'
    exact hnot.2 (le_sInf hb')
  obtain ⟨p₁, hp₁C, hap₁⟩ := ha
  obtain ⟨p₂, hp₂C, hbp₂⟩ := hb
  rcases hC.total hp₁C hp₂C with hp₁₂ | hp₂₁
  · have hbp₁ : ¬ b ≤ p₁ := fun hb₀ => hbp₂ (hb₀.trans hp₁₂)
    rcases (hp p₁ hp₁C).mul_le (hab.trans (sInf_le hp₁C)) with h | h
    · exact hap₁ h
    · exact hbp₁ h
  · have hap₂ : ¬ a ≤ p₂ := fun ha₀ => hap₁ (ha₀.trans hp₂₁)
    rcases (hp p₂ hp₂C).mul_le (hab.trans (sInf_le hp₂C)) with h | h
    · exact hap₂ h
    · exact hbp₂ h

/-- `Definition 1.1` (``): The set of all prime elements of `L`. -/
def primeElements (M : Type*) [CompleteLattice M] [CommMonoid M] : Set M :=
  { p : M | IsPrimeElement p }

@[simp]
theorem mem_primeElements_iff {M : Type*} [CompleteLattice M] [CommMonoid M] {p : M} :
    p ∈ primeElements M ↔ IsPrimeElement p :=
  Iff.rfl

/-- `Definition 1.1` (``): An element `p` is a *minimal prime element* of `L` if it is
minimal among prime elements of `L`. -/
def IsMinimalPrimeElement (p : L) : Prop :=
  Minimal IsPrimeElement p

/-- `Definition 1.1` (``): Set `Min(L)` of all minimal prime elements of `L`. -/
def minimalPrimeElements (M : Type*) [CompleteLattice M] [CommMonoid M] : Set M :=
  { p : M | IsMinimalPrimeElement p }

@[simp]
theorem mem_minimalPrimeElements_iff {M : Type*} [CompleteLattice M] [CommMonoid M] {p : M} :
    p ∈ minimalPrimeElements M ↔ IsMinimalPrimeElement p :=
  Iff.rfl

/-- Minimal prime element over `a ∈ L` (`Lemma 2.18`, ``). -/
def IsMinimalPrimeOver (a p : L) : Prop :=
  Minimal (fun q : L => IsPrimeElement q ∧ a ≤ q) p

omit [IsMultiplicativeLattice L] in
/-- Every prime element over `a` contains a minimal prime element over `a` (by downward Zorn's
lemma). -/
theorem exists_isMinimalPrimeOver_le {a p : L} (hp : IsPrimeElement p) (hap : a ≤ p) :
    ∃ q : L, IsMinimalPrimeOver a q ∧ q ≤ p := by
  have hz :=
    zorn_ge_nonempty₀ { q : L | IsPrimeElement q ∧ a ≤ q }
      (fun C hCS hC y hy =>
        ⟨sInf C,
          ⟨isPrimeElement_sInf_of_isChain hC.symm ⟨y, hy⟩ (fun z hz => (hCS hz).1),
            le_sInf fun z hz => (hCS hz).2⟩,
          fun z hz => sInf_le hz⟩)
      p ⟨hp, hap⟩
  obtain ⟨q, hqp, hmin⟩ := hz
  exact ⟨q, hmin, hqp⟩

omit [IsMultiplicativeLattice L] in
/-- Every prime element of `L` contains a minimal prime element of `L`. -/
theorem exists_isMinimalPrimeElement_le {p : L} (hp : IsPrimeElement p) :
    ∃ q : L, IsMinimalPrimeElement q ∧ q ≤ p := by
  obtain ⟨q, hmin, hqp⟩ := exists_isMinimalPrimeOver_le (a := ⊥) hp bot_le
  refine ⟨q, ⟨hmin.prop.1, fun r hr hrq => hmin.le_of_le ⟨hr, bot_le⟩ hrq⟩, hqp⟩

/-- `Definition 1.1` (``): The *radical* `√a` of `a ∈ L`:
`√a = sSup { x ∈ L_* | ∃ n ∈ ℕ, x ^ n ≤ a }`. -/
def latticeRadical (a : L) : L :=
  sSup { x : L | IsCompactElement x ∧ ∃ n : ℕ, x ^ n ≤ a }

theorem exists_pow_le_iff_exists_pos_pow_le {x a : L} :
    (∃ n : ℕ, x ^ n ≤ a) ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ≤ a := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero, IsMultiplicativeLattice.one_eq_top, top_le_iff] at hn
    subst hn
    exact ⟨1, Nat.one_pos, le_top⟩
  · exact ⟨n, hpos, hn⟩

/-- `Definition 1.1` (``): For any compact element `c ∈ L_*`, `c ≤ √a` iff `c ^ m ≤ a`
for some `m ∈ ℕ` (equivalently `m > 0`). -/
theorem isCompactElement_le_latticeRadical_iff {c a : L} (hc : IsCompactElement c) :
    c ≤ latticeRadical a ↔ ∃ m : ℕ, 0 < m ∧ c ^ m ≤ a := by
  constructor
  · intro hle
    classical
    rw [latticeRadical, isCompactElement_iff_exists_le_sSup_of_le_sSup] at *
    obtain ⟨t, ht, hct⟩ := hc _ hle
    have hpow : ∀ x ∈ t, ∃ n : ℕ, 0 < n ∧ x ^ n ≤ a := fun x hx =>
      exists_pow_le_iff_exists_pos_pow_le.mp (ht hx).2
    obtain ⟨m, hm, hsupm⟩ := exists_finsetSup_pow_le t id a hpow
    exact ⟨m, hm, (pow_mono hct m).trans hsupm⟩
  · rintro ⟨m, _, hcm⟩
    exact le_sSup ⟨hc, m, hcm⟩

omit [IsMultiplicativeLattice L] in
theorem le_latticeRadical [IsCompactlyGenerated L] (a : L) : a ≤ latticeRadical a := by
  rw [le_iff_forall_isCompactElement]
  intro c hc hca
  exact le_sSup ⟨hc, 1, by simpa using hca⟩

omit [IsMultiplicativeLattice L] in
theorem latticeRadical_mono {a b : L} (hab : a ≤ b) : latticeRadical a ≤ latticeRadical b :=
  sSup_le_sSup fun _ ⟨hx, n, hxn⟩ => ⟨hx, n, hxn.trans hab⟩

omit [IsMultiplicativeLattice L] in
@[simp]
theorem latticeRadical_top [IsCompactlyGenerated L] : latticeRadical (⊤ : L) = ⊤ :=
  top_le_iff.mp (le_latticeRadical ⊤)

@[simp]
theorem latticeRadical_idem {K : Type*} [CompleteLattice K] [CommMonoid K] [IsCLattice K]
    (a : K) : latticeRadical (latticeRadical a) = latticeRadical a := by
  refine le_antisymm ?_ (le_latticeRadical _)
  refine sSup_le ?_
  rintro x ⟨hx, n, hxn⟩
  have hpow : IsCompactElement (x ^ n) := IsCLattice.isCompactElement_pow hx n
  obtain ⟨m, _, hmn⟩ := (isCompactElement_le_latticeRadical_iff hpow).mp hxn
  rw [← pow_mul] at hmn
  exact le_sSup ⟨hx, n * m, hmn⟩

theorem IsPrimeElement.latticeRadical_eq {K : Type*} [CompleteLattice K] [CommMonoid K]
    [IsCLattice K] {p : K} (hp : IsPrimeElement p) : latticeRadical p = p := by
  refine le_antisymm (sSup_le ?_) (le_latticeRadical p)
  rintro x ⟨-, n, hxn⟩
  obtain ⟨m, hm, hxm⟩ := exists_pow_le_iff_exists_pos_pow_le.mp ⟨n, hxn⟩
  exact (hp.pow_le_iff hm).mp hxm

/-- `Definition 1.1` (``): An element `a` of a $c$-lattice is a *radical element* if
`a = √a`. -/
def IsRadicalElement (a : L) : Prop :=
  a = latticeRadical a

/-- `Definition 1.1` (``): A $c$-lattice `L` is called a *domain* if `⊥` (`0`) is a
prime element of `L`. -/
def IsDomainLattice (M : Type*) [CompleteLattice M] [CommMonoid M] : Prop :=
  IsCLattice M ∧ IsPrimeElement (⊥ : M)

/-- `Definition 1.1` (``): A proper element `i` of `L` is *primary* if `a * b ≤ i`
implies `a ≤ i` or `b ≤ √i`. -/
def IsPrimaryElement (i : L) : Prop :=
  i ≠ ⊤ ∧ ∀ ⦃a b : L⦄, a * b ≤ i → a ≤ i ∨ b ≤ latticeRadical i

/-- `Definition 1.1` (``): A proper element `m` of `L` is *maximal* if `m ≤ n < ⊤`
implies `m = n` (i.e., `IsCoatom m`). -/
def IsMaximalElement (m : L) : Prop :=
  m ≠ ⊤ ∧ ∀ ⦃n : L⦄, m ≤ n → n < ⊤ → m = n

omit [CommMonoid L] [IsMultiplicativeLattice L] in
theorem isMaximalElement_iff_isCoatom {m : L} : IsMaximalElement m ↔ IsCoatom m := by
  unfold IsMaximalElement IsCoatom
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun n hmn => ?_⟩
    by_contra hntop
    exact hmn.ne (hmax hmn.le (lt_top_iff_ne_top.mpr hntop))
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun n hmn hntop => ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · exact (hntop.ne (hmax n hlt)).elim

omit [CommMonoid L] [IsMultiplicativeLattice L] in
theorem IsMaximalElement.eq_top_of_lt {m x : L} (hm : IsMaximalElement m) (hlt : m < x) :
    x = ⊤ :=
  (isMaximalElement_iff_isCoatom.mp hm).2 x hlt

/-- `Definition 1.1` (``): Every maximal element of a multiplicative lattice is a prime
element. -/
theorem IsMaximalElement.isPrimeElement {m : L} (hm : IsMaximalElement m) : IsPrimeElement m := by
  refine ⟨hm.1, fun a b hab => ?_⟩
  by_contra! hnot
  have hma : m ⊔ a = ⊤ :=
    hm.eq_top_of_lt (lt_of_le_of_ne le_sup_left fun h => hnot.1 (le_sup_right.trans_eq h.symm))
  have hmb : m ⊔ b = ⊤ :=
    hm.eq_top_of_lt (lt_of_le_of_ne le_sup_left fun h => hnot.2 (le_sup_right.trans_eq h.symm))
  have htop : (⊤ : L) ≤ m := by
    calc
      (⊤ : L) = ⊤ * ⊤ := (mul_top ⊤).symm
      _ = (m ⊔ a) * (m ⊔ b) := by rw [hma, hmb]
      _ = (m * m ⊔ m * b) ⊔ (a * m ⊔ a * b) := by
        rw [sup_mul_distrib, mul_sup_distrib, mul_sup_distrib]
      _ ≤ m :=
        sup_le (sup_le (mul_le_left m m) (mul_le_left m b))
          (sup_le (mul_le_right a m) hab)
  exact hm.1 (top_le_iff.mp htop)

/-- In any $c$-lattice, every proper element `x ≠ ⊤` is contained in a maximal element. -/
theorem exists_isMaximalElement_ge {K : Type*} [CompleteLattice K] [CommMonoid K] [IsCLattice K]
    {x : K} (hx : x ≠ ⊤) : ∃ m : K, IsMaximalElement m ∧ x ≤ m := by
  have hcoat : IsCoatomic K :=
    CompleteLattice.coatomic_of_top_compact IsCLattice.isCompactElement_top
  obtain ⟨m, hm, hxm⟩ := (IsCoatomic.eq_top_or_exists_le_coatom x).resolve_left hx
  exact ⟨m, isMaximalElement_iff_isCoatom.mpr hm, hxm⟩

/-- `Definition 1.1` (``): The set `Max(L)` of all maximal elements of `L`. -/
def maximalElements (M : Type*) [CompleteLattice M] : Set M :=
  { m : M | IsMaximalElement m }

/-- `Definition 1.1` (``): The *Jacobson radical* `J(L) = ⨅ m ∈ Max(L), m`. -/
def jacobsonRadical (M : Type*) [CompleteLattice M] : M :=
  sInf (maximalElements M)

theorem jacobsonRadical_def (M : Type*) [CompleteLattice M] :
    jacobsonRadical M = sInf (maximalElements M) :=
  rfl

/-- `Definition 1.1` (``): A $c$-lattice `(L; m)` is *local* if `m` is the unique
maximal element of `L`. -/
def IsLocalLattice (K : Type*) [CompleteLattice K] [CommMonoid K] (m : K) : Prop :=
  IsCLattice K ∧ IsMaximalElement m ∧ ∀ m' : K, IsMaximalElement m' → m' = m

theorem IsLocalLattice.le_of_ne_top {K : Type*} [CompleteLattice K] [CommMonoid K]
    {m x : K} (hloc : IsLocalLattice K m) (hx : x ≠ ⊤) : x ≤ m := by
  let _ : IsCLattice K := hloc.1
  obtain ⟨m', hm', hxm'⟩ := exists_isMaximalElement_ge hx
  rwa [hloc.2.2 m' hm'] at hxm'

theorem IsLocalLattice.eq_top_of_not_le {K : Type*} [CompleteLattice K] [CommMonoid K]
    {m x : K} (hloc : IsLocalLattice K m) (hx : ¬ x ≤ m) : x = ⊤ := by
  by_contra hne
  exact hx (hloc.le_of_ne_top hne)

theorem IsLocalLattice.jacobsonRadical_eq {K : Type*} [CompleteLattice K] [CommMonoid K]
    {m : K} (hloc : IsLocalLattice K m) : jacobsonRadical K = m := by
  have hset : maximalElements K = {m} := by
    ext x
    simp only [maximalElements, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hx => hloc.2.2 x hx, fun h => h ▸ hloc.2.1⟩
  rw [jacobsonRadical, hset, sInf_singleton]

/-- `Definition 1.1` (``): A non-empty subset `S ⊆ L_*` is *multiplicatively closed*
if `s₁ * s₂ ∈ S` whenever `s₁, s₂ ∈ S`. -/
def IsMultiplicativelyClosed (S : Set L) : Prop :=
  S.Nonempty ∧ S ⊆ compactElements L ∧ ∀ ⦃s₁ s₂ : L⦄, s₁ ∈ S → s₂ ∈ S → s₁ * s₂ ∈ S

/-- `Definition 1.1` (``): A non-empty subset `X ⊆ L` is *$M$-closed* if `a * b ∈ X`
whenever `a, b ∈ X`. -/
def IsMClosed (X : Set L) : Prop :=
  X.Nonempty ∧ ∀ ⦃a b : L⦄, a ∈ X → b ∈ X → a * b ∈ X

theorem isMClosed_Iic (j : L) : IsMClosed (Set.Iic j) :=
  ⟨⟨⊥, bot_le⟩, fun a b ha _ => (mul_le_left a b).trans ha⟩

theorem isMClosed_singleton_top : IsMClosed ({(⊤ : L)} : Set L) :=
  ⟨⟨⊤, rfl⟩, fun _ _ ha hb => by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, mul_top]
    rfl⟩

omit [IsMultiplicativeLattice L] in
theorem IsMultiplicativelyClosed.isMClosed {S : Set L} (hS : IsMultiplicativelyClosed S) :
    IsMClosed S :=
  ⟨hS.1, hS.2.2⟩

/-- `Definition 1.1` (``): On a compact lattice (`L = L_*`), `IsMultiplicativelyClosed`
and `IsMClosed` coincide. -/
theorem isMultiplicativelyClosed_iff_isMClosed_of_isCompactLattice {K : Type*}
    [CompleteLattice K] [CommMonoid K] [IsCompactLattice K] {S : Set K} :
    IsMultiplicativelyClosed S ↔ IsMClosed S := by
  refine ⟨IsMultiplicativelyClosed.isMClosed, fun ⟨hne, hmul⟩ => ⟨hne, ?_, hmul⟩⟩
  rw [compactElements_eq_univ_of_isCompactLattice]
  exact Set.subset_univ S

omit [IsMultiplicativeLattice L] in
/-- `Definition 1.1` (``) and Section 2 (`main.tex:471`): A proper element `p` of `L`
is prime if and only if `L \ (p]` (`(Set.Iic p)ᶜ`) is an $M$-closed subset of `L`. -/
theorem isPrimeElement_iff_isMClosed_compl_Iic {p : L} (hp : p ≠ ⊤) :
    IsPrimeElement p ↔ IsMClosed (Set.Iic p)ᶜ := by
  refine ⟨fun hprime => ⟨⟨⊤, fun h => hp (top_le_iff.mp h)⟩, ?_⟩, fun ⟨_, hmul⟩ => ⟨hp, ?_⟩⟩
  · intro a b ha hb hab
    rcases hprime.mul_le hab with hap | hbp
    · exact ha hap
    · exact hb hbp
  · intro a b hab
    by_contra! hnot
    exact hmul hnot.1 hnot.2 hab

/-- `Definition 1.1` (``): An element `a ∈ L` is *nilpotent* if `a ^ n = ⊥` (`0`) for
some `n ∈ ℤ⁺`. -/
def IsNilpotentElement (a : L) : Prop :=
  ∃ n : ℕ, 0 < n ∧ a ^ n = ⊥

@[simp]
theorem isNilpotentElement_iff_exists_pow_eq_bot {a : L} :
    IsNilpotentElement a ↔ ∃ n : ℕ, a ^ n = ⊥ := by
  refine ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero, IsMultiplicativeLattice.one_eq_top] at hn
    exact ⟨1, Nat.one_pos, by rw [pow_one, eq_bot_iff, ← hn]; exact le_top⟩
  · exact ⟨n, hpos, hn⟩

/-- `Definition 1.1` (``): The set `Nil(L)` of all nilpotent elements of `L`. -/
def nilpotentElements (M : Type*) [CompleteLattice M] [CommMonoid M] : Set M :=
  { a : M | IsNilpotentElement a }

/-- `Definition 1.1` (``): A multiplicative lattice `L` is *reduced* if its only
nilpotent element is `⊥` (`0`). -/
def IsReducedLattice (M : Type*) [CompleteLattice M] [CommMonoid M] : Prop :=
  ∀ a : M, IsNilpotentElement a → a = ⊥

/-- `Definition 1.1` (``): The set `Z(L) = {x ∈ L | ∃ y ∈ L \ {⊥}, x * y = ⊥}` of
zero-divisors of `L`. -/
def zeroDivisors (M : Type*) [CompleteLattice M] [CommMonoid M] : Set M :=
  { x : M | ∃ y : M, y ≠ ⊥ ∧ x * y = ⊥ }

omit [IsMultiplicativeLattice L] in
@[simp]
theorem mem_zeroDivisors_iff {x : L} :
    x ∈ zeroDivisors L ↔ ∃ y : L, y ≠ ⊥ ∧ x * y = ⊥ :=
  Iff.rfl

theorem mem_zeroDivisors_iff_latticeAnnihilator_ne_bot {x : L} :
    x ∈ zeroDivisors L ↔ latticeAnnihilator x ≠ ⊥ := by
  constructor
  · rintro ⟨y, hy, hxy⟩ hbot
    exact hy (le_bot_iff.mp (hbot ▸ le_latticeAnnihilator_iff.mpr hxy))
  · intro hne
    by_contra hnot
    rw [mem_zeroDivisors_iff, not_exists] at hnot
    apply hne
    rw [eq_bot_iff, latticeAnnihilator]
    refine sSup_le fun y hy => le_bot_iff.mpr ?_
    by_contra hy0
    exact hnot y ⟨hy0, hy⟩

theorem bot_mem_zeroDivisors [Nontrivial L] : (⊥ : L) ∈ zeroDivisors L :=
  ⟨⊤, bot_ne_top.symm, bot_mul ⊤⟩

/-- `Definition 1.1` (``): In any nontrivial multiplicative lattice (`⊥ ≠ ⊤`),
`Nil(L) ⊆ Z(L)`. -/
theorem nilpotentElements_subset_zeroDivisors [Nontrivial L] :
    nilpotentElements L ⊆ zeroDivisors L := by
  intro a ⟨n, hn, han⟩
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ a ^ m = ⊥ := ⟨n, hn, han⟩
  have hm : 0 < Nat.find hex ∧ a ^ Nat.find hex = ⊥ := Nat.find_spec hex
  rcases hfind : Nat.find hex with _ | k
  · rw [hfind] at hm
    omega
  · rcases k with _ | k'
    · rw [hfind, pow_one] at hm
      rw [hm.2]
      exact bot_mem_zeroDivisors
    · have hkpos : 0 < k' + 1 := Nat.succ_pos k'
      have hlt : k' + 1 < Nat.find hex := by omega
      have hkne : a ^ (k' + 1) ≠ ⊥ := fun hpow => Nat.find_min hex hlt ⟨hkpos, hpow⟩
      refine ⟨a ^ (k' + 1), hkne, ?_⟩
      rw [← pow_succ', ← hfind]
      exact hm.2

/-- Section 3 (`main.tex:626`): In any nontrivial multiplicative lattice, `Z(L)` is $M$-closed. -/
theorem isMClosed_zeroDivisors [Nontrivial L] : IsMClosed (zeroDivisors L) := by
  refine ⟨⟨⊥, bot_mem_zeroDivisors⟩, ?_⟩
  rintro a b ⟨y, hy, hay⟩ -
  exact ⟨y, hy, by rw [mul_right_comm, hay, bot_mul]⟩

end MultiplicativeLatticeBasic

/-!
## Canonical $c$-Lattice Structure on `Ideal R`
-/

section IdealLattice

variable {R : Type*} [CommSemiring R]

/-- `Definition 1.1` (``): The ideal lattice `Ideal R` of a commutative semiring with
unity is a Ward–Dilworth multiplicative lattice. -/
scoped instance instIsMultiplicativeLatticeIdeal : IsMultiplicativeLattice (Ideal R) where
  mul_sSup_distrib I s := by
    rw [sSup_eq_iSup, Ideal.mul_iSup]
    simp_rw [Ideal.mul_iSup]
  one_eq_top := Ideal.one_eq_top

/-- `Definition 1.1` (``): The ideal lattice `Ideal R` of a commutative semiring with
unity is always a $c$-lattice (`1 = ⊤` is compact, `Ideal R` is compactly generated, and the product
of finitely generated ideals is finitely generated). -/
scoped instance instIsCLatticeIdeal : IsCLattice (Ideal R) where
  isCompactElement_top := by
    rw [← Ideal.span_singleton_one]
    exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton (1 : R))
  isCompactElement_mul A B ha hb := by
    open scoped Pointwise in
    classical
    obtain ⟨s, rfl⟩ := (Submodule.fg_iff_compact A).mpr ha
    obtain ⟨t, rfl⟩ := (Submodule.fg_iff_compact B).mpr hb
    refine (Submodule.fg_iff_compact _).mp ⟨s * t, ?_⟩
    rw [Finset.coe_mul, Ideal.span_mul_span]

theorem isCompactElement_ideal_iff_fg {I : Ideal R} :
    IsCompactElement I ↔ I.FG :=
  (Submodule.fg_iff_compact I).symm

/-- `Definition 1.1` (``): An ideal `P` of `R` is prime if and only if `P` is a prime
element of the multiplicative lattice `Ideal R`. -/
theorem isPrime_ideal_iff_isPrimeElement {P : Ideal R} :
    P.IsPrime ↔ IsPrimeElement P := by
  rw [Ideal.isPrime_iff]
  refine
    ⟨fun ⟨hne, hmul⟩ => ⟨hne, fun A B hAB => ?_⟩,
      fun ⟨hne, hmul⟩ => ⟨hne, fun {a b} hab => ?_⟩⟩
  · by_contra! hnot
    obtain ⟨a, haA, haP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨b, hbB, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    rcases hmul (hAB (Submodule.mul_mem_mul haA hbB)) with h | h
    · exact haP h
    · exact hbP h
  · have hspan : Ideal.span {a} * Ideal.span {b} ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    rcases hmul hspan with h | h
    · exact Or.inl (Ideal.span_singleton_le_iff_mem P |>.mp h)
    · exact Or.inr (Ideal.span_singleton_le_iff_mem P |>.mp h)

theorem isMaximal_ideal_iff_isMaximalElement {M : Ideal R} :
    M.IsMaximal ↔ IsMaximalElement M := by
  rw [Ideal.isMaximal_def, isMaximalElement_iff_isCoatom]

theorem latticeColon_ideal_eq (I J : Ideal R) :
    latticeColon I J = I.colon (J : Set R) := by
  refine le_antisymm (sSup_le fun K hK => ?_) ?_
  · intro x hx
    rw [Submodule.mem_colon]
    intro j hj
    exact hK (Submodule.mul_mem_mul hx hj)
  · rw [le_latticeColon_iff, Submodule.mul_le]
    intro r hr j hj
    exact Submodule.mem_colon.mp hr j hj

theorem latticeColon_ideal_span_singleton_eq (I : Ideal R) (a : R) :
    latticeColon I (Ideal.span {a}) = I.colon {a} := by
  rw [latticeColon_ideal_eq]
  ext x
  simp only [Submodule.mem_colon, SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_singleton_iff,
    smul_eq_mul, forall_eq]
  refine ⟨fun h => by simpa using h a ⟨1, (mul_one a).symm⟩, ?_⟩
  rintro h b ⟨c, rfl⟩
  rw [← mul_assoc]
  exact I.mul_mem_right c h

theorem latticeAnnihilator_ideal_eq (J : Ideal R) :
    latticeAnnihilator J = Module.annihilator R J := by
  rw [latticeAnnihilator_eq_latticeColon_bot, latticeColon_ideal_eq, Submodule.bot_colon]

theorem latticeRadical_ideal_eq (I : Ideal R) :
    latticeRadical I = I.radical := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro J ⟨-, n, hJn⟩ x hx
    exact ⟨n, hJn (Ideal.pow_mem_pow hx n)⟩
  · intro x ⟨n, hxn⟩
    have hle : Ideal.span {x} ≤ latticeRadical I :=
      le_sSup
        ⟨(Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton x), n, by
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
          exact hxn⟩
    exact hle (Ideal.mem_span_singleton_self x)

theorem jacobsonRadical_ideal_eq {S : Type*} [CommRing S] :
    jacobsonRadical (Ideal S) = Ring.jacobson S := by
  rw [← Ideal.jacobson_bot]
  unfold jacobsonRadical maximalElements Ideal.jacobson
  congr 1
  ext M
  simp [isMaximal_ideal_iff_isMaximalElement]

theorem isLocalRing_iff_exists_isLocalLattice {S : Type*} [CommRing S] :
    IsLocalRing S ↔ ∃ M : Ideal S, IsLocalLattice (Ideal S) M := by
  constructor
  · intro hloc
    refine ⟨IsLocalRing.maximalIdeal S, instIsCLatticeIdeal, ?_, ?_⟩
    · exact isMaximal_ideal_iff_isMaximalElement.mp (IsLocalRing.maximalIdeal.isMaximal S)
    · intro M' hM'
      exact IsLocalRing.eq_maximalIdeal (isMaximal_ideal_iff_isMaximalElement.mpr hM')
  · rintro ⟨M, -, hM, huniq⟩
    refine IsLocalRing.of_unique_max_ideal ⟨M, isMaximal_ideal_iff_isMaximalElement.mpr hM, ?_⟩
    intro M' hM'
    exact huniq M' (isMaximal_ideal_iff_isMaximalElement.mp hM')

end IdealLattice

end Papers.arxiv_2101_06667
