module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therrar Kadri, Mohammad El-Hindi, "On the
   Structure of the Generalized Group of Units", arXiv:2101.00103,
   https://arxiv.org/abs/2101.00103. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.NumberTheory.LucasPrimality
public import Papers.arxiv_2101_00103.PrimePowerDecomposition

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Pratt's Tree and Decomposition of `U^k(ℤ_n)`

This module formalizes Section 5 of Therrar Kadri and Mohammad El-Hindi, *On the Structure of the
Generalized Group of Units* (`arXiv:2101.00103v1`), under standard Lean axioms.

For a prime `p`, the Lucas–Pratt primality tree recursively factors `p - 1` into prime powers down
to the base prime `2`, generating ascending prime chains `p₁ ≺ p₂ ≺ ⋯ ≺ p_m` with `p_j ∣ p_{j+1}-1`
(`p_{j+1} ≡ 1 [MOD p_j]`). Iterating the odd-prime-power reduction of `GeneralizedUnits k (ZMod n)`
branches over the exact prime-power children of the Lucas–Pratt trees of the prime factors of `n`,
terminating at dyadic generalized unit rings `U^m(ℤ_{2^a})` and yielding a complete decomposition of
`U^k(ℤ_n)` into cyclic prime-power residue rings supported on `prattPrimeSet n`. (The worked
example `p = 269` and Figure 1 are formalized in `Papers.arxiv_2101_00103.PrattTreeExample`.)

## Main declarations

* `IsPrattStep`, `IsPrattChain`, `prime_iff_lucas_primeFactors`,
  `prime_iff_eq_two_or_lucas_primeFactors`: Pratt prime steps `q ∣ p - 1`, strictly increasing prime
  chains, and the Lucas–Pratt primality criterion over `(p - 1).primeFactors`.
* `PrattTree`, `prattTree`, `prattPrimeSet`: inductive Lucas–Pratt rose tree with computable
  canonical constructor `prattTree : ℕ → PrattTree`, level primes, grouped level tuples,
  leaf-to-root prime chains, tree depth, and Pratt prime closure `prattPrimeSet n`.
* `generalizedUnits_zmod_odd_prime_pratt_branch_ringEquiv`,
  `generalizedUnits_zmod_prime_pow_dyadic_cyclic_ringEquiv`,
  `generalizedUnits_zmod_prime_pow_pratt_cyclic_ringEquiv`,
  `generalizedUnits_zmod_prattPrimeSet_cyclic_ringEquiv`,
  `mem_prattPrimeSet_of_prime_pow_cyclic_ringEquiv`,
  `mem_prattPrimeSet_iff_exists_dvd_natCard_generalizedUnits`: general Pratt-tree branching,
  dyadic-and-cyclic decomposition, cyclic prime-power decomposition over `prattPrimeSet n`, and
  exact prime-support characterization.

## Source correspondence

* Section 5, lines 1289–1318: `IsPrattStep`, `isPrattStep_iff_modEq`, `IsPrattChain`,
  `IsPrattChain.pairwise_lt`, `prime_iff_lucas_primeFactors`,
  `prime_iff_eq_two_or_lucas_primeFactors`, `PrattTree`, `prattTree`,
  `isPrattChain_of_mem_chains_prattTree`, `mem_primeSet_prattTree_iff_exists_mem_chains`.
* Section 5, lines 1320–1331 & 1490–1501: `prattPrimeSet`,
  `generalizedUnits_zmod_odd_prime_pratt_branch_ringEquiv`,
  `generalizedUnits_zmod_prime_pow_dyadic_cyclic_ringEquiv`,
  `generalizedUnits_zmod_prime_pow_pratt_cyclic_ringEquiv`,
  `generalizedUnits_zmod_prattPrimeSet_cyclic_ringEquiv`,
  `mem_prattPrimeSet_iff_exists_dvd_natCard_generalizedUnits`.

## Formalization Notes

See `Papers/arxiv_2101_00103/PrattTreeExample.lean` and `README.md#formalization-notes` §4 for
the Figure 1 (`pt.eps` and `uk.eps`) diagram label discrepancies in the `p = 269` worked example.
-/

public section

universe u

namespace Papers.arxiv_2101_00103

/-! ### Pratt prime steps, prime chains, and Lucas–Pratt primality -/

/-- The Pratt prime-step relation `q ≺ p`: both `q` and `p` are prime and `q` divides `p - 1`
(equivalently `p ≡ 1 [MOD q]`). -/
@[expose]
def IsPrattStep (q p : ℕ) : Prop := q.Prime ∧ p.Prime ∧ q ∣ p - 1

theorem isPrattStep_def (q p : ℕ) : IsPrattStep q p = (q.Prime ∧ p.Prime ∧ q ∣ p - 1) := rfl

@[grind =]
theorem isPrattStep_iff (q p : ℕ) : IsPrattStep q p ↔ q.Prime ∧ p.Prime ∧ q ∣ p - 1 := Iff.rfl

theorem IsPrattStep.prime_left {q p : ℕ} (h : IsPrattStep q p) : q.Prime := h.1
theorem IsPrattStep.prime_right {q p : ℕ} (h : IsPrattStep q p) : p.Prime := h.2.1
theorem IsPrattStep.dvd_sub_one {q p : ℕ} (h : IsPrattStep q p) : q ∣ p - 1 := h.2.2

/-- Every Pratt step `q ≺ p` satisfies `q < p`. -/
theorem IsPrattStep.lt {q p : ℕ} (h : IsPrattStep q p) : q < p := by
  have hp2 : 2 ≤ p := h.2.1.two_le
  have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) h.2.2
  omega

/-- No prime can precede `2` in a Pratt step, so `p ≠ 2` whenever `IsPrattStep q p`. -/
theorem IsPrattStep.ne_two_right {q p : ℕ} (h : IsPrattStep q p) : p ≠ 2 := by
  have := h.1.two_le; have := h.lt; omega

@[simp]
theorem not_isPrattStep_two_right (q : ℕ) : ¬ IsPrattStep q 2 := fun h ↦ h.ne_two_right rfl

/-- For primes `q` and `p`, `IsPrattStep q p` holds if and only if `p ≡ 1 [MOD q]`. -/
theorem isPrattStep_iff_modEq {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    IsPrattStep q p ↔ p ≡ 1 [MOD q] :=
  ⟨fun h ↦ ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h.2.2).symm,
   fun hmod ↦ ⟨hq, hp, (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm⟩⟩

/-- Congruence characterization of `IsPrattStep q p` without prior primality hypotheses. -/
theorem isPrattStep_iff_prime_and_modEq (q p : ℕ) :
    IsPrattStep q p ↔ q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD q] :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (isPrattStep_iff_modEq h.1 h.2.1).mp h⟩,
   fun ⟨hq, hp, hm⟩ ↦ (isPrattStep_iff_modEq hq hp).mpr hm⟩

/-- For any prime `p`, `IsPrattStep q p` holds if and only if `q ∈ (p - 1).primeFactors`. -/
theorem isPrattStep_iff_mem_primeFactors {q p : ℕ} (hp : p.Prime) :
    IsPrattStep q p ↔ q ∈ (p - 1).primeFactors := by
  rw [isPrattStep_iff, Nat.mem_primeFactors]
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  exact ⟨fun ⟨hq, _, hd⟩ ↦ ⟨hq, hd, hp1⟩, fun ⟨hq, hd, _⟩ ↦ ⟨hq, hp, hd⟩⟩

/-- A non-empty ascending Pratt prime chain `p₁ ≺ p₂ ≺ ⋯ ≺ p_m` in which every entry is prime and
each entry divides its successor minus `1`. -/
@[expose]
def IsPrattChain (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ p ∈ l, p.Prime) ∧ l.IsChain (fun q p ↦ q ∣ p - 1)

theorem isPrattChain_def (l : List ℕ) :
    IsPrattChain l = (l ≠ [] ∧ (∀ p ∈ l, p.Prime) ∧ l.IsChain (fun q p ↦ q ∣ p - 1)) := rfl

@[grind =]
theorem isPrattChain_iff (l : List ℕ) :
    IsPrattChain l ↔ l ≠ [] ∧ (∀ p ∈ l, p.Prime) ∧ l.IsChain (fun q p ↦ q ∣ p - 1) := Iff.rfl

@[simp] theorem not_isPrattChain_nil : ¬ IsPrattChain [] := fun h ↦ h.1 rfl

@[simp]
theorem isPrattChain_singleton {p : ℕ} : IsPrattChain [p] ↔ p.Prime := by simp [IsPrattChain]

@[simp]
theorem isPrattChain_cons_cons {q p : ℕ} {l : List ℕ} :
    IsPrattChain (q :: p :: l) ↔ IsPrattStep q p ∧ IsPrattChain (p :: l) := by
  simp only [IsPrattChain, IsPrattStep, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  exact ⟨fun ⟨_, ⟨hq, hp, hl⟩, hqp, hch⟩ ↦ ⟨⟨hq, hp, hqp⟩, List.cons_ne_nil p l, ⟨hp, hl⟩, hch⟩,
    fun ⟨⟨hq, _, hqp⟩, _, ⟨hp, hl⟩, hch⟩ ↦ ⟨List.cons_ne_nil q (p :: l), ⟨hq, hp, hl⟩, hqp, hch⟩⟩

/-- A two-element list `[q, p]` is a Pratt chain if and only if `IsPrattStep q p`. -/
theorem isPrattChain_pair {q p : ℕ} : IsPrattChain [q, p] ↔ IsPrattStep q p := by
  rw [isPrattChain_cons_cons, isPrattChain_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.1⟩⟩

/-- Consecutive entries of an `IsPrattChain` satisfy `IsPrattStep`. -/
theorem IsPrattChain.isChain_isPrattStep {l : List ℕ} (h : IsPrattChain l) :
    l.IsChain IsPrattStep :=
  h.2.2.imp_of_mem_imp fun _ _ hq hp hdvd ↦ ⟨h.2.1 _ hq, h.2.1 _ hp, hdvd⟩

/-- Every Pratt prime chain is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem IsPrattChain.pairwise_lt {l : List ℕ} (h : IsPrattChain l) : l.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp (h.isChain_isPrattStep.imp fun _ _ hs ↦ hs.lt)

/-- Every Pratt prime chain is duplicate-free. -/
theorem IsPrattChain.nodup {l : List ℕ} (h : IsPrattChain l) : l.Nodup := h.pairwise_lt.imp ne_of_lt

/-- Extending a Pratt prime chain at the top by a prime `p` with `IsPrattStep l.getLast p`. -/
theorem IsPrattChain.concat {l : List ℕ} (h : IsPrattChain l) {p : ℕ}
    (hstep : IsPrattStep (l.getLast h.1) p) : IsPrattChain (l ++ [p]) := by
  refine ⟨List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil p []), ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hrl | hrp
    · exact h.2.1 r hrl
    · exact List.mem_singleton.mp hrp ▸ hstep.2.1
  · refine h.2.2.append (List.isChain_singleton p) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast h.1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy; exact hstep.2.2

/-- Lucas–Pratt primality test phrased over `(p - 1).primeFactors`: for `2 ≤ p`, `p` is prime if
and only if there exists `a : ZMod p` with `a ^ (p - 1) = 1` and `a ^ ((p - 1) / q) ≠ 1` for every
prime factor `q ∈ (p - 1).primeFactors`. -/
theorem prime_iff_lucas_primeFactors {p : ℕ} (hp : 2 ≤ p) :
    p.Prime ↔ ∃ a : ZMod p, a ^ (p - 1) = 1 ∧
      ∀ q ∈ (p - 1).primeFactors, a ^ ((p - 1) / q) ≠ 1 := by
  have hp1 : p - 1 ≠ 0 := by omega
  rw [lucas_primality_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq hdvd ↦ ?_⟩
  · obtain ⟨hq_prime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
    exact h q hq_prime hdvd
  · exact h q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hp1⟩)

/-- Recursive Pratt certificate characterization: for `2 ≤ p`, `p` is prime if and only if either
`p = 2` (base leaf) or `(p - 1).primeFactors` is non-empty and `ZMod p` admits a Lucas witness
tested at `(p - 1).primeFactors`. -/
theorem prime_iff_eq_two_or_lucas_primeFactors {p : ℕ} (hp : 2 ≤ p) :
    p.Prime ↔ p = 2 ∨ ((p - 1).primeFactors.Nonempty ∧
      ∃ a : ZMod p, a ^ (p - 1) = 1 ∧ ∀ q ∈ (p - 1).primeFactors, a ^ ((p - 1) / q) ≠ 1) := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact iff_of_true Nat.prime_two (Or.inl rfl)
  · rw [prime_iff_lucas_primeFactors hp]
    have hne : (p - 1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact ⟨fun hw ↦ Or.inr ⟨hne, hw⟩, fun h ↦ h.elim (fun _ ↦ by omega) And.right⟩

/-! ### The Lucas–Pratt tree `PrattTree` and canonical constructor `prattTree` -/

/-- A Lucas–Pratt tree node recording a natural number `root` (a prime in valid trees) together
with ordered `(exponent, childTree)` children representing the prime-power factorization of
`root - 1` when `root > 2` (and `[]` at the base prime `2`). -/
inductive PrattTree : Type where
  /-- Constructs a Lucas–Pratt tree node with label `root` and `(exponent, childTree)` list. -/
  | node (root : ℕ) (children : List (ℕ × PrattTree)) : PrattTree

mutual
  private theorem prattTree_ind {P : PrattTree → Prop}
      (hnode : ∀ (r : ℕ) (cs : List (ℕ × PrattTree)), (∀ c ∈ cs, P c.2) → P (.node r cs)) :
      (t : PrattTree) → P t
    | .node r cs => hnode r cs (prattTree_ind_children hnode cs)

  private theorem prattTree_ind_children {P : PrattTree → Prop}
      (hnode : ∀ (r : ℕ) (cs : List (ℕ × PrattTree)), (∀ c ∈ cs, P c.2) → P (.node r cs)) :
      (cs : List (ℕ × PrattTree)) → ∀ c ∈ cs, P c.2
    | [], _, hc => nomatch hc
    | (_, t) :: rest, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact prattTree_ind hnode t
      · exact prattTree_ind_children hnode rest c hrest
end

mutual
  /-- Structural decidable equality for `PrattTree`. -/
  @[expose]
  def decEqPrattTree : (t₁ t₂ : PrattTree) → Decidable (t₁ = t₂)
    | .node r₁ cs₁, .node r₂ cs₂ =>
      match decEq r₁ r₂ with
      | isFalse hr => isFalse fun h ↦ hr (by injection h)
      | isTrue hr =>
        match decEqPrattChildren cs₁ cs₂ with
        | isFalse hcs => isFalse fun h ↦ hcs (by injection h)
        | isTrue hcs => isTrue (by subst hr hcs; rfl)

  /-- Structural decidable equality for child lists of `PrattTree`. -/
  @[expose]
  def decEqPrattChildren : (cs₁ cs₂ : List (ℕ × PrattTree)) → Decidable (cs₁ = cs₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse fun h ↦ by cases h
    | _ :: _, [] => isFalse fun h ↦ by cases h
    | (e₁, t₁) :: rest₁, (e₂, t₂) :: rest₂ =>
      match decEq e₁ e₂, decEqPrattTree t₁ t₂, decEqPrattChildren rest₁ rest₂ with
      | isTrue he, isTrue ht, isTrue hrest => isTrue (by subst he ht hrest; rfl)
      | isFalse he, _, _ => isFalse fun h ↦ he (by injection h with hhd _; injection hhd)
      | _, isFalse ht, _ => isFalse fun h ↦ ht (by injection h with hhd _; injection hhd)
      | _, _, isFalse hrest => isFalse fun h ↦ hrest (by injection h)
end

/-- Decidable equality on `PrattTree`. -/
instance instDecidableEqPrattTree : DecidableEq PrattTree := decEqPrattTree

/-- Root label of a `PrattTree` node. -/
@[expose] def PrattTree.root : PrattTree → ℕ | .node r _ => r

/-- Ordered `(exponent, childTree)` children of a `PrattTree` node. -/
@[expose] def PrattTree.children : PrattTree → List (ℕ × PrattTree) | .node _ cs => cs

@[simp] theorem PrattTree.root_node (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).root = r := rfl

@[simp] theorem PrattTree.children_node (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).children = cs := rfl

mutual
  /-- Preorder list of all node labels in a `PrattTree`. -/
  @[expose]
  def PrattTree.primes : PrattTree → List ℕ
    | .node r cs => r :: prattTreePrimesChildren cs

  /-- Auxiliary child-list label list function for `PrattTree`. -/
  @[expose]
  def prattTreePrimesChildren : List (ℕ × PrattTree) → List ℕ
    | [] => []
    | (_, t) :: rest => t.primes ++ prattTreePrimesChildren rest
end

/-- Finite set of all node labels appearing in a `PrattTree`. -/
@[expose] def PrattTree.primeSet (t : PrattTree) : Finset ℕ := t.primes.toFinset

@[simp]
theorem PrattTree.primes_node (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).primes = r :: cs.flatMap (fun c ↦ c.2.primes) := by
  change r :: prattTreePrimesChildren cs = _
  congr 1
  induction cs with
  | nil => rfl
  | cons c rest ih => rcases c with ⟨_, t⟩; exact congrArg (t.primes ++ ·) ih

@[simp] theorem PrattTree.mem_primeSet_iff {t : PrattTree} {q : ℕ} :
    q ∈ t.primeSet ↔ q ∈ t.primes := List.mem_toFinset

@[simp]
theorem PrattTree.primeSet_node (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).primeSet = insert r (cs.toFinset.biUnion fun c ↦ c.2.primeSet) := by
  ext q; simp [PrattTree.primeSet]

/-- Every `PrattTree`'s root belongs to its label list `t.primes`. -/
theorem PrattTree.root_mem_primes (t : PrattTree) : t.root ∈ t.primes := by cases t; simp

/-- Every `PrattTree`'s root belongs to its `Finset` of primes `t.primeSet`. -/
theorem PrattTree.root_mem_primeSet (t : PrattTree) : t.root ∈ t.primeSet :=
  PrattTree.mem_primeSet_iff.mpr t.root_mem_primes

mutual
  /-- List of node labels at depth `d` of a `PrattTree` (`d = 0` is `[t.root]`, `d = 1` is the list
  of first-level child roots, and so on from left to right). -/
  @[expose]
  def PrattTree.levelPrimes : ℕ → PrattTree → List ℕ
    | 0, .node r _ => [r]
    | d + 1, .node _ cs => prattTreeLevelPrimesChildren d cs

  /-- Auxiliary child-list level-primes function for `PrattTree`. -/
  @[expose]
  def prattTreeLevelPrimesChildren : ℕ → List (ℕ × PrattTree) → List ℕ
    | _, [] => []
    | d, (_, t) :: rest => t.levelPrimes d ++ prattTreeLevelPrimesChildren d rest
end

@[simp] theorem PrattTree.levelPrimes_zero (t : PrattTree) :
    t.levelPrimes 0 = [t.root] := by cases t; rfl

@[simp]
theorem PrattTree.levelPrimes_succ (d : ℕ) (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).levelPrimes (d + 1) = cs.flatMap (fun c ↦ c.2.levelPrimes d) := by
  change prattTreeLevelPrimesChildren d cs = _
  induction cs with
  | nil => rfl
  | cons c rest ih => rcases c with ⟨_, t⟩; exact congrArg (t.levelPrimes d ++ ·) ih

/-- At depth `1`, `levelPrimes` lists the root of each child subtree in order. -/
theorem PrattTree.levelPrimes_one (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).levelPrimes 1 = cs.map (fun c ↦ c.2.root) := by
  rw [PrattTree.levelPrimes_succ 0]
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.flatMap_cons, ih, PrattTree.levelPrimes_zero, List.singleton_append, List.map_cons]

mutual
  /-- Grouped sibling lists at depth `d` of a `PrattTree`, recording the non-empty child-prime
  tuples of each parent node at depth `d - 1` (e.g. `[[2], [2, 5]]` at level `3` of
  `prattTree 269`). -/
  @[expose]
  def PrattTree.levelGroups : ℕ → PrattTree → List (List ℕ)
    | 0, .node r _ => [[r]]
    | 1, .node _ [] => []
    | 1, .node _ (c :: cs) => [c.2.root :: cs.map (fun x ↦ x.2.root)]
    | d + 2, .node _ cs => prattTreeLevelGroupsChildren (d + 1) cs

  /-- Auxiliary child-list level-groups function for `PrattTree`. -/
  @[expose]
  def prattTreeLevelGroupsChildren : ℕ → List (ℕ × PrattTree) → List (List ℕ)
    | _, [] => []
    | d, (_, t) :: rest => t.levelGroups d ++ prattTreeLevelGroupsChildren d rest
end

@[simp] theorem PrattTree.levelGroups_zero (t : PrattTree) :
    t.levelGroups 0 = [[t.root]] := by cases t; rfl

@[simp]
theorem PrattTree.levelGroups_one (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).levelGroups 1 =
      if cs = [] then [] else [cs.map (fun c ↦ c.2.root)] := by
  cases cs <;> rfl

@[simp]
theorem PrattTree.levelGroups_add_two (d : ℕ) (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).levelGroups (d + 2) = cs.flatMap (fun c ↦ c.2.levelGroups (d + 1)) := by
  change prattTreeLevelGroupsChildren (d + 1) cs = _
  induction cs with
  | nil => rfl
  | cons c rest ih => rcases c with ⟨_, t⟩; exact congrArg (t.levelGroups (d + 1) ++ ·) ih

/-- Flattening the sibling groups at depth `d` recovers `t.levelPrimes d`. -/
@[simp]
theorem PrattTree.flatten_levelGroups (d : ℕ) (t : PrattTree) :
    (t.levelGroups d).flatten = t.levelPrimes d := by
  induction t using prattTree_ind generalizing d with
  | hnode r cs ih =>
    rcases d with _ | _ | d
    · simp
    · cases cs with
      | nil => rw [PrattTree.levelPrimes_one]; rfl
      | cons c rest =>
        change (c.2.root :: rest.map (fun x ↦ x.2.root)) ++ [] = _
        rw [List.append_nil, PrattTree.levelPrimes_one]; rfl
    · rw [PrattTree.levelGroups_add_two, PrattTree.levelPrimes_succ]
      induction cs with
      | nil => rfl
      | cons c rest ihcs =>
        simp [List.flatten_append, ih c List.mem_cons_self (d + 1),
          ihcs (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))]

mutual
  /-- Maximum depth (number of branching levels below the root) of a `PrattTree`. -/
  @[expose]
  def PrattTree.depth : PrattTree → ℕ
    | .node _ cs => prattTreeDepthChildren cs

  /-- Auxiliary child-list depth function for `PrattTree`. -/
  @[expose]
  def prattTreeDepthChildren : List (ℕ × PrattTree) → ℕ
    | [] => 0
    | (_, t) :: rest => max (t.depth + 1) (prattTreeDepthChildren rest)
end

@[simp]
theorem PrattTree.depth_node (r : ℕ) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r cs).depth = cs.foldr (fun c m ↦ max (c.2.depth + 1) m) 0 := by
  change prattTreeDepthChildren cs = _
  induction cs with
  | nil => rfl
  | cons c rest ih => rcases c with ⟨_, t⟩; exact congrArg (max (t.depth + 1)) ih

/-- `t.levelPrimes d` is empty if and only if `t.depth < d`. -/
theorem PrattTree.levelPrimes_eq_nil_iff (t : PrattTree) (d : ℕ) :
    t.levelPrimes d = [] ↔ t.depth < d := by
  induction t using prattTree_ind generalizing d with
  | hnode r cs ih =>
    rcases d with _ | d
    · simp
    · rw [PrattTree.levelPrimes_succ, PrattTree.depth_node, List.flatMap_eq_nil_iff]
      have hfold : ∀ l : List (ℕ × PrattTree),
          (∀ c ∈ l, c.2.depth < d) ↔ l.foldr (fun c m ↦ max (c.2.depth + 1) m) 0 < d + 1 := by
        intro l; induction l with
        | nil => simp
        | cons c rest ihl => rw [List.forall_mem_cons, List.foldr_cons, Nat.max_lt, ihl]; omega
      rw [← hfold cs]
      exact ⟨fun h c hc ↦ (ih c hc d).mp (h c hc), fun h c hc ↦ (ih c hc d).mpr (h c hc)⟩

mutual
  /-- Leaf-to-root paths of a `PrattTree`, oriented in ascending order `[leaf, ..., root]`. -/
  @[expose]
  def PrattTree.chains : PrattTree → List (List ℕ)
    | .node r [] => [[r]]
    | .node r (c :: cs) => (prattTreeChainsChildren (c :: cs)).map (fun l ↦ l ++ [r])

  /-- Auxiliary child-list chains function for `PrattTree`. -/
  @[expose]
  def prattTreeChainsChildren : List (ℕ × PrattTree) → List (List ℕ)
    | [] => []
    | (_, t) :: rest => t.chains ++ prattTreeChainsChildren rest
end

@[simp] theorem PrattTree.chains_node_nil (r : ℕ) : (PrattTree.node r []).chains = [[r]] := rfl

@[simp]
theorem PrattTree.chains_node_cons (r : ℕ) (c : ℕ × PrattTree) (cs : List (ℕ × PrattTree)) :
    (PrattTree.node r (c :: cs)).chains =
      ((c :: cs).flatMap (fun x ↦ x.2.chains)).map (fun l ↦ l ++ [r]) := by
  change (prattTreeChainsChildren (c :: cs)).map (fun l ↦ l ++ [r]) = _
  congr 1
  have haux : ∀ l : List (ℕ × PrattTree),
      prattTreeChainsChildren l = l.flatMap (fun x ↦ x.2.chains) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih => rcases x with ⟨_, t⟩; exact congrArg (t.chains ++ ·) ih
  exact haux (c :: cs)

/-- Every `PrattTree` has at least one leaf-to-root path. -/
theorem PrattTree.chains_ne_nil (t : PrattTree) : t.chains ≠ [] := by
  induction t using prattTree_ind with
  | hnode r cs ih =>
    rcases cs with _ | ⟨c, rest⟩
    · simp
    · simp only [PrattTree.chains_node_cons, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
        not_forall]
      exact ⟨c, List.mem_cons_self, ih c List.mem_cons_self⟩

/-- The node labels of any `PrattTree` are precisely the entries occurring across `t.chains`. -/
theorem PrattTree.mem_primes_iff_exists_mem_chains (t : PrattTree) (q : ℕ) :
    q ∈ t.primes ↔ ∃ l ∈ t.chains, q ∈ l := by
  induction t using prattTree_ind with
  | hnode r cs ih =>
    rcases cs with _ | ⟨c, rest⟩
    · simp
    · rw [PrattTree.primes_node, PrattTree.chains_node_cons, List.mem_cons]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hmem)
        · obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil c.2.chains c.2.chains_ne_nil
          exact ⟨l₀ ++ [q], List.mem_map.mpr ⟨l₀, List.mem_flatMap.mpr ⟨c, List.mem_cons_self, hl₀⟩,
            rfl⟩, by simp⟩
        · obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hmem
          obtain ⟨l₀, hl₀, hql₀⟩ := (ih x hx).mp hqx
          exact ⟨l₀ ++ [r], List.mem_map.mpr ⟨l₀, List.mem_flatMap.mpr ⟨x, hx, hl₀⟩, rfl⟩,
            List.mem_append_left [r] hql₀⟩
      · rintro ⟨l, hl, hql⟩
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        rcases List.mem_append.mp hql with hql₀ | hqr
        · obtain ⟨x, hx, hl₀x⟩ := List.mem_flatMap.mp hl₀
          exact Or.inr (List.mem_flatMap.mpr ⟨x, hx, (ih x hx).mpr ⟨l₀, hl₀x, hql₀⟩⟩)
        · exact Or.inl (List.mem_singleton.mp hqr)

/-- Computable canonical Lucas–Pratt tree of `p : ℕ`: a leaf `.node p []` when `p ≤ 2`, and
otherwise the node rooted at `p` whose children are `((p - 1).primeFactorsList.count q,
prattTree q)` for each distinct prime factor `q` in `(p - 1).primeFactorsList.dedup` (in strictly
increasing order). -/
@[expose]
def prattTree (p : ℕ) : PrattTree :=
  if p ≤ 2 then .node p []
  else .node p <| (p - 1).primeFactorsList.dedup.attach.map fun ⟨q, hq⟩ ↦
    ((p - 1).primeFactorsList.count q, prattTree q)
termination_by p
decreasing_by
  exact lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList (List.mem_dedup.mp hq)) (by omega)

/-- For `p ≤ 2`, `prattTree p` is a leaf `.node p []`. -/
theorem prattTree_of_le_two {p : ℕ} (hp : p ≤ 2) : prattTree p = .node p [] := by
  rw [prattTree]; split_ifs; rfl

@[simp] theorem prattTree_two : prattTree 2 = .node 2 [] := prattTree_of_le_two (le_refl 2)

/-- For `2 < p`, `prattTree p` has root `p` and ordered `(multiplicity, subtree)` children
`((p - 1).factorization q, prattTree q)` for `q ∈ (p - 1).primeFactorsList.dedup`. -/
theorem prattTree_of_two_lt {p : ℕ} (hp : 2 < p) :
    prattTree p = .node p ((p - 1).primeFactorsList.dedup.map fun q ↦
      ((p - 1).factorization q, prattTree q)) := by
  rw [prattTree]; split_ifs with hle
  · omega
  · congr 1; simp_rw [Nat.primeFactorsList_count_eq]; simp

/-- Unfolding of `prattTree p` for an odd prime `p`. -/
theorem prattTree_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    prattTree p = .node p ((p - 1).primeFactorsList.dedup.map fun q ↦
      ((p - 1).factorization q, prattTree q)) :=
  prattTree_of_two_lt (by have := hp.two_le; omega)

@[simp] theorem root_prattTree (p : ℕ) : (prattTree p).root = p := by
  by_cases hp : p ≤ 2
  · rw [prattTree_of_le_two hp]; rfl
  · rw [prattTree_of_two_lt (by omega)]; rfl

/-- Child list of `prattTree p` for `2 < p`. -/
theorem children_prattTree_of_two_lt {p : ℕ} (hp : 2 < p) :
    (prattTree p).children = (p - 1).primeFactorsList.dedup.map fun q ↦
      ((p - 1).factorization q, prattTree q) := by
  rw [prattTree_of_two_lt hp, PrattTree.children_node]

/-- For `2 < p`, the first-level primes of `prattTree p` are the distinct prime factors of `p - 1`
in strictly increasing order. -/
theorem levelPrimes_one_prattTree_of_two_lt {p : ℕ} (hp : 2 < p) :
    (prattTree p).levelPrimes 1 = (p - 1).primeFactorsList.dedup := by
  rw [prattTree_of_two_lt hp, PrattTree.levelPrimes_one, List.map_map]
  have hcomp : ((fun c : ℕ × PrattTree ↦ c.2.root) ∘
      fun q : ℕ ↦ ((p - 1).factorization q, prattTree q)) = id := by funext q; simp
  rw [hcomp, List.map_id]

/-- The first-level primes of `prattTree p` are strictly increasing (`Pairwise (· < ·)`). -/
theorem pairwise_lt_levelPrimes_one_prattTree (p : ℕ) :
    ((prattTree p).levelPrimes 1).Pairwise (· < ·) := by
  by_cases hp : p ≤ 2
  · rw [prattTree_of_le_two hp, PrattTree.levelPrimes_one]; exact List.Pairwise.nil
  · rw [levelPrimes_one_prattTree_of_two_lt (by omega)]
    have hle := (Nat.primeFactorsList_sorted (p - 1)).pairwise.sublist (List.dedup_sublist _)
    exact (hle.and (List.nodup_dedup _)).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- For `2 < p`, the `Finset` of first-level primes of `prattTree p` is `(p - 1).primeFactors`. -/
theorem toFinset_levelPrimes_one_prattTree {p : ℕ} (hp : 2 < p) :
    ((prattTree p).levelPrimes 1).toFinset = (p - 1).primeFactors := by
  rw [levelPrimes_one_prattTree_of_two_lt hp, List.toFinset_dedup, Nat.toFinset_factors]

/-- For any odd prime `p`, the prime-power product across the children of `prattTree p` equals
`p - 1`. -/
theorem prod_children_prattTree_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((prattTree p).children.map fun c ↦ c.2.root ^ c.1).prod = p - 1 := by
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  rw [children_prattTree_of_two_lt hp_gt2, List.map_map]
  have hcomp : ((fun c : ℕ × PrattTree ↦ c.2.root ^ c.1) ∘
      fun q : ℕ ↦ ((p - 1).factorization q, prattTree q)) =
        fun q : ℕ ↦ q ^ (p - 1).factorization q := by funext q; simp
  rw [hcomp, ← List.prod_toFinset _ (List.nodup_dedup _), List.toFinset_dedup,
    Nat.toFinset_factors, ← Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_pow_eq_self (by omega)]

/-- Every child `(e, t)` of `prattTree p` for an odd prime `p` satisfies `1 ≤ e`,
`e = (p - 1).factorization t.root`, `t = prattTree t.root`, and `IsPrattStep t.root p`. -/
theorem mem_children_prattTree_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {c : ℕ × PrattTree} (hc : c ∈ (prattTree p).children) :
    1 ≤ c.1 ∧ c.1 = (p - 1).factorization c.2.root ∧
      c.2 = prattTree c.2.root ∧ IsPrattStep c.2.root p := by
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  rw [children_prattTree_of_two_lt hp_gt2, List.mem_map] at hc
  obtain ⟨q, hq_dedup, rfl⟩ := hc
  have hq_mem : q ∈ (p - 1).primeFactors := by
    rwa [← Nat.toFinset_factors, List.mem_toFinset, ← List.mem_dedup]
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
  exact ⟨hq_prime.factorization_pos_of_dvd (by omega) hq_dvd, by simp, by simp,
    by simpa using (isPrattStep_iff_mem_primeFactors hp).mpr hq_mem⟩

/-- The prime set of `prattTree 2` is `{2}`. -/
theorem primeSet_prattTree_two : (prattTree 2).primeSet = {2} := by simp

/-- Recursive characterization of `(prattTree p).primeSet` for `2 < p`. -/
theorem primeSet_prattTree_of_two_lt {p : ℕ} (hp : 2 < p) :
    (prattTree p).primeSet =
      insert p ((p - 1).primeFactors.biUnion fun q ↦ (prattTree q).primeSet) := by
  ext r; rw [prattTree_of_two_lt hp, PrattTree.primeSet_node]; simp

/-- If `2 < p` and `q ∈ (p - 1).primeFactors`, then
`(prattTree q).primeSet ⊆ (prattTree p).primeSet`. -/
theorem primeSet_prattTree_subset_of_mem_primeFactors {p q : ℕ} (hp : 2 < p)
    (hq : q ∈ (p - 1).primeFactors) :
    (prattTree q).primeSet ⊆ (prattTree p).primeSet := fun _ hr ↦ by
  rw [primeSet_prattTree_of_two_lt hp, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨q, hq, hr⟩

/-- Every label in `(prattTree p).primeSet` is prime whenever `p` is prime. -/
theorem prime_of_mem_primeSet_prattTree {p q : ℕ} (hp : p.Prime)
    (hq : q ∈ (prattTree p).primeSet) : q.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp2 : p = 2
    · subst hp2; rw [primeSet_prattTree_two, Finset.mem_singleton] at hq; exact hq ▸ Nat.prime_two
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      rw [primeSet_prattTree_of_two_lt hp_gt2, Finset.mem_insert, Finset.mem_biUnion] at hq
      rcases hq with rfl | ⟨r, hr, hqr⟩
      · exact hp
      · have hr_step : IsPrattStep r p := (isPrattStep_iff_mem_primeFactors hp).mpr hr
        exact ih r hr_step.lt hr_step.1 hqr

/-- For every odd prime `p`, `2` is a first-level prime of `prattTree p`. -/
theorem two_mem_levelPrimes_one_prattTree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∈ (prattTree p).levelPrimes 1 := by
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  rw [← List.mem_toFinset, toFinset_levelPrimes_one_prattTree hp_gt2, Nat.mem_primeFactors]
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  exact ⟨Nat.prime_two, ⟨m, by omega⟩, by omega⟩

/-- For every prime `p`, the base prime `2` belongs to `(prattTree p).primeSet`. -/
theorem two_mem_primeSet_prattTree {p : ℕ} (hp : p.Prime) : 2 ∈ (prattTree p).primeSet := by
  by_cases hp2 : p = 2
  · subst hp2; simp
  · have hp_gt2 : 2 < p := by have := hp.two_le; omega
    have h2 : 2 ∈ (p - 1).primeFactors := by
      rw [← toFinset_levelPrimes_one_prattTree hp_gt2, List.mem_toFinset]
      exact two_mem_levelPrimes_one_prattTree hp hp2
    exact primeSet_prattTree_subset_of_mem_primeFactors hp_gt2 h2 (by simp)

/-- For every prime `p`, every path `l ∈ (prattTree p).chains` is a valid `IsPrattChain` starting
at `2` (`l.head? = some 2`) and ending at `p` (`l.getLast? = some p`). -/
theorem isPrattChain_of_mem_chains_prattTree {p : ℕ} (hp : p.Prime) {l : List ℕ}
    (hl : l ∈ (prattTree p).chains) :
    IsPrattChain l ∧ l.head? = some 2 ∧ l.getLast? = some p := by
  induction p using Nat.strong_induction_on generalizing l with
  | ind p ih =>
    by_cases hp2 : p = 2
    · subst hp2
      rw [prattTree_two, PrattTree.chains_node_nil, List.mem_singleton] at hl
      subst hl; exact ⟨isPrattChain_singleton.mpr Nat.prime_two, rfl, rfl⟩
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      have hne_dedup : (p - 1).primeFactorsList.dedup ≠ [] := by
        rw [ne_eq, List.dedup_eq_nil, Nat.primeFactorsList_eq_nil]; omega
      let cs := (p - 1).primeFactorsList.dedup.map fun q ↦ ((p - 1).factorization q, prattTree q)
      rcases hcs_eq : cs with _ | ⟨c, rest⟩
      · exact False.elim (by simp [cs, hne_dedup] at hcs_eq)
      · have htree : prattTree p = .node p (c :: rest) := by
          rw [prattTree_of_two_lt hp_gt2, ← hcs_eq]
        rw [htree, PrattTree.chains_node_cons, List.mem_map] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := hl
        obtain ⟨x, hx_mem, hl₀_mem⟩ := List.mem_flatMap.mp hl₀
        have hx_children : x ∈ (prattTree p).children := by
          rw [htree, PrattTree.children_node]; exact hx_mem
        obtain ⟨-, -, hx_tree, hx_step⟩ := mem_children_prattTree_odd_prime hp hp2 hx_children
        rw [hx_tree] at hl₀_mem
        obtain ⟨hchain₀, hhead₀, hlast₀⟩ := ih x.2.root hx_step.lt hx_step.1 hl₀_mem
        have hlast_eq : l₀.getLast hchain₀.1 = x.2.root := by
          rwa [List.getLast?_eq_some_getLast hchain₀.1, Option.some.injEq] at hlast₀
        refine ⟨hchain₀.concat (hlast_eq ▸ hx_step), ?_, by simp⟩
        rwa [List.head?_append_of_ne_nil _ hchain₀.1]

/-- For every prime `p`, the primes in `(prattTree p).primeSet` are precisely the primes occurring
in the prime chains `(prattTree p).chains`. -/
theorem mem_primeSet_prattTree_iff_exists_mem_chains {p q : ℕ} :
    q ∈ (prattTree p).primeSet ↔ ∃ l ∈ (prattTree p).chains, q ∈ l :=
  PrattTree.mem_primeSet_iff.trans ((prattTree p).mem_primes_iff_exists_mem_chains q)

/-! ### General Pratt-tree decomposition of `U^k(ZMod n)` -/

/-- The Pratt prime closure of `n : ℕ`: the finite set of all primes occurring in the Lucas–Pratt
trees of the prime divisors of `n`. -/
@[expose]
def prattPrimeSet (n : ℕ) : Finset ℕ := n.primeFactors.biUnion fun p ↦ (prattTree p).primeSet

@[simp] theorem prattPrimeSet_zero : prattPrimeSet 0 = ∅ := by simp [prattPrimeSet]
@[simp] theorem prattPrimeSet_one : prattPrimeSet 1 = ∅ := by simp [prattPrimeSet]

/-- Membership characterization of `prattPrimeSet n` via `(prattTree p).primeSet`. -/
theorem mem_prattPrimeSet_iff {n q : ℕ} :
    q ∈ prattPrimeSet n ↔ ∃ p ∈ n.primeFactors, q ∈ (prattTree p).primeSet := Finset.mem_biUnion

/-- Every element of `prattPrimeSet n` is prime. -/
theorem prime_of_mem_prattPrimeSet {n q : ℕ} (hq : q ∈ prattPrimeSet n) : q.Prime := by
  obtain ⟨p, hp, hqp⟩ := mem_prattPrimeSet_iff.mp hq
  exact prime_of_mem_primeSet_prattTree (Nat.prime_of_mem_primeFactors hp) hqp

/-- Every prime factor of `n` belongs to `prattPrimeSet n`. -/
theorem primeFactors_subset_prattPrimeSet (n : ℕ) : n.primeFactors ⊆ prattPrimeSet n := fun p hp ↦
  mem_prattPrimeSet_iff.mpr ⟨p, hp, by simpa using (prattTree p).root_mem_primeSet⟩

/-- For prime `p`, `prattPrimeSet p` equals `(prattTree p).primeSet`. -/
theorem prattPrimeSet_prime {p : ℕ} (hp : p.Prime) : prattPrimeSet p = (prattTree p).primeSet := by
  simp [prattPrimeSet, hp.primeFactors]

/-- For prime `p` and `α ≠ 0`, `prattPrimeSet (p ^ α)` equals `(prattTree p).primeSet`. -/
theorem prattPrimeSet_prime_pow {p α : ℕ} (hp : p.Prime) (hα : α ≠ 0) :
    prattPrimeSet (p ^ α) = (prattTree p).primeSet := by
  simp [prattPrimeSet, Nat.primeFactors_prime_pow hα hp]

/-- Multiplicativity of `prattPrimeSet` for nonzero natural numbers `a` and `b`. -/
theorem prattPrimeSet_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    prattPrimeSet (a * b) = prattPrimeSet a ∪ prattPrimeSet b := by
  ext q; simp [prattPrimeSet, Nat.primeFactors_mul ha hb, or_and_right, exists_or]

/-- For every `n > 1`, the base prime `2` belongs to `prattPrimeSet n`. -/
theorem two_mem_prattPrimeSet_of_one_lt {n : ℕ} (hn : 1 < n) : 2 ∈ prattPrimeSet n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  exact mem_prattPrimeSet_iff.mpr ⟨p, hp,
    two_mem_primeSet_prattTree (Nat.prime_of_mem_primeFactors hp)⟩

/-- Odd-prime Pratt branching isomorphism: for an odd prime `p` and `i ≥ 1`, `U^i(ZMod p)` is
ring-isomorphic to `∏ q ∈ (p - 1).primeFactors, U^{i - 1}(ZMod (q ^ (p - 1).factorization q))`,
branching over the exact first-level `(exponent, subtree)` children of `prattTree p`. -/
theorem generalizedUnits_zmod_odd_prime_pratt_branch_ringEquiv {p i : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    Nonempty (GeneralizedUnits i (ZMod p) ≃+*
      ((q : (p - 1).primeFactors) →
        GeneralizedUnits (i - 1) (ZMod ((q : ℕ) ^ (p - 1).factorization q)))) := by
  have _ : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨e1⟩ := generalizedUnits_zmod_odd_prime_ringEquiv hp hp2 hi
  obtain ⟨e2⟩ := generalizedUnits_zmod_primeFactors_ringEquiv (i - 1) (p - 1)
  exact ⟨e1.trans e2⟩

private def finAddCasesPiRingEquiv {α : Type*} (G : α → Type u) [∀ x, Semiring (G x)]
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) :
    (((i : Fin n₁) → G (f₁ i)) × ((j : Fin n₂) → G (f₂ j))) ≃+*
      ((k : Fin (n₁ + n₂)) → G (Sum.elim f₁ f₂ (finSumFinEquiv.symm k))) :=
  let eSum : (((i : Fin n₁) → G (f₁ i)) × ((j : Fin n₂) → G (f₂ j))) ≃+*
      ((s : Fin n₁ ⊕ Fin n₂) → G (Sum.elim f₁ f₂ s)) :=
    { toFun := fun p s ↦ match s with | .inl i => p.1 i | .inr j => p.2 j
      invFun := fun g ↦ (fun i ↦ g (.inl i), fun j ↦ g (.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ by ext s; cases s <;> rfl
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext s; cases s <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext s; cases s <;> rfl }
  eSum.trans (RingEquiv.piCongrLeft (fun s ↦ G (Sum.elim f₁ f₂ s)) finSumFinEquiv.symm).symm

private abbrev PairFactorDecomp {α₁ α₂ : Type} (G₁ : α₁ → Type) (G₂ : α₂ → Type)
    [∀ x, Semiring (G₁ x)] [∀ y, Semiring (G₂ y)] (P₁ : α₁ → Prop) (P₂ : α₂ → Prop)
    (R : Type) [Semiring R] : Prop :=
  ∃ (r : ℕ) (f : Fin r → α₁) (s : ℕ) (g : Fin s → α₂),
    (∀ i, P₁ (f i)) ∧ (∀ j, P₂ (g j)) ∧
    Nonempty (R ≃+* (((i : Fin r) → G₁ (f i)) × ((j : Fin s) → G₂ (g j))))

private lemma fin_merge_pair_factors {α₁ α₂ : Type} (G₁ : α₁ → Type) (G₂ : α₂ → Type)
    [∀ x, Semiring (G₁ x)] [∀ y, Semiring (G₂ y)] {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
    {R₁ R₂ : Type} [Semiring R₁] [Semiring R₂]
    (h₁ : PairFactorDecomp G₁ G₂ P₁ P₂ R₁) (h₂ : PairFactorDecomp G₁ G₂ P₁ P₂ R₂) :
    PairFactorDecomp G₁ G₂ P₁ P₂ (R₁ × R₂) := by
  obtain ⟨r₁, f₁, s₁, g₁, hP₁₁, hP₂₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨r₂, f₂, s₂, g₂, hP₁₂, hP₂₂, ⟨e₂⟩⟩ := h₂
  let eSwap :
      ((((i : Fin r₁) → G₁ (f₁ i)) × ((j : Fin s₁) → G₂ (g₁ j))) ×
       (((i : Fin r₂) → G₁ (f₂ i)) × ((j : Fin s₂) → G₂ (g₂ j)))) ≃+*
      ((((i : Fin r₁) → G₁ (f₁ i)) × ((i : Fin r₂) → G₁ (f₂ i))) ×
       (((j : Fin s₁) → G₂ (g₁ j)) × ((j : Fin s₂) → G₂ (g₂ j)))) :=
    ⟨⟨fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩,
      fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ↦ ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
     fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let eL := finAddCasesPiRingEquiv G₁ f₁ f₂
  let eR := finAddCasesPiRingEquiv G₂ g₁ g₂
  refine ⟨r₁ + r₂, fun k ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm k),
    s₁ + s₂, fun k ↦ Sum.elim g₁ g₂ (finSumFinEquiv.symm k),
    fun i ↦ @Sum.casesOn _ _ (fun s ↦ P₁ (Sum.elim f₁ f₂ s)) (finSumFinEquiv.symm i) hP₁₁ hP₁₂,
    fun j ↦ @Sum.casesOn _ _ (fun s ↦ P₂ (Sum.elim g₁ g₂ s)) (finSumFinEquiv.symm j) hP₂₁ hP₂₂,
    ⟨(e₁.prodCongr e₂).trans (eSwap.trans (eL.prodCongr eR))⟩⟩

private lemma fin_merge_finite_pair_factors {ι : Type} [Finite ι] {α₁ α₂ : Type}
    (G₁ : α₁ → Type) (G₂ : α₂ → Type) [∀ x, Semiring (G₁ x)] [∀ y, Semiring (G₂ y)]
    (P₁ : α₁ → Prop) (P₂ : α₂ → Prop) (R : ι → Type) [∀ i, Semiring (R i)]
    (h : ∀ i : ι, PairFactorDecomp G₁ G₂ P₁ P₂ (R i)) :
    PairFactorDecomp G₁ G₂ P₁ P₂ ((i : ι) → R i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hFin : ∀ {m : ℕ} (S : Fin m → Type) [∀ i, Semiring (S i)],
      (∀ i : Fin m, PairFactorDecomp G₁ G₂ P₁ P₂ (S i)) →
      PairFactorDecomp G₁ G₂ P₁ P₂ ((i : Fin m) → S i) := by
    intro m; induction m with
    | zero =>
      intro S _ _
      have _ : Subsingleton ((i : Fin 0) → S i) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      have _ : Subsingleton (((a : Fin 0) → G₁ (Fin.elim0 a)) ×
          ((b : Fin 0) → G₂ (Fin.elim0 b))) :=
        ⟨fun _ _ ↦ Prod.ext (funext fun a ↦ Fin.elim0 a) (funext fun b ↦ Fin.elim0 b)⟩
      exact ⟨0, Fin.elim0, 0, Fin.elim0, fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b,
        ⟨ringEquivOfSubsingleton _ _⟩⟩
    | succ m ih =>
      intro S _ hS
      let eSplit : ((i : Fin (m + 1)) → S i) ≃+* S 0 × ((i : Fin m) → S i.succ) :=
        ⟨⟨fun g ↦ (g 0, fun i ↦ g i.succ), fun p i ↦ Fin.cases p.1 p.2 i,
          fun g ↦ by ext i; induction i using Fin.cases <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      obtain ⟨r, f, s, g, hP₁, hP₂, ⟨eRest⟩⟩ := fin_merge_pair_factors G₁ G₂ (hS 0)
        (ih (fun i ↦ S i.succ) (fun i ↦ hS i.succ))
      exact ⟨r, f, s, g, hP₁, hP₂, ⟨eSplit.trans eRest⟩⟩
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eσ := (RingEquiv.piCongrLeft (fun i ↦ R i) σ).symm
  obtain ⟨r, f, s, g, hP₁, hP₂, ⟨eFin⟩⟩ := hFin (fun j ↦ R (σ j)) (fun j ↦ h (σ j))
  exact ⟨r, f, s, g, hP₁, hP₂, ⟨eσ.trans eFin⟩⟩

private lemma fin_merge_finite_factors {ι : Type} [Finite ι] {α : Type} (G : α → Type)
    [∀ x, Semiring (G x)] (P : α → Prop) (R : ι → Type) [∀ i, Semiring (R i)]
    (h : ∀ i : ι, ∃ (r : ℕ) (f : Fin r → α),
      (∀ a, P (f a)) ∧ Nonempty (R i ≃+* ((a : Fin r) → G (f a)))) :
    ∃ (r : ℕ) (f : Fin r → α),
      (∀ a, P (f a)) ∧ Nonempty (((i : ι) → R i) ≃+* ((a : Fin r) → G (f a))) := by
  have hPair : ∀ i : ι, PairFactorDecomp G (fun _ : Unit ↦ PUnit) P (fun _ ↦ True)
      (R i) := fun i ↦ by
    obtain ⟨r, f, hP, ⟨ei⟩⟩ := h i
    have _ : Subsingleton ((_ : Fin 0) → PUnit) := ⟨fun _ _ ↦ funext fun _ ↦ rfl⟩
    exact ⟨r, f, 0, Fin.elim0, hP, fun _ ↦ trivial, ⟨ei.trans (RingEquiv.prodZeroRing _ _)⟩⟩
  obtain ⟨r, f, s, _, hP, _, ⟨e⟩⟩ :=
    fin_merge_finite_pair_factors G (fun _ : Unit ↦ PUnit) P (fun _ ↦ True) R hPair
  have _ : Subsingleton ((_ : Fin s) → PUnit) := ⟨fun _ _ ↦ funext fun _ ↦ rfl⟩
  exact ⟨r, f, hP, ⟨e.trans (RingEquiv.prodZeroRing _ _).symm⟩⟩

private abbrev dyadicFactorRing (x : ℕ × ℕ) : Type := GeneralizedUnits x.1 (ZMod (2 ^ x.2))
private abbrev cyclicPrimePowRing (x : ℕ × ℕ) : Type := ZMod (x.1 ^ x.2)

private lemma empty_dyadic_cyclic_factors (R : Type) [Semiring R] [Subsingleton R]
    {P₁ P₂ : ℕ × ℕ → Prop} : PairFactorDecomp dyadicFactorRing cyclicPrimePowRing P₁ P₂ R := by
  have _ : Subsingleton (((i : Fin 0) → dyadicFactorRing (Fin.elim0 i)) ×
      ((j : Fin 0) → cyclicPrimePowRing (Fin.elim0 j))) :=
    ⟨fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun j ↦ Fin.elim0 j)⟩
  exact ⟨0, Fin.elim0, 0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    ⟨ringEquivOfSubsingleton _ _⟩⟩

private lemma single_cyclic_pair_factor {R : Type} [Semiring R] {P₁ P₂ : ℕ × ℕ → Prop}
    (x : ℕ × ℕ) (hx : P₂ x) (e : R ≃+* cyclicPrimePowRing x) :
    PairFactorDecomp dyadicFactorRing cyclicPrimePowRing P₁ P₂ R := by
  have _ : Subsingleton ((i : Fin 0) → dyadicFactorRing (Fin.elim0 i)) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  let e' := e.trans ((RingEquiv.piUnique (fun _ : Fin 1 ↦ cyclicPrimePowRing x)).symm.trans
    ((RingEquiv.prodZeroRing _ ((i : Fin 0) → dyadicFactorRing (Fin.elim0 i))).trans
      RingEquiv.prodComm))
  exact ⟨0, Fin.elim0, 1, fun _ ↦ x, fun i ↦ Fin.elim0 i, fun _ ↦ hx, ⟨e'⟩⟩

/-- Reduction of `U^k(ZMod (p ^ α))` to a finite product of dyadic generalized unit rings
`U^m(ZMod (2 ^ a))` (`m ≥ 1`) together with cyclic prime-power rings `ZMod (q ^ e)` whose primes
`q` lie in `(prattTree p).primeSet` (with `q.Prime` and `1 ≤ e`). -/
theorem generalizedUnits_zmod_prime_pow_dyadic_cyclic_ringEquiv {p : ℕ} (hp : p.Prime) :
    ∀ (α k : ℕ),
      ∃ (r₁ r₂ : ℕ) (m a : Fin r₁ → ℕ) (q e : Fin r₂ → ℕ),
        (∀ i, 1 ≤ m i) ∧
        (∀ j, (q j).Prime ∧ 1 ≤ e j ∧ q j ∈ (prattTree p).primeSet) ∧
        Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
          (((i : Fin r₁) → GeneralizedUnits (m i) (ZMod (2 ^ a i))) ×
           ((j : Fin r₂) → ZMod (q j ^ e j)))) := by
  classical
  have hAux : ∀ p : ℕ, p.Prime → ∀ α k : ℕ,
      PairFactorDecomp dyadicFactorRing cyclicPrimePowRing (fun x ↦ 1 ≤ x.1)
        (fun x ↦ x.1.Prime ∧ 1 ≤ x.2 ∧ x.1 ∈ (prattTree p).primeSet)
        (GeneralizedUnits k (ZMod (p ^ α))) := by
    intro p hp; induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro α k
      let P₁ : ℕ × ℕ → Prop := fun x ↦ 1 ≤ x.1
      let P₂ : ℕ × ℕ → Prop := fun x ↦ x.1.Prime ∧ 1 ≤ x.2 ∧ x.1 ∈ (prattTree p).primeSet
      by_cases hα0 : α = 0
      · subst hα0
        have _ : Subsingleton (GeneralizedUnits k (ZMod (p ^ 0))) := by
          rw [pow_zero]; exact generalizedUnits_zmod_one_subsingleton k
        exact empty_dyadic_cyclic_factors (GeneralizedUnits k (ZMod (p ^ 0)))
      · by_cases hk0 : k = 0
        · subst hk0
          exact single_cyclic_pair_factor (p, α)
            ⟨hp, Nat.pos_of_ne_zero hα0, by simpa using (prattTree p).root_mem_primeSet⟩
            (generalizedUnitsZeroRingEquiv (ZMod (p ^ α)))
        · by_cases hp2 : p = 2
          · subst hp2
            have _ : Subsingleton ((j : Fin 0) → cyclicPrimePowRing (Fin.elim0 j)) :=
              ⟨fun _ _ ↦ funext fun j ↦ Fin.elim0 j⟩
            let e2 := (RingEquiv.piUnique (fun _ : Fin 1 ↦ dyadicFactorRing (k, α))).symm.trans
              (RingEquiv.prodZeroRing _ ((j : Fin 0) → cyclicPrimePowRing (Fin.elim0 j)))
            exact ⟨1, fun _ ↦ (k, α), 0, Fin.elim0, fun _ ↦ Nat.pos_of_ne_zero hk0,
              fun j ↦ Fin.elim0 j, ⟨e2⟩⟩
          · have hp_gt2 : 2 < p := by have := hp.two_le; omega
            have hstep : ∀ i : ℕ, 1 ≤ i →
                PairFactorDecomp dyadicFactorRing cyclicPrimePowRing P₁ P₂
                  (GeneralizedUnits i (ZMod p)) := fun i hi ↦ by
              obtain ⟨eBranch⟩ := generalizedUnits_zmod_odd_prime_pratt_branch_ringEquiv hp hp2 hi
              have hq : ∀ q : (p - 1).primeFactors,
                  PairFactorDecomp dyadicFactorRing cyclicPrimePowRing P₁ P₂
                    (GeneralizedUnits (i - 1)
                      (ZMod ((q : ℕ) ^ (p - 1).factorization q))) := fun ⟨q, hq_mem⟩ ↦ by
                have hstep_q : IsPrattStep q p := (isPrattStep_iff_mem_primeFactors hp).mpr hq_mem
                obtain ⟨r₁, f₁, r₂, f₂, hm, hq', ⟨eq⟩⟩ :=
                  ih q hstep_q.lt hstep_q.1 ((p - 1).factorization q) (i - 1)
                exact ⟨r₁, f₁, r₂, f₂, hm, fun b ↦ ⟨(hq' b).1, (hq' b).2.1,
                  primeSet_prattTree_subset_of_mem_primeFactors hp_gt2 hq_mem (hq' b).2.2⟩, ⟨eq⟩⟩
              obtain ⟨r₁, f₁, r₂, f₂, hm, hq', ⟨eFin⟩⟩ :=
                fin_merge_finite_pair_factors dyadicFactorRing cyclicPrimePowRing P₁ P₂
                  (fun q : (p - 1).primeFactors ↦
                    GeneralizedUnits (i - 1) (ZMod ((q : ℕ) ^ (p - 1).factorization q))) hq
              exact ⟨r₁, f₁, r₂, f₂, hm, hq', ⟨eBranch.trans eFin⟩⟩
            rcases le_or_gt k α with hkα | hαk
            · obtain ⟨eGe⟩ := generalizedUnits_zmod_odd_prime_pow_of_ge hp hp2 hkα
              obtain ⟨r₁, f₁, r₂, f₂, hm₁, hq₁, ⟨eFin⟩⟩ :=
                fin_merge_finite_pair_factors dyadicFactorRing cyclicPrimePowRing P₁ P₂
                  (fun j : Fin k ↦ GeneralizedUnits (k - j.val) (ZMod p))
                  (fun j ↦ hstep (k - j.val) (by omega))
              have hTail : PairFactorDecomp dyadicFactorRing cyclicPrimePowRing P₁ P₂
                  (ZMod (p ^ (α - k))) := by
                by_cases hdiff : α - k = 0
                · rw [hdiff, pow_zero]; exact empty_dyadic_cyclic_factors (ZMod 1)
                · exact single_cyclic_pair_factor (p, α - k)
                    ⟨hp, Nat.pos_of_ne_zero hdiff, by simpa using (prattTree p).root_mem_primeSet⟩
                    (RingEquiv.refl _)
              obtain ⟨r₁', f₁', r₂', f₂', hm', hq', ⟨eProd⟩⟩ :=
                fin_merge_pair_factors dyadicFactorRing cyclicPrimePowRing
                  ⟨r₁, f₁, r₂, f₂, hm₁, hq₁, ⟨eFin⟩⟩ hTail
              exact ⟨r₁', f₁', r₂', f₂', hm', hq', ⟨eGe.trans eProd⟩⟩
            · obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
              obtain ⟨r₁, f₁, r₂, f₂, hm₁, hq₁, ⟨eFin⟩⟩ :=
                fin_merge_finite_pair_factors dyadicFactorRing cyclicPrimePowRing P₁ P₂
                  (fun j : Fin α ↦ GeneralizedUnits (k - j.val) (ZMod p))
                  (fun j ↦ hstep (k - j.val) (by omega))
              exact ⟨r₁, f₁, r₂, f₂, hm₁, hq₁, ⟨eLt.trans eFin⟩⟩
  intro α k
  obtain ⟨r₁, f₁, r₂, f₂, hm, hq, ⟨e⟩⟩ := hAux p hp α k
  exact ⟨r₁, r₂, fun i ↦ (f₁ i).1, fun i ↦ (f₁ i).2, fun j ↦ (f₂ j).1, fun j ↦ (f₂ j).2,
    hm, hq, ⟨e⟩⟩

/-- Complete cyclic decomposition of a dyadic generalized unit ring `U^m(ZMod (2 ^ a))` (`m ≥ 1`)
into prime-power cyclic rings `ZMod (2 ^ e)` with `1 ≤ e`. -/
theorem generalizedUnits_zmod_two_pow_cyclic_ringEquiv {m a : ℕ} (hm : 1 ≤ m) :
    ∃ (r : ℕ) (e : Fin r → ℕ),
      (∀ i, 1 ≤ e i) ∧
      Nonempty (GeneralizedUnits m (ZMod (2 ^ a)) ≃+* ((i : Fin r) → ZMod (2 ^ e i))) := by
  rcases lt_trichotomy a (2 * m) with hlt | heq | hgt
  · have _ : Subsingleton (GeneralizedUnits m (ZMod (2 ^ a))) :=
      subsingleton_generalizedUnits_zmod_two_pow_of_lt hlt
    have _ : Subsingleton ((i : Fin 0) → ZMod (2 ^ Fin.elim0 i)) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨ringEquivOfSubsingleton _ _⟩⟩
  · obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_eq hm heq
    let e' : GeneralizedUnits m (ZMod (2 ^ a)) ≃+* ((_ : Fin 1) → ZMod (2 ^ 1)) :=
      e.trans ((ZMod.ringEquivCongr (pow_one 2).symm).trans
        (RingEquiv.piUnique (fun _ : Fin 1 ↦ ZMod (2 ^ 1))).symm)
    exact ⟨1, fun _ ↦ 1, fun _ ↦ le_rfl, ⟨e'⟩⟩
  · obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_gt hm hgt
    let f₁ : Fin 1 → ℕ := fun _ ↦ 1
    let f₂ : Fin 1 → ℕ := fun _ ↦ a - 2 * m
    let eL : ZMod 2 ≃+* ((i : Fin 1) → ZMod (2 ^ f₁ i)) :=
      (ZMod.ringEquivCongr (pow_one 2).symm).trans
        (RingEquiv.piUnique (fun i : Fin 1 ↦ ZMod (2 ^ f₁ i))).symm
    let eR : ZMod (2 ^ (a - 2 * m)) ≃+* ((j : Fin 1) → ZMod (2 ^ f₂ j)) :=
      (RingEquiv.piUnique (fun j : Fin 1 ↦ ZMod (2 ^ f₂ j))).symm
    refine ⟨1 + 1, fun k ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm k), fun k ↦ ?_,
      ⟨e.trans ((eL.prodCongr eR).trans (finAddCasesPiRingEquiv (fun x ↦ ZMod (2 ^ x)) f₁ f₂))⟩⟩
    dsimp only; rcases finSumFinEquiv.symm k with _ | _ <;> dsimp [f₁, f₂] <;> omega

/-- Complete cyclic prime-power decomposition of `U^k(ZMod (p ^ α))`: every factor `ZMod (q ^ e)`
uses a prime `q ∈ (prattTree p).primeSet` with `1 ≤ e`. -/
theorem generalizedUnits_zmod_prime_pow_pratt_cyclic_ringEquiv {p : ℕ} (hp : p.Prime)
    (α k : ℕ) :
    ∃ (r : ℕ) (q e : Fin r → ℕ),
      (∀ i, (q i).Prime ∧ 1 ≤ e i ∧ q i ∈ (prattTree p).primeSet) ∧
      Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* ((i : Fin r) → ZMod (q i ^ e i))) := by
  classical
  obtain ⟨r₁, r₂, m, a, q', e', hm, hq', ⟨eSplit⟩⟩ :=
    generalizedUnits_zmod_prime_pow_dyadic_cyclic_ringEquiv hp α k
  let P : ℕ × ℕ → Prop := fun x ↦ x.1.Prime ∧ 1 ≤ x.2 ∧ x.1 ∈ (prattTree p).primeSet
  have hDyadic : ∀ i : Fin r₁, ∃ (s : ℕ) (f : Fin s → ℕ × ℕ), (∀ j, P (f j)) ∧
      Nonempty (GeneralizedUnits (m i) (ZMod (2 ^ a i)) ≃+*
        ((j : Fin s) → cyclicPrimePowRing (f j))) := fun i ↦ by
    obtain ⟨s, eD, heD, ⟨eDi⟩⟩ := generalizedUnits_zmod_two_pow_cyclic_ringEquiv (a := a i) (hm i)
    exact ⟨s, fun j ↦ (2, eD j),
      fun j ↦ ⟨Nat.prime_two, heD j, two_mem_primeSet_prattTree hp⟩, ⟨eDi⟩⟩
  obtain ⟨s₁, f₁, hP₁, ⟨eFin₁⟩⟩ := fin_merge_finite_factors cyclicPrimePowRing P
    (fun i : Fin r₁ ↦ GeneralizedUnits (m i) (ZMod (2 ^ a i))) hDyadic
  let f₂ : Fin r₂ → ℕ × ℕ := fun j ↦ (q' j, e' j)
  refine ⟨s₁ + r₂, fun k ↦ (Sum.elim f₁ f₂ (finSumFinEquiv.symm k)).1,
    fun k ↦ (Sum.elim f₁ f₂ (finSumFinEquiv.symm k)).2, fun k ↦ ?_,
    ⟨eSplit.trans ((eFin₁.prodCongr (RingEquiv.refl _)).trans
      (finAddCasesPiRingEquiv cyclicPrimePowRing f₁ f₂))⟩⟩
  dsimp only; rcases h : finSumFinEquiv.symm k with i | j
  · exact hP₁ i
  · exact hq' j

/-- Complete Pratt-tree cyclic decomposition of `U^k(ZMod n)` (`n ≠ 0`): for every `k : ℕ`,
`U^k(ZMod n)` is ring-isomorphic to a finite product `∏ i : Fin r, ZMod (q i ^ e i)` of cyclic
prime-power rings where every prime `q i` belongs to `prattPrimeSet n` and `1 ≤ e i`. -/
theorem generalizedUnits_zmod_prattPrimeSet_cyclic_ringEquiv (k n : ℕ) [NeZero n] :
    ∃ (r : ℕ) (q e : Fin r → ℕ),
      (∀ i, (q i).Prime ∧ 1 ≤ e i ∧ q i ∈ prattPrimeSet n) ∧
      Nonempty (GeneralizedUnits k (ZMod n) ≃+* ((i : Fin r) → ZMod (q i ^ e i))) := by
  classical
  obtain ⟨eFactors⟩ := generalizedUnits_zmod_primeFactors_ringEquiv k n
  let P : ℕ × ℕ → Prop := fun x ↦ x.1.Prime ∧ 1 ≤ x.2 ∧ x.1 ∈ prattPrimeSet n
  have hP : ∀ p : n.primeFactors, ∃ (r : ℕ) (f : Fin r → ℕ × ℕ), (∀ i, P (f i)) ∧
      Nonempty (GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p)) ≃+*
        ((i : Fin r) → cyclicPrimePowRing (f i))) := fun ⟨p, hp_mem⟩ ↦ by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨r, q, e, hq, ⟨ep⟩⟩ :=
      generalizedUnits_zmod_prime_pow_pratt_cyclic_ringEquiv hp (n.factorization p) k
    exact ⟨r, fun i ↦ (q i, e i),
      fun i ↦ ⟨(hq i).1, (hq i).2.1, mem_prattPrimeSet_iff.mpr ⟨p, hp_mem, (hq i).2.2⟩⟩, ⟨ep⟩⟩
  obtain ⟨r, f, hF, ⟨eFin⟩⟩ := fin_merge_finite_factors cyclicPrimePowRing P
    (fun p : n.primeFactors ↦ GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p))) hP
  exact ⟨r, fun i ↦ (f i).1, fun i ↦ (f i).2, hF, ⟨eFactors.trans eFin⟩⟩

private lemma exists_dvd_of_prime_dvd_prod {ι : Type*} {s : Finset ι} {q : ℕ} (hq : q.Prime)
    {g : ι → ℕ} (hdvd : q ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, q ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact False.elim (hq.not_dvd_one hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, his, hqi⟩ := ih hqs; exact ⟨i, Finset.mem_insert_of_mem his, hqi⟩

private lemma natCard_pi_zmod_pow {r : ℕ} {q e : Fin r → ℕ} (hq : ∀ i, (q i).Prime) :
    Nat.card ((j : Fin r) → ZMod (q j ^ e j)) = ∏ j : Fin r, q j ^ e j := by
  rw [Nat.card_pi]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have _ : NeZero (q j ^ e j) := ⟨pow_ne_zero _ (hq j).ne_zero⟩
  exact Nat.card_zmod (q j ^ e j)

private lemma natCard_generalizedUnits_dvd_prime_pow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (k : ℕ) :
    Nat.card (GeneralizedUnits k (ZMod p)) ∣ Nat.card (GeneralizedUnits k (ZMod (p ^ α))) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk0 : k = 0
    · subst hk0; change Nat.card (ZMod 2) ∣ Nat.card (ZMod (2 ^ α))
      have _ : NeZero (2 ^ α) := ⟨pow_ne_zero _ (by omega)⟩
      rw [Nat.card_zmod, Nat.card_zmod]; exact dvd_pow_self 2 (by omega)
    · have _ := generalizedUnits_zmod_two_subsingleton (Nat.pos_of_ne_zero hk0)
      rw [Nat.card_unique]; exact one_dvd _
  · rcases le_or_gt k α with hkα | hαk
    · obtain ⟨eGe⟩ := generalizedUnits_zmod_odd_prime_pow_of_ge hp hp2 hkα
      by_cases hk0 : k = 0
      · subst hk0; change Nat.card (ZMod p) ∣ Nat.card (ZMod (p ^ α))
        have _ : NeZero p := ⟨hp.ne_zero⟩
        have _ : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
        rw [Nat.card_zmod, Nat.card_zmod]; exact dvd_pow_self p (by omega)
      · rw [Nat.card_congr eGe.toEquiv, Nat.card_prod, Nat.card_pi]
        have hzero : (⟨0, Nat.pos_of_ne_zero hk0⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
        have hfac : Nat.card (GeneralizedUnits k (ZMod p)) ∣
            ∏ j : Fin k, Nat.card (GeneralizedUnits (k - j.val) (ZMod p)) := by
          simpa using Finset.dvd_prod_of_mem
            (fun j : Fin k ↦ Nat.card (GeneralizedUnits (k - j.val) (ZMod p))) hzero
        exact dvd_mul_of_dvd_left hfac _
    · obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
      rw [Nat.card_congr eLt.toEquiv, Nat.card_pi]
      have hzero : (⟨0, hα⟩ : Fin α) ∈ Finset.univ := Finset.mem_univ _
      simpa using Finset.dvd_prod_of_mem
        (fun j : Fin α ↦ Nat.card (GeneralizedUnits (k - j.val) (ZMod p))) hzero

/-- Converse prime-support property: whenever `U^k(ZMod n)` decomposes into a finite product of
nontrivial cyclic prime-power rings `∏ i, ZMod (q i ^ e i)`, every prime `q i` belongs to
`prattPrimeSet n`. -/
theorem mem_prattPrimeSet_of_prime_pow_cyclic_ringEquiv {k n r : ℕ} [NeZero n]
    {q e : Fin r → ℕ} (hq : ∀ i, (q i).Prime) (he : ∀ i, 1 ≤ e i)
    (eRing : GeneralizedUnits k (ZMod n) ≃+* ((i : Fin r) → ZMod (q i ^ e i))) (i : Fin r) :
    q i ∈ prattPrimeSet n := by
  classical
  obtain ⟨r₀, q₀, e₀, hq₀, ⟨e₀Ring⟩⟩ := generalizedUnits_zmod_prattPrimeSet_cyclic_ringEquiv k n
  have hCardEq : ∏ j : Fin r, q j ^ e j = ∏ j : Fin r₀, q₀ j ^ e₀ j := by
    rw [← natCard_pi_zmod_pow hq, ← natCard_pi_zmod_pow (fun j ↦ (hq₀ j).1),
      ← Nat.card_congr eRing.toEquiv, Nat.card_congr e₀Ring.toEquiv]
  have hdvd : q i ∣ ∏ j : Fin r₀, q₀ j ^ e₀ j := by
    rw [← hCardEq]
    exact dvd_trans (dvd_pow_self (q i) (Nat.ne_of_gt (he i)))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨j, -, hj⟩ := exists_dvd_of_prime_dvd_prod (hq i) hdvd
  exact ((Nat.prime_dvd_prime_iff_eq (hq i) (hq₀ j).1).mp ((hq i).dvd_of_dvd_pow hj)) ▸ (hq₀ j).2.2

/-- Every prime in `(prattTree p).primeSet` divides `|U^k(ZMod p)|` for some `k` (provided `p` is
prime). -/
theorem exists_dvd_natCard_generalizedUnits_of_mem_primeSet_prattTree {p q : ℕ} (hp : p.Prime)
    (hq : q ∈ (prattTree p).primeSet) :
    ∃ k : ℕ, q ∣ Nat.card (GeneralizedUnits k (ZMod p)) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp2 : p = 2
    · subst hp2; rw [primeSet_prattTree_two, Finset.mem_singleton] at hq; subst hq
      exact ⟨0, by change 2 ∣ Nat.card (ZMod 2); rw [Nat.card_zmod]⟩
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      rw [primeSet_prattTree_of_two_lt hp_gt2, Finset.mem_insert, Finset.mem_biUnion] at hq
      rcases hq with rfl | ⟨r, hr_mem, hqr⟩
      · exact ⟨0, by change q ∣ Nat.card (ZMod q); rw [Nat.card_zmod]⟩
      · have hstep : IsPrattStep r p := (isPrattStep_iff_mem_primeFactors hp).mpr hr_mem
        obtain ⟨k, hk⟩ := ih r hstep.lt hstep.1 hqr
        refine ⟨k + 1, ?_⟩
        obtain ⟨e⟩ :=
          generalizedUnits_zmod_odd_prime_ringEquiv hp hp2 (k := k + 1) (Nat.le_add_left 1 k)
        rw [Nat.card_congr e.toEquiv]; change q ∣ Nat.card (GeneralizedUnits k (ZMod (p - 1)))
        have _ : NeZero (p - 1) := ⟨by omega⟩
        obtain ⟨ePi⟩ := generalizedUnits_zmod_primeFactors_ringEquiv k (p - 1)
        rw [Nat.card_congr ePi.toEquiv, Nat.card_pi]
        let rIdx : (p - 1).primeFactors := ⟨r, hr_mem⟩
        have hr_pos := hstep.1.factorization_pos_of_dvd (by omega) hstep.2.2
        exact dvd_trans (dvd_trans hk (natCard_generalizedUnits_dvd_prime_pow hstep.1 hr_pos k))
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ rIdx))

/-- Exact characterization of `prattPrimeSet n` (`n ≠ 0`): `q ∈ prattPrimeSet n` if and only if
`q` is prime and divides `|U^k(ZMod n)|` for some `k : ℕ`. -/
theorem mem_prattPrimeSet_iff_exists_dvd_natCard_generalizedUnits {n q : ℕ} [NeZero n] :
    q ∈ prattPrimeSet n ↔ q.Prime ∧ ∃ k : ℕ, q ∣ Nat.card (GeneralizedUnits k (ZMod n)) := by
  refine ⟨fun hq ↦ ⟨prime_of_mem_prattPrimeSet hq, ?_⟩, ?_⟩
  · obtain ⟨p, hp_mem, hqp⟩ := mem_prattPrimeSet_iff.mp hq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨k, hk⟩ := exists_dvd_natCard_generalizedUnits_of_mem_primeSet_prattTree hp hqp
    refine ⟨k, ?_⟩
    obtain ⟨eFactors⟩ := generalizedUnits_zmod_primeFactors_ringEquiv k n
    rw [Nat.card_congr eFactors.toEquiv, Nat.card_pi]
    let pIdx : n.primeFactors := ⟨p, hp_mem⟩
    have hp_pos := hp.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp_mem)
    exact dvd_trans (dvd_trans hk (natCard_generalizedUnits_dvd_prime_pow hp hp_pos k))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ pIdx))
  · rintro ⟨hq, k, hk⟩
    obtain ⟨r, q₀, e₀, hq₀, ⟨eRing⟩⟩ := generalizedUnits_zmod_prattPrimeSet_cyclic_ringEquiv k n
    rw [Nat.card_congr eRing.toEquiv, natCard_pi_zmod_pow (fun i ↦ (hq₀ i).1)] at hk
    obtain ⟨i, -, hi⟩ := exists_dvd_of_prime_dvd_prod hq hk
    exact ((Nat.prime_dvd_prime_iff_eq hq (hq₀ i).1).mp (hq.dvd_of_dvd_pow hi)) ▸ (hq₀ i).2.2

end Papers.arxiv_2101_00103
