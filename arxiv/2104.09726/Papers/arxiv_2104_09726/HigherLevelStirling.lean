module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.Twelvefold

import Mathlib.GroupTheory.Perm.Option
import TauCeti.Order.Partition.Finpartition

/-!
# Higher-Level Stirling Numbers: Combinatorial and Algebraic Foundations

This module formalizes Section 1 of Takao Komatsu, *Stirling numbers with level $2$ and
poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`): the combinatorial definitions of the
Stirling numbers of the first and second kinds with level $s$ via $s$-tuples of permutations with
common cycle minima and $s$-tuples of set partitions with common block minima, their algebraic
recurrence definitions, $s = 1$ specializations to classical Stirling numbers, and the bijective
proofs identifying the combinatorial counts with the recursive definitions for all $s \ge 1$.

## Main declarations

- `cycleMinFinset`, `card_cycleMinFinset`: the finset of minimum elements
  of the cycles of a permutation on a finite linearly ordered type.
- `blockMinFinset`, `card_blockMinFinset`: the finset of minimum
  elements of the blocks of a finite set partition in a linear order.
- `stirlingFirstLevel`, `stirlingFirstLevelComb`,
  `stirlingFirstLevelComb_eq_stirlingFirstLevel`: recursive and combinatorial cycle-minima
  definitions of $\genfrac{[}{]}{0pt}{}{n}{k}_s$ and their bijective equivalence for $s \ge 1$.
- `stirlingSecondLevel`, `stirlingSecondLevelComb`,
  `stirlingSecondLevelComb_eq_stirlingSecondLevel`: recursive and combinatorial block-minima
  definitions of $\genfrac{\{}{\}}{0pt}{}{n}{k}_s$ and their bijective equivalence for $s \ge 1$.
- `stirlingFirstLevel_one_left`, `stirlingSecondLevel_one_left`: recursive specializations at
  level $s = 1$ to `Nat.stirlingFirst` and `Nat.stirlingSecond`.
- `stirlingFirstLevelComb_one_left`, `stirlingFirstLevelComb_one_eq_natCard`,
  `stirlingFirstLevelComb_one_eq_card_filter`, `stirlingSecondLevelComb_one_left`,
  `stirlingSecondLevelComb_one_eq_card_filter`: combinatorial $s = 1$ specializations to
  `Nat.stirlingFirst`, `Nat.stirlingSecond`, cycle counts of permutations, and block counts of
  set partitions.

## Source correspondence

- `main.tex`, Section 1 (lines 74–135): combinatorial definitions,
  recurrence relations, and $s = 1$ specializations.

## Formalization Notes

None in the statements formalized in this module.
-/

@[expose] public section

open Finset Nat

namespace Papers.arxiv_2104_09726

/-! ### Cycle-minima and block-minima finsets -/


section CycleMin

open Equiv.Perm

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The finset of minimum elements of the cycles (`SameCycle` orbits) of a permutation `σ` on a
finite linearly ordered type `α`. -/
noncomputable def cycleMinFinset (σ : Equiv.Perm α) : Finset α :=
  @Finset.filter α (fun x ↦ ∀ y : α, σ.SameCycle x y → x ≤ y)
    (Classical.decPred _) Finset.univ

/-- Definitional characterization of `cycleMinFinset`. -/
theorem cycleMinFinset_def (σ : Equiv.Perm α) :
    (cycleMinFinset σ) =
      @Finset.filter α (fun x ↦ ∀ y : α, σ.SameCycle x y → x ≤ y)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `(cycleMinFinset σ)`: `x` is the least element of its `σ`-cycle. -/
@[simp, grind =]
theorem mem_cycleMinFinset {σ : Equiv.Perm α} {x : α} :
    x ∈ (cycleMinFinset σ) ↔ ∀ y : α, σ.SameCycle x y → x ≤ y := by
  rw [cycleMinFinset_def]
  exact (@Finset.mem_filter α (fun z ↦ ∀ y : α, σ.SameCycle z y → z ≤ y)
    (Classical.decPred _) Finset.univ x).trans (by simp)

private noncomputable def cycleMinEquivOrbitQuotient (σ : Equiv.Perm α) :
    {x : α // x ∈ (cycleMinFinset σ)} ≃ Quotient (SameCycle.setoid σ) := by
  refine Equiv.ofBijective (fun x ↦ Quotient.mk (SameCycle.setoid σ) x.1) ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hsc : σ.SameCycle x y := Quotient.exact hxy
    exact Subtype.ext (le_antisymm (mem_cycleMinFinset.1 hx y hsc)
      (mem_cycleMinFinset.1 hy x hsc.symm))
  · intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    classical
    let S : Finset α := Finset.univ.filter fun y ↦ σ.SameCycle x y
    have hS : S.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, SameCycle.refl σ x⟩⟩
    let m := S.min' hS
    have hmS : m ∈ S := Finset.min'_mem S hS
    have hxm : σ.SameCycle x m := (Finset.mem_filter.1 hmS).2
    refine ⟨⟨m, mem_cycleMinFinset.2 fun y hmy ↦ ?_⟩, Quotient.sound hxm.symm⟩
    exact S.min'_le y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hxm.trans hmy⟩)

/-- The cardinality of `(cycleMinFinset σ)` equals `TauCeti.orbitCount σ`. -/
theorem card_cycleMinFinset (σ : Equiv.Perm α) :
    #(cycleMinFinset σ) = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def, ← Nat.card_congr (cycleMinEquivOrbitQuotient σ),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end CycleMin



section BlockMin

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- The finset of minimum elements of the nonempty blocks of `P : Finpartition s`. -/
noncomputable def blockMinFinset (P : Finpartition s) : Finset α :=
  @Finset.filter α (fun x ↦ ∀ y ∈ P.part x, x ≤ y) (Classical.decPred _) s

/-- Definitional characterization of `blockMinFinset`. -/
theorem blockMinFinset_def (P : Finpartition s) :
    (blockMinFinset P) =
      @Finset.filter α (fun x ↦ ∀ y ∈ P.part x, x ≤ y) (Classical.decPred _) s :=
  rfl

/-- Membership in `(blockMinFinset P)`: `x ∈ s` and `x` is the least element of `P.part x`. -/
@[simp, grind =]
theorem mem_blockMinFinset {P : Finpartition s} {x : α} :
    x ∈ (blockMinFinset P) ↔ x ∈ s ∧ ∀ y ∈ P.part x, x ≤ y := by
  rw [blockMinFinset_def]
  exact @Finset.mem_filter α (fun z ↦ ∀ y ∈ P.part z, z ≤ y) (Classical.decPred _) s x

/-- The cardinality of `(blockMinFinset P)` equals `#P.parts`. -/
theorem card_blockMinFinset (P : Finpartition s) : #(blockMinFinset P) = #P.parts := by
  classical
  rw [← P.card_filter_forall_mem_part_ge]
  congr 1
  ext x
  simp [mem_blockMinFinset]

end BlockMin


/-! ### Higher-level Stirling numbers: algebraic and combinatorial definitions -/


/-- Algebraic Stirling number of the first kind with level `s`,
$\genfrac{[}{]}{0pt}{}{n}{k}_s$, defined recursively by $\genfrac{[}{]}{0pt}{}{0}{0}_s = 1$,
$\genfrac{[}{]}{0pt}{}{0}{k+1}_s = \genfrac{[}{]}{0pt}{}{n+1}{0}_s = 0$, and
$\genfrac{[}{]}{0pt}{}{n+1}{k+1}_s = \genfrac{[}{]}{0pt}{}{n}{k}_s +
n^s \genfrac{[}{]}{0pt}{}{n}{k+1}_s$. -/
def stirlingFirstLevel (s : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirlingFirstLevel s n k + n ^ s * stirlingFirstLevel s n (k + 1)

/-- Pattern-matching unfolding of `stirlingFirstLevel`. -/
theorem stirlingFirstLevel_def (s n k : ℕ) :
    stirlingFirstLevel s n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 => stirlingFirstLevel s n k + n ^ s * stirlingFirstLevel s n (k + 1) := by
  cases n <;> cases k <;> rfl

@[simp, grind =]
theorem stirlingFirstLevel_zero_zero (s : ℕ) : stirlingFirstLevel s 0 0 = 1 := rfl

@[simp, grind =]
theorem stirlingFirstLevel_zero_succ (s k : ℕ) : stirlingFirstLevel s 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingFirstLevel_succ_zero (s n : ℕ) : stirlingFirstLevel s (n + 1) 0 = 0 := rfl

@[simp, grind =]
theorem stirlingFirstLevel_succ_succ (s n k : ℕ) :
    stirlingFirstLevel s (n + 1) (k + 1) =
      stirlingFirstLevel s n k + n ^ s * stirlingFirstLevel s n (k + 1) := rfl

/-- Vanishing above the main diagonal: $\genfrac{[}{]}{0pt}{}{n}{k}_s = 0$ for $n < k$. -/
theorem stirlingFirstLevel_eq_zero_of_lt {s n k : ℕ} (h : n < k) :
    stirlingFirstLevel s n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [stirlingFirstLevel_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Main-diagonal evaluation $\genfrac{[}{]}{0pt}{}{n}{n}_s = 1$. -/
@[simp, grind =]
theorem stirlingFirstLevel_self (s n : ℕ) : stirlingFirstLevel s n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingFirstLevel_succ_succ, ih, stirlingFirstLevel_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

/-- First-column evaluation $\genfrac{[}{]}{0pt}{}{n + 1}{1}_s = (n!)^s$. -/
theorem stirlingFirstLevel_one_right (s n : ℕ) :
    stirlingFirstLevel s (n + 1) 1 = (n.factorial) ^ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stirlingFirstLevel_succ_succ, stirlingFirstLevel_succ_zero, zero_add, ih,
      Nat.factorial_succ, mul_pow]

/-- At level $s = 1$, $\genfrac{[}{]}{0pt}{}{n}{k}_1$ agrees with `Nat.stirlingFirst n k`. -/
@[simp, grind =]
theorem stirlingFirstLevel_one_left (n k : ℕ) :
    stirlingFirstLevel 1 n k = n.stirlingFirst k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingFirstLevel_succ_succ, Nat.stirlingFirst_succ_succ, ih k, ih (k + 1), pow_one]
      ring

/-- Algebraic Stirling number of the second kind with level `s`,
$\genfrac{\{}{\}}{0pt}{}{n}{k}_s$, defined recursively by $\genfrac{\{}{\}}{0pt}{}{0}{0}_s = 1$,
$\genfrac{\{}{\}}{0pt}{}{0}{k+1}_s = \genfrac{\{}{\}}{0pt}{}{n+1}{0}_s = 0$, and
$\genfrac{\{}{\}}{0pt}{}{n+1}{k+1}_s = \genfrac{\{}{\}}{0pt}{}{n}{k}_s +
(k+1)^s \genfrac{\{}{\}}{0pt}{}{n}{k+1}_s$. -/
def stirlingSecondLevel (s : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirlingSecondLevel s n k + (k + 1) ^ s * stirlingSecondLevel s n (k + 1)

/-- Pattern-matching unfolding of `stirlingSecondLevel`. -/
theorem stirlingSecondLevel_def (s n k : ℕ) :
    stirlingSecondLevel s n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        stirlingSecondLevel s n k + (k + 1) ^ s * stirlingSecondLevel s n (k + 1) := by
  cases n <;> cases k <;> rfl

@[simp, grind =]
theorem stirlingSecondLevel_zero_zero (s : ℕ) : stirlingSecondLevel s 0 0 = 1 := rfl

@[simp, grind =]
theorem stirlingSecondLevel_zero_succ (s k : ℕ) : stirlingSecondLevel s 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingSecondLevel_succ_zero (s n : ℕ) : stirlingSecondLevel s (n + 1) 0 = 0 := rfl

@[simp, grind =]
theorem stirlingSecondLevel_succ_succ (s n k : ℕ) :
    stirlingSecondLevel s (n + 1) (k + 1) =
      stirlingSecondLevel s n k + (k + 1) ^ s * stirlingSecondLevel s n (k + 1) := rfl

/-- Vanishing above the main diagonal: $\genfrac{\{}{\}}{0pt}{}{n}{k}_s = 0$ for $n < k$. -/
theorem stirlingSecondLevel_eq_zero_of_lt {s n k : ℕ} (h : n < k) :
    stirlingSecondLevel s n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [stirlingSecondLevel_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Main-diagonal evaluation $\genfrac{\{}{\}}{0pt}{}{n}{n}_s = 1$. -/
@[simp, grind =]
theorem stirlingSecondLevel_self (s n : ℕ) : stirlingSecondLevel s n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingSecondLevel_succ_succ, ih, stirlingSecondLevel_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

/-- First-column evaluation $\genfrac{\{}{\}}{0pt}{}{n + 1}{1}_s = 1$. -/
theorem stirlingSecondLevel_one_right (s n : ℕ) : stirlingSecondLevel s (n + 1) 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stirlingSecondLevel_succ_succ, stirlingSecondLevel_succ_zero, zero_add, ih,
      zero_add, one_pow, one_mul]

/-- At level $s = 1$, $\genfrac{\{}{\}}{0pt}{}{n}{k}_1$ agrees with `Nat.stirlingSecond n k`. -/
@[simp, grind =]
theorem stirlingSecondLevel_one_left (n k : ℕ) :
    stirlingSecondLevel 1 n k = n.stirlingSecond k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingSecondLevel_succ_succ, Nat.stirlingSecond_succ_succ, ih k, ih (k + 1), pow_one]
      ring

/-- Combinatorial Stirling number of the first kind with level `s`: the number of `s`-tuples of
permutations in `Equiv.Perm (Fin n)` each having `k` cycles and sharing the same cycle-minima
set. -/
noncomputable def stirlingFirstLevelComb (s n k : ℕ) : ℕ :=
  Nat.card {σs : Fin s → Equiv.Perm (Fin n) //
    (∀ i : Fin s, TauCeti.orbitCount (σs i) = k) ∧
      (∀ i j : Fin s, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))}

/-- Combinatorial Stirling number of the second kind with level `s`: the number of `s`-tuples of
partitions of `Finset.univ : Finset (Fin n)` each having `k` blocks and sharing the same
block-minima set. -/
noncomputable def stirlingSecondLevelComb (s n k : ℕ) : ℕ :=
  Nat.card {πs : Fin s → Finpartition (Finset.univ : Finset (Fin n)) //
    (∀ i : Fin s, #(πs i).parts = k) ∧
      (∀ i j : Fin s, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))}

/-- Unfolding identity for `stirlingFirstLevelComb`. -/
theorem stirlingFirstLevelComb_def (s n k : ℕ) :
    stirlingFirstLevelComb s n k =
      Nat.card {σs : Fin s → Equiv.Perm (Fin n) //
        (∀ i : Fin s, TauCeti.orbitCount (σs i) = k) ∧
          (∀ i j : Fin s, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))} :=
  rfl

/-- Unfolding identity for `stirlingSecondLevelComb`. -/
theorem stirlingSecondLevelComb_def (s n k : ℕ) :
    stirlingSecondLevelComb s n k =
      Nat.card {πs : Fin s → Finpartition (Finset.univ : Finset (Fin n)) //
        (∀ i : Fin s, #(πs i).parts = k) ∧
          (∀ i j : Fin s, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))} :=
  rfl


/-! ### Combinatorial-to-algebraic bijection for level-s Stirling numbers of the first kind -/

section PermBijections

private def permSuccEquiv (n : ℕ) :
    Option (Fin n) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeOption.symm.trans (Equiv.permCongr finSuccEquivLast.symm)

private lemma permSuccEquiv_none_apply_last (n : ℕ) (σ₀ : Equiv.Perm (Fin n)) :
    permSuccEquiv n (none, σ₀) (Fin.last n) = Fin.last n := by
  simp [permSuccEquiv, Equiv.Perm.decomposeOption_symm_apply]

private lemma permSuccEquiv_some_apply_last (n : ℕ) (y : Fin n) (σ₀ : Equiv.Perm (Fin n)) :
    permSuccEquiv n (some y, σ₀) (Fin.last n) = Fin.castSucc y := by
  simp [permSuccEquiv, Equiv.Perm.decomposeOption_symm_apply]

private lemma orbitCount_permSuccEquiv_none (n : ℕ) (σ₀ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (permSuccEquiv n (none, σ₀)) = TauCeti.orbitCount σ₀ + 1 := by
  rw [permSuccEquiv, Equiv.trans_apply, Equiv.orbitCount_permCongr,
    Equiv.Perm.decomposeOption_symm_apply]
  dsimp only
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  exact (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Option.some) (p := none)
    (Option.some_injective _) (fun _ ↦ Option.some_ne_none _)
    (fun _ hy ↦ by obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy; exact ⟨x, rfl⟩)
    (fun _ ↦ rfl)).symm

private lemma orbitCount_permSuccEquiv_some (n : ℕ) (y : Fin n) (σ₀ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (permSuccEquiv n (some y, σ₀)) = TauCeti.orbitCount σ₀ := by
  rw [permSuccEquiv, Equiv.trans_apply, Equiv.orbitCount_permCongr,
    Equiv.Perm.decomposeOption_symm_apply]
  dsimp only
  have hmul : TauCeti.orbitCount (Equiv.swap none (some y) * σ₀.optionCongr) =
      TauCeti.orbitCount (σ₀.optionCongr * Equiv.swap (some y) none) := by
    rw [TauCeti.orbitCount_mul_comm, Equiv.swap_comm]
  have hstep := TauCeti.orbitCount_mul_swap_add_one (τ := σ₀.optionCongr) (p := none)
    (a := some y) rfl (Option.some_ne_none y)
  have hopt : TauCeti.orbitCount σ₀.optionCongr = TauCeti.orbitCount σ₀ + 1 :=
    (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Option.some) (p := none)
      (Option.some_injective _) (fun _ ↦ Option.some_ne_none _)
      (fun _ hy ↦ by obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy; exact ⟨x, rfl⟩)
      (fun _ ↦ rfl)).symm
  omega

private lemma mem_cycleMinFinset_last_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Fin.last n ∈ (cycleMinFinset σ) ↔ σ (Fin.last n) = Fin.last n := by
  rw [mem_cycleMinFinset]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · exact le_antisymm (Fin.le_last _) (h (σ (Fin.last n)) ⟨1, by simp⟩)
  · obtain ⟨k, hk⟩ := hy
    have hfix : ∀ m : ℤ, (σ ^ m) (Fin.last n) = Fin.last n := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, h, ih]
      | pred m ih =>
        rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one]
        have hinv : σ⁻¹ (Fin.last n) = Fin.last n := by
          conv_lhs => rw [← h]
          exact σ.symm_apply_apply (Fin.last n)
        rw [hinv, ih]
    rw [← hk, hfix k]

private lemma sameCycle_decomposeOption_some_iff {α : Type*} [Finite α] [DecidableEq α]
    (y : α) (σ₀ : Equiv.Perm α) (x z : α) :
    (Equiv.Perm.decomposeOption.symm (some y, σ₀)).SameCycle (some x) (some z) ↔
      σ₀.SameCycle x z := by
  rw [Equiv.Perm.decomposeOption_symm_apply]
  dsimp only
  set τ : Equiv.Perm (Option α) := Equiv.swap none (some y) * σ₀.optionCongr
  have hnot_none : ∀ a : α, ∃ k : ℕ, 0 < k ∧ (τ ^ k) (some a) = some (σ₀ a) := by
    intro a
    by_cases ha : σ₀ a = y
    · refine ⟨2, by decide, ?_⟩
      simp [pow_two, τ, ha, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · refine ⟨1, by decide, ?_⟩
      simp only [pow_one, τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
      exact Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun h ↦ ha (Option.some.inj h))
  have hf : ∀ (m : ℕ) (a : α), τ.SameCycle (some a) (some ((σ₀ ^ m) a)) := by
    intro m
    induction m with
    | zero => intro a; exact Equiv.Perm.SameCycle.refl τ (some a)
    | succ m ih =>
      intro a
      obtain ⟨k, _, hk⟩ := hnot_none ((σ₀ ^ m) a)
      have h1 : τ.SameCycle (some a) (some ((σ₀ ^ m) a)) := ih a
      have h2 : τ.SameCycle (some ((σ₀ ^ m) a)) (some (σ₀ ((σ₀ ^ m) a))) :=
        ⟨k, by rw [zpow_natCast, hk]⟩
      rw [_root_.pow_succ', Equiv.Perm.mul_apply]
      exact h1.trans h2
  constructor
  · rintro ⟨k, hk⟩
    have hstep_back : ∀ j : ℕ, ∀ a : α, (τ ^ j) (some a) = none → σ₀.SameCycle a y := by
      intro j
      induction j with
      | zero => intro a h; cases h
      | succ j ihj =>
        intro a hj
        rw [_root_.pow_succ, Equiv.Perm.mul_apply] at hj
        change (τ ^ j) (Equiv.swap none (some y) (some (σ₀ a))) = none at hj
        by_cases hsy : σ₀ a = y
        · exact ⟨1, by simp [hsy]⟩
        · rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
            (fun h ↦ hsy (Option.some.inj h))] at hj
          exact Equiv.Perm.SameCycle.trans ⟨1, by simp⟩ (ihj (σ₀ a) hj)
    have hpow_nat : ∀ m : ℕ, ∀ u : Option α,
        (τ ^ m) u = none ∨ ∃ b : α, (τ ^ m) u = some b ∧
          (∀ a, u = some a → σ₀.SameCycle a b) := by
      intro m
      induction m with
      | zero =>
        intro u
        cases u with
        | none => exact Or.inl rfl
        | some a =>
          exact Or.inr ⟨a, rfl, fun _ h ↦ by cases h; exact Equiv.Perm.SameCycle.refl σ₀ a⟩
      | succ m ih =>
        intro u
        rcases ih u with hm | ⟨b, hm, hba⟩
        · refine Or.inr ⟨y, ?_, fun a ha ↦ ?_⟩
          · rw [_root_.pow_succ', Equiv.Perm.mul_apply, hm]; simp [τ]
          · exact hstep_back m a (ha ▸ hm)
        · by_cases hsb : σ₀ b = y
          · left
            rw [_root_.pow_succ', Equiv.Perm.mul_apply, hm]; simp [τ, hsb]
          · refine Or.inr ⟨σ₀ b, ?_, fun a ha ↦ (hba a ha).trans ⟨1, by simp⟩⟩
            rw [_root_.pow_succ', Equiv.Perm.mul_apply, hm]
            change Equiv.swap none (some y) (some (σ₀ b)) = some (σ₀ b)
            rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
              (fun h ↦ hsb (Option.some.inj h))]
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ⟨k, hk⟩
    rcases hpow_nat m (some x) with hnone | ⟨b, hb, hxb⟩
    · rw [hm] at hnone; cases hnone
    · rw [hm] at hb; cases hb; exact hxb x rfl
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ⟨k, hk⟩
    rw [← hm]; exact hf m x

private lemma optionCongr_zpow_some {α : Type*} (σ : Equiv.Perm α) (m : ℤ) (x : α) :
    (σ.optionCongr ^ m) (some x) = some ((σ ^ m) x) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
      Equiv.optionCongr_apply, Option.map_some, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = (-1) + (-m) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    conv_rhs => rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl

private lemma sameCycle_permSuccEquiv_none_iff (n : ℕ) (σ₀ : Equiv.Perm (Fin n)) (x w : Fin n) :
    (permSuccEquiv n (none, σ₀)).SameCycle (Fin.castSucc x) (Fin.castSucc w) ↔
      σ₀.SameCycle x w := by
  rw [permSuccEquiv, Equiv.trans_apply]
  have h1 : finSuccEquivLast.symm (some x) = Fin.castSucc x :=
    finSuccEquivLast.symm_apply_eq.2 (finSuccEquivLast_castSucc x).symm
  have h2 : finSuccEquivLast.symm (some w) = Fin.castSucc w :=
    finSuccEquivLast.symm_apply_eq.2 (finSuccEquivLast_castSucc w).symm
  have hsc : (Equiv.permCongr finSuccEquivLast.symm
      (Equiv.Perm.decomposeOption.symm (none, σ₀))).SameCycle
      (finSuccEquivLast.symm (some x)) (finSuccEquivLast.symm (some w)) ↔
      (Equiv.Perm.decomposeOption.symm (none, σ₀)).SameCycle (some x) (some w) :=
    Equiv.Perm.sameCycle_permCongr (Equiv.Perm.decomposeOption.symm (none, σ₀))
      finSuccEquivLast.symm
  rw [h1, h2] at hsc
  rw [hsc, Equiv.Perm.decomposeOption_symm_apply]
  dsimp only
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  constructor
  · rintro ⟨k, hk⟩
    rw [optionCongr_zpow_some] at hk
    exact ⟨k, Option.some.inj hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [optionCongr_zpow_some, hk]⟩

private lemma sameCycle_permSuccEquiv_some_iff (n : ℕ) (y : Fin n) (σ₀ : Equiv.Perm (Fin n))
    (x w : Fin n) :
    (permSuccEquiv n (some y, σ₀)).SameCycle (Fin.castSucc x) (Fin.castSucc w) ↔
      σ₀.SameCycle x w := by
  rw [permSuccEquiv, Equiv.trans_apply]
  have h1 : finSuccEquivLast.symm (some x) = Fin.castSucc x :=
    finSuccEquivLast.symm_apply_eq.2 (finSuccEquivLast_castSucc x).symm
  have h2 : finSuccEquivLast.symm (some w) = Fin.castSucc w :=
    finSuccEquivLast.symm_apply_eq.2 (finSuccEquivLast_castSucc w).symm
  have hsc : (Equiv.permCongr finSuccEquivLast.symm
      (Equiv.Perm.decomposeOption.symm (some y, σ₀))).SameCycle
      (finSuccEquivLast.symm (some x)) (finSuccEquivLast.symm (some w)) ↔
      (Equiv.Perm.decomposeOption.symm (some y, σ₀)).SameCycle (some x) (some w) :=
    Equiv.Perm.sameCycle_permCongr (Equiv.Perm.decomposeOption.symm (some y, σ₀))
      finSuccEquivLast.symm
  rw [h1, h2] at hsc
  exact hsc.trans (sameCycle_decomposeOption_some_iff y σ₀ x w)

private lemma cycleMinFinset_permSuccEquiv_none (n : ℕ) (σ₀ : Equiv.Perm (Fin n)) :
    (cycleMinFinset (permSuccEquiv n (none, σ₀))) =
      insert (Fin.last n) ((cycleMinFinset σ₀).image Fin.castSucc) := by
  ext a
  rw [mem_cycleMinFinset, Finset.mem_insert, Finset.mem_image]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · refine iff_of_true (fun y hy ↦ ?_) (Or.inl rfl)
    have hfix := (mem_cycleMinFinset_last_iff _).2 (permSuccEquiv_none_apply_last n σ₀)
    exact mem_cycleMinFinset.1 hfix y hy
  · constructor
    · intro hi
      right
      refine ⟨i, mem_cycleMinFinset.2 fun w hw ↦ ?_, rfl⟩
      rw [← Fin.castSucc_le_castSucc_iff]
      exact hi (Fin.castSucc w) ((sameCycle_permSuccEquiv_none_iff n σ₀ i w).2 hw)
    · rintro (hlast | ⟨j, hj, hji⟩)
      · exact absurd hlast (Fin.castSucc_lt_last i).ne
      · obtain rfl : j = i := Fin.castSucc_injective _ hji
        intro z hz
        refine Fin.lastCases (fun _ ↦ (Fin.castSucc_lt_last j).le) (fun w hsc ↦ ?_) z hz
        rw [Fin.castSucc_le_castSucc_iff]
        exact mem_cycleMinFinset.1 hj w
          ((sameCycle_permSuccEquiv_none_iff n σ₀ j w).1 hsc)

private lemma cycleMinFinset_permSuccEquiv_some (n : ℕ) (y : Fin n) (σ₀ : Equiv.Perm (Fin n)) :
    (cycleMinFinset (permSuccEquiv n (some y, σ₀))) = (cycleMinFinset σ₀).image Fin.castSucc := by
  ext a
  rw [mem_cycleMinFinset, Finset.mem_image]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · constructor
    · intro hlast
      exfalso
      have hfix := (mem_cycleMinFinset_last_iff _).1 (mem_cycleMinFinset.2 hlast)
      rw [permSuccEquiv_some_apply_last] at hfix
      exact (Fin.castSucc_lt_last y).ne hfix
    · rintro ⟨x, _, hlast⟩
      exact absurd hlast (Fin.castSucc_lt_last x).ne
  · constructor
    · intro hi
      refine ⟨i, mem_cycleMinFinset.2 fun w hw ↦ ?_, rfl⟩
      rw [← Fin.castSucc_le_castSucc_iff]
      exact hi (Fin.castSucc w) ((sameCycle_permSuccEquiv_some_iff n y σ₀ i w).2 hw)
    · rintro ⟨j, hj, hji⟩
      obtain rfl : j = i := Fin.castSucc_injective _ hji
      intro z hz
      refine Fin.lastCases (fun _ ↦ (Fin.castSucc_lt_last j).le) (fun w hsc ↦ ?_) z hz
      rw [Fin.castSucc_le_castSucc_iff]
      exact mem_cycleMinFinset.1 hj w
        ((sameCycle_permSuccEquiv_some_iff n y σ₀ j w).1 hsc)

private lemma stirlingFirstLevelComb_zero_zero (s : ℕ) :
    stirlingFirstLevelComb s 0 0 = 1 := by
  rw [stirlingFirstLevelComb_def]
  have : Unique {σs : Fin s → Equiv.Perm (Fin 0) //
      (∀ i : Fin s, TauCeti.orbitCount (σs i) = 0) ∧
        (∀ i j : Fin s, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))} :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ by simp, fun _ _ ↦ rfl⟩,
      fun ⟨σs, _⟩ ↦ Subtype.ext (funext fun i ↦ Subsingleton.elim _ _)⟩
  exact Nat.card_unique

private lemma stirlingFirstLevelComb_zero_succ (s k : ℕ) (hs : 1 ≤ s) :
    stirlingFirstLevelComb s 0 (k + 1) = 0 := by
  rw [stirlingFirstLevelComb_def]
  have : IsEmpty {σs : Fin s → Equiv.Perm (Fin 0) //
      (∀ i : Fin s, TauCeti.orbitCount (σs i) = k + 1) ∧
        (∀ i j : Fin s, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))} := ⟨fun ⟨σs, h, _⟩ ↦ by
    have h0 := h ⟨0, hs⟩
    rw [Subsingleton.elim (σs ⟨0, hs⟩) 1, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h0
    omega⟩
  exact Nat.card_of_isEmpty

private lemma stirlingFirstLevelComb_succ_zero (s n : ℕ) (hs : 1 ≤ s) :
    stirlingFirstLevelComb s (n + 1) 0 = 0 := by
  rw [stirlingFirstLevelComb_def]
  have : IsEmpty {σs : Fin s → Equiv.Perm (Fin (n + 1)) //
      (∀ i : Fin s, TauCeti.orbitCount (σs i) = 0) ∧
        (∀ i j : Fin s, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))} := ⟨fun ⟨σs, h, _⟩ ↦ by
    have h0 := h ⟨0, hs⟩
    have hpos := (σs ⟨0, hs⟩).orbitCount_pos
    omega⟩
  exact Nat.card_of_isEmpty

private lemma stirlingFirstLevelComb_succ_succ (s n k : ℕ) (hs : 1 ≤ s) :
    stirlingFirstLevelComb s (n + 1) (k + 1) =
      stirlingFirstLevelComb s n k + n ^ s * stirlingFirstLevelComb s n (k + 1) := by
  let A := {σs : Fin s → Equiv.Perm (Fin n) //
    (∀ i, TauCeti.orbitCount (σs i) = k) ∧
      (∀ i j, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))}
  let B := (Fin s → Fin n) × {σs : Fin s → Equiv.Perm (Fin n) //
    (∀ i, TauCeti.orbitCount (σs i) = k + 1) ∧
      (∀ i j, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))}
  let C := {σs : Fin s → Equiv.Perm (Fin (n + 1)) //
    (∀ i, TauCeti.orbitCount (σs i) = k + 1) ∧
      (∀ i j, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))}
  let f : A ⊕ B → C := Sum.elim
    (fun ⟨σs, hc, hm⟩ ↦ ⟨fun i ↦ permSuccEquiv n (none, σs i), fun i ↦ by
      rw [orbitCount_permSuccEquiv_none, hc i], fun i j ↦ by
      rw [cycleMinFinset_permSuccEquiv_none, cycleMinFinset_permSuccEquiv_none, hm i j]⟩)
    (fun ⟨ys, ⟨σs, hc, hm⟩⟩ ↦ ⟨fun i ↦ permSuccEquiv n (some (ys i), σs i), fun i ↦ by
      rw [orbitCount_permSuccEquiv_some, hc i], fun i j ↦ by
      rw [cycleMinFinset_permSuccEquiv_some, cycleMinFinset_permSuccEquiv_some, hm i j]⟩)
  let e : A ⊕ B ≃ C := by
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · rintro (⟨σ₁, _⟩ | ⟨y₁, ⟨σ₁, _⟩⟩) (⟨σ₂, _⟩ | ⟨y₂, ⟨σ₂, _⟩⟩) hEq
      · congr 1; apply Subtype.ext; funext i
        have hi := (permSuccEquiv n).injective (congrFun (congrArg Subtype.val hEq) i)
        exact congrArg Prod.snd hi
      · exfalso
        have hi := (permSuccEquiv n).injective (congrFun (congrArg Subtype.val hEq) ⟨0, hs⟩)
        have hfst : none = some (y₂ ⟨0, hs⟩) := congrArg Prod.fst hi
        cases hfst
      · exfalso
        have hi := (permSuccEquiv n).injective (congrFun (congrArg Subtype.val hEq) ⟨0, hs⟩)
        have hfst : some (y₁ ⟨0, hs⟩) = none := congrArg Prod.fst hi
        cases hfst
      · have hys : y₁ = y₂ := funext fun i ↦ by
          have hi := (permSuccEquiv n).injective (congrFun (congrArg Subtype.val hEq) i)
          exact Option.some.inj (congrArg Prod.fst hi)
        have hss : σ₁ = σ₂ := funext fun i ↦ by
          have hi := (permSuccEquiv n).injective (congrFun (congrArg Subtype.val hEq) i)
          exact congrArg Prod.snd hi
        subst hys; subst hss; rfl
    · rintro ⟨σs, hc, hm⟩
      let opt : Fin s → Option (Fin n) := fun i ↦ ((permSuccEquiv n).symm (σs i)).1
      let σ₀ : Fin s → Equiv.Perm (Fin n) := fun i ↦ ((permSuccEquiv n).symm (σs i)).2
      have hre : ∀ i, permSuccEquiv n (opt i, σ₀ i) = σs i := fun i ↦
        (permSuccEquiv n).apply_symm_apply (σs i)
      by_cases hlast : Fin.last n ∈ (cycleMinFinset (σs ⟨0, hs⟩))
      · have hall_none : ∀ i, opt i = none := fun i ↦ by
          have hmem : Fin.last n ∈ (cycleMinFinset (σs i)) := hm ⟨0, hs⟩ i ▸ hlast
          have hfix := (mem_cycleMinFinset_last_iff _).1 hmem
          cases ho : opt i with
          | none => rfl
          | some y =>
            have h1 := hre i; rw [ho] at h1
            have h2 := congrArg (fun p ↦ p (Fin.last n)) h1
            rw [permSuccEquiv_some_apply_last, hfix] at h2
            exact absurd h2 (Fin.castSucc_lt_last y).ne
        refine ⟨Sum.inl ⟨σ₀, fun i ↦ ?_, fun i j ↦ ?_⟩, Subtype.ext (funext fun i ↦ ?_)⟩
        · have h1 := hre i; rw [hall_none i] at h1
          have ho := orbitCount_permSuccEquiv_none n (σ₀ i)
          rw [h1, hc i] at ho; omega
        · have hi := hm i j
          rw [← hre i, ← hre j, hall_none i, hall_none j,
            cycleMinFinset_permSuccEquiv_none, cycleMinFinset_permSuccEquiv_none] at hi
          ext x
          have hmem :
              Fin.castSucc x ∈ insert (Fin.last n) ((cycleMinFinset (σ₀ i)).image Fin.castSucc) ↔
                Fin.castSucc x ∈
                  insert (Fin.last n) ((cycleMinFinset (σ₀ j)).image Fin.castSucc) := by
            rw [hi]
          simpa [(Fin.castSucc_lt_last x).ne, Fin.castSucc_inj] using hmem
        · change permSuccEquiv n (none, σ₀ i) = σs i
          rw [← hre i, hall_none i]
      · have hall_some : ∀ i, ∃ y : Fin n, opt i = some y := fun i ↦ by
          have hnot : Fin.last n ∉ (cycleMinFinset (σs i)) := hm ⟨0, hs⟩ i ▸ hlast
          have hne := mt (mem_cycleMinFinset_last_iff _).2 hnot
          cases ho : opt i with
          | none =>
            have h1 := hre i; rw [ho] at h1
            have h2 := congrArg (fun p ↦ p (Fin.last n)) h1
            rw [permSuccEquiv_none_apply_last] at h2
            exact absurd h2.symm hne
          | some y => exact ⟨y, rfl⟩
        choose ys hys using hall_some
        refine ⟨Sum.inr ⟨ys, ⟨σ₀, fun i ↦ ?_, fun i j ↦ ?_⟩⟩, Subtype.ext (funext fun i ↦ ?_)⟩
        · have h1 := hre i; rw [hys i] at h1
          have ho := orbitCount_permSuccEquiv_some n (ys i) (σ₀ i)
          rw [h1, hc i] at ho; exact ho.symm
        · have hi := hm i j
          rw [← hre i, ← hre j, hys i, hys j,
            cycleMinFinset_permSuccEquiv_some, cycleMinFinset_permSuccEquiv_some] at hi
          ext x
          have hmem : Fin.castSucc x ∈ (cycleMinFinset (σ₀ i)).image Fin.castSucc ↔
              Fin.castSucc x ∈ (cycleMinFinset (σ₀ j)).image Fin.castSucc := by rw [hi]
          simpa [Fin.castSucc_inj] using hmem
        · change permSuccEquiv n (some (ys i), σ₀ i) = σs i
          rw [← hre i, hys i]
  have hcard : Nat.card (Fin s → Fin n) = n ^ s := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  change Nat.card C = Nat.card A + n ^ s * Nat.card {σs : Fin s → Equiv.Perm (Fin n) //
    (∀ i, TauCeti.orbitCount (σs i) = k + 1) ∧
      (∀ i j, (cycleMinFinset (σs i)) = (cycleMinFinset (σs j)))}
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, hcard]

/-- For every $s \ge 1$ and $n, k \in \mathbb{N}$, the combinatorial cycle-minima count
`stirlingFirstLevelComb s n k` equals `stirlingFirstLevel s n k`. -/
theorem stirlingFirstLevelComb_eq_stirlingFirstLevel {s : ℕ} (hs : 1 ≤ s) (n k : ℕ) :
    stirlingFirstLevelComb s n k = stirlingFirstLevel s n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [stirlingFirstLevelComb_zero_zero, stirlingFirstLevel_zero_zero]
    | succ k => rw [stirlingFirstLevelComb_zero_succ s k hs, stirlingFirstLevel_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [stirlingFirstLevelComb_succ_zero s n hs, stirlingFirstLevel_succ_zero]
    | succ k =>
      rw [stirlingFirstLevelComb_succ_succ s n k hs, stirlingFirstLevel_succ_succ,
        ih k, ih (k + 1)]

end PermBijections

/-! ### Combinatorial-to-algebraic bijection for level-s Stirling numbers of the second kind -/

section PartitionBijections

private def castSuccFinset (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.image Fin.castSucc

private lemma last_notMem_castSuccFinset (n : ℕ) : Fin.last n ∉ castSuccFinset n := by
  simp only [castSuccFinset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro x hx
  exact (Fin.castSucc_lt_last x).ne hx

private lemma insert_last_castSuccFinset (n : ℕ) :
    insert (Fin.last n) (castSuccFinset n) = Finset.univ := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_univ, iff_true, castSuccFinset, Finset.mem_image,
    true_and]
  exact Fin.lastCases (Or.inl rfl) (fun y ↦ Or.inr ⟨y, rfl⟩) x

private lemma comap_bot_castSucc_le (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (⊥ : Finpartition ((Finset.univ : Finset (Fin n)).image Fin.castSucc)).comap
      Fin.castSucc ≤ P := by
  rw [Finpartition.le_def]
  intro X hX
  rw [Finpartition.parts_comap] at hX
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨y, hy, rfl⟩ := Finpartition.mem_bot_iff.1 hC
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  refine ⟨P.part x, P.part_mem.2 (Finset.mem_univ x), fun z hz ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton, Fin.castSucc_inj] at hz
  rw [hz.2]
  exact P.mem_part (Finset.mem_univ x)

private def finpartitionCastEquiv (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃ Finpartition (castSuccFinset n) where
  toFun P := P.pushforward Fin.castSucc (comap_bot_castSucc_le n P)
  invFun Q := Q.comap Fin.castSucc
  left_inv P := Finpartition.comap_pushforward (comap_bot_castSucc_le n P)
  right_inv Q := Finpartition.pushforward_comap Q (comap_bot_castSucc_le n (Q.comap Fin.castSucc))

private lemma card_parts_finpartitionCastEquiv (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    #(finpartitionCastEquiv n P).parts = #P.parts := by
  change #(P.pushforward Fin.castSucc (comap_bot_castSucc_le n P)).parts = #P.parts
  rw [Finpartition.parts_pushforward,
    Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective n))]

private lemma blockMinFinset_finpartitionCastEquiv (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockMinFinset (finpartitionCastEquiv n P)) = (blockMinFinset P).image Fin.castSucc := by
  ext a
  rw [mem_blockMinFinset, Finset.mem_image]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [last_notMem_castSuccFinset n, (Fin.castSucc_lt_last _).ne]
  · have hi_mem : Fin.castSucc i ∈ castSuccFinset n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [hi_mem, true_and, mem_blockMinFinset, Finset.mem_univ]
    have hpart : (finpartitionCastEquiv n P).part (Fin.castSucc i) =
        (P.part i).image Fin.castSucc := by
      refine Finpartition.part_eq_of_mem _ ?_
        (Finset.mem_image_of_mem _ (P.mem_part (Finset.mem_univ i)))
      change (P.part i).image Fin.castSucc ∈
        (P.pushforward Fin.castSucc (comap_bot_castSucc_le n P)).parts
      rw [Finpartition.parts_pushforward]
      exact Finset.mem_image_of_mem _ (P.part_mem.2 (Finset.mem_univ i))
    rw [hpart]
    constructor
    · intro hi
      refine ⟨i, fun j hj ↦ ?_, rfl⟩
      rw [← Fin.castSucc_le_castSucc_iff]
      exact hi (Fin.castSucc j) (Finset.mem_image_of_mem _ hj)
    · rintro ⟨j, hj, hji⟩
      obtain rfl : j = i := Fin.castSucc_injective _ hji
      rintro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rw [Fin.castSucc_le_castSucc_iff]
      exact hj w hw

private def adjoinLastElem {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.copy
    { parts := insert (insert (Fin.last n) C) (Q.parts.erase C)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset C Q.parts)),
          fun D hD _ ↦ ?_⟩
        obtain ⟨hDC, hDQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hD)
        exact Finset.disjoint_insert_left.2
          ⟨fun ha' ↦ last_notMem_castSuccFinset n (Q.le hDQ ha'), Q.disjoint hC hDQ hDC.symm⟩
      sup_parts := by
        calc (insert (insert (Fin.last n) C) (Q.parts.erase C)).sup id
            = insert (Fin.last n) C ⊔ (Q.parts.erase C).sup id := Finset.sup_insert
          _ = insert (Fin.last n) (C ⊔ (Q.parts.erase C).sup id) := Finset.insert_union _ _ _
          _ = insert (Fin.last n) ((insert C (Q.parts.erase C)).sup id) := by
              rw [Finset.sup_insert]; rfl
          _ = insert (Fin.last n) (castSuccFinset n) := by
              rw [Finset.insert_erase hC, Q.sup_parts]
      bot_notMem := by
        rw [Finset.mem_insert]; rintro (h | h)
        exacts [Finset.insert_ne_empty _ _ h.symm, Q.bot_notMem (Finset.mem_of_mem_erase h)] }
    (insert_last_castSuccFinset n)

private lemma parts_adjoinLastElem {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    (adjoinLastElem Q C hC).parts = insert (insert (Fin.last n) C) (Q.parts.erase C) :=
  rfl

private lemma card_parts_adjoinLastElem {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    #(adjoinLastElem Q C hC).parts = #Q.parts := by
  have hnotMem : insert (Fin.last n) C ∉ Q.parts.erase C := fun h ↦
    last_notMem_castSuccFinset n (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ C))
  rw [adjoinLastElem, Finpartition.copy_parts, Finset.card_insert_of_notMem hnotMem,
    Finset.card_erase_add_one hC]

private lemma part_adjoinLastElem_last {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    (adjoinLastElem Q C hC).part (Fin.last n) = insert (Fin.last n) C := by
  refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_insert_self _ _)
  rw [adjoinLastElem, Finpartition.copy_parts]
  exact Finset.mem_insert_self _ _

private lemma restrict_adjoinLastElem {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    (adjoinLastElem Q C hC).restrict (Finset.subset_univ _) = Q := by
  ext B
  rw [Finpartition.parts_restrict, adjoinLastElem, Finpartition.copy_parts, Finset.image_insert]
  have hC_inter : insert (Fin.last n) C ⊓ castSuccFinset n = C := Finset.ext fun x ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left (fun hxa ↦ last_notMem_castSuccFinset n (hxa ▸ hxs)),
      fun hxC ↦ ⟨Or.inr hxC, Q.le hC hxC⟩⟩
  have herase_img : (Q.parts.erase C).image (· ⊓ castSuccFinset n) = Q.parts.erase C :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.2 (Q.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  rw [hC_inter, herase_img, Finset.insert_erase hC, Finset.erase_eq_of_notMem Q.bot_notMem]

private lemma blockMinFinset_adjoinLastElem {n : ℕ} (Q : Finpartition (castSuccFinset n))
    (C : Finset (Fin (n + 1))) (hC : C ∈ Q.parts) :
    (blockMinFinset (adjoinLastElem Q C hC)) = (blockMinFinset Q) := by
  ext x
  rw [mem_blockMinFinset, mem_blockMinFinset]
  have hpart_last : (adjoinLastElem Q C hC).part (Fin.last n) = insert (Fin.last n) C :=
    part_adjoinLastElem_last Q C hC
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp only [Finset.mem_univ, true_and, last_notMem_castSuccFinset n, false_and, iff_false,
      not_forall, not_le]
    obtain ⟨w, hw⟩ := Q.nonempty_of_mem_parts hC
    refine ⟨w, hpart_last ▸ Finset.mem_insert_of_mem hw, ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Q.le hC hw)
    exact Fin.castSucc_lt_last y
  · have hi : Fin.castSucc i ∈ castSuccFinset n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [Finset.mem_univ, hi, true_and]
    by_cases hiC : Fin.castSucc i ∈ C
    · have hp : (adjoinLastElem Q C hC).part (Fin.castSucc i) = insert (Fin.last n) C := by
        refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_insert_of_mem hiC)
        rw [adjoinLastElem, Finpartition.copy_parts]; exact Finset.mem_insert_self _ _
      have hq : Q.part (Fin.castSucc i) = C := Q.part_eq_of_mem hC hiC
      rw [hp, hq]
      constructor
      · intro h y hy; exact h y (Finset.mem_insert_of_mem hy)
      · intro h y hy
        rcases Finset.mem_insert.1 hy with rfl | hyC
        · exact Fin.le_last _
        · exact h y hyC
    · have hp_mem : Q.part (Fin.castSucc i) ∈ Q.parts.erase C :=
        Finset.mem_erase.2 ⟨fun hEq ↦ hiC (hEq ▸ Q.mem_part hi), Q.part_mem.2 hi⟩
      have hp : (adjoinLastElem Q C hC).part (Fin.castSucc i) = Q.part (Fin.castSucc i) := by
        refine Finpartition.part_eq_of_mem _ ?_ (Q.mem_part hi)
        rw [adjoinLastElem, Finpartition.copy_parts]
        exact Finset.mem_insert_of_mem hp_mem
      rw [hp]

private def extendLastSingleton {n : ℕ} (Q : Finpartition (castSuccFinset n)) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.copy
    (Q.extend (Finset.singleton_ne_empty (Fin.last n))
      (Finset.disjoint_singleton_right.2 (last_notMem_castSuccFinset n))
      (by change castSuccFinset n ∪ {Fin.last n} = insert (Fin.last n) (castSuccFinset n)
          rw [Finset.union_comm, Finset.insert_eq]))
    (insert_last_castSuccFinset n)

private lemma card_parts_extendLastSingleton {n : ℕ} (Q : Finpartition (castSuccFinset n)) :
    #(extendLastSingleton Q).parts = #Q.parts + 1 := by
  rw [extendLastSingleton, Finpartition.copy_parts, Finpartition.card_extend]

private lemma part_extendLastSingleton_last {n : ℕ} (Q : Finpartition (castSuccFinset n)) :
    (extendLastSingleton Q).part (Fin.last n) = {Fin.last n} := by
  refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_singleton_self _)
  rw [extendLastSingleton, Finpartition.copy_parts, Finpartition.extend_parts]
  exact Finset.mem_insert_self _ _

private lemma restrict_extendLastSingleton {n : ℕ} (Q : Finpartition (castSuccFinset n)) :
    (extendLastSingleton Q).restrict (Finset.subset_univ _) = Q := by
  ext B
  rw [Finpartition.parts_restrict, extendLastSingleton, Finpartition.copy_parts,
    Finpartition.extend_parts, Finset.image_insert]
  have hsing : ({Fin.last n} : Finset (Fin (n + 1))) ⊓ castSuccFinset n = ⊥ :=
    Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      exact last_notMem_castSuccFinset n (hx.1 ▸ hx.2)
  have himg : Q.parts.image (· ⊓ castSuccFinset n) = Q.parts :=
    (Finset.image_congr fun D hD ↦ Finset.inter_eq_left.2 (Q.le hD)).trans Finset.image_id
  rw [hsing, himg, Finset.erase_insert Q.bot_notMem]

private lemma blockMinFinset_extendLastSingleton {n : ℕ} (Q : Finpartition (castSuccFinset n)) :
    (blockMinFinset (extendLastSingleton Q)) = insert (Fin.last n) (blockMinFinset Q) := by
  ext x
  rw [mem_blockMinFinset, Finset.mem_insert, mem_blockMinFinset]
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · refine iff_of_true ?_ (Or.inl rfl)
    refine ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
    rw [part_extendLastSingleton_last] at hy
    rw [Finset.mem_singleton.1 hy]
  · have hi : Fin.castSucc i ∈ castSuccFinset n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hne : (Fin.castSucc i : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
    have hp : (extendLastSingleton Q).part (Fin.castSucc i) = Q.part (Fin.castSucc i) := by
      refine Finpartition.part_eq_of_mem _ ?_ (Q.mem_part hi)
      rw [extendLastSingleton, Finpartition.copy_parts, Finpartition.extend_parts]
      exact Finset.mem_insert_of_mem (Q.part_mem.2 hi)
    simp only [Finset.mem_univ, hi, true_and, hne, false_or, hp]

private lemma mem_blockMinFinset_last_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Fin.last n ∈ (blockMinFinset P) ↔ P.part (Fin.last n) = {Fin.last n} := by
  rw [mem_blockMinFinset]
  refine ⟨fun ⟨_, h⟩ ↦ Finset.ext fun y ↦ ?_, fun h ↦ ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩⟩
  · rw [Finset.mem_singleton]
    exact ⟨fun hy ↦ le_antisymm (Fin.le_last y) (h y hy),
      fun hy ↦ hy ▸ P.mem_part (Finset.mem_univ _)⟩
  · rw [h, Finset.mem_singleton] at hy; rw [hy]

private lemma parts_restrict_castSucc {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (hne : P.part (Fin.last n) ≠ {Fin.last n}) :
    (P.restrict (Finset.subset_univ _ : castSuccFinset n ≤ Finset.univ)).parts =
      insert (P.part (Fin.last n) ∩ castSuccFinset n) (P.parts.erase (P.part (Fin.last n))) := by
  have ha_part : Fin.last n ∈ P.part (Fin.last n) := P.mem_part (Finset.mem_univ _)
  have hPa_mem : P.part (Fin.last n) ∈ P.parts := P.part_mem.2 (Finset.mem_univ _)
  have hC_ne : P.part (Fin.last n) ∩ castSuccFinset n ≠ ∅ := fun hC0 ↦ hne <| Finset.ext fun x ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hxa ↦ hxa ▸ ha_part⟩
    refine Fin.lastCases (fun _ ↦ rfl) (fun y hyx ↦ ?_) x hx
    exfalso
    have hyc : Fin.castSucc y ∈ P.part (Fin.last n) ∩ castSuccFinset n :=
      Finset.mem_inter.2 ⟨hyx, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
    rw [hC0] at hyc
    exact Finset.notMem_empty _ hyc
  have hsubD : ∀ {D : Finset (Fin (n + 1))},
      D ∈ P.parts → D ≠ P.part (Fin.last n) → D ⊆ castSuccFinset n := fun hD hDne x hx ↦ by
    refine Fin.lastCases (fun hx_last ↦ ?_)
      (fun y _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y)) x hx
    exfalso
    exact hDne (P.eq_of_mem_parts hD hPa_mem hx_last ha_part)
  ext B
  simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty,
    Finset.mem_insert]
  refine ⟨fun ⟨_, D, hD, hDB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hDB
    rcases eq_or_ne D (P.part (Fin.last n)) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ castSuccFinset n = P.part (Fin.last n) ∩ castSuccFinset n ∨
        D ∩ castSuccFinset n ≠ P.part (Fin.last n) ∧ D ∩ castSuccFinset n ∈ P.parts
      rw [Finset.inter_eq_left.2 (hsubD hD hDne)]
      exact Or.inr ⟨hDne, hD⟩
  · rcases hB with rfl | ⟨hBne, hB⟩
    exacts [⟨hC_ne, P.part (Fin.last n), hPa_mem, rfl⟩,
      ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsubD hB hBne)⟩]

private lemma eq_extendLastSingleton_of_part_last_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (hsing : P.part (Fin.last n) = {Fin.last n}) :
    let Q := P.restrict (Finset.subset_univ _ : castSuccFinset n ≤ Finset.univ)
    P = extendLastSingleton Q := by
  intro Q
  have hmem_sing : {Fin.last n} ∈ P.parts := by
    have hpm := P.part_mem.2 (Finset.mem_univ (Fin.last n))
    rwa [hsing] at hpm
  have hsub : ∀ {D : Finset (Fin (n + 1))},
      D ∈ P.parts → D ≠ {Fin.last n} → D ⊆ castSuccFinset n := fun hD hDne x hx ↦ by
    refine Fin.lastCases (fun hx_last ↦ ?_)
      (fun y _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y)) x hx
    exfalso
    exact hDne (P.eq_of_mem_parts hD hmem_sing hx_last (Finset.mem_singleton_self _))
  have hQparts : Q.parts = P.parts.erase {Fin.last n} := by
    ext B
    simp only [Q, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
      Finset.bot_eq_empty]
    refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsub hB hBne)⟩⟩
    rintro ⟨hBne, D, hD, rfl⟩
    rcases eq_or_ne D {Fin.last n} with rfl | hDne
    · exfalso; apply hBne; ext x; simp [last_notMem_castSuccFinset n]
    · rw [Finset.inter_eq_left.2 (hsub hD hDne)]; exact ⟨hDne, hD⟩
  ext B
  rw [extendLastSingleton, Finpartition.copy_parts, Finpartition.extend_parts, hQparts,
    Finset.insert_erase hmem_sing]

private lemma finpartition_fin0_parts_empty
    (P : Finpartition (Finset.univ : Finset (Fin 0))) : P.parts = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hB ↦
    Fin.elim0 (P.nonempty_of_mem_parts hB).choose

private lemma stirlingSecondLevelComb_zero_zero (s : ℕ) :
    stirlingSecondLevelComb s 0 0 = 1 := by
  rw [stirlingSecondLevelComb_def]
  have hbot : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
  have : Unique {πs : Fin s → Finpartition (Finset.univ : Finset (Fin 0)) //
      (∀ i : Fin s, #(πs i).parts = 0) ∧
        (∀ i j : Fin s, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))} :=
    ⟨⟨fun _ ↦ ⊥, fun _ ↦ by rw [finpartition_fin0_parts_empty, Finset.card_empty],
      fun _ _ ↦ rfl⟩,
      fun ⟨πs, _⟩ ↦ Subtype.ext (funext fun i ↦ Finpartition.ext <| by
        rw [finpartition_fin0_parts_empty, finpartition_fin0_parts_empty])⟩
  exact Nat.card_unique

private lemma stirlingSecondLevelComb_zero_succ (s k : ℕ) (hs : 1 ≤ s) :
    stirlingSecondLevelComb s 0 (k + 1) = 0 := by
  rw [stirlingSecondLevelComb_def]
  have : IsEmpty {πs : Fin s → Finpartition (Finset.univ : Finset (Fin 0)) //
      (∀ i : Fin s, #(πs i).parts = k + 1) ∧
        (∀ i j : Fin s, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))} := ⟨fun ⟨πs, h, _⟩ ↦ by
    have h0 := h ⟨0, hs⟩
    rw [finpartition_fin0_parts_empty, Finset.card_empty] at h0
    omega⟩
  exact Nat.card_of_isEmpty

private lemma stirlingSecondLevelComb_succ_zero (s n : ℕ) (hs : 1 ≤ s) :
    stirlingSecondLevelComb s (n + 1) 0 = 0 := by
  rw [stirlingSecondLevelComb_def]
  have : IsEmpty {πs : Fin s → Finpartition (Finset.univ : Finset (Fin (n + 1))) //
      (∀ i : Fin s, #(πs i).parts = 0) ∧
        (∀ i j : Fin s, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))} := ⟨fun ⟨πs, h, _⟩ ↦ by
    have h0 := h ⟨0, hs⟩
    have hne := (πs ⟨0, hs⟩).parts_nonempty (Finset.univ_nonempty.ne_empty)
    rw [Finset.card_eq_zero.1 h0] at hne
    exact Finset.not_nonempty_empty hne⟩
  exact Nat.card_of_isEmpty

private lemma stirlingSecondLevelComb_succ_succ (s n k : ℕ) (hs : 1 ≤ s) :
    stirlingSecondLevelComb s (n + 1) (k + 1) =
      stirlingSecondLevelComb s n k +
        (k + 1) ^ s * stirlingSecondLevelComb s n (k + 1) := by
  let A := {πs : Fin s → Finpartition (Finset.univ : Finset (Fin n)) //
    (∀ i, #(πs i).parts = k) ∧
      (∀ i j, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))}
  let B₀ := {πs : Fin s → Finpartition (Finset.univ : Finset (Fin n)) //
    (∀ i, #(πs i).parts = k + 1) ∧
      (∀ i j, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))}
  let B := (Fin s → Fin (k + 1)) × B₀
  let C := {πs : Fin s → Finpartition (Finset.univ : Finset (Fin (n + 1))) //
    (∀ i, #(πs i).parts = k + 1) ∧
      (∀ i j, (blockMinFinset (πs i)) = (blockMinFinset (πs j)))}
  let castQ (πs : B₀) (i : Fin s) : Finpartition (castSuccFinset n) :=
    finpartitionCastEquiv n (πs.1 i)
  have hcastQ_card (πs : B₀) (i : Fin s) : #(castQ πs i).parts = k + 1 := by
    rw [card_parts_finpartitionCastEquiv, πs.2.1 i]
  have hcastQ_min (πs : B₀) (i j : Fin s) :
      (blockMinFinset (castQ πs i)) = (blockMinFinset (castQ πs j)) := by
    rw [blockMinFinset_finpartitionCastEquiv, blockMinFinset_finpartitionCastEquiv, πs.2.2 i j]
  let blockOf (πs : B₀) (idx : Fin (k + 1)) : Fin (n + 1) :=
    ((blockMinFinset (castQ πs ⟨0, hs⟩)).orderEmbOfFin (by
      rw [card_blockMinFinset, hcastQ_card])) idx
  have hblockOf_mem (πs : B₀) (i : Fin s) (idx : Fin (k + 1)) :
      blockOf πs idx ∈ (blockMinFinset (castQ πs i)) := by
    rw [hcastQ_min πs i ⟨0, hs⟩]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hblockOf_inj (πs : B₀) : Function.Injective (blockOf πs) :=
    RelEmbedding.injective _
  have hmem_castQ (πs : B₀) (i : Fin s) (idx : Fin (k + 1)) :
      blockOf πs idx ∈ castSuccFinset n :=
    (mem_blockMinFinset.1 (hblockOf_mem πs i idx)).1
  let f : A ⊕ B → C := Sum.elim
    (fun ⟨πs, hc, hm⟩ ↦ ⟨fun i ↦ extendLastSingleton (finpartitionCastEquiv n (πs i)),
      fun i ↦ by rw [card_parts_extendLastSingleton, card_parts_finpartitionCastEquiv, hc i],
      fun i j ↦ by
        rw [blockMinFinset_extendLastSingleton, blockMinFinset_extendLastSingleton,
          blockMinFinset_finpartitionCastEquiv, blockMinFinset_finpartitionCastEquiv, hm i j]⟩)
    (fun ⟨idxs, πs⟩ ↦ ⟨fun i ↦
      adjoinLastElem (castQ πs i) ((castQ πs i).part (blockOf πs (idxs i)))
        ((castQ πs i).part_mem.2 (hmem_castQ πs i (idxs i))),
      fun i ↦ by rw [card_parts_adjoinLastElem, hcastQ_card],
      fun i j ↦ by rw [blockMinFinset_adjoinLastElem, blockMinFinset_adjoinLastElem, hcastQ_min]⟩)
  let e : A ⊕ B ≃ C := by
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · rintro (⟨π₁, _⟩ | ⟨idx₁, π₁⟩) (⟨π₂, _⟩ | ⟨idx₂, π₂⟩) hEq
      · congr 1; apply Subtype.ext; funext i
        have hi := congrFun (congrArg Subtype.val hEq) i
        dsimp only [f, Sum.elim] at hi
        have hr := congrArg (fun P ↦ P.restrict (Finset.subset_univ _ : castSuccFinset n ≤ _)) hi
        rw [restrict_extendLastSingleton, restrict_extendLastSingleton] at hr
        exact (finpartitionCastEquiv n).injective hr
      · exfalso
        have hi := congrFun (congrArg Subtype.val hEq) ⟨0, hs⟩
        dsimp only [f, Sum.elim] at hi
        have hp := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) ↦
          P.part (Fin.last n)) hi
        rw [part_extendLastSingleton_last, part_adjoinLastElem_last] at hp
        obtain ⟨x, hx⟩ := (castQ π₂ ⟨0, hs⟩).nonempty_of_mem_parts
          ((castQ π₂ ⟨0, hs⟩).part_mem.2 (hmem_castQ π₂ ⟨0, hs⟩ (idx₂ ⟨0, hs⟩)))
        have hmem : x ∈ ({Fin.last n} : Finset (Fin (n + 1))) :=
          hp ▸ Finset.mem_insert_of_mem hx
        rw [Finset.mem_singleton] at hmem
        exact last_notMem_castSuccFinset n (hmem ▸ (castQ π₂ ⟨0, hs⟩).le
          ((castQ π₂ ⟨0, hs⟩).part_mem.2 (hmem_castQ π₂ ⟨0, hs⟩ (idx₂ ⟨0, hs⟩))) hx)
      · exfalso
        have hi := congrFun (congrArg Subtype.val hEq) ⟨0, hs⟩
        dsimp only [f, Sum.elim] at hi
        have hp := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) ↦
          P.part (Fin.last n)) hi
        rw [part_adjoinLastElem_last, part_extendLastSingleton_last] at hp
        obtain ⟨x, hx⟩ := (castQ π₁ ⟨0, hs⟩).nonempty_of_mem_parts
          ((castQ π₁ ⟨0, hs⟩).part_mem.2 (hmem_castQ π₁ ⟨0, hs⟩ (idx₁ ⟨0, hs⟩)))
        have hmem : x ∈ ({Fin.last n} : Finset (Fin (n + 1))) :=
          hp.symm ▸ Finset.mem_insert_of_mem hx
        rw [Finset.mem_singleton] at hmem
        exact last_notMem_castSuccFinset n (hmem ▸ (castQ π₁ ⟨0, hs⟩).le
          ((castQ π₁ ⟨0, hs⟩).part_mem.2 (hmem_castQ π₁ ⟨0, hs⟩ (idx₁ ⟨0, hs⟩))) hx)
      · have hπ : π₁ = π₂ := Subtype.ext (funext fun i ↦ by
          have hi := congrFun (congrArg Subtype.val hEq) i
          dsimp only [f, Sum.elim] at hi
          have hr := congrArg (fun P ↦ P.restrict (Finset.subset_univ _ : castSuccFinset n ≤ _)) hi
          rw [restrict_adjoinLastElem, restrict_adjoinLastElem] at hr
          exact (finpartitionCastEquiv n).injective hr)
        subst hπ
        have hidx : idx₁ = idx₂ := funext fun i ↦ by
          have hi := congrFun (congrArg Subtype.val hEq) i
          dsimp only [f, Sum.elim] at hi
          have hp := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) ↦
            (P.part (Fin.last n)).erase (Fin.last n)) hi
          rw [part_adjoinLastElem_last, part_adjoinLastElem_last] at hp
          have hna1 : Fin.last n ∉ (castQ π₁ i).part (blockOf π₁ (idx₁ i)) := fun hm ↦
            last_notMem_castSuccFinset n
              ((castQ π₁ i).le ((castQ π₁ i).part_mem.2 (hmem_castQ π₁ i (idx₁ i))) hm)
          have hna2 : Fin.last n ∉ (castQ π₁ i).part (blockOf π₁ (idx₂ i)) := fun hm ↦
            last_notMem_castSuccFinset n
              ((castQ π₁ i).le ((castQ π₁ i).part_mem.2 (hmem_castQ π₁ i (idx₂ i))) hm)
          rw [Finset.erase_insert hna1, Finset.erase_insert hna2] at hp
          have hm1 := mem_blockMinFinset.1 (hblockOf_mem π₁ i (idx₁ i))
          have hm2 := mem_blockMinFinset.1 (hblockOf_mem π₁ i (idx₂ i))
          have hle12 : blockOf π₁ (idx₁ i) ≤ blockOf π₁ (idx₂ i) :=
            hm1.2 _ (hp ▸ (castQ π₁ i).mem_part hm2.1)
          have hle21 : blockOf π₁ (idx₂ i) ≤ blockOf π₁ (idx₁ i) :=
            hm2.2 _ (hp.symm ▸ (castQ π₁ i).mem_part hm1.1)
          exact hblockOf_inj π₁ (le_antisymm hle12 hle21)
        subst hidx; rfl
    · rintro ⟨πs, hc, hm⟩
      let Qs : Fin s → Finpartition (castSuccFinset n) := fun i ↦
        (πs i).restrict (Finset.subset_univ _)
      let π₀ : Fin s → Finpartition (Finset.univ : Finset (Fin n)) := fun i ↦
        (finpartitionCastEquiv n).symm (Qs i)
      have hQπ : ∀ i, finpartitionCastEquiv n (π₀ i) = Qs i := fun i ↦
        (finpartitionCastEquiv n).apply_symm_apply (Qs i)
      by_cases hlast : Fin.last n ∈ (blockMinFinset (πs ⟨0, hs⟩))
      · have hall_sing : ∀ i, (πs i).part (Fin.last n) = {Fin.last n} := fun i ↦
          (mem_blockMinFinset_last_iff _).1 (hm ⟨0, hs⟩ i ▸ hlast)
        have hP_ext : ∀ i, πs i = extendLastSingleton (Qs i) := fun i ↦
          eq_extendLastSingleton_of_part_last_eq (πs i) (hall_sing i)
        refine ⟨Sum.inl ⟨π₀, fun i ↦ ?_, fun i j ↦ ?_⟩, Subtype.ext (funext fun i ↦ ?_)⟩
        · have hQP : #(Qs i).parts + 1 = #(πs i).parts := by
            conv_rhs => rw [hP_ext i, card_parts_extendLastSingleton]
          rw [← card_parts_finpartitionCastEquiv n (π₀ i), hQπ i]
          have := hc i; omega
        · have hmin :
              ∀ l, blockMinFinset (Qs l) = (blockMinFinset (πs l)).erase (Fin.last n) := by
            intro l
            conv_rhs => rw [hP_ext l, blockMinFinset_extendLastSingleton]
            symm
            exact Finset.erase_insert fun hm' ↦
              last_notMem_castSuccFinset n (mem_blockMinFinset.1 hm').1
          have hi : (blockMinFinset (Qs i)) = (blockMinFinset (Qs j)) := by
            rw [hmin i, hmin j, hm i j]
          rw [← hQπ i, ← hQπ j, blockMinFinset_finpartitionCastEquiv,
            blockMinFinset_finpartitionCastEquiv] at hi
          ext x
          have hmem : Fin.castSucc x ∈ (blockMinFinset (π₀ i)).image Fin.castSucc ↔
              Fin.castSucc x ∈ (blockMinFinset (π₀ j)).image Fin.castSucc := by rw [hi]
          simpa [Fin.castSucc_inj] using hmem
        · change extendLastSingleton (finpartitionCastEquiv n (π₀ i)) = πs i
          rw [hQπ i, ← hP_ext i]
      · have hall_ne : ∀ i, (πs i).part (Fin.last n) ≠ {Fin.last n} := fun i ↦
          mt (mem_blockMinFinset_last_iff _).2 (hm ⟨0, hs⟩ i ▸ hlast)
        have hC_mem : ∀ i, (πs i).part (Fin.last n) ∩ castSuccFinset n ∈ (Qs i).parts := fun i ↦ by
          rw [parts_restrict_castSucc (πs i) (hall_ne i)]
          exact Finset.mem_insert_self _ _
        have hC_ins : ∀ i, insert (Fin.last n) ((πs i).part (Fin.last n) ∩ castSuccFinset n) =
            (πs i).part (Fin.last n) := fun i ↦ Finset.ext fun x ↦ by
          simp only [Finset.mem_insert, Finset.mem_inter]
          refine Fin.lastCases ?_ (fun y ↦ ?_) x
          · simp [(πs i).mem_part (Finset.mem_univ (Fin.last n))]
          · have hyc : Fin.castSucc y ∈ castSuccFinset n :=
              Finset.mem_image_of_mem _ (Finset.mem_univ y)
            simp [(Fin.castSucc_lt_last y).ne, hyc]
        have hC_notMem : ∀ i, ((πs i).part (Fin.last n) ∩ castSuccFinset n) ∉
            (πs i).parts.erase ((πs i).part (Fin.last n)) := fun i hCm ↦ by
          obtain ⟨hC_ne, hC_in⟩ := Finset.mem_erase.1 hCm
          obtain ⟨x, hx⟩ := (Qs i).nonempty_of_mem_parts (hC_mem i)
          exact hC_ne ((πs i).eq_of_mem_parts hC_in ((πs i).part_mem.2 (Finset.mem_univ _))
            hx (Finset.inter_subset_left hx))
        have hP_eq : ∀ i, adjoinLastElem (Qs i) ((πs i).part (Fin.last n) ∩ castSuccFinset n)
            (hC_mem i) = πs i := fun i ↦ Finpartition.ext <| by
          rw [parts_adjoinLastElem, hC_ins i,
            parts_restrict_castSucc (πs i) (hall_ne i), Finset.erase_insert (hC_notMem i),
            Finset.insert_erase ((πs i).part_mem.2 (Finset.mem_univ _))]
        have hQ_card : ∀ i, #(Qs i).parts = k + 1 := fun i ↦ by
          rw [← card_parts_adjoinLastElem (Qs i) _ (hC_mem i), hP_eq i, hc i]
        have hQ_min : ∀ i j, (blockMinFinset (Qs i)) = (blockMinFinset (Qs j)) := fun i j ↦ by
          rw [← blockMinFinset_adjoinLastElem (Qs i) _ (hC_mem i),
            ← blockMinFinset_adjoinLastElem (Qs j) _ (hC_mem j), hP_eq i, hP_eq j, hm i j]
        let π₀' : B₀ := ⟨π₀, fun i ↦ by
          rw [← card_parts_finpartitionCastEquiv n (π₀ i), hQπ i, hQ_card i],
          fun i j ↦ by
            have hi := hQ_min i j
            rw [← hQπ i, ← hQπ j, blockMinFinset_finpartitionCastEquiv,
              blockMinFinset_finpartitionCastEquiv] at hi
            ext x
            have hmem : Fin.castSucc x ∈ (blockMinFinset (π₀ i)).image Fin.castSucc ↔
                Fin.castSucc x ∈ (blockMinFinset (π₀ j)).image Fin.castSucc := by rw [hi]
            simpa [Fin.castSucc_inj] using hmem⟩
        have hidx_exists : ∀ i : Fin s, ∃ idx : Fin (k + 1),
            (castQ π₀' i).part (blockOf π₀' idx) = (πs i).part (Fin.last n) ∩ castSuccFinset n := by
          intro i
          let C := (πs i).part (Fin.last n) ∩ castSuccFinset n
          have hCQ : C ∈ (castQ π₀' i).parts := by dsimp [castQ, π₀']; rw [hQπ i]; exact hC_mem i
          have hneC := (castQ π₀' i).nonempty_of_mem_parts hCQ
          let m := C.min' hneC
          have hmC : m ∈ C := Finset.min'_mem C hneC
          have hm_min : m ∈ (blockMinFinset (castQ π₀' i)) := by
            rw [mem_blockMinFinset]
            refine ⟨(castQ π₀' i).le hCQ hmC, fun y hy ↦ ?_⟩
            rw [(castQ π₀' i).part_eq_of_mem hCQ hmC] at hy
            exact C.min'_le y hy
          have hm0 : m ∈ (blockMinFinset (castQ π₀' ⟨0, hs⟩)) := by
            rw [← hcastQ_min π₀' i ⟨0, hs⟩]; exact hm_min
          let iso := (blockMinFinset (castQ π₀' ⟨0, hs⟩)).orderIsoOfFin (by
            rw [card_blockMinFinset, hcastQ_card])
          let idx := iso.symm ⟨m, hm0⟩
          have hidx : blockOf π₀' idx = m := congrArg Subtype.val (iso.apply_symm_apply ⟨m, hm0⟩)
          refine ⟨idx, ?_⟩
          rw [hidx]
          exact (castQ π₀' i).part_eq_of_mem hCQ hmC
        choose idxs hidxs using hidx_exists
        refine ⟨Sum.inr ⟨idxs, π₀'⟩, Subtype.ext (funext fun i ↦ ?_)⟩
        dsimp only [f, Sum.elim]
        have hi_eq : castQ π₀' i = Qs i := hQπ i
        rw [← hP_eq i]
        refine Finpartition.ext ?_
        rw [parts_adjoinLastElem, parts_adjoinLastElem, hidxs i, hi_eq]
  have hcard : Nat.card (Fin s → Fin (k + 1)) = (k + 1) ^ s := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  change Nat.card C = Nat.card A + (k + 1) ^ s * Nat.card B₀
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, hcard]

/-- For every $s \ge 1$ and $n, k \in \mathbb{N}$, the combinatorial block-minima count
`stirlingSecondLevelComb s n k` equals `stirlingSecondLevel s n k`. -/
theorem stirlingSecondLevelComb_eq_stirlingSecondLevel {s : ℕ} (hs : 1 ≤ s) (n k : ℕ) :
    stirlingSecondLevelComb s n k = stirlingSecondLevel s n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [stirlingSecondLevelComb_zero_zero, stirlingSecondLevel_zero_zero]
    | succ k => rw [stirlingSecondLevelComb_zero_succ s k hs, stirlingSecondLevel_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [stirlingSecondLevelComb_succ_zero s n hs, stirlingSecondLevel_succ_zero]
    | succ k =>
      rw [stirlingSecondLevelComb_succ_succ s n k hs, stirlingSecondLevel_succ_succ,
        ih k, ih (k + 1)]

end PartitionBijections

/-! ### Combinatorial specializations at level s = 1 -/

/-- At level $s = 1$, the combinatorial cycle-minima count `stirlingFirstLevelComb 1 n k` agrees
with `Nat.stirlingFirst n k`. -/
@[simp, grind =]
theorem stirlingFirstLevelComb_one_left (n k : ℕ) :
    stirlingFirstLevelComb 1 n k = n.stirlingFirst k := by
  rw [stirlingFirstLevelComb_eq_stirlingFirstLevel le_rfl, stirlingFirstLevel_one_left]

/-- At level $s = 1$, `stirlingFirstLevelComb 1 n k` counts permutations in `Equiv.Perm (Fin n)`
having `k` cycles (`Nat.card` subtype form). -/
theorem stirlingFirstLevelComb_one_eq_natCard (n k : ℕ) :
    stirlingFirstLevelComb 1 n k =
      Nat.card {σ : Equiv.Perm (Fin n) // TauCeti.orbitCount σ = k} := by
  rw [stirlingFirstLevelComb_one_left, Equiv.Perm.natCard_orbitCount_eq (α := Fin n),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- At level $s = 1$, `stirlingFirstLevelComb 1 n k` counts permutations in `Equiv.Perm (Fin n)`
having `k` cycles (`Finset.filter` cardinality form). -/
theorem stirlingFirstLevelComb_one_eq_card_filter (n k : ℕ) :
    stirlingFirstLevelComb 1 n k = #{σ : Equiv.Perm (Fin n) | TauCeti.orbitCount σ = k} := by
  rw [stirlingFirstLevelComb_one_left, Equiv.Perm.card_filter_orbitCount_eq (α := Fin n),
    Fintype.card_fin]

/-- At level $s = 1$, the combinatorial block-minima count `stirlingSecondLevelComb 1 n k`
agrees with `Nat.stirlingSecond n k`. -/
@[simp, grind =]
theorem stirlingSecondLevelComb_one_left (n k : ℕ) :
    stirlingSecondLevelComb 1 n k = n.stirlingSecond k := by
  rw [stirlingSecondLevelComb_eq_stirlingSecondLevel le_rfl, stirlingSecondLevel_one_left]

/-- At level $s = 1$, `stirlingSecondLevelComb 1 n k` counts partitions of `Fin n` into `k`
nonempty blocks (`Finset.filter` cardinality form). -/
theorem stirlingSecondLevelComb_one_eq_card_filter (n k : ℕ) :
    stirlingSecondLevelComb 1 n k =
      #{P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts = k} := by
  rw [stirlingSecondLevelComb_one_left,
    Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k,
    Finset.card_univ, Fintype.card_fin]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness verifying `stirlingFirstLevelComb` and `stirlingSecondLevelComb`
on a concrete non-degenerate level-$2$ instance $(s, n, k) = (2, 3, 2)$. -/
theorem exists_higherLevelStirling_witness :
    stirlingFirstLevelComb 2 3 2 = 5 ∧
      stirlingSecondLevelComb 2 3 2 = 5 := by
  rw [stirlingFirstLevelComb_eq_stirlingFirstLevel (by decide),
    stirlingSecondLevelComb_eq_stirlingSecondLevel (by decide)]
  decide

end Papers.arxiv_2104_09726
