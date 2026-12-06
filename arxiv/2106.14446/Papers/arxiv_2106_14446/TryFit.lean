module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Gan, Bo Li, Xiaowei Wu,
   "Approximately Envy-Free Budget-Feasible Allocation", arXiv:2106.14446,
   https://arxiv.org/abs/2106.14446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14446.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Virtual Budgets, Feasible Configurations, and the `TryFit` Subroutine

This module formalizes Section 4.1 (`Virtual budget and TryFit Subroutine`) of Jiarui Gan, Bo Li,
and Xiaowei Wu, *"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`):

* **Invariants 4.1 & 4.2** (`LevelInvariant`, `BudgetInstance.SizeInvariant`): monotonicity and
  index bound `l(i) ≤ i`, plus virtual-budget size intervals `s(X_i) ∈ (B_{l(i)-1}, B_{l(i)}]`.
* **Algorithm 2** (`main.tex:363–389`, `BudgetInstance.tryFitTimed` / `BudgetInstance.tryFit`):
  iterative bundle-swapping and level-promotion subroutine with `TimeM ℕ` cost tracking.
* **Lemma 4.2** (`main.tex:424–438`, `BudgetInstance.tryFit_maintains_invariants`):
  `TryFit` preserves both the level and size invariants upon success.
* **Lemma 4.3** (`main.tex:440–458`,
  `BudgetInstance.tryFit_isSome_iff_isFeasibleConfig`): `TryFit(X_i, g)` succeeds if and only if
  adding `g` to `X_i` yields a feasible configuration (Definition 4.1).

## Main definitions

* `Papers.arxiv_2106_14446.LevelInvariant`, `.largestAtLevel`
* `Papers.arxiv_2106_14446.BudgetInstance.IsFeasibleSizes`, `.SizeInvariantAt`, `.SizeInvariant`
* `Papers.arxiv_2106_14446.BudgetInstance.tryFitLoop`, `.tryFitTimed`, `.tryFit`

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.isFeasibleSizes_iff_card_le`,
  `.isFeasibleSizes_update_of_le`
* `Papers.arxiv_2106_14446.BudgetInstance.tryFit_maintains_invariants` (Lemma 4.2)
* `Papers.arxiv_2106_14446.BudgetInstance.tryFit_isSome_iff_isFeasibleConfig` (Lemma 4.3)
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.Algorithms.Lean Cslib.GameTheory.FairDivision.Indivisible

/-! ### Level Invariant and Largest Index at a Level -/

/-- **Level invariant** (Invariant 4.1 of `arXiv:2106.14446`): the virtual-budget level map
`l : Fin n → Fin n` is monotone and satisfies `l(i) ≤ i` for every agent `i`. -/
@[expose] def LevelInvariant {n : ℕ} (level : Fin n → Fin n) : Prop :=
  Monotone level ∧ ∀ i : Fin n, level i ≤ i

/-- Largest agent index sharing the same virtual-budget level as `ℓ`. -/
def largestAtLevel {n : ℕ} (level : Fin n → Fin n) (ℓ : Fin n) : Fin n :=
  (Finset.univ.filter fun k : Fin n => level k = level ℓ).max'
    ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, rfl⟩⟩

theorem level_largestAtLevel {n : ℕ} (level : Fin n → Fin n) (ℓ : Fin n) :
    level (largestAtLevel level ℓ) = level ℓ :=
  (Finset.mem_filter.1
    ((Finset.univ.filter fun k : Fin n => level k = level ℓ).max'_mem
      ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, rfl⟩⟩)).2

theorem le_largestAtLevel {n : ℕ} (level : Fin n → Fin n) (ℓ : Fin n) :
    ℓ ≤ largestAtLevel level ℓ :=
  Finset.le_max' (Finset.univ.filter fun k : Fin n => level k = level ℓ) ℓ
    (Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, rfl⟩)

theorem le_largestAtLevel_of_eq {n : ℕ} {level : Fin n → Fin n} {ℓ k : Fin n}
    (h : level k = level ℓ) : k ≤ largestAtLevel level ℓ :=
  Finset.le_max' (Finset.univ.filter fun r : Fin n => level r = level ℓ) k
    (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)

theorem largestAtLevel_idem {n : ℕ} (level : Fin n → Fin n) (ℓ : Fin n) :
    largestAtLevel level (largestAtLevel level ℓ) = largestAtLevel level ℓ :=
  le_antisymm
    (le_largestAtLevel_of_eq
      ((level_largestAtLevel level (largestAtLevel level ℓ)).trans (level_largestAtLevel level ℓ)))
    (le_largestAtLevel level (largestAtLevel level ℓ))

theorem level_lt_of_largestAtLevel_lt {n : ℕ} {level : Fin n → Fin n} (hmono : Monotone level)
    {ℓ k : Fin n} (h : largestAtLevel level ℓ < k) : level ℓ < level k := by
  have hle : level ℓ ≤ level k := hmono ((le_largestAtLevel level ℓ).trans h.le)
  refine lt_of_le_of_ne hle fun hEq => ?_
  exact not_le_of_gt h (le_largestAtLevel_of_eq hEq.symm)

theorem levelInvariant_update_succ {n : ℕ} {level : Fin n → Fin n} (hL : LevelInvariant level)
    {ℓ : Fin n} (hlarge : largestAtLevel level ℓ = ℓ) (hlt : level ℓ < ℓ) :
    LevelInvariant (Function.update level ℓ ⟨(level ℓ).val + 1,
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩) := by
  set nxt : Fin n := ⟨(level ℓ).val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩
  constructor
  · intro a b hab
    by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
    · subst ha hb; exact le_rfl
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb]
      have hgt : level a < level b :=
        level_lt_of_largestAtLevel_lt hL.1 (hlarge.symm ▸ lt_of_le_of_ne hab (Ne.symm hb))
      exact Nat.succ_le_of_lt hgt
    · subst hb
      rw [Function.update_of_ne ha, Function.update_self]
      exact (hL.1 hab).trans (Nat.le_succ (level b).val)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hL.1 hab
  · intro k
    by_cases hk : k = ℓ
    · subst hk
      rw [Function.update_self]
      exact Nat.succ_le_of_lt hlt
    · rw [Function.update_of_ne hk]
      exact hL.2 k

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Feasible Size Profiles -/

/-- A vector of bundle sizes `sz : Fin n → R` is *feasible* if some permutation `σ` of agents
satisfies `sz (σ k) ≤ B_k` for every agent `k`. -/
@[expose] def IsFeasibleSizes (I : BudgetInstance n m R) (sz : Fin n → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, sz (σ k) ≤ I.budget k

theorem isFeasibleConfig_iff_isFeasibleSizes (I : BudgetInstance n m R)
    (A : BundleAllocation n m) :
    I.IsFeasibleConfig A ↔ I.IsFeasibleSizes (fun k => I.bundleSize (A.bundle k)) :=
  ⟨fun ⟨σ, hσ⟩ => ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ, hσ⟩⟩

theorem isFeasibleSizes_of_le (I : BudgetInstance n m R) {sz₁ sz₂ : Fin n → R}
    (hle : ∀ k, sz₁ k ≤ sz₂ k) (h₂ : I.IsFeasibleSizes sz₂) : I.IsFeasibleSizes sz₁ := by
  obtain ⟨σ, hσ⟩ := h₂
  exact ⟨σ, fun k => (hle (σ k)).trans (hσ k)⟩

theorem isFeasibleSizes_comp_perm (I : BudgetInstance n m R) (sz : Fin n → R)
    (τ : Equiv.Perm (Fin n)) :
    I.IsFeasibleSizes (sz ∘ τ) ↔ I.IsFeasibleSizes sz := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.trans τ, fun k => hσ k⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.trans τ.symm, fun k => by
      simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hσ k⟩

/-- Sorting characterization of feasible size vectors when budgets are monotone:
`sz` is feasible iff for every `k : Fin n`, at least `k + 1` coordinates of `sz` are `≤ B_k`. -/
theorem isFeasibleSizes_iff_card_le (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    (sz : Fin n → R) :
    I.IsFeasibleSizes sz ↔
      ∀ k : Fin n, k.val + 1 ≤ (Finset.univ.filter fun r : Fin n => sz r ≤ I.budget k).card := by
  constructor
  · rintro ⟨σ, hσ⟩ k
    let S := Finset.univ.filter fun r : Fin n => r ≤ k
    have hsub : S.image σ ⊆ Finset.univ.filter fun r : Fin n => sz r ≤ I.budget k := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
      have hrk : r ≤ k := (Finset.mem_filter.1 hr).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hσ r).trans (hmono hrk)⟩
    have hcardS : S.card = k.val + 1 := by
      have hEq : S = Finset.Iic k := by ext r; simp [S]
      rw [hEq, Fin.card_Iic]
    calc
      k.val + 1 = S.card := hcardS.symm
      _ = (S.image σ).card := (Finset.card_image_of_injective S σ.injective).symm
      _ ≤ (Finset.univ.filter fun r : Fin n => sz r ≤ I.budget k).card := Finset.card_le_card hsub
  · intro hcard
    refine ⟨Tuple.sort sz, fun k => ?_⟩
    by_contra hgt
    push Not at hgt
    have hsort : Monotone (sz ∘ Tuple.sort sz) := Tuple.monotone_sort sz
    let T := Finset.univ.filter fun r : Fin n => k ≤ r
    have hdisj : Disjoint (T.image (Tuple.sort sz))
        (Finset.univ.filter fun r : Fin n => sz r ≤ I.budget k) := by
      refine Finset.disjoint_left.2 fun x hxT hxL => ?_
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hxT
      have hkr : k ≤ r := (Finset.mem_filter.1 hr).2
      have hlt : I.budget k < sz (Tuple.sort sz r) := lt_of_lt_of_le hgt (hsort hkr)
      exact not_lt_of_ge (Finset.mem_filter.1 hxL).2 hlt
    have hcardT : T.card = n - k.val := by
      have hEq : T = Finset.Ici k := by ext r; simp [T]
      rw [hEq, Fin.card_Ici]
    have hsum : (T.image (Tuple.sort sz)).card +
        (Finset.univ.filter fun r : Fin n => sz r ≤ I.budget k).card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [Finset.card_image_of_injective T (Tuple.sort sz).injective, hcardT] at hsum
    have hk := hcard k
    have hlt := k.isLt
    omega

/-- **Multiset-replacement feasibility lemma**: if `sz` fits budgets `< i`, `i < a`,
`sz i ≤ sz a ≤ B_i`, and adding `δ` to coordinate `a` yields a feasible size vector, then
adding `δ` to coordinate `i` also yields a feasible size vector. -/
theorem isFeasibleSizes_update_of_le (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {sz : Fin n → R} {i a : Fin n} {δ : R} (hia : i < a)
    (hprefix : ∀ r : Fin n, r < i → sz r ≤ I.budget r)
    (hsia : sz i ≤ sz a) (hsaBi : sz a ≤ I.budget i)
    (hfa : I.IsFeasibleSizes (Function.update sz a (sz a + δ))) :
    I.IsFeasibleSizes (Function.update sz i (sz i + δ)) := by
  rw [I.isFeasibleSizes_iff_card_le hmono] at hfa ⊢
  intro k
  by_cases hki : k < i
  · let S := Finset.univ.filter fun r : Fin n => r ≤ k
    have hsub : S ⊆ Finset.univ.filter fun r : Fin n =>
        Function.update sz i (sz i + δ) r ≤ I.budget k := by
      intro r hr
      have hrk : r ≤ k := (Finset.mem_filter.1 hr).2
      have hri : r < i := lt_of_le_of_lt hrk hki
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [Function.update_of_ne hri.ne]
      exact (hprefix r hri).trans (hmono hrk)
    have hcardS : S.card = k.val + 1 := by
      have hEq : S = Finset.Iic k := by ext r; simp [S]
      rw [hEq, Fin.card_Iic]
    exact hcardS ▸ Finset.card_le_card hsub
  · push Not at hki
    have hBiBk : I.budget i ≤ I.budget k := hmono hki
    let SA := Finset.univ.filter fun r : Fin n =>
      Function.update sz i (sz i + δ) r ≤ I.budget k
    let SC := Finset.univ.filter fun r : Fin n =>
      Function.update sz a (sz a + δ) r ≤ I.budget k
    have hcard_le : SC.card ≤ SA.card := by
      let swapIA : Equiv.Perm (Fin n) := Equiv.swap i a
      have hsub : SC.image swapIA ⊆ SA := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
        have hrC : Function.update sz a (sz a + δ) r ≤ I.budget k := (Finset.mem_filter.1 hr).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hri : r = i
        · subst hri
          have hsw : swapIA r = a := Equiv.swap_apply_left r a
          rw [hsw, Function.update_of_ne hia.ne']
          exact hsaBi.trans hBiBk
        · by_cases hra : r = a
          · subst hra
            have hsw : swapIA r = i := Equiv.swap_apply_right i r
            rw [hsw, Function.update_self]
            rw [Function.update_self] at hrC
            linarith
          · have hsw : swapIA r = r := Equiv.swap_apply_of_ne_of_ne hri hra
            rw [hsw, Function.update_of_ne hri]
            simpa only [Function.update_of_ne hra] using hrC
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective SC swapIA.injective] at this
    exact (hfa k).trans hcard_le

/-! ### Size Invariant (Invariant 4.2) and Algorithm 2 (`TryFit`) -/

/-- **Size invariant at a single agent `k`** (Invariant 4.2 of `arXiv:2106.14446`):
`s(X_k) ∈ (B_{l(k) - 1}, B_{l(k)}]` (with no lower bound when `l(k) = 0`). -/
@[expose] def SizeInvariantAt (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (k : Fin n) : Prop :=
  I.bundleSize (alloc.bundle k) ≤ I.budget (level k) ∧
    (0 < (level k).val →
      I.budget ⟨(level k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level k).isLt⟩ <
        I.bundleSize (alloc.bundle k))

/-- **Size invariant** (Invariant 4.2 of `arXiv:2106.14446`) across all agents. -/
@[expose] def SizeInvariant (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) : Prop :=
  ∀ k : Fin n, I.SizeInvariantAt alloc level k

theorem sizeInvariant_relabel_swap (I : BudgetInstance n m R) {alloc : BundleAllocation n m}
    {level : Fin n → Fin n} {i j : Fin n} (hS : I.SizeInvariant alloc level)
    (hlev : level j = level i) :
    I.SizeInvariant (alloc.relabel (Equiv.swap i j)) level := by
  intro k
  by_cases hki : k = i
  · subst hki
    obtain ⟨h1, h2⟩ := hS j
    simpa only [SizeInvariantAt, BundleAllocation.relabel_bundle, Equiv.swap_apply_left,
      ← hlev] using And.intro h1 h2
  · by_cases hkj : k = j
    · subst hkj
      obtain ⟨h1, h2⟩ := hS i
      simpa only [SizeInvariantAt, BundleAllocation.relabel_bundle, Equiv.swap_apply_right,
        hlev] using And.intro h1 h2
    · obtain ⟨h1, h2⟩ := hS k
      simpa only [SizeInvariantAt, BundleAllocation.relabel_bundle,
        Equiv.swap_apply_of_ne_of_ne hki hkj] using And.intro h1 h2

theorem isBudgetFeasible_of_invariants (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n}
    (hL : LevelInvariant level) (hS : I.SizeInvariant alloc level) :
    I.IsBudgetFeasible alloc := by
  intro k
  obtain ⟨hk, _⟩ := hS k
  exact hk.trans (hmono (hL.2 k))

theorem budget_lt_bundleSize_of_level_lt (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n}
    (hS : I.SizeInvariant alloc level) {r a : Fin n} (h : level r < level a) :
    I.budget (level r) < I.bundleSize (alloc.bundle a) := by
  have hpos : 0 < (level a).val := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hle : (level r).val ≤ (level a).val - 1 := Nat.le_sub_one_of_lt h
  obtain ⟨_, hgt⟩ := hS a
  exact (hmono hle).trans_lt (hgt hpos)

/-- Inner loop of Algorithm 2 (`TryFit`) with explicit recursion fuel and
`TimeM ℕ` cost tracking. Each iteration charges `m + 1` for bundle-size comparison, `n` for
finding `largestAtLevel`, and `1` for the swap or level increment. -/
def tryFitLoop (I : BudgetInstance n m R) : ℕ → (alloc : BundleAllocation n m) →
    (Fin n → Fin n) → Fin n → (g : Fin m) → g ∉ alloc.allocatedGoods →
    TimeM ℕ (Option (BundleAllocation n m × (Fin n → Fin n)))
  | 0, alloc, level, ℓ, g, hg =>
    TimeM.tick (m + 1) >>= fun _ =>
      if I.bundleSize (insert g (alloc.bundle ℓ)) ≤ I.budget (level ℓ) then
        pure (some (alloc.giveGood ℓ g hg, level))
      else
        pure none
  | fuel + 1, alloc, level, ℓ, g, hg =>
    TimeM.tick (m + 1) >>= fun _ =>
      if I.bundleSize (insert g (alloc.bundle ℓ)) ≤ I.budget (level ℓ) then
        pure (some (alloc.giveGood ℓ g hg, level))
      else
        TimeM.tick (n + 1) >>= fun _ =>
          let j := largestAtLevel level ℓ
          if j ≠ ℓ then
            let alloc' := alloc.relabel (Equiv.swap ℓ j)
            have hg' : g ∉ alloc'.allocatedGoods := by
              simpa only [alloc', BundleAllocation.allocatedGoods_relabel] using hg
            I.tryFitLoop fuel alloc' level j g hg'
          else if hlt : level ℓ < ℓ then
            let level' := Function.update level ℓ
              ⟨(level ℓ).val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩
            I.tryFitLoop fuel alloc level' ℓ g hg
          else
            pure none

/-- Timed Algorithm 2: `TryFit(X_i, g)` with fuel `2 * n`. -/
def tryFitTimed (I : BudgetInstance n m R) (alloc : BundleAllocation n m) (level : Fin n → Fin n)
    (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    TimeM ℕ (Option (BundleAllocation n m × (Fin n → Fin n))) :=
  I.tryFitLoop (2 * n) alloc level i g hg

/-- Pure output of Algorithm 2: `some (alloc', level')` if successful,
`none` if unsuccessful. -/
@[expose] def tryFit (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    Option (BundleAllocation n m × (Fin n → Fin n)) :=
  (I.tryFitTimed alloc level i g hg).ret

theorem tryFit_eq_loop (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    I.tryFit alloc level i g hg = (I.tryFitLoop (2 * n) alloc level i g hg).ret := by
  have hloop : I.tryFit alloc level i g hg = (I.tryFitTimed alloc level i g hg).ret := rfl
  rw [hloop, tryFitTimed]

theorem tryFitLoop_of_le (I : BudgetInstance n m R) (fuel : ℕ) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (ℓ : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods)
    (hfit : I.bundleSize (insert g (alloc.bundle ℓ)) ≤ I.budget (level ℓ)) :
    (I.tryFitLoop fuel alloc level ℓ g hg).ret = some (alloc.giveGood ℓ g hg, level) := by
  have hfit' : I.bundleSize (insert g (alloc.bundle ℓ)) ≤ I.budget (level ℓ) := hfit
  cases fuel <;> simp [tryFitLoop, ite_eq_left hfit']

theorem tryFitLoop_levelUp (I : BudgetInstance n m R) (fuel : ℕ) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (ℓ : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods)
    (hgt : I.budget (level ℓ) < I.bundleSize (insert g (alloc.bundle ℓ)))
    (heq : largestAtLevel level ℓ = ℓ) (hlt : level ℓ < ℓ) :
    (I.tryFitLoop (fuel + 1) alloc level ℓ g hg).ret =
      (I.tryFitLoop fuel alloc
        (Function.update level ℓ
          ⟨(level ℓ).val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩)
        ℓ g hg).ret := by
  have hgt' : I.budget (level ℓ) < I.bundleSize (insert g (alloc.bundle ℓ)) := hgt
  simp only [tryFitLoop, TimeM.ret_bind, ite_eq_right (not_le_of_gt hgt'), heq, ne_eq,
    not_true_eq_false, ↓reduceIte, dite_eq_left hlt]

theorem tryFitLoop_none (I : BudgetInstance n m R) (fuel : ℕ) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (ℓ : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods)
    (hgt : I.budget (level ℓ) < I.bundleSize (insert g (alloc.bundle ℓ)))
    (heq : largestAtLevel level ℓ = ℓ) (hnlt : ¬ level ℓ < ℓ) :
    (I.tryFitLoop (fuel + 1) alloc level ℓ g hg).ret = none := by
  have hgt' : I.budget (level ℓ) < I.bundleSize (insert g (alloc.bundle ℓ)) := hgt
  simp only [tryFitLoop, TimeM.ret_bind, ite_eq_right (not_le_of_gt hgt'), heq, ne_eq,
    not_true_eq_false, ↓reduceIte, dite_eq_right hnlt, TimeM.ret_pure]

theorem tryFitLoop_time_le (I : BudgetInstance n m R) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m) (level : Fin n → Fin n) (ℓ : Fin n)
      (g : Fin m) (hg : g ∉ alloc.allocatedGoods),
      (I.tryFitLoop fuel alloc level ℓ g hg).time ≤ (fuel + 1) * (m + n + 2)
  | 0, alloc, level, ℓ, g, hg => by
    simp only [tryFitLoop, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp only [TimeM.time_pure] <;> omega
  | fuel + 1, alloc, level, ℓ, g, hg => by
    simp only [tryFitLoop, TimeM.time_bind, TimeM.time_tick]
    have hmul : (fuel + 1 + 1) * (m + n + 2) = (fuel + 1) * (m + n + 2) + (m + n + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    split_ifs with hfit hne hlt
    · simp only [TimeM.time_pure]
      have : 0 ≤ (fuel + 1) * (m + n + 2) := Nat.zero_le _
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have ih := I.tryFitLoop_time_le fuel (alloc.relabel (Equiv.swap ℓ (largestAtLevel level ℓ)))
        level (largestAtLevel level ℓ) g
        (by simpa only [BundleAllocation.allocatedGoods_relabel] using hg)
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have ih := I.tryFitLoop_time_le fuel alloc
        (Function.update level ℓ ⟨(level ℓ).val + 1,
          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩) ℓ g hg
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have : 0 ≤ (fuel + 1) * (m + n + 2) := Nat.zero_le _
      omega

theorem tryFitTimed_time_le (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    (I.tryFitTimed alloc level i g hg).time ≤ (2 * n + 1) * (m + n + 2) :=
  I.tryFitLoop_time_le (2 * n) alloc level i g hg

private theorem not_isFeasibleConfig_of_blocked (I : BudgetInstance n m R)
    (hmono : Monotone I.budget) {alloc : BundleAllocation n m} {level : Fin n → Fin n} {ℓ : Fin n}
    {g : Fin m} {hg : g ∉ alloc.allocatedGoods}
    (hL : LevelInvariant level) (hS_other : ∀ k : Fin n, k ≠ ℓ → I.SizeInvariantAt alloc level k)
    (hfit : I.budget (level ℓ) < I.bundleSize (insert g (alloc.bundle ℓ)))
    (hlarge : largestAtLevel level ℓ = ℓ) (hleq : level ℓ = ℓ) :
    ¬ I.IsFeasibleConfig (alloc.giveGood ℓ g hg) := by
  intro hfeas
  rw [I.isFeasibleConfig_iff_isFeasibleSizes, I.isFeasibleSizes_iff_card_le hmono] at hfeas
  have hcard := hfeas ℓ
  have hsub : (Finset.univ.filter fun r : Fin n =>
      I.bundleSize ((alloc.giveGood ℓ g hg).bundle r) ≤ I.budget ℓ) ⊆
      Finset.univ.filter fun r : Fin n => r < ℓ := by
    intro r hr
    have hle := (Finset.mem_filter.1 hr).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · rw [BundleAllocation.giveGood_bundle_self] at hle
      have hfit' : I.budget ℓ < I.bundleSize (insert g (alloc.bundle ℓ)) := by
        rwa [hleq] at hfit
      exact not_lt_of_ge hle hfit'
    · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hlt.ne'] at hle
      have hlgt : level ℓ < level r := level_lt_of_largestAtLevel_lt hL.1 (hlarge.symm ▸ hlt)
      have hpos : 0 < (level r).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlgt
      have hle' : (level ℓ).val ≤ (level r).val - 1 := Nat.le_sub_one_of_lt hlgt
      have hlt2 : I.budget ℓ < I.bundleSize (alloc.bundle r) := by
        rw [← hleq]
        exact (hmono hle').trans_lt ((hS_other r hlt.ne').2 hpos)
      exact not_lt_of_ge hle hlt2
  have hcard_lt : (Finset.univ.filter fun r : Fin n => r < ℓ).card = ℓ.val := by
    have hEq : (Finset.univ.filter fun r : Fin n => r < ℓ) = Finset.Iio ℓ := by ext r; simp
    rw [hEq, Fin.card_Iio]
  have := (hcard.trans (Finset.card_le_card hsub)).trans_eq hcard_lt
  omega

private theorem tryFitLoop_spec (I : BudgetInstance n m R) (hmono : Monotone I.budget) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m) (level : Fin n → Fin n) (ℓ : Fin n)
      (g : Fin m) (hg : g ∉ alloc.allocatedGoods),
      LevelInvariant level →
      (∀ k : Fin n, k ≠ ℓ → I.SizeInvariantAt alloc level k) →
      (0 < (level ℓ).val →
        I.budget ⟨(level ℓ).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level ℓ).isLt⟩ <
          I.bundleSize (insert g (alloc.bundle ℓ))) →
      2 * (n - 1 - (level ℓ).val) + (if largestAtLevel level ℓ = ℓ then 0 else 1) ≤ fuel →
      match (I.tryFitLoop fuel alloc level ℓ g hg).ret with
      | some (alloc', level') =>
        LevelInvariant level' ∧
        I.SizeInvariant alloc' level' ∧
        (∀ k : Fin n, k < ℓ → level' k = level k) ∧
        (∀ k : Fin n, level k ≤ level' k) ∧
        ∃ σ : Equiv.Perm (Fin n),
          (∀ k : Fin n, k < ℓ → σ k = k) ∧
          alloc' = (alloc.giveGood ℓ g hg).relabel σ
      | none => ¬ I.IsFeasibleConfig (alloc.giveGood ℓ g hg) := by
  intro fuel
  induction fuel with
  | zero =>
    intro alloc level ℓ g hg hL hS_other hS_low hfuel
    simp only [tryFitLoop, TimeM.ret_bind]
    split_ifs with hfit
    · simp only [TimeM.ret_pure]
      refine ⟨hL, fun k => ?_, fun _ _ => trivial, fun _ => le_rfl, Equiv.refl _,
        fun _ _ => rfl, ?_⟩
      · by_cases hk : k = ℓ
        · subst hk
          exact ⟨by simpa only [BundleAllocation.giveGood_bundle_self] using hfit,
            fun h => by simpa only [BundleAllocation.giveGood_bundle_self] using hS_low h⟩
        · simpa only [SizeInvariantAt, BundleAllocation.giveGood_bundle_of_ne _ _ _ hk]
            using hS_other k hk
      · ext k x; simp
    · simp only [TimeM.ret_pure]
      push Not at hfit
      have hmax : (level ℓ).val = n - 1 := by
        have hlt := (level ℓ).isLt
        omega
      have hlarge : largestAtLevel level ℓ = ℓ := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hfuel
        omega
      have hleq : level ℓ = ℓ := by
        apply Fin.ext
        have h1 : (level ℓ).val ≤ ℓ.val := hL.2 ℓ
        have h2 : ℓ.val < n := ℓ.isLt
        omega
      exact I.not_isFeasibleConfig_of_blocked hmono hL hS_other hfit hlarge hleq
  | succ fuel ih =>
    intro alloc level ℓ g hg hL hS_other hS_low hfuel
    simp only [tryFitLoop, TimeM.ret_bind]
    by_cases hfit : I.bundleSize (insert g (alloc.bundle ℓ)) ≤ I.budget (level ℓ)
    · rw [ite_eq_left hfit]
      simp only [TimeM.ret_pure]
      refine ⟨hL, fun k => ?_, fun _ _ => trivial, fun _ => le_rfl, Equiv.refl _,
        fun _ _ => rfl, ?_⟩
      · by_cases hk : k = ℓ
        · subst hk
          exact ⟨by simpa only [BundleAllocation.giveGood_bundle_self] using hfit,
            fun h => by simpa only [BundleAllocation.giveGood_bundle_self] using hS_low h⟩
        · simpa only [SizeInvariantAt, BundleAllocation.giveGood_bundle_of_ne _ _ _ hk]
            using hS_other k hk
      · ext k x; simp
    · rw [ite_eq_right hfit]
      simp only [TimeM.ret_bind]
      push Not at hfit
      set j := largestAtLevel level ℓ
      by_cases hne : j ≠ ℓ
      · rw [ite_eq_left hne]
        have hlt_j : ℓ < j := lt_of_le_of_ne (le_largestAtLevel level ℓ) hne.symm
        let sw := Equiv.swap ℓ j
        let alloc' := alloc.relabel sw
        have hg' : g ∉ alloc'.allocatedGoods := by
          simpa only [alloc', BundleAllocation.allocatedGoods_relabel] using hg
        have hlev_j : level j = level ℓ := level_largestAtLevel level ℓ
        have hS_other' : ∀ k : Fin n, k ≠ j → I.SizeInvariantAt alloc' level k := by
          intro k hkj
          by_cases hkℓ : k = ℓ
          · subst hkℓ
            have hsw : sw k = j := Equiv.swap_apply_left k j
            simpa only [SizeInvariantAt, alloc', BundleAllocation.relabel_bundle, hsw, ← hlev_j]
              using hS_other j hne
          · have hsw : sw k = k := Equiv.swap_apply_of_ne_of_ne hkℓ hkj
            simpa only [SizeInvariantAt, alloc', BundleAllocation.relabel_bundle, hsw]
              using hS_other k hkℓ
        have hS_low' : 0 < (level j).val →
            I.budget ⟨(level j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level j).isLt⟩ <
              I.bundleSize (insert g (alloc'.bundle j)) := by
          intro h
          have hsw : sw j = ℓ := Equiv.swap_apply_right ℓ j
          have h' : 0 < (level ℓ).val := hlev_j ▸ h
          simpa only [alloc', BundleAllocation.relabel_bundle, hsw, hlev_j] using hS_low h'
        have hfuel' : 2 * (n - 1 - (level j).val) +
            (if largestAtLevel level j = j then 0 else 1) ≤ fuel := by
          have hidem : largestAtLevel level j = j := largestAtLevel_idem level ℓ
          rw [ite_eq_left hidem, hlev_j]
          rw [ite_eq_right hne] at hfuel
          omega
        have hres := ih alloc' level j g hg' hL hS_other' hS_low' hfuel'
        have hgive_eq : alloc'.giveGood j g hg' = (alloc.giveGood ℓ g hg).relabel sw := by
          ext k x
          by_cases hkj : k = j
          · rw [hkj]
            simp [alloc', sw]
          · by_cases hkℓ : k = ℓ
            · rw [hkℓ]
              simp [alloc', sw, BundleAllocation.giveGood_bundle_of_ne _ _ _ hne,
                BundleAllocation.giveGood_bundle_of_ne _ _ _ hne.symm]
            · have hsw : sw k = k := Equiv.swap_apply_of_ne_of_ne hkℓ hkj
              simp [alloc', sw, hsw, BundleAllocation.giveGood_bundle_of_ne _ _ _ hkj,
                BundleAllocation.giveGood_bundle_of_ne _ _ _ hkℓ]
        cases hEq : (I.tryFitLoop fuel alloc' level j g hg').ret with
        | none =>
          rw [hEq] at hres
          rw [hgive_eq, I.isFeasibleConfig_relabel_iff] at hres
          exact hres
        | some res =>
          rcases res with ⟨alloc₂, level₂⟩
          rw [hEq] at hres
          obtain ⟨hL₂, hS₂, hfixL, hincL, σ, hfixσ, hA₂⟩ := hres
          refine ⟨hL₂, hS₂, fun k hk => hfixL k (hk.trans hlt_j), hincL, σ.trans sw, ?_, ?_⟩
          · intro k hk
            have hk_lt_j : k < j := hk.trans hlt_j
            rw [Equiv.trans_apply, hfixσ k hk_lt_j]
            exact Equiv.swap_apply_of_ne_of_ne hk.ne hk_lt_j.ne
          · rw [hA₂, hgive_eq]
            ext k x
            simp only [BundleAllocation.relabel_bundle, Equiv.trans_apply]
      · rw [ite_eq_right hne]
        push Not at hne
        by_cases hlt : level ℓ < ℓ
        · rw [dite_eq_left hlt]
          set nxt : Fin n := ⟨(level ℓ).val + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt⟩
          let level' := Function.update level ℓ nxt
          have hL' : LevelInvariant level' := levelInvariant_update_succ hL hne hlt
          have hS_other' : ∀ k : Fin n, k ≠ ℓ → I.SizeInvariantAt alloc level' k := by
            intro k hk
            simpa only [SizeInvariantAt, level', Function.update_of_ne hk] using hS_other k hk
          have hS_low' : 0 < (level' ℓ).val →
              I.budget ⟨(level' ℓ).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level' ℓ).isLt⟩ <
                I.bundleSize (insert g (alloc.bundle ℓ)) := by
            intro _
            have hpred : (⟨(level' ℓ).val - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level' ℓ).isLt⟩ : Fin n) = level ℓ := by
              apply Fin.ext
              simp only [level', Function.update_self, nxt, Nat.add_sub_cancel]
            rw [hpred]
            exact hfit
          have hfuel' : 2 * (n - 1 - (level' ℓ).val) +
              (if largestAtLevel level' ℓ = ℓ then 0 else 1) ≤ fuel := by
            have hval : (level' ℓ).val = (level ℓ).val + 1 := by
              simp only [level', Function.update_self, nxt]
            have hlt_n : (level ℓ).val + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ.isLt
            rw [ite_eq_left hne] at hfuel
            rw [hval]
            split_ifs <;> omega
          have hres := ih alloc level' ℓ g hg hL' hS_other' hS_low' hfuel'
          cases hEq : (I.tryFitLoop fuel alloc level' ℓ g hg).ret with
          | none =>
            rw [hEq] at hres
            exact hres
          | some res =>
            rcases res with ⟨alloc₂, level₂⟩
            rw [hEq] at hres
            obtain ⟨hL₂, hS₂, hfixL, hincL, σ, hfixσ, hA₂⟩ := hres
            refine ⟨hL₂, hS₂, ?_, ?_, σ, hfixσ, hA₂⟩
            · intro k hk
              rw [hfixL k hk]
              exact Function.update_of_ne hk.ne _ level
            · intro k
              by_cases hk : k = ℓ
              · subst hk
                have hstep : level k ≤ level' k := by
                  simp only [level', Function.update_self, nxt]
                  exact Nat.le_succ (level k).val
                exact hstep.trans (hincL k)
              · simpa only [level', Function.update_of_ne hk] using hincL k
        · rw [dite_eq_right hlt]
          simp only [TimeM.ret_pure]
          have hleq : level ℓ = ℓ := le_antisymm (hL.2 ℓ) (not_lt.1 hlt)
          exact I.not_isFeasibleConfig_of_blocked hmono hL hS_other hfit hne hleq

/-- Full specification of `TryFit(X_i, g)` (Algorithm 2): combines invariants, index-fixing
relabeling, level monotonicity, and failure infeasibility. -/
theorem tryFit_spec (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n}
    (hL : LevelInvariant level) (hS : I.SizeInvariant alloc level)
    (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    match I.tryFit alloc level i g hg with
    | some (alloc', level') =>
      LevelInvariant level' ∧
      I.SizeInvariant alloc' level' ∧
      (∀ k : Fin n, k < i → level' k = level k) ∧
      (∀ k : Fin n, level k ≤ level' k) ∧
      ∃ σ : Equiv.Perm (Fin n),
        (∀ k : Fin n, k < i → σ k = k) ∧
        alloc' = (alloc.giveGood i g hg).relabel σ
    | none => ¬ I.IsFeasibleConfig (alloc.giveGood i g hg) := by
  have hS_low : 0 < (level i).val →
      I.budget ⟨(level i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (level i).isLt⟩ <
        I.bundleSize (insert g (alloc.bundle i)) :=
    fun h => lt_of_lt_of_le ((hS i).2 h) (I.bundleSize_le_insert g _)
  have hfuel : 2 * (n - 1 - (level i).val) + (if largestAtLevel level i = i then 0 else 1) ≤
      2 * n := by
    have hlt := i.isLt
    split_ifs <;> omega
  exact I.tryFitLoop_spec hmono (2 * n) alloc level i g hg hL (fun k _ => hS k) hS_low hfuel

/-- **Lemma 4.2** of `arXiv:2106.14446`:
Whenever `TryFit(X_i, g)` succeeds and commits `(alloc', level')`, both the level invariant and
the size invariant are maintained. -/
theorem tryFit_maintains_invariants (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n}
    (hL : LevelInvariant level) (hS : I.SizeInvariant alloc level)
    {i : Fin n} {g : Fin m} {hg : g ∉ alloc.allocatedGoods}
    {alloc' : BundleAllocation n m} {level' : Fin n → Fin n}
    (hres : I.tryFit alloc level i g hg = some (alloc', level')) :
    LevelInvariant level' ∧ I.SizeInvariant alloc' level' := by
  have h := I.tryFit_spec hmono hL hS i g hg
  rw [hres] at h
  exact ⟨h.1, h.2.1⟩

/-- **Lemma 4.3** of `arXiv:2106.14446`:
`TryFit(X_i, g)` is successful if and only if `{X_1, …, X_i + g, …, X_n}` is a feasible
configuration. -/
theorem tryFit_isSome_iff_isFeasibleConfig (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n}
    (hL : LevelInvariant level) (hS : I.SizeInvariant alloc level)
    (i : Fin n) (g : Fin m) (hg : g ∉ alloc.allocatedGoods) :
    (I.tryFit alloc level i g hg).isSome ↔ I.IsFeasibleConfig (alloc.giveGood i g hg) := by
  have h := I.tryFit_spec hmono hL hS i g hg
  cases hEq : I.tryFit alloc level i g hg with
  | none =>
    rw [hEq] at h
    simpa only [Option.isSome_none, Bool.false_eq_true, false_iff] using h
  | some res =>
    rcases res with ⟨alloc', level'⟩
    rw [hEq] at h
    obtain ⟨hL', hS', -, -, σ, -, hA'⟩ := h
    simp only [Option.isSome_some, true_iff]
    refine ⟨σ, ?_⟩
    rw [← hA']
    exact I.isBudgetFeasible_of_invariants hmono hL' hS'

attribute [nolint defsWithUnderscore] IsFeasibleSizes SizeInvariantAt SizeInvariant tryFitLoop
  tryFitTimed tryFit

end BudgetInstance

attribute [nolint defsWithUnderscore] LevelInvariant largestAtLevel

end Papers.arxiv_2106_14446
