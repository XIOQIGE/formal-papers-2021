module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.Prelims
import Mathlib.Tactic.Linarith

/-!
# Character Decomposition for the Penalty-Parameterized Algorithm (`thm:q:fpt`)

This module proves the structural character-splitting theorems underlying the randomized `FPT`
algorithm parameterized by penalty `q` (`thm:q:fpt`, `main.tex:234-240`):

Given a terminal set `R ⊆ V(Q⃗_m)` satisfying Assumption 1 and a character `c : Fin m`, let
`R₀ = {t ∈ R | t c = false}`, `R₁ = {t ∈ R | t c = true}`, `y* = lca R₁`,
`x* = Function.update y* c false`, `R₀' = insert x* R₀`, and
`R₁' = R₁.image (fun t j ↦ t j && !y* j)`.

## Main definitions

* `splitZeroRaw`, `splitOneRaw`: the unprojected split subproblems `R₀'` and `R₁'`.
* `splitZeroActive`, `splitOneActive`: the Assumption-1 reduced split subproblems restricted to
  their active coordinate sets `A₀ = activeChars R₀'` and `A₁ = activeChars R₁'`.
* `conflictDeg`: degree of character `c` in `conflictGraph R`.

## Main results

* `activeChars_split_card_add`: `|A₀| + |A₁| = m - 1 + conflictDeg R c` with `|A₀| < m` and
  `|A₁| < m`.
* `optCost_le_split`: unconditionally `optCost m R ≤ optCost |A₀| R₀_act + 1 + optCost |A₁| R₁_act`
  (zero false positives).
* `optCost_eq_split_of_good`: if `c` is good in some optimal Steiner arborescence `T`, equality
  holds and `optPenalty R₀_act + optPenalty R₁_act = optPenalty R - conflictDeg R c`.
* `optCost_eq_split_of_isolated`: if `conflictDeg R c = 0`, equality holds deterministically and
  `optPenalty R₀_act + optPenalty R₁_act = optPenalty R`.
* `two_mul_bad_mod_lt`: when `4 * q < m ≤ 2 ^ B` and `|B_set| ≤ q`, strictly fewer than half of
  the residues `r < 2 ^ B` have `r % m ∈ B_set`.
-/

public section

namespace Papers.arxiv_2110_02830

/-! ### Split Subproblems and Active-Coordinate Algebra -/

/-- The `0`-side raw split subproblem `R₀' = insert (update (lca R₁) c false) {t ∈ R | t c = 0}`.
-/
def splitZeroRaw {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) : Finset (QVertex m) :=
  let R₀ := R.filter fun t ↦ t c = false
  let R₁ := R.filter fun t ↦ t c = true
  let xStar := Function.update (lca R₁) c false
  insert xStar R₀

/-- The `1`-side raw split subproblem `R₁' = {t ∧ ¬(lca R₁) | t ∈ R, t c = 1}`. -/
def splitOneRaw {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) : Finset (QVertex m) :=
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  R₁.image fun t j ↦ t j && !yStar j

/-- The reduced `0`-side subproblem restricted to its active coordinates. -/
noncomputable def splitZeroActive {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    Finset (QVertex (activeChars (splitZeroRaw R c)).card) :=
  (splitZeroRaw R c).image (restrictVertex (activeChars (splitZeroRaw R c)))

/-- The reduced `1`-side subproblem restricted to its active coordinates. -/
noncomputable def splitOneActive {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    Finset (QVertex (activeChars (splitOneRaw R c)).card) :=
  (splitOneRaw R c).image (restrictVertex (activeChars (splitOneRaw R c)))

/-- The number of characters conflicting with `c` in `R` (degree of `c` in `conflictGraph R`). -/
def conflictDeg {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) : ℕ :=
  (Finset.univ.filter fun w : Fin m ↦ w ≠ c ∧ HasThreeGametes R c w).card

theorem mem_splitZeroRaw_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m} {v : QVertex m} :
    v ∈ splitZeroRaw R c ↔
      v = Function.update (lca (R.filter fun t ↦ t c = true)) c false ∨
        (v ∈ R ∧ v c = false) := by
  simp [splitZeroRaw]

theorem mem_splitOneRaw_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m} {v : QVertex m} :
    v ∈ splitOneRaw R c ↔
      ∃ t ∈ R, t c = true ∧
        (fun j ↦ t j && !(lca (R.filter fun u ↦ u c = true) j)) = v := by
  simp [splitOneRaw, and_assoc]

theorem mem_splitZeroActive_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m}
    {v : QVertex (activeChars (splitZeroRaw R c)).card} :
    v ∈ splitZeroActive R c ↔
      ∃ u ∈ splitZeroRaw R c, restrictVertex (activeChars (splitZeroRaw R c)) u = v := by
  simp [splitZeroActive]

theorem mem_splitOneActive_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m}
    {v : QVertex (activeChars (splitOneRaw R c)).card} :
    v ∈ splitOneActive R c ↔
      ∃ u ∈ splitOneRaw R c, restrictVertex (activeChars (splitOneRaw R c)) u = v := by
  simp [splitOneActive]

theorem conflictDeg_eq_card_threeGametes {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    conflictDeg R c =
      (Finset.univ.filter fun w : Fin m ↦ w ≠ c ∧ HasThreeGametes R c w).card := by
  rfl

theorem conflictDeg_eq_card_adj {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (c : Fin m) [DecidablePred fun w ↦ (conflictGraph R).Adj c w] :
    conflictDeg R c =
      (Finset.univ.filter fun w : Fin m ↦ (conflictGraph R).Adj c w).card := by
  rw [conflictDeg]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, conflictGraph_adj_iff hA, ne_comm]

theorem hasAssumption1_splitZeroActive {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    HasAssumption1 (splitZeroActive R c) :=
  hasAssumption1_restrict_active (splitZeroRaw R c)

theorem hasAssumption1_splitOneActive {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    HasAssumption1 (splitOneActive R c) :=
  hasAssumption1_restrict_active (splitOneRaw R c)

theorem splitZeroRaw_nonempty {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    (splitZeroRaw R c).Nonempty :=
  Finset.insert_nonempty _ _

theorem splitOneRaw_nonempty {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R) (c : Fin m) :
    (splitOneRaw R c).Nonempty := by
  obtain ⟨_, t₁, ht₁, h1⟩ := (hasAssumption1_iff.mp hA) c
  exact Finset.Nonempty.image ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, h1⟩⟩ _

private theorem lca_filter_true_self {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    lca (R.filter fun t ↦ t c = true) c = true :=
  lca_apply_eq_true.mpr fun _ ht ↦ (Finset.mem_filter.mp ht).2

theorem constOneChars_splitZeroRaw_eq_empty {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) (c : Fin m) :
    constOneChars (splitZeroRaw R c) = ∅ := by
  ext w
  simp only [mem_constOneChars_iff, Finset.notMem_empty, iff_false]
  intro hall
  let R₀ := R.filter fun t ↦ t c = false
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  let xStar := Function.update yStar c false
  by_cases hwc : w = c
  · subst hwc
    have hx : xStar w = true := hall xStar (Finset.mem_insert_self _ _)
    simp [xStar] at hx
  · cases hy : yStar w
    · have hx : xStar w = true := hall xStar (Finset.mem_insert_self _ _)
      simp [xStar, hwc, hy] at hx
    · obtain ⟨⟨t₀, ht₀, ht₀w⟩, _⟩ := (hasAssumption1_iff.mp hA) w
      have ht₀c : t₀ c = false := by
        cases hc : t₀ c
        · rfl
        · have ht₁ : t₀ ∈ R₁ := Finset.mem_filter.mpr ⟨ht₀, hc⟩
          have hw1 : t₀ w = true := lca_isAncestor ht₁ w hy
          exact absurd (ht₀w.symm.trans hw1) (by decide)
      have ht₀_mem : t₀ ∈ splitZeroRaw R c :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht₀, ht₀c⟩)
      have hw1 := hall t₀ ht₀_mem
      exact Bool.noConfusion (ht₀w.symm.trans hw1)

theorem constOneChars_splitOneRaw_eq_empty {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) (c : Fin m) :
    constOneChars (splitOneRaw R c) = ∅ := by
  ext w
  simp only [mem_constOneChars_iff, Finset.notMem_empty, iff_false]
  intro hall
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  obtain ⟨_, t₁, ht₁, ht₁c⟩ := (hasAssumption1_iff.mp hA) c
  have ht₁R₁ : t₁ ∈ R₁ := Finset.mem_filter.mpr ⟨ht₁, ht₁c⟩
  cases hy : yStar w
  · obtain ⟨t₀, ht₀R₁, h0⟩ := lca_apply_eq_false.mp hy
    have hmem : (fun j ↦ t₀ j && !yStar j) ∈ splitOneRaw R c :=
      Finset.mem_image_of_mem _ ht₀R₁
    have h1 := hall _ hmem
    simp [h0] at h1
  · have hmem : (fun j ↦ t₁ j && !yStar j) ∈ splitOneRaw R c :=
      Finset.mem_image_of_mem _ ht₁R₁
    have h1 := hall _ hmem
    simp [hy] at h1

theorem mem_activeChars_splitZeroRaw_not_self {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    c ∉ activeChars (splitZeroRaw R c) := by
  intro hc
  obtain ⟨_, ⟨t, ht, ht1⟩⟩ := (Finset.mem_filter.mp hc).2
  rcases Finset.mem_insert.mp ht with rfl | ht0
  · simp at ht1
  · exact Bool.noConfusion ((Finset.mem_filter.mp ht0).2.symm.trans ht1)

theorem mem_activeChars_splitOneRaw_not_self {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    c ∉ activeChars (splitOneRaw R c) := by
  intro hc
  obtain ⟨_, ⟨t, ht, ht1⟩⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
  have hy := lca_filter_true_self R c
  simp [hy] at ht1

/-- Every coordinate `w ≠ c` is active in at least one of the two split subproblems. -/
theorem activeChars_split_union {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (c : Fin m) :
    activeChars (splitZeroRaw R c) ∪ activeChars (splitOneRaw R c) = Finset.univ.erase c := by
  ext w
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h hw
    subst hw
    rcases h with h0 | h1
    · exact mem_activeChars_splitZeroRaw_not_self R w h0
    · exact mem_activeChars_splitOneRaw_not_self R w h1
  · intro hwc
    let R₀ := R.filter fun t ↦ t c = false
    let R₁ := R.filter fun t ↦ t c = true
    let yStar := lca R₁
    let xStar := Function.update yStar c false
    obtain ⟨⟨t₀, ht₀, ht₀w⟩, ⟨t₁, ht₁, ht₁w⟩⟩ := (hasAssumption1_iff.mp hA) w
    cases hy : yStar w
    · -- `yStar w = false`: `xStar w = false` and some `s₀ ∈ R₁` has `s₀ w = false`.
      have hx0 : xStar w = false := by simp [xStar, hwc, hy]
      cases ht₁c : t₁ c
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          ⟨xStar, Finset.mem_insert_self _ _, hx0⟩,
          ⟨t₁, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht₁, ht₁c⟩), ht₁w⟩⟩
      · right
        obtain ⟨s₀, hs₀, hs₀0⟩ := lca_apply_eq_false.mp hy
        refine mem_activeChars_iff.mpr ⟨
          ⟨fun j ↦ s₀ j && !yStar j, Finset.mem_image_of_mem _ hs₀, by simp [hs₀0]⟩,
          ⟨fun j ↦ t₁ j && !yStar j,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₁, ht₁c⟩), by simp [ht₁w, hy]⟩⟩
    · -- `yStar w = true`: `xStar w = true`, and `t₀` must lie in `R₀`.
      left
      have ht₀c : t₀ c = false := by
        cases hc : t₀ c
        · rfl
        · have hw1 := lca_isAncestor (Finset.mem_filter.mpr ⟨ht₀, hc⟩) w hy
          exact absurd (ht₀w.symm.trans hw1) (by decide)
      exact mem_activeChars_iff.mpr ⟨
        ⟨t₀, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht₀, ht₀c⟩), ht₀w⟩,
        ⟨xStar, Finset.mem_insert_self _ _, by simp [xStar, hwc, hy]⟩⟩

/-- A coordinate `w` is active in BOTH split subproblems iff `w ≠ c` and `HasThreeGametes R c w`
(equivalently, `(conflictGraph R).Adj c w`). -/
theorem activeChars_split_inter {m : ℕ} {R : Finset (QVertex m)} (c : Fin m) :
    activeChars (splitZeroRaw R c) ∩ activeChars (splitOneRaw R c) =
      Finset.univ.filter fun w : Fin m ↦ w ≠ c ∧ HasThreeGametes R c w := by
  ext w
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  set R₀ := R.filter fun t ↦ t c = false
  set R₁ := R.filter fun t ↦ t c = true
  set yStar := lca R₁
  set xStar := Function.update yStar c false
  have hS0 : splitZeroRaw R c = insert xStar R₀ := rfl
  have hS1 : splitOneRaw R c = R₁.image (fun t j ↦ t j && !yStar j) := rfl
  constructor
  · rintro ⟨h0, h1⟩
    have hwc : w ≠ c := by
      intro h; subst h; exact mem_activeChars_splitOneRaw_not_self R w h1
    rw [mem_activeChars_iff] at h0 h1
    obtain ⟨_, u₁, hu₁_mem, hu₁w⟩ := h1
    rw [hS1] at hu₁_mem
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hu₁_mem
    obtain ⟨ht₁R, ht₁c⟩ := Finset.mem_filter.mp ht₁
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu₁w
    obtain ⟨ht₁w, hy0⟩ := hu₁w
    obtain ⟨s₀, hs₀, hs₀0⟩ := lca_apply_eq_false.mp hy0
    obtain ⟨hs₀R, hs₀c⟩ := Finset.mem_filter.mp hs₀
    obtain ⟨_, v₁, hv₁_mem, hv₁w⟩ := h0
    rw [hS0] at hv₁_mem
    have hv₁_R₀ : v₁ ∈ R₀ := by
      rcases Finset.mem_insert.mp hv₁_mem with rfl | hv'
      · simp [xStar, hwc, hy0] at hv₁w
      · exact hv'
    obtain ⟨hv₁R, hv₁c⟩ := Finset.mem_filter.mp hv₁_R₀
    exact ⟨hwc, ⟨v₁, hv₁R, hv₁c, hv₁w⟩, ⟨s₀, hs₀R, hs₀c, hs₀0⟩, ⟨t₁, ht₁R, ht₁c, ht₁w⟩⟩
  · rintro ⟨hwc, ⟨t01, ht01R, ht01c, ht01w⟩, ⟨t10, ht10R, ht10c, ht10w⟩,
      ⟨t11, ht11R, ht11c, ht11w⟩⟩
    have hy0 : yStar w = false :=
      lca_apply_eq_false.mpr ⟨t10, Finset.mem_filter.mpr ⟨ht10R, ht10c⟩, ht10w⟩
    refine ⟨?_, ?_⟩
    · rw [mem_activeChars_iff, hS0]
      exact ⟨⟨xStar, Finset.mem_insert_self _ _, by simp [xStar, hwc, hy0]⟩,
        ⟨t01, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht01R, ht01c⟩), ht01w⟩⟩
    · rw [mem_activeChars_iff, hS1]
      exact ⟨⟨fun j ↦ t10 j && !yStar j,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht10R, ht10c⟩), by simp [ht10w]⟩,
        ⟨fun j ↦ t11 j && !yStar j,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht11R, ht11c⟩), by simp [ht11w, hy0]⟩⟩

/-- **Active-dimension conservation law**: `|A₀| + |A₁| = m - 1 + deg_{CG(R)}(c)`, with both
`|A₀| < m` and `|A₁| < m`. -/
theorem activeChars_split_card_add {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (c : Fin m) :
    (activeChars (splitZeroRaw R c)).card + (activeChars (splitOneRaw R c)).card =
        m - 1 + conflictDeg R c ∧
      (activeChars (splitZeroRaw R c)).card < m ∧
      (activeChars (splitOneRaw R c)).card < m := by
  have hun := activeChars_split_union hA c
  have hin := activeChars_split_inter (R := R) c
  have h1 := Finset.card_union_add_card_inter (activeChars (splitZeroRaw R c))
    (activeChars (splitOneRaw R c))
  rw [hun, hin, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin] at h1
  have hlt0 : (activeChars (splitZeroRaw R c)).card < m := by
    have hsub : activeChars (splitZeroRaw R c) ⊆ Finset.univ.erase c := by
      intro w hw
      exact Finset.mem_erase.mpr
        ⟨by intro h; subst h; exact mem_activeChars_splitZeroRaw_not_self R w hw,
          Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin] at hle
    have hm : 0 < m := Fin.pos c
    omega
  have hlt1 : (activeChars (splitOneRaw R c)).card < m := by
    have hsub : activeChars (splitOneRaw R c) ⊆ Finset.univ.erase c := by
      intro w hw
      exact Finset.mem_erase.mpr
        ⟨by intro h; subst h; exact mem_activeChars_splitOneRaw_not_self R w hw,
          Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin] at hle
    have hm : 0 < m := Fin.pos c
    omega
  exact ⟨by simpa [conflictDeg] using h1.symm, hlt0, hlt1⟩

theorem optCost_splitZeroRaw_eq_active {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (c : Fin m) :
    optCost m (splitZeroRaw R c) =
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) := by
  rw [optCost_eq_constOne_add_active (splitZeroRaw_nonempty R c),
    constOneChars_splitZeroRaw_eq_empty hA c, Finset.card_empty, zero_add, splitZeroActive]

theorem optCost_splitOneRaw_eq_active {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (c : Fin m) :
    optCost m (splitOneRaw R c) =
      optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) := by
  rw [optCost_eq_constOne_add_active (splitOneRaw_nonempty hA c),
    constOneChars_splitOneRaw_eq_empty hA c, Finset.card_empty, zero_add, splitOneActive]

/-! ### Unconditional Upper Bound (Zero False Positives) -/

/-- **Split upper bound (always valid)**: for every character `c`,
`optCost m R ≤ optCost |A₀| (splitZeroActive R c) + 1 + optCost |A₁| (splitOneActive R c)`. -/
theorem optCost_le_split {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R) (c : Fin m) :
    optCost m R ≤
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) + 1 +
        optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) := by
  classical
  rw [← optCost_splitZeroRaw_eq_active hA c, ← optCost_splitOneRaw_eq_active hA c]
  let R₀ := R.filter fun t ↦ t c = false
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  let xStar := Function.update yStar c false
  obtain ⟨T₀, hT₀⟩ := exists_opt_arborescence m (splitZeroRaw R c)
  obtain ⟨T₁, hT₁⟩ := exists_opt_arborescence m (splitOneRaw R c)
  -- Lift `T₁` upward by `bitOr · yStar`, keeping only edges whose flipped bit has `yStar j = 0`.
  let E₁_keep := T₁.edges.filter fun e ↦
    ∃ j : Fin m, yStar j = false ∧ SteinerArborescence.edgeFlipsBit e j = true
  let E₁_up : Finset (QVertex m × QVertex m) :=
    E₁_keep.image fun e ↦ (bitOr e.1 yStar, bitOr e.2 yStar)
  have hE₁_dir : ∀ e ∈ E₁_up, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨⟨u, v⟩, huv_k, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨huv, j, hyj, hfj⟩ := Finset.mem_filter.mp huv_k
    obtain ⟨j', hj'0, hv_eq⟩ := directedHypercube_adj_iff_exists_update.mp (T₁.edges_directed _ huv)
    obtain ⟨_, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T₁.edges_directed _ huv)
    dsimp only at hj'0 hv_eq
    rw [SteinerArborescence.edgeFlipsBit_eq_true_iff] at hfj
    have hjj' : j = j' := (huniq j hfj).trans (huniq j' ⟨hj'0, by simp [hv_eq]⟩).symm
    subst hjj'
    refine directedHypercube_adj_iff_exists_update.mpr ⟨j, by simp [hj'0, hyj], ?_⟩
    funext i
    by_cases hij : i = j
    · subst hij; simp [hv_eq]
    · simp [hv_eq, Function.update_of_ne hij]
  have hxy_dir : (directedHypercube m).Adj xStar yStar := by
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, by simp [xStar], ?_⟩
    funext i
    by_cases hic : i = c
    · subst hic; simp [xStar, yStar, R₁, lca_filter_true_self]
    · simp [xStar, Function.update_of_ne hic]
  let E := T₀.edges ∪ insert (xStar, yStar) E₁_up
  have hE_dir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h0 | h1
    · exact T₀.edges_directed e h0
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact hxy_dir
      · exact hE₁_dir e h1'
  have hE₁_reach : ∀ t ∈ R₁,
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₁_up) yStar t := by
    have hmap : ∀ {v : QVertex m},
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₁.edges) (zeroVertex m) v →
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₁_up) (bitOr (zeroVertex m) yStar)
          (bitOr v yStar) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        obtain ⟨j, hj0, hb_eq⟩ :=
          directedHypercube_adj_iff_exists_update.mp (T₁.edges_directed (a, b) hab)
        dsimp only at hj0 hb_eq
        cases hyj : yStar j
        · have hk : (a, b) ∈ E₁_keep := Finset.mem_filter.mpr
            ⟨hab, j, hyj, SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr
              ⟨hj0, by simp [hb_eq]⟩⟩
          exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨(a, b), hk, rfl⟩)
        · have heq : bitOr a yStar = bitOr b yStar := by
            funext i
            by_cases hij : i = j
            · subst hij; simp [hyj]
            · simp [hb_eq, Function.update_of_ne hij]
          rwa [← heq]
    intro t ht
    have ht_shift : (fun j ↦ t j && !yStar j) ∈ splitOneRaw R c := Finset.mem_image_of_mem _ ht
    have h0_or : bitOr (zeroVertex m) yStar = yStar := by funext i; simp
    have ht_or : bitOr (fun j ↦ t j && !yStar j) yStar = t := by
      funext i
      cases hyi : yStar i
      · simp [hyi]
      · simp [hyi, lca_isAncestor ht i hyi]
    have hr := hmap (T₁.reachable_of_mem_verts (T₁.terminals_subset ht_shift))
    rwa [h0_or, ht_or] at hr
  have hE_reach : ∀ t ∈ R, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) (zeroVertex m) t := by
    intro t ht
    cases htc : t c
    · have ht0 : t ∈ splitZeroRaw R c := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, htc⟩)
      exact Relation.ReflTransGen.mono (fun a b h ↦ Finset.mem_union_left _ h) (zeroVertex m) t
        (T₀.reachable_of_mem_verts (T₀.terminals_subset ht0))
    · have ht1 : t ∈ R₁ := Finset.mem_filter.mpr ⟨ht, htc⟩
      have h0x : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) (zeroVertex m) xStar :=
        Relation.ReflTransGen.mono (fun a b h ↦ Finset.mem_union_left _ h) (zeroVertex m) xStar
          (T₀.reachable_of_mem_verts (T₀.terminals_subset (Finset.mem_insert_self _ _)))
      have hxy : (xStar, yStar) ∈ E := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hyt : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) yStar t :=
        Relation.ReflTransGen.mono
          (fun a b h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h)) yStar t
          (hE₁_reach t ht1)
      exact (Relation.ReflTransGen.tail h0x hxy).trans hyt
  obtain ⟨T, hT_sub, _⟩ := exists_arborescence_of_arcs E hE_dir hE_reach
  have hcard : E.card ≤ T₀.cost + 1 + T₁.cost := by
    have h1 : E.card ≤ T₀.edges.card + (insert (xStar, yStar) E₁_up).card :=
      Finset.card_union_le _ _
    have h2 : (insert (xStar, yStar) E₁_up).card ≤ E₁_up.card + 1 := Finset.card_insert_le _ _
    have h3 : E₁_up.card ≤ T₁.edges.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have hc0 : T₀.cost = T₀.edges.card := rfl
    have hc1 : T₁.cost = T₁.edges.card := rfl
    omega
  have hopt := (optCost_le T).trans (Finset.card_le_card hT_sub)
  omega

/-! ### Exact Decomposition for Good Characters -/

/-- Shifting any arborescence rooted at `yStar` spanning `R₁` downward by `yStar` shows
`optCost m (splitOneRaw R c) ≤ optCostFrom m (lca R₁) R₁`. -/
private theorem optCost_splitOneRaw_le_optCostFrom {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    optCost m (splitOneRaw R c) ≤
      optCostFrom m (lca (R.filter fun t ↦ t c = true)) (R.filter fun t ↦ t c = true) := by
  classical
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  obtain ⟨T, hT⟩ := exists_opt_arborescence_from (r := yStar) (R := R₁)
    (fun t ht ↦ lca_isAncestor ht)
  let shift : QVertex m → QVertex m := fun v j ↦ v j && !yStar j
  let E_dn : Finset (QVertex m × QVertex m) := T.edges.image fun e ↦ (shift e.1, shift e.2)
  have hdir : ∀ e ∈ E_dn, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj0, hv_eq⟩ := directedHypercube_adj_iff_exists_update.mp (T.edges_directed _ huv)
    dsimp only at hj0 hv_eq
    have hu_anc : IsAncestor yStar u := T.isAncestor_of_mem_verts (T.edges_mem_verts _ huv).1
    have hyj : yStar j = false := by
      cases h : yStar j
      · rfl
      · exact absurd (hj0.symm.trans (hu_anc j h)) (by decide)
    refine directedHypercube_adj_iff_exists_update.mpr ⟨j, by simp [shift, hj0], ?_⟩
    funext i
    by_cases hij : i = j
    · subst hij; simp [shift, hv_eq, hyj]
    · simp [shift, hv_eq, Function.update_of_ne hij]
  have hshift_y : shift yStar = zeroVertex m := by
    funext i; dsimp only [shift]; cases yStar i <;> simp
  have hreach : ∀ t' ∈ splitOneRaw R c,
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E_dn) (zeroVertex m) t' := by
    have hmap : ∀ {v : QVertex m},
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) yStar v →
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E_dn) (shift yStar) (shift v) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨_, hstep, rfl⟩)
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    have hr := hmap (T.reachable_of_mem_verts (T.terminals_subset ht))
    rwa [hshift_y] at hr
  obtain ⟨T', hT'_sub, _⟩ := exists_arborescence_of_arcs E_dn hdir hreach
  calc optCost m (splitOneRaw R c) ≤ T'.cost := optCost_le T'
    _ ≤ E_dn.card := Finset.card_le_card hT'_sub
    _ ≤ T.edges.card := Finset.card_image_le
    _ = optCostFrom m yStar R₁ := hT

/-- **Good Character Exact Split Theorem**: if `c` is a good character (`T.mutationCount c = 1`)
in an optimal Steiner arborescence `T` for `R` under Assumption 1, then splitting on `c` is exact:
`optCost m R = optCost |A₀| (splitZeroActive R c) + 1 + optCost |A₁| (splitOneActive R c)` and
`optPenalty |A₀| (splitZeroActive R c) + optPenalty |A₁| (splitOneActive R c) =
  optPenalty m R - conflictDeg R c`. -/
theorem optCost_eq_split_of_good {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    {T : SteinerArborescence m (zeroVertex m) R} (hT : T.cost = optCost m R)
    {c : Fin m} (hc : c ∈ T.goodChars) :
    optCost m R =
        optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) + 1 +
          optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) ∧
      conflictDeg R c ≤ optPenalty m R ∧
      optPenalty (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) +
        optPenalty (activeChars (splitOneRaw R c)).card (splitOneActive R c) =
          optPenalty m R - conflictDeg R c := by
  classical
  have hle_split := optCost_le_split hA c
  let R₀ := R.filter fun t ↦ t c = false
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  let xStar := Function.update yStar c false
  have hR₁_ne : R₁.Nonempty := by
    obtain ⟨_, t₁, ht₁, h1⟩ := (hasAssumption1_iff.mp hA) c
    exact ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, h1⟩⟩
  have hmut1 : (T.mutationEdges c).card = 1 := T.mem_goodChars_iff.mp hc
  obtain ⟨⟨u, v⟩, hmut_eq⟩ := Finset.card_eq_one.mp hmut1
  have huv_mut : (u, v) ∈ T.mutationEdges c := hmut_eq ▸ Finset.mem_singleton_self _
  obtain ⟨huv_edge, huc, hvc⟩ := T.mem_mutationEdges_iff.mp huv_mut
  have huv_dir : (directedHypercube m).Adj u v := T.edges_directed (u, v) huv_edge
  have hv_upd : v = Function.update u c true := by
    obtain ⟨c', hc'0, hupd⟩ := directedHypercube_adj_iff_exists_update.mp huv_dir
    obtain ⟨_, _, huniq⟩ := directedHypercube_adj_existsUnique_bit huv_dir
    have hcc' : c = c' := (huniq c ⟨huc, hvc⟩).trans (huniq c' ⟨hc'0, by simp [hupd]⟩).symm
    subst hcc'; exact hupd
  -- Partition `T.edges` into `E₀` (both endpoints have bit `c = false`), `{(u, v)}`, and
  -- `E₁` (both endpoints have bit `c = true`).
  let E₀ := T.edges.filter fun e ↦ e.1 c = false ∧ e.2 c = false
  let E₁ := T.edges.filter fun e ↦ e.1 c = true ∧ e.2 c = true
  have hpart_card : E₀.card + 1 + E₁.card ≤ T.cost := by
    have hd01 : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]; intro e h0 h1
      exact Bool.noConfusion
        ((Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
    have huv_not0 : (u, v) ∉ E₀ := fun h ↦
      Bool.noConfusion (hvc.symm.trans (Finset.mem_filter.mp h).2.2)
    have huv_not1 : (u, v) ∉ E₁ := fun h ↦
      Bool.noConfusion (huc.symm.trans (Finset.mem_filter.mp h).2.1)
    have huv_notU : (u, v) ∉ E₀ ∪ E₁ := fun h ↦ by
      rcases Finset.mem_union.mp h with h0 | h1
      · exact huv_not0 h0
      · exact huv_not1 h1
    have hsub : insert (u, v) (E₀ ∪ E₁) ⊆ T.edges := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact huv_edge
      · rcases Finset.mem_union.mp he' with h0 | h1
        · exact (Finset.mem_filter.mp h0).1
        · exact (Finset.mem_filter.mp h1).1
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem huv_notU, Finset.card_union_of_disjoint hd01] at hc1
    have hTc : T.cost = T.edges.card := rfl
    omega
  -- Any path in `T` ending at a vertex with bit `c = false` uses only edges in `E₀`.
  have hpath0 : ∀ {w : QVertex m},
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) (zeroVertex m) w →
      w c = false →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₀) (zeroVertex m) w := by
    intro w hw hwc
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      have hac : a c = false := by
        cases h : a c
        · rfl
        · have hb1 := isAncestor_of_adj (T.edges_directed (a, b) hab) c h
          exact absurd (hwc.symm.trans hb1) (by decide)
      exact Relation.ReflTransGen.tail (ih hac) (Finset.mem_filter.mpr ⟨hab, hac, hwc⟩)
  -- Any vertex `w ∈ T.verts` with `w c = true` is reachable from `v` via edges in `E₁`.
  have hpath1 : ∀ {w : QVertex m},
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) (zeroVertex m) w →
      w c = true →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₁) v w := by
    intro w hw hwc
    induction hw with
    | refl => simp at hwc
    | @tail a b h0a hab ih =>
      cases hac : a c
      · have hmut_ab : (a, b) ∈ T.mutationEdges c := T.mem_mutationEdges_iff.mpr ⟨hab, hac, hwc⟩
        rw [hmut_eq, Finset.mem_singleton] at hmut_ab
        have hbv : b = v := (Prod.mk.inj hmut_ab).2
        subst hbv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (ih hac) (Finset.mem_filter.mpr ⟨hab, hac, hwc⟩)
  -- Build a Steiner arborescence from `v` spanning `R₁` inside `E₁`.
  have hE₁_reach : ∀ t ∈ R₁, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₁) v t := fun t ht ↦
    hpath1 (T.reachable_of_mem_verts (T.terminals_subset (Finset.mem_filter.mp ht).1))
      (Finset.mem_filter.mp ht).2
  obtain ⟨T₁', hT₁'_sub, _⟩ := exists_arborescence_of_arcs E₁
    (fun e he ↦ T.edges_directed e (Finset.mem_filter.mp he).1) hE₁_reach
  have hdist_E₁ : hammingDist v yStar + optCostFrom m yStar R₁ ≤ E₁.card :=
    (dist_lca_add_optCostFrom_le hR₁_ne T₁').trans (Finset.card_le_card hT₁'_sub)
  have hvy_anc : IsAncestor v yStar := isAncestor_lca_of_forall fun t ht ↦
    T₁'.isAncestor_of_mem_verts (T₁'.terminals_subset ht)
  -- Show `IsAncestor u xStar` and `hammingDist u xStar = hammingDist v yStar`.
  have hux_anc : IsAncestor u xStar := by
    intro j hj
    by_cases hjc : j = c
    · subst hjc; exact absurd (huc.symm.trans hj) (by decide)
    · have hvj : v j = true := by rw [hv_upd, Function.update_of_ne hjc]; exact hj
      have hyj : yStar j = true := hvy_anc j hvj
      simp [xStar, Function.update_of_ne hjc, hyj]
  have hdist_ux : hammingDist u xStar = hammingDist v yStar := by
    rw [hammingDist, hammingDist]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hjc : j = c
    · subst hjc
      dsimp only at huc hvc
      simp [xStar, huc, hvc, yStar, R₁, lca_filter_true_self]
    · simp [xStar, hv_upd, Function.update_of_ne hjc]
  -- Attach an OSE path from `u` to `xStar` onto `E₀` to span `splitZeroRaw R c`.
  let E_path : Finset (QVertex m × QVertex m) :=
    (pathArcs (osePath u xStar (Equiv.refl (Fin m)))).toFinset
  let E₀' := E₀ ∪ E_path
  have hE₀'_dir : ∀ e ∈ E₀', (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h0 | hp
    · exact T.edges_directed e (Finset.mem_filter.mp h0).1
    · exact osePath_arcs_directed u xStar (Equiv.refl (Fin m)) e (List.mem_toFinset.mp hp)
  have hE₀'_reach : ∀ t ∈ splitZeroRaw R c,
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₀') (zeroVertex m) t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht0
    · have h0u : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₀') (zeroVertex m) u :=
        Relation.ReflTransGen.mono (fun a b h ↦ Finset.mem_union_left _ h) (zeroVertex m) u
          (hpath0 (T.reachable_of_mem_verts (T.edges_mem_verts (u, v) huv_edge).1) huc)
      have hux : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E₀') u xStar :=
        osePath_reachable hux_anc (Equiv.refl (Fin m)) fun e he ↦
          Finset.mem_union_right _ (List.mem_toFinset.mpr he)
      exact h0u.trans hux
    · exact Relation.ReflTransGen.mono (fun a b h ↦ Finset.mem_union_left _ h) (zeroVertex m) t
        (hpath0 (T.reachable_of_mem_verts (T.terminals_subset (Finset.mem_filter.mp ht0).1))
          (Finset.mem_filter.mp ht0).2)
  obtain ⟨T₀', hT₀'_sub, _⟩ := exists_arborescence_of_arcs E₀' hE₀'_dir hE₀'_reach
  have hcost0_le : optCost m (splitZeroRaw R c) ≤ E₀.card + hammingDist v yStar := by
    calc optCost m (splitZeroRaw R c) ≤ T₀'.cost := optCost_le T₀'
      _ ≤ E₀'.card := Finset.card_le_card hT₀'_sub
      _ ≤ E₀.card + E_path.card := Finset.card_union_le _ _
      _ ≤ E₀.card + (pathArcs (osePath u xStar (Equiv.refl (Fin m)))).length :=
          Nat.add_le_add_left (List.toFinset_card_le _) _
      _ = E₀.card + hammingDist u xStar := by rw [osePath_arcs_length hux_anc]
      _ = E₀.card + hammingDist v yStar := by rw [hdist_ux]
  have hcost1_le : optCost m (splitOneRaw R c) ≤ optCostFrom m yStar R₁ :=
    optCost_splitOneRaw_le_optCostFrom R c
  rw [optCost_splitZeroRaw_eq_active hA c] at hcost0_le
  rw [optCost_splitOneRaw_eq_active hA c] at hcost1_le
  have hcost_eq : optCost m R =
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) + 1 +
        optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) := by omega
  have hdim_add := (activeChars_split_card_add hA c).1
  have hm_pos : 1 ≤ m := Fin.pos c
  have hgeR : m ≤ optCost m R := (le_max_right _ _).trans (lemma_optCost hA)
  have hge0 : (activeChars (splitZeroRaw R c)).card ≤
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) :=
    (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitZeroActive R c))
  have hge1 : (activeChars (splitOneRaw R c)).card ≤
      optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) :=
    (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitOneActive R c))
  rw [optPenalty_eq_sub, optPenalty_eq_sub, optPenalty_eq_sub]
  refine ⟨hcost_eq, by omega, by omega⟩

/-! ### Exact Deterministic Decomposition for Isolated Characters -/

/-- **Isolated Character Exact Split Theorem**: if `c` has degree `0` in `conflictGraph R`
(no character conflicts with `c`), then splitting on `c` is deterministically optimal:
`optCost m R = optCost |A₀| (splitZeroActive R c) + 1 + optCost |A₁| (splitOneActive R c)` and
`optPenalty |A₀| (splitZeroActive R c) + optPenalty |A₁| (splitOneActive R c) = optPenalty m R`.
-/
theorem optCost_eq_split_of_isolated {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    {c : Fin m} (hiso : conflictDeg R c = 0) :
    optCost m R =
        optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) + 1 +
          optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) ∧
      optPenalty (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) +
        optPenalty (activeChars (splitOneRaw R c)).card (splitOneActive R c) =
          optPenalty m R := by
  classical
  have hle_split := optCost_le_split hA c
  let A₀ := activeChars (splitZeroRaw R c)
  let A₁ := activeChars (splitOneRaw R c)
  let R₀ := R.filter fun t ↦ t c = false
  let R₁ := R.filter fun t ↦ t c = true
  let yStar := lca R₁
  let xStar := Function.update yStar c false
  have hdisj_A : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hcard0 : (A₀ ∩ A₁).card = 0 := by
      dsimp only [A₀, A₁]; rw [activeChars_split_inter c]; exact hiso
    exact Finset.card_eq_zero.mp hcard0
  have hc_not0 : c ∉ A₀ := mem_activeChars_splitZeroRaw_not_self R c
  have hc_not1 : c ∉ A₁ := mem_activeChars_splitOneRaw_not_self R c
  have hunion_A : A₀ ∪ A₁ = Finset.univ.erase c := activeChars_split_union hA c
  -- Take an optimal arborescence `T` for `R` and partition its edges by flipped coordinate.
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  let E_c := T.edges.filter fun e ↦ SteinerArborescence.edgeFlipsBit e c = true
  let E_0 := T.edges.filter fun e ↦ ∃ w ∈ A₀, SteinerArborescence.edgeFlipsBit e w = true
  let E_1 := T.edges.filter fun e ↦ ∃ w ∈ A₁, SteinerArborescence.edgeFlipsBit e w = true
  have hEc_pos : 1 ≤ E_c.card := by
    obtain ⟨_, t₁, ht₁, ht₁c⟩ := (hasAssumption1_iff.mp hA) c
    obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path
      (T.reachable_of_mem_verts (T.terminals_subset ht₁)) (zeroVertex_apply c) ht₁c
    obtain ⟨heT, he0, he1⟩ := T.mem_mutationEdges_iff.mp he
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
      ⟨heT, SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr ⟨he0, he1⟩⟩⟩
  have huniq_flip : ∀ e ∈ T.edges, ∀ a b : Fin m,
      SteinerArborescence.edgeFlipsBit e a = true →
      SteinerArborescence.edgeFlipsBit e b = true → a = b := by
    intro e he a b ha hb
    obtain ⟨_, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed e he)
    rw [SteinerArborescence.edgeFlipsBit_eq_true_iff] at ha hb
    exact (huniq a ha).trans (huniq b hb).symm
  have hd_c0 : Disjoint E_c E_0 := by
    rw [Finset.disjoint_left]; intro e hc h0
    obtain ⟨heT, hfc⟩ := Finset.mem_filter.mp hc
    obtain ⟨_, w, hwA, hfw⟩ := Finset.mem_filter.mp h0
    exact hc_not0 ((huniq_flip e heT c w hfc hfw) ▸ hwA)
  have hd_c1 : Disjoint E_c E_1 := by
    rw [Finset.disjoint_left]; intro e hc h1
    obtain ⟨heT, hfc⟩ := Finset.mem_filter.mp hc
    obtain ⟨_, w, hwA, hfw⟩ := Finset.mem_filter.mp h1
    exact hc_not1 ((huniq_flip e heT c w hfc hfw) ▸ hwA)
  have hd_01 : Disjoint E_0 E_1 := by
    rw [Finset.disjoint_left]; intro e h0 h1
    obtain ⟨heT, w₀, hw₀, hfw₀⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, w₁, hw₁, hfw₁⟩ := Finset.mem_filter.mp h1
    have heq := huniq_flip e heT w₀ w₁ hfw₀ hfw₁
    exact Finset.disjoint_left.mp hdisj_A hw₀ (heq ▸ hw₁)
  have hpart : E_0.card + E_c.card + E_1.card ≤ T.cost := by
    have hd_0c1 : Disjoint (E_0 ∪ E_c) E_1 :=
      Finset.disjoint_union_left.mpr ⟨hd_01, hd_c1⟩
    have hsub : (E_0 ∪ E_c) ∪ E_1 ⊆ T.edges :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_0c1, Finset.card_union_of_disjoint hd_c0.symm] at hle
    exact hle
  -- Helper: projecting `T` onto any coordinate set `S` keeps at most `E_S.card` edges.
  have hproj_cost : ∀ (S : Finset (Fin m)) (R_target : Finset (QVertex m)),
      (∀ t ∈ R_target, ∃ r ∈ R, (fun j ↦ if j ∈ S then r j else false) = t) →
      optCost m R_target ≤
        (T.edges.filter fun e ↦ ∃ w ∈ S, SteinerArborescence.edgeFlipsBit e w = true).card := by
    intro S R_target hcov
    let proj : QVertex m → QVertex m := fun v j ↦ if j ∈ S then v j else false
    let E_S := T.edges.filter fun e ↦ ∃ w ∈ S, SteinerArborescence.edgeFlipsBit e w = true
    let E_p : Finset (QVertex m × QVertex m) := E_S.image fun e ↦ (proj e.1, proj e.2)
    have hdir : ∀ e ∈ E_p, (directedHypercube m).Adj e.1 e.2 := by
      intro e he
      obtain ⟨⟨a, b⟩, hab_S, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hab, w, hwS, hfw⟩ := Finset.mem_filter.mp hab_S
      obtain ⟨w', hw'0, hb_eq⟩ :=
        directedHypercube_adj_iff_exists_update.mp (T.edges_directed _ hab)
      dsimp only at hw'0 hb_eq
      have hww' : w = w' := huniq_flip (a, b) hab w w' hfw
        (SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr ⟨hw'0, by simp [hb_eq]⟩)
      subst hww'
      refine directedHypercube_adj_iff_exists_update.mpr ⟨w, by simp [proj, hwS, hw'0], ?_⟩
      funext j
      by_cases hjw : j = w
      · subst hjw; simp [proj, hwS, hb_eq]
      · simp [proj, hb_eq, Function.update_of_ne hjw]
    have hproj_zero : proj (zeroVertex m) = zeroVertex m := by funext j; simp [proj]
    have hreach : ∀ t ∈ R_target,
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E_p) (zeroVertex m) t := by
      have hmap : ∀ {v : QVertex m},
          Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges) (zeroVertex m) v →
          Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E_p) (proj (zeroVertex m)) (proj v) := by
        intro v hv
        induction hv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          obtain ⟨w, hw0, hb_eq⟩ :=
            directedHypercube_adj_iff_exists_update.mp (T.edges_directed (a, b) hab)
          dsimp only at hw0 hb_eq
          by_cases hwS : w ∈ S
          · have hmem : (a, b) ∈ E_S := Finset.mem_filter.mpr
              ⟨hab, w, hwS, SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr
                ⟨hw0, by simp [hb_eq]⟩⟩
            exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
          · have heq : proj a = proj b := by
              funext j
              by_cases hjw : j = w
              · subst hjw; simp [proj, hwS]
              · simp [proj, hb_eq, Function.update_of_ne hjw]
            rwa [← heq]
      intro t ht
      obtain ⟨r, hrR, rfl⟩ := hcov t ht
      have hreach_r := hmap (T.reachable_of_mem_verts (T.terminals_subset hrR))
      rwa [hproj_zero] at hreach_r
    obtain ⟨T_p, hTp_sub, _⟩ := exists_arborescence_of_arcs E_p hdir hreach
    exact (optCost_le T_p).trans ((Finset.card_le_card hTp_sub).trans Finset.card_image_le)
  -- Verify `proj_{A₀}` covers `splitZeroRaw R c`.
  have hcov0 : ∀ t ∈ splitZeroRaw R c, ∃ r ∈ R, (fun j ↦ if j ∈ A₀ then r j else false) = t := by
    intro t ht
    -- Every `j ∉ A₀` is constant `false` on `splitZeroRaw R c` (since `constOneChars = ∅`).
    have hconst0 : ∀ j, j ∉ A₀ → ∀ s ∈ splitZeroRaw R c, s j = false := by
      intro j hj s hs
      cases hsj : s j
      · rfl
      · exfalso
        have hnot_one : j ∉ constOneChars (splitZeroRaw R c) := by
          rw [constOneChars_splitZeroRaw_eq_empty hA c]; simp
        rw [mem_constOneChars_iff, not_forall] at hnot_one
        obtain ⟨s₀, hs₀⟩ := hnot_one
        rw [not_imp] at hs₀
        have hs₀0 : s₀ j = false := by cases h : s₀ j <;> simp_all
        exact hj (mem_activeChars_iff.mpr ⟨⟨s₀, hs₀.1, hs₀0⟩, ⟨s, hs, hsj⟩⟩)
    rcases Finset.mem_insert.mp ht with rfl | ht0
    · obtain ⟨_, t₁, ht₁R, ht₁c⟩ := (hasAssumption1_iff.mp hA) c
      have ht₁R₁ : t₁ ∈ R₁ := Finset.mem_filter.mpr ⟨ht₁R, ht₁c⟩
      refine ⟨t₁, ht₁R, funext fun j ↦ ?_⟩
      by_cases hjA : j ∈ A₀
      · simp only [hjA, ↓reduceIte]
        have hjc : j ≠ c := fun h ↦ hc_not0 (h ▸ hjA)
        have hjnot1 : j ∉ A₁ := Finset.disjoint_left.mp hdisj_A hjA
        simp only [Function.update_of_ne hjc]
        cases hyj : lca R₁ j
        · cases ht₁j : t₁ j
          · rfl
          · exfalso
            obtain ⟨s₀, hs₀, hs₀0⟩ := lca_apply_eq_false.mp hyj
            exact hjnot1 (mem_activeChars_iff.mpr ⟨
              ⟨fun i ↦ s₀ i && !yStar i, Finset.mem_image_of_mem _ hs₀, by simp [hs₀0]⟩,
              ⟨fun i ↦ t₁ i && !yStar i, Finset.mem_image_of_mem _ ht₁R₁,
                by simp [ht₁j, yStar, hyj]⟩⟩)
        · exact lca_isAncestor ht₁R₁ j hyj
      · simp only [hjA, ↓reduceIte]
        exact (hconst0 j hjA xStar (Finset.mem_insert_self _ _)).symm
    · refine ⟨t, (Finset.mem_filter.mp ht0).1, funext fun j ↦ ?_⟩
      by_cases hjA : j ∈ A₀
      · simp [hjA]
      · simp only [hjA, ↓reduceIte]
        exact (hconst0 j hjA t (Finset.mem_insert_of_mem ht0)).symm
  -- Verify `proj_{A₁}` covers `splitOneRaw R c`.
  have hcov1 : ∀ t ∈ splitOneRaw R c, ∃ r ∈ R, (fun j ↦ if j ∈ A₁ then r j else false) = t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨r, (Finset.mem_filter.mp hr).1, funext fun j ↦ ?_⟩
    by_cases hjA : j ∈ A₁
    · simp only [hjA, ↓reduceIte]
      have hy0 : lca (R.filter fun t ↦ t c = true) j = false := by
        obtain ⟨_, ⟨u, hu, hu1⟩⟩ := (mem_activeChars_iff.mp hjA)
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu1
        exact hu1.2
      simp [hy0]
    · simp only [hjA, ↓reduceIte]
      have hnot_one : j ∉ constOneChars (splitOneRaw R c) := by
        rw [constOneChars_splitOneRaw_eq_empty hA c]; simp
      rw [mem_constOneChars_iff, not_forall] at hnot_one
      obtain ⟨s₀, hs₀⟩ := hnot_one
      rw [not_imp] at hs₀
      have hs₀0 : s₀ j = false := by cases h : s₀ j <;> simp_all
      cases hval : r j && !yStar j
      · rfl
      · exfalso
        exact hjA (mem_activeChars_iff.mpr ⟨
          ⟨s₀, hs₀.1, hs₀0⟩, ⟨fun i ↦ r i && !yStar i, Finset.mem_image_of_mem _ hr, hval⟩⟩)
  have hcost0_le : optCost m (splitZeroRaw R c) ≤ E_0.card := hproj_cost A₀ _ hcov0
  have hcost1_le : optCost m (splitOneRaw R c) ≤ E_1.card := hproj_cost A₁ _ hcov1
  rw [optCost_splitZeroRaw_eq_active hA c] at hcost0_le
  rw [optCost_splitOneRaw_eq_active hA c] at hcost1_le
  have hcost_eq : optCost m R =
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) + 1 +
        optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) := by omega
  have hdim_add := (activeChars_split_card_add hA c).1
  rw [hiso, add_zero] at hdim_add
  have hm_pos : 1 ≤ m := Fin.pos c
  have hgeR : m ≤ optCost m R := (le_max_right _ _).trans (lemma_optCost hA)
  have hge0 : (activeChars (splitZeroRaw R c)).card ≤
      optCost (activeChars (splitZeroRaw R c)).card (splitZeroActive R c) :=
    (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitZeroActive R c))
  have hge1 : (activeChars (splitOneRaw R c)).card ≤
      optCost (activeChars (splitOneRaw R c)).card (splitOneActive R c) :=
    (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitOneActive R c))
  rw [optPenalty_eq_sub, optPenalty_eq_sub, optPenalty_eq_sub]
  exact ⟨hcost_eq, by omega⟩

/-! ### Uniform Modular Sampling Bound for Random Good-Character Selection -/

/-- For any modulus `m`, any `N`, and any residue `u`, the number of `r < N` with `r % m = u`
is at most `N / m + 1`. -/
theorem card_mod_eq_le (N m u : ℕ) :
    ((Finset.range N).filter fun r ↦ r % m = u).card ≤ N / m + 1 := by
  let S := (Finset.range N).filter fun r ↦ r % m = u
  have hle : S.card ≤ (Finset.range (N / m + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun r ↦ r / m) ?_ ?_
    · intro r hr
      have hrN : r < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hrN.le)))
    · intro r₁ hr₁ r₂ hr₂ hdiv
      have h1 : r₁ % m = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have h2 : r₂ % m = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      have e1 := Nat.div_add_mod r₁ m
      have e2 := Nat.div_add_mod r₂ m
      dsimp only at hdiv
      rw [hdiv] at e1
      omega
  simpa using hle

/-- **Sampling probability bound**: if `4 * q < m ≤ N` and `bad ⊆ Fin m` has `|bad| ≤ q`, then
strictly more than half of the residues `r ∈ {0, ..., N - 1}` satisfy `⟨r % m, _⟩ ∉ bad`. -/
theorem two_mul_bad_mod_lt {N m q : ℕ} (hm : 4 * q < m) (hmN : m ≤ N)
    (bad : Finset (Fin m)) (hbad : bad.card ≤ q) :
    2 * ((Finset.range N).filter fun r ↦ (⟨r % m, Nat.mod_lt r (by omega)⟩ : Fin m) ∈ bad).card
      < N := by
  have hmpos : 0 < m := by omega
  let badR := (Finset.range N).filter fun r ↦ (⟨r % m, Nat.mod_lt r hmpos⟩ : Fin m) ∈ bad
  have hsub : badR ⊆ bad.biUnion fun u ↦ (Finset.range N).filter fun r ↦ r % m = u.val := by
    intro r hr
    obtain ⟨hrN, hrm⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨⟨r % m, Nat.mod_lt r hmpos⟩, hrm,
      Finset.mem_filter.mpr ⟨hrN, rfl⟩⟩
  have hcard_le : badR.card ≤ bad.card * (N / m + 1) := by
    calc badR.card
        ≤ (bad.biUnion fun u ↦ (Finset.range N).filter fun r ↦ r % m = u.val).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ bad, ((Finset.range N).filter fun r ↦ r % m = u.val).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ bad, (N / m + 1) := Finset.sum_le_sum fun u _ ↦ card_mod_eq_le N m u.val
      _ = bad.card * (N / m + 1) := by simp
  have hmul : badR.card * m ≤ q * (N + m) := by
    have h1 : (N / m + 1) * m ≤ N + m := by
      have := Nat.div_mul_le_self N m
      nlinarith
    calc badR.card * m ≤ bad.card * (N / m + 1) * m := Nat.mul_le_mul_right m hcard_le
      _ = bad.card * ((N / m + 1) * m) := by ring
      _ ≤ q * (N + m) := Nat.mul_le_mul hbad h1
  have h2N : 2 * badR.card * m < N * m := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h2N

end Papers.arxiv_2110_02830
