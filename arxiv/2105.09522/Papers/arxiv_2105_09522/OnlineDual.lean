module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09522.OnlineLaminar
public import CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Marginal Laminar Dual and Arrival Orderings

Provides the arrival-ordering machinery and the telescoping marginal laminar dual assignment used
to prove Theorem 4 (`\label{thm:approx-online-random}`, `main.tex:322-324, 681-875`) of Sankar,
Louis, Nasre, and Nimbhorkar (`arXiv:2105.09522`), together with a formal counterexample
(`paper_dual_zeroing_counterexample`) showing that the literal child-zeroing dual update in
`main.tex:773-774` can drop `E[α + β]` strictly below `1 - 1/e` on nested laminar classes.

## Main definitions

* `permArrivals`, `gridArrivals`: arrival sequences induced by a permutation
  `π : A ≃ Fin (Fintype.card A)` and by discrete grid ranks `y : A → Fin K` with tie-breaking
  `ord : A ≃ Fin (Fintype.card A)`.
* `tightPlatSets`, `satHeight`, `telescopingLaminarDual`: nonempty tight platform families,
  saturation heights, and the non-negative telescoping marginal laminar dual assignment.

## Main results

* `paper_dual_zeroing_counterexample`: concrete counterexample to the child-zeroing dual rule in
  `main.tex:773-774`.
* `gridArrivals_split_at`, `filter_ne_prefix_update_eq`, `prefix_before_update_mono`,
  `gridArrivals_eq_permArrivals`: structural prefix and permutation-coupling lemmas.
* `telescopingLaminarDual_isNonneg`, `telescopingLaminarDual_obj_le`,
  `telescopingLaminarDual_alpha_ge_of_isCovered`, `telescopingLaminarDual_beta_ge_of_tight`:
  dual non-negativity, objective bound `d.obj ≤ |M|`, item coverage lower bound, and platform
  saturation lower bound.
-/

open Cslib.Algorithms.Online.BipartiteMatching

public section

namespace Papers.arxiv_2105_09522

/-! ### Counterexample to the Child-Zeroing Dual Rule (`main.tex:773-774`) -/

/-- **Counterexample to the literal child-zeroing dual update (`main.tex:773-774`)**: on a
single-platform laminar instance with `3` items `a₀, a₁, a₂` and nested classes
`C₁ = {a₀, a₁}` (`q = 1`) `⊂ C₂ = {a₀, a₁, a₂}` (`q = 2`), fixing `y₁ = 1/10`, `y₂ = 9/10`, and
`g(y) = exp(y - 1)`, resetting `β₁ := 0` when `C₂` becomes tight yields
`α₀ + β₁ + β₂ ≤ 1` for `y₀ < 1/10` and `α₀ + β₁ + β₂ = 1 - (g(1/10) + g(9/10)) / 2` for
`y₀ > 1/10`. Averaging over `y₀ ∈ [0, 1]` gives a dual sum strictly below `1 - e⁻¹`. -/
theorem paper_dual_zeroing_counterexample :
    let g : ℝ → ℝ := fun y => Real.exp (y - 1)
    let y₁ : ℝ := 1 / 10
    let y₂ : ℝ := 9 / 10
    let dualLate : ℝ := 1 - (g y₁ + g y₂) / 2
    y₁ * 1 + (1 - y₁) * dualLate < 1 - Real.exp (-1) := by
  dsimp only
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]
    linarith
  have hgy1 : Real.exp (-1 : ℝ) < Real.exp ((1 / 10 : ℝ) - 1) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hgy2 : (9 / 10 : ℝ) ≤ Real.exp ((9 / 10 : ℝ) - 1) := by
    have h := Real.add_one_le_exp ((9 / 10 : ℝ) - 1)
    linarith
  linarith

/-! ### Arrival Orderings from Permutations and Discrete `K`-Grids -/

section ArrivalOrders

variable {A : Type*} [Fintype A]

/-- Arrival list of all items in `A` ordered by a ranking bijection
`π : A ≃ Fin (Fintype.card A)`: item `π.symm 0` arrives first, `π.symm (n - 1)` arrives last. -/
def permArrivals (π : A ≃ Fin (Fintype.card A)) : List A :=
  (List.finRange (Fintype.card A)).map π.symm

theorem nodup_permArrivals (π : A ≃ Fin (Fintype.card A)) : (permArrivals π).Nodup :=
  (List.nodup_finRange _).map π.symm.injective

theorem mem_permArrivals (π : A ≃ Fin (Fintype.card A)) (a : A) : a ∈ permArrivals π := by
  refine List.mem_map.mpr ⟨π a, List.mem_finRange _, π.symm_apply_apply a⟩

theorem pairwise_permArrivals (π : A ≃ Fin (Fintype.card A)) :
    (permArrivals π).Pairwise (fun a b => (π a).1 < (π b).1) := by
  unfold permArrivals
  rw [List.pairwise_map]
  have hrange : (List.finRange (Fintype.card A)).Pairwise (fun i j => i.1 < j.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [List.getElem_finRange] using hij
  exact hrange.imp fun {i j} h => by simpa using h

private theorem gridKey_antisymm {K : ℕ} (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A)) :
    Std.Antisymm (fun a b => gridKey y ord a ≤ gridKey y ord b) :=
  ⟨fun _ _ h₁ h₂ => gridKey_injective y ord (le_antisymm h₁ h₂)⟩

/-- Arrival list of all items in `A` sorted in increasing order of `gridKey y ord`. -/
def gridArrivals {K : ℕ} (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A)) : List A :=
  have : Std.Antisymm (fun a b => gridKey y ord a ≤ gridKey y ord b) := gridKey_antisymm y ord
  Finset.univ.sort (fun a b => gridKey y ord a ≤ gridKey y ord b)

theorem nodup_gridArrivals {K : ℕ} (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A)) :
    (gridArrivals y ord).Nodup := by
  unfold gridArrivals
  have : Std.Antisymm (fun a b => gridKey y ord a ≤ gridKey y ord b) := gridKey_antisymm y ord
  exact Finset.sort_nodup _ _

theorem mem_gridArrivals {K : ℕ} (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A)) (a : A) :
    a ∈ gridArrivals y ord := by
  unfold gridArrivals
  have : Std.Antisymm (fun a b => gridKey y ord a ≤ gridKey y ord b) := gridKey_antisymm y ord
  exact (Finset.mem_sort _).mpr (Finset.mem_univ a)

theorem pairwise_gridArrivals {K : ℕ} (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A)) :
    (gridArrivals y ord).Pairwise (fun a b => gridKey y ord a < gridKey y ord b) := by
  have : Std.Antisymm (fun a b => gridKey y ord a ≤ gridKey y ord b) := gridKey_antisymm y ord
  have hle : (gridArrivals y ord).Pairwise (fun a b => gridKey y ord a ≤ gridKey y ord b) :=
    Finset.pairwise_sort Finset.univ (fun a b => gridKey y ord a ≤ gridKey y ord b)
  have hnd : (gridArrivals y ord).Nodup := nodup_gridArrivals y ord
  exact (hle.and hnd).imp fun {a b} ⟨h1, h2⟩ =>
    lt_of_le_of_ne h1 (fun heq => h2 (gridKey_injective y ord heq))

theorem val_le_of_gridKey_le' {K : ℕ} {y : A → Fin K}
    {ord : A ≃ Fin (Fintype.card A)} {u v : A} (h : gridKey y ord u ≤ gridKey y ord v) :
    (y u).1 ≤ (y v).1 := by
  simp only [gridKey] at h
  by_contra hgt
  push Not at hgt
  have hmul : Fintype.card A * ((y v).1 + 1) ≤ Fintype.card A * (y u).1 :=
    Nat.mul_le_mul_left (Fintype.card A) hgt
  rw [Nat.mul_succ] at hmul
  have hv := (ord v).2
  omega

private theorem list_eq_of_pairwise_lt {α : Type*} {f : α → ℕ} {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (fun a b => f a < f b)) (h₂ : l₂.Pairwise (fun a b => f a < f b))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b bs =>
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        by_contra hne
        have ha_bs : a ∈ bs :=
          (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hb_as : b ∈ as :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        have h1 : f a < f b := ha_lt b hb_as
        have h2 : f b < f a := hb_lt a ha_bs
        omega
      subst hab
      congr 1
      refine ih has hbs fun x => ?_
      have hx_ne : x = a → x ∉ as ∧ x ∉ bs := by
        rintro rfl
        exact ⟨fun h => lt_irrefl _ (ha_lt x h), fun h => lt_irrefl _ (hb_lt x h)⟩
      constructor
      · intro hx
        have hne : x ≠ a := fun h => (hx_ne h).1 hx
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := fun h => (hx_ne h).2 hx
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

theorem split_filter_le_of_pairwise_lt {α : Type*} (f : α → ℕ) (c : ℕ) (l : List α)
    (hl : l.Pairwise (fun a b => f a < f b)) :
    l = l.filter (fun a => decide (f a ≤ c)) ++ l.filter (fun a => decide (c < f a)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hl
    simp only [List.filter_cons]
    by_cases hle : f a ≤ c
    · have hnot : ¬ c < f a := by omega
      simp only [decide_eq_true hle, decide_eq_false hnot]
      congr 1
      exact ih hrest
    · have hgt : c < f a := by omega
      have hfilt_nil : rest.filter (fun b => decide (f b ≤ c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hlt := ha b hb
        simp only [decide_eq_true_eq]
        omega
      have hfilt_all : rest.filter (fun b => decide (c < f b)) = rest := by
        rw [List.filter_eq_self]
        intro b hb
        have hlt := ha b hb
        simp only [decide_eq_true_eq]
        omega
      simp [decide_eq_false hle, decide_eq_true hgt, hfilt_nil, hfilt_all]

theorem split_filter_lt_of_pairwise_lt {α : Type*} (f : α → ℕ) (c : ℕ) (l : List α)
    (hl : l.Pairwise (fun a b => f a < f b)) :
    l = l.filter (fun a => decide (f a < c)) ++ l.filter (fun a => decide (c ≤ f a)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hl
    simp only [List.filter_cons]
    by_cases hlt : f a < c
    · have hnot : ¬ c ≤ f a := by omega
      simp only [decide_eq_true hlt, decide_eq_false hnot]
      congr 1
      exact ih hrest
    · have hge : c ≤ f a := by omega
      have hfilt_nil : rest.filter (fun b => decide (f b < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hlt' := ha b hb
        simp only [decide_eq_true_eq]
        omega
      have hfilt_all : rest.filter (fun b => decide (c ≤ f b)) = rest := by
        rw [List.filter_eq_self]
        intro b hb
        have hlt' := ha b hb
        simp only [decide_eq_true_eq]
        omega
      simp [decide_eq_false hlt, decide_eq_true hge, hfilt_nil, hfilt_all]

/-- Splitting `gridArrivals y ord` at item `a_i`: the prefix before `a_i` is
`filter (gridKey < gridKey a_i)`, followed by `a_i` and `filter (gridKey > gridKey a_i)`. -/
theorem gridArrivals_split_at {K : ℕ} (y : A → Fin K)
    (ord : A ≃ Fin (Fintype.card A)) (a_i : A) :
    gridArrivals y ord =
      (gridArrivals y ord).filter (fun b => decide (gridKey y ord b < gridKey y ord a_i)) ++
        a_i ::
        (gridArrivals y ord).filter (fun b => decide (gridKey y ord a_i < gridKey y ord b)) := by
  have hpw := pairwise_gridArrivals y ord
  have h1 := split_filter_lt_of_pairwise_lt (gridKey y ord) (gridKey y ord a_i)
    (gridArrivals y ord) hpw
  set geList := (gridArrivals y ord).filter
    (fun b => decide (gridKey y ord a_i ≤ gridKey y ord b))
  have hge_pw : geList.Pairwise (fun a b => gridKey y ord a < gridKey y ord b) :=
    hpw.filter _
  have hge_eq : geList =
      a_i :: (gridArrivals y ord).filter
        (fun b => decide (gridKey y ord a_i < gridKey y ord b)) := by
    have hlt_pw : (a_i :: (gridArrivals y ord).filter
        (fun b => decide (gridKey y ord a_i < gridKey y ord b))).Pairwise
        (fun a b => gridKey y ord a < gridKey y ord b) := by
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, hpw.filter _⟩
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    refine list_eq_of_pairwise_lt hge_pw hlt_pw fun x => ?_
    simp only [geList, List.mem_filter, List.mem_cons, mem_gridArrivals, true_and,
      decide_eq_true_eq]
    constructor
    · intro hle
      by_cases hx : x = a_i
      · exact Or.inl hx
      · exact Or.inr (lt_of_le_of_ne hle fun h => hx (gridKey_injective y ord h.symm))
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact hlt.le
  rw [← hge_eq]
  exact h1

/-- Deleting `a_i` from the prefix `{b | gridKey(y[a_i ↦ r], b) ≤ gridKey(y[a_i ↦ θ], a_i)}`
recovers the exact prefix before `a_i` in `gridArrivals (Function.update y a_i θ) ord`. -/
theorem filter_ne_prefix_update_eq [DecidableEq A] {K : ℕ} (y : A → Fin K)
    (ord : A ≃ Fin (Fintype.card A)) (a_i : A) (r θ : Fin K) :
    ((gridArrivals (Function.update y a_i r) ord).filter
      (fun b => decide (gridKey (Function.update y a_i r) ord b ≤
        gridKey (Function.update y a_i θ) ord a_i))).filter (· ≠ a_i) =
    (gridArrivals (Function.update y a_i θ) ord).filter
      (fun b => decide (gridKey (Function.update y a_i θ) ord b <
        gridKey (Function.update y a_i θ) ord a_i)) := by
  let p1 : A → Bool := fun b =>
    decide (gridKey (Function.update y a_i r) ord b ≤ gridKey (Function.update y a_i θ) ord a_i)
  let p2 : A → Bool := fun b => decide (b ≠ a_i)
  let p3 : A → Bool := fun b =>
    decide (gridKey (Function.update y a_i θ) ord b < gridKey (Function.update y a_i θ) ord a_i)
  have hpwL : (((gridArrivals (Function.update y a_i r) ord).filter p1).filter p2).Pairwise
      (fun a b => gridKey y ord a < gridKey y ord b) := by
    have h0 := ((pairwise_gridArrivals (Function.update y a_i r) ord).filter p1).filter p2
    refine h0.imp_of_mem fun {u v} hu hv hlt => ?_
    have hun : u ≠ a_i := of_decide_eq_true (List.mem_filter.mp hu).2
    have hvn : v ≠ a_i := of_decide_eq_true (List.mem_filter.mp hv).2
    simpa [gridKey, Function.update_of_ne hun, Function.update_of_ne hvn] using hlt
  have hpwR : ((gridArrivals (Function.update y a_i θ) ord).filter p3).Pairwise
      (fun a b => gridKey y ord a < gridKey y ord b) := by
    have h0 := (pairwise_gridArrivals (Function.update y a_i θ) ord).filter p3
    refine h0.imp_of_mem fun {u v} hu hv hlt => ?_
    have hun : u ≠ a_i := by
      rintro rfl
      exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hu).2)
    have hvn : v ≠ a_i := by
      rintro rfl
      exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hv).2)
    simpa [gridKey, Function.update_of_ne hun, Function.update_of_ne hvn] using hlt
  refine list_eq_of_pairwise_lt hpwL hpwR fun x => ?_
  simp only [List.mem_filter, mem_gridArrivals, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hne⟩
    have hkey : gridKey (Function.update y a_i r) ord x =
        gridKey (Function.update y a_i θ) ord x := by
      simp [gridKey, Function.update_of_ne hne]
    rw [hkey] at hle
    exact lt_of_le_of_ne hle fun h => hne (gridKey_injective _ ord h)
  · intro hlt
    have hne : x ≠ a_i := by rintro rfl; exact lt_irrefl _ hlt
    have hkey : gridKey (Function.update y a_i r) ord x =
        gridKey (Function.update y a_i θ) ord x := by
      simp [gridKey, Function.update_of_ne hne]
    exact ⟨hkey ▸ hlt.le, hne⟩

/-- When `r₁ ≤ r₂`, the arrival prefix strictly before `a_i` under `y[a_i ↦ r₁]` is a prefix of
the arrival prefix strictly before `a_i` under `y[a_i ↦ r₂]`. -/
theorem prefix_before_update_mono [DecidableEq A] {K : ℕ} (y : A → Fin K)
    (ord : A ≃ Fin (Fintype.card A)) (a_i : A) {r₁ r₂ : Fin K} (hr : r₁.1 ≤ r₂.1) :
    ∃ suf : List A,
      (gridArrivals (Function.update y a_i r₂) ord).filter
        (fun b => decide (gridKey (Function.update y a_i r₂) ord b <
          gridKey (Function.update y a_i r₂) ord a_i)) =
      (gridArrivals (Function.update y a_i r₁) ord).filter
        (fun b => decide (gridKey (Function.update y a_i r₁) ord b <
          gridKey (Function.update y a_i r₁) ord a_i)) ++ suf := by
  let p1 : A → Bool := fun b =>
    decide (gridKey (Function.update y a_i r₁) ord b < gridKey (Function.update y a_i r₁) ord a_i)
  let p2 : A → Bool := fun b =>
    decide (gridKey (Function.update y a_i r₂) ord b < gridKey (Function.update y a_i r₂) ord a_i)
  set L₁ := (gridArrivals (Function.update y a_i r₁) ord).filter p1
  set L₂ := (gridArrivals (Function.update y a_i r₂) ord).filter p2
  have hL₂_pw : L₂.Pairwise (fun a b => gridKey y ord a < gridKey y ord b) := by
    have h0 := (pairwise_gridArrivals (Function.update y a_i r₂) ord).filter p2
    refine h0.imp_of_mem fun {u v} hu hv hlt => ?_
    have hun : u ≠ a_i := by
      rintro rfl; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hu).2)
    have hvn : v ≠ a_i := by
      rintro rfl; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hv).2)
    simpa [gridKey, Function.update_of_ne hun, Function.update_of_ne hvn] using hlt
  have hL₁_pw : L₁.Pairwise (fun a b => gridKey y ord a < gridKey y ord b) := by
    have h0 := (pairwise_gridArrivals (Function.update y a_i r₁) ord).filter p1
    refine h0.imp_of_mem fun {u v} hu hv hlt => ?_
    have hun : u ≠ a_i := by
      rintro rfl; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hu).2)
    have hvn : v ≠ a_i := by
      rintro rfl; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hv).2)
    simpa [gridKey, Function.update_of_ne hun, Function.update_of_ne hvn] using hlt
  have hsplit := split_filter_lt_of_pairwise_lt (gridKey y ord)
    (gridKey (Function.update y a_i r₁) ord a_i) L₂ hL₂_pw
  have hkey_le : gridKey (Function.update y a_i r₁) ord a_i ≤
      gridKey (Function.update y a_i r₂) ord a_i := by
    simp only [gridKey, Function.update_self]
    have hmul := Nat.mul_le_mul_left (Fintype.card A) hr
    omega
  have hpref : L₂.filter (fun b => decide (gridKey y ord b <
      gridKey (Function.update y a_i r₁) ord a_i)) = L₁ := by
    refine list_eq_of_pairwise_lt (hL₂_pw.filter _) hL₁_pw fun x => ?_
    simp only [L₁, L₂, p1, p2, List.mem_filter, mem_gridArrivals, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hx2, hx1⟩
      have hne : x ≠ a_i := by rintro rfl; exact lt_irrefl _ hx2
      simpa [gridKey, Function.update_of_ne hne] using hx1
    · intro hx1
      have hne : x ≠ a_i := by rintro rfl; exact lt_irrefl _ hx1
      have hkx : gridKey (Function.update y a_i r₁) ord x = gridKey y ord x := by
        simp [gridKey, Function.update_of_ne hne]
      have hkx2 : gridKey (Function.update y a_i r₂) ord x = gridKey y ord x := by
        simp [gridKey, Function.update_of_ne hne]
      rw [hkx] at hx1
      exact ⟨by rw [hkx2]; exact lt_of_lt_of_le hx1 hkey_le, hx1⟩
  refine ⟨L₂.filter (fun b => decide (gridKey (Function.update y a_i r₁) ord a_i ≤
    gridKey y ord b)), ?_⟩
  rw [← hpref]
  exact hsplit

/-- If `y : A → Fin K` is injective and `y u = S.orderEmbOfFin hc (π u)`, then `gridArrivals y ord`
coincides identically with `permArrivals π`. -/
theorem gridArrivals_eq_permArrivals {K : ℕ}
    (ord : A ≃ Fin (Fintype.card A)) (S : Finset (Fin K)) (hc : S.card = Fintype.card A)
    (π : A ≃ Fin (Fintype.card A)) :
    gridArrivals (fun u : A => S.orderEmbOfFin hc (π u)) ord = permArrivals π := by
  set y : A → Fin K := fun u => S.orderEmbOfFin hc (π u)
  have hpw_grid : (gridArrivals y ord).Pairwise (fun a b => (π a).1 < (π b).1) := by
    refine (pairwise_gridArrivals y ord).imp fun {a b} hlt => ?_
    have hy_le : (y a).1 ≤ (y b).1 := val_le_of_gridKey_le' hlt.le
    have hy_ne : y a ≠ y b := fun heq => by
      have hab : a = b := π.injective ((S.orderEmbOfFin hc).injective heq)
      subst hab
      exact lt_irrefl _ hlt
    have hy_lt : y a < y b := lt_of_le_of_ne (Fin.le_def.mpr hy_le) hy_ne
    exact Fin.lt_def.mp ((S.orderEmbOfFin hc).lt_iff_lt.mp hy_lt)
  refine list_eq_of_pairwise_lt hpw_grid (pairwise_permArrivals π) fun x => ?_
  simp [mem_gridArrivals, mem_permArrivals]

end ArrivalOrders

/-! ### Telescoping Marginal Laminar Dual on the Discrete `K`-Grid -/

section TelescopingDual

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

private noncomputable def laminarParent? (ℱ : Finset (Finset A)) (B : Finset A) :
    Option (Finset A) := by
  classical
  let anc := ℱ.filter (fun C => B ⊂ C)
  exact if h : anc.Nonempty then some (anc.exists_min_image Finset.card h).choose else none

private theorem laminarParent?_spec {ℱ : Finset (Finset A)} (hlam : IsLaminarFamily ℱ)
    (hne : ∀ C ∈ ℱ, C.Nonempty) {B : Finset A} (hB : B ∈ ℱ) :
    match laminarParent? ℱ B with
    | none => ∀ C ∈ ℱ, ¬ B ⊂ C
    | some P₀ => P₀ ∈ ℱ ∧ B ⊂ P₀ ∧ ∀ C ∈ ℱ, B ⊂ C → P₀ ⊆ C := by
  classical
  unfold laminarParent?
  dsimp only
  split_ifs with hanc
  · set P₀ := (Finset.exists_min_image (ℱ.filter (fun C => B ⊂ C)) Finset.card hanc).choose
    have hP₀_spec :=
      (Finset.exists_min_image (ℱ.filter (fun C => B ⊂ C)) Finset.card hanc).choose_spec
    have hP₀_mem : P₀ ∈ ℱ := (Finset.mem_filter.mp hP₀_spec.1).1
    have hBP₀ : B ⊂ P₀ := (Finset.mem_filter.mp hP₀_spec.1).2
    refine ⟨hP₀_mem, hBP₀, fun C hC hBC => ?_⟩
    obtain ⟨x, hxB⟩ := hne B hB
    have hcard : P₀.card ≤ C.card := hP₀_spec.2 C (Finset.mem_filter.mpr ⟨hC, hBC⟩)
    rcases (isLaminarFamily_iff.mp hlam) P₀ hP₀_mem C hC with hsub | hsup | hdisj
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsup hcard).symm ▸ subset_rfl
    · exact absurd (hBC.1 hxB) (Finset.disjoint_left.mp hdisj (hBP₀.1 hxB))
  · intro C hC hBC
    exact hanc ⟨C, Finset.mem_filter.mpr ⟨hC, hBC⟩⟩

/-- Saturation height `h(C)` of a tight set `C` on platform `p` under matching `S_p` and ranks
`y : A → Fin K`: `1` if `S_p ∩ C = ∅` (quota `0`), else
`1 - djkWeight K (max_{a ∈ S_p ∩ C} y a)`. -/
noncomputable def satHeight {K : ℕ} (y : A → Fin K) (S_p C : Finset A) : ℝ :=
  if (S_p ∩ C).Nonempty then
    1 - djkWeight K ((S_p ∩ C).sup (fun a => (y a).1))
  else
    1

theorem satHeight_nonneg {K : ℕ} (y : A → Fin K) (S_p C : Finset A) :
    0 ≤ satHeight y S_p C := by
  unfold satHeight
  split_ifs
  · linarith [djkWeight_le_one K ((S_p ∩ C).sup fun a => (y a).1)]
  · norm_num

theorem satHeight_anti {K : ℕ} (y : A → Fin K) (S_p : Finset A)
    {B C : Finset A} (hBC : B ⊆ C) :
    satHeight y S_p C ≤ satHeight y S_p B := by
  unfold satHeight
  split_ifs with hC hB hB
  · have hsup : (S_p ∩ B).sup (fun a => (y a).1) ≤ (S_p ∩ C).sup (fun a => (y a).1) :=
      Finset.sup_mono (Finset.inter_subset_inter_left hBC)
    linarith [djkWeight_mono (K := K) hsup]
  · linarith [djkWeight_nonneg K ((S_p ∩ C).sup fun a => (y a).1)]
  · exact absurd (hB.mono (Finset.inter_subset_inter_left hBC)) hC
  · exact le_rfl

theorem satHeight_le_elem {K : ℕ} (y : A → Fin K) {S_p C : Finset A}
    {a : A} (ha : a ∈ S_p ∩ C) :
    satHeight y S_p C ≤ 1 - djkWeight K (y a).1 := by
  have hne : (S_p ∩ C).Nonempty := ⟨a, ha⟩
  simp only [satHeight, hne, ↓reduceIte]
  have hle : (y a).1 ≤ (S_p ∩ C).sup (fun b => (y b).1) :=
    Finset.le_sup (f := fun b => (y b).1) ha
  linarith [djkWeight_mono (K := K) hle]

theorem satHeight_ge_of_forall_le {K : ℕ} (y : A → Fin K) {S_p C : Finset A} {θ : ℕ}
    (hle : ∀ a ∈ S_p ∩ C, (y a).1 ≤ θ) :
    1 - djkWeight K θ ≤ satHeight y S_p C := by
  unfold satHeight
  split_ifs with hne
  · have hsup : (S_p ∩ C).sup (fun a => (y a).1) ≤ θ := Finset.sup_le hle
    linarith [djkWeight_mono (K := K) hsup]
  · linarith [djkWeight_nonneg K θ]

private noncomputable def marginalBeta {K : ℕ} (y : A → Fin K) (S_p : Finset A)
    (ℱ : Finset (Finset A)) (B : Finset A) : ℝ :=
  match laminarParent? ℱ B with
  | none => satHeight y S_p B
  | some P₀ => satHeight y S_p B - satHeight y S_p P₀

private theorem marginalBeta_nonneg {K : ℕ} (y : A → Fin K) (S_p : Finset A)
    {ℱ : Finset (Finset A)} (hlam : IsLaminarFamily ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    {B : Finset A} (hB : B ∈ ℱ) :
    0 ≤ marginalBeta y S_p ℱ B := by
  unfold marginalBeta
  have hspec := laminarParent?_spec hlam hne hB
  cases hp : laminarParent? ℱ B with
  | none => exact satHeight_nonneg y S_p B
  | some P₀ =>
    rw [hp] at hspec
    linarith [satHeight_anti y S_p hspec.2.1.1]

private theorem sum_marginalBeta_supersets {K : ℕ} (y : A → Fin K) (S_p : Finset A)
    {ℱ : Finset (Finset A)} (hlam : IsLaminarFamily ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    {D : Finset A} (hD : D ∈ ℱ) :
    ∑ C ∈ ℱ.filter (fun C => D ⊆ C), marginalBeta y S_p ℱ C = satHeight y S_p D := by
  classical
  have hgen : ∀ n : ℕ, ∀ D ∈ ℱ, (ℱ.filter (fun C => D ⊂ C)).card = n →
      ∑ C ∈ ℱ.filter (fun C => D ⊆ C), marginalBeta y S_p ℱ C = satHeight y S_p D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hD hcard
      have hspec := laminarParent?_spec hlam hne hD
      cases hp : laminarParent? ℱ D with
      | none =>
        rw [hp] at hspec
        have hfilt : ℱ.filter (fun C => D ⊆ C) = {D} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hC, hDC⟩
            by_contra hne'
            exact hspec C hC (Finset.ssubset_iff_subset_ne.mpr ⟨hDC, Ne.symm hne'⟩)
          · rintro rfl; exact ⟨hD, subset_rfl⟩
        rw [hfilt, Finset.sum_singleton, marginalBeta, hp]
      | some P₀ =>
        rw [hp] at hspec
        obtain ⟨hP₀, hDP₀, hmin⟩ := hspec
        have hfilt : ℱ.filter (fun C => D ⊆ C) = insert D (ℱ.filter (fun C => P₀ ⊆ C)) := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hC, hDC⟩
            by_cases hCD : C = D
            · exact Or.inl hCD
            · exact Or.inr ⟨hC, hmin C hC (Finset.ssubset_iff_subset_ne.mpr ⟨hDC, Ne.symm hCD⟩)⟩
          · rintro (rfl | ⟨hC, hP₀C⟩)
            · exact ⟨hD, subset_rfl⟩
            · exact ⟨hC, hDP₀.1.trans hP₀C⟩
        have hD_not : D ∉ ℱ.filter (fun C => P₀ ⊆ C) := fun h =>
          hDP₀.2 (Finset.mem_filter.mp h).2
        have hlt : (ℱ.filter (fun C => P₀ ⊂ C)).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro C hC
            obtain ⟨hCℱ, hP₀C⟩ := Finset.mem_filter.mp hC
            exact Finset.mem_filter.mpr ⟨hCℱ, hDP₀.trans hP₀C⟩
          · intro heq
            have hmem : P₀ ∈ ℱ.filter (fun C => P₀ ⊂ C) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨hP₀, hDP₀⟩
            exact (Finset.mem_filter.mp hmem).2.2 subset_rfl
        have hrec := ih _ hlt P₀ hP₀ rfl
        rw [hfilt, Finset.sum_insert hD_not, hrec, marginalBeta, hp]
        ring
  exact hgen _ D hD rfl

private theorem sum_marginalBeta_mul_card_le {K : ℕ} (y : A → Fin K) (S_p : Finset A)
    {ℱ : Finset (Finset A)} (hlam : IsLaminarFamily ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty) :
    ∑ C ∈ ℱ, marginalBeta y S_p ℱ C * ((S_p ∩ C).card : ℝ) ≤
      ∑ a ∈ S_p, (1 - djkWeight K (y a).1) := by
  classical
  let children : Finset A → Finset (Finset A) := fun C =>
    ℱ.filter (fun B => laminarParent? ℱ B = some C)
  let own : Finset A → Finset A := fun C =>
    (S_p ∩ C) \ (children C).biUnion id
  have hchild_sub : ∀ C ∈ ℱ, ∀ B ∈ children C, B ⊂ C := by
    intro C _ B hB
    obtain ⟨hBℱ, hBp⟩ := Finset.mem_filter.mp hB
    have hspec := laminarParent?_spec hlam hne hBℱ
    rw [hBp] at hspec
    exact hspec.2.1
  have hchild_disj : ∀ C ∈ ℱ, Set.PairwiseDisjoint (children C : Set (Finset A)) id := by
    intro C _ B₁ hB₁ B₂ hB₂ hne12
    obtain ⟨hB₁ℱ, hB₁p⟩ := Finset.mem_filter.mp hB₁
    obtain ⟨hB₂ℱ, hB₂p⟩ := Finset.mem_filter.mp hB₂
    have hspec₁ := laminarParent?_spec hlam hne hB₁ℱ
    have hspec₂ := laminarParent?_spec hlam hne hB₂ℱ
    rw [hB₁p] at hspec₁
    rw [hB₂p] at hspec₂
    rcases (isLaminarFamily_iff.mp hlam) B₁ hB₁ℱ B₂ hB₂ℱ with hsub | hsup | hdisj
    · have hssub : B₁ ⊂ B₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne12⟩
      exact absurd (hspec₁.2.2 B₂ hB₂ℱ hssub) hspec₂.2.1.2
    · have hssub : B₂ ⊂ B₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hsup, Ne.symm hne12⟩
      exact absurd (hspec₂.2.2 B₁ hB₁ℱ hssub) hspec₁.2.1.2
    · exact hdisj
  have hcard_split : ∀ C ∈ ℱ,
      ((S_p ∩ C).card : ℝ) = ((own C).card : ℝ) +
        ∑ B ∈ children C, ((S_p ∩ B).card : ℝ) := by
    intro C hC
    have hUsub : (children C).biUnion id ⊆ C := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      exact (hchild_sub C hC B hB).1 hxB
    have hinter : (S_p ∩ C) ∩ (children C).biUnion id = S_p ∩ (children C).biUnion id := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨hxS, _⟩, hxU⟩ => ⟨hxS, hxU⟩,
        fun ⟨hxS, hxU⟩ => ⟨⟨hxS, hUsub hxU⟩, hxU⟩⟩
    have hbi : S_p ∩ (children C).biUnion id = (children C).biUnion (fun B => S_p ∩ B) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨h1, B, hB, hxB⟩ => ⟨B, hB, h1, hxB⟩, fun ⟨B, hB, h1, hxB⟩ => ⟨h1, B, hB, hxB⟩⟩
    have hdisj' : Set.PairwiseDisjoint (children C : Set (Finset A)) (fun B => S_p ∩ B) :=
      fun B₁ hB₁ B₂ hB₂ hne12 =>
        (hchild_disj C hC hB₁ hB₂ hne12).mono Finset.inter_subset_right Finset.inter_subset_right
    have hnat : (S_p ∩ C).card = (own C).card + ∑ B ∈ children C, (S_p ∩ B).card := by
      have h1 := Finset.card_inter_add_card_sdiff (S_p ∩ C) ((children C).biUnion id)
      rw [hinter, hbi, Finset.card_biUnion hdisj'] at h1
      change (∑ B ∈ children C, (S_p ∩ B).card) + (own C).card = (S_p ∩ C).card at h1
      omega
    exact_mod_cast hnat
  have hparent_sum :
      ∑ B ∈ ℱ, (match laminarParent? ℱ B with
        | none => (0 : ℝ)
        | some P₀ => satHeight y S_p P₀) * ((S_p ∩ B).card : ℝ) =
      ∑ C ∈ ℱ, satHeight y S_p C * ∑ B ∈ children C, ((S_p ∩ B).card : ℝ) := by
    have hrhs : ∑ C ∈ ℱ, satHeight y S_p C * ∑ B ∈ children C, ((S_p ∩ B).card : ℝ) =
        ∑ C ∈ ℱ, ∑ B ∈ ℱ,
          if laminarParent? ℱ B = some C then
            satHeight y S_p C * ((S_p ∩ B).card : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hspec := laminarParent?_spec hlam hne hB
    cases hp : laminarParent? ℱ B with
    | none => simp
    | some P₀ =>
      rw [hp] at hspec
      rw [Finset.sum_eq_single P₀]
      · simp
      · intro C _ hCP₀
        simp [Ne.symm hCP₀]
      · intro hnot; exact absurd hspec.1 hnot
  have hparts : ∑ C ∈ ℱ, marginalBeta y S_p ℱ C * ((S_p ∩ C).card : ℝ) =
      ∑ C ∈ ℱ, satHeight y S_p C * ((own C).card : ℝ) := by
    have hsplit_beta : ∀ B ∈ ℱ,
        marginalBeta y S_p ℱ B * ((S_p ∩ B).card : ℝ) =
          satHeight y S_p B * ((S_p ∩ B).card : ℝ) -
            (match laminarParent? ℱ B with
              | none => (0 : ℝ)
              | some P₀ => satHeight y S_p P₀) * ((S_p ∩ B).card : ℝ) := by
      intro B _
      unfold marginalBeta
      cases laminarParent? ℱ B <;> ring
    rw [Finset.sum_congr rfl hsplit_beta, Finset.sum_sub_distrib, hparent_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [hcard_split C hC]
    ring
  have hown_disj : Set.PairwiseDisjoint (ℱ : Set (Finset A)) own := by
    intro C₁ hC₁ C₂ hC₂ hne12
    change Disjoint (own C₁) (own C₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have haC₁ : a ∈ C₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₁).1).2
    have haC₂ : a ∈ C₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₂).1).2
    have haux : ∀ {X Y : Finset A}, X ∈ ℱ → Y ∈ ℱ → X ⊂ Y → a ∈ X → a ∉ own Y := by
      intro X Y hX hY hXY haX haY
      let Q := ℱ.filter (fun B => X ⊆ B ∧ B ⊂ Y)
      have hQne : Q.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, subset_rfl, hXY⟩⟩
      obtain ⟨B, hBQ, hBmax⟩ := Q.exists_max_image Finset.card hQne
      obtain ⟨hBℱ, hXB, hBY⟩ := Finset.mem_filter.mp hBQ
      have hBp : laminarParent? ℱ B = some Y := by
        have hspec := laminarParent?_spec hlam hne hBℱ
        cases hp : laminarParent? ℱ B with
        | none =>
          rw [hp] at hspec
          exact absurd hBY (hspec Y hY)
        | some P₀ =>
          rw [hp] at hspec
          have hP₀Y : P₀ ⊆ Y := hspec.2.2 Y hY hBY
          by_cases heq : P₀ = Y
          · rw [heq]
          · have hP₀Q : P₀ ∈ Q := Finset.mem_filter.mpr
              ⟨hspec.1, hXB.trans hspec.2.1.1,
                Finset.ssubset_iff_subset_ne.mpr ⟨hP₀Y, heq⟩⟩
            have hle := hBmax P₀ hP₀Q
            have hlt : B.card < P₀.card := Finset.card_lt_card hspec.2.1
            omega
      have hBch : B ∈ children Y := Finset.mem_filter.mpr ⟨hBℱ, hBp⟩
      exact (Finset.mem_sdiff.mp haY).2 (Finset.mem_biUnion.mpr ⟨B, hBch, hXB haX⟩)
    rcases (isLaminarFamily_iff.mp hlam) C₁ hC₁ C₂ hC₂ with hsub | hsup | hdisj
    · exact haux hC₁ hC₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne12⟩) haC₁ ha₂
    · exact haux hC₂ hC₁ (Finset.ssubset_iff_subset_ne.mpr ⟨hsup, Ne.symm hne12⟩) haC₂ ha₁
    · exact Finset.disjoint_left.mp hdisj haC₁ haC₂
  rw [hparts]
  calc ∑ C ∈ ℱ, satHeight y S_p C * ((own C).card : ℝ)
      ≤ ∑ C ∈ ℱ, ∑ a ∈ own C, (1 - djkWeight K (y a).1) := by
        refine Finset.sum_le_sum fun C _ => ?_
        calc satHeight y S_p C * ((own C).card : ℝ)
            = ∑ _a ∈ own C, satHeight y S_p C := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ own C, (1 - djkWeight K (y a).1) :=
              Finset.sum_le_sum fun a ha =>
                satHeight_le_elem y (Finset.mem_sdiff.mp ha).1
    _ = ∑ a ∈ ℱ.biUnion own, (1 - djkWeight K (y a).1) :=
        (Finset.sum_biUnion hown_disj).symm
    _ ≤ ∑ a ∈ S_p, (1 - djkWeight K (y a).1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => ?_
        · intro a ha
          obtain ⟨C, _, haC⟩ := Finset.mem_biUnion.mp ha
          exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp haC).1).1
        · linarith [djkWeight_le_one K (y a).1]

/-- The laminar family of nonempty tight item member sets for item `a` under matching `M`. -/
noncomputable def tightItemSets (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    (M : Finset (A × P)) (a : A) : Finset (Finset P) := by
  classical
  let S_a := ManyToOneCMM.matchedPlatforms M a
  exact (((itemConstraints I hlam a).constraints.filter fun c =>
    decide (c.members.Nonempty ∧ (S_a ∩ c.members).card = c.quota)).map
      ClassConstraint.members).toFinset

/-- The laminar family of nonempty tight platform member sets for platform `p` under matching
`M`. -/
noncomputable def tightPlatSets (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    (M : Finset (A × P)) (p : P) : Finset (Finset A) := by
  classical
  let S_p := ManyToOneCMM.matchedItems M p
  exact (((platformConstraints I hlam p).constraints.filter fun c =>
    decide (c.members.Nonempty ∧ (S_p ∩ c.members).card = c.quota)).map
      ClassConstraint.members).toFinset

theorem mem_tightItemSets_iff {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M : Finset (A × P)} {a : A} {B : Finset P} :
    B ∈ tightItemSets I hlam M a ↔
      B.Nonempty ∧ ∃ c ∈ (itemConstraints I hlam a).constraints,
        c.members = B ∧ (ManyToOneCMM.matchedPlatforms M a ∩ B).card = c.quota := by
  classical
  simp only [tightItemSets, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hne, hq⟩, rfl⟩; exact ⟨hne, c, hc, rfl, hq⟩
  · rintro ⟨hne, c, hc, rfl, hq⟩; exact ⟨c, ⟨hc, hne, hq⟩, rfl⟩

theorem mem_tightPlatSets_iff {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M : Finset (A × P)} {p : P} {B : Finset A} :
    B ∈ tightPlatSets I hlam M p ↔
      B.Nonempty ∧ ∃ c ∈ (platformConstraints I hlam p).constraints,
        c.members = B ∧ (ManyToOneCMM.matchedItems M p ∩ B).card = c.quota := by
  classical
  simp only [tightPlatSets, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hne, hq⟩, rfl⟩; exact ⟨hne, c, hc, rfl, hq⟩
  · rintro ⟨hne, c, hc, rfl, hq⟩; exact ⟨c, ⟨hc, hne, hq⟩, rfl⟩

private theorem isLaminarFamily_tightItemSets (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (M : Finset (A × P)) (a : A) :
    IsLaminarFamily (tightItemSets I hlam M a) := by
  rw [isLaminarFamily_iff]
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨_, c₁, hc₁, rfl, _⟩ := mem_tightItemSets_iff.mp hB₁
  obtain ⟨_, c₂, hc₂, rfl, _⟩ := mem_tightItemSets_iff.mp hB₂
  exact Finset.nestedOrDisjoint_def.mp ((itemConstraints I hlam a).nestedOrDisjoint_of_mem hc₁ hc₂)

private theorem isLaminarFamily_tightPlatSets (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (M : Finset (A × P)) (p : P) :
    IsLaminarFamily (tightPlatSets I hlam M p) := by
  rw [isLaminarFamily_iff]
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨_, c₁, hc₁, rfl, _⟩ := mem_tightPlatSets_iff.mp hB₁
  obtain ⟨_, c₂, hc₂, rfl, _⟩ := mem_tightPlatSets_iff.mp hB₂
  exact Finset.nestedOrDisjoint_def.mp
    ((platformConstraints I hlam p).nestedOrDisjoint_of_mem hc₁ hc₂)

private noncomputable def itemTightRep (I : ManyToManyCMM A P)
    (M : Finset (A × P)) (a : A) (B : Finset P) : Option (Fin (I.itemClasses a).length) := by
  classical
  let S_a := ManyToOneCMM.matchedPlatforms M a
  exact if B = I.itemNeighbors a ∧ (S_a ∩ I.itemNeighbors a).card = I.itemQuota a then
    none
  else if h : ∃ k : Fin (I.itemClasses a).length,
      ((I.itemClasses a)[k]).members = B ∧ (S_a ∩ B).card = ((I.itemClasses a)[k]).quota then
    some h.choose
  else
    none

private noncomputable def platTightRep (I : ManyToManyCMM A P)
    (M : Finset (A × P)) (p : P) (B : Finset A) : Option (Fin (I.platformClasses p).length) := by
  classical
  let S_p := ManyToOneCMM.matchedItems M p
  exact if B = I.platformNeighbors p ∧ (S_p ∩ I.platformNeighbors p).card = I.platformQuota p then
    none
  else if h : ∃ k : Fin (I.platformClasses p).length,
      ((I.platformClasses p)[k]).members = B ∧
        (S_p ∩ B).card = ((I.platformClasses p)[k]).quota then
    some h.choose
  else
    none

private theorem itemTightRep_spec {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M : Finset (A × P)} {a : A} {B : Finset P} (hB : B ∈ tightItemSets I hlam M a) :
    match itemTightRep I M a B with
    | none => B = I.itemNeighbors a ∧
        (ManyToOneCMM.matchedPlatforms M a ∩ I.itemNeighbors a).card = I.itemQuota a
    | some k => ((I.itemClasses a)[k]).members = B ∧
        (ManyToOneCMM.matchedPlatforms M a ∩ B).card = ((I.itemClasses a)[k]).quota := by
  classical
  unfold itemTightRep
  dsimp only
  split_ifs with h0 h1
  · exact h0
  · exact h1.choose_spec
  · obtain ⟨_, c, hc, rfl, hq⟩ := mem_tightItemSets_iff.mp hB
    rw [itemConstraints_constraints] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact absurd ⟨rfl, hq⟩ h0
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
      exact absurd ⟨⟨i, hi⟩, rfl, hq⟩ h1

private theorem platTightRep_spec {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M : Finset (A × P)} {p : P} {B : Finset A} (hB : B ∈ tightPlatSets I hlam M p) :
    match platTightRep I M p B with
    | none => B = I.platformNeighbors p ∧
        (ManyToOneCMM.matchedItems M p ∩ I.platformNeighbors p).card = I.platformQuota p
    | some k => ((I.platformClasses p)[k]).members = B ∧
        (ManyToOneCMM.matchedItems M p ∩ B).card = ((I.platformClasses p)[k]).quota := by
  classical
  unfold platTightRep
  dsimp only
  split_ifs with h0 h1
  · exact h0
  · exact h1.choose_spec
  · obtain ⟨_, c, hc, rfl, hq⟩ := mem_tightPlatSets_iff.mp hB
    rw [platformConstraints_constraints] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact absurd ⟨rfl, hq⟩ h0
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
      exact absurd ⟨⟨i, hi⟩, rfl, hq⟩ h1

/-- **Telescoping Marginal Laminar Dual Assignment** for a laminar Many-to-Many CMM instance `I`
on discrete ranks `y : A → Fin K` and matching `M`:
* On each item `a`, every maximal tight item set `B ∈ maximalMembers (tightItemSets I hlam M a)`
  receives weight `djkWeight K (y a)` (or `1` if `S_a ∩ B = ∅`) on its canonical representative
  constraint, and every matched edge `(a, p) ∈ M` with `p` outside all maximal tight item sets
  receives `alphaEdge a p = djkWeight K (y a)`.
* On each platform `p`, every nonempty tight platform set `C ∈ tightPlatSets I hlam M p` receives
  the marginal height increment `satHeight(C) - satHeight(parent(C))` on its canonical
  representative constraint. -/
noncomputable def telescopingLaminarDual {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (y : A → Fin K) (M : Finset (A × P)) :
    DualAssignment I where
  alphaEdge := fun a p => by
    classical
    let ℳ := maximalMembers (tightItemSets I hlam M a)
    exact if (a, p) ∈ M ∧ p ∉ ℳ.biUnion id then djkWeight K (y a).1 else 0
  alphaAll := fun a => by
    classical
    let ℳ := maximalMembers (tightItemSets I hlam M a)
    let S_a := ManyToOneCMM.matchedPlatforms M a
    exact ∑ B ∈ ℳ,
      if itemTightRep I M a B = none then
        (if (S_a ∩ B).card = 0 then 1 else djkWeight K (y a).1)
      else 0
  alphaClass := fun a k => by
    classical
    let ℳ := maximalMembers (tightItemSets I hlam M a)
    let S_a := ManyToOneCMM.matchedPlatforms M a
    exact ∑ B ∈ ℳ,
      if itemTightRep I M a B = some k then
        (if (S_a ∩ B).card = 0 then 1 else djkWeight K (y a).1)
      else 0
  betaAll := fun p => by
    classical
    let ℱ := tightPlatSets I hlam M p
    let S_p := ManyToOneCMM.matchedItems M p
    exact ∑ C ∈ ℱ,
      if platTightRep I M p C = none then marginalBeta y S_p ℱ C else 0
  betaClass := fun p k => by
    classical
    let ℱ := tightPlatSets I hlam M p
    let S_p := ManyToOneCMM.matchedItems M p
    exact ∑ C ∈ ℱ,
      if platTightRep I M p C = some k then marginalBeta y S_p ℱ C else 0

/-- Non-negativity of `telescopingLaminarDual`. -/
theorem telescopingLaminarDual_isNonneg {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (y : A → Fin K) (M : Finset (A × P)) :
    (telescopingLaminarDual I hlam y M).IsNonneg := by
  classical
  rw [DualAssignment.isNonneg_iff]
  refine ⟨fun a p => ?_, fun a => ?_, fun a k => ?_, fun p => ?_, fun p k => ?_⟩
  · dsimp only [telescopingLaminarDual]
    split_ifs
    · exact djkWeight_nonneg K (y a).1
    · exact le_rfl
  · dsimp only [telescopingLaminarDual]
    refine Finset.sum_nonneg fun B _ => ?_
    split_ifs
    · norm_num
    · exact djkWeight_nonneg K (y a).1
    · exact le_rfl
  · dsimp only [telescopingLaminarDual]
    refine Finset.sum_nonneg fun B _ => ?_
    split_ifs
    · norm_num
    · exact djkWeight_nonneg K (y a).1
    · exact le_rfl
  · dsimp only [telescopingLaminarDual]
    have hlamP := isLaminarFamily_tightPlatSets I hlam M p
    have hneP : ∀ C ∈ tightPlatSets I hlam M p, C.Nonempty := fun C hC =>
      (mem_tightPlatSets_iff.mp hC).1
    refine Finset.sum_nonneg fun C hC => ?_
    split_ifs
    · exact marginalBeta_nonneg y _ hlamP hneP hC
    · exact le_rfl
  · dsimp only [telescopingLaminarDual]
    have hlamP := isLaminarFamily_tightPlatSets I hlam M p
    have hneP : ∀ C ∈ tightPlatSets I hlam M p, C.Nonempty := fun C hC =>
      (mem_tightPlatSets_iff.mp hC).1
    refine Finset.sum_nonneg fun C hC => ?_
    split_ifs
    · exact marginalBeta_nonneg y _ hlamP hneP hC
    · exact le_rfl

/-- **Dual objective upper bound**: for any feasible matching `M`,
`(telescopingLaminarDual I hlam y M).obj ≤ M.card`. -/
theorem telescopingLaminarDual_obj_le [Fintype A] [Fintype P] {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (y : A → Fin K) {M : Finset (A × P)} (hM : I.IsFeasible M) :
    (telescopingLaminarDual I hlam y M).obj ≤ (M.card : ℝ) := by
  classical
  set d := telescopingLaminarDual I hlam y M
  have hsubM : M ⊆ I.edges := (ManyToManyCMM.isFeasible_iff.mp hM).1
  have hitem_obj :
      (∑ e ∈ I.edges, d.alphaEdge e.1 e.2) +
      (∑ a : A, d.alphaAll a * (I.itemQuota a : ℝ)) +
      (∑ a : A, ∑ k : Fin (I.itemClasses a).length,
        d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ)) =
      ∑ e ∈ M, djkWeight K (y e.1).1 := by
    have hedge_part : ∑ e ∈ I.edges, d.alphaEdge e.1 e.2 =
        ∑ a : A, djkWeight K (y a).1 *
          ((ManyToOneCMM.matchedPlatforms M a \
            (maximalMembers (tightItemSets I hlam M a)).biUnion id).card : ℝ) := by
      have h1 : ∑ e ∈ I.edges, d.alphaEdge e.1 e.2 = ∑ e ∈ M, d.alphaEdge e.1 e.2 := by
        symm
        refine Finset.sum_subset hsubM fun e _ heM => ?_
        simp [d, telescopingLaminarDual, heM]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := (Finset.univ : Finset A))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      set ℳ := maximalMembers (tightItemSets I hlam M a)
      have hbij : ∑ e ∈ M.filter (·.1 = a), d.alphaEdge e.1 e.2 =
          ∑ p ∈ ManyToOneCMM.matchedPlatforms M a,
            if p ∉ ℳ.biUnion id then djkWeight K (y a).1 else 0 := by
        refine Finset.sum_bij (fun e _ => e.2) ?_ ?_ ?_ ?_
        · intro e he
          obtain ⟨heM, hea⟩ := Finset.mem_filter.mp he
          exact ManyToOneCMM.mem_matchedPlatforms.mpr
            (by rcases e with ⟨a', p'⟩; dsimp at hea; subst hea; exact heM)
        · intro e₁ he₁ e₂ he₂ h
          exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans
            (Finset.mem_filter.mp he₂).2.symm) h
        · intro p hp
          exact ⟨(a, p), Finset.mem_filter.mpr ⟨ManyToOneCMM.mem_matchedPlatforms.mp hp, rfl⟩, rfl⟩
        · intro e he
          obtain ⟨heM, hea⟩ := Finset.mem_filter.mp he
          rcases e with ⟨a', p'⟩
          dsimp only at hea
          subst hea
          simp [d, telescopingLaminarDual, ℳ, heM]
      rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      apply congrArg (fun s : Finset P => (s.card : ℝ))
      ext p
      simp [Finset.mem_filter, Finset.mem_sdiff]
    have hcls_part : ∀ a : A,
        d.alphaAll a * (I.itemQuota a : ℝ) +
          ∑ k : Fin (I.itemClasses a).length,
            d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ) =
        djkWeight K (y a).1 *
          ((ManyToOneCMM.matchedPlatforms M a ∩
            (maximalMembers (tightItemSets I hlam M a)).biUnion id).card : ℝ) := by
      intro a
      set ℱ := tightItemSets I hlam M a
      set ℳ := maximalMembers ℱ
      set S_a := ManyToOneCMM.matchedPlatforms M a
      have hℳ_sub : ℳ ⊆ ℱ := maximalMembers_subset ℱ
      have hℳ_disj : Set.PairwiseDisjoint (ℳ : Set (Finset P)) id :=
        (isLaminarFamily_tightItemSets I hlam M a).pairwiseDisjoint_maximalMembers
      have hsum_combine :
          d.alphaAll a * (I.itemQuota a : ℝ) +
            ∑ k : Fin (I.itemClasses a).length,
              d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ) =
          ∑ B ∈ ℳ, djkWeight K (y a).1 * ((S_a ∩ B).card : ℝ) := by
        simp only [d, telescopingLaminarDual, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := ℳ), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hBℳ => ?_
        have hspec := itemTightRep_spec (hℳ_sub hBℳ)
        cases hr : itemTightRep I M a B with
        | none =>
          rw [hr] at hspec
          have hzero : ∑ k : Fin (I.itemClasses a).length,
              (if (none : Option (Fin (I.itemClasses a).length)) = some k then
                (if (S_a ∩ B).card = 0 then (1 : ℝ) else djkWeight K (y a).1) else 0) *
                (((I.itemClasses a)[k]).quota : ℝ) = 0 := by simp
          rw [hzero, add_zero, ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hspec.2, hspec.1]
          split_ifs with h0
          · rw [h0]; simp
          · rfl
        | some k₀ =>
          rw [hr] at hspec
          rw [ite_eq_right_iff.mpr (by simp), zero_mul, zero_add]
          rw [Finset.sum_eq_single k₀]
          · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hspec.2]
            split_ifs with h0
            · rw [h0]; simp
            · rfl
          · intro k _ hkne
            rw [ite_eq_right_iff.mpr (by simp [Ne.symm hkne]), zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      rw [hsum_combine, ← Finset.mul_sum]
      congr 1
      have hbi : S_a ∩ ℳ.biUnion id = ℳ.biUnion (fun B => S_a ∩ B) := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨h1, B, hB, hpB⟩ => ⟨B, hB, h1, hpB⟩, fun ⟨B, hB, h1, hpB⟩ => ⟨h1, B, hB, hpB⟩⟩
      have hdisj' : Set.PairwiseDisjoint (ℳ : Set (Finset P)) (fun B => S_a ∩ B) :=
        fun B₁ hB₁ B₂ hB₂ hne =>
          (hℳ_disj hB₁ hB₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hbi, Finset.card_biUnion hdisj', Nat.cast_sum]
    rw [hedge_part, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ a : A, (djkWeight K (y a).1 *
            ((ManyToOneCMM.matchedPlatforms M a \
              (maximalMembers (tightItemSets I hlam M a)).biUnion id).card : ℝ) +
          (d.alphaAll a * (I.itemQuota a : ℝ) +
            ∑ k : Fin (I.itemClasses a).length,
              d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ)))
        = ∑ a : A, djkWeight K (y a).1 * ((ManyToOneCMM.matchedPlatforms M a).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hcls_part a, ← mul_add]
          congr 1
          have hnat := Finset.card_inter_add_card_sdiff (ManyToOneCMM.matchedPlatforms M a)
            ((maximalMembers (tightItemSets I hlam M a)).biUnion id)
          exact_mod_cast (add_comm _ _).trans hnat
      _ = ∑ e ∈ M, djkWeight K (y e.1).1 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := (Finset.univ : Finset A))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ManyToOneCMM.card_matchedPlatforms, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  have hplat_obj :
      (∑ p : P, d.betaAll p * (I.platformQuota p : ℝ)) +
      (∑ p : P, ∑ k : Fin (I.platformClasses p).length,
        d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ)) ≤
      ∑ e ∈ M, (1 - djkWeight K (y e.1).1) := by
    rw [← Finset.sum_add_distrib]
    have hper_p : ∀ p : P,
        d.betaAll p * (I.platformQuota p : ℝ) +
          ∑ k : Fin (I.platformClasses p).length,
            d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ) ≤
        ∑ a ∈ ManyToOneCMM.matchedItems M p, (1 - djkWeight K (y a).1) := by
      intro p
      set ℱ := tightPlatSets I hlam M p
      set S_p := ManyToOneCMM.matchedItems M p
      have hlamP := isLaminarFamily_tightPlatSets I hlam M p
      have hneP : ∀ C ∈ ℱ, C.Nonempty := fun C hC => (mem_tightPlatSets_iff.mp hC).1
      have hcombine :
          d.betaAll p * (I.platformQuota p : ℝ) +
            ∑ k : Fin (I.platformClasses p).length,
              d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ) =
          ∑ C ∈ ℱ, marginalBeta y S_p ℱ C * ((S_p ∩ C).card : ℝ) := by
        simp only [d, telescopingLaminarDual, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := ℱ), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C hCℱ => ?_
        have hspec := platTightRep_spec hCℱ
        cases hr : platTightRep I M p C with
        | none =>
          rw [hr] at hspec
          have hzero : ∑ k : Fin (I.platformClasses p).length,
              (if (none : Option (Fin (I.platformClasses p).length)) = some k then
                marginalBeta y S_p ℱ C else 0) * (((I.platformClasses p)[k]).quota : ℝ) = 0 := by
            simp
          rw [hzero, add_zero, ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hspec.2, hspec.1]
        | some k₀ =>
          rw [hr] at hspec
          rw [ite_eq_right_iff.mpr (by simp), zero_mul, zero_add]
          rw [Finset.sum_eq_single k₀]
          · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hspec.2]
          · intro k _ hkne
            rw [ite_eq_right_iff.mpr (by simp [Ne.symm hkne]), zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      rw [hcombine]
      exact sum_marginalBeta_mul_card_le y S_p hlamP hneP
    calc ∑ p : P, (d.betaAll p * (I.platformQuota p : ℝ) +
          ∑ k : Fin (I.platformClasses p).length,
            d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ))
        ≤ ∑ p : P, ∑ a ∈ ManyToOneCMM.matchedItems M p, (1 - djkWeight K (y a).1) :=
          Finset.sum_le_sum fun p _ => hper_p p
      _ = ∑ e ∈ M, (1 - djkWeight K (y e.1).1) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := (Finset.univ : Finset P))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Finset.sum_bij (fun a _ => (a, p)) ?_ ?_ ?_ ?_
          · intro a ha
            exact Finset.mem_filter.mpr ⟨ManyToOneCMM.mem_matchedItems.mp ha, rfl⟩
          · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
          · intro e he
            obtain ⟨heM, hep⟩ := Finset.mem_filter.mp he
            refine ⟨e.1, ManyToOneCMM.mem_matchedItems.mpr ?_, Prod.ext rfl hep.symm⟩
            rcases e with ⟨a', p'⟩; dsimp only at hep; subst hep; exact heM
          · intro _ _; rfl
  have hsum_total : (∑ e ∈ M, djkWeight K (y e.1).1) +
      (∑ e ∈ M, (1 - djkWeight K (y e.1).1)) = (M.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp
  rw [DualAssignment.obj_eq]
  linarith

/-- **Item-side coverage lower bound**: if `p` is covered by `(itemConstraints I hlam a)` in `M`,
then the item-side dual terms of `telescopingLaminarDual I hlam y M` at `(a, p)` sum to at least
`djkWeight K (y a)`. -/
theorem telescopingLaminarDual_alpha_ge_of_isCovered {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (y : A → Fin K) {M : Finset (A × P)} (hM : I.IsFeasible M)
    {a : A} {p : P} (hcov : (itemConstraints I hlam a).IsCovered
      (ManyToOneCMM.matchedPlatforms M a) p) :
    djkWeight K (y a).1 ≤
      (telescopingLaminarDual I hlam y M).alphaEdge a p +
      (telescopingLaminarDual I hlam y M).alphaAll a +
      ∑ k : Fin (I.itemClasses a).length,
        if p ∈ ((I.itemClasses a)[k]).members then
          (telescopingLaminarDual I hlam y M).alphaClass a k
        else 0 := by
  classical
  set d := telescopingLaminarDual I hlam y M
  have hd := DualAssignment.isNonneg_iff.mp (telescopingLaminarDual_isNonneg I hlam y M)
  set ℱ := tightItemSets I hlam M a
  set ℳ := maximalMembers ℱ
  set S_a := ManyToOneCMM.matchedPlatforms M a
  have hfrom_mem_ℳ : ∀ B ∈ ℳ, p ∈ B →
      djkWeight K (y a).1 ≤ d.alphaAll a +
        ∑ k : Fin (I.itemClasses a).length,
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0 := by
    intro B hBℳ hpB
    have hBℱ : B ∈ ℱ := maximalMembers_subset ℱ hBℳ
    have hspec := itemTightRep_spec hBℱ
    have hval_ge : djkWeight K (y a).1 ≤
        (if (S_a ∩ B).card = 0 then (1 : ℝ) else djkWeight K (y a).1) := by
      split_ifs
      · exact djkWeight_le_one K (y a).1
      · exact le_rfl
    cases hr : itemTightRep I M a B with
    | none =>
      have hterm :
          (if (S_a ∩ B).card = 0 then (1 : ℝ) else djkWeight K (y a).1) ≤ d.alphaAll a := by
        dsimp only [d, telescopingLaminarDual]
        let f : Finset P → ℝ := fun B' =>
          if itemTightRep I M a B' = none then
            (if (S_a ∩ B').card = 0 then (1 : ℝ) else djkWeight K (y a).1) else 0
        have h1 : f B ≤ ∑ B' ∈ ℳ, f B' :=
          Finset.single_le_sum (f := f) (fun B' _ => by
            dsimp only [f]
            split_ifs
            · norm_num
            · exact djkWeight_nonneg K (y a).1
            · exact le_rfl) hBℳ
        simpa [f, hr] using h1
      have hcls_nn : 0 ≤ ∑ k : Fin (I.itemClasses a).length,
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0 :=
        Finset.sum_nonneg fun k _ => by split_ifs; exacts [hd.2.2.1 a k, le_rfl]
      linarith
    | some k₀ =>
      rw [hr] at hspec
      have hpk₀ : p ∈ ((I.itemClasses a)[k₀]).members := hspec.1.symm ▸ hpB
      have hterm : (if (S_a ∩ B).card = 0 then (1 : ℝ) else djkWeight K (y a).1) ≤
          d.alphaClass a k₀ := by
        dsimp only [d, telescopingLaminarDual]
        let f : Finset P → ℝ := fun B' =>
          if itemTightRep I M a B' = some k₀ then
            (if (S_a ∩ B').card = 0 then (1 : ℝ) else djkWeight K (y a).1) else 0
        have h1 : f B ≤ ∑ B' ∈ ℳ, f B' :=
          Finset.single_le_sum (f := f) (fun B' _ => by
            dsimp only [f]
            split_ifs
            · norm_num
            · exact djkWeight_nonneg K (y a).1
            · exact le_rfl) hBℳ
        simpa [f, hr] using h1
      have hcls_ge : d.alphaClass a k₀ ≤ ∑ k : Fin (I.itemClasses a).length,
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0 := by
        have h1 := Finset.single_le_sum (f := fun k : Fin (I.itemClasses a).length =>
            if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0)
          (fun k _ => by split_ifs; exacts [hd.2.2.1 a k, le_rfl]) (Finset.mem_univ k₀)
        rwa [ite_eq_left_iff.mpr (fun h => absurd hpk₀ h)] at h1
      linarith [hd.2.1 a]
  rcases LaminarConstraints.isCovered_iff.mp hcov with hpS | hbl
  · by_cases hpU : p ∈ ℳ.biUnion id
    · obtain ⟨B, hBℳ, hpB⟩ := Finset.mem_biUnion.mp hpU
      have h1 := hfrom_mem_ℳ B hBℳ hpB
      linarith [hd.1 a p]
    · have hae : d.alphaEdge a p = djkWeight K (y a).1 := by
        dsimp only [d, telescopingLaminarDual]
        exact ite_eq_left_iff.mpr fun hn =>
          absurd ⟨ManyToOneCMM.mem_matchedPlatforms.mp hpS, hpU⟩ hn
      have hcls_nn : 0 ≤ ∑ k : Fin (I.itemClasses a).length,
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0 :=
        Finset.sum_nonneg fun k _ => by split_ifs; exacts [hd.2.2.1 a k, le_rfl]
      linarith [hd.2.1 a]
  · obtain ⟨c, hc, hpc, hq⟩ := LaminarConstraints.isBlocked_iff.mp hbl
    have hfeasa := ((isFeasible_iff_laminarConstraints I hlam).mp hM).2.2 a
    have hqeq : (S_a ∩ c.members).card = c.quota :=
      le_antisymm ((LaminarConstraints.isFeasible_iff.mp hfeasa) c hc) hq
    have hcℱ : c.members ∈ ℱ := mem_tightItemSets_iff.mpr ⟨⟨p, hpc⟩, c, hc, rfl, hqeq⟩
    obtain ⟨B, hBℳ, hcB⟩ := exists_mem_maximalMembers_superset hcℱ
    have h1 := hfrom_mem_ℳ B hBℳ (hcB hpc)
    linarith [hd.1 a p]

/-- **Platform-side saturation lower bound**: if `D ∈ tightPlatSets I hlam M p` contains `a`, then
the platform-side dual terms of `telescopingLaminarDual I hlam y M` at `(a, p)` sum to at least
`satHeight y (matchedItems M p) D`. -/
theorem telescopingLaminarDual_beta_ge_of_tight {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) (y : A → Fin K) (M : Finset (A × P))
    {p : P} {a : A} {D : Finset A} (hD : D ∈ tightPlatSets I hlam M p) (haD : a ∈ D) :
    satHeight y (ManyToOneCMM.matchedItems M p) D ≤
      (telescopingLaminarDual I hlam y M).betaAll p +
      ∑ k : Fin (I.platformClasses p).length,
        if a ∈ ((I.platformClasses p)[k]).members then
          (telescopingLaminarDual I hlam y M).betaClass p k
        else 0 := by
  classical
  set d := telescopingLaminarDual I hlam y M
  set ℱ := tightPlatSets I hlam M p
  set S_p := ManyToOneCMM.matchedItems M p
  have hlamP := isLaminarFamily_tightPlatSets I hlam M p
  have hneP : ∀ C ∈ ℱ, C.Nonempty := fun C hC => (mem_tightPlatSets_iff.mp hC).1
  rw [← sum_marginalBeta_supersets y S_p hlamP hneP hD]
  have hre : d.betaAll p +
      ∑ k : Fin (I.platformClasses p).length,
        (if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) =
      ∑ C ∈ ℱ,
        ((if platTightRep I M p C = none then marginalBeta y S_p ℱ C else 0) +
          ∑ k : Fin (I.platformClasses p).length,
            if a ∈ ((I.platformClasses p)[k]).members then
              (if platTightRep I M p C = some k then marginalBeta y S_p ℱ C else 0)
            else 0) := by
    have hswap : ∑ k : Fin (I.platformClasses p).length,
          (if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) =
        ∑ C ∈ ℱ, ∑ k : Fin (I.platformClasses p).length,
          if a ∈ ((I.platformClasses p)[k]).members then
            (if platTightRep I M p C = some k then marginalBeta y S_p ℱ C else 0)
          else 0 := by
      have hite : ∀ k : Fin (I.platformClasses p).length,
          (if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) =
          ∑ C ∈ ℱ, if a ∈ ((I.platformClasses p)[k]).members then
            (if platTightRep I M p C = some k then marginalBeta y S_p ℱ C else 0)
          else 0 := by
        intro k
        split_ifs
        · rfl
        · simp
      rw [Finset.sum_congr rfl fun k _ => hite k, Finset.sum_comm]
    rw [hswap]
    dsimp only [d, telescopingLaminarDual]
    rw [← Finset.sum_add_distrib]
  rw [hre]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun C => D ⊆ C) ℱ) ?_).trans'
    ?_
  · intro C hC _
    have hnn := marginalBeta_nonneg y S_p hlamP hneP hC
    refine add_nonneg (by split_ifs <;> linarith)
      (Finset.sum_nonneg fun k _ => by split_ifs <;> linarith)
  · refine Finset.sum_le_sum fun C hC => ?_
    obtain ⟨hCℱ, hDC⟩ := Finset.mem_filter.mp hC
    have haC : a ∈ C := hDC haD
    have hspec := platTightRep_spec hCℱ
    have hnn := marginalBeta_nonneg y S_p hlamP hneP hCℱ
    cases hr : platTightRep I M p C with
    | none =>
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hsum_nn : 0 ≤ ∑ k : Fin (I.platformClasses p).length,
          if a ∈ ((I.platformClasses p)[k]).members then
            (if (none : Option (Fin (I.platformClasses p).length)) = some k then
              marginalBeta y S_p ℱ C else 0)
          else 0 := by simp
      linarith
    | some k₀ =>
      rw [hr] at hspec
      have hak₀ : a ∈ ((I.platformClasses p)[k₀]).members := hspec.1.symm ▸ haC
      have hge : marginalBeta y S_p ℱ C ≤ ∑ k : Fin (I.platformClasses p).length,
          if a ∈ ((I.platformClasses p)[k]).members then
            (if (some k₀ : Option (Fin (I.platformClasses p).length)) = some k then
              marginalBeta y S_p ℱ C else 0)
          else 0 := by
        have h1 := Finset.single_le_sum (f := fun k : Fin (I.platformClasses p).length =>
            if a ∈ ((I.platformClasses p)[k]).members then
              (if (some k₀ : Option (Fin (I.platformClasses p).length)) = some k then
                marginalBeta y S_p ℱ C else 0)
            else 0)
          (fun k _ => by split_ifs <;> linarith) (Finset.mem_univ k₀)
        rwa [ite_eq_left_iff.mpr (fun h => absurd hak₀ h),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h1
      rw [ite_eq_right_iff.mpr (by simp), zero_add]
      exact hge

end TelescopingDual

end Papers.arxiv_2105_09522
