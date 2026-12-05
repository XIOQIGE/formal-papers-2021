module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Boros, Péter Tóth, "Interval chains
   and completeness in ultrapowers of ordered sets", arXiv:2109.09457 (v1),
   https://arxiv.org/abs/2109.09457. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Completeness, Cantor's Property, Open Completeness, and Density in Ordered Sets

This module formalizes Section 2 of Zoltán Boros and Péter Tóth, *"Interval chains and
completeness in ultrapowers of ordered sets"* (`arXiv:2109.09457v1`). It introduces order
completeness, Cantor's nested-closed-interval property, open completeness, and everywhere density
on linearly ordered sets, together with duality, order-isomorphism invariance, and concrete
benchmarks on `ℝ`, `ℚ`, and `ℤ`.

## Main declarations

* `Papers.arxiv_2109_09457.IsOrderComplete`: every nonempty upper-bounded subset has a least
  upper bound, together with its dual greatest-lower-bound characterization
  `isOrderComplete_iff_forall_isGLB`, equivalence with `ConditionallyCompleteLinearOrder` on
  nonempty linear orders (`nonempty_conditionallyCompleteLinearOrder_iff`), and finite completeness
  (`isOrderComplete_of_finite`).
* `Papers.arxiv_2109_09457.HasCantorProperty`: every nested chain of nonempty closed intervals
  `[a_n, b_n]` has nonempty intersection, implied by both `IsOrderComplete` and `IsOpenComplete`.
* `Papers.arxiv_2109_09457.IsOpenComplete`: every nested chain of open intervals `]a_n, b_n[`
  with `a_k ≤ a_{k+1} < b_{k+1} ≤ b_k` has nonempty intersection.
* `Papers.arxiv_2109_09457.denselyOrdered_iff_everywhereDense`: equivalence between Mathlib's
  canonical `DenselyOrdered` class and the paper's everywhere-dense condition.

## Source correspondence

* `main.tex` (`arXiv:2109.09457v1`):
  - Section 2, Definition 1 (`main.tex:276-280`): `IsOrderComplete`.
  - Section 2, infimum characterization (`main.tex:282-288`): `isOrderComplete_iff_forall_isGLB`.
  - Section 2, Definition 2 (``, `main.tex:306-318`): `HasCantorProperty`.
  - Section 2, Definition 3 (``, `main.tex:320-331`): `IsOpenComplete`.
  - Section 2, Definition 4 (``, `main.tex:335-339`):
    `denselyOrdered_iff_everywhereDense`.
  - Section 3.4, finite completeness step (`main.tex:918`): `isOrderComplete_of_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09457

section Definitions

/-- An ordered set `(X, ≤)` is *complete* if every nonempty subset of `X` that is bounded from
above has a least upper bound. -/
def IsOrderComplete (X : Type*) [LinearOrder X] : Prop :=
  ∀ S : Set X, S.Nonempty → BddAbove S → ∃ s : X, IsLUB S s

/-- Definitional unfolding of `IsOrderComplete`. -/
theorem isOrderComplete_def (X : Type*) [LinearOrder X] :
    IsOrderComplete X ↔ ∀ S : Set X, S.Nonempty → BddAbove S → ∃ s : X, IsLUB S s :=
  Iff.rfl

/-- An ordered set `X` satisfies *Cantor's property* if `⋂ n : ℕ, [a n, b n]` is nonempty for any
sequences `a, b : ℕ → X` satisfying `a k ≤ a (k + 1) ≤ b (k + 1) ≤ b k` for every `k : ℕ`. -/
def HasCantorProperty (X : Type*) [LinearOrder X] : Prop :=
  ∀ a b : ℕ → X, (∀ k : ℕ, a k ≤ a (k + 1) ∧ a (k + 1) ≤ b (k + 1) ∧ b (k + 1) ≤ b k) →
    (⋂ n : ℕ, Set.Icc (a n) (b n)).Nonempty

/-- Definitional unfolding of `HasCantorProperty`. -/
theorem hasCantorProperty_def (X : Type*) [LinearOrder X] :
    HasCantorProperty X ↔
      ∀ a b : ℕ → X, (∀ k : ℕ, a k ≤ a (k + 1) ∧ a (k + 1) ≤ b (k + 1) ∧ b (k + 1) ≤ b k) →
        (⋂ n : ℕ, Set.Icc (a n) (b n)).Nonempty :=
  Iff.rfl

/-- An ordered set `X` is *open complete* if `⋂ n : ℕ, ]a n, b n[` is nonempty for any sequences
`a, b : ℕ → X` satisfying `a k ≤ a (k + 1) < b (k + 1) ≤ b k` for every `k : ℕ`. -/
def IsOpenComplete (X : Type*) [LinearOrder X] : Prop :=
  ∀ a b : ℕ → X, (∀ k : ℕ, a k ≤ a (k + 1) ∧ a (k + 1) < b (k + 1) ∧ b (k + 1) ≤ b k) →
    (⋂ n : ℕ, Set.Ioo (a n) (b n)).Nonempty

/-- Definitional unfolding of `IsOpenComplete`. -/
theorem isOpenComplete_def (X : Type*) [LinearOrder X] :
    IsOpenComplete X ↔
      ∀ a b : ℕ → X, (∀ k : ℕ, a k ≤ a (k + 1) ∧ a (k + 1) < b (k + 1) ∧ b (k + 1) ≤ b k) →
        (⋂ n : ℕ, Set.Ioo (a n) (b n)).Nonempty :=
  Iff.rfl

/-- Mathlib's canonical `DenselyOrdered` class coincides with the everywhere-dense property:
between any `a < b` there exists `c` with `a < c < b`. -/
theorem denselyOrdered_iff_everywhereDense (X : Type*) [LinearOrder X] :
    DenselyOrdered X ↔ ∀ a b : X, a < b → ∃ c : X, a < c ∧ c < b :=
  ⟨fun h a b hab ↦ h.dense a b hab, fun h ↦ ⟨fun a b hab ↦ h a b hab⟩⟩

end Definitions

section CompletenessAndRelations

/-- Dual characterization of order completeness: a linear order is complete if and only if every
nonempty subset bounded from below has a greatest lower bound. -/
theorem isOrderComplete_iff_forall_isGLB (X : Type*) [LinearOrder X] :
    IsOrderComplete X ↔ ∀ S : Set X, S.Nonempty → BddBelow S → ∃ i : X, IsGLB S i := by
  constructor
  · intro hcomp S hne hbdd
    have hL : (lowerBounds S).Nonempty := hbdd
    have hLub : BddAbove (lowerBounds S) := by
      rcases hne with ⟨x, hx⟩
      exact ⟨x, fun y hy ↦ hy hx⟩
    rcases hcomp (lowerBounds S) hL hLub with ⟨i, hi⟩
    refine ⟨i, ⟨fun x hx ↦ hi.2 fun y hy ↦ hy hx, hi.1⟩⟩
  · intro hglb S hne hbdd
    have hU : (upperBounds S).Nonempty := hbdd
    have hUlb : BddBelow (upperBounds S) := by
      rcases hne with ⟨x, hx⟩
      exact ⟨x, fun y hy ↦ hy hx⟩
    rcases hglb (upperBounds S) hU hUlb with ⟨s, hs⟩
    refine ⟨s, ⟨fun x hx ↦ hs.2 fun y hy ↦ hy hx, hs.1⟩⟩

/-- Order completeness holds on the order dual if and only if it holds on `X`. -/
theorem isOrderComplete_orderDual_iff (X : Type*) [LinearOrder X] :
    IsOrderComplete Xᵒᵈ ↔ IsOrderComplete X := by
  rw [isOrderComplete_iff_forall_isGLB]
  constructor
  · intro h S hne hbdd
    rcases h (OrderDual.ofDual ⁻¹' S) hne hbdd with ⟨i, hi⟩
    exact ⟨OrderDual.ofDual i, hi⟩
  · intro h S hne hbdd
    rcases h (OrderDual.toDual ⁻¹' S) hne hbdd with ⟨s, hs⟩
    exact ⟨OrderDual.toDual s, hs⟩

/-- Any `ConditionallyCompleteLinearOrder` satisfies `IsOrderComplete`. -/
theorem isOrderComplete_of_conditionallyCompleteLinearOrder (X : Type*)
    [ConditionallyCompleteLinearOrder X] : IsOrderComplete X :=
  fun _ hne hbdd ↦ ⟨sSup _, isLUB_csSup hne hbdd⟩

/-- A nonempty linear order is complete in the sense of `IsOrderComplete` if and only if it admits a
compatible `ConditionallyCompleteLinearOrder` structure. -/
theorem nonempty_conditionallyCompleteLinearOrder_iff (X : Type*) [inst : LinearOrder X]
    [Nonempty X] :
    (∃ c : ConditionallyCompleteLinearOrder X, c.toLinearOrder = inst) ↔ IsOrderComplete X := by
  refine ⟨?_, fun hcomp ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    exact isOrderComplete_of_conditionallyCompleteLinearOrder X
  · classical
    let supFn : Set X → X := fun S ↦
      if h : S.Nonempty ∧ BddAbove S then Classical.choose (hcomp S h.1 h.2)
      else Classical.arbitrary X
    have hsup_spec : ∀ {S : Set X}, S.Nonempty → BddAbove S → IsLUB S (supFn S) := by
      intro S hne hbdd
      have h : S.Nonempty ∧ BddAbove S := ⟨hne, hbdd⟩
      simp only [supFn, h, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hcomp S hne hbdd)
    have hglb := (isOrderComplete_iff_forall_isGLB X).mp hcomp
    let infFn : Set X → X := fun S ↦
      if h : S.Nonempty ∧ BddBelow S then Classical.choose (hglb S h.1 h.2)
      else Classical.arbitrary X
    have hinf_spec : ∀ {S : Set X}, S.Nonempty → BddBelow S → IsGLB S (infFn S) := by
      intro S hne hbdd
      have h : S.Nonempty ∧ BddBelow S := ⟨hne, hbdd⟩
      simp only [infFn, h, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hglb S hne hbdd)
    exact ⟨{
      inst, inst.toLattice with
      sSup := supFn
      sInf := infFn
      isLUB_csSup := fun _ hne hbdd ↦ hsup_spec hne hbdd
      isGLB_csInf := fun _ hne hbdd ↦ hinf_spec hne hbdd
      csSup_of_not_bddAbove := fun _ h ↦ by simp [supFn, h]
      csInf_of_not_bddBelow := fun _ h ↦ by simp [infFn, h]
      compare_eq_compareOfLessAndEq := inst.compare_eq_compareOfLessAndEq
    }, rfl⟩

/-- Every finite linear order is complete. -/
theorem isOrderComplete_of_finite (X : Type*) [LinearOrder X] [Finite X] :
    IsOrderComplete X := by
  intro S hne _
  cases nonempty_fintype X
  classical
  let sFin : Finset X := S.toFinset
  have hsFin : sFin.Nonempty := Set.toFinset_nonempty.mpr hne
  refine ⟨sFin.max' hsFin, ?_, ?_⟩
  · intro x hx
    exact Finset.le_max' sFin x (Set.mem_toFinset.mpr hx)
  · intro y hy
    exact (Finset.max'_le_iff sFin hsFin).mpr fun x hx ↦ hy (Set.mem_toFinset.mp hx)

/-- Order completeness implies Cantor's property. -/
theorem isOrderComplete_imp_hasCantorProperty {X : Type*} [LinearOrder X]
    (hcomp : IsOrderComplete X) : HasCantorProperty X := by
  intro a b hchain
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ (hchain k).1
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ (hchain k).2.2
  have hab_self : ∀ k : ℕ, a k ≤ b k := fun k ↦
    (hchain k).1.trans ((hchain k).2.1.trans (hchain k).2.2)
  have hab : ∀ m n : ℕ, a m ≤ b n := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact (ha_mono hmn).trans (hab_self n)
    · exact (hab_self m).trans (hb_anti hnm)
  rcases hcomp (Set.range a) (Set.range_nonempty a) ⟨b 0, by
    rintro _ ⟨m, rfl⟩; exact hab m 0⟩ with ⟨c, hc⟩
  refine ⟨c, Set.mem_iInter.mpr fun n ↦ ⟨?_, ?_⟩⟩
  · exact hc.1 ⟨n, rfl⟩
  · exact hc.2 (by rintro _ ⟨m, rfl⟩; exact hab m n)

/-- Open completeness implies Cantor's property. -/
theorem isOpenComplete_imp_hasCantorProperty {X : Type*} [LinearOrder X]
    (hopen : IsOpenComplete X) : HasCantorProperty X := by
  intro a b hchain
  have hab_self : ∀ k : ℕ, a k ≤ b k := fun k ↦
    (hchain k).1.trans ((hchain k).2.1.trans (hchain k).2.2)
  by_cases hstrict : ∀ k : ℕ, a (k + 1) < b (k + 1)
  · rcases hopen a b (fun k ↦ ⟨(hchain k).1, hstrict k, (hchain k).2.2⟩) with ⟨c, hc⟩
    refine ⟨c, Set.mem_iInter.mpr fun n ↦ ?_⟩
    exact Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hc n)
  · push Not at hstrict
    rcases hstrict with ⟨k₀, hk₀⟩
    have heq : a (k₀ + 1) = b (k₀ + 1) := le_antisymm (hchain k₀).2.1 hk₀
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ (hchain k).1
    have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ (hchain k).2.2
    refine ⟨a (k₀ + 1), Set.mem_iInter.mpr fun n ↦ ⟨?_, ?_⟩⟩
    · rcases le_total n (k₀ + 1) with hn | hn
      · exact ha_mono hn
      · calc a n ≤ b n := hab_self n
          _ ≤ b (k₀ + 1) := hb_anti hn
          _ = a (k₀ + 1) := heq.symm
    · rcases le_total (k₀ + 1) n with hn | hn
      · calc a (k₀ + 1) ≤ a n := ha_mono hn
          _ ≤ b n := hab_self n
      · exact heq.trans_le (hb_anti hn)

/-- Order isomorphisms preserve `IsOrderComplete`. -/
theorem OrderIso.isOrderComplete_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    IsOrderComplete X ↔ IsOrderComplete Y := by
  constructor
  · intro hX S hne hbdd
    have hne' : (e.symm '' S).Nonempty := hne.image e.symm
    have hbdd' : BddAbove (e.symm '' S) := by
      rcases hbdd with ⟨u, hu⟩
      exact ⟨e.symm u, by rintro _ ⟨y, hy, rfl⟩; exact e.symm.monotone (hu hy)⟩
    rcases hX (e.symm '' S) hne' hbdd' with ⟨s, hs⟩
    refine ⟨e s, ⟨?_, ?_⟩⟩
    · intro y hy
      have : e.symm y ≤ s := hs.1 ⟨y, hy, rfl⟩
      simpa using e.monotone this
    · intro u hu
      have : s ≤ e.symm u := hs.2 (by rintro _ ⟨y, hy, rfl⟩; exact e.symm.monotone (hu hy))
      simpa using e.monotone this
  · intro hY S hne hbdd
    have hne' : (e '' S).Nonempty := hne.image e
    have hbdd' : BddAbove (e '' S) := by
      rcases hbdd with ⟨u, hu⟩
      exact ⟨e u, by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hu hx)⟩
    rcases hY (e '' S) hne' hbdd' with ⟨s, hs⟩
    refine ⟨e.symm s, ⟨?_, ?_⟩⟩
    · intro x hx
      have : e x ≤ s := hs.1 ⟨x, hx, rfl⟩
      simpa using e.symm.monotone this
    · intro u hu
      have : s ≤ e u := hs.2 (by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hu hx))
      simpa using e.symm.monotone this

/-- Order isomorphisms preserve `HasCantorProperty`. -/
theorem OrderIso.hasCantorProperty_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    HasCantorProperty X ↔ HasCantorProperty Y := by
  constructor
  · intro hX a b hchain
    rcases hX (fun n ↦ e.symm (a n)) (fun n ↦ e.symm (b n)) (fun k ↦
      ⟨e.symm.monotone (hchain k).1, e.symm.monotone (hchain k).2.1,
        e.symm.monotone (hchain k).2.2⟩) with ⟨c, hc⟩
    refine ⟨e c, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hn := Set.mem_iInter.mp hc n
    exact ⟨by simpa using e.monotone hn.1, by simpa using e.monotone hn.2⟩
  · intro hY a b hchain
    rcases hY (fun n ↦ e (a n)) (fun n ↦ e (b n)) (fun k ↦
      ⟨e.monotone (hchain k).1, e.monotone (hchain k).2.1,
        e.monotone (hchain k).2.2⟩) with ⟨c, hc⟩
    refine ⟨e.symm c, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hn := Set.mem_iInter.mp hc n
    exact ⟨by simpa using e.symm.monotone hn.1, by simpa using e.symm.monotone hn.2⟩

/-- Order isomorphisms preserve `IsOpenComplete`. -/
theorem OrderIso.isOpenComplete_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    IsOpenComplete X ↔ IsOpenComplete Y := by
  constructor
  · intro hX a b hchain
    rcases hX (fun n ↦ e.symm (a n)) (fun n ↦ e.symm (b n)) (fun k ↦
      ⟨e.symm.monotone (hchain k).1, e.symm.strictMono (hchain k).2.1,
        e.symm.monotone (hchain k).2.2⟩) with ⟨c, hc⟩
    refine ⟨e c, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hn := Set.mem_iInter.mp hc n
    exact ⟨by simpa using e.strictMono hn.1, by simpa using e.strictMono hn.2⟩
  · intro hY a b hchain
    rcases hY (fun n ↦ e (a n)) (fun n ↦ e (b n)) (fun k ↦
      ⟨e.monotone (hchain k).1, e.strictMono (hchain k).2.1,
        e.monotone (hchain k).2.2⟩) with ⟨c, hc⟩
    refine ⟨e.symm c, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hn := Set.mem_iInter.mp hc n
    exact ⟨by simpa using e.symm.strictMono hn.1, by simpa using e.symm.strictMono hn.2⟩

end CompletenessAndRelations

section Benchmarks

/-- `ℝ` satisfies Cantor's property as a consequence of completeness. -/
theorem hasCantorProperty_real : HasCantorProperty ℝ :=
  isOrderComplete_imp_hasCantorProperty (isOrderComplete_of_conditionallyCompleteLinearOrder ℝ)

/-- `ℤ` is not open complete (witnessed by the constant empty open interval `]0, 1[`). -/
theorem not_isOpenComplete_int : ¬ IsOpenComplete ℤ := by
  intro hopen
  rcases hopen (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, zero_lt_one, le_rfl⟩) with ⟨c, hc⟩
  have hc0 : (0 : ℤ) < c ∧ c < 1 := Set.mem_iInter.mp hc 0
  omega

/-- `ℚ` is not order complete (`{q : ℚ | q ^ 2 < 2}` has no rational least upper bound). -/
theorem not_isOrderComplete_rat : ¬ IsOrderComplete ℚ := by
  intro hcomp
  let S : Set ℚ := {q : ℚ | q ^ 2 < 2}
  have hne : S.Nonempty := ⟨0, by norm_num [S]⟩
  have hbdd : BddAbove S := by
    refine ⟨2, fun q hq ↦ ?_⟩
    change q ^ 2 < 2 at hq
    nlinarith
  rcases hcomp S hne hbdd with ⟨s, hs⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hs.1 (by norm_num [S]))
  have hne_sq : s ^ 2 ≠ 2 := by
    intro heq
    have hrat : (s : ℝ) ^ 2 = (2 : ℝ) := by exact_mod_cast heq
    have hsqrt : |(s : ℝ)| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, hrat]
    rw [abs_of_pos (Rat.cast_pos.mpr hs_pos)] at hsqrt
    exact irrational_sqrt_two ⟨s, hsqrt⟩
  rcases lt_or_gt_of_ne hne_sq with hlt | hgt
  · let δ : ℚ := min 1 ((2 - s ^ 2) / (2 * s + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (2 - s ^ 2) / (2 * s + 2) := min_le_right _ _
    have hmul : 2 * s * δ + 2 * δ ≤ 2 - s ^ 2 := by
      have h1 := (le_div_iff₀ (by linarith)).mp hδ_le2
      linarith [show δ * (2 * s + 2) = 2 * s * δ + 2 * δ by ring]
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    have hmem : s + δ ∈ S := by
      change (s + δ) ^ 2 < 2
      calc (s + δ) ^ 2 = s ^ 2 + (2 * s * δ + δ ^ 2) := by ring
        _ ≤ s ^ 2 + (2 * s * δ + δ) := by gcongr
        _ < s ^ 2 + (2 - s ^ 2) := by linarith
        _ = 2 := by ring
    linarith [hs.1 hmem]
  · let δ : ℚ := (s ^ 2 - 2) / (2 * s)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    have hmul : δ * (2 * s) = s ^ 2 - 2 := div_mul_cancel₀ _ (by linarith)
    have hs_sub_nonneg : 0 ≤ s - δ := by nlinarith
    have hub : s - δ ∈ upperBounds S := by
      intro q hq
      change q ^ 2 < 2 at hq
      by_contra hlt_q
      push Not at hlt_q
      have hsq : (s - δ) ^ 2 ≤ q ^ 2 := by nlinarith
      nlinarith
    linarith [hs.2 hub]

end Benchmarks

end Papers.arxiv_2109_09457
