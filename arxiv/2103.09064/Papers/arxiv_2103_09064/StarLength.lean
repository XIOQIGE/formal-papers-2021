module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Connecting two types of
   representations of a permutation of Fq", arXiv:2103.09064, https://arxiv.org/abs/2103.09064,
   DOI: https://doi.org/10.1016/j.disc.2019.111793. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09064.Defs

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Connecting Two Types of Representations of a Permutation of `𝔽_q`: Star-Transposition Length

This file establishes the exact minimum number of star transpositions `(b_i, ∞)` required to write
an arbitrary permutation `σ` of `OnePoint X` (`X` finite), used in the Section 4 proofs of
Theorems `` and `` in Zhiguo Ding, *Connecting two types of
representations of a permutation of `𝔽_q`* (`arXiv:2103.09064`,
DOI `10.1016/j.disc.2019.111793`).

## Main declarations

- `movedFiniteCount`: number `s` of finite points in `X` moved by a permutation `σ` of `OnePoint X`.
- `nontrivialOrbitCount`: number `t` of nontrivial orbits (cycles of length `≥ 2`) of `σ`,
  characterized against `MulAction.orbit (Subgroup.zpowers σ)` in
  `nontrivialOrbitCount_eq_ncard_nontrivial_orbits`.
- `starLength`: `s + t` if `σ ∞ = ∞`, and `s + t - 1` if `σ ∞ ≠ ∞`.
- `exists_combWord_eq_of_perm`: every `σ : Equiv.Perm (OnePoint X)` equals `combWord b` for some
  `b : Fin (starLength σ) → X` (constructed via disjoint cycle decomposition as in `main.tex:454`).
- `starLength_combWord_le`, `starLength_le_of_combWord_eq`, `movedFiniteCount_combWord_le`:
  any product of `r` star transpositions has `starLength ≤ r` and `movedFiniteCount ≤ r`.

## Source correspondence

- Star-transposition length and cycle decomposition (`main.tex:438-465`): `movedFiniteCount`,
  `nontrivialOrbitCount`, `starLength`, `exists_combWord_eq_of_perm`, `starLength_combWord_le`,
  `starLength_le_of_combWord_eq`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09064

open OnePoint

section StarLists

/-- Product of `swapInfty` over a list of finite points. -/
private noncomputable def combList {X : Type*} : List X → Equiv.Perm (OnePoint X)
  | [] => 1
  | a :: l => swapInfty a * combList l

private theorem combList_append {X : Type*} (l₁ l₂ : List X) :
    combList (l₁ ++ l₂) = combList l₁ * combList l₂ := by
  induction l₁ with
  | nil => simp [combList]
  | cons a l ih => simp [combList, ih, mul_assoc]

private theorem exists_combWord_of_combList {X : Type*} (l : List X) :
    ∃ b : Fin l.length → X, combWord b = combList l := by
  induction l with
  | nil =>
    exact ⟨Fin.elim0, by rw [combWord_zero]; rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨Fin.cons (α := fun _ ↦ X) a b, ?_⟩
    rw [combWord_succ, Fin.cons_zero]
    have htail : (fun i : Fin l.length ↦ Fin.cons (α := fun _ ↦ X) a b i.succ) = b := by
      ext i
      exact Fin.cons_succ (α := fun _ ↦ X) a b i
    rw [htail, hb]
    rfl

/-- Helper: reindexing `combWord` along an equality of lengths leaves the permutation unchanged. -/
private theorem combWord_cast {X : Type*} {m n : ℕ} (h : m = n) (b : Fin m → X) :
    combWord (fun i : Fin n ↦ b (Fin.cast h.symm i)) = combWord b := by
  subst h
  rfl

/-- Representing a list-formed cycle `(x_0, x_1, ..., x_{m-1})` of distinct finite points as a
product of `m + 1` star transpositions:
`formPerm (l.map some) = (x_0, ∞) * (x_{m-1}, ∞) * ⋯ * (x_1, ∞) * (x_0, ∞)`
(matching `main.tex:454`). -/
private theorem combList_finite_cycle {X : Type*} [DecidableEq (OnePoint X)] (a : X) (l : List X)
    (hnd : (a :: l).Nodup) :
    combList (a :: (a :: l).reverse) = ((a :: l).map ((↑) : X → OnePoint X)).formPerm := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [combList]
  | append_singleton l y ih =>
    have hnd_l : (a :: l).Nodup := by
      rw [← List.cons_append] at hnd
      exact hnd.sublist (List.sublist_append_left _ _)
    have hy_not_mem : y ∉ a :: l := by
      rw [← List.cons_append, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 y hmem y (List.mem_singleton_self y) rfl
    have hya : y ≠ a := fun h ↦ hy_not_mem (h ▸ List.mem_cons_self)
    have hrev : a :: (a :: (l ++ [y])).reverse = a :: y :: (a :: l).reverse := by
      rw [← List.cons_append, List.reverse_append]
      rfl
    have hswap_ay : swapInfty a * swapInfty y * swapInfty a =
        Equiv.swap (a : OnePoint X) (y : OnePoint X) := by
      ext z
      cases z with
      | infty =>
        simp [swapInfty_apply_coe_of_ne hya.symm, Equiv.swap_apply_of_ne_of_ne]
      | coe x =>
        by_cases hxa : x = a
        · subst hxa
          simp [swapInfty_apply_coe_of_ne hya]
        · by_cases hxy : x = y
          · subst hxy
            simp [swapInfty_apply_coe_of_ne hya]
          · simp [swapInfty_apply_coe_of_ne hxa, swapInfty_apply_coe_of_ne hxy,
              Equiv.swap_apply_of_ne_of_ne (OnePoint.coe_injective.ne hxa)
                (OnePoint.coe_injective.ne hxy)]
    have hcomb_eq :
        combList (a :: (a :: (l ++ [y])).reverse) =
          Equiv.swap (a : OnePoint X) (y : OnePoint X) *
            ((a :: l).map ((↑) : X → OnePoint X)).formPerm := by
      rw [hrev, ← ih hnd_l]
      simp only [combList]
      calc
        swapInfty a * (swapInfty y * combList (a :: l).reverse)
          = (swapInfty a * swapInfty y) * (1 * combList (a :: l).reverse) := by group
        _ = (swapInfty a * swapInfty y) *
              ((swapInfty a * swapInfty a) * combList (a :: l).reverse) := by
              rw [swapInfty_mul_self]
        _ = (swapInfty a * swapInfty y * swapInfty a) *
              (swapInfty a * combList (a :: l).reverse) := by group
        _ = Equiv.swap (a : OnePoint X) (y : OnePoint X) *
              (swapInfty a * combList (a :: l).reverse) := by rw [hswap_ay]
    rw [hcomb_eq]
    have hmap_append :
        ((a :: (l ++ [y])).map ((↑) : X → OnePoint X)) =
          ((a :: l).map ((↑) : X → OnePoint X)) ++ [(y : OnePoint X)] := by
      simp
    rw [hmap_append]
    set xs : List (OnePoint X) := (a :: l).map ((↑) : X → OnePoint X)
    have hxs_nodup : xs.Nodup := hnd_l.map OnePoint.coe_injective
    have hy_not_xs : (y : OnePoint X) ∉ xs := by
      simp only [xs, List.mem_map, OnePoint.coe_eq_coe, exists_eq_right]
      exact hy_not_mem
    have hxs_y_nodup : (xs ++ [(y : OnePoint X)]).Nodup :=
      List.nodup_append.mpr ⟨hxs_nodup, List.nodup_singleton _, fun u hu v hv huv ↦ by
        rw [List.mem_singleton.mp hv] at huv
        exact hy_not_xs (huv ▸ hu)⟩
    have hxs_ne_nil : xs ≠ [] := by simp [xs]
    have hxs_head : xs[0]'(List.length_pos_of_ne_nil hxs_ne_nil) = (a : OnePoint X) := rfl
    ext z
    by_cases hzy : z = (y : OnePoint X)
    · subst hzy
      rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hy_not_xs, Equiv.swap_apply_right]
      have hlast : (xs ++ [(y : OnePoint X)]).formPerm (y : OnePoint X) = (a : OnePoint X) := by
        have hcons : xs ++ [(y : OnePoint X)] =
            (a : OnePoint X) :: (l.map ((↑) : X → OnePoint X) ++ [(y : OnePoint X)]) := by
          simp [xs]
        rw [hcons, List.formPerm_cons_concat_apply_last]
      exact hlast.symm
    · by_cases hz_mem : z ∈ xs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
        have hi_app : i < (xs ++ [(y : OnePoint X)]).length := by simp; omega
        have hget_app : (xs ++ [(y : OnePoint X)])[i]'hi_app = xs[i] :=
          List.getElem_append_left hi
        by_cases hilast : i + 1 < xs.length
        · have hne_a : xs[i + 1]'hilast ≠ (a : OnePoint X) := by
            rw [← hxs_head]
            intro hEq
            have := (List.Nodup.getElem_inj_iff hxs_nodup).mp hEq
            omega
          have hne_y : xs[i + 1]'hilast ≠ (y : OnePoint X) := by
            intro hEq
            exact hy_not_xs (hEq ▸ List.getElem_mem _)
          have hi1_app : i + 1 < (xs ++ [(y : OnePoint X)]).length := by simp; omega
          rw [Equiv.Perm.mul_apply, List.formPerm_apply_lt_getElem xs hxs_nodup i hilast,
            Equiv.swap_apply_of_ne_of_ne hne_a hne_y, ← hget_app,
            List.formPerm_apply_lt_getElem _ hxs_y_nodup i hi1_app,
            List.getElem_append_left hilast]
        · have hi_eq : i + 1 = xs.length := by omega
          have hi1_app : i + 1 < (xs ++ [(y : OnePoint X)]).length := by simp; omega
          have hlast_xs : xs.formPerm xs[i] = (a : OnePoint X) := by
            have hgetLast : xs[i] = xs.getLast hxs_ne_nil := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hgetLast]
            simp [xs]
          rw [Equiv.Perm.mul_apply, hlast_xs, Equiv.swap_apply_left, ← hget_app,
            List.formPerm_apply_lt_getElem _ hxs_y_nodup i hi1_app]
          have hget_y : (xs ++ [(y : OnePoint X)])[i + 1]'hi1_app = (y : OnePoint X) := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq]
          exact hget_y.symm
      · have hz_not_app : z ∉ xs ++ [(y : OnePoint X)] := by
          simp [hz_mem, hzy]
        have hza : z ≠ (a : OnePoint X) := fun h ↦ hz_mem (by simp [xs, h])
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hz_mem,
          List.formPerm_apply_of_notMem hz_not_app, Equiv.swap_apply_of_ne_of_ne hza hzy]

/-- Representing a cycle containing `∞`: `(∞, x_0, x_1, ..., x_{m-1})` (`m ≥ 1` distinct finite
points) equals `(x_{m-1}, ∞) * ⋯ * (x_1, ∞) * (x_0, ∞)` (`m` star transpositions). -/
private theorem combList_infty_cycle {X : Type*} [DecidableEq (OnePoint X)] (l : List X)
    (hnd : l.Nodup) :
    combList l.reverse = ((∞ : OnePoint X) :: l.map ((↑) : X → OnePoint X)).formPerm := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [combList]
  | append_singleton l y ih =>
    have hnd_l : l.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hy_not_mem : y ∉ l := by
      rw [List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 y hmem y (List.mem_singleton_self y) rfl
    rw [List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      combList]
    rw [ih hnd_l, swapInfty_eq_swap]
    have hmap : ((∞ : OnePoint X) :: (l ++ [y]).map ((↑) : X → OnePoint X)) =
        ((∞ : OnePoint X) :: l.map ((↑) : X → OnePoint X)) ++ [(y : OnePoint X)] := by
      simp
    rw [hmap]
    set xs : List (OnePoint X) := (∞ : OnePoint X) :: l.map ((↑) : X → OnePoint X)
    have hxs_nodup : xs.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hnd_l.map OnePoint.coe_injective⟩
      simp
    have hy_not_xs : (y : OnePoint X) ∉ xs := by
      simp [xs, hy_not_mem]
    have hxs_y_nodup : (xs ++ [(y : OnePoint X)]).Nodup :=
      List.nodup_append.mpr ⟨hxs_nodup, List.nodup_singleton _, fun u hu v hv huv ↦ by
        rw [List.mem_singleton.mp hv] at huv
        exact hy_not_xs (huv ▸ hu)⟩
    have hxs_ne_nil : xs ≠ [] := by simp [xs]
    have hxs_head : xs[0]'(List.length_pos_of_ne_nil hxs_ne_nil) = (∞ : OnePoint X) := rfl
    ext z
    by_cases hzy : z = (y : OnePoint X)
    · subst hzy
      rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hy_not_xs, Equiv.swap_apply_left]
      have hlast : (xs ++ [(y : OnePoint X)]).formPerm (y : OnePoint X) = ∞ := by
        have hcons : xs ++ [(y : OnePoint X)] =
            (∞ : OnePoint X) :: (l.map ((↑) : X → OnePoint X) ++ [(y : OnePoint X)]) := by
          simp [xs]
        rw [hcons, List.formPerm_cons_concat_apply_last]
      exact hlast.symm
    · by_cases hz_mem : z ∈ xs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
        have hi_app : i < (xs ++ [(y : OnePoint X)]).length := by simp; omega
        have hget_app : (xs ++ [(y : OnePoint X)])[i]'hi_app = xs[i] :=
          List.getElem_append_left hi
        by_cases hilast : i + 1 < xs.length
        · have hne_inf : xs[i + 1]'hilast ≠ (∞ : OnePoint X) := by
            rw [← hxs_head]
            intro hEq
            have := (List.Nodup.getElem_inj_iff hxs_nodup).mp hEq
            omega
          have hne_y : xs[i + 1]'hilast ≠ (y : OnePoint X) := by
            intro hEq
            exact hy_not_xs (hEq ▸ List.getElem_mem _)
          have hi1_app : i + 1 < (xs ++ [(y : OnePoint X)]).length := by simp; omega
          rw [Equiv.Perm.mul_apply, List.formPerm_apply_lt_getElem xs hxs_nodup i hilast,
            Equiv.swap_apply_of_ne_of_ne hne_y hne_inf, ← hget_app,
            List.formPerm_apply_lt_getElem _ hxs_y_nodup i hi1_app,
            List.getElem_append_left hilast]
        · have hi_eq : i + 1 = xs.length := by omega
          have hi1_app : i + 1 < (xs ++ [(y : OnePoint X)]).length := by simp; omega
          have hlast_xs : xs.formPerm xs[i] = ∞ := by
            have hgetLast : xs[i] = xs.getLast hxs_ne_nil := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hgetLast]
            simp [xs]
          rw [Equiv.Perm.mul_apply, hlast_xs, Equiv.swap_apply_right, ← hget_app,
            List.formPerm_apply_lt_getElem _ hxs_y_nodup i hi1_app]
          have hget_y : (xs ++ [(y : OnePoint X)])[i + 1]'hi1_app = (y : OnePoint X) := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq]
          exact hget_y.symm
      · have hz_not_app : z ∉ xs ++ [(y : OnePoint X)] := by
          simp [hz_mem, hzy]
        have hzinf : z ≠ ∞ := fun h ↦ hz_mem (by simp [xs, h])
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hz_mem,
          List.formPerm_apply_of_notMem hz_not_app, Equiv.swap_apply_of_ne_of_ne hzy hzinf]

/-- Lifting a list of finite points in `OnePoint X` back to `List X`. -/
private def liftFinList {X : Type*} : List (OnePoint X) → List X
  | [] => []
  | ∞ :: rest => liftFinList rest
  | (a : X) :: rest => a :: liftFinList rest

private theorem map_liftFinList {X : Type*} :
    ∀ (m : List (OnePoint X)), (∀ y ∈ m, y ≠ ∞) →
      (liftFinList m).map ((↑) : X → OnePoint X) = m
  | [], _ => rfl
  | ∞ :: _, hall => absurd rfl (hall ∞ List.mem_cons_self)
  | (a : X) :: rest, hall => by
    simp only [liftFinList, List.map_cons]
    congr 1
    exact map_liftFinList rest (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy))

/-- Orbit membership under `Subgroup.zpowers σ` coincides with `Equiv.Perm.SameCycle`. -/
private theorem mem_orbit_zpowers_iff_sameCycle {X : Type*} (σ : Equiv.Perm (OnePoint X))
    (x y : OnePoint X) :
    y ∈ MulAction.orbit (Subgroup.zpowers σ) x ↔ σ.SameCycle x y := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨σ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, rfl⟩

end StarLists

section StarLengthTheory

variable {X : Type*} [Fintype X]

/-- The number of finite points in `X` moved by a permutation `σ` of `OnePoint X`. -/
noncomputable def movedFiniteCount (σ : Equiv.Perm (OnePoint X)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X)).card

/-- Defining equation for `movedFiniteCount`. -/
theorem movedFiniteCount_def [DecidableEq (OnePoint X)] (σ : Equiv.Perm (OnePoint X)) :
    movedFiniteCount σ =
      (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X)).card := by
  unfold movedFiniteCount
  congr 1
  ext x
  simp

/-- The number of nontrivial orbits (cycles of length `≥ 2`) of a permutation `σ` of
`OnePoint X`. -/
noncomputable def nontrivialOrbitCount (σ : Equiv.Perm (OnePoint X)) : ℕ := by
  classical
  exact σ.cycleFactorsFinset.card

/-- Defining equation for `nontrivialOrbitCount`. -/
theorem nontrivialOrbitCount_def [DecidableEq (OnePoint X)] (σ : Equiv.Perm (OnePoint X)) :
    nontrivialOrbitCount σ = σ.cycleFactorsFinset.card := by
  unfold nontrivialOrbitCount
  congr 1
  ext c
  simp only [Equiv.Perm.mem_cycleFactorsFinset_iff, Equiv.Perm.mem_support]

/-- `nontrivialOrbitCount σ` equals the number of orbits of `Subgroup.zpowers σ` on `OnePoint X`
of cardinality greater than `1`. -/
theorem nontrivialOrbitCount_eq_ncard_nontrivial_orbits (σ : Equiv.Perm (OnePoint X)) :
    nontrivialOrbitCount σ =
      { O : Set (OnePoint X) |
        (∃ x : OnePoint X, O = MulAction.orbit (Subgroup.zpowers σ) x) ∧ 1 < O.ncard }.ncard := by
  classical
  let T : Set (Set (OnePoint X)) :=
    { O : Set (OnePoint X) |
      (∃ x : OnePoint X, O = MulAction.orbit (Subgroup.zpowers σ) x) ∧ 1 < O.ncard }
  have hmem : ∀ c : σ.cycleFactorsFinset, (c.1.support : Set (OnePoint X)) ∈ T := by
    intro ⟨c, hc⟩
    have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨x, hx, _⟩ := hc_cyc
    have hx_sup : x ∈ c.support := Equiv.Perm.mem_support.mpr hx
    have hceq : c = σ.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx_sup hc
    refine ⟨⟨x, ?_⟩, ?_⟩
    · dsimp only
      ext y
      rw [hceq, Finset.mem_coe, Equiv.Perm.mem_support_cycleOf_iff,
        mem_orbit_zpowers_iff_sameCycle]
      constructor
      · rintro ⟨hsc, _⟩
        exact hsc
      · intro hsc
        refine ⟨hsc, Equiv.Perm.mem_support.mpr fun hσx ↦ ?_⟩
        have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx_sup
        exact hx (this.trans hσx)
    · dsimp only
      rw [Set.ncard_coe_finset]
      exact Finset.one_lt_card.mpr
        ⟨x, hx_sup, c x, Equiv.Perm.apply_mem_support.mpr hx_sup, hx.symm⟩
  let f : σ.cycleFactorsFinset → T := fun c ↦ ⟨(c.1.support : Set (OnePoint X)), hmem c⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      have hsup : c₁.support = c₂.support := Finset.coe_injective (congrArg Subtype.val hEq)
      obtain ⟨x, hx, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
      have hx₁ : x ∈ c₁.support := Equiv.Perm.mem_support.mpr hx
      have hx₂ : x ∈ c₂.support := hsup ▸ hx₁
      apply Subtype.ext
      exact (Equiv.Perm.cycle_is_cycleOf hx₁ hc₁).trans (Equiv.Perm.cycle_is_cycleOf hx₂ hc₂).symm
    · rintro ⟨O, ⟨x, rfl⟩, hcard⟩
      have hx_move : σ x ≠ x := by
        intro hfix
        have horb : MulAction.orbit (Subgroup.zpowers σ) x = {x} := by
          ext y
          rw [Set.mem_singleton_iff, mem_orbit_zpowers_iff_sameCycle]
          constructor
          · rintro ⟨k, rfl⟩
            exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k
          · rintro rfl
            exact Equiv.Perm.SameCycle.rfl
        rw [horb, Set.ncard_singleton] at hcard
        omega
      have hc_mem : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx_move)
      refine ⟨⟨σ.cycleOf x, hc_mem⟩, Subtype.ext ?_⟩
      ext y
      rw [Finset.mem_coe, Equiv.Perm.mem_support_cycleOf_iff, mem_orbit_zpowers_iff_sameCycle]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Equiv.Perm.mem_support.mpr hx_move⟩⟩
  have hcard_eq : Nat.card σ.cycleFactorsFinset = Nat.card T :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [nontrivialOrbitCount_def, ← Nat.card_coe_set_eq, ← hcard_eq, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The star-transposition length `n(σ)` appearing in Theorem ``:
`s + t` if `σ ∞ = ∞`, and `s + t - 1` if `σ ∞ ≠ ∞`, where `s` is the number of moved points in
`X` and `t` is the number of nontrivial orbits of `σ` on `OnePoint X`. -/
noncomputable def starLength (σ : Equiv.Perm (OnePoint X)) : ℕ := by
  classical
  exact if σ ∞ = ∞ then movedFiniteCount σ + nontrivialOrbitCount σ
    else movedFiniteCount σ + nontrivialOrbitCount σ - 1

/-- Defining formula for `starLength`. -/
theorem starLength_eq_ite (σ : Equiv.Perm (OnePoint X)) [Decidable (σ ∞ = ∞)] :
    starLength σ =
      if σ ∞ = ∞ then movedFiniteCount σ + nontrivialOrbitCount σ
      else movedFiniteCount σ + nontrivialOrbitCount σ - 1 := by
  unfold starLength
  split_ifs <;> rfl

/-- `starLength σ = s + t` when `σ ∞ = ∞`. -/
theorem starLength_of_apply_infty_eq {σ : Equiv.Perm (OnePoint X)} (h : σ ∞ = ∞) :
    starLength σ = movedFiniteCount σ + nontrivialOrbitCount σ := by
  classical
  simp [starLength_eq_ite, h]

/-- `starLength σ = s + t - 1` when `σ ∞ ≠ ∞`. -/
theorem starLength_of_apply_infty_ne {σ : Equiv.Perm (OnePoint X)} (h : σ ∞ ≠ ∞) :
    starLength σ = movedFiniteCount σ + nontrivialOrbitCount σ - 1 := by
  classical
  simp [starLength_eq_ite, h]

/-- The finset of nontrivial cycles of `σ` whose support does not contain `∞`. -/
private noncomputable def finCycles (σ : Equiv.Perm (OnePoint X)) :
    Finset (Equiv.Perm (OnePoint X)) := by
  classical
  exact σ.cycleFactorsFinset.filter fun c ↦ c ∞ = ∞

/-- `starLength σ` equals `movedFiniteCount σ + (finCycles σ).card`. -/
private theorem starLength_eq_moved_add_finCycles (σ : Equiv.Perm (OnePoint X)) :
    starLength σ = movedFiniteCount σ + (finCycles σ).card := by
  classical
  rw [starLength_eq_ite]
  by_cases hinf : σ ∞ = ∞
  · simp only [hinf, ↓reduceIte]
    congr 1
    unfold nontrivialOrbitCount finCycles
    symm
    apply Finset.card_filter_eq_iff.mpr
    intro c hc
    by_contra hne
    have hmem : (∞ : OnePoint X) ∈ c.support := Equiv.Perm.mem_support.mpr hne
    have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 ∞ hmem
    exact hne (heq.trans hinf)
  · simp only [hinf, ↓reduceIte]
    have hmem_inf : σ.cycleOf ∞ ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hinf)
    have hfilter : finCycles σ = σ.cycleFactorsFinset.erase (σ.cycleOf ∞) := by
      unfold finCycles
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hc, hcinf⟩
        refine ⟨?_, hc⟩
        intro heq
        subst heq
        rw [Equiv.Perm.cycleOf_apply_self] at hcinf
        exact hinf hcinf
      · rintro ⟨hne, hc⟩
        refine ⟨hc, ?_⟩
        by_contra hcinf
        have hmem : (∞ : OnePoint X) ∈ c.support := Equiv.Perm.mem_support.mpr hcinf
        exact hne (Equiv.Perm.cycle_is_cycleOf hmem hc)
    rw [hfilter, Finset.card_erase_of_mem hmem_inf]
    have hpos : 1 ≤ σ.cycleFactorsFinset.card := Finset.card_pos.mpr ⟨_, hmem_inf⟩
    unfold nontrivialOrbitCount
    omega

/-- Every nontrivial cycle `c` on `OnePoint X` can be written as a `combList` of length
`starLength c`. -/
private theorem exists_combList_eq_of_isCycle {c : Equiv.Perm (OnePoint X)} (hc : c.IsCycle) :
    ∃ l : List X, l.length = starLength c ∧ combList l = c := by
  classical
  by_cases hinf : c ∞ = ∞
  · have ⟨x, hx, _⟩ := hc
    cases x with
    | infty => exact absurd hinf hx
    | coe a =>
      have htl_mem : ∀ y ∈ c.toList (a : OnePoint X), y ≠ ∞ := by
        intro y hy hEq
        subst hEq
        have hsc : c.SameCycle (a : OnePoint X) ∞ :=
          (Equiv.Perm.mem_toList_iff.mp hy).1
        have hfa := hsc.apply_eq_self_iff.mpr hinf
        exact hx hfa
      have hlen_pos : 0 < (c.toList (a : OnePoint X)).length :=
        Equiv.Perm.length_toList_pos_of_mem_support _ _ (Equiv.Perm.mem_support.mpr hx)
      have hhead : (c.toList (a : OnePoint X))[0]'hlen_pos = (a : OnePoint X) :=
        Equiv.Perm.toList_getElem_zero _ _ (Equiv.Perm.mem_support.mpr hx)
      set xs : List X := liftFinList (c.toList (a : OnePoint X))
      have hxs_map : xs.map ((↑) : X → OnePoint X) = c.toList (a : OnePoint X) :=
        map_liftFinList _ htl_mem
      have hxs_nodup : xs.Nodup := by
        have hnd : (xs.map ((↑) : X → OnePoint X)).Nodup := by
          rw [hxs_map]; exact Equiv.Perm.nodup_toList c (a : OnePoint X)
        exact List.Nodup.of_map _ hnd
      cases hxs_eq : xs with
      | nil =>
        rw [hxs_eq] at hxs_map
        have : (c.toList (a : OnePoint X)).length = 0 := by rw [← hxs_map]; rfl
        omega
      | cons a0 r =>
        have ha0 : a0 = a := by
          have := congrArg (fun m ↦ m[0]?) hxs_map
          rw [hxs_eq] at this
          simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_eq_getElem hlen_pos,
            hhead, Option.some.injEq, OnePoint.coe_eq_coe] at this
          exact this
        rw [hxs_eq, ha0] at hxs_nodup hxs_map
        refine ⟨a :: (a :: r).reverse, ?_, ?_⟩
        · have hlen_toList : (c.toList (a : OnePoint X)).length = c.support.card := by
            rw [Equiv.Perm.length_toList, hc.cycleOf_eq hx]
          have hlen_xs : (a :: r).length = c.support.card := by
            rw [← List.length_map ((↑) : X → OnePoint X), hxs_map, hlen_toList]
          have hmoved : movedFiniteCount c = c.support.card := by
            unfold movedFiniteCount
            have hsup : c.support =
                (Finset.univ.filter fun x : X ↦ c (x : OnePoint X) ≠ (x : OnePoint X)).map
                  ⟨((↑) : X → OnePoint X), OnePoint.coe_injective⟩ := by
              ext y
              cases y with
              | infty => simp [hinf]
              | coe z => simp
            rw [hsup, Finset.card_map]
          have hcycles : nontrivialOrbitCount c = 1 := by
            unfold nontrivialOrbitCount
            rw [hc.cycleFactorsFinset_eq_singleton, Finset.card_singleton]
          rw [starLength_of_apply_infty_eq hinf, hmoved, hcycles]
          simp only [List.length_cons, List.length_reverse] at hlen_xs ⊢
          omega
        · rw [combList_finite_cycle a r hxs_nodup, hxs_map, Equiv.Perm.formPerm_toList,
            hc.cycleOf_eq hx]
  · have hlen_pos : 0 < (c.toList (∞ : OnePoint X)).length :=
      Equiv.Perm.length_toList_pos_of_mem_support _ _ (Equiv.Perm.mem_support.mpr hinf)
    have hhead : (c.toList (∞ : OnePoint X))[0]'hlen_pos = ∞ :=
      Equiv.Perm.toList_getElem_zero _ _ (Equiv.Perm.mem_support.mpr hinf)
    cases htl : c.toList (∞ : OnePoint X) with
    | nil =>
      rw [htl] at hlen_pos
      simp at hlen_pos
    | cons u rest =>
      have hu : u = ∞ := by
        have h0 : (u :: rest)[0]'(by simp) = ∞ := by
          simpa [htl] using hhead
        exact h0
      subst hu
      have hnd_full : ((∞ : OnePoint X) :: rest).Nodup := by
        rw [← htl]; exact Equiv.Perm.nodup_toList c ∞
      have hrest_ne_inf : ∀ y ∈ rest, y ≠ ∞ := by
        intro y hy hEq
        subst hEq
        exact (List.nodup_cons.mp hnd_full).1 hy
      set xs : List X := liftFinList rest
      have hxs_map : xs.map ((↑) : X → OnePoint X) = rest := map_liftFinList rest hrest_ne_inf
      have hxs_nodup : xs.Nodup :=
        List.Nodup.of_map _ (hxs_map.symm ▸ (List.nodup_cons.mp hnd_full).2)
      refine ⟨xs.reverse, ?_, ?_⟩
      · have hlen_toList : (c.toList (∞ : OnePoint X)).length = c.support.card := by
          rw [Equiv.Perm.length_toList, hc.cycleOf_eq hinf]
        have hlen_xs : xs.length + 1 = c.support.card := by
          rw [← List.length_map ((↑) : X → OnePoint X), hxs_map, ← hlen_toList, htl]
          simp
        have hmoved : movedFiniteCount c + 1 = c.support.card := by
          unfold movedFiniteCount
          have hsup : c.support =
              insert (∞ : OnePoint X)
                ((Finset.univ.filter fun x : X ↦ c (x : OnePoint X) ≠ (x : OnePoint X)).map
                  ⟨((↑) : X → OnePoint X), OnePoint.coe_injective⟩) := by
            ext y
            cases y with
            | infty => simp [hinf]
            | coe z => simp
          have hnot : (∞ : OnePoint X) ∉
              (Finset.univ.filter fun x : X ↦ c (x : OnePoint X) ≠ (x : OnePoint X)).map
                ⟨((↑) : X → OnePoint X), OnePoint.coe_injective⟩ := by
            simp
          rw [hsup, Finset.card_insert_of_notMem hnot, Finset.card_map]
        have hcycles : nontrivialOrbitCount c = 1 := by
          unfold nontrivialOrbitCount
          rw [hc.cycleFactorsFinset_eq_singleton, Finset.card_singleton]
        rw [starLength_of_apply_infty_ne hinf, hcycles]
        simp only [List.length_reverse]
        omega
      · rw [combList_infty_cycle xs hxs_nodup, hxs_map, ← htl, Equiv.Perm.formPerm_toList,
          hc.cycleOf_eq hinf]

/-- Additivity of `starLength` over disjoint permutations of `OnePoint X`. -/
private theorem starLength_mul_of_disjoint {σ τ : Equiv.Perm (OnePoint X)}
    (hd : σ.Disjoint τ) :
    starLength (σ * τ) = starLength σ + starLength τ := by
  classical
  have hmoved : movedFiniteCount (σ * τ) = movedFiniteCount σ + movedFiniteCount τ := by
    unfold movedFiniteCount
    have hfilt :
        (Finset.univ.filter fun x : X ↦ (σ * τ) (x : OnePoint X) ≠ (x : OnePoint X)) =
          (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X)) ∪
          (Finset.univ.filter fun x : X ↦ τ (x : OnePoint X) ≠ (x : OnePoint X)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.mul_apply]
      rcases hd (x : OnePoint X) with hσ | hτ
      · by_cases hτx : τ (x : OnePoint X) = (x : OnePoint X)
        · simp [hτx, hσ]
        · have hσ_τx : σ (τ (x : OnePoint X)) = τ (x : OnePoint X) := by
            rcases hd (τ (x : OnePoint X)) with h1 | h2
            · exact h1
            · exact absurd (τ.injective h2) hτx
          rw [hσ_τx]
          simp [hτx]
      · simp [hτ]
    have hdisj_f :
        Disjoint
          (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X))
          (Finset.univ.filter fun x : X ↦ τ (x : OnePoint X) ≠ (x : OnePoint X)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hd (x : OnePoint X) with h1 | h2
      · exact hx1 h1
      · exact hx2 h2
    rw [hfilt, Finset.card_union_of_disjoint hdisj_f]
  have hfin : (finCycles (σ * τ)).card = (finCycles σ).card + (finCycles τ).card := by
    unfold finCycles
    rw [hd.cycleFactorsFinset_mul_eq_union, Finset.filter_union]
    exact Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd.disjoint_cycleFactorsFinset)
  rw [starLength_eq_moved_add_finCycles, starLength_eq_moved_add_finCycles,
    starLength_eq_moved_add_finCycles, hmoved, hfin]
  omega

/-- Upper bound for star-transposition length: every permutation `σ` of `OnePoint X` can be
written as a product of exactly `starLength σ` star transpositions `(b_i, ∞)`. -/
theorem exists_combWord_eq_of_perm (σ : Equiv.Perm (OnePoint X)) :
    ∃ b : Fin (starLength σ) → X, combWord b = σ := by
  classical
  have hlist : ∃ l : List X, l.length = starLength σ ∧ combList l = σ := by
    refine Equiv.Perm.cycle_induction_on (P := fun ρ : Equiv.Perm (OnePoint X) ↦
      ∃ l : List X, l.length = starLength ρ ∧ combList l = ρ) σ ?_ ?_ ?_
    · refine ⟨[], ?_, rfl⟩
      rw [starLength_eq_moved_add_finCycles]
      unfold movedFiniteCount finCycles
      simp
    · intro c hc
      exact exists_combList_eq_of_isCycle hc
    · intro ρ₁ ρ₂ hd _ ⟨l₁, hl₁, heq₁⟩ ⟨l₂, hl₂, heq₂⟩
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.length_append, hl₁, hl₂, starLength_mul_of_disjoint hd]
      · rw [combList_append, heq₁, heq₂]
  obtain ⟨l, hl, heq⟩ := hlist
  obtain ⟨b, hb⟩ := exists_combWord_of_combList l
  refine ⟨fun i ↦ b (Fin.cast hl.symm i), ?_⟩
  rw [combWord_cast hl b, hb, heq]

/-- For `τ = swapInfty b * σ`, every `c ∈ finCycles τ` either belongs to `finCycles σ` or is the
unique cycle `τ.cycleOf b`, hence `(finCycles τ).card ≤ (finCycles σ).card + 1`. -/
private theorem card_finCycles_swapInfty_mul_le (b : X) (σ : Equiv.Perm (OnePoint X)) :
    (finCycles (swapInfty b * σ)).card ≤ (finCycles σ).card + 1 := by
  classical
  set τ : Equiv.Perm (OnePoint X) := swapInfty b * σ
  have hsub : finCycles τ ⊆ insert (τ.cycleOf (b : OnePoint X)) (finCycles σ) := by
    intro c hc
    rw [Finset.mem_insert]
    by_cases hcb : (b : OnePoint X) ∈ c.support
    · left
      exact Equiv.Perm.cycle_is_cycleOf hcb (Finset.mem_filter.mp hc).1
    · right
      have hc_mem : c ∈ τ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
      have hc_inf : c ∞ = ∞ := (Finset.mem_filter.mp hc).2
      have hinf_not : (∞ : OnePoint X) ∉ c.support := by
        rw [Equiv.Perm.mem_support]; exact not_not.mpr hc_inf
      have hagree : ∀ x ∈ c.support, c x = σ x := by
        intro x hx
        have hcx_tau : c x = τ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 x hx
        have hcx_mem : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx
        have hcx_ne_b : c x ≠ (b : OnePoint X) := fun h ↦ hcb (h ▸ hcx_mem)
        have hcx_ne_inf : c x ≠ ∞ := fun h ↦ hinf_not (h ▸ hcx_mem)
        have hswap_cx : swapInfty b (c x) = c x := by
          cases hval : c x with
          | infty => exact absurd hval hcx_ne_inf
          | coe w => exact swapInfty_apply_coe_of_ne (fun hw ↦ hcx_ne_b (by rw [hval, hw]))
        have hσx : σ x = swapInfty b (τ x) := by
          change σ x = (swapInfty b * (swapInfty b * σ)) x
          rw [← mul_assoc, swapInfty_mul_self, one_mul]
        rw [hσx, ← hcx_tau, hswap_cx]
      exact Finset.mem_filter.mpr
        ⟨Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
          ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1, hagree⟩, hc_inf⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Moreover, when `σ (b : OnePoint X) = (b : OnePoint X)`, `τ = swapInfty b * σ` satisfies
`finCycles τ ⊆ finCycles σ` (because `b` lies in the `∞`-orbit of `τ`, not a finite cycle). -/
private theorem finCycles_swapInfty_mul_subset_of_fixed (b : X) (σ : Equiv.Perm (OnePoint X))
    (hfix : σ (b : OnePoint X) = (b : OnePoint X)) :
    finCycles (swapInfty b * σ) ⊆ finCycles σ := by
  classical
  set τ : Equiv.Perm (OnePoint X) := swapInfty b * σ
  intro c hc
  by_cases hcb : (b : OnePoint X) ∈ c.support
  · exfalso
    have hc_mem : c ∈ τ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
    have hc_inf : c ∞ = ∞ := (Finset.mem_filter.mp hc).2
    have hceq : c = τ.cycleOf (b : OnePoint X) := Equiv.Perm.cycle_is_cycleOf hcb hc_mem
    have htb : τ (b : OnePoint X) = ∞ := by
      change swapInfty b (σ (b : OnePoint X)) = ∞
      rw [hfix, swapInfty_apply_self]
    have hsc : τ.SameCycle (b : OnePoint X) ∞ := by
      rw [← htb]
      exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have hne : τ ∞ ≠ ∞ := by
      intro hτinf
      have := hsc.apply_eq_self_iff.mpr hτinf
      rw [htb] at this
      exact OnePoint.coe_ne_infty b this.symm
    have hcyc_inf : (τ.cycleOf (b : OnePoint X)) ∞ = τ ∞ := by
      rw [hsc.cycleOf_eq, Equiv.Perm.cycleOf_apply_self]
    rw [hceq] at hc_inf
    exact hne (hcyc_inf.symm.trans hc_inf)
  · have hc_mem : c ∈ τ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
    have hc_inf : c ∞ = ∞ := (Finset.mem_filter.mp hc).2
    have hinf_not : (∞ : OnePoint X) ∉ c.support := by
      rw [Equiv.Perm.mem_support]; exact not_not.mpr hc_inf
    have hagree : ∀ x ∈ c.support, c x = σ x := by
      intro x hx
      have hcx_tau : c x = τ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 x hx
      have hcx_mem : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx
      have hcx_ne_b : c x ≠ (b : OnePoint X) := fun h ↦ hcb (h ▸ hcx_mem)
      have hcx_ne_inf : c x ≠ ∞ := fun h ↦ hinf_not (h ▸ hcx_mem)
      have hswap_cx : swapInfty b (c x) = c x := by
        cases hval : c x with
        | infty => exact absurd hval hcx_ne_inf
        | coe w => exact swapInfty_apply_coe_of_ne (fun hw ↦ hcx_ne_b (by rw [hval, hw]))
      have hσx : σ x = swapInfty b (τ x) := by
        change σ x = (swapInfty b * (swapInfty b * σ)) x
        rw [← mul_assoc, swapInfty_mul_self, one_mul]
      rw [hσx, ← hcx_tau, hswap_cx]
    exact Finset.mem_filter.mpr
      ⟨Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
        ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1, hagree⟩, hc_inf⟩

/-- Key single-swap bound: left-multiplying by `swapInfty b` increases `starLength` by at most `1`.
-/
private theorem starLength_swapInfty_mul_le (b : X) (σ : Equiv.Perm (OnePoint X)) :
    starLength (swapInfty b * σ) ≤ starLength σ + 1 := by
  classical
  set τ : Equiv.Perm (OnePoint X) := swapInfty b * σ
  rw [starLength_eq_moved_add_finCycles, starLength_eq_moved_add_finCycles]
  have hmoved_sub :
      (Finset.univ.filter fun x : X ↦ τ (x : OnePoint X) ≠ (x : OnePoint X)) ⊆
        insert b (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right
      intro hσx
      apply hx
      change swapInfty b (σ (x : OnePoint X)) = (x : OnePoint X)
      rw [hσx, swapInfty_apply_coe_of_ne hxb]
  by_cases hfix : σ (b : OnePoint X) = (b : OnePoint X)
  · have hm : movedFiniteCount τ ≤ movedFiniteCount σ + 1 := by
      unfold movedFiniteCount
      exact (Finset.card_le_card hmoved_sub).trans (Finset.card_insert_le _ _)
    have hc : (finCycles τ).card ≤ (finCycles σ).card :=
      Finset.card_le_card (finCycles_swapInfty_mul_subset_of_fixed b σ hfix)
    omega
  · have hb_mem : b ∈ Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X) := by
      simp [hfix]
    have hm : movedFiniteCount τ ≤ movedFiniteCount σ := by
      unfold movedFiniteCount
      have hsub' : (Finset.univ.filter fun x : X ↦ τ (x : OnePoint X) ≠ (x : OnePoint X)) ⊆
          (Finset.univ.filter fun x : X ↦ σ (x : OnePoint X) ≠ (x : OnePoint X)) := by
        simpa [Finset.insert_eq_of_mem hb_mem] using hmoved_sub
      exact Finset.card_le_card hsub'
    have hc : (finCycles τ).card ≤ (finCycles σ).card + 1 :=
      card_finCycles_swapInfty_mul_le b σ
    omega

/-- Lower bound for star-transposition length: any product of `r` star transpositions `(b_i, ∞)`
has `starLength ≤ r`. -/
theorem starLength_combWord_le : ∀ {r : ℕ} (b : Fin r → X), starLength (combWord b) ≤ r
  | 0, _ => by
    rw [combWord_zero, starLength_eq_moved_add_finCycles]
    unfold movedFiniteCount finCycles
    simp
  | r + 1, b => by
    rw [combWord_succ]
    exact (starLength_swapInfty_mul_le (b 0) _).trans
      (Nat.add_le_add_right (starLength_combWord_le (fun i ↦ b i.succ)) 1)

/-- Corollary: if `combWord b = σ`, then `starLength σ ≤ r`. -/
theorem starLength_le_of_combWord_eq {r : ℕ} {b : Fin r → X} {σ : Equiv.Perm (OnePoint X)}
    (h : combWord b = σ) :
    starLength σ ≤ r := by
  rw [← h]
  exact starLength_combWord_le b

/-- Number of finite points moved by `combWord b` is at most `r`. -/
theorem movedFiniteCount_combWord_le :
    ∀ {r : ℕ} (b : Fin r → X), movedFiniteCount (combWord b) ≤ r := by
  intro r b
  have h1 := starLength_combWord_le b
  rw [starLength_eq_moved_add_finCycles] at h1
  omega

end StarLengthTheory

end Papers.arxiv_2103_09064
