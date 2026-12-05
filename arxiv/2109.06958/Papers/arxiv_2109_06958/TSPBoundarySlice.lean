module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPGeometry

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Parametrization, Segment Slices, and Involution Cycles

This module proves boundary-patching superadditivity of 2D Euclidean TSP tours across pairwise
disjoint half-open rectangles `H_j = [x_j, x_j + w_j) × [y_j, y_j + h_j)`:

  `∑ j ∈ J, tspCost (Fj j) ≤ tspCost F + 3 * ∑ j ∈ J, (R j).perim`

whenever `Fj j ⊆ F` and `Fj j ⊆ (R j).halfOpen`. The proof avoids any shared-boundary
double-counting by intersecting tour segments with the pairwise disjoint half-open rectangles,
decomposing the global tour into boundary-to-boundary inside runs, pairing the sorted `2k` boundary
portals via two fixed-point-free involutions on `Fin (2 * k)`, and splicing the resulting cycle
components along the rectangle perimeter.

## Main definitions

- `Rect.perimMap`: 1-Lipschitz arc-length parametrization of the boundary `∂R` on `[0, R.perim]`.
- `segLenInHalfOpen`: Euclidean length of the portion of segment `[x, y]` inside `R.halfOpen`.

## Main results

- `tspCost_disjoint_rects_superadd`: boundary-patching superadditivity across pairwise disjoint
  half-open rectangles.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section TwoInvolutions

/-- `cycleCost (a :: as)` equals the closed path cost `pathCost ((a :: as) ++ [a])`. -/
theorem cycleCost_eq_pathCost_append_head {X : Type*} [PseudoMetricSpace X]
    (a : X) (as : List X) : cycleCost (a :: as) = pathCost ((a :: as) ++ [a]) := by
  cases as with
  | nil => simp [dist_self]
  | cons b bs => simp [cycleCost_cons_cons]

/-- Two fixed-point-free involutions `τ, σ` on a finite type have the property that `τ i` never
lies in the `σ ∘ τ`-orbit of `i`. -/
private theorem two_involutions_orbit_disjoint {α : Type*} (τ σ : Equiv.Perm α)
    (hτ2 : ∀ x, τ (τ x) = x) (hσ2 : ∀ x, σ (σ x) = x)
    (hτne : ∀ x, τ x ≠ x) (hσne : ∀ x, σ x ≠ x) :
    ∀ (m : ℤ) (x : α), τ x ≠ ((σ * τ) ^ m) x := by
  set g : Equiv.Perm α := σ * τ
  have hτ_inv : τ⁻¹ = τ := by
    ext x; rw [Equiv.Perm.inv_eq_iff_eq]; exact (hτ2 x).symm
  have hσ_inv : σ⁻¹ = σ := by
    ext x; rw [Equiv.Perm.inv_eq_iff_eq]; exact (hσ2 x).symm
  have hg_inv : ∀ x, g⁻¹ x = τ (σ x) := fun x ↦ by
    change (σ * τ)⁻¹ x = τ (σ x)
    rw [mul_inv_rev, hτ_inv, hσ_inv]
    rfl
  have hconj1 : ∀ x, τ (σ (τ x)) = g⁻¹ (τ x) := fun x ↦ by
    rw [hg_inv]
  have hconj_inv : ∀ x, τ (g⁻¹ x) = σ (τ (τ x)) := fun x ↦ by
    rw [hg_inv, hτ2, hτ2]
  have hconj : ∀ (m : ℤ) (x : α), τ ((g ^ m) x) = (g ^ (-m)) (τ x) := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · intro x; simp
    · intro k ih x
      have h1 : g ^ ((k : ℤ) + 1) = g * g ^ (k : ℤ) := by
        rw [add_comm, zpow_add, zpow_one]
      have h2 : g ^ (-((k : ℤ) + 1)) = g⁻¹ * g ^ (-(k : ℤ)) := by
        rw [neg_add, add_comm, zpow_add, zpow_neg_one]
      rw [h1, h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change τ (σ (τ ((g ^ (k : ℤ)) x))) = g⁻¹ ((g ^ (-(k : ℤ))) (τ x))
      rw [hconj1, ih]
    · intro k ih x
      have h1 : g ^ (-(k : ℤ) - 1) = g⁻¹ * g ^ (-(k : ℤ)) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      have h2 : g ^ (-(-(k : ℤ) - 1)) = g * g ^ (-(-(k : ℤ))) := by
        have : -(-(k : ℤ) - 1) = 1 + -(-(k : ℤ)) := by ring
        rw [this, zpow_add, zpow_one]
      rw [h1, h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change τ (g⁻¹ ((g ^ (-(k : ℤ))) x)) = σ (τ ((g ^ (-(-(k : ℤ)))) (τ x)))
      rw [hconj_inv, ih]
  intro m x h
  rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hfix : τ ((g ^ r) x) = (g ^ r) x := by
      rw [hconj r x, h, hr, ← Equiv.Perm.mul_apply, ← zpow_add]
      have : -r + (r + r) = r := by ring
      rw [this]
    exact hτne _ hfix
  · have hfix : σ ((g ^ (r + 1)) x) = (g ^ (r + 1)) x := by
      have hσ_eq : ∀ y, σ y = g (τ y) := fun y ↦ by
        change σ y = σ (τ (τ y)); rw [hτ2]
      rw [hσ_eq, hconj (r + 1) x, h, hr]
      have hmul : g ((g ^ (-(r + 1))) ((g ^ (2 * r + 1)) x)) =
          (g * (g ^ (-(r + 1)) * g ^ (2 * r + 1))) x := rfl
      rw [hmul, ← zpow_add]
      have hmul2 : g * g ^ (-(r + 1) + (2 * r + 1)) = g ^ (1 + (-(r + 1) + (2 * r + 1))) := by
        rw [zpow_add g 1 (-(r + 1) + (2 * r + 1)), zpow_one]
      rw [hmul2]
      have : (1 : ℤ) + (-(r + 1) + (2 * r + 1)) = r + 1 := by ring
      rw [this]
    exact hσne _ hfix

private noncomputable def jumpSum {X : Type*} [PseudoMetricSpace X] (l : List (List X)) (e : X) :
    ℝ :=
  match l with
  | [] => 0
  | b :: rest =>
    (List.zipWith (fun u v ↦
      if hu : u ≠ [] then
        if hv : v ≠ [] then dist (u.getLast hu) (v.head hv) else 0
      else 0) (b :: rest) (rest ++ [[e]])).sum

/-- Cost of concatenating a nonempty list of nonempty paths and closing back to an endpoint `e`. -/
private theorem pathCost_flatten_blocks_append {X : Type*} [PseudoMetricSpace X] :
    ∀ (l : List (List X)), (∀ b ∈ l, b ≠ []) → ∀ (e : X),
      pathCost (l.flatten ++ [e]) = (l.map pathCost).sum + jumpSum l e := by
  intro l
  induction l with
  | nil => intro _ e; simp [jumpSum]
  | cons b rest ih =>
    intro hne e
    have hb_ne : b ≠ [] := hne b List.mem_cons_self
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hb_ne
    cases rest with
    | nil =>
      simp only [jumpSum, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.nil_append,
        List.zipWith_cons_cons, List.zipWith_nil_left, ne_eq, reduceCtorEq, not_false_eq_true,
        ↓reduceDIte, List.head_cons]
      exact pathCost_cons_append_singleton x e xs
    | cons b₂ rest₂ =>
      have hb₂_ne : b₂ ≠ [] := hne b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hb₂_ne
      have hih := ih (fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)) e
      simp only [jumpSum, List.flatten_cons, List.append_assoc, List.cons_append] at hih ⊢
      have happ : pathCost ((x :: xs) ++ y :: (ys ++ (rest₂.flatten ++ [e]))) =
          pathCost ((x :: xs) ++ [y]) + pathCost (y :: (ys ++ (rest₂.flatten ++ [e]))) :=
        pathCost_append_cons (x :: xs) y (ys ++ (rest₂.flatten ++ [e]))
      simp only [List.cons_append] at happ
      rw [happ, show x :: (xs ++ [y]) = (x :: xs) ++ [y] from rfl, pathCost_cons_append_singleton]
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons, ne_eq, reduceCtorEq,
        not_false_eq_true, ↓reduceDIte, List.head_cons] at hih ⊢
      linarith

/-- Decompose `Fin n` with two fixed-point-free involutions `τ, σ` into cycle blocks covering all
indices, with total cycle cost equal to half the sum of path costs plus matching edge lengths. -/
theorem two_involutions_cycle_decomp {n : ℕ} (τ σ : Equiv.Perm (Fin n))
    (hτ2 : ∀ i, τ (τ i) = i) (hσ2 : ∀ i, σ (σ i) = i)
    (hτne : ∀ i, τ i ≠ i) (hσne : ∀ i, σ i ≠ i)
    (portal : Fin n → Plane) (pathOf : Fin n → List Plane)
    (hne : ∀ i, pathOf i ≠ [])
    (hhead : ∀ i, (pathOf i).head (hne i) = portal i)
    (hlast : ∀ i, (pathOf i).getLast (hne i) = portal (τ i))
    (hrev : ∀ i, pathOf (τ i) = (pathOf i).reverse) :
    ∃ comps : List (List Plane × Finset (Fin n)),
      (∀ c ∈ comps, ∀ i ∈ c.2, portal i ∈ c.1 ∧ ∀ p ∈ pathOf i, p ∈ c.1) ∧
      (∀ i : Fin n, ∃ c ∈ comps, i ∈ c.2) ∧
      2 * (comps.map fun c ↦ cycleCost c.1).sum =
        ∑ i : Fin n, (pathCost (pathOf i) + dist (portal i) (portal (σ i))) := by
  set g : Equiv.Perm (Fin n) := σ * τ
  have hτ_inv : τ⁻¹ = τ :=
    Equiv.ext fun x ↦ by rw [Equiv.Perm.inv_eq_iff_eq]; exact (hτ2 x).symm
  have hσ_inv : σ⁻¹ = σ :=
    Equiv.ext fun x ↦ by rw [Equiv.Perm.inv_eq_iff_eq]; exact (hσ2 x).symm
  have hg_inv : ∀ x, g⁻¹ x = τ (σ x) := fun x ↦ by
    change (σ * τ)⁻¹ x = τ (σ x); rw [mul_inv_rev, hτ_inv, hσ_inv]; rfl
  have hdisj_orb : ∀ (m : ℤ) (x : Fin n), τ x ≠ (g ^ m) x :=
    two_involutions_orbit_disjoint τ σ hτ2 hσ2 hτne hσne
  have hone_orbit : ∀ x : Fin n,
      ∃ (C : List Plane) (S : Finset (Fin n)),
        x ∈ S ∧
        (∀ y ∈ S, g y ∈ S ∧ g⁻¹ y ∈ S ∧ τ y ∈ S) ∧
        (∀ U : Finset (Fin n), x ∈ U → (∀ y ∈ U, g y ∈ U ∧ τ y ∈ U) → S ⊆ U) ∧
        (∀ i ∈ S, portal i ∈ C ∧ ∀ p ∈ pathOf i, p ∈ C) ∧
        2 * cycleCost C = ∑ i ∈ S, (pathCost (pathOf i) + dist (portal i) (portal (σ i))) := by
    intro x
    have hex : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x :=
      ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩
    let d := Nat.find hex
    have hd_pos : 0 < d := (Nat.find_spec hex).1
    have hd_eq : (g ^ d) x = x := (Nat.find_spec hex).2
    have hd_min : ∀ t : ℕ, 0 < t → t < d → (g ^ t) x ≠ x := fun t ht0 htd ↦ by
      intro h; exact Nat.find_min hex htd ⟨ht0, h⟩
    have hinj : Function.Injective (fun t : Fin d ↦ (g ^ t.val) x) := by
      intro a b hab
      dsimp only at hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · have hdiff : (g ^ (b.val - a.val)) x = x := by
          apply (g ^ a.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), ← hab]
        exact hd_min (b.val - a.val) (by omega) (by omega) hdiff
      · have hdiff : (g ^ (a.val - b.val)) x = x := by
          apply (g ^ b.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hab]
        exact hd_min (a.val - b.val) (by omega) (by omega) hdiff
    let O : Finset (Fin n) := Finset.univ.image (fun t : Fin d ↦ (g ^ t.val) x)
    have hO_g : ∀ y ∈ O, g y ∈ O := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hlt : t.val + 1 < d
      · refine Finset.mem_image.mpr ⟨⟨t.val + 1, hlt⟩, Finset.mem_univ _, ?_⟩
        change (g ^ (t.val + 1)) x = g ((g ^ t.val) x)
        rw [add_comm, pow_add, pow_one]; rfl
      · have heq : t.val + 1 = d := by omega
        refine Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, ?_⟩
        have hstep : g ((g ^ t.val) x) = (g ^ (t.val + 1)) x := by
          rw [add_comm, pow_add, pow_one]; rfl
        rw [hstep, heq, hd_eq]; simp
    have hO_ginv : ∀ y ∈ O, g⁻¹ y ∈ O := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      have hgg : ∀ z : Fin n, g (g⁻¹ z) = z := fun z ↦ by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      cases ht : t.val with
      | zero =>
        refine Finset.mem_image.mpr ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply g.injective
        rw [hgg]
        have : g ((g ^ (d - 1)) x) = (g ^ d) x := by
          have h1 : 1 + (d - 1) = d := by omega
          calc g ((g ^ (d - 1)) x) = (g ^ 1 * g ^ (d - 1)) x := by rw [pow_one]; rfl
            _ = (g ^ d) x := by rw [← pow_add, h1]
        rw [this, hd_eq]; simp
      | succ s =>
        refine Finset.mem_image.mpr ⟨⟨s, by omega⟩, Finset.mem_univ _, ?_⟩
        apply g.injective
        rw [hgg]
        change g ((g ^ s) x) = (g ^ (s + 1)) x
        rw [add_comm, pow_add, pow_one]; rfl
    have hdisjO : Disjoint O (O.image τ) := by
      rw [Finset.disjoint_left]
      intro y hyO hyT
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hyO
      obtain ⟨z, hzO, hzy⟩ := Finset.mem_image.mp hyT
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hzO
      have hconj_b : τ ((g ^ (b.val : ℤ)) x) = (g ^ (-(b.val : ℤ))) (τ x) := by
        have h1 : ∀ (k : ℕ) (u : Fin n), τ ((g ^ k) u) = (g ^ (-(k : ℤ))) (τ u) := by
          intro k
          induction k with
          | zero => intro u; simp
          | succ k ih =>
            intro u
            have hs : g ^ (k + 1) = g * g ^ k := by rw [add_comm, pow_add, pow_one]
            have hneg : g ^ (-((k + 1 : ℕ) : ℤ)) = g⁻¹ * g ^ (-(k : ℤ)) := by
              have : -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) := by omega
              rw [this, zpow_add, zpow_neg_one]
            rw [hs, hneg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            have hτg : τ (σ (τ ((g ^ k) u))) = g⁻¹ (τ ((g ^ k) u)) := by rw [hg_inv]
            change τ (σ (τ ((g ^ k) u))) = g⁻¹ ((g ^ (-(k : ℤ))) (τ u))
            rw [hτg, ih]
        simpa [zpow_natCast] using h1 b.val x
      have hEq : (g ^ (-(b.val : ℤ))) (τ x) = (g ^ (a.val : ℤ)) x := by
        rw [← hconj_b, zpow_natCast, zpow_natCast]; exact hzy
      have hEq2 : τ x = (g ^ ((b.val : ℤ) + (a.val : ℤ))) x := by
        have h1 := congrArg (g ^ (b.val : ℤ)) hEq
        have hl : (g ^ (b.val : ℤ)) ((g ^ (-(b.val : ℤ))) (τ x)) = τ x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
        have hr : (g ^ (b.val : ℤ)) ((g ^ (a.val : ℤ)) x) =
            (g ^ ((b.val : ℤ) + (a.val : ℤ))) x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]
        rw [hl, hr] at h1
        exact h1
      exact hdisj_orb ((b.val : ℤ) + (a.val : ℤ)) x hEq2
    let S : Finset (Fin n) := O ∪ O.image τ
    let blocks : List (List Plane) := (List.finRange d).map fun t ↦ pathOf ((g ^ t.val) x)
    let C : List Plane := blocks.flatten
    have hblocks_ne : ∀ b ∈ blocks, b ≠ [] := by
      intro b hb; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb; exact hne _
    have hx_in_O : x ∈ O := Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, by simp⟩
    have hC_head : ∃ cs, C = portal x :: cs := by
      have hfr : ∃ tl, List.finRange d = ⟨0, hd_pos⟩ :: tl := by
        cases h : List.finRange d with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons a tl =>
          have ha : a = ⟨0, hd_pos⟩ := by
            have := congrArg (fun l ↦ l[0]?) h; simpa [hd_pos] using this.symm
          exact ⟨tl, by rw [ha]⟩
      obtain ⟨tl, htl⟩ := hfr
      obtain ⟨p0, ps0, hp0⟩ := List.exists_cons_of_ne_nil (hne x)
      have hp0_eq : p0 = portal x := by
        have := hhead x
        simpa [hp0] using this
      refine ⟨ps0 ++ (tl.map fun t ↦ pathOf ((g ^ t.val) x)).flatten, ?_⟩
      simp [C, blocks, htl, hp0, hp0_eq]
    have hcost_C : cycleCost C =
        ∑ t : Fin d, (pathCost (pathOf ((g ^ t.val) x)) +
          dist (portal (τ ((g ^ t.val) x))) (portal (σ (τ ((g ^ t.val) x))))) := by
      obtain ⟨cs, hcs⟩ := hC_head
      rw [hcs, cycleCost_eq_pathCost_append_head, ← hcs,
        pathCost_flatten_blocks_append blocks hblocks_ne (portal x)]
      have hsum_paths : (blocks.map pathCost).sum =
          ∑ t : Fin d, pathCost (pathOf ((g ^ t.val) x)) := by
        simp only [blocks, List.map_map, Function.comp_def]
        rw [← Fin.sum_univ_def]
      have hsum_jumps : jumpSum blocks (portal x) =
          ∑ t : Fin d, dist (portal (τ ((g ^ t.val) x))) (portal (σ (τ ((g ^ t.val) x)))) := by
        have hbl_len : blocks.length = d := by simp [blocks]
        have hbl_ne : blocks ≠ [] := by intro h0; rw [h0] at hbl_len; simp at hbl_len; omega
        obtain ⟨b, rest, hbl⟩ := List.exists_cons_of_ne_nil hbl_ne
        have hrest_len : rest.length = d - 1 := by
          have : (b :: rest).length = d := by rw [← hbl]; exact hbl_len
          simp at this; omega
        rw [hbl]
        dsimp only [jumpSum]
        let fzip : List Plane → List Plane → ℝ := fun u v ↦
          if hu : u ≠ [] then
            if hv : v ≠ [] then dist (u.getLast hu) (v.head hv) else 0
          else 0
        change (List.zipWith fzip (b :: rest) (rest ++ [[portal x]])).sum = _
        have hlen_z : (List.zipWith fzip (b :: rest) (rest ++ [[portal x]])).length = d := by
          rw [List.length_zipWith, List.length_append, List.length_singleton, List.length_cons,
            min_self, hrest_len]
          omega
        have hget_z : ∀ t : Fin d,
            (List.zipWith fzip (b :: rest) (rest ++ [[portal x]]))[t.val]'(by omega) =
            dist (portal (τ ((g ^ t.val) x))) (portal (σ (τ ((g ^ t.val) x)))) := by
          intro t
          rw [List.getElem_zipWith]
          have hu_eq : (b :: rest)[t.val]'(by simp [hrest_len]; omega) =
              pathOf ((g ^ t.val) x) := by
            have h1 : blocks[t.val]'(by omega) = pathOf ((g ^ t.val) x) := by
              simp [blocks]
            simpa [hbl] using h1
          have hv_head : ∃ hv : (rest ++ [[portal x]])[t.val]'(by simp [hrest_len]; omega) ≠ [],
              ((rest ++ [[portal x]])[t.val]'(by simp [hrest_len]; omega)).head hv =
                portal (σ (τ ((g ^ t.val) x))) := by
            by_cases hlt : t.val + 1 < d
            · have hget : (rest ++ [[portal x]])[t.val]'(by simp [hrest_len]; omega) =
                  pathOf ((g ^ (t.val + 1)) x) := by
                rw [List.getElem_append_left (by omega)]
                have h1 : (b :: rest)[t.val + 1]'(by simp [hrest_len]; omega) =
                    pathOf ((g ^ (t.val + 1)) x) := by
                  have h2 : blocks[t.val + 1]'(by omega) = pathOf ((g ^ (t.val + 1)) x) := by
                    simp [blocks]
                  simpa [hbl] using h2
                simpa using h1
              refine ⟨by rw [hget]; exact hne _, ?_⟩
              have hstep : (g ^ (t.val + 1)) x = σ (τ ((g ^ t.val) x)) := by
                rw [add_comm, pow_add, pow_one]; rfl
              simpa [hget, hstep] using hhead ((g ^ (t.val + 1)) x)
            · have hteq : t.val = d - 1 := by omega
              have hget : (rest ++ [[portal x]])[t.val]'(by simp [hrest_len]; omega) =
                  [portal x] := by
                rw [List.getElem_append_right (by omega)]
                simp [hteq, hrest_len]
              refine ⟨by rw [hget]; simp, ?_⟩
              have hstep : σ (τ ((g ^ t.val) x)) = x := by
                have h1 : σ (τ ((g ^ t.val) x)) = (g ^ (t.val + 1)) x := by
                  rw [add_comm, pow_add, pow_one]; rfl
                rw [h1, show t.val + 1 = d by omega, hd_eq]
              simp [hget, hstep]
          obtain ⟨hv_ne, hv_eq⟩ := hv_head
          have hu_ne : (b :: rest)[t.val]'(by simp [hrest_len]; omega) ≠ [] := by
            rw [hu_eq]; exact hne _
          have hu_last : ((b :: rest)[t.val]'(by simp [hrest_len]; omega)).getLast hu_ne =
              portal (τ ((g ^ t.val) x)) := by
            simpa [hu_eq] using hlast ((g ^ t.val) x)
          dsimp only [fzip]
          split_ifs
          · rw [hu_last, hv_eq]
          · contradiction
        rw [← List.sum_ofFn]
        have hlist_eq : List.zipWith fzip (b :: rest) (rest ++ [[portal x]]) =
            List.ofFn (fun t : Fin d ↦
              dist (portal (τ ((g ^ t.val) x))) (portal (σ (τ ((g ^ t.val) x))))) := by
          apply List.ext_getElem
          · simp [hlen_z]
          · intro idx h1 h2
            rw [List.getElem_ofFn]
            exact hget_z ⟨idx, by omega⟩
        exact congrArg List.sum hlist_eq
      rw [hsum_paths, hsum_jumps, Finset.sum_add_distrib]
    have hcost_S : 2 * cycleCost C =
        ∑ i ∈ S, (pathCost (pathOf i) + dist (portal i) (portal (σ i))) := by
      have hpath_O : ∑ i ∈ O, pathCost (pathOf i) =
          ∑ t : Fin d, pathCost (pathOf ((g ^ t.val) x)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      have hpath_T : ∑ i ∈ O.image τ, pathCost (pathOf i) = ∑ i ∈ O, pathCost (pathOf i) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ τ.injective h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrev, pathCost_reverse]
      have hdist_T : ∑ j ∈ O.image τ, dist (portal j) (portal (σ j)) =
          ∑ t : Fin d, dist (portal (τ ((g ^ t.val) x))) (portal (σ (τ ((g ^ t.val) x)))) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ τ.injective h),
          Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      have hdist_O : ∑ i ∈ O, dist (portal i) (portal (σ i)) =
          ∑ j ∈ O.image τ, dist (portal j) (portal (σ j)) := by
        have hbij : (O.image τ).image σ = O := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hzO, rfl⟩, rfl⟩; exact hO_g z hzO
          · intro hyO
            refine ⟨τ (g⁻¹ y), ⟨g⁻¹ y, hO_ginv y hyO, rfl⟩, ?_⟩
            change g (g⁻¹ y) = y; simp
        conv_lhs => rw [← hbij]
        rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hσ2, dist_comm]
      rw [hcost_C, Finset.sum_add_distrib, ← hpath_O, ← hdist_T]
      rw [Finset.sum_union hdisjO, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hpath_T, hdist_O]
      ring
    refine ⟨C, S, Finset.mem_union_left _ hx_in_O, ?_, ?_, ?_, hcost_S⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with hyO | hyT
      · refine ⟨Finset.mem_union_left _ (hO_g y hyO),
          Finset.mem_union_left _ (hO_ginv y hyO),
          Finset.mem_union_right _ (Finset.mem_image_of_mem τ hyO)⟩
      · obtain ⟨z, hzO, rfl⟩ := Finset.mem_image.mp hyT
        refine ⟨?_, ?_, ?_⟩
        · have : g (τ z) = τ (g⁻¹ z) := by
            rw [hg_inv, hτ2]; change σ (τ (τ z)) = σ z; rw [hτ2]
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem τ (hO_ginv z hzO))
        · have : g⁻¹ (τ z) = τ (g z) := by rw [hg_inv]; rfl
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem τ (hO_g z hzO))
        · rw [hτ2]; exact Finset.mem_union_left _ hzO
    · intro U hxU hUinv y hyS
      have hpow_U : ∀ k : ℕ, (g ^ k) x ∈ U := by
        intro k
        induction k with
        | zero => simpa using hxU
        | succ k ih =>
          have : (g ^ (k + 1)) x = g ((g ^ k) x) := by rw [add_comm, pow_add, pow_one]; rfl
          rw [this]; exact (hUinv _ ih).1
      rcases Finset.mem_union.mp hyS with hyO | hyT
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyO; exact hpow_U t.val
      · obtain ⟨z, hzO, rfl⟩ := Finset.mem_image.mp hyT
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzO
        exact (hUinv _ (hpow_U t.val)).2
    · intro i hi
      rcases Finset.mem_union.mp hi with hiO | hiT
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hiO
        have hsub : ∀ p ∈ pathOf ((g ^ t.val) x), p ∈ C := fun p hp ↦
          List.mem_flatten.mpr ⟨pathOf ((g ^ t.val) x),
            List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, hp⟩
        exact ⟨hsub _ (by rw [← hhead]; exact List.head_mem _), hsub⟩
      · obtain ⟨z, hzO, rfl⟩ := Finset.mem_image.mp hiT
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzO
        have hsub : ∀ p ∈ pathOf (τ ((g ^ t.val) x)), p ∈ C := fun p hp ↦ by
          rw [hrev, List.mem_reverse] at hp
          exact List.mem_flatten.mpr ⟨pathOf ((g ^ t.val) x),
            List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, hp⟩
        exact ⟨hsub _ (by rw [← hhead]; exact List.head_mem _), hsub⟩
  have hpeel : ∀ (U : Finset (Fin n)), (∀ y ∈ U, g y ∈ U ∧ g⁻¹ y ∈ U ∧ τ y ∈ U) →
      ∃ comps : List (List Plane × Finset (Fin n)),
        (∀ c ∈ comps, c.2 ⊆ U) ∧
        (∀ c ∈ comps, ∀ i ∈ c.2, portal i ∈ c.1 ∧ ∀ p ∈ pathOf i, p ∈ c.1) ∧
        (∀ i ∈ U, ∃ c ∈ comps, i ∈ c.2) ∧
        2 * (comps.map fun c ↦ cycleCost c.1).sum =
          ∑ i ∈ U, (pathCost (pathOf i) + dist (portal i) (portal (σ i))) := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hU_inv
      rcases U.eq_empty_or_nonempty with rfl | ⟨x, hxU⟩
      · exact ⟨[], by simp, by simp, by simp, by simp⟩
      · obtain ⟨C, S, hxS, hS_inv, hS_sub, hC_cov, hC_cost⟩ := hone_orbit x
        have hSU : S ⊆ U := hS_sub U hxU fun y hy ↦ ⟨(hU_inv y hy).1, (hU_inv y hy).2.2⟩
        have hssub : U \ S ⊂ U := Finset.sdiff_ssubset hSU ⟨x, hxS⟩
        have hdiff_inv : ∀ y ∈ U \ S, g y ∈ U \ S ∧ g⁻¹ y ∈ U \ S ∧ τ y ∈ U \ S := by
          intro y hy
          obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp hy
          refine ⟨Finset.mem_sdiff.mpr ⟨(hU_inv y hyU).1, fun h ↦ hyS ?_⟩,
            Finset.mem_sdiff.mpr ⟨(hU_inv y hyU).2.1, fun h ↦ hyS ?_⟩,
            Finset.mem_sdiff.mpr ⟨(hU_inv y hyU).2.2, fun h ↦ hyS ?_⟩⟩
          · simpa using (hS_inv _ h).2.1
          · simpa using (hS_inv _ h).1
          · simpa [hτ2] using (hS_inv _ h).2.2
        obtain ⟨rest, hrest_sub, hrest_cov, hrest_hit, hrest_cost⟩ := ih (U \ S) hssub hdiff_inv
        refine ⟨(C, S) :: rest, ?_, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcr
          · exact hSU
          · exact Finset.Subset.trans (hrest_sub c hcr) Finset.sdiff_subset
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcr
          · exact hC_cov
          · exact hrest_cov c hcr
        · intro i hiU
          by_cases hiS : i ∈ S
          · exact ⟨(C, S), List.mem_cons_self, hiS⟩
          · obtain ⟨c, hcr, hic⟩ := hrest_hit i (Finset.mem_sdiff.mpr ⟨hiU, hiS⟩)
            exact ⟨c, List.mem_cons_of_mem _ hcr, hic⟩
        · simp only [List.map_cons, List.sum_cons, mul_add]
          rw [hC_cost, hrest_cost, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hSU]
  obtain ⟨comps, _, hcov, hhit, hcost⟩ :=
    hpeel Finset.univ (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
  exact ⟨comps, hcov, fun i ↦ hhit i (Finset.mem_univ i), hcost⟩

end TwoInvolutions

section PerimMap

/-- Predicate that a point `q ∈ R.toSet` lies on the boundary `∂R` of rectangle `R`. -/
def Rect.OnBoundary (R : Rect) (q : Plane) : Prop :=
  q ∈ R.toSet ∧ (q 0 = R.x0 ∨ q 0 = R.x0 + R.w ∨ q 1 = R.y0 ∨ q 1 = R.y0 + R.h)

/-- Arc-length parametrization of the boundary `∂R` on `[0, R.perim]`. -/
noncomputable def Rect.perimMap (R : Rect) (t : ℝ) : Plane :=
  if t ≤ R.w then !₂[R.x0 + t, R.y0]
  else if t ≤ R.w + R.h then !₂[R.x0 + R.w, R.y0 + (t - R.w)]
  else if t ≤ 2 * R.w + R.h then !₂[R.x0 + R.w - (t - (R.w + R.h)), R.y0 + R.h]
  else !₂[R.x0, R.y0 + R.h - (t - (2 * R.w + R.h))]

private theorem Rect.perimMap_eq_seg0 (R : Rect) {t : ℝ} (ht : t ≤ R.w) :
    R.perimMap t = !₂[R.x0 + t, R.y0] := by
  unfold Rect.perimMap; simp [ht]

private theorem Rect.perimMap_eq_seg1 (R : Rect) {t : ℝ} (h1 : R.w ≤ t) (h2 : t ≤ R.w + R.h) :
    R.perimMap t = !₂[R.x0 + R.w, R.y0 + (t - R.w)] := by
  unfold Rect.perimMap
  split_ifs with c1
  · have heq : t = R.w := le_antisymm c1 h1
    ext i; fin_cases i <;> simp [heq]
  · rfl

private theorem Rect.perimMap_eq_seg2 (R : Rect) {t : ℝ} (h1 : R.w + R.h ≤ t)
    (h2 : t ≤ 2 * R.w + R.h) :
    R.perimMap t = !₂[R.x0 + R.w - (t - (R.w + R.h)), R.y0 + R.h] := by
  unfold Rect.perimMap
  split_ifs with c1 c2
  · have hw : t = R.w := by linarith [R.hh]
    have hh : R.h = 0 := by linarith [R.hh]
    ext i; fin_cases i <;> simp [hw, hh]
  · have heq : t = R.w + R.h := le_antisymm c2 h1
    ext i; fin_cases i <;> simp [heq]
  · rfl

private theorem Rect.perimMap_eq_seg3 (R : Rect) {t : ℝ} (h1 : 2 * R.w + R.h ≤ t) :
    R.perimMap t = !₂[R.x0, R.y0 + R.h - (t - (2 * R.w + R.h))] := by
  unfold Rect.perimMap
  split_ifs with c1 c2 c3
  · have hw0 : R.w = 0 := by linarith [R.hw, R.hh]
    have hh0 : R.h = 0 := by linarith [R.hw, R.hh]
    have ht0 : t = 0 := by linarith [R.hw, R.hh]
    ext i; fin_cases i <;> simp [hw0, hh0, ht0]
  · have hw0 : R.w = 0 := by linarith [R.hw]
    have ht : t = R.h := by linarith [R.hw]
    ext i; fin_cases i <;> simp [hw0, ht]
  · have heq : t = 2 * R.w + R.h := le_antisymm c3 h1
    ext i; fin_cases i <;> simp [heq]; ring
  · rfl

/-- `Rect.perimMap` is 1-Lipschitz on `ℝ` (`s ≤ t → dist (R.perimMap s) (R.perimMap t) ≤ t - s`).
-/
theorem Rect.dist_perimMap_le (R : Rect) {s t : ℝ} (hst : s ≤ t) :
    dist (R.perimMap s) (R.perimMap t) ≤ t - s := by
  have hseg0 : ∀ {a b : ℝ}, a ≤ b → b ≤ R.w → dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b hab hb
    rw [R.perimMap_eq_seg0 (le_trans hab hb), R.perimMap_eq_seg0 hb]
    have h1 := dist_plane_le_l1 !₂[R.x0 + a, R.y0] !₂[R.x0 + b, R.y0]
    have h0 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simpa [h0] using h1
  have hseg1 : ∀ {a b : ℝ}, R.w ≤ a → a ≤ b → b ≤ R.w + R.h →
      dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b ha hab hb
    rw [R.perimMap_eq_seg1 ha (le_trans hab hb), R.perimMap_eq_seg1 (le_trans ha hab) hb]
    have h1 := dist_plane_le_l1 !₂[R.x0 + R.w, R.y0 + (a - R.w)] !₂[R.x0 + R.w, R.y0 + (b - R.w)]
    have h0 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simpa [h0] using h1
  have hseg2 : ∀ {a b : ℝ}, R.w + R.h ≤ a → a ≤ b → b ≤ 2 * R.w + R.h →
      dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b ha hab hb
    rw [R.perimMap_eq_seg2 ha (le_trans hab hb), R.perimMap_eq_seg2 (le_trans ha hab) hb]
    have h1 := dist_plane_le_l1
      !₂[R.x0 + R.w - (a - (R.w + R.h)), R.y0 + R.h]
      !₂[R.x0 + R.w - (b - (R.w + R.h)), R.y0 + R.h]
    have h0 : |b - a| = b - a := abs_of_nonneg (by linarith)
    simpa [h0] using h1
  have hseg3 : ∀ {a b : ℝ}, 2 * R.w + R.h ≤ a → a ≤ b →
      dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b ha hab
    rw [R.perimMap_eq_seg3 ha, R.perimMap_eq_seg3 (le_trans ha hab)]
    have h1 := dist_plane_le_l1
      !₂[R.x0, R.y0 + R.h - (a - (2 * R.w + R.h))]
      !₂[R.x0, R.y0 + R.h - (b - (2 * R.w + R.h))]
    have h0 : |b - a| = b - a := abs_of_nonneg (by linarith)
    simpa [h0] using h1
  have h01 : ∀ {a b : ℝ}, a ≤ b → b ≤ R.w + R.h →
      dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b hab hb
    by_cases ha : a ≤ R.w
    · by_cases hb' : b ≤ R.w
      · exact hseg0 hab hb'
      · push Not at hb'
        linarith [dist_triangle (R.perimMap a) (R.perimMap R.w) (R.perimMap b),
          hseg0 ha le_rfl, hseg1 le_rfl (le_of_lt hb') hb]
    · push Not at ha; exact hseg1 (le_of_lt ha) hab hb
  have h02 : ∀ {a b : ℝ}, a ≤ b → b ≤ 2 * R.w + R.h →
      dist (R.perimMap a) (R.perimMap b) ≤ b - a := by
    intro a b hab hb
    by_cases ha : a ≤ R.w + R.h
    · by_cases hb' : b ≤ R.w + R.h
      · exact h01 hab hb'
      · push Not at hb'
        linarith [dist_triangle (R.perimMap a) (R.perimMap (R.w + R.h)) (R.perimMap b),
          h01 ha le_rfl, hseg2 le_rfl (le_of_lt hb') hb]
    · push Not at ha; exact hseg2 (le_of_lt ha) hab hb
  by_cases hs2 : s ≤ 2 * R.w + R.h
  · by_cases ht2 : t ≤ 2 * R.w + R.h
    · exact h02 hst ht2
    · push Not at ht2
      linarith [dist_triangle (R.perimMap s) (R.perimMap (2 * R.w + R.h)) (R.perimMap t),
        h02 hs2 le_rfl, hseg3 le_rfl (le_of_lt ht2)]
  · push Not at hs2; exact hseg3 (le_of_lt hs2) hst

/-- Every boundary point of `R` is in the image of `R.perimMap` on `[0, R.perim]`. -/
theorem Rect.exists_perimMap_eq_of_onBoundary {R : Rect} {q : Plane} (hq : R.OnBoundary q) :
    ∃ t ∈ Set.Icc (0 : ℝ) R.perim, R.perimMap t = q := by
  obtain ⟨hq_set, hb⟩ := hq
  obtain ⟨hx, hy⟩ := R.mem_toSet_iff.mp hq_set
  rw [Rect.perim_eq]
  rcases hb with hleft | hright | hbot | htop
  · refine ⟨2 * R.w + R.h + (R.y0 + R.h - q 1),
      ⟨by linarith [R.hw, R.hh, hy.2], by linarith [hy.1]⟩, ?_⟩
    rw [R.perimMap_eq_seg3 (by linarith [hy.2])]
    ext i; fin_cases i <;> simp [hleft]
  · refine ⟨R.w + (q 1 - R.y0), ⟨by linarith [R.hw, hy.1], by linarith [R.hw, R.hh, hy.2]⟩, ?_⟩
    rw [R.perimMap_eq_seg1 (by linarith [hy.1]) (by linarith [hy.2])]
    ext i; fin_cases i <;> simp [hright]
  · refine ⟨q 0 - R.x0, ⟨by linarith [hx.1], by linarith [R.hw, R.hh, hx.2]⟩, ?_⟩
    rw [R.perimMap_eq_seg0 (by linarith [hx.2])]
    ext i; fin_cases i <;> simp [hbot]
  · refine ⟨R.w + R.h + (R.x0 + R.w - q 0),
      ⟨by linarith [R.hw, R.hh, hx.2], by linarith [R.hh, hx.1]⟩, ?_⟩
    rw [R.perimMap_eq_seg2 (by linarith [hx.2]) (by linarith [hx.1])]
    ext i; fin_cases i <;> simp [htop]

end PerimMap

section SegmentSlice

/-- Parameter slice `{t ∈ [0, 1] | (1 - t) • x + t • y ∈ R.halfOpen}` of segment `[x, y]`. -/
def segSlice (x y : Plane) (R : Rect) : Set ℝ :=
  { t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ((1 - t) • x + t • y) ∈ R.halfOpen }

/-- Euclidean length of the portion of segment `[x, y]` inside `R.halfOpen`. -/
noncomputable def segLenInHalfOpen (x y : Plane) (R : Rect) : ℝ :=
  dist x y * volume.real (segSlice x y R)

theorem measurableSet_segSlice (x y : Plane) (R : Rect) : MeasurableSet (segSlice x y R) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) := by fun_prop
  exact measurableSet_Icc.inter (hcont.measurable R.measurableSet_halfOpen)

theorem segLenInHalfOpen_nonneg (x y : Plane) (R : Rect) : 0 ≤ segLenInHalfOpen x y R :=
  mul_nonneg dist_nonneg ENNReal.toReal_nonneg

theorem segLenInHalfOpen_comm (x y : Plane) (R : Rect) :
    segLenInHalfOpen x y R = segLenInHalfOpen y x R := by
  unfold segLenInHalfOpen
  rw [dist_comm]
  congr 1
  have mp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hpre : segSlice x y R = (fun t : ℝ ↦ 1 - t) ⁻¹' (segSlice y x R) := by
    ext t
    simp only [segSlice, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    have hpt : (1 - (1 - t)) • y + (1 - t) • x = (1 - t) • x + t • y := by
      rw [sub_sub_cancel, add_comm]
    rw [hpt]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hpre, Measure.real, Measure.real,
    mp.measure_preimage (measurableSet_segSlice y x R).nullMeasurableSet]

/-- Summing `segLenInHalfOpen` over pairwise disjoint half-open rectangles is at most `dist x y`. -/
theorem sum_segLenInHalfOpen_le {ι : Type*} (J : Finset ι) (R : ι → Rect)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i).halfOpen (R j).halfOpen)
    (x y : Plane) :
    ∑ j ∈ J, segLenInHalfOpen x y (R j) ≤ dist x y := by
  unfold segLenInHalfOpen
  rw [← Finset.mul_sum]
  have hpw : (J : Set ι).PairwiseDisjoint (fun j ↦ segSlice x y (R j)) := by
    intro i hi j hj hij
    change Disjoint (segSlice x y (R i)) (segSlice x y (R j))
    rw [Set.disjoint_left]
    intro t hti htj
    exact Set.disjoint_left.mp (hdisj i hi j hj hij) hti.2 htj.2
  have hfin : ∀ j ∈ J, volume (segSlice x y (R j)) ≠ ⊤ := fun j _ ↦
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ ht ↦ ht.1)
  have hsum_eq : ∑ j ∈ J, volume.real (segSlice x y (R j)) =
      volume.real (⋃ j ∈ J, segSlice x y (R j)) := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum hfin,
      ← measure_biUnion_finset hpw fun j _ ↦ measurableSet_segSlice x y (R j)]
  have hle1 : volume.real (⋃ j ∈ J, segSlice x y (R j)) ≤ 1 := by
    have hsub : (⋃ j ∈ J, segSlice x y (R j)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.iUnion₂_subset fun _ _ _ ht ↦ ht.1
    have hle : volume (⋃ j ∈ J, segSlice x y (R j)) ≤ volume (Set.Icc (0 : ℝ) 1) :=
      measure_mono hsub
    have hvol1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [hvol1] using hle)
  rw [hsum_eq]
  nlinarith [dist_nonneg (x := x) (y := y)]

private theorem Rect.halfOpen_convex {R : Rect} {a b : Plane} (ha : a ∈ R.halfOpen)
    (hb : b ∈ R.halfOpen) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u • a + v • b ∈ R.halfOpen := by
  rw [Rect.mem_halfOpen_iff] at ha hb ⊢
  have hcoord : ∀ (i : Fin 2) (lo hi : ℝ),
      a i ∈ Set.Ico lo hi → b i ∈ Set.Ico lo hi → (u • a + v • b) i ∈ Set.Ico lo hi := by
    intro i lo hi hai hbi
    change u * a i + v * b i ∈ Set.Ico lo hi
    refine ⟨?_, ?_⟩
    · have h1 : (u + v) * lo ≤ u * a i + v * b i := by nlinarith [hai.1, hbi.1]
      rwa [huv, one_mul] at h1
    · by_cases hu0 : u = 0
      · have hv1 : v = 1 := by linarith
        rw [hu0, hv1]; linarith [hbi.2]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have h1 : u * a i + v * b i < (u + v) * hi := by nlinarith [hai.2, hbi.2]
        rwa [huv, one_mul] at h1
  exact ⟨hcoord 0 R.x0 (R.x0 + R.w) ha.1 hb.1, hcoord 1 R.y0 (R.y0 + R.h) ha.2 hb.2⟩

theorem segLenInHalfOpen_eq_dist_of_mem {R : Rect} {x y : Plane}
    (hx : x ∈ R.halfOpen) (hy : y ∈ R.halfOpen) : segLenInHalfOpen x y R = dist x y := by
  unfold segLenInHalfOpen
  have hset : segSlice x y R = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [segSlice, Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
    rintro ⟨ht0, ht1⟩
    exact R.halfOpen_convex hx hy (by linarith) ht0 (by ring)
  rw [hset, Measure.real, Real.volume_Icc]
  simp

/-- Exiting segment from `x ∈ R.halfOpen` to `y ∉ R.halfOpen` hits `∂R` at distance
`segLenInHalfOpen x y R` from `x`. -/
theorem exists_exit_portal {R : Rect} {x y : Plane} (hx : x ∈ R.halfOpen) (hy : y ∉ R.halfOpen) :
    ∃ q : Plane, R.OnBoundary q ∧ dist x q = segLenInHalfOpen x y R := by
  let S := segSlice x y R
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa using hx
  have hbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  set tstar := sSup S
  have ht0 : 0 ≤ tstar := le_csSup hbdd h0S
  have ht1 : tstar ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
  have hIco : Set.Ico 0 tstar ⊆ S := by
    intro t ⟨ht_lo, ht_lt⟩
    obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht_lt
    have ht'pos : 0 < t' := lt_of_le_of_lt ht_lo htt'
    have hlam_nn : 0 ≤ t / t' := div_nonneg ht_lo (le_of_lt ht'pos)
    have hlam_le : t / t' ≤ 1 := (div_le_one ht'pos).mpr (le_of_lt htt')
    have hpt : (1 - t) • x + t • y =
        (1 - t / t') • x + (t / t') • ((1 - t') • x + t' • y) := by
      ext i
      change (1 - t) * x i + t * y i =
        (1 - t / t') * x i + (t / t') * ((1 - t') * x i + t' * y i)
      have hne : t' ≠ 0 := ne_of_gt ht'pos
      have : (t / t') * t' = t := div_mul_cancel₀ t hne
      calc (1 - t) * x i + t * y i
          = (1 - (t / t') * t') * x i + ((t / t') * t') * y i := by rw [this]
        _ = (1 - t / t') * x i + (t / t') * ((1 - t') * x i + t' * y i) := by ring
    refine ⟨⟨ht_lo, le_trans (le_of_lt ht_lt) ht1⟩, ?_⟩
    rw [hpt]
    exact R.halfOpen_convex hx ht'S.2 (by linarith) hlam_nn (by ring)
  have hIcc : S ⊆ Set.Icc 0 tstar := fun t ht ↦ ⟨ht.1.1, le_csSup hbdd ht⟩
  have hvol : volume.real S = tstar := by
    have hle1 : volume (Set.Ico 0 tstar) ≤ volume S := measure_mono hIco
    have hle2 : volume S ≤ volume (Set.Icc 0 tstar) := measure_mono hIcc
    have heq : volume S = ENNReal.ofReal tstar := by
      apply le_antisymm
      · simpa [Real.volume_Icc] using hle2
      · simpa [Real.volume_Ico] using hle1
    rw [Measure.real, heq, ENNReal.toReal_ofReal ht0]
  let q : Plane := (1 - tstar) • x + tstar • y
  have hdist_q : dist x q = segLenInHalfOpen x y R := by
    unfold segLenInHalfOpen
    rw [hvol, dist_eq_norm, dist_eq_norm]
    have hsub : x - q = (-tstar) • (y - x) := by
      ext i; change x i - ((1 - tstar) * x i + tstar * y i) = (-tstar) * (y i - x i); ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, norm_sub_rev, mul_comm]
  have hq_toSet : q ∈ R.toSet := by
    by_cases htzero : tstar = 0
    · have hqx : q = x := by simp [q, htzero]
      rw [hqx]; exact R.halfOpen_subset_toSet hx
    · have htpos : 0 < tstar := lt_of_le_of_ne ht0 (Ne.symm htzero)
      have hcoord_bounds : ∀ (i : Fin 2) (lo hi : ℝ),
          (∀ t ∈ Set.Ico 0 tstar, ((1 - t) • x + t • y) i ∈ Set.Ico lo hi) →
          q i ∈ Set.Icc lo hi := by
        intro i lo hi hmem
        have hval : ∀ t : ℝ, ((1 - t) • x + t • y) i = x i + t * (y i - x i) := fun t ↦ by
          change (1 - t) * x i + t * y i = x i + t * (y i - x i); ring
        have hqval : q i = x i + tstar * (y i - x i) := hval tstar
        have hclose : ∀ δ : ℝ, 0 < δ →
            ∃ t ∈ Set.Ico 0 tstar, |((1 - t) • x + t • y) i - q i| ≤ δ := by
          intro δ hδ
          set M := 1 + |y i - x i|
          have hMpos : 0 < M := by positivity
          set ε := min (tstar / 2) (δ / M)
          have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ hMpos)
          refine ⟨tstar - ε, ⟨by linarith [min_le_left (tstar / 2) (δ / M)], by linarith⟩, ?_⟩
          rw [hval, hqval, show x i + (tstar - ε) * (y i - x i) - (x i + tstar * (y i - x i)) =
            -(ε * (y i - x i)) by ring, abs_neg, abs_mul, abs_of_pos hε_pos]
          have hεM : ε * M ≤ δ :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hMpos)).trans
              (by rw [div_mul_cancel₀ _ hMpos.ne'])
          nlinarith [abs_nonneg (y i - x i)]
        constructor
        · by_contra hlt; push Not at hlt
          obtain ⟨t, ht, hdiff⟩ := hclose ((lo - q i) / 2) (by linarith)
          linarith [(hmem t ht).1, (abs_le.mp hdiff).2]
        · by_contra hgt; push Not at hgt
          obtain ⟨t, ht, hdiff⟩ := hclose ((q i - hi) / 2) (by linarith)
          linarith [(hmem t ht).2, (abs_le.mp hdiff).1]
      rw [Rect.mem_toSet_iff]
      exact ⟨hcoord_bounds 0 R.x0 (R.x0 + R.w) fun t ht ↦ (R.mem_halfOpen_iff.mp (hIco ht).2).1,
        hcoord_bounds 1 R.y0 (R.y0 + R.h) fun t ht ↦ (R.mem_halfOpen_iff.mp (hIco ht).2).2⟩
  have hq_bd : q 0 = R.x0 ∨ q 0 = R.x0 + R.w ∨ q 1 = R.y0 ∨ q 1 = R.y0 + R.h := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hnot
    have hq_c := R.mem_toSet_iff.mp hq_toSet
    have hlt0 : R.x0 < q 0 ∧ q 0 < R.x0 + R.w :=
      ⟨lt_of_le_of_ne hq_c.1.1 (Ne.symm hne1), lt_of_le_of_ne hq_c.1.2 hne2⟩
    have hlt1 : R.y0 < q 1 ∧ q 1 < R.y0 + R.h :=
      ⟨lt_of_le_of_ne hq_c.2.1 (Ne.symm hne3), lt_of_le_of_ne hq_c.2.2 hne4⟩
    by_cases hteq1 : tstar = 1
    · have hqy : q = y := by simp [q, hteq1]
      rw [hqy] at hlt0 hlt1
      exact hy (R.mem_halfOpen_iff.mpr ⟨⟨le_of_lt hlt0.1, hlt0.2⟩, ⟨le_of_lt hlt1.1, hlt1.2⟩⟩)
    · have ht_lt1 : tstar < 1 := lt_of_le_of_ne ht1 hteq1
      set margin := min (min (q 0 - R.x0) (R.x0 + R.w - q 0))
        (min (q 1 - R.y0) (R.y0 + R.h - q 1))
      have hmarg : 0 < margin :=
        lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      set M := 1 + |y 0 - x 0| + |y 1 - x 1|
      have hM_pos : 0 < M := by positivity
      set δ := min ((1 - tstar) / 2) (margin / (2 * M))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hmarg (by positivity))
      have hδM : δ * M ≤ margin / 2 := by
        have hle := min_le_right ((1 - tstar) / 2) (margin / (2 * M))
        calc δ * M ≤ (margin / (2 * M)) * M := mul_le_mul_of_nonneg_right hle (le_of_lt hM_pos)
          _ = margin / 2 := by
            rw [div_mul_eq_mul_div, mul_comm margin M, show 2 * M = M * 2 by ring,
              mul_div_mul_left _ _ hM_pos.ne']
      have hmem_δ : tstar + δ ∈ S := by
        refine ⟨⟨by linarith, by linarith [min_le_left ((1 - tstar) / 2) (margin / (2 * M))]⟩, ?_⟩
        have hshift : ∀ i : Fin 2, ((1 - (tstar + δ)) • x + (tstar + δ) • y) i =
            q i + δ * (y i - x i) := fun i ↦ by
          change (1 - (tstar + δ)) * x i + (tstar + δ) * y i =
            ((1 - tstar) * x i + tstar * y i) + δ * (y i - x i); ring
        have hstep0 : |δ * (y 0 - x 0)| ≤ margin / 2 := by
          rw [abs_mul, abs_of_pos hδ_pos]
          have : |y 0 - x 0| ≤ M := by linarith [abs_nonneg (y 1 - x 1)]
          nlinarith
        have hstep1 : |δ * (y 1 - x 1)| ≤ margin / 2 := by
          rw [abs_mul, abs_of_pos hδ_pos]
          have : |y 1 - x 1| ≤ M := by linarith [abs_nonneg (y 0 - x 0)]
          nlinarith
        have hm0l : margin ≤ q 0 - R.x0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hm0r : margin ≤ R.x0 + R.w - q 0 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hm1l : margin ≤ q 1 - R.y0 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm1r : margin ≤ R.y0 + R.h - q 1 := le_trans (min_le_right _ _) (min_le_right _ _)
        rw [Rect.mem_halfOpen_iff, hshift 0, hshift 1]
        exact ⟨⟨by linarith [(abs_le.mp hstep0).1], by linarith [(abs_le.mp hstep0).2]⟩,
          ⟨by linarith [(abs_le.mp hstep1).1], by linarith [(abs_le.mp hstep1).2]⟩⟩
      linarith [le_csSup hbdd hmem_δ]
  exact ⟨q, ⟨hq_toSet, hq_bd⟩, hdist_q⟩

/-- Entering segment from `x ∉ R.halfOpen` to `y ∈ R.halfOpen` hits `∂R` at distance
`segLenInHalfOpen x y R` from `y`. -/
theorem exists_entry_portal {R : Rect} {x y : Plane} (hx : x ∉ R.halfOpen) (hy : y ∈ R.halfOpen) :
    ∃ q : Plane, R.OnBoundary q ∧ dist q y = segLenInHalfOpen x y R := by
  obtain ⟨q, hq, hdist⟩ := exists_exit_portal hy hx
  exact ⟨q, hq, by rw [dist_comm, hdist, segLenInHalfOpen_comm]⟩

end SegmentSlice

end Papers.arxiv_2109_06958
