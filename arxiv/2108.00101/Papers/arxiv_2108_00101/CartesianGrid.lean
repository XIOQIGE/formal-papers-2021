module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.Polyomino
public import Papers.arxiv_2108_00101.Defs

import PaperLib.Probability.Percolation.PlanarDuality
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# The Pyro Game on the Infinite Cartesian Grid

Formalizes Section `sec:pyroCart` of Messinger–Yarnell (`arXiv:2108.00101`, `NewFFandPyro.tex`
lines 126–184): the defensive cap `T_cart`, threat sets `threatSet`, threat-set centers
`threatCenterSet`, closest-to-center selection `closestToCenter`, the one-firefighter strategy
`cartPyroStrategy`, containment inside radius `47` on both
`SimpleGraph.intLatticeGraph 2` and `Combinatorics.Grid.gridGraphZ2`, the distance-`7`
conjecture `cartesianPyroSevenConjecture`, and the 3-dimensional minimum-firefighter open problem
`minFirefightersCart3D` with bounds `1 ≤ minFirefightersCart3D ≤ 6`.

## Main declarations

- `Papers.arxiv_2108_00101.T_cart`: the `44`-vertex defensive cap on the $\ell_1$-sphere of
  radius `48` around the origin.
- `Papers.arxiv_2108_00101.threatSet`, `Papers.arxiv_2108_00101.threatCenterSet`,
  `Papers.arxiv_2108_00101.closestToCenter`: threat sets on $D_{48}$, median-$x$-coordinate
  centers, and closest-to-center vertex selection.
- `Papers.arxiv_2108_00101.cartPyroStrategy`: the one-firefighter Cartesian-grid strategy.
- `Papers.arxiv_2108_00101.cartPyroStrategy_avoids_sphere48`,
  `Papers.arxiv_2108_00101.pyroContained_intLattice2_one`,
  `Papers.arxiv_2108_00101.pyroContained_gridGraphZ2_one`: containment of the `1`-Pyro game
  inside the $\ell_1$ ball of radius `47` on the infinite 2D Cartesian grid.
- `Papers.arxiv_2108_00101.cartesianPyroSevenConjecture`,
  `Papers.arxiv_2108_00101.pyroCanContain_of_cartesianPyroSevenConjecture`: the distance-`7`
  Cartesian-grid conjecture and its implication of containment.
- `Papers.arxiv_2108_00101.minFirefightersCart3D`,
  `Papers.arxiv_2108_00101.minFirefightersCart3D_mem`,
  `Papers.arxiv_2108_00101.one_le_minFirefightersCart3D`,
  `Papers.arxiv_2108_00101.minFirefightersCart3D_le_six`: minimum number of firefighters for
  the 3D Cartesian grid and the bounds `1 ≤ f ≤ 6`.

## Source correspondence

- `NewFFandPyro.tex`:
  - Lines 133–145: `T_cart`, `threatSet`, `threatCenterSet`, `closestToCenter`
  - `\label{alg:Cart}` (lines 147–159): `cartPyroStrategy`
  - Theorem (lines 161–175): `cartPyroStrategy_avoids_sphere48`,
    `pyroContained_intLattice2_one`, `pyroContained_gridGraphZ2_one`
  - Conjecture (line 179): `cartesianPyroSevenConjecture`
  - `\label{thm:3d}` (lines 182–184): `minFirefightersCart3D`,
    `one_le_minFirefightersCart3D`, `minFirefightersCart3D_le_six`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_00101

open Combinatorics.Grid SimpleGraph

section Lattice2DHelpers

private lemma intL1Norm_pt2 (x y : ℤ) : intL1Norm (pt2 x y) = x.natAbs + y.natAbs := by
  rw [intL1Norm_def, Fin.sum_univ_two, pt2_zero, pt2_one]

private lemma intL1Dist_pt2 (x₁ y₁ x₂ y₂ : ℤ) :
    intL1Dist (pt2 x₁ y₁) (pt2 x₂ y₂) = (x₁ - x₂).natAbs + (y₁ - y₂).natAbs := by
  rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  simp only [Pi.sub_apply, pt2_zero, pt2_one]

private lemma mem_intL1Sphere_pt2 {m : ℕ} {x y : ℤ} :
    pt2 x y ∈ intL1Sphere (0 : Fin 2 → ℤ) m ↔ x.natAbs + y.natAbs = m := by
  rw [mem_intL1Sphere, intL1Dist_zero_left, intL1Norm_pt2]

private lemma intL1Norm_le_of_mem_playPyro_burned {d k : ℕ}
    (σ : PyroFFStrategy (intLatticeGraph d) k) (τ : PyroAdvStrategy (intLatticeGraph d))
    {n : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ (playPyro (intLatticeGraph d) k 0 σ τ n).burned) :
    intL1Norm v ≤ n := by
  obtain ⟨w, hw⟩ := exists_walk_le_of_mem_playPyro_burned (intLatticeGraph d) k 0 σ τ hv
  have hdist := intL1Dist_le_walk_length w
  rw [intL1Dist_zero_left] at hdist
  exact hdist.trans hw

private lemma intL1Norm_eq_succ_or_pred_of_adj {d : ℕ} {x y : Fin d → ℤ}
    (hadj : (intLatticeGraph d).Adj x y) :
    intL1Norm x = intL1Norm y + 1 ∨ intL1Norm y = intL1Norm x + 1 := by
  have h := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hadj
  rw [intL1Dist_zero_left, intL1Dist_zero_left, abs_eq (by positivity)] at h
  omega

private lemma coord_natAbs_sub_le_of_intL1Dist {u w : Fin 2 → ℤ} :
    (u 0 - w 0).natAbs + (u 1 - w 1).natAbs = intL1Dist u w := by
  have h := intL1Dist_pt2 (u 0) (u 1) (w 0) (w 1)
  rwa [pt2_eta u, pt2_eta w] at h

end Lattice2DHelpers

/-- The `44`-vertex defensive cap `T` on the $\ell_1$-sphere $D_{48}$ around `(0, 0)` on the
2-dimensional integer lattice. -/
def T_cart : Finset (Fin 2 → ℤ) :=
  (intL1Sphere (0 : Fin 2 → ℤ) 48).filter fun w ↦
    ((-5 ≤ w 0 ∧ w 0 ≤ 5) ∧ ((43 ≤ w 1 ∧ w 1 ≤ 48) ∨ (-48 ≤ w 1 ∧ w 1 ≤ -43))) ∨
    ((-5 ≤ w 1 ∧ w 1 ≤ 5) ∧ ((43 ≤ w 0 ∧ w 0 ≤ 48) ∨ (-48 ≤ w 0 ∧ w 0 ≤ -43)))

/-- Definitional unfolding of `T_cart`. -/
lemma T_cart_def :
    T_cart = (intL1Sphere (0 : Fin 2 → ℤ) 48).filter fun w ↦
      ((-5 ≤ w 0 ∧ w 0 ≤ 5) ∧ ((43 ≤ w 1 ∧ w 1 ≤ 48) ∨ (-48 ≤ w 1 ∧ w 1 ≤ -43))) ∨
      ((-5 ≤ w 1 ∧ w 1 ≤ 5) ∧ ((43 ≤ w 0 ∧ w 0 ≤ 48) ∨ (-48 ≤ w 0 ∧ w 0 ≤ -43))) := by rfl

/-- Membership characterization of `T_cart` in terms of $\ell_1$ norm and small coordinates. -/
lemma mem_T_cart_iff {w : Fin 2 → ℤ} :
    w ∈ T_cart ↔ intL1Norm w = 48 ∧ ((w 0).natAbs ≤ 5 ∨ (w 1).natAbs ≤ 5) := by
  rw [← pt2_eta w, T_cart_def, Finset.mem_filter, mem_intL1Sphere_pt2, intL1Norm_pt2]
  simp only [pt2_zero, pt2_one]
  omega

attribute [local irreducible] T_cart

private def cartCapTop : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-5 : ℤ) 5).image fun x ↦ pt2 x (48 - (x.natAbs : ℤ))

private def cartCapBot : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-5 : ℤ) 5).image fun x ↦ pt2 x (-(48 - (x.natAbs : ℤ)))

private def cartCapRight : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-5 : ℤ) 5).image fun y ↦ pt2 (48 - (y.natAbs : ℤ)) y

private def cartCapLeft : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-5 : ℤ) 5).image fun y ↦ pt2 (-(48 - (y.natAbs : ℤ))) y

private lemma T_cart_eq_caps :
    T_cart = cartCapTop ∪ cartCapBot ∪ cartCapRight ∪ cartCapLeft := by
  ext w
  rw [← pt2_eta w, mem_T_cart_iff, intL1Norm_pt2]
  simp only [Finset.mem_union, cartCapTop, cartCapBot, cartCapRight, cartCapLeft,
    Finset.mem_image, Finset.mem_Icc, pt2_inj, pt2_zero, pt2_one]
  constructor
  · rintro ⟨hnorm, hx | hy⟩
    · rcases Int.natAbs_eq (w 1) with hpos | hneg
      · left; left; left; exact ⟨w 0, ⟨by omega, by omega⟩, rfl, by omega⟩
      · left; left; right; exact ⟨w 0, ⟨by omega, by omega⟩, rfl, by omega⟩
    · rcases Int.natAbs_eq (w 0) with hpos | hneg
      · left; right; exact ⟨w 1, ⟨by omega, by omega⟩, by omega, rfl⟩
      · right; exact ⟨w 1, ⟨by omega, by omega⟩, by omega, rfl⟩
  · rintro (((⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) | ⟨y, hy, heq⟩) | ⟨y, hy, heq⟩) <;>
      · obtain ⟨h0, h1⟩ := heq
        rw [← h0, ← h1]
        exact ⟨by omega, by omega⟩

/-- The defensive cap `T_cart` has exactly `44` vertices. -/
theorem T_cart_card : T_cart.card = 44 := by
  rw [T_cart_eq_caps]
  have hIcc : (Finset.Icc (-5 : ℤ) 5).card = 11 := by rw [Int.card_Icc]; omega
  have htop : cartCapTop.card = 11 := by
    rw [cartCapTop, Finset.card_image_of_injective _ fun _ _ h ↦ (pt2_inj.mp h).1, hIcc]
  have hbot : cartCapBot.card = 11 := by
    rw [cartCapBot, Finset.card_image_of_injective _ fun _ _ h ↦ (pt2_inj.mp h).1, hIcc]
  have hright : cartCapRight.card = 11 := by
    rw [cartCapRight, Finset.card_image_of_injective _ fun _ _ h ↦ (pt2_inj.mp h).2, hIcc]
  have hleft : cartCapLeft.card = 11 := by
    rw [cartCapLeft, Finset.card_image_of_injective _ fun _ _ h ↦ (pt2_inj.mp h).2, hIcc]
  have d1 : Disjoint cartCapTop cartCapBot := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    simp only [cartCapTop, cartCapBot, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨x₁, hx₁, rfl⟩
    rcases h2 with ⟨x₂, hx₂, heq⟩
    have := (pt2_inj.mp heq).2
    omega
  have d2 : Disjoint (cartCapTop ∪ cartCapBot) cartCapRight :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [Finset.mem_union, cartCapTop, cartCapBot, cartCapRight, Finset.mem_image,
        Finset.mem_Icc] at h1 h2
      rcases h2 with ⟨y, hy, rfl⟩
      rcases h1 with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩ <;>
        · have h0 := (pt2_inj.mp heq).1; have h1' := (pt2_inj.mp heq).2; omega
  have d3 : Disjoint (cartCapTop ∪ cartCapBot ∪ cartCapRight) cartCapLeft :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [Finset.mem_union, cartCapTop, cartCapBot, cartCapRight, cartCapLeft,
        Finset.mem_image, Finset.mem_Icc] at h1 h2
      rcases h2 with ⟨y, hy, rfl⟩
      rcases h1 with (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) | ⟨y', hy', heq⟩ <;>
        · have h0 := (pt2_inj.mp heq).1; have h1' := (pt2_inj.mp heq).2; omega
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, htop, hbot, hright, hleft]

/-- The threat set `Th(u)` of a lattice vertex `u`: the set of vertices on $D_{48}$ at minimum
$\ell_1$-distance `((48 : ℤ) - (intL1Norm u : ℤ)).natAbs` from `u` (which equals `48 - intL1Norm u`
whenever `intL1Norm u ≤ 48`). -/
def threatSet (u : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  (intL1Sphere (0 : Fin 2 → ℤ) 48).filter fun w ↦
    intL1Dist u w = ((48 : ℤ) - (intL1Norm u : ℤ)).natAbs

/-- Definitional unfolding of `threatSet`. -/
lemma threatSet_def (u : Fin 2 → ℤ) :
    threatSet u = (intL1Sphere (0 : Fin 2 → ℤ) 48).filter fun w ↦
      intL1Dist u w = ((48 : ℤ) - (intL1Norm u : ℤ)).natAbs := by rfl

@[simp] lemma mem_threatSet_iff {u w : Fin 2 → ℤ} :
    w ∈ threatSet u ↔
      intL1Norm w = 48 ∧ intL1Dist u w = ((48 : ℤ) - (intL1Norm u : ℤ)).natAbs := by
  rw [threatSet_def, Finset.mem_filter, mem_intL1Sphere, intL1Dist_zero_left]

lemma mem_threatSet_iff_of_le {u w : Fin 2 → ℤ} (hu : intL1Norm u ≤ 48) :
    w ∈ threatSet u ↔ intL1Norm w = 48 ∧ intL1Dist u w = 48 - intL1Norm u := by
  rw [mem_threatSet_iff]
  have hsub : ((48 : ℤ) - (intL1Norm u : ℤ)).natAbs = 48 - intL1Norm u := by omega
  rw [hsub]

attribute [local irreducible] threatSet

/-- The center set of `threatSet u`: the vertices in `threatSet u` having a median
$x$-coordinate among the distinct $x$-coordinates of `threatSet u`. -/
def threatCenterSet (u : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let xs := (threatSet u).image (· 0)
  (threatSet u).filter fun w ↦
    (xs.filter (· < w 0)).card = (xs.card - 1) / 2 ∨
    (xs.filter (· < w 0)).card = xs.card / 2

/-- Definitional unfolding of `threatCenterSet`. -/
lemma threatCenterSet_def (u : Fin 2 → ℤ) :
    threatCenterSet u =
      let xs := (threatSet u).image (· 0)
      (threatSet u).filter fun w ↦
        (xs.filter (· < w 0)).card = (xs.card - 1) / 2 ∨
        (xs.filter (· < w 0)).card = xs.card / 2 := by rfl

private lemma threatCenterSet_subset_threatSet (u : Fin 2 → ℤ) :
    threatCenterSet u ⊆ threatSet u :=
  Finset.filter_subset _ _

attribute [local irreducible] threatCenterSet

private noncomputable def centerDist (u w : Fin 2 → ℤ) : ℕ :=
  if h : (threatCenterSet u).Nonempty then
    (threatCenterSet u).inf' h (fun c ↦ intL1Dist w c)
  else 0

private lemma centerDist_eq_zero_of_mem {u w : Fin 2 → ℤ} (hw : w ∈ threatCenterSet u) :
    centerDist u w = 0 := by
  have hne : (threatCenterSet u).Nonempty := ⟨w, hw⟩
  simp only [centerDist, hne, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero
    ((Finset.inf'_le (f := fun c ↦ intL1Dist w c) hw).trans (intL1Dist_self w).le)

private lemma centerDist_pos_of_notMem {u w : Fin 2 → ℤ} (hne : (threatCenterSet u).Nonempty)
    (hw : w ∉ threatCenterSet u) : 0 < centerDist u w := by
  simp only [centerDist, hne, ↓reduceDIte]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun c ↦ intL1Dist w c)
  rw [hmin]
  have hne_wc : w ≠ c := fun heq ↦ hw (heq ▸ hc)
  exact Nat.pos_of_ne_zero fun h0 ↦ hne_wc (intL1Dist_eq_zero_iff.mp h0)

private noncomputable def availSet (S : Finset (Fin 2 → ℤ))
    (s : PyroState (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) :=
  @Finset.filter _ (fun w ↦ w ∉ s.burned ∧ w ∉ s.prot) (Classical.decPred _) S

private lemma mem_availSet {S : Finset (Fin 2 → ℤ)} {s : PyroState (Fin 2 → ℤ)}
    {w : Fin 2 → ℤ} :
    w ∈ availSet S s ↔ w ∈ S ∧ w ∉ s.burned ∧ w ∉ s.prot := by
  simp [availSet]

attribute [local irreducible] availSet

private def sphere48 : Finset (Fin 2 → ℤ) := intL1Sphere (0 : Fin 2 → ℤ) 48

attribute [local irreducible] sphere48

private noncomputable def pickUnprotectedD48 (s : PyroState (Fin 2 → ℤ)) :
    Finset (Fin 2 → ℤ) :=
  let d48 := availSet sphere48 s
  if h48 : d48.Nonempty then {h48.choose} else ∅

private lemma pickUnprotectedD48_card_le (s : PyroState (Fin 2 → ℤ)) :
    (pickUnprotectedD48 s).card ≤ 1 := by
  dsimp only [pickUnprotectedD48]
  split_ifs <;> simp

private lemma pickUnprotectedD48_unburned (s : PyroState (Fin 2 → ℤ)) :
    ∀ v ∈ pickUnprotectedD48 s, v ∉ s.burned := by
  intro v hv
  dsimp only [pickUnprotectedD48] at hv
  split_ifs at hv with h48
  · rw [Finset.mem_singleton.mp hv]
    exact (mem_availSet.mp h48.choose_spec).2.1
  · simp at hv

private noncomputable def bestClosest (u : Fin 2 → ℤ) (s : PyroState (Fin 2 → ℤ))
    (h : (availSet (threatSet u) s).Nonempty) : Finset (Fin 2 → ℤ) :=
  (availSet (threatSet u) s).filter fun w ↦
    centerDist u w = (availSet (threatSet u) s).inf' h (centerDist u)

private lemma bestClosest_nonempty (u : Fin 2 → ℤ) (s : PyroState (Fin 2 → ℤ))
    (h : (availSet (threatSet u) s).Nonempty) : (bestClosest u s h).Nonempty := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_mem_eq_inf' h (centerDist u)
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, hmin.symm⟩⟩

/-- Given a threatened vertex `u`, selects an unprotected unburned vertex of `threatSet u`
closest to `threatCenterSet u` (falling back to an unprotected unburned vertex of $D_{48}$ if
all of `threatSet u` is already protected or burned). -/
noncomputable def closestToCenter (u : Fin 2 → ℤ) (s : PyroState (Fin 2 → ℤ)) :
    Finset (Fin 2 → ℤ) :=
  if h : (availSet (threatSet u) s).Nonempty then
    {(bestClosest_nonempty u s h).choose}
  else
    pickUnprotectedD48 s

/-- `closestToCenter` always selects at most one vertex. -/
lemma closestToCenter_card_le (u : Fin 2 → ℤ) (s : PyroState (Fin 2 → ℤ)) :
    (closestToCenter u s).card ≤ 1 := by
  dsimp only [closestToCenter]
  split_ifs
  · simp
  · exact pickUnprotectedD48_card_le s

/-- Every vertex chosen by `closestToCenter` is unburned. -/
lemma closestToCenter_unburned (u : Fin 2 → ℤ) (s : PyroState (Fin 2 → ℤ)) :
    ∀ v ∈ closestToCenter u s, v ∉ s.burned := by
  intro v hv
  dsimp only [closestToCenter] at hv
  split_ifs at hv with h
  · rw [Finset.mem_singleton.mp hv]
    have hspec := (bestClosest_nonempty u s h).choose_spec
    exact (mem_availSet.mp (Finset.mem_filter.mp hspec).1).2.1
  · exact pickUnprotectedD48_unburned s v hv

private lemma closestToCenter_subset_threatSet_of_nonempty {u : Fin 2 → ℤ}
    {s : PyroState (Fin 2 → ℤ)} (h : (availSet (threatSet u) s).Nonempty) :
    ∃ w ∈ threatSet u, w ∉ s.burned ∧ w ∉ s.prot ∧ closestToCenter u s = {w} := by
  dsimp only [closestToCenter]
  simp only [h, ↓reduceDIte]
  have hspec := (bestClosest_nonempty u s h).choose_spec
  have hc := mem_availSet.mp (Finset.mem_filter.mp hspec).1
  exact ⟨(bestClosest_nonempty u s h).choose, hc.1, hc.2.1, hc.2.2, rfl⟩

private lemma closestToCenter_mem_threatCenterSet {u : Fin 2 → ℤ}
    {s : PyroState (Fin 2 → ℤ)} {c₀ : Fin 2 → ℤ}
    (hc₀ : c₀ ∈ threatCenterSet u) (hc₀_th : c₀ ∈ threatSet u)
    (hc₀_unb : c₀ ∉ s.burned) (hc₀_unp : c₀ ∉ s.prot) :
    ∃ c ∈ threatCenterSet u, c ∉ s.prot ∧ closestToCenter u s = {c} := by
  have hav : (availSet (threatSet u) s).Nonempty :=
    ⟨c₀, mem_availSet.mpr ⟨hc₀_th, hc₀_unb, hc₀_unp⟩⟩
  dsimp only [closestToCenter]
  simp only [hav, ↓reduceDIte]
  have hspec := Finset.mem_filter.mp (bestClosest_nonempty u s hav).choose_spec
  have hle : (availSet (threatSet u) s).inf' hav (centerDist u) ≤ centerDist u c₀ :=
    Finset.inf'_le (f := centerDist u) (mem_availSet.mpr ⟨hc₀_th, hc₀_unb, hc₀_unp⟩)
  rw [centerDist_eq_zero_of_mem hc₀] at hle
  have hzero : centerDist u (bestClosest_nonempty u s hav).choose = 0 := by
    rw [hspec.2]; exact Nat.eq_zero_of_le_zero hle
  have hcent : (bestClosest_nonempty u s hav).choose ∈ threatCenterSet u := by
    by_contra hnot
    have hpos := centerDist_pos_of_notMem ⟨c₀, hc₀⟩ hnot
    omega
  exact ⟨(bestClosest_nonempty u s hav).choose, hcent, (mem_availSet.mp hspec.1).2.2, rfl⟩

private lemma threatSet_subset_prot_union_closestToCenter {u : Fin 2 → ℤ}
    {s : PyroState (Fin 2 → ℤ)} (hunb : ∀ w ∈ threatSet u, w ∉ s.burned)
    (hcard : ((threatSet u : Set (Fin 2 → ℤ)) \ s.prot).ncard ≤ 1) :
    (threatSet u : Set (Fin 2 → ℤ)) ⊆ s.prot ∪ (closestToCenter u s : Set (Fin 2 → ℤ)) := by
  intro w hw
  by_cases hprot : w ∈ s.prot
  · exact Or.inl hprot
  · have hav : (availSet (threatSet u) s).Nonempty :=
      ⟨w, mem_availSet.mpr ⟨hw, hunb w hw, hprot⟩⟩
    obtain ⟨w', hw'_th, _, hw'_unp, hclo⟩ := closestToCenter_subset_threatSet_of_nonempty hav
    have hw_diff : w ∈ (threatSet u : Set (Fin 2 → ℤ)) \ s.prot := ⟨hw, hprot⟩
    have hw'_diff : w' ∈ (threatSet u : Set (Fin 2 → ℤ)) \ s.prot := ⟨hw'_th, hw'_unp⟩
    have hfin : ((threatSet u : Set (Fin 2 → ℤ)) \ s.prot).Finite :=
      (Finset.finite_toSet _).sdiff
    have heq : w = w' := (Set.ncard_le_one_iff hfin).mp hcard hw_diff hw'_diff
    rw [heq, hclo]
    exact Or.inr (Finset.mem_singleton_self w')

section QuadrantGeometry

private def signDir (z : ℤ) : ℤ := if 0 < z then 1 else -1

private lemma mem_threatSet_quadrant_iff {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : x.natAbs + y.natAbs < 48) {w : Fin 2 → ℤ} :
    w ∈ threatSet (pt2 x y) ↔
      ∃ k : ℕ, k ≤ 48 - (x.natAbs + y.natAbs) ∧
        w = pt2 (x + (k : ℤ) * signDir x)
          (y + ((48 - (x.natAbs + y.natAbs) - k : ℕ) : ℤ) * signDir y) := by
  rw [← pt2_eta w, mem_threatSet_iff_of_le (by rw [intL1Norm_pt2]; omega), intL1Norm_pt2,
    intL1Dist_pt2, intL1Norm_pt2]
  dsimp only [signDir]
  constructor
  · rintro ⟨hnorm, hdist⟩
    refine ⟨(w 0 - x).natAbs, by omega, pt2_inj.mpr ?_⟩
    split_ifs <;> omega
  · rintro ⟨k, hk, heq⟩
    obtain ⟨hw0, hw1⟩ := pt2_inj.mp heq
    rw [hw0, hw1]
    split_ifs <;> omega

private lemma image_fst_threatSet_quadrant_pos {x y : ℤ} (hx : 0 < x) (hy : y ≠ 0)
    (hm : x.natAbs + y.natAbs < 48) :
    (threatSet (pt2 x y)).image (· 0) =
      Finset.Icc x (x + ((48 - (x.natAbs + y.natAbs) : ℕ) : ℤ)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, heq⟩ := (mem_threatSet_quadrant_iff (by omega) hy hm).mp hw
    have hw0 := congrArg (· 0) heq
    simp only [signDir, hx, ↓reduceIte, pt2_zero] at hw0
    omega
  · rintro ⟨hz1, hz2⟩
    refine ⟨pt2 (x + ((z - x).natAbs : ℤ) * signDir x)
      (y + ((48 - (x.natAbs + y.natAbs) - (z - x).natAbs : ℕ) : ℤ) * signDir y),
      (mem_threatSet_quadrant_iff (by omega) hy hm).mpr
        ⟨(z - x).natAbs, by omega, rfl⟩, ?_⟩
    simp only [signDir, hx, ↓reduceIte, pt2_zero]
    omega

private lemma image_fst_threatSet_quadrant_neg {x y : ℤ} (hx : x < 0) (hy : y ≠ 0)
    (hm : x.natAbs + y.natAbs < 48) :
    (threatSet (pt2 x y)).image (· 0) =
      Finset.Icc (x - ((48 - (x.natAbs + y.natAbs) : ℕ) : ℤ)) x := by
  have hx' : ¬ 0 < x := by omega
  ext z
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, heq⟩ := (mem_threatSet_quadrant_iff (by omega) hy hm).mp hw
    have hw0 := congrArg (· 0) heq
    simp only [signDir, hx', ↓reduceIte, pt2_zero] at hw0
    omega
  · rintro ⟨hz1, hz2⟩
    refine ⟨pt2 (x + ((x - z).natAbs : ℤ) * signDir x)
      (y + ((48 - (x.natAbs + y.natAbs) - (x - z).natAbs : ℕ) : ℤ) * signDir y),
      (mem_threatSet_quadrant_iff (by omega) hy hm).mpr
        ⟨(x - z).natAbs, by omega, rfl⟩, ?_⟩
    simp only [signDir, hx', ↓reduceIte, pt2_zero]
    omega

private lemma mem_threatCenterSet_quadrant_iff {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : x.natAbs + y.natAbs < 48) {w : Fin 2 → ℤ} :
    w ∈ threatCenterSet (pt2 x y) ↔
      ∃ k : ℕ, k ≤ 48 - (x.natAbs + y.natAbs) ∧
        (k = (48 - (x.natAbs + y.natAbs)) / 2 ∨
          k = (48 - (x.natAbs + y.natAbs) + 1) / 2) ∧
        w = pt2 (x + (k : ℤ) * signDir x)
          (y + ((48 - (x.natAbs + y.natAbs) - k : ℕ) : ℤ) * signDir y) := by
  set d := 48 - (x.natAbs + y.natAbs)
  rw [threatCenterSet_def, Finset.mem_filter, mem_threatSet_quadrant_iff hx hy hm]
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · have hnot : ¬ 0 < x := by omega
    have himg := image_fst_threatSet_quadrant_neg hxn hy hm
    rw [himg]
    have hcard : (Finset.Icc (x - (d : ℤ)) x).card = d + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcard]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hrank⟩
      have hfilt : (Finset.Icc (x - (d : ℤ)) x).filter
          (· < (pt2 (x + (k : ℤ) * signDir x)
            (y + ((d - k : ℕ) : ℤ) * signDir y)) 0) =
          Finset.Ico (x - (d : ℤ)) (x - (k : ℤ)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, pt2_zero, signDir,
          hnot, ↓reduceIte]
        omega
      rw [hfilt, Int.card_Ico] at hrank
      refine ⟨k, hk, ?_, rfl⟩
      omega
    · rintro ⟨k, hk, hkmed, rfl⟩
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      have hfilt : (Finset.Icc (x - (d : ℤ)) x).filter
          (· < (pt2 (x + (k : ℤ) * signDir x)
            (y + ((d - k : ℕ) : ℤ) * signDir y)) 0) =
          Finset.Ico (x - (d : ℤ)) (x - (k : ℤ)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, pt2_zero, signDir,
          hnot, ↓reduceIte]
        omega
      rw [hfilt, Int.card_Ico]
      omega
  · have himg := image_fst_threatSet_quadrant_pos hxp hy hm
    rw [himg]
    have hcard : (Finset.Icc x (x + (d : ℤ))).card = d + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcard]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hrank⟩
      have hfilt : (Finset.Icc x (x + (d : ℤ))).filter
          (· < (pt2 (x + (k : ℤ) * signDir x)
            (y + ((d - k : ℕ) : ℤ) * signDir y)) 0) =
          Finset.Ico x (x + (k : ℤ)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, pt2_zero, signDir,
          hxp, ↓reduceIte]
        omega
      rw [hfilt, Int.card_Ico] at hrank
      refine ⟨k, hk, ?_, rfl⟩
      omega
    · rintro ⟨k, hk, hkmed, rfl⟩
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      have hfilt : (Finset.Icc x (x + (d : ℤ))).filter
          (· < (pt2 (x + (k : ℤ) * signDir x)
            (y + ((d - k : ℕ) : ℤ) * signDir y)) 0) =
          Finset.Ico x (x + (k : ℤ)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, pt2_zero, signDir,
          hxp, ↓reduceIte]
        omega
      rw [hfilt, Int.card_Ico]
      omega

private lemma threatSet_subset_threatSet_of_adj {u v : Fin 2 → ℤ}
    (hadj : (intLatticeGraph 2).Adj u v) (hnorm : intL1Norm v = intL1Norm u + 1)
    (hle : intL1Norm v ≤ 48) : threatSet v ⊆ threatSet u := by
  intro w hw
  rw [mem_threatSet_iff_of_le hle] at hw
  rw [mem_threatSet_iff_of_le (by omega)]
  refine ⟨hw.1, ?_⟩
  have huv : intL1Dist u v = 1 := intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
  have htri1 : intL1Dist u w ≤ intL1Dist u v + intL1Dist v w := intL1Dist_triangle u v w
  have htri2 : intL1Dist 0 w ≤ intL1Dist 0 u + intL1Dist u w := intL1Dist_triangle 0 u w
  rw [intL1Dist_zero_left, intL1Dist_zero_left] at htri2
  omega

private lemma threatSet_46_ncard_sdiff_le_one_of_le_four {u : Fin 2 → ℤ}
    {P : Set (Fin 2 → ℤ)} (hu : intL1Norm u = 46)
    (hsmall : (u 0).natAbs ≤ 4 ∨ (u 1).natAbs ≤ 4)
    (hT : (T_cart : Set (Fin 2 → ℤ)) ⊆ P) :
    ((threatSet u : Set (Fin 2 → ℤ)) \ P).ncard ≤ 1 := by
  by_cases h3 : (u 0).natAbs ≤ 3 ∨ (u 1).natAbs ≤ 3
  · have hempty : (threatSet u : Set (Fin 2 → ℤ)) \ P = ∅ := by
      ext z
      simp only [Set.mem_sdiff, Finset.mem_coe, mem_threatSet_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro ⟨hz48, hdz⟩
      apply hT
      rw [Finset.mem_coe, mem_T_cart_iff]
      have hcoord : (u 0 - z 0).natAbs + (u 1 - z 1).natAbs = 2 := by
        rw [coord_natAbs_sub_le_of_intL1Dist, hdz, hu]
        decide
      exact ⟨hz48, by omega⟩
    rw [hempty, Set.ncard_empty]
    omega
  · have hnorm_pt : (u 0).natAbs + (u 1).natAbs = 46 := by
      rw [← intL1Norm_pt2, pt2_eta]; exact hu
    have hne0 : u 0 ≠ 0 := by omega
    have hne1 : u 1 ≠ 0 := by omega
    have hlt : (u 0).natAbs + (u 1).natAbs < 48 := by omega
    have hu_eq : pt2 (u 0) (u 1) = u := pt2_eta u
    rcases hsmall with h0 | h1
    · have hsub : (threatSet u : Set (Fin 2 → ℤ)) \ P ⊆
          {pt2 (u 0 + 2 * signDir (u 0)) (u 1)} := by
        rintro z ⟨hz, hzP⟩
        rw [Finset.mem_coe, ← hu_eq, mem_threatSet_quadrant_iff hne0 hne1 hlt] at hz
        rcases hz with ⟨k, hk, rfl⟩
        have hd : 48 - ((u 0).natAbs + (u 1).natAbs) = 2 := by omega
        rw [hd] at hk ⊢
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exfalso; apply hzP; apply hT; rw [Finset.mem_coe, mem_T_cart_iff, intL1Norm_pt2]
          simp only [pt2_zero, pt2_one, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero]
          dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inl (by omega)⟩
        · exfalso; apply hzP; apply hT; rw [Finset.mem_coe, mem_T_cart_iff, intL1Norm_pt2]
          simp only [pt2_zero, pt2_one]
          dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inl (by omega)⟩
        · simp only [Set.mem_singleton_iff, Nat.cast_ofNat, Nat.sub_self, Nat.cast_zero,
            zero_mul, add_zero]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · have hsub : (threatSet u : Set (Fin 2 → ℤ)) \ P ⊆
          {pt2 (u 0) (u 1 + 2 * signDir (u 1))} := by
        rintro z ⟨hz, hzP⟩
        rw [Finset.mem_coe, ← hu_eq, mem_threatSet_quadrant_iff hne0 hne1 hlt] at hz
        rcases hz with ⟨k, hk, rfl⟩
        have hd : 48 - ((u 0).natAbs + (u 1).natAbs) = 2 := by omega
        rw [hd] at hk ⊢
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · simp only [Set.mem_singleton_iff, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero,
            Nat.cast_ofNat]
        · exfalso; apply hzP; apply hT; rw [Finset.mem_coe, mem_T_cart_iff, intL1Norm_pt2]
          simp only [pt2_zero, pt2_one]
          dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inr (by omega)⟩
        · exfalso; apply hzP; apply hT; rw [Finset.mem_coe, mem_T_cart_iff, intL1Norm_pt2]
          simp only [pt2_zero, pt2_one, Nat.cast_ofNat]
          dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inr (by omega)⟩
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma exists_threatCenter_mem_T_cart_of_eq_four {v : Fin 2 → ℤ}
    (hv : intL1Norm v = 45) (heq4 : (v 0).natAbs = 4 ∨ (v 1).natAbs = 4) :
    ∃ c ∈ threatCenterSet v, c ∈ T_cart := by
  have hnorm_pt : (v 0).natAbs + (v 1).natAbs = 45 := by
    rw [← intL1Norm_pt2, pt2_eta]; exact hv
  have hne0 : v 0 ≠ 0 := by omega
  have hne1 : v 1 ≠ 0 := by omega
  have hlt : (v 0).natAbs + (v 1).natAbs < 48 := by omega
  have hv_eq : pt2 (v 0) (v 1) = v := pt2_eta v
  rcases heq4 with h0eq | h1eq
  · refine ⟨pt2 (v 0 + 1 * signDir (v 0)) (v 1 + 2 * signDir (v 1)), ?_, ?_⟩
    · rw [← hv_eq, mem_threatCenterSet_quadrant_iff hne0 hne1 hlt]
      refine ⟨1, by omega, Or.inl (by omega), ?_⟩
      have hd : 48 - ((v 0).natAbs + (v 1).natAbs) = 3 := by omega
      simp [hd]
    · rw [mem_T_cart_iff, intL1Norm_pt2]
      simp only [pt2_zero, pt2_one, one_mul]
      dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inl (by omega)⟩
  · refine ⟨pt2 (v 0 + 2 * signDir (v 0)) (v 1 + 1 * signDir (v 1)), ?_, ?_⟩
    · rw [← hv_eq, mem_threatCenterSet_quadrant_iff hne0 hne1 hlt]
      refine ⟨2, by omega, Or.inr (by omega), ?_⟩
      have hd : 48 - ((v 0).natAbs + (v 1).natAbs) = 3 := by omega
      simp [hd]
    · rw [mem_T_cart_iff, intL1Norm_pt2]
      simp only [pt2_zero, pt2_one, one_mul]
      dsimp only [signDir]; split_ifs <;> exact ⟨by omega, Or.inr (by omega)⟩

private lemma center_44_mem_center_45 {r v : Fin 2 → ℤ}
    (hr : intL1Norm r = 44) (hv : intL1Norm v = 45)
    (hadj : (intLatticeGraph 2).Adj r v)
    (hv0 : 5 ≤ (v 0).natAbs) (hv1 : 5 ≤ (v 1).natAbs) :
    ∃ c ∈ threatCenterSet r, c ∈ threatCenterSet v := by
  have hdist : (r 0 - v 0).natAbs + (r 1 - v 1).natAbs = 1 := by
    rw [coord_natAbs_sub_le_of_intL1Dist, intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
  have hr_pt : (r 0).natAbs + (r 1).natAbs = 44 := by rw [← intL1Norm_pt2, pt2_eta]; exact hr
  have hv_pt : (v 0).natAbs + (v 1).natAbs = 45 := by rw [← intL1Norm_pt2, pt2_eta]; exact hv
  have hr0_ne : r 0 ≠ 0 := by omega
  have hr1_ne : r 1 ≠ 0 := by omega
  have hv0_ne : v 0 ≠ 0 := by omega
  have hv1_ne : v 1 ≠ 0 := by omega
  have hsx : signDir (r 0) = signDir (v 0) := by
    dsimp only [signDir]; split_ifs <;> first | rfl | omega
  have hsy : signDir (r 1) = signDir (v 1) := by
    dsimp only [signDir]; split_ifs <;> first | rfl | omega
  let c := pt2 (r 0 + 2 * signDir (r 0)) (r 1 + 2 * signDir (r 1))
  refine ⟨c, ?_, ?_⟩
  · rw [← pt2_eta r, mem_threatCenterSet_quadrant_iff hr0_ne hr1_ne (by omega)]
    refine ⟨2, by omega, Or.inl (by omega), ?_⟩
    have hd : 48 - ((r 0).natAbs + (r 1).natAbs) = 4 := by omega
    rw [hd]; rfl
  · rw [← pt2_eta v, mem_threatCenterSet_quadrant_iff hv0_ne hv1_ne (by omega)]
    have hd : 48 - ((v 0).natAbs + (v 1).natAbs) = 3 := by omega
    rw [hd]
    rcases (by omega : (r 0 - v 0).natAbs = 1 ∧ (r 1 - v 1).natAbs = 0 ∨
        (r 0 - v 0).natAbs = 0 ∧ (r 1 - v 1).natAbs = 1) with ⟨hx1, hy0⟩ | ⟨hx0, hy1⟩
    · refine ⟨1, by omega, Or.inl (by omega), pt2_inj.mpr ?_⟩
      simp only [← hsx, ← hsy]
      dsimp only [signDir]; split_ifs <;> omega
    · refine ⟨2, by omega, Or.inr (by omega), pt2_inj.mpr ?_⟩
      simp only [← hsx, ← hsy, Nat.cast_ofNat]
      dsimp only [signDir]; split_ifs <;> omega

private lemma center_45_card_two_and_subset_46 {v u : Fin 2 → ℤ}
    (hv : intL1Norm v = 45) (hu : intL1Norm u = 46)
    (hadj : (intLatticeGraph 2).Adj v u)
    (hv0 : 4 ≤ (v 0).natAbs) (hv1 : 4 ≤ (v 1).natAbs) :
    (threatCenterSet v).card = 2 ∧ threatCenterSet v ⊆ threatSet u := by
  have hv_pt : (v 0).natAbs + (v 1).natAbs = 45 := by rw [← intL1Norm_pt2, pt2_eta]; exact hv
  have hu_pt : (u 0).natAbs + (u 1).natAbs = 46 := by rw [← intL1Norm_pt2, pt2_eta]; exact hu
  have hdist : (v 0 - u 0).natAbs + (v 1 - u 1).natAbs = 1 := by
    rw [coord_natAbs_sub_le_of_intL1Dist, intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
  have hv0_ne : v 0 ≠ 0 := by omega
  have hv1_ne : v 1 ≠ 0 := by omega
  set c₁ := pt2 (v 0 + 1 * signDir (v 0)) (v 1 + 2 * signDir (v 1))
  set c₂ := pt2 (v 0 + 2 * signDir (v 0)) (v 1 + 1 * signDir (v 1))
  have hc_eq : threatCenterSet v = {c₁, c₂} := by
    ext w
    rw [← pt2_eta v, mem_threatCenterSet_quadrant_iff hv0_ne hv1_ne (by omega)]
    have hd : 48 - ((v 0).natAbs + (v 1).natAbs) = 3 := by omega
    rw [hd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, hkmed, rfl⟩
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, Or.inl (by omega), rfl⟩
      · exact ⟨2, by omega, Or.inr (by omega), rfl⟩
  have hne : c₁ ≠ c₂ := by
    intro h
    have := (pt2_inj.mp h).1
    dsimp only [signDir] at this
    split_ifs at this <;> omega
  refine ⟨by rw [hc_eq, Finset.card_pair hne], ?_⟩
  intro w hw
  rw [hc_eq, Finset.mem_insert, Finset.mem_singleton] at hw
  rw [mem_threatSet_iff_of_le (by omega)]
  rcases hw with rfl | rfl
  · refine ⟨by rw [intL1Norm_pt2]; dsimp only [signDir]; split_ifs <;> omega, ?_⟩
    rw [hu, ← pt2_eta u, intL1Dist_pt2]
    dsimp only [signDir]; split_ifs <;> omega
  · refine ⟨by rw [intL1Norm_pt2]; dsimp only [signDir]; split_ifs <;> omega, ?_⟩
    rw [hu, ← pt2_eta u, intL1Dist_pt2]
    dsimp only [signDir]; split_ifs <;> omega

private lemma threatSet_46_card_three {u : Fin 2 → ℤ}
    (hu : intL1Norm u = 46) (hu0 : 5 ≤ (u 0).natAbs) (hu1 : 5 ≤ (u 1).natAbs) :
    (threatSet u).card = 3 := by
  have hu_pt : (u 0).natAbs + (u 1).natAbs = 46 := by rw [← intL1Norm_pt2, pt2_eta]; exact hu
  have hu0_ne : u 0 ≠ 0 := by omega
  have hu1_ne : u 1 ≠ 0 := by omega
  set p₀ := pt2 (u 0 + 0 * signDir (u 0)) (u 1 + 2 * signDir (u 1))
  set p₁ := pt2 (u 0 + 1 * signDir (u 0)) (u 1 + 1 * signDir (u 1))
  set p₂ := pt2 (u 0 + 2 * signDir (u 0)) (u 1 + 0 * signDir (u 1))
  have heq : threatSet u = {p₀, p₁, p₂} := by
    ext w
    rw [← pt2_eta u, mem_threatSet_quadrant_iff hu0_ne hu1_ne (by omega)]
    have hd : 48 - ((u 0).natAbs + (u 1).natAbs) = 2 := by omega
    rw [hd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  have h01 : p₀ ≠ p₁ := fun h ↦ by
    have := (pt2_inj.mp h).1; dsimp only [signDir] at this; split_ifs at this <;> omega
  have h02 : p₀ ≠ p₂ := fun h ↦ by
    have := (pt2_inj.mp h).1; dsimp only [signDir] at this; split_ifs at this <;> omega
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := (pt2_inj.mp h).1; dsimp only [signDir] at this; split_ifs at this <;> omega
  rw [heq, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma exists_two_nbrs_47_48_in_threatSet_46 {u w : Fin 2 → ℤ}
    (hu : intL1Norm u = 46) (hw : intL1Norm w = 47)
    (hadj : (intLatticeGraph 2).Adj u w) :
    ∃ z₁ z₂ : Fin 2 → ℤ, z₁ ≠ z₂ ∧
      (intLatticeGraph 2).Adj w z₁ ∧ intL1Norm z₁ = 48 ∧ z₁ ∈ threatSet u ∧
      (intLatticeGraph 2).Adj w z₂ ∧ intL1Norm z₂ = 48 ∧ z₂ ∈ threatSet u := by
  have hdist : (u 0 - w 0).natAbs + (u 1 - w 1).natAbs = 1 := by
    rw [coord_natAbs_sub_le_of_intL1Dist, intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
  have hw_pt : (w 0).natAbs + (w 1).natAbs = 47 := by rw [← intL1Norm_pt2, pt2_eta]; exact hw
  let z₁ := pt2 (w 0 + signDir (w 0)) (w 1)
  let z₂ := pt2 (w 0) (w 1 + signDir (w 1))
  have hadj1 : (intLatticeGraph 2).Adj w z₁ := by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, ← pt2_eta w, intL1Dist_pt2]
    dsimp only [z₁, signDir]
    split_ifs <;> simp
  have hadj2 : (intLatticeGraph 2).Adj w z₂ := by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, ← pt2_eta w, intL1Dist_pt2]
    dsimp only [z₂, signDir]
    split_ifs <;> simp
  have hn1 : intL1Norm z₁ = 48 := by
    rw [intL1Norm_pt2]; dsimp only [signDir]; split_ifs <;> omega
  have hn2 : intL1Norm z₂ = 48 := by
    rw [intL1Norm_pt2]; dsimp only [signDir]; split_ifs <;> omega
  have hth : threatSet w ⊆ threatSet u :=
    threatSet_subset_threatSet_of_adj hadj (by omega) (by omega)
  have hz1_w : z₁ ∈ threatSet w := by
    rw [mem_threatSet_iff_of_le (by omega)]
    exact ⟨hn1, by rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj1, hw]⟩
  have hz2_w : z₂ ∈ threatSet w := by
    rw [mem_threatSet_iff_of_le (by omega)]
    exact ⟨hn2, by rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj2, hw]⟩
  have hne : z₁ ≠ z₂ := by
    intro h
    have := (pt2_inj.mp h).1
    dsimp only [signDir] at this
    split_ifs at this <;> omega
  exact ⟨z₁, z₂, hne, hadj1, hn1, hth hz1_w, hadj2, hn2, hth hz2_w⟩

private lemma threatSet_46_ncard_sdiff_le_one_of_two_mem {u z₁ z₂ : Fin 2 → ℤ}
    {P : Set (Fin 2 → ℤ)} (hcard : (threatSet u).card = 3) (hne : z₁ ≠ z₂)
    (hz₁ : z₁ ∈ threatSet u) (hz₂ : z₂ ∈ threatSet u)
    (hz₁P : z₁ ∈ P) (hz₂P : z₂ ∈ P) :
    ((threatSet u : Set (Fin 2 → ℤ)) \ P).ncard ≤ 1 := by
  have hsub : (threatSet u : Set (Fin 2 → ℤ)) \ P ⊆
      ((threatSet u \ {z₁, z₂} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hx.1, ?_⟩
    rintro (rfl | rfl)
    · exact hx.2 hz₁P
    · exact hx.2 hz₂P
  have hpair_sub : {z₁, z₂} ⊆ threatSet u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz₁
    · rw [Finset.mem_singleton.mp hx]; exact hz₂
  have hsdiff_card : (threatSet u \ {z₁, z₂}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, Finset.card_pair hne, hcard]
  calc
    ((threatSet u : Set (Fin 2 → ℤ)) \ P).ncard
      ≤ (((threatSet u \ {z₁, z₂} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = 1 := by rw [Set.ncard_coe_finset, hsdiff_card]

end QuadrantGeometry

section CartAlgorithmAndTheorem

private def replayHistory
    (hist : List (Finset (Fin 2 → ℤ) × Option (Fin 2 → ℤ))) :
    Finset (Fin 2 → ℤ) × Finset (Fin 2 → ℤ) :=
  hist.foldr
    (fun (F, uo) (B, P) ↦
      let P' := P ∪ F
      match uo with
      | none => (B, P')
      | some u => (B ∪ (intLatticeNeighbors u).filter (· ∉ P'), P'))
    ({0}, ∅)

/-- The one-firefighter strategy on `SimpleGraph.intLatticeGraph 2` implementing Algorithm 1:
for steps `1..44` protects unprotected vertices of `T_cart`; at step `45` protects an arbitrary
unprotected vertex of $D_{48}$; and for steps `t ≥ 46` responds to the previous pyro move by
protecting an unprotected vertex of `threatSet u` closest to `threatCenterSet u`. -/
noncomputable def cartPyroStrategy : PyroFFStrategy (intLatticeGraph 2) 1 where
  protect s :=
    if s.step ≤ 44 then
      let availT := availSet T_cart s
      if ht : availT.Nonempty then {ht.choose} else pickUnprotectedD48 s
    else
      match s.lastPyro with
      | none => pickUnprotectedD48 s
      | some u =>
        let m := intL1Norm u
        if m = 44 ∨ m = 45 ∨ m = 46 then
          closestToCenter u s
        else if m = 47 then
          let priorBurned := (replayHistory s.history.tail).1
          let back := (intLatticeNeighbors u).filter fun v ↦
            intL1Norm v ≠ 48 ∧ v ∉ priorBurned
          if hb : back.Nonempty then
            closestToCenter hb.choose s
          else
            pickUnprotectedD48 s
        else
          pickUnprotectedD48 s
  card_le s := by
    dsimp only
    split_ifs
    · simp
    · exact pickUnprotectedD48_card_le s
    · split
      · exact pickUnprotectedD48_card_le s
      · split_ifs
        · exact closestToCenter_card_le _ s
        · exact closestToCenter_card_le _ s
        · exact pickUnprotectedD48_card_le s
        · exact pickUnprotectedD48_card_le s
  unburned s v hv := by
    dsimp only at hv
    split_ifs at hv with h44 ht
    · rw [Finset.mem_singleton.mp hv]
      exact (mem_availSet.mp ht.choose_spec).2.1
    · exact pickUnprotectedD48_unburned s v hv
    · split at hv
      · exact pickUnprotectedD48_unburned s v hv
      · rename_i u _
        split_ifs at hv
        · exact closestToCenter_unburned u s v hv
        · exact closestToCenter_unburned _ s v hv
        · exact pickUnprotectedD48_unburned s v hv
        · exact pickUnprotectedD48_unburned s v hv

private lemma cartPyroStrategy_protect_le44 (s : PyroState (Fin 2 → ℤ)) (hs : s.step ≤ 44)
    (ht : (availSet T_cart s).Nonempty) : cartPyroStrategy.protect s = {ht.choose} := by
  dsimp only [cartPyroStrategy]
  simp only [hs, ht, ↓reduceIte, ↓reduceDIte]

private lemma T_cart_subset_prot_44 (τ : PyroAdvStrategy (intLatticeGraph 2)) :
    (T_cart : Set (Fin 2 → ℤ)) ⊆
      (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ 44).prot := by
  classical
  have hstep : ∀ n ≤ 44,
      n ≤ (T_cart.filter (· ∈ (playPyro (intLatticeGraph 2) 1 0
        cartPyroStrategy τ n).prot)).card ∨
      (T_cart : Set (Fin 2 → ℤ)) ⊆
        (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n).prot := by
    intro n hn
    induction n with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ n ih =>
      have hn_le : n ≤ 44 := Nat.le_of_succ_le hn
      rcases ih hn_le with hcard | hsub
      · by_cases hsubn : (T_cart : Set (Fin 2 → ℤ)) ⊆
            (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n).prot
        · exact Or.inr (hsubn.trans (playPyro_prot_mono _ _ _ _ _ (Nat.le_succ n)))
        · left
          rw [Set.not_subset] at hsubn
          obtain ⟨w₀, hw₀T, hw₀P⟩ := hsubn
          have hw₀_unb :
              w₀ ∉ (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n).burned := by
            intro hb
            have hle := intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hb
            have h48 := (mem_T_cart_iff.mp hw₀T).1
            omega
          have hav :
              (availSet T_cart
                (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n)).Nonempty :=
            ⟨w₀, mem_availSet.mpr ⟨hw₀T, hw₀_unb, hw₀P⟩⟩
          have hstep_n : (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n).step ≤ 44 := by
            rw [playPyro_step_eq]; exact hn_le
          have hprot_eq : cartPyroStrategy.protect
              (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n) = {hav.choose} :=
            cartPyroStrategy_protect_le44 _ hstep_n hav
          have hch := mem_availSet.mp hav.choose_spec
          let F₀ := T_cart.filter (· ∈ (playPyro (intLatticeGraph 2) 1 0
            cartPyroStrategy τ n).prot)
          let F₁ := T_cart.filter (· ∈ (playPyro (intLatticeGraph 2) 1 0
            cartPyroStrategy τ (n + 1)).prot)
          have hsub_ins : insert hav.choose F₀ ⊆ F₁ := by
            intro x hx
            rw [Finset.mem_insert] at hx
            rw [Finset.mem_filter]
            rcases hx with rfl | hx
            · refine ⟨hch.1, ?_⟩
              rw [playPyro_succ, stepPyro_prot, hprot_eq]
              exact Or.inr (Finset.mem_singleton_self _)
            · have hx' := Finset.mem_filter.mp hx
              exact ⟨hx'.1, playPyro_prot_mono _ _ _ _ _ (Nat.le_succ n) hx'.2⟩
          have hnot : hav.choose ∉ F₀ := fun hmem ↦ hch.2.2 (Finset.mem_filter.mp hmem).2
          calc
            n + 1 ≤ F₀.card + 1 := Nat.add_le_add_right hcard 1
            _ = (insert hav.choose F₀).card := (Finset.card_insert_of_notMem hnot).symm
            _ ≤ F₁.card := Finset.card_le_card hsub_ins
      · exact Or.inr (hsub.trans (playPyro_prot_mono _ _ _ _ _ (Nat.le_succ n)))
  rcases hstep 44 le_rfl with hcard | hsub
  · have hfilt_sub : T_cart.filter (· ∈ (playPyro (intLatticeGraph 2) 1 0
        cartPyroStrategy τ 44).prot) ⊆ T_cart := Finset.filter_subset _ _
    have hcard_ge : T_cart.card ≤ (T_cart.filter (· ∈ (playPyro
        (intLatticeGraph 2) 1 0 cartPyroStrategy τ 44).prot)).card := by
      rw [T_cart_card]; exact hcard
    have heq := Finset.eq_of_subset_of_card_le hfilt_sub hcard_ge
    intro w hw
    rw [← heq, Finset.mem_coe, Finset.mem_filter] at hw
    exact hw.2
  · exact hsub

private def CartInvariant (τ : PyroAdvStrategy (intLatticeGraph 2)) (n : ℕ) : Prop :=
  let B := (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n).burned
  let P' := (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ (n + 1)).prot
  (∀ v ∈ B, intL1Norm v ≤ 47) ∧
  ((T_cart : Set (Fin 2 → ℤ)) ⊆ P') ∧
  (∀ w ∈ B, intL1Norm w = 47 →
    ∀ z : Fin 2 → ℤ, (intLatticeGraph 2).Adj w z → intL1Norm z = 48 → z ∈ P') ∧
  (∀ u ∈ B, intL1Norm u = 46 →
    ((threatSet u : Set (Fin 2 → ℤ)) \ P').ncard ≤ 1) ∧
  (∀ v ∈ B, intL1Norm v = 45 → 4 ≤ (v 0).natAbs → 4 ≤ (v 1).natAbs →
    ∃ c ∈ threatCenterSet v, c ∈ P')

private lemma cartInvariant_44 (τ : PyroAdvStrategy (intLatticeGraph 2)) :
    CartInvariant τ 44 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hv).trans (by omega)
  · exact (T_cart_subset_prot_44 τ).trans (playPyro_prot_mono _ _ _ _ _ (Nat.le_succ 44))
  · intro w hw h47
    have := intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hw
    omega
  · intro u hu h46
    have := intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hu
    omega
  · intro v hv h45
    have := intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hv
    omega

private lemma cartInvariant_step (τ : PyroAdvStrategy (intLatticeGraph 2))
    {n : ℕ} (hn : 44 ≤ n) (ih : CartInvariant τ n) :
    CartInvariant τ (n + 1) := by
  rcases ih with ⟨hB_n, hT_n, h47_n, h46_n, h45_n⟩
  set S_n := playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ n
  set S_1 := playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ (n + 1)
  set S_2 := playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ (n + 2)
  have hS1 : S_1 = stepPyro (intLatticeGraph 2) 1 cartPyroStrategy τ S_n := playPyro_succ ..
  have hS2 : S_2 = stepPyro (intLatticeGraph 2) 1 cartPyroStrategy τ S_1 := playPyro_succ ..
  have hP_sub : S_1.prot ⊆ S_2.prot := playPyro_prot_mono _ _ _ _ _ (Nat.le_succ (n + 1))
  have hT_1 : (T_cart : Set (Fin 2 → ℤ)) ⊆ S_2.prot := hT_n.trans hP_sub
  have hB_1 : ∀ v ∈ S_1.burned, intL1Norm v ≤ 47 := by
    intro v hv
    by_cases hcs : CanSpread (intLatticeGraph 2) S_n.burned
        (S_n.prot ∪ (cartPyroStrategy.protect S_n : Set (Fin 2 → ℤ)))
    · have hburn : S_1.burned = S_n.burned ∪
          {w | (intLatticeGraph 2).Adj (τ.igniteFrom S_n _ hcs) w ∧
            w ∉ S_n.prot ∪ (cartPyroStrategy.protect S_n : Set (Fin 2 → ℤ))} := by
        rw [hS1]
        exact stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs
      rw [hburn] at hv
      rcases hv with hv | ⟨hadj, hvP⟩
      · exact hB_n v hv
      · set z := τ.igniteFrom S_n _ hcs
        have hzB : z ∈ S_n.burned := τ.mem_burned _ _ hcs
        have hz47 := hB_n z hzB
        have hdiff := intL1Norm_eq_succ_or_pred_of_adj hadj
        by_contra hgt
        have hv48 : intL1Norm v = 48 := by omega
        have hz47_eq : intL1Norm z = 47 := by omega
        have hv_in : v ∈ S_1.prot := h47_n z hzB hz47_eq v hadj hv48
        rw [hS1, stepPyro_prot] at hv_in
        exact hvP hv_in
    · have hburn : S_1.burned = S_n.burned := by
        rw [hS1]
        exact stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs
      rw [hburn] at hv
      exact hB_n v hv
  have hS1_step : ¬ S_1.step ≤ 44 := by rw [playPyro_step_eq]; omega
  by_cases hcs : CanSpread (intLatticeGraph 2) S_n.burned
      (S_n.prot ∪ (cartPyroStrategy.protect S_n : Set (Fin 2 → ℤ)))
  · set z := τ.igniteFrom S_n _ hcs
    have hzB : z ∈ S_n.burned := τ.mem_burned _ _ hcs
    have hburn : S_1.burned = S_n.burned ∪ {w | (intLatticeGraph 2).Adj z w ∧ w ∉ S_1.prot} := by
      rw [hS1, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs, stepPyro_prot]
    have hlast : S_1.lastPyro = some z := by
      rw [hS1]
      exact stepPyro_lastPyro_eq_of_canSpread _ _ _ _ _ hcs
    have hprot_closest : ∀ (m : ℕ), intL1Norm z = m → (m = 44 ∨ m = 45 ∨ m = 46) →
        cartPyroStrategy.protect S_1 = closestToCenter z S_1 := by
      intro m hm hcases
      dsimp only [cartPyroStrategy]
      simp only [hS1_step, ↓reduceIte, hlast, hm, hcases]
    have hunb_sphere48 : ∀ x, intL1Norm x = 48 → x ∉ S_1.burned := by
      intro x hx hxb
      have := hB_1 x hxb
      omega
    have h47_1 : ∀ w ∈ S_1.burned, intL1Norm w = 47 →
        ∀ y : Fin 2 → ℤ, (intLatticeGraph 2).Adj w y → intL1Norm y = 48 → y ∈ S_2.prot := by
      intro w hw hw47 y hadj hy48
      rw [hburn] at hw
      rcases hw with hw | ⟨hadj_zw, _⟩
      · exact hP_sub (h47_n w hw hw47 y hadj hy48)
      · have hdiff := intL1Norm_eq_succ_or_pred_of_adj hadj_zw
        have hz47 := hB_n z hzB
        have hz46 : intL1Norm z = 46 := by omega
        have hncard := h46_n z hzB hz46
        have hy_th : y ∈ threatSet z := by
          have hy_w : y ∈ threatSet w := by
            rw [mem_threatSet_iff_of_le (by omega)]
            exact ⟨hy48, by rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj, hw47]⟩
          exact threatSet_subset_threatSet_of_adj hadj_zw (by omega) (by omega) hy_w
        have hunb_th : ∀ x ∈ threatSet z, x ∉ S_1.burned :=
          fun x hx ↦ hunb_sphere48 x (mem_threatSet_iff.mp hx).1
        have hsub := threatSet_subset_prot_union_closestToCenter hunb_th hncard
        have hy_un := hsub hy_th
        rw [hS2, stepPyro_prot, hprot_closest 46 hz46 (Or.inr (Or.inr rfl))]
        exact hy_un
    have h46_1 : ∀ u ∈ S_1.burned, intL1Norm u = 46 →
        ((threatSet u : Set (Fin 2 → ℤ)) \ S_2.prot).ncard ≤ 1 := by
      intro u hu hu46
      rw [hburn] at hu
      rcases hu with hu | ⟨hadj_zu, _⟩
      · exact (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hP_sub)
          ((Finset.finite_toSet _).sdiff)).trans (h46_n u hu hu46)
      · by_cases hsmall : (u 0).natAbs ≤ 4 ∨ (u 1).natAbs ≤ 4
        · exact threatSet_46_ncard_sdiff_le_one_of_le_four hu46 hsmall hT_1
        · have hu0 : 5 ≤ (u 0).natAbs := by omega
          have hu1 : 5 ≤ (u 1).natAbs := by omega
          have hdiff := intL1Norm_eq_succ_or_pred_of_adj hadj_zu
          have hz47 := hB_n z hzB
          rcases (by omega : intL1Norm z = 45 ∨ intL1Norm z = 47) with hz45 | hz47_eq
          · have hz_dist : (z 0 - u 0).natAbs + (z 1 - u 1).natAbs = 1 := by
              rw [coord_natAbs_sub_le_of_intL1Dist,
                intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj_zu]
            have hz0 : 4 ≤ (z 0).natAbs := by omega
            have hz1 : 4 ≤ (z 1).natAbs := by omega
            obtain ⟨c₁, hc₁_cent, hc₁_prot⟩ := h45_n z hzB hz45 hz0 hz1
            obtain ⟨hcard2, hsub_th⟩ := center_45_card_two_and_subset_46 hz45 hu46 hadj_zu hz0 hz1
            obtain ⟨c₂, hc₂_cent, hc₂_ne⟩ : ∃ c₂ ∈ threatCenterSet z, c₂ ≠ c₁ := by
              by_contra hnot
              push Not at hnot
              have hsub1 : threatCenterSet z ⊆ {c₁} :=
                fun x hx ↦ Finset.mem_singleton.mpr (hnot x hx)
              have hle1 : (threatCenterSet z).card ≤ 1 :=
                (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton c₁)
              omega
            have hu_card3 := threatSet_46_card_three hu46 hu0 hu1
            by_cases hc₂_prot : c₂ ∈ S_1.prot
            · exact threatSet_46_ncard_sdiff_le_one_of_two_mem hu_card3 hc₂_ne.symm
                (hsub_th hc₁_cent) (hsub_th hc₂_cent) (hP_sub hc₁_prot) (hP_sub hc₂_prot)
            · have hc₂_th : c₂ ∈ threatSet z := threatCenterSet_subset_threatSet z hc₂_cent
              have hc₂_unb : c₂ ∉ S_1.burned :=
                hunb_sphere48 c₂ (mem_threatSet_iff.mp hc₂_th).1
              obtain ⟨c', hc'_cent, hc'_unp, hclo⟩ :=
                closestToCenter_mem_threatCenterSet hc₂_cent hc₂_th hc₂_unb hc₂_prot
              have hc'_eq : c' = c₂ := by
                by_contra hne'
                have h3 : ({c', c₁, c₂} : Finset (Fin 2 → ℤ)) ⊆ threatCenterSet z := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact hc'_cent
                  · rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact hc₁_cent
                    · rw [Finset.mem_singleton.mp hx]; exact hc₂_cent
                have hc'1 : c' ≠ c₁ := fun h ↦ hc'_unp (h ▸ hc₁_prot)
                have hle3 : 3 ≤ (threatCenterSet z).card := by
                  have hc3 : ({c', c₁, c₂} : Finset (Fin 2 → ℤ)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hc'1, hne']),
                      Finset.card_pair hc₂_ne.symm]
                  exact hc3 ▸ Finset.card_le_card h3
                omega
              have hc₂_S2 : c₂ ∈ S_2.prot := by
                rw [hS2, stepPyro_prot, hprot_closest 45 hz45 (Or.inr (Or.inl rfl)),
                  hclo, hc'_eq]
                exact Or.inr (Finset.mem_singleton_self c₂)
              exact threatSet_46_ncard_sdiff_le_one_of_two_mem hu_card3 hc₂_ne.symm
                (hsub_th hc₁_cent) (hsub_th hc₂_cent) (hP_sub hc₁_prot) hc₂_S2
          · obtain ⟨z₁, z₂, hne, hadj1, hn1, hz1_th, hadj2, hn2, hz2_th⟩ :=
              exists_two_nbrs_47_48_in_threatSet_46 hu46 hz47_eq hadj_zu.symm
            have hz1P := hP_sub (h47_n z hzB hz47_eq z₁ hadj1 hn1)
            have hz2P := hP_sub (h47_n z hzB hz47_eq z₂ hadj2 hn2)
            exact threatSet_46_ncard_sdiff_le_one_of_two_mem
              (threatSet_46_card_three hu46 hu0 hu1) hne hz1_th hz2_th hz1P hz2P
    have h45_1 : ∀ v ∈ S_1.burned, intL1Norm v = 45 →
        4 ≤ (v 0).natAbs → 4 ≤ (v 1).natAbs → ∃ c ∈ threatCenterSet v, c ∈ S_2.prot := by
      intro v hv hv45 hv0 hv1
      rw [hburn] at hv
      rcases hv with hv | ⟨hadj_zv, _⟩
      · obtain ⟨c, hc, hcP⟩ := h45_n v hv hv45 hv0 hv1
        exact ⟨c, hc, hP_sub hcP⟩
      · by_cases heq4 : (v 0).natAbs = 4 ∨ (v 1).natAbs = 4
        · obtain ⟨c, hc_cent, hc_T⟩ := exists_threatCenter_mem_T_cart_of_eq_four hv45 heq4
          exact ⟨c, hc_cent, hT_1 hc_T⟩
        · have hv0_5 : 5 ≤ (v 0).natAbs := by omega
          have hv1_5 : 5 ≤ (v 1).natAbs := by omega
          have hdiff := intL1Norm_eq_succ_or_pred_of_adj hadj_zv
          have hz47 := hB_n z hzB
          rcases (by omega : intL1Norm z = 44 ∨ intL1Norm z = 46) with hz44 | hz46
          · obtain ⟨c, hc_r, hc_v⟩ := center_44_mem_center_45 hz44 hv45 hadj_zv hv0_5 hv1_5
            by_cases hc_prot : c ∈ S_1.prot
            · exact ⟨c, hc_v, hP_sub hc_prot⟩
            · have hc_th : c ∈ threatSet z := threatCenterSet_subset_threatSet z hc_r
              have hc_unb : c ∉ S_1.burned :=
                hunb_sphere48 c (mem_threatSet_iff.mp hc_th).1
              obtain ⟨c', hc'_r, hc'_unp, hclo⟩ :=
                closestToCenter_mem_threatCenterSet hc_r hc_th hc_unb hc_prot
              have hc'_eq : c' = c := by
                have hz_dist : (z 0 - v 0).natAbs + (z 1 - v 1).natAbs = 1 := by
                  rw [coord_natAbs_sub_le_of_intL1Dist,
                    intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj_zv]
                have hz0 : (z 0).natAbs ≥ 4 := by omega
                have hz1 : (z 1).natAbs ≥ 4 := by omega
                have hz_pt : (z 0).natAbs + (z 1).natAbs = 44 := by
                  rw [← intL1Norm_pt2, pt2_eta]; exact hz44
                have hz0_ne : z 0 ≠ 0 := by omega
                have hz1_ne : z 1 ≠ 0 := by omega
                rw [← pt2_eta z, mem_threatCenterSet_quadrant_iff hz0_ne hz1_ne (by omega)]
                  at hc_r hc'_r
                rcases hc_r with ⟨k, hk, hkmed, hceq⟩
                rcases hc'_r with ⟨k', hk', hk'med, hc'eq⟩
                have hd : 48 - ((z 0).natAbs + (z 1).natAbs) = 4 := by omega
                rw [hd] at hkmed hk'med
                have hk2 : k = 2 := by omega
                have hk'2 : k' = 2 := by omega
                rw [hk'2] at hc'eq; rw [hk2] at hceq
                rw [hc'eq, hceq]
              refine ⟨c, hc_v, ?_⟩
              rw [hS2, stepPyro_prot, hprot_closest 44 hz44 (Or.inl rfl), hclo, hc'_eq]
              exact Or.inr (Finset.mem_singleton_self c)
          · obtain ⟨hcard2, hsub_th⟩ :=
              center_45_card_two_and_subset_46 hv45 hz46 hadj_zv.symm hv0 hv1
            have hncard := h46_n z hzB hz46
            by_contra hnone
            push Not at hnone
            have hsub_diff : (threatCenterSet v : Set (Fin 2 → ℤ)) ⊆
                (threatSet z : Set (Fin 2 → ℤ)) \ S_1.prot := by
              intro c hc
              exact ⟨hsub_th hc, fun hP ↦ hnone c hc (hP_sub hP)⟩
            have hle1 : ((threatCenterSet v : Set (Fin 2 → ℤ))).ncard ≤ 1 :=
              (Set.ncard_le_ncard hsub_diff ((Finset.finite_toSet _).sdiff)).trans hncard
            rw [Set.ncard_coe_finset, hcard2] at hle1
            omega
    exact ⟨hB_1, hT_1, h47_1, h46_1, h45_1⟩
  · have hburn : S_1.burned = S_n.burned := by
      rw [hS1]
      exact stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs
    refine ⟨hB_1, hT_1, ?_, ?_, ?_⟩
    · intro w hw h47 y hadj hy48
      rw [hburn] at hw
      exact hP_sub (h47_n w hw h47 y hadj hy48)
    · intro u hu h46
      rw [hburn] at hu
      exact (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hP_sub)
        ((Finset.finite_toSet _).sdiff)).trans (h46_n u hu h46)
    · intro v hv h45 hv0 hv1
      rw [hburn] at hv
      obtain ⟨c, hc, hcP⟩ := h45_n v hv h45 hv0 hv1
      exact ⟨c, hc, hP_sub hcP⟩

private lemma cartInvariant_ge (τ : PyroAdvStrategy (intLatticeGraph 2)) {n : ℕ} (hn : 44 ≤ n) :
    CartInvariant τ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using cartInvariant_44 τ
  | succ k ih =>
    rw [Nat.add_assoc]
    exact cartInvariant_step τ (by omega) (ih (by omega))

/-- Algorithm `alg:Cart` prevents the pyro from ever burning any vertex at $\ell_1$-distance `48`
from `(0, 0)` on `SimpleGraph.intLatticeGraph 2`. -/
theorem cartPyroStrategy_avoids_sphere48 (τ : PyroAdvStrategy (intLatticeGraph 2)) (t : ℕ) :
    ∀ v ∈ (playPyro (intLatticeGraph 2) 1 0 cartPyroStrategy τ t).burned, intL1Norm v < 48 := by
  intro v hv
  by_cases ht : t < 44
  · exact (intL1Norm_le_of_mem_playPyro_burned cartPyroStrategy τ hv).trans_lt (by omega)
  · have hinv := cartInvariant_ge τ (by omega : 44 ≤ t)
    exact Nat.lt_succ_of_le (hinv.1 v hv)

/-- One firefighter can contain the fire in the Pyro game on `SimpleGraph.intLatticeGraph 2`
starting at `(0, 0)`. -/
theorem pyroContained_intLattice2_one : PyroCanContain (intLatticeGraph 2) 1 0 := by
  rw [pyroCanContain_iff]
  refine ⟨cartPyroStrategy, pyroContained_of_subset_finite (intLatticeGraph 2) 1 0
    cartPyroStrategy (Finset.finite_toSet (intL1Ball (0 : Fin 2 → ℤ) 47)) fun τ t v hv ↦ ?_⟩
  rw [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
  exact Nat.lt_succ_iff.mp (cartPyroStrategy_avoids_sphere48 τ t v hv)

/-- One firefighter can contain the fire in the Pyro game on `Combinatorics.Grid.gridGraphZ2`
starting at `(0, 0)`. -/
theorem pyroContained_gridGraphZ2_one : PyroCanContain gridGraphZ2 1 (0, 0) := by
  have hzero : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> rfl
  rw [pyroCanContain_iff_of_iso gridGraphZ2IsoIntLatticeTwo, hzero]
  exact pyroContained_intLattice2_one

end CartAlgorithmAndTheorem

section ConjectureAndThreeDimensions

/-- Conjecture on the infinite 2D Cartesian grid: one firefighter can prevent the pyro from
burning any vertex at $\ell_1$-distance `7` from the origin. -/
def cartesianPyroSevenConjecture : Prop :=
  ∃ σ : PyroFFStrategy (intLatticeGraph 2) 1,
    ∀ τ : PyroAdvStrategy (intLatticeGraph 2), ∀ t : ℕ,
      ∀ v ∈ (playPyro (intLatticeGraph 2) 1 0 σ τ t).burned, intL1Norm v < 7

/-- Definitional unfolding of `cartesianPyroSevenConjecture`. -/
lemma cartesianPyroSevenConjecture_def :
    cartesianPyroSevenConjecture =
      (∃ σ : PyroFFStrategy (intLatticeGraph 2) 1,
        ∀ τ : PyroAdvStrategy (intLatticeGraph 2), ∀ t : ℕ,
          ∀ v ∈ (playPyro (intLatticeGraph 2) 1 0 σ τ t).burned, intL1Norm v < 7) := by rfl

@[simp] lemma cartesianPyroSevenConjecture_iff :
    cartesianPyroSevenConjecture ↔
      ∃ σ : PyroFFStrategy (intLatticeGraph 2) 1,
        ∀ τ : PyroAdvStrategy (intLatticeGraph 2), ∀ t : ℕ,
          ∀ v ∈ (playPyro (intLatticeGraph 2) 1 0 σ τ t).burned, intL1Norm v < 7 := by rfl

/-- The distance-`7` conjecture implies `PyroCanContain (intLatticeGraph 2) 1 0`. -/
theorem pyroCanContain_of_cartesianPyroSevenConjecture (h : cartesianPyroSevenConjecture) :
    PyroCanContain (intLatticeGraph 2) 1 0 := by
  rw [pyroCanContain_iff]
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, pyroContained_of_subset_finite (intLatticeGraph 2) 1 0 σ
    (Finset.finite_toSet (intL1Ball (0 : Fin 2 → ℤ) 6)) fun τ t v hv ↦ ?_⟩
  rw [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
  exact Nat.lt_succ_iff.mp (hσ τ t v hv)

/-- Minimum number of firefighters required to contain the pyro on the 3-dimensional Cartesian
grid `SimpleGraph.intLatticeGraph 3` starting at the origin. -/
noncomputable def minFirefightersCart3D : ℕ :=
  sInf {f : ℕ | PyroCanContain (intLatticeGraph 3) f 0}

/-- Definitional unfolding of `minFirefightersCart3D`. -/
lemma minFirefightersCart3D_def :
    minFirefightersCart3D = sInf {f : ℕ | PyroCanContain (intLatticeGraph 3) f 0} := by rfl

private lemma not_pyroCanContain_intLattice3_zero :
    ¬ PyroCanContain (intLatticeGraph 3) 0 0 := by
  rw [pyroCanContain_iff]
  rintro ⟨σ, hσ⟩
  classical
  let ray : ℕ → Fin 3 → ℤ := fun n ↦ intAxisPoint 3 0 (n : ℤ)
  have hnorm_ray : ∀ n : ℕ, intL1Norm (ray n) = n := fun n ↦ by
    simp [ray, intL1Norm_intAxisPoint]
  have hadj_ray : ∀ n : ℕ, (intLatticeGraph 3).Adj (ray n) (ray (n + 1)) := fun n ↦ by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]
    have hsub : ray n - ray (n + 1) = intAxisPoint 3 0 (-1 : ℤ) := by
      ext j
      simp only [ray, Pi.sub_apply, intAxisPoint_apply]
      split_ifs <;> omega
    rw [hsub, intL1Norm_intAxisPoint]
    rfl
  let τ : PyroAdvStrategy (intLatticeGraph 3) :=
    { igniteFrom := fun s P' h ↦
        if hp : ray s.step ∈ s.burned ∧
            (intLatticeGraph 3).Adj (ray s.step) (ray (s.step + 1)) ∧
            ray (s.step + 1) ∉ s.burned ∧ ray (s.step + 1) ∉ P' then
          ray s.step
        else Classical.choose (canSpread_iff.mp h)
      mem_burned := fun s P' h ↦ by
        split_ifs with hp
        · exact hp.1
        · exact (Classical.choose_spec (canSpread_iff.mp h)).1
      has_unprotected_nbr := fun s P' h ↦ by
        split_ifs with hp
        · exact ⟨ray (s.step + 1), hp.2.1, hp.2.2.1, hp.2.2.2⟩
        · exact (Classical.choose_spec (canSpread_iff.mp h)).2 }
  have hprot_empty : ∀ n : ℕ, (playPyro (intLatticeGraph 3) 0 0 σ τ n).prot = ∅ := by
    intro n
    have hcard := (playPyro_prot_finite_and_ncard_le (intLatticeGraph 3) 0 0 σ τ n).2
    rw [Nat.zero_mul, Nat.le_zero] at hcard
    exact (Set.ncard_eq_zero (playPyro_prot_finite_and_ncard_le _ _ _ _ _ n).1).mp hcard
  have hray_burn : ∀ n : ℕ, ray n ∈ (playPyro (intLatticeGraph 3) 0 0 σ τ n).burned := by
    intro n
    induction n with
    | zero =>
      have h0 : ray 0 = (0 : Fin 3 → ℤ) := by simp [ray]
      rw [h0, playPyro_zero]
      exact Set.mem_singleton _
    | succ n ih =>
      set s := playPyro (intLatticeGraph 3) 0 0 σ τ n
      have hnot_burn : ray (n + 1) ∉ s.burned := by
        intro hb
        have hle := intL1Norm_le_of_mem_playPyro_burned σ τ hb
        rw [hnorm_ray] at hle
        omega
      have hP' : s.prot ∪ (σ.protect s : Set (Fin 3 → ℤ)) = ∅ := by
        have hσ0 : σ.protect s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (σ.card_le s))
        rw [hprot_empty n, hσ0, Finset.coe_empty, Set.union_empty]
      have hnot_P' : ray (n + 1) ∉ s.prot ∪ (σ.protect s : Set (Fin 3 → ℤ)) := by
        rw [hP']
        exact Set.notMem_empty _
      have hcs : CanSpread (intLatticeGraph 3) s.burned
          (s.prot ∪ (σ.protect s : Set (Fin 3 → ℤ))) :=
        canSpread_iff.mpr ⟨ray n, ih, ray (n + 1), hadj_ray n, hnot_burn, hnot_P'⟩
      have hig : τ.igniteFrom s (s.prot ∪ (σ.protect s : Set (Fin 3 → ℤ))) hcs = ray n := by
        have hstep : s.step = n := playPyro_step_eq ..
        have hcond : ray s.step ∈ s.burned ∧
            (intLatticeGraph 3).Adj (ray s.step) (ray (s.step + 1)) ∧
            ray (s.step + 1) ∉ s.burned ∧
            ray (s.step + 1) ∉ s.prot ∪ (σ.protect s : Set (Fin 3 → ℤ)) :=
          ⟨hstep ▸ ih, hstep ▸ hadj_ray n, hstep ▸ hnot_burn, hstep ▸ hnot_P'⟩
        dsimp only [τ]
        split_ifs
        rw [hstep]
      rw [playPyro_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs, hig]
      exact Or.inr ⟨hadj_ray n, hnot_P'⟩
  obtain ⟨T, hT⟩ := pyroContained_iff.mp hσ τ
  have hmem : ray (T + 1) ∈ (playPyro (intLatticeGraph 3) 0 0 σ τ T).burned := by
    rw [← hT (T + 1) (Nat.le_succ T)]
    exact hray_burn (T + 1)
  have hle := intL1Norm_le_of_mem_playPyro_burned σ τ hmem
  rw [hnorm_ray] at hle
  omega

private lemma pyroCanContain_intLattice3_six :
    PyroCanContain (intLatticeGraph 3) 6 0 := by
  classical
  let σ : PyroFFStrategy (intLatticeGraph 3) 6 :=
    { protect := fun s ↦ (intLatticeNeighbors (0 : Fin 3 → ℤ)).filter (· ∉ s.burned)
      card_le := fun s ↦
        (Finset.card_filter_le _ _).trans_eq (by simp [card_intLatticeNeighbors])
      unburned := fun s v hv ↦ (Finset.mem_filter.mp hv).2 }
  rw [pyroCanContain_iff]
  refine ⟨σ, pyroContained_of_subset_finite (intLatticeGraph 3) 6 0 σ
    (Set.finite_singleton (0 : Fin 3 → ℤ)) fun τ t ↦ ?_⟩
  have h1 : (playPyro (intLatticeGraph 3) 6 0 σ τ 1).burned = {0} ∧
      ¬ CanSpread (intLatticeGraph 3) (playPyro (intLatticeGraph 3) 6 0 σ τ 1).burned
        (playPyro (intLatticeGraph 3) 6 0 σ τ 1).prot := by
    have hP1 : (playPyro (intLatticeGraph 3) 6 0 σ τ 1).prot =
        (intLatticeNeighbors (0 : Fin 3 → ℤ) : Set (Fin 3 → ℤ)) := by
      rw [playPyro_succ, stepPyro_prot, playPyro_zero]
      ext v
      simp only [Set.empty_union, Finset.mem_coe, Finset.mem_filter, mem_intLatticeNeighbors,
        Set.mem_singleton_iff, σ]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne.symm⟩⟩
    have hnc : ¬ CanSpread (intLatticeGraph 3) (playPyro (intLatticeGraph 3) 6 0 σ τ 0).burned
        ((playPyro (intLatticeGraph 3) 6 0 σ τ 0).prot ∪
          (σ.protect (playPyro (intLatticeGraph 3) 6 0 σ τ 0) : Set (Fin 3 → ℤ))) := by
      rw [canSpread_iff]
      rintro ⟨u, hu, v, hadj, _, hvP⟩
      rw [playPyro_zero] at hu
      rw [Set.mem_singleton_iff.mp hu] at hadj
      apply hvP
      have hv_prot : v ∈ (playPyro (intLatticeGraph 3) 6 0 σ τ 1).prot := by
        rw [hP1, Finset.mem_coe, mem_intLatticeNeighbors]
        exact hadj
      rwa [playPyro_succ, stepPyro_prot] at hv_prot
    have hB1 : (playPyro (intLatticeGraph 3) 6 0 σ τ 1).burned = {0} := by
      rw [playPyro_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hnc, playPyro_zero]
    refine ⟨hB1, ?_⟩
    rw [hB1, hP1, canSpread_iff]
    rintro ⟨u, hu, v, hadj, _, hvP⟩
    rw [Set.mem_singleton_iff.mp hu] at hadj
    rw [Finset.mem_coe, mem_intLatticeNeighbors] at hvP
    exact hvP hadj
  cases t with
  | zero => simp
  | succ t =>
    rw [playPyro_burned_eq_of_not_canSpread_ge _ _ _ _ _ h1.2 (Nat.succ_le_succ (Nat.zero_le t)),
      h1.1]

/-- The infimum `minFirefightersCart3D` actually achieves containment on `intLatticeGraph 3`. -/
theorem minFirefightersCart3D_mem :
    PyroCanContain (intLatticeGraph 3) minFirefightersCart3D 0 := by
  rw [minFirefightersCart3D_def]
  exact Nat.sInf_mem (s := {f : ℕ | PyroCanContain (intLatticeGraph 3) f 0})
    ⟨6, pyroCanContain_intLattice3_six⟩

/-- At least one firefighter is required to contain the pyro on `intLatticeGraph 3`. -/
theorem one_le_minFirefightersCart3D : 1 ≤ minFirefightersCart3D := by
  by_contra hlt
  have h0 : minFirefightersCart3D = 0 := by omega
  have hmem := minFirefightersCart3D_mem
  rw [h0] at hmem
  exact not_pyroCanContain_intLattice3_zero hmem

/-- Six firefighters suffice to contain the pyro on `intLatticeGraph 3`. -/
theorem minFirefightersCart3D_le_six : minFirefightersCart3D ≤ 6 := by
  rw [minFirefightersCart3D_def]
  exact Nat.sInf_le (s := {f : ℕ | PyroCanContain (intLatticeGraph 3) f 0})
    pyroCanContain_intLattice3_six

end ConjectureAndThreeDimensions

end Papers.arxiv_2108_00101
