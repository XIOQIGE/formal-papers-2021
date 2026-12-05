module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman Shortest-Path Optimality and Periodic-Strip Covering Engine

Reusable Bellman shortest-path distance certification (`dist_eq_of_bellman`) and cyclic
periodic-strip covering distance machinery (`unrolledStripGraph`, `periodicStripGraph`,
`periodicStripGraph_dist_eq_min`, `periodicStripGraph_dist_eq_min₃`,
`periodicStripGraph_dist_eq_min_of_strip_mono`) for Shahbaz Ali, Raúl M. Falcón, and Muhammad
Khalid Mahmood, *"Local fractional metric dimension of rotationally symmetric planar graphs arisen
from planar chorded cycles"*, `arXiv:2105.07808v1`, formalized in Lean with standard Lean axioms.

## Main declarations

* **Bellman shortest-path optimality**: `exists_walk_length_le_of_bellman`,
  `reachable_of_bellman`, `connected_of_bellman`, `le_walk_length_of_bellman`, `dist_eq_of_bellman`.
* **Periodic-strip covering & quotient distance engine**: `IsSymmStep`, `unrolledStripGraph`,
  `periodicStripGraph`, `unrolledStripShiftIso`, `intModFin`, `periodicStripShiftIso`,
  `periodicStripGraph_dist_shift`, `stripProjHom`, `exists_unrolled_walk_of_periodic_walk`,
  `periodicStripGraph_connected`, `periodicStripGraph_dist_eq_min`, `min₃_wrap_le_of_ray_mono`,
  `periodicStripGraph_dist_eq_min₃`, `min_wrap_le_of_strip_mono`,
  `periodicStripGraph_dist_eq_min_of_strip_mono`.

## Source correspondence

Infrastructure supporting Section 2 (``), Section 3 (``,
``), and Section 4 (``, ``) of
`main.tex` (`arXiv:2105.07808v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Bellman Shortest-Path Optimality -/

section Bellman

/-- If every vertex `w ≠ u` has an adjacent predecessor `w'` with `f w = f w' + 1`, then every
vertex `w` admits a walk from `u` of length at most `f w`. -/
theorem exists_walk_length_le_of_bellman {V : Type*} {G : SimpleGraph V} {u : V} {f : V → ℕ}
    (hpred : ∀ w : V, w ≠ u → ∃ w' : V, G.Adj w' w ∧ f w = f w' + 1)
    (w : V) : ∃ p : G.Walk u w, p.length ≤ f w := by
  suffices ∀ n : ℕ, ∀ v : V, f v = n → ∃ p : G.Walk u v, p.length ≤ n from this (f w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hfv
    by_cases hvu : v = u
    · exact hvu ▸ ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · obtain ⟨v', hadj, hstep⟩ := hpred v hvu
      obtain ⟨p', hp'⟩ := ih (f v') (by omega) v' rfl
      refine ⟨p'.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      omega

/-- Reachability from `u` to `w` under the Bellman predecessor condition. -/
theorem reachable_of_bellman {V : Type*} {G : SimpleGraph V} {u : V} {f : V → ℕ}
    (hpred : ∀ w : V, w ≠ u → ∃ w' : V, G.Adj w' w ∧ f w = f w' + 1)
    (w : V) : G.Reachable u w :=
  (exists_walk_length_le_of_bellman hpred w).choose.reachable

/-- Graph connectedness from a root vertex `u` admitting Bellman predecessors everywhere. -/
theorem connected_of_bellman {V : Type*} {G : SimpleGraph V} (u : V) {f : V → ℕ}
    (hpred : ∀ w : V, w ≠ u → ∃ w' : V, G.Adj w' w ∧ f w = f w' + 1) : G.Connected :=
  let _ : Nonempty V := ⟨u⟩
  ⟨fun a b ↦ (reachable_of_bellman hpred a).symm.trans (reachable_of_bellman hpred b)⟩

private lemma le_add_walk_length_of_lip {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hlip : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1) {a b : V} (p : G.Walk a b) :
    f b ≤ f a + p.length := by
  induction p with
  | nil => omega
  | @cons x y z hxy _ ih => have := hlip hxy; rw [SimpleGraph.Walk.length_cons]; omega

/-- Any function `f : V → ℕ` with `f u = 0` and unit Lipschitz step bound along edges of `G` is
bounded above by the length of every walk starting at `u`. -/
theorem le_walk_length_of_bellman {V : Type*} {G : SimpleGraph V} {u : V} {f : V → ℕ}
    (h0 : f u = 0) (hlip : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1) {w : V} (p : G.Walk u w) :
    f w ≤ p.length := by
  have := le_add_walk_length_of_lip hlip p; omega

/-- Bellman shortest-path optimality criterion: if `f u = 0`, `f` increases by at most `1` along
every edge, and every `w ≠ u` has an adjacent predecessor `w'` with `f w = f w' + 1`, then
`G.dist u w = f w` for all `w`. -/
theorem dist_eq_of_bellman {V : Type*} {G : SimpleGraph V} {u : V} {f : V → ℕ}
    (h0 : f u = 0) (hlip : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1)
    (hpred : ∀ w : V, w ≠ u → ∃ w' : V, G.Adj w' w ∧ f w = f w' + 1) (w : V) :
    G.dist u w = f w := by
  obtain ⟨p, hp⟩ := exists_walk_length_le_of_bellman hpred w
  have hle : G.dist u w ≤ f w := (G.dist_le p).trans hp
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hge : f w ≤ G.dist u w := hq ▸ le_walk_length_of_bellman h0 hlip q
  omega

end Bellman

/-! ### 2. Periodic-Strip Covering and Quotient Distance Engine -/

section PeriodicStrip

/-- Symmetry and irreflexivity condition for a local strip step predicate on `Fin r`. -/
def IsSymmStep {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) : Prop :=
  (∀ a b δ, step a b δ ↔ step b a (-δ)) ∧ ∀ a, ¬ step a a 0

lemma isSymmStep_def {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) :
    IsSymmStep step = ((∀ a b δ, step a b δ ↔ step b a (-δ)) ∧ ∀ a, ¬ step a a 0) := by rfl

@[simp, grind =]
lemma isSymmStep_iff {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) :
    IsSymmStep step ↔ (∀ a b δ, step a b δ ↔ step b a (-δ)) ∧ ∀ a, ¬ step a a 0 := Iff.rfl

/-- Infinite unrolled strip graph on `ℤ × Fin r` generated by a step relation `step`. -/
def unrolledStripGraph {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) : SimpleGraph (ℤ × Fin r) :=
  SimpleGraph.fromRel fun x y ↦ step x.2 y.2 (y.1 - x.1)

lemma unrolledStripGraph_def {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) :
    unrolledStripGraph step = SimpleGraph.fromRel fun x y ↦ step x.2 y.2 (y.1 - x.1) := by rfl

@[simp, grind =]
lemma unrolledStripGraph_adj {r : ℕ} {step : Fin r → Fin r → ℤ → Prop} (x y : ℤ × Fin r) :
    (unrolledStripGraph step).Adj x y ↔
      x ≠ y ∧ (step x.2 y.2 (y.1 - x.1) ∨ step y.2 x.2 (x.1 - y.1)) :=
  SimpleGraph.fromRel_adj ..

/-- Simplified adjacency characterization of `unrolledStripGraph` when `IsSymmStep step` holds. -/
lemma IsSymmStep.unrolledStripGraph_adj_iff {r : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hs : IsSymmStep step) (x y : ℤ × Fin r) :
    (unrolledStripGraph step).Adj x y ↔ step x.2 y.2 (y.1 - x.1) := by
  rw [unrolledStripGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ (hs.1 ..).mpr (by simpa only [neg_sub] using h'),
    fun h ↦ ⟨fun heq ↦ hs.2 x.2 (by simpa [heq] using h), Or.inl h⟩⟩

/-- Decidability of adjacency in `unrolledStripGraph` when `step` is decidable. -/
instance instDecidableRelUnrolledStripGraphAdj {r : ℕ} (step : Fin r → Fin r → ℤ → Prop)
    [∀ a b δ, Decidable (step a b δ)] : DecidableRel (unrolledStripGraph step).Adj :=
  fun x y ↦ decidable_of_iff' _ (unrolledStripGraph_adj x y)

/-- Cyclic periodic strip graph on `Fin m × Fin r` obtained by reducing strip coordinates modulo
`m`. -/
def periodicStripGraph {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) (m : ℕ) :
    SimpleGraph (Fin m × Fin r) :=
  SimpleGraph.fromRel fun x y ↦ ∃ q : ℤ, step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ))

lemma periodicStripGraph_def {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) (m : ℕ) :
    periodicStripGraph step m = SimpleGraph.fromRel fun x y ↦
      ∃ q : ℤ, step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ)) := by
  rfl

@[simp, grind =]
lemma periodicStripGraph_adj {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop} (x y : Fin m × Fin r) :
    (periodicStripGraph step m).Adj x y ↔
      x ≠ y ∧ ∃ q : ℤ,
        step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ)) ∨
        step y.2 x.2 ((x.1 : ℤ) - (y.1 : ℤ) + q * (m : ℤ)) := by
  rw [periodicStripGraph_def, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ exists_or.symm

private lemma wrap_quotient_bounds {m : ℕ} {a b : Fin m} {q : ℤ}
    (hbd : |(b.val : ℤ) - (a.val : ℤ) + q * (m : ℤ)| ≤ 1) : q = -1 ∨ q = 0 ∨ q = 1 := by
  have habs := abs_le.mp hbd; have ha := a.isLt; have hb := b.isLt
  have hlo : -1 ≤ q := by
    by_contra hlt
    have := Int.mul_le_mul_of_nonneg_right (by omega : q ≤ -2) (by omega : (0 : ℤ) ≤ m); omega
  have hhi : q ≤ 1 := by
    by_contra hgt
    have := Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ q) (by omega : (0 : ℤ) ≤ m); omega
  omega

/-- Finite three-wrap adjacency characterization of `periodicStripGraph` when all step offsets have
`|δ| ≤ 1`. -/
lemma periodicStripGraph_adj_iff_three {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1) (x y : Fin m × Fin r) :
    (periodicStripGraph step m).Adj x y ↔
      x ≠ y ∧
        ((step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) - (m : ℤ)) ∨
          step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ)) ∨
          step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + (m : ℤ))) ∨
         (step y.2 x.2 ((x.1 : ℤ) - (y.1 : ℤ) - (m : ℤ)) ∨
          step y.2 x.2 ((x.1 : ℤ) - (y.1 : ℤ)) ∨
          step y.2 x.2 ((x.1 : ℤ) - (y.1 : ℤ) + (m : ℤ)))) := by
  rw [periodicStripGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q, h | h⟩ <;> rcases wrap_quotient_bounds (hstep _ _ _ h) with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simpa [sub_eq_add_neg] using h))
    · exact Or.inl (Or.inr (Or.inl (by simpa using h)))
    · exact Or.inl (Or.inr (Or.inr (by simpa using h)))
    · exact Or.inr (Or.inl (by simpa [sub_eq_add_neg] using h))
    · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
  · rintro ((h | h | h) | (h | h | h))
    · exact ⟨-1, Or.inl (by simpa [sub_eq_add_neg] using h)⟩
    · exact ⟨0, Or.inl (by simpa using h)⟩
    · exact ⟨1, Or.inl (by simpa using h)⟩
    · exact ⟨-1, Or.inr (by simpa [sub_eq_add_neg] using h)⟩
    · exact ⟨0, Or.inr (by simpa using h)⟩
    · exact ⟨1, Or.inr (by simpa using h)⟩

/-- Translation automorphism `(k, a) ↦ (k + s, a)` of `unrolledStripGraph step`. -/
def unrolledStripShiftIso {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) (s : ℤ) :
    unrolledStripGraph step ≃g unrolledStripGraph step where
  toEquiv :=
    { toFun := fun x ↦ (x.1 + s, x.2)
      invFun := fun x ↦ (x.1 - s, x.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨k₁, a₁⟩; rcases y with ⟨k₂, a₂⟩
    simp only [Equiv.coe_fn_mk, unrolledStripGraph_adj, ne_eq, Prod.mk.injEq, add_left_inj,
      add_sub_add_right_eq_sub]

@[simp, grind =]
lemma unrolledStripShiftIso_apply {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) (s : ℤ)
    (x : ℤ × Fin r) : unrolledStripShiftIso step s x = (x.1 + s, x.2) := by rfl

@[simp, grind =]
lemma unrolledStripShiftIso_symm_apply {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) (s : ℤ)
    (x : ℤ × Fin r) : (unrolledStripShiftIso step s).symm x = (x.1 - s, x.2) := by rfl

/-- Reduction of an integer modulo `m > 0` into `Fin m`. -/
def intModFin {m : ℕ} (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have := Int.emod_nonneg z (by omega : (m : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < m); omega⟩

lemma intModFin_def {m : ℕ} (hm : 0 < m) (z : ℤ) :
    intModFin hm z = ⟨(z % (m : ℤ)).toNat, by
      have := Int.emod_nonneg z (by omega : (m : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < m); omega⟩ := by rfl

@[simp, grind =]
lemma coe_intModFin {m : ℕ} (hm : 0 < m) (z : ℤ) :
    (((intModFin hm z).val : ℕ) : ℤ) = z % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

@[simp, grind =]
lemma intModFin_coe {m : ℕ} (hm : 0 < m) (k : Fin m) : intModFin hm (k.val : ℤ) = k := by
  ext; have h := coe_intModFin hm (k.val : ℤ)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; omega

@[simp, grind =]
lemma intModFin_zero {m : ℕ} (hm : 0 < m) : intModFin hm 0 = ⟨0, hm⟩ := by ext; simp [intModFin]

@[simp, grind =]
lemma intModFin_add_mul {m : ℕ} (hm : 0 < m) (z q : ℤ) :
    intModFin hm (z + q * (m : ℤ)) = intModFin hm z := by
  ext
  have h1 := coe_intModFin hm (z + q * (m : ℤ)); have h2 := coe_intModFin hm z
  rw [Int.add_mul_emod_self_right] at h1; omega

private lemma coe_intModFin_eq_sub_ediv {m : ℕ} (hm : 0 < m) (z : ℤ) :
    (((intModFin hm z).val : ℕ) : ℤ) = z - z / (m : ℤ) * (m : ℤ) := by
  rw [coe_intModFin]; linarith [Int.emod_add_mul_ediv z (m : ℤ), mul_comm (m : ℤ) (z / (m : ℤ))]

private lemma intModFin_sub_cancel {m : ℕ} (hm : 0 < m) (z s : ℤ) :
    intModFin hm (((intModFin hm (z + s)).val : ℤ) - s) = intModFin hm z := by
  ext
  have h1 := coe_intModFin hm (((intModFin hm (z + s)).val : ℤ) - s)
  have h2 := coe_intModFin hm z
  have hmod : (((intModFin hm (z + s)).val : ℤ) - s) % (m : ℤ) = z % (m : ℤ) := by
    rw [coe_intModFin, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
  rw [hmod] at h1; omega

private lemma intModFin_add_sub_cancel {m : ℕ} (hm : 0 < m) (k : Fin m) (s : ℤ) :
    intModFin hm (((intModFin hm ((k.val : ℤ) + s)).val : ℤ) - s) = k :=
  (intModFin_sub_cancel hm (k.val : ℤ) s).trans (intModFin_coe hm k)

private lemma periodicStrip_shift_adj {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop} (hm : 0 < m)
    (s : ℤ) {x y : Fin m × Fin r} (h : (periodicStripGraph step m).Adj x y) :
    (periodicStripGraph step m).Adj
      (intModFin hm ((x.1 : ℤ) + s), x.2) (intModFin hm ((y.1 : ℤ) + s), y.2) := by
  rw [periodicStripGraph_adj] at h ⊢
  obtain ⟨hne, q, hstep⟩ := h
  refine ⟨fun heq ↦ hne ?_, ?_⟩
  · rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have hx := intModFin_add_sub_cancel hm x.1 s; have hy := intModFin_add_sub_cancel hm y.1 s
    rw [h1] at hx; exact Prod.ext (hx.symm.trans hy) h2
  · have hx := coe_intModFin_eq_sub_ediv hm ((x.1 : ℤ) + s)
    have hy := coe_intModFin_eq_sub_ediv hm ((y.1 : ℤ) + s)
    rcases hstep with hstep | hstep
    · refine ⟨q + ((y.1 : ℤ) + s) / (m : ℤ) - ((x.1 : ℤ) + s) / (m : ℤ), Or.inl ?_⟩
      convert hstep using 1; dsimp; rw [hx, hy]; ring
    · refine ⟨q + ((x.1 : ℤ) + s) / (m : ℤ) - ((y.1 : ℤ) + s) / (m : ℤ), Or.inr ?_⟩
      convert hstep using 1; dsimp; rw [hx, hy]; ring

/-- Rotational shift automorphism `(k, a) ↦ ((k + s) mod m, a)` of `periodicStripGraph step m`.
-/
def periodicStripShiftIso {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) {m : ℕ} (hm : 0 < m)
    (s : ℤ) : periodicStripGraph step m ≃g periodicStripGraph step m where
  toEquiv :=
    { toFun := fun x ↦ (intModFin hm ((x.1 : ℤ) + s), x.2)
      invFun := fun x ↦ (intModFin hm ((x.1 : ℤ) - s), x.2)
      left_inv := fun ⟨k, _⟩ ↦ Prod.ext (intModFin_add_sub_cancel hm k s) rfl
      right_inv := fun ⟨k, _⟩ ↦
        Prod.ext (by simpa [sub_eq_add_neg] using intModFin_add_sub_cancel hm k (-s)) rfl }
  map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ by
      have h' := periodicStrip_shift_adj hm (-s) h; dsimp at h'
      have hx : (intModFin hm (((intModFin hm ((x.1 : ℤ) + s)).val : ℤ) + -s), x.2) = x :=
        Prod.ext (by simpa [sub_eq_add_neg] using intModFin_add_sub_cancel hm x.1 s) rfl
      have hy : (intModFin hm (((intModFin hm ((y.1 : ℤ) + s)).val : ℤ) + -s), y.2) = y :=
        Prod.ext (by simpa [sub_eq_add_neg] using intModFin_add_sub_cancel hm y.1 s) rfl
      rwa [hx, hy] at h',
    periodicStrip_shift_adj hm s⟩

@[simp, grind =]
lemma periodicStripShiftIso_apply {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) {m : ℕ} (hm : 0 < m)
    (s : ℤ) (x : Fin m × Fin r) :
    periodicStripShiftIso step hm s x = (intModFin hm ((x.1 : ℤ) + s), x.2) := by rfl

@[simp, grind =]
lemma periodicStripShiftIso_symm_apply {r : ℕ} (step : Fin r → Fin r → ℤ → Prop) {m : ℕ}
    (hm : 0 < m) (s : ℤ) (x : Fin m × Fin r) :
    (periodicStripShiftIso step hm s).symm x = (intModFin hm ((x.1 : ℤ) - s), x.2) := by rfl

/-- Shift invariance of distances in `periodicStripGraph step m`: the distance from `x` to `y`
equals the distance from `(0, x.2)` to `((y.1 - x.1) mod m, y.2)`. -/
theorem periodicStripGraph_dist_shift {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop} (hm : 0 < m)
    (x y : Fin m × Fin r) :
    (periodicStripGraph step m).dist x y =
      (periodicStripGraph step m).dist (⟨0, hm⟩, x.2)
        (intModFin hm ((y.1 : ℤ) - (x.1 : ℤ)), y.2) := by
  rw [← (periodicStripShiftIso step hm (-(x.1 : ℤ))).dist_eq x y]
  simp [sub_eq_add_neg]

/-- Covering map from the unrolled strip `ℤ × Fin r` to the periodic strip `Fin m × Fin r`. -/
def stripProj {r m : ℕ} (hm : 0 < m) (x : ℤ × Fin r) : Fin m × Fin r :=
  (intModFin hm x.1, x.2)

@[simp, grind =]
lemma stripProj_apply {r m : ℕ} (hm : 0 < m) (x : ℤ × Fin r) :
    stripProj hm x = (intModFin hm x.1, x.2) := by rfl

private lemma zero_of_mul_eq_bounded {m : ℕ} (hm : 2 ≤ m) {d q : ℤ} (hbd : -1 ≤ d ∧ d ≤ 1)
    (heq : d = q * (m : ℤ)) : q = 0 := by
  by_contra hq
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have := Int.mul_le_mul_of_nonneg_right (by omega : q ≤ -1) (by omega : (0 : ℤ) ≤ m); omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) (by omega : (0 : ℤ) ≤ m); omega

/-- Covering graph homomorphism `unrolledStripGraph step →g periodicStripGraph step m` when
`2 ≤ m` and step offsets satisfy `|δ| ≤ 1`. -/
def stripProjHom {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop} (hm : 2 ≤ m)
    (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1) :
    unrolledStripGraph step →g periodicStripGraph step m where
  toFun := stripProj (by omega)
  map_rel' := fun {x y} hadj ↦ by
    rw [unrolledStripGraph_adj] at hadj
    obtain ⟨hne, hrel⟩ := hadj
    have hbd : -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 :=
      hrel.elim (fun h ↦ abs_le.mp (hstep _ _ _ h))
        (fun h ↦ by have := abs_le.mp (hstep _ _ _ h); omega)
    have hm0 : 0 < m := by omega
    rw [stripProj_apply, stripProj_apply, periodicStripGraph_adj]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hc : (((intModFin hm0 x.1).val : ℕ) : ℤ) = (((intModFin hm0 y.1).val : ℕ) : ℤ) := by
        rw [h1]
      rw [coe_intModFin_eq_sub_ediv, coe_intModFin_eq_sub_ediv] at hc
      have hdiff : y.1 - x.1 = (y.1 / (m : ℤ) - x.1 / (m : ℤ)) * (m : ℤ) := by linarith
      have hq0 := zero_of_mul_eq_bounded hm hbd hdiff
      rw [hq0, zero_mul] at hdiff
      exact Prod.ext (by omega) h2
    · have hx := coe_intModFin_eq_sub_ediv hm0 x.1
      have hy := coe_intModFin_eq_sub_ediv hm0 y.1
      rcases hrel with h | h
      · refine ⟨y.1 / (m : ℤ) - x.1 / (m : ℤ), Or.inl ?_⟩
        convert h using 1; dsimp; rw [hx, hy]; ring
      · refine ⟨x.1 / (m : ℤ) - y.1 / (m : ℤ), Or.inr ?_⟩
        convert h using 1; dsimp; rw [hx, hy]; ring

@[simp, grind =]
lemma stripProjHom_apply {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop} (hm : 2 ≤ m)
    (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1) (x : ℤ × Fin r) :
    stripProjHom hm hstep x = (intModFin (by omega) x.1, x.2) := by rfl

private lemma lift_ne_of_ne {r m : ℕ} {u v : Fin m × Fin r} (hne : u ≠ v) (q₀ q₁ : ℤ) :
    ((u.1 : ℤ) + q₀ * (m : ℤ), u.2) ≠ ((v.1 : ℤ) + q₁ * (m : ℤ), v.2) := by
  intro heq; apply hne
  rcases Prod.mk.inj heq with ⟨h1, h2⟩
  have hdiff : (u.1 : ℤ) - (v.1 : ℤ) = (q₁ - q₀) * (m : ℤ) := by linarith
  have hq0 : q₁ - q₀ = 0 := by
    by_contra hq; have hu := u.1.isLt; have hv := v.1.isLt
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · have := Int.mul_le_mul_of_nonneg_right (by omega : q₁ - q₀ ≤ -1) (by omega : (0 : ℤ) ≤ m)
      omega
    · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q₁ - q₀) (by omega : (0 : ℤ) ≤ m)
      omega
  rw [hq0, zero_mul] at hdiff
  exact Prod.ext (Fin.ext (by omega)) h2

/-- Edge-lifting lemma from `periodicStripGraph step m` to `unrolledStripGraph step`. -/
lemma exists_unrolled_adj_of_periodic_adj {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    {u v : Fin m × Fin r} (hadj : (periodicStripGraph step m).Adj u v) (q₀ : ℤ) :
    ∃ q₁ : ℤ, (unrolledStripGraph step).Adj
      ((u.1 : ℤ) + q₀ * (m : ℤ), u.2) ((v.1 : ℤ) + q₁ * (m : ℤ), v.2) := by
  rw [periodicStripGraph_adj] at hadj
  obtain ⟨hne, q, h | h⟩ := hadj
  · refine ⟨q + q₀, (unrolledStripGraph_adj ..).mpr ⟨lift_ne_of_ne hne q₀ _, Or.inl ?_⟩⟩
    convert h using 1; dsimp; ring
  · refine ⟨q₀ - q, (unrolledStripGraph_adj ..).mpr ⟨lift_ne_of_ne hne q₀ _, Or.inr ?_⟩⟩
    convert h using 1; dsimp; ring

/-- Path-lifting lemma: every walk in `periodicStripGraph step m` lifts from any starting fiber
coordinate `u.1 + q₀ * m` to a walk of equal length in `unrolledStripGraph step`. -/
theorem exists_unrolled_walk_of_periodic_walk {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    {u v : Fin m × Fin r} (p : (periodicStripGraph step m).Walk u v) (q₀ : ℤ) :
    ∃ (q : ℤ) (p' : (unrolledStripGraph step).Walk
        ((u.1 : ℤ) + q₀ * (m : ℤ), u.2) ((v.1 : ℤ) + q * (m : ℤ), v.2)),
      p'.length = p.length := by
  induction p generalizing q₀ with
  | nil => exact ⟨q₀, SimpleGraph.Walk.nil, rfl⟩
  | @cons x y z hxy rest ih =>
    obtain ⟨q₁, hxy'⟩ := exists_unrolled_adj_of_periodic_adj hxy q₀
    obtain ⟨q, rest', hlen⟩ := ih q₁
    exact ⟨q, SimpleGraph.Walk.cons hxy' rest', by simp [hlen]⟩

/-- Connectedness of `unrolledStripGraph step` transfers to `periodicStripGraph step m` whenever
`2 ≤ m` and step offsets satisfy `|δ| ≤ 1`. -/
theorem periodicStripGraph_connected {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) :
    (periodicStripGraph step m).Connected := by
  obtain ⟨⟨_, a₀⟩⟩ := hconn.nonempty
  have : Nonempty (Fin m × Fin r) := ⟨(⟨0, by omega⟩, a₀)⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : stripProjHom hm hstep ((u.1 : ℤ), u.2) = u := by simp [stripProjHom_apply]
  have hv : stripProjHom hm hstep ((v.1 : ℤ), v.2) = v := by simp [stripProjHom_apply]
  rw [← hu, ← hv]
  exact (hconn ((u.1 : ℤ), u.2) ((v.1 : ℤ), v.2)).map (stripProjHom hm hstep)

private lemma periodicStripGraph_dist_le_unrolled {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) (a b : Fin r) (k : Fin m) (q : ℤ) :
    (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) + q * (m : ℤ), b) := by
  have h0 : stripProjHom hm hstep (0, a) = (⟨0, by omega⟩, a) := by simp
  have hk : stripProjHom hm hstep ((k.val : ℤ) + q * (m : ℤ), b) = (k, b) := by
    simp [stripProjHom_apply]
  rw [← h0, ← hk]
  exact (stripProjHom hm hstep).dist_le (hconn _ _)

private lemma exists_wrap_dist_le_periodic {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) (a b : Fin r) (k : Fin m) :
    ∃ q : ℤ, (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) + q * (m : ℤ), b) ≤
      (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) := by
  obtain ⟨p, hp⟩ := (periodicStripGraph_connected hm hstep hconn).exists_walk_length_eq_dist
    (⟨0, by omega⟩, a) (k, b)
  obtain ⟨q, p', hp'⟩ := exists_unrolled_walk_of_periodic_walk p 0
  have h0_eq : (((⟨0, by omega⟩ : Fin m).val : ℤ) + 0 * (m : ℤ), a) = (0, a) := by simp
  exact ⟨q, hp ▸ hp' ▸ h0_eq ▸ SimpleGraph.dist_le p'⟩

/-- Quotient path-lifting distance formula on `periodicStripGraph step m`: when two wrap sheets
`q = 0` and `q = -1` minimize the unrolled distance over all `q : ℤ`, the periodic distance equals
the minimum of those two sheets. -/
theorem periodicStripGraph_dist_eq_min {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) (a b : Fin r) (k : Fin m)
    (hwrap : ∀ q : ℤ,
      min ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b))
          ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b)) ≤
        (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) + q * (m : ℤ), b)) :
    (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) =
      min ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b))
          ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b)) := by
  have h0 : (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b) := by
    simpa using periodicStripGraph_dist_le_unrolled hm hstep hconn a b k 0
  have hm1 : (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b) := by
    simpa [sub_eq_add_neg] using periodicStripGraph_dist_le_unrolled hm hstep hconn a b k (-1)
  obtain ⟨q, hq⟩ := exists_wrap_dist_le_periodic hm hstep hconn a b k
  exact le_antisymm (le_min h0 hm1) ((hwrap q).trans hq)

private lemma mono_on_pos {d : ℤ → ℕ} (hpos : ∀ z : ℤ, 1 ≤ z → d z ≤ d (z + 1)) :
    ∀ {x y : ℤ}, 1 ≤ x → x ≤ y → d x ≤ d y := by
  intro x y hx hxy
  have hstep : ∀ t : ℕ, d x ≤ d (x + (t : ℤ)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show x + ((t + 1 : ℕ) : ℤ) = x + (t : ℤ) + 1 by omega]
      exact ih.trans (hpos (x + (t : ℤ)) (by omega))
  have ht : x + ((y - x).toNat : ℤ) = y := by omega
  have h := hstep (y - x).toNat
  rwa [ht] at h

private lemma anti_on_neg {d : ℤ → ℕ} (hneg : ∀ z : ℤ, z ≤ -1 → d z ≤ d (z - 1)) :
    ∀ {x y : ℤ}, y ≤ x → x ≤ -1 → d x ≤ d y := by
  intro x y hyx hx
  have hstep : ∀ t : ℕ, d x ≤ d (x - (t : ℤ)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show x - ((t + 1 : ℕ) : ℤ) = x - (t : ℤ) - 1 by omega]
      exact ih.trans (hneg (x - (t : ℤ)) (by omega))
  have ht : x - ((x - y).toNat : ℤ) = y := by omega
  have h := hstep (x - y).toNat
  rwa [ht] at h

/-- Three-sheet wrap bound under ray monotonicity on `z ≥ 1` and `z ≤ -1`. -/
theorem min₃_wrap_le_of_ray_mono {d : ℤ → ℕ}
    (hpos : ∀ z : ℤ, 1 ≤ z → d z ≤ d (z + 1)) (hneg : ∀ z : ℤ, z ≤ -1 → d z ≤ d (z - 1))
    {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) (q : ℤ) :
    min (min (d (k : ℤ)) (d ((k : ℤ) - (m : ℤ)))) (d ((k : ℤ) + (m : ℤ))) ≤
      d ((k : ℤ) + q * (m : ℤ)) := by
  rcases (by omega : q ≤ -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ 2 ≤ q) with
      hq | rfl | rfl | rfl | hq
  · have hqm := Int.mul_le_mul_of_nonneg_right hq (by omega : (0 : ℤ) ≤ m)
    have := anti_on_neg hneg (x := (k : ℤ) - (m : ℤ)) (y := (k : ℤ) + q * (m : ℤ))
      (by omega) (by omega)
    omega
  · simp [sub_eq_add_neg]
  · simp
  · simp
  · have hqm := Int.mul_le_mul_of_nonneg_right hq (by omega : (0 : ℤ) ≤ m)
    have := mono_on_pos hpos (x := (k : ℤ) + (m : ℤ)) (y := (k : ℤ) + q * (m : ℤ))
      (by omega) (by omega)
    omega

/-- Three-sheet periodic distance formula requiring only ray monotonicity on `z ≥ 1` and
`z ≤ -1`. -/
theorem periodicStripGraph_dist_eq_min₃ {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) (a b : Fin r) (k : Fin m)
    (hpos : ∀ z : ℤ, 1 ≤ z →
      (unrolledStripGraph step).dist (0, a) (z, b) ≤
        (unrolledStripGraph step).dist (0, a) (z + 1, b))
    (hneg : ∀ z : ℤ, z ≤ -1 →
      (unrolledStripGraph step).dist (0, a) (z, b) ≤
        (unrolledStripGraph step).dist (0, a) (z - 1, b)) :
    (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) =
      min (min ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b))
               ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b)))
          ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ) + (m : ℤ), b)) := by
  have h0 : (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b) := by
    simpa using periodicStripGraph_dist_le_unrolled hm hstep hconn a b k 0
  have hm1 : (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b) := by
    simpa [sub_eq_add_neg] using periodicStripGraph_dist_le_unrolled hm hstep hconn a b k (-1)
  have hp1 : (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) ≤
      (unrolledStripGraph step).dist (0, a) ((k.val : ℤ) + (m : ℤ), b) := by
    simpa using periodicStripGraph_dist_le_unrolled hm hstep hconn a b k 1
  obtain ⟨q, hq⟩ := exists_wrap_dist_le_periodic hm hstep hconn a b k
  exact le_antisymm (le_min (le_min h0 hm1) hp1)
    ((min₃_wrap_le_of_ray_mono hpos hneg hm k.isLt q).trans hq)

/-- Two-sheet wrap bound: if `d : ℤ → ℕ` is nondecreasing on `z ≥ 1`, nonincreasing on `z ≤ -1`,
and satisfies `d 0 ≤ d 2`, then `min (d k) (d (k - m)) ≤ d (k + q * m)` for every `2 ≤ m`,
`k < m`, and `q : ℤ`. -/
theorem min_wrap_le_of_strip_mono {d : ℤ → ℕ}
    (hpos : ∀ z : ℤ, 1 ≤ z → d z ≤ d (z + 1)) (hneg : ∀ z : ℤ, z ≤ -1 → d z ≤ d (z - 1))
    (h02 : d 0 ≤ d 2) {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) (q : ℤ) :
    min (d (k : ℤ)) (d ((k : ℤ) - (m : ℤ))) ≤ d ((k : ℤ) + q * (m : ℤ)) := by
  have h3 := min₃_wrap_le_of_ray_mono hpos hneg hm hk q
  have h1 : d (k : ℤ) ≤ d ((k : ℤ) + (m : ℤ)) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using h02.trans (mono_on_pos hpos (x := 2) (y := (m : ℤ)) (by omega) (by omega))
    · exact mono_on_pos hpos (x := (k : ℤ)) (y := (k : ℤ) + (m : ℤ)) (by omega) (by omega)
  omega

/-- Combined two-sheet periodic distance theorem under ray monotonicity and `dZ 0 ≤ dZ 2`. -/
theorem periodicStripGraph_dist_eq_min_of_strip_mono {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hm : 2 ≤ m) (hstep : ∀ a b δ, step a b δ → |δ| ≤ 1)
    (hconn : (unrolledStripGraph step).Connected) (a b : Fin r) (k : Fin m)
    (hpos : ∀ z : ℤ, 1 ≤ z →
      (unrolledStripGraph step).dist (0, a) (z, b) ≤
        (unrolledStripGraph step).dist (0, a) (z + 1, b))
    (hneg : ∀ z : ℤ, z ≤ -1 →
      (unrolledStripGraph step).dist (0, a) (z, b) ≤
        (unrolledStripGraph step).dist (0, a) (z - 1, b))
    (h02 : (unrolledStripGraph step).dist (0, a) (0, b) ≤
        (unrolledStripGraph step).dist (0, a) (2, b)) :
    (periodicStripGraph step m).dist (⟨0, by omega⟩, a) (k, b) =
      min ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ), b))
          ((unrolledStripGraph step).dist (0, a) ((k.val : ℤ) - (m : ℤ), b)) :=
  periodicStripGraph_dist_eq_min hm hstep hconn a b k
    (min_wrap_le_of_strip_mono hpos hneg h02 hm k.isLt)

end PeriodicStrip

end Papers.arxiv_2105_07808
