module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Samir Kabbaj,
   "Independence, infinite dimension, and operators", arXiv:2107.11834,
   https://arxiv.org/abs/2107.11834. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice

/-!
# Order Projections and Iterative Upper-Bound Lemmas

This module formalizes the order-theoretic definitions and iterative upper-bound lemmas on
preorders and join-semilattices from Section 3 of Nizar El Idrissi and Samir Kabbaj,
*Independence, infinite dimension, and operators* (`arXiv:2107.11834`).

## Main declarations

- `IsOrderProjection`: predicate characterizing monotone idempotent self-maps `p : P → P` on a
  preordered type `P`, together with `isOrderProjection_def`, `isOrderProjection_iff`,
  `IsOrderProjection.monotone`, `IsOrderProjection.idem`, `isOrderProjection_id`,
  `IsOrderProjection.apply_le_of_le`, and `IsOrderProjection.iterate_succ`.
- `le_projection_iterate`: if `p` is an order projection on a preorder `P`, `f` is monotone with
  `f (p b) ≤ p (f b)`, `a (n + 1) ≤ f (a n)` for all `n`, and `f b ≤ a 0 ≤ p b`, then
  `a n ≤ p b` for all `n : ℕ`.
- `double_le_projection_iterate`: join-semilattice extension to a double sequence `a : ℕ → ℕ → S`
  and monotone sequence `b : ℕ → S`, bounding `a m₀ n ≤ p (b m₀)` for all `n : ℕ`.
- `seq_le_projection_iterate`: specialization of `double_le_projection_iterate` to shifted
  sequences `a m n = e (m + n)`, yielding `e (m₀ + n) ≤ p (b m₀)` for all `n : ℕ`.

## Source correspondence

- `IsOrderProjection`, `isOrderProjection_def`, `isOrderProjection_iff`,
  `IsOrderProjection.monotone`, `IsOrderProjection.idem`: Section 3, definition of a projection
  on a preordered set.
- `le_projection_iterate`: `\label{lemmaa0LEQp(b)ImpliesanLEQp(b)}`.
- `double_le_projection_iterate`: `\label{lemmaam0LEQp(bm)ImpliesamnLEQp(bm)}`.
- `seq_le_projection_iterate`: `\label{lemmaemLEQp(bm)Impliesem+nLEQp(bm)}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11834

/-- An order projection (monotone idempotent self-map) on a preordered type `P`. -/
def IsOrderProjection {P : Type*} [Preorder P] (p : P → P) : Prop :=
  Monotone p ∧ ∀ x : P, p (p x) = p x

/-- Unfolding characterization of `IsOrderProjection`. -/
theorem isOrderProjection_def {P : Type*} [Preorder P] (p : P → P) :
    IsOrderProjection p = (Monotone p ∧ ∀ x : P, p (p x) = p x) :=
  rfl

@[simp, grind =]
theorem isOrderProjection_iff {P : Type*} [Preorder P] (p : P → P) :
    IsOrderProjection p ↔ Monotone p ∧ ∀ x : P, p (p x) = p x :=
  Iff.rfl

/-- An order projection is monotone. -/
theorem IsOrderProjection.monotone {P : Type*} [Preorder P] {p : P → P}
    (hp : IsOrderProjection p) : Monotone p :=
  hp.1

/-- An order projection is idempotent. -/
theorem IsOrderProjection.idem {P : Type*} [Preorder P] {p : P → P}
    (hp : IsOrderProjection p) (x : P) : p (p x) = p x :=
  hp.2 x

/-- The identity self-map on a preordered type is an order projection. -/
theorem isOrderProjection_id {P : Type*} [Preorder P] :
    IsOrderProjection (id : P → P) :=
  ⟨monotone_id, fun _ ↦ rfl⟩

/-- If `x ≤ p y` for an order projection `p`, then `p x ≤ p y`. -/
theorem IsOrderProjection.apply_le_of_le {P : Type*} [Preorder P] {p : P → P}
    (hp : IsOrderProjection p) {x y : P} (h : x ≤ p y) :
    p x ≤ p y :=
  (hp.monotone h).trans (hp.idem y).le

/-- Every positive iterate of an order projection agrees with the projection itself. -/
theorem IsOrderProjection.iterate_succ {P : Type*} [Preorder P] {p : P → P}
    (hp : IsOrderProjection p) (n : ℕ) (x : P) :
    p^[n + 1] x = p x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hp.idem]

/-- Iterative upper bound along a single sequence in a preorder under an order projection `p` and
a monotone map `f`: if `f (p b) ≤ p (f b)`, `a (n + 1) ≤ f (a n)` for all `n`, and
`f b ≤ a 0 ≤ p b`, then `a n ≤ p b` for every `n : ℕ`. -/
theorem le_projection_iterate {P : Type*} [Preorder P] {a : ℕ → P} {b : P} {p f : P → P}
    (hp : IsOrderProjection p) (hf : Monotone f) (hfp : f (p b) ≤ p (f b))
    (ha : ∀ n, a (n + 1) ≤ f (a n)) (hb : f b ≤ a 0) (ha0 : a 0 ≤ p b) (n : ℕ) :
    a n ≤ p b := by
  induction n with
  | zero => exact ha0
  | succ n ih =>
    calc
      a (n + 1) ≤ f (a n) := ha n
      _ ≤ f (p b) := hf ih
      _ ≤ p (f b) := hfp
      _ ≤ p (a 0) := hp.monotone hb
      _ ≤ p (p b) := hp.monotone ha0
      _ = p b := hp.idem b

private lemma map_finset_sup'_le {α S : Type*} [SemilatticeSup S] {f : S → S}
    (hf : Monotone f) (s : Finset α) (hs : s.Nonempty) (g : α → S) :
    s.sup' hs (fun i ↦ f (g i)) ≤ f (s.sup' hs g) :=
  Finset.sup'_le hs _ fun _ hi ↦ hf (Finset.le_sup' g hi)

private lemma sup'_range_succ_le_of_step {S : Type*} [SemilatticeSup S] {p : S → S}
    (hp : IsOrderProjection p) {b : ℕ → S} (hb : Monotone b) {u : ℕ → S}
    (hub : ∀ m, u m ≤ p (b (m + 1))) (m₀ : ℕ) (hum : u m₀ ≤ p (b m₀)) :
    (Finset.range (m₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩ u ≤ p (b m₀) := by
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hlt
  · exact hum
  · exact (hub i).trans (hp.monotone (hb hlt))

/-- Iterative upper bound along a double sequence `a : ℕ → ℕ → S` in a join-semilattice `S`
relative to an order projection `p` and a monotone sequence `b : ℕ → S`: if `a m 0 ≤ p (b (m + 1))`
for all `m`, `f` is monotone with `f (p (b m₀)) ≤ p (f (b m₀))`, `a m (n + 1) ≤ f (a m n)` for all
`m, n`, `f (b m₀) ≤ ⋁_{i ≤ m₀} a i 0`, and `a m₀ 0 ≤ p (b m₀)`, then `a m₀ n ≤ p (b m₀)` for
every `n : ℕ`. -/
theorem double_le_projection_iterate {S : Type*} [SemilatticeSup S] {p f : S → S}
    {a : ℕ → ℕ → S} {b : ℕ → S} {m₀ : ℕ}
    (hp : IsOrderProjection p) (hb : Monotone b)
    (hab : ∀ m, a m 0 ≤ p (b (m + 1))) (hf : Monotone f)
    (hfp : f (p (b m₀)) ≤ p (f (b m₀))) (ha : ∀ m n, a m (n + 1) ≤ f (a m n))
    (hfb : f (b m₀) ≤ (Finset.range (m₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩ (fun i ↦ a i 0))
    (ha0 : a m₀ 0 ≤ p (b m₀)) (n : ℕ) :
    a m₀ n ≤ p (b m₀) := by
  let hne : (Finset.range (m₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩
  let aSup : ℕ → S := fun k ↦ (Finset.range (m₀ + 1)).sup' hne (fun i ↦ a i k)
  have haSup0 : aSup 0 ≤ p (b m₀) :=
    sup'_range_succ_le_of_step hp hb hab m₀ ha0
  have haSupStep : ∀ k, aSup (k + 1) ≤ f (aSup k) := by
    intro k
    calc
      aSup (k + 1) ≤ (Finset.range (m₀ + 1)).sup' hne (fun i ↦ f (a i k)) :=
        Finset.sup'_mono_fun fun i _ ↦ ha i k
      _ ≤ f (aSup k) := map_finset_sup'_le hf _ hne (fun i ↦ a i k)
  have hle : aSup n ≤ p (b m₀) :=
    le_projection_iterate hp hf hfp haSupStep hfb haSup0 n
  exact (Finset.le_sup' (fun i ↦ a i n) (Finset.mem_range.mpr (Nat.lt_succ_self m₀))).trans hle

/-- Iterative upper bound along a single sequence `e : ℕ → S` in a join-semilattice `S` relative
to an order projection `p` and a monotone sequence `b : ℕ → S`: if `e n ≤ p (b (n + 1))` for all
`n`, `f` is monotone with `f (p (b m₀)) ≤ p (f (b m₀))`, `e (n + 1) ≤ f (e n)` for all `n`,
`f (b m₀) ≤ ⋁_{i ≤ m₀} e i`, and `e m₀ ≤ p (b m₀)`, then `e (m₀ + n) ≤ p (b m₀)` for every
`n : ℕ`. -/
theorem seq_le_projection_iterate {S : Type*} [SemilatticeSup S] {p f : S → S}
    {e b : ℕ → S} {m₀ : ℕ}
    (hp : IsOrderProjection p) (hb : Monotone b)
    (heb : ∀ n, e n ≤ p (b (n + 1))) (hf : Monotone f)
    (hfp : f (p (b m₀)) ≤ p (f (b m₀))) (he : ∀ n, e (n + 1) ≤ f (e n))
    (hfb : f (b m₀) ≤ (Finset.range (m₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩ e)
    (hem : e m₀ ≤ p (b m₀)) (n : ℕ) :
    e (m₀ + n) ≤ p (b m₀) := by
  refine double_le_projection_iterate (a := fun m k ↦ e (m + k)) hp hb heb hf hfp ?_ hfb hem n
  intro m k
  rw [← Nat.add_assoc]
  exact he (m + k)

end Papers.arxiv_2107_11834
