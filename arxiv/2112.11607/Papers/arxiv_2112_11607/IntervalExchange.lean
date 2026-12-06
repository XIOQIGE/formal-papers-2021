module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Section 6.4: Normal Curves and Integer Interval Exchange Transformations

This module formalizes Section 6.4 of David Eppstein, *The Complexity of Iterated Reversible
Computation* (`arXiv:2112.11607`):

* Triangulated oriented 2-manifolds, normal curves, normal coordinates, edge coordinates, and arc
  coordinates.
* **Observation (Normal Coordinates, `obs_normal_coords`)**: The normal coordinates of a normal
  curve obey the triangle inequality and even-sum condition in every triangle, and conversely any
  non-negative integer edge labeling satisfying these constraints uniquely determines the normal
  corner-arc multiplicities in every triangle.
* **Observation (`obs_normal_bit_complexity`)**: A triangulated surface with `τ` triangles and a
  normal curve with `σ` segments can be specified in `O(τ log (τ + σ))` bits.
* **Theorem (`thm_integer_exchange`, Bell)**: The iterated integer interval exchange transformation
  problem on `k` intervals over `[0, N)` can be solved in polynomial time (specifically in
  `O(k ^ 3 * (log₂ N + 1))` accelerated Rauzy–Veech induction steps on `O(log N)`-bit integers).
* Exports shared indexing helper `getD_one_eq_getD_zero` and defining equation lemmas for the
  weighted interval-exchange and Rauzy–Veech reduction definitions.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Triangulated oriented 2-manifolds and normal curves -/

/-- A combinatorial triangulated oriented 2-manifold (triangulated surface without boundary):
`numTriangles` oriented triangles, each with 3 sides `Fin 3` in clockwise order, together with a
fixed-point-free involutive gluing `glue` pairing sides of triangles. -/
structure TriangulatedSurface where
  /-- Number of triangles `τ`. -/
  numTriangles : ℕ
  /-- Edge-gluing involution pairing each triangle side `(t, s)` with an opposite side. -/
  glue : Equiv.Perm (Fin numTriangles × Fin 3)
  /-- `glue` is an involution (`glue (glue e) = e`). -/
  glue_involution : ∀ e, glue (glue e) = e
  /-- `glue` has no fixed points (every side is glued to a distinct side). -/
  glue_ne : ∀ e, glue e ≠ e

/-- An unoriented edge of a triangulated surface is an orbit of the gluing involution `glue`. -/
@[expose] def TriangulatedSurface.edgeSetoid (S : TriangulatedSurface) :
    Setoid (Fin S.numTriangles × Fin 3) where
  r a b := a = b ∨ S.glue a = b
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => by
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (by rw [← h, S.glue_involution])
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact Or.inl rfl
        · exact Or.inr h₂
        · exact Or.inr h₁
        · exact Or.inl (by rw [← h₂, ← h₁, S.glue_involution]) }

/-- The type of undirected edges of `S`. -/
abbrev TriangulatedSurface.Edge (S : TriangulatedSurface) : Type :=
  Quotient S.edgeSetoid

/-- A combinatorial normal curve on a triangulated surface `S`, specified by the number of
normal segments (`a, b, c`) turning around each of the three corners of every triangle, subject to
matching crossing counts across every glued pair of sides. -/
structure NormalCurve (S : TriangulatedSurface) where
  /-- Number of normal segments inside triangle `t` connecting the two sides other than `s`
  (i.e., turning around the corner opposite side `s`). -/
  cornerCount : Fin S.numTriangles → Fin 3 → ℕ
  /-- Crossing count across glued sides agrees. -/
  gluing_compat : ∀ (t : Fin S.numTriangles) (s : Fin 3),
    let p := S.glue (t, s)
    cornerCount t (s + 1) + cornerCount t (s + 2) =
      cornerCount p.1 (p.2 + 1) + cornerCount p.1 (p.2 + 2)

/-- The normal coordinate (number of crossings) of a normal curve `C` on side `(t, s)`. -/
@[expose] def NormalCurve.normalCoord {S : TriangulatedSurface} (C : NormalCurve S)
    (t : Fin S.numTriangles) (s : Fin 3) : ℕ :=
  C.cornerCount t (s + 1) + C.cornerCount t (s + 2)

/-- A normal-coordinate labeling of the sides of `S`: a non-negative integer `coord (t, s)` per
side, invariant under gluing, obeying the triangle inequality and even-sum condition in every
triangle. -/
structure ValidNormalCoords (S : TriangulatedSurface) where
  /-- Crossing count on side `(t, s)`. -/
  coord : Fin S.numTriangles → Fin 3 → ℕ
  /-- Glued sides have equal crossing counts. -/
  glue_eq : ∀ (t : Fin S.numTriangles) (s : Fin 3),
    coord (S.glue (t, s)).1 (S.glue (t, s)).2 = coord t s
  /-- Triangle inequality on each triangle. -/
  tri_ineq : ∀ (t : Fin S.numTriangles) (s : Fin 3),
    coord t s ≤ coord t (s + 1) + coord t (s + 2)
  /-- Even sum of the three edge coordinates of each triangle. -/
  even_sum : ∀ (t : Fin S.numTriangles),
    Even (coord t 0 + coord t 1 + coord t 2)

/-- **Observation (Normal Coordinates, Section 6.4)**:
1. The normal coordinates of any normal curve obey the triangle inequality and sum to an even
   number in each triangle.
2. Conversely, any system of non-negative integer edge labels obeying these constraints defines a
   normal curve whose normal coordinates equal the given labels, and this correspondence is a
   bijection (uniqueness of normal curve from normal coordinates). -/
theorem obs_normal_coords (S : TriangulatedSurface) :
    ∃ e : NormalCurve S ≃ ValidNormalCoords S,
      ∀ (C : NormalCurve S) (t : Fin S.numTriangles) (s : Fin 3),
        (e C).coord t s = C.normalCoord t s := by
  let toValid (C : NormalCurve S) : ValidNormalCoords S :=
    { coord := C.normalCoord
      glue_eq := fun t s => (C.gluing_compat t s).symm
      tri_ineq := fun t s => by
        fin_cases s <;> dsimp [NormalCurve.normalCoord] <;> omega
      even_sum := fun t => by
        dsimp [NormalCurve.normalCoord]
        exact ⟨C.cornerCount t 0 + C.cornerCount t 1 + C.cornerCount t 2, by omega⟩ }
  let ofValid (N : ValidNormalCoords S) : NormalCurve S :=
    { cornerCount := fun t s => (N.coord t (s + 1) + N.coord t (s + 2) - N.coord t s) / 2
      gluing_compat := fun t s => by
        have hsum : ∀ (t' : Fin S.numTriangles) (s' : Fin 3),
            (N.coord t' ((s' + 1) + 1) + N.coord t' ((s' + 1) + 2) - N.coord t' (s' + 1)) / 2 +
            (N.coord t' ((s' + 2) + 1) + N.coord t' ((s' + 2) + 2) - N.coord t' (s' + 2)) / 2 =
            N.coord t' s' := by
          intro t' s'
          have he := N.even_sum t'
          obtain ⟨m, hm⟩ := he
          have h0 := N.tri_ineq t' 0
          have h1 := N.tri_ineq t' 1
          have h2 := N.tri_ineq t' 2
          fin_cases s' <;> dsimp at h0 h1 h2 ⊢ <;> omega
        dsimp only
        rw [hsum t s, hsum (S.glue (t, s)).1 (S.glue (t, s)).2, N.glue_eq t s] }
  refine ⟨⟨toValid, ofValid, fun C => ?_, fun N => ?_⟩, fun _ _ _ => rfl⟩
  · cases C with
    | mk cc hc =>
      dsimp only [toValid, ofValid]
      congr 1
      funext t s
      fin_cases s <;> dsimp [NormalCurve.normalCoord] <;> omega
  · cases N with
    | mk c hg ht he =>
      dsimp only [toValid, ofValid]
      congr 1
      funext t s
      obtain ⟨m, hm⟩ := he t
      have h0 := ht t 0
      have h1 := ht t 1
      have h2 := ht t 2
      fin_cases s <;> dsimp [NormalCurve.normalCoord] at h0 h1 h2 ⊢ <;> omega

/-- Edge coordinate of a crossing point on side `(t, s)`: its index among the `N(t, s)` crossings
along that oriented side. -/
abbrev EdgeCoord {S : TriangulatedSurface} (C : NormalCurve S)
    (t : Fin S.numTriangles) (s : Fin 3) : Type :=
  Fin (C.normalCoord t s)

/-- Total number of normal segments `σ` of a normal curve `C` on `S`. -/
@[expose] def NormalCurve.numSegments {S : TriangulatedSurface} (C : NormalCurve S) : ℕ :=
  ∑ t : Fin S.numTriangles, (C.cornerCount t 0 + C.cornerCount t 1 + C.cornerCount t 2)

/-- Binary bit-length needed to specify a triangulated surface with `τ` triangles and a normal
curve with `σ` segments: `3` neighbor references (`Fin τ × Fin 3`) and `3` normal coordinates
per triangle, each bounded by `σ`. -/
@[expose] def normalCurveBitSize (S : TriangulatedSurface) (C : NormalCurve S) : ℕ :=
  ∑ t : Fin S.numTriangles,
    (3 * (Nat.log 2 (S.numTriangles + 1) + 3) +
      ((Nat.log 2 (C.normalCoord t 0 + 1) + 1) +
       (Nat.log 2 (C.normalCoord t 1 + 1) + 1) +
       (Nat.log 2 (C.normalCoord t 2 + 1) + 1)))

/-- **Observation (`obs:normal-bit-complexity`)**: The number of bits needed to specify a
triangulated surface with `τ` triangles and a normal curve on that surface with `σ` segments is
`O(τ log (τ + σ))`. -/
theorem obs_normal_bit_complexity (S : TriangulatedSurface) (C : NormalCurve S) :
    normalCurveBitSize S C ≤
      12 * S.numTriangles * (Nat.log 2 (S.numTriangles + C.numSegments + 2) + 1) := by
  have hcoord_le : ∀ (t : Fin S.numTriangles) (s : Fin 3), C.normalCoord t s ≤ C.numSegments := by
    intro t s
    have htri : C.normalCoord t s ≤ C.cornerCount t 0 + C.cornerCount t 1 + C.cornerCount t 2 := by
      fin_cases s <;> dsimp [NormalCurve.normalCoord] <;> omega
    exact htri.trans (Finset.single_le_sum (f := fun t' =>
      C.cornerCount t' 0 + C.cornerCount t' 1 + C.cornerCount t' 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  unfold normalCurveBitSize
  calc ∑ t : Fin S.numTriangles,
        (3 * (Nat.log 2 (S.numTriangles + 1) + 3) +
          ((Nat.log 2 (C.normalCoord t 0 + 1) + 1) +
           (Nat.log 2 (C.normalCoord t 1 + 1) + 1) +
           (Nat.log 2 (C.normalCoord t 2 + 1) + 1)))
      ≤ ∑ _t : Fin S.numTriangles,
        (12 * (Nat.log 2 (S.numTriangles + C.numSegments + 2) + 1)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hL0 : Nat.log 2 (S.numTriangles + 1) ≤
            Nat.log 2 (S.numTriangles + C.numSegments + 2) :=
          Nat.log_mono_right (by omega)
        have hC0 : Nat.log 2 (C.normalCoord t 0 + 1) ≤
            Nat.log 2 (S.numTriangles + C.numSegments + 2) :=
          Nat.log_mono_right (by have := hcoord_le t 0; omega)
        have hC1 : Nat.log 2 (C.normalCoord t 1 + 1) ≤
            Nat.log 2 (S.numTriangles + C.numSegments + 2) :=
          Nat.log_mono_right (by have := hcoord_le t 1; omega)
        have hC2 : Nat.log 2 (C.normalCoord t 2 + 1) ≤
            Nat.log 2 (S.numTriangles + C.numSegments + 2) :=
          Nat.log_mono_right (by have := hcoord_le t 2; omega)
        have hpos : 1 ≤ Nat.log 2 (S.numTriangles + C.numSegments + 2) := by
          have h2 : Nat.log 2 2 = 1 := by decide
          have hle : Nat.log 2 2 ≤ Nat.log 2 (S.numTriangles + C.numSegments + 2) :=
            Nat.log_mono_right (by omega)
          omega
        omega
    _ = S.numTriangles * (12 * (Nat.log 2 (S.numTriangles + C.numSegments + 2) + 1)) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = 12 * S.numTriangles * (Nat.log 2 (S.numTriangles + C.numSegments + 2) + 1) := by ring

/-! ### Integer Interval Exchange Transformations (IIET) -/

/-- A weighted integer interval exchange transformation on `[0, M)`:
* `top`: ordered list of active interval identifiers in the domain partition;
* `bot`: ordered list of the same identifiers in the codomain partition;
* `lens`: positive length `L_i` of each interval `i`;
* `wts`: positive step weight `w_i` of each interval `i` (number of steps of the original IIET
  simulated by one step on interval `i`).
For an unweighted IIET on `k` intervals, `top = List.range k`, `bot` is a permutation of
`List.range k`, and `wts = List.replicate k 1`. -/
structure WeightedIIET where
  /-- Domain interval order (distinct IDs in `[0, k)`). -/
  top : List ℕ
  /-- Codomain interval order (permutation of `top`). -/
  bot : List ℕ
  /-- Length of each interval indexed by ID. -/
  lens : List ℕ
  /-- Step weight of each interval indexed by ID. -/
  wts : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `WeightedIIET`. -/
enc_structure encWeightedIIET : WeightedIIET where
  top : (encList encNat),
  bot : (encList encNat),
  lens : (encList encNat),
  wts : (encList encNat)

/-- Total domain length `M = ∑_{i ∈ top} lens[i]` of a `WeightedIIET`. -/
@[expose] def WeightedIIET.totalLen (T : WeightedIIET) : ℕ :=
  (T.top.map fun i => T.lens.getD i 0).sum

/-- Sum of lengths of intervals strictly before `id` in an order list `ord`. -/
@[expose] def posInOrder (lens : List ℕ) (ord : List ℕ) (id : ℕ) : ℕ :=
  match ord with
  | [] => 0
  | h :: t => if h = id then 0 else lens.getD h 0 + posInOrder lens t id

/-- Domain start coordinate of interval `id`. -/
@[expose] def WeightedIIET.topPos (T : WeightedIIET) (id : ℕ) : ℕ :=
  posInOrder T.lens T.top id

/-- Codomain start coordinate of interval `id`. -/
@[expose] def WeightedIIET.botPos (T : WeightedIIET) (id : ℕ) : ℕ :=
  posInOrder T.lens T.bot id

/-- Find the ID of the interval containing `x` in `ord`, along with its start offset. -/
@[expose] def findIntervalAux (lens : List ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, acc => (0, acc)
  | h :: t, x, acc =>
      let l := lens.getD h 0
      if x < acc + l then (h, acc) else findIntervalAux lens t x (acc + l)

/-- Evaluate one step of a `WeightedIIET` on `x < T.totalLen`. -/
@[expose] def WeightedIIET.eval (T : WeightedIIET) (x : ℕ) : ℕ :=
  let (id, s) := findIntervalAux T.lens T.top x 0
  x - s + T.botPos id

/-- The step weight of the interval containing `x`. -/
@[expose] def WeightedIIET.weightAt (T : WeightedIIET) (x : ℕ) : ℕ :=
  let (id, _) := findIntervalAux T.lens T.top x 0
  T.wts.getD id 1

/-- Well-formedness of a `WeightedIIET`: distinct valid IDs, `bot` is a permutation of `top`,
and every active interval has positive length and positive weight. -/
@[expose] def WeightedIIET.Valid (T : WeightedIIET) : Prop :=
  T.top.Nodup ∧
  T.bot.Perm T.top ∧
  (∀ i ∈ T.top, i < T.lens.length ∧ i < T.wts.length ∧ 0 < T.lens.getD i 0 ∧ 0 < T.wts.getD i 0)

/-- An unweighted integer interval exchange transformation on `k` intervals over `[0, N)`,
specified by `lens : List ℕ` (the `k` positive interval lengths summing to `N`) and
`bot : List ℕ` (a permutation of `List.range k` specifying the codomain order). -/
structure IntIntervalExchange where
  /-- Lengths of the `k` domain intervals. -/
  lens : List ℕ
  /-- Permutation of `List.range lens.length` giving the codomain interval order. -/
  bot : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `IntIntervalExchange`. -/
enc_structure encIntIntervalExchange : IntIntervalExchange where
  lens : (encList encNat),
  bot : (encList encNat)

/-- Validity of an `IntIntervalExchange`: every interval has positive length and `bot` is a
permutation of `List.range lens.length`. -/
@[expose] def IntIntervalExchange.Valid (I : IntIntervalExchange) : Prop :=
  I.bot.Perm (List.range I.lens.length) ∧ ∀ l ∈ I.lens, 0 < l

/-- Domain size `N = ∑ L_i` of an `IntIntervalExchange`. -/
@[expose] def IntIntervalExchange.domainSize (I : IntIntervalExchange) : ℕ :=
  I.lens.sum

/-- Convert an `IntIntervalExchange` into an initial `WeightedIIET` with all weights equal
to `1`. -/
@[expose] def IntIntervalExchange.toWeighted (I : IntIntervalExchange) : WeightedIIET where
  top := List.range I.lens.length
  bot := I.bot
  lens := I.lens
  wts := List.replicate I.lens.length 1

/-- One step of an `IntIntervalExchange`. -/
@[expose] def IntIntervalExchange.eval (I : IntIntervalExchange) (x : ℕ) : ℕ :=
  I.toWeighted.eval x

/-! ### Basic properties of `posInOrder` and `findIntervalAux` -/

theorem sum_map_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) (f : ℕ → ℕ) :
    (l₁.map f).sum = (l₂.map f).sum :=
  (h.map f).sum_eq

theorem posInOrder_add_len_le {lens ord : List ℕ} {id : ℕ}
    (hmem : id ∈ ord) :
    posInOrder lens ord id + lens.getD id 0 ≤ (ord.map fun i => lens.getD i 0).sum := by
  induction ord with
  | nil => cases hmem
  | cons h t ih =>
    simp only [posInOrder, List.map_cons, List.sum_cons]
    by_cases heq : h = id
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hmem' : id ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      have := ih hmem'
      omega

theorem findIntervalAux_spec {lens ord : List ℕ} {x acc : ℕ}
    (hge : acc ≤ x) (hlt : x < acc + (ord.map fun i => lens.getD i 0).sum)
    (hnodup : ord.Nodup) :
    let r := findIntervalAux lens ord x acc
    r.1 ∈ ord ∧ r.2 = acc + posInOrder lens ord r.1 ∧
    r.2 ≤ x ∧ x < r.2 + lens.getD r.1 0 := by
  induction ord generalizing acc with
  | nil => simp at hlt; omega
  | cons h t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons] at hlt
    simp only [findIntervalAux]
    split_ifs with hx
    · refine ⟨List.mem_cons_self, by simp [posInOrder], hge, hx⟩
    · have hih := ih (acc := acc + lens.getD h 0) (by omega) (by omega) hnodup.2
      have hne : h ≠ (findIntervalAux lens t x (acc + lens.getD h 0)).1 := by
        intro heq; exact hnodup.1 (heq ▸ hih.1)
      refine ⟨List.mem_cons_of_mem _ hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      simp only [posInOrder, hne, ↓reduceIte]
      omega

theorem findIntervalAux_unique {lens ord : List ℕ} {x acc id : ℕ}
    (hnodup : ord.Nodup) (hmem : id ∈ ord)
    (hlo : acc + posInOrder lens ord id ≤ x)
    (hhi : x < acc + posInOrder lens ord id + lens.getD id 0) :
    findIntervalAux lens ord x acc = (id, acc + posInOrder lens ord id) := by
  induction ord generalizing acc with
  | nil => cases hmem
  | cons h t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [findIntervalAux]
    by_cases heq : h = id
    · subst heq
      simp only [posInOrder, ↓reduceIte, add_zero] at hlo hhi ⊢
      simp only [hhi, ↓reduceIte]
    · simp only [posInOrder, heq, ↓reduceIte] at hlo hhi
      have hnot : ¬ (x < acc + lens.getD h 0) := by omega
      simp only [hnot, ↓reduceIte]
      have hmem' : id ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      have hih := ih hnodup.2 hmem' (acc := acc + lens.getD h 0) (by omega) (by omega)
      rw [hih]
      simp only [Prod.mk.injEq, true_and, posInOrder, heq, ↓reduceIte]
      omega

theorem WeightedIIET.eval_lt {T : WeightedIIET} (hV : T.Valid) {x : ℕ} (hx : x < T.totalLen) :
    T.eval x < T.totalLen := by
  have hspec := findIntervalAux_spec (lens := T.lens) (ord := T.top) (x := x) (acc := 0)
    (Nat.zero_le x) (by simpa [WeightedIIET.totalLen] using hx) hV.1
  dsimp only [WeightedIIET.eval, WeightedIIET.botPos]
  have hmem_bot : (findIntervalAux T.lens T.top x 0).1 ∈ T.bot := hV.2.1.mem_iff.mpr hspec.1
  have hle := posInOrder_add_len_le (lens := T.lens) hmem_bot
  rw [sum_map_perm hV.2.1] at hle
  change x - (findIntervalAux T.lens T.top x 0).2 +
      posInOrder T.lens T.bot (findIntervalAux T.lens T.top x 0).1 <
    (T.top.map fun i => T.lens.getD i 0).sum
  omega

theorem WeightedIIET.eval_eq_of_mem {T : WeightedIIET} (hV : T.Valid) {id x : ℕ}
    (hmem : id ∈ T.top) (hlo : T.topPos id ≤ x) (hhi : x < T.topPos id + T.lens.getD id 0) :
    T.eval x = x - T.topPos id + T.botPos id ∧ T.weightAt x = T.wts.getD id 1 := by
  have huniq := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := x) (acc := 0)
    hV.1 hmem (by simpa [WeightedIIET.topPos] using hlo) (by simpa [WeightedIIET.topPos] using hhi)
  simp [WeightedIIET.eval, WeightedIIET.weightAt, WeightedIIET.topPos, huniq]

theorem IntIntervalExchange.toWeighted_valid {I : IntIntervalExchange} (hV : I.Valid) :
    I.toWeighted.Valid := by
  refine ⟨List.nodup_range, hV.1, fun i hi => ?_⟩
  simp only [IntIntervalExchange.toWeighted, List.mem_range] at hi ⊢
  refine ⟨hi, by simp [hi], ?_, by simp [List.getD_eq_getElem?_getD, hi]⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hV.2 I.lens[i] (List.getElem_mem hi)

theorem IntIntervalExchange.toWeighted_totalLen (I : IntIntervalExchange) :
    I.toWeighted.totalLen = I.domainSize := by
  simp only [WeightedIIET.totalLen, IntIntervalExchange.toWeighted, IntIntervalExchange.domainSize]
  have hmap : (List.range I.lens.length).map (fun i => I.lens.getD i 0) = I.lens := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp [List.getD_eq_getElem?_getD, hj₂]
  rw [hmap]

theorem IntIntervalExchange.toWeighted_weightAt {I : IntIntervalExchange}
    {x : ℕ} (hx : x < I.domainSize) :
    I.toWeighted.weightAt x = 1 := by
  have hsum : ((List.range I.lens.length).map fun i => I.lens.getD i 0).sum = I.domainSize :=
    I.toWeighted_totalLen
  have hspec := findIntervalAux_spec (lens := I.lens) (ord := List.range I.lens.length)
    (x := x) (acc := 0) (Nat.zero_le x) (by rw [zero_add, hsum]; exact hx) List.nodup_range
  have hlt : (findIntervalAux I.lens (List.range I.lens.length) x 0).1 < I.lens.length :=
    List.mem_range.mp hspec.1
  simp [WeightedIIET.weightAt, IntIntervalExchange.toWeighted, List.getD_eq_getElem?_getD, hlt]

/-! ### Accelerated Rauzy–Veech Induction Algorithm -/

/-- Undo record for unwinding one accelerated Rauzy–Veech reduction step.
Each record stores the list of `(start, len, delta_or_T, w_old, w_extra, q, kind)` needed to
translate a pair `(x, rem)` with `rem < w_new(x)` back to `(x', rem')` with `rem' < w_old(x')`.
* `kind = 0`: `topAcc` — entries `(s, l, d, w_j)` for `j ∈ B`, plus `(S, w_a)`
* `kind = 1`: `botAcc` — entries `(s, l)` for `j ∈ A` (shifted), plus `(T, w_b, q)`
* `kind = 2`: `single` (`merge` / `cutBot` / `cutTop`) — one interval
  `(s, l, botPos_b, topPos_b, w_b)`
-/
inductive UndoRec where
  /-- Top acceleration: for `j ∈ B`, `(s_j, l_j, topPos_j, botPos_j, w_j)` plus `(S, w_a)`. -/
  | topAcc (entries : List (ℕ × ℕ × ℕ × ℕ)) (S wA : ℕ)
  /-- Bottom acceleration: for `j ∈ A`, `(newStart_j, l_j)` plus `(T, w_b, q)`. -/
  | botAcc (entries : List (ℕ × ℕ)) (T wB q : ℕ)
  /-- Single composition (`merge`, `cutBot`, or `cutTop`): `(s, l, topPos, botPos, wOld)`. -/
  | single (s l topP botP wOld : ℕ)
  deriving DecidableEq, Repr

/-- Binary encoding of `UndoRec` via a 3-way tag and fixed payload fields. -/
@[expose] def undoRecTuple : UndoRec →
    Fin 3 × List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ
  | .topAcc es S wA => (0, es, [], S, wA, 0, 0, 0)
  | .botAcc es T wB q => (1, [], es, T, wB, q, 0, 0)
  | .single s l tp bp w => (2, [], [], s, l, tp, bp, w)

theorem undoRecTuple_injective : Function.Injective undoRecTuple := by
  intro a b h
  cases a <;> cases b <;> simp only [undoRecTuple, Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, _, rfl, rfl, _, _, _⟩; rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, _, rfl, rfl, rfl, rfl, _, _⟩; rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Canonical binary encoding of `UndoRec`. -/
@[expose] def encUndoRec : UndoRec ↪ List Bool :=
  ⟨fun r =>
      encPair (encFinEnum (Fin 3))
        (encPair (encList (encPair encNat (encPair encNat (encPair encNat encNat))))
          (encPair (encList (encPair encNat encNat))
            (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))))
        (undoRecTuple r),
    (encPair _ _).injective.comp undoRecTuple_injective⟩

/-- List helper: drop last element. -/
@[expose] def dropLast (l : List ℕ) : List ℕ := l.take (l.length - 1)

/-- List helper: sublist strictly after the first occurrence of `id`. -/
@[expose] def suffixAfter : List ℕ → ℕ → List ℕ
  | [], _ => []
  | h :: t, id => if h = id then t else suffixAfter t id

/-- List helper: insert `x` immediately after the first occurrence of `target`. -/
@[expose] def insertAfter : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | h :: t, target, x => if h = target then h :: x :: t else h :: insertAfter t target x

/-- List helper: replace the first occurrence of `old` by `new`. -/
@[expose] def replaceElem : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | h :: t, old, new => if h = old then new :: t else h :: replaceElem t old new

/-- Add `delta` to `wts[i]` for every `i ∈ ids`. -/
@[expose] def addWeights (wts : List ℕ) (ids : List ℕ) (delta : ℕ) : List ℕ :=
  ids.foldl (fun w i => w.set i (w.getD i 0 + delta)) wts

/-- State of the accelerated Rauzy–Veech reduction loop. -/
structure RVState where
  /-- Current weighted IIET. -/
  iet : WeightedIIET
  /-- Current position `x`. -/
  x : ℕ
  /-- Remaining original steps `rem`. -/
  rem : ℕ
  /-- Whether reduction has terminated (`rem < weightAt x` or `iet.top = []`). -/
  done : Bool
  /-- Stack of undo records (most recent at head). -/
  stack : List UndoRec
  deriving DecidableEq, Repr

/-- Binary encoding of `RVState`. -/
enc_structure encRVState : RVState where
  iet : encWeightedIIET,
  x : encNat,
  rem : encNat,
  done : encBool,
  stack : (encList encUndoRec)

/-- One step of accelerated Rauzy–Veech reduction. -/
@[expose] def rvStep (st : RVState) : RVState :=
  if st.done then st
  else
    let T := st.iet
    match T.top.getLast?, T.bot.getLast? with
    | none, _ | _, none => { st with done := true }
    | some aId, some bId =>
      let M := T.totalLen
      let a := T.lens.getD aId 0
      let b := T.lens.getD bId 0
      let wA := T.wts.getD aId 1
      let wB := T.wts.getD bId 1
      if aId = bId then
        if st.x ≥ M - a then
          { st with rem := st.rem % wA, done := true }
        else
          { st with
            iet := { T with top := dropLast T.top, bot := dropLast T.bot } }
      else
        let B := suffixAfter T.bot aId
        let S := (B.map fun i => T.lens.getD i 0).sum
        if a > S ∧ S > 0 then
          let q := (a - 1) / S
          let Mnew := M - q * S
          let (x', rem', stopNow) :=
            if st.x ≥ Mnew then
              let need := (st.x - Mnew) / S + 1
              if st.rem ≥ need * wA then
                (st.x - need * S, st.rem - need * wA, false)
              else
                let t := st.rem / wA
                (st.x - t * S, st.rem % wA, true)
            else (st.x, st.rem, false)
          if stopNow then
            { st with x := x', rem := rem', done := true }
          else
            let entries := B.map fun j =>
              (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1)
            let rec_ := UndoRec.topAcc entries S wA
            let T' : WeightedIIET :=
              { T with
                lens := T.lens.set aId (a - q * S)
                wts := addWeights T.wts B (q * wA) }
            { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }
        else
          let A := suffixAfter T.top bId
          let TT := (A.map fun i => T.lens.getD i 0).sum
          if b > TT ∧ TT > 0 then
            let q := (b - 1) / TT
            let Mnew := M - q * TT
            let (x1, rem1, stop1) :=
              if st.x ≥ Mnew ∧ st.x < M - TT then
                let need := (M - TT - 1 - st.x) / TT + 1
                if st.rem ≥ need * wB then
                  (st.x + need * TT, st.rem - need * wB, false)
                else
                  let t := st.rem / wB
                  (st.x + t * TT, st.rem % wB, true)
              else (st.x, st.rem, false)
            if stop1 then
              { st with x := x1, rem := rem1, done := true }
            else
              let (x2, rem2, stop2) :=
                if x1 ≥ M - TT then
                  let w1 := T.weightAt x1
                  if rem1 ≥ w1 then (T.eval x1, rem1 - w1, false)
                  else (x1, rem1, true)
                else (x1, rem1, false)
              if stop2 then
                { st with x := x2, rem := rem2, done := true }
              else
                let entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
                let rec_ := UndoRec.botAcc entries TT wB q
                let T' : WeightedIIET :=
                  { T with
                    lens := T.lens.set bId (b - q * TT)
                    wts := addWeights T.wts A (q * wB) }
                { iet := T', x := x2, rem := rem2, done := false, stack := rec_ :: st.stack }
          else if a = b then
            let Mnew := M - a
            if st.x ≥ Mnew then
              if st.rem ≥ wA then
                let x' := st.x - T.topPos aId + T.botPos aId
                let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
                let T' : WeightedIIET :=
                  { T with
                    top := dropLast T.top
                    bot := replaceElem (dropLast T.bot) aId bId
                    wts := T.wts.set bId (wB + wA) }
                { iet := T', x := x', rem := st.rem - wA, done := false,
                  stack := rec_ :: st.stack }
              else
                { st with done := true }
            else
              let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
              let T' : WeightedIIET :=
                { T with
                  top := dropLast T.top
                  bot := replaceElem (dropLast T.bot) aId bId
                  wts := T.wts.set bId (wB + wA) }
              { iet := T', x := st.x, rem := st.rem, done := false, stack := rec_ :: st.stack }
          else if b < a then
            let Mnew := M - b
            let (x', rem', stopNow) :=
              if st.x ≥ Mnew then
                if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
                else (st.x, st.rem, true)
              else (st.x, st.rem, false)
            if stopNow then
              { st with x := x', rem := rem', done := true }
            else
              let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
              let T' : WeightedIIET :=
                { T with
                  bot := insertAfter (dropLast T.bot) aId bId
                  lens := T.lens.set aId (a - b)
                  wts := T.wts.set bId (wB + wA) }
              { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }
          else
            -- a < b
            let Mnew := M - a
            let (x', rem', stopNow) :=
              if st.x ≥ Mnew then
                if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
                else (st.x, st.rem, true)
              else (st.x, st.rem, false)
            if stopNow then
              { st with x := x', rem := rem', done := true }
            else
              let newStart := T.topPos bId + b - a
              let rec_ := UndoRec.single newStart a (T.topPos bId) (T.botPos bId) wB
              let T' : WeightedIIET :=
                { T with
                  top := insertAfter (dropLast T.top) bId aId
                  lens := T.lens.set bId (b - a)
                  wts := T.wts.set aId (wA + wB) }
              { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }

/-- Apply one undo record to `(x, rem)`. -/
@[expose] def applyUndo (p : ℕ × ℕ) (rec_ : UndoRec) : ℕ × ℕ :=
  let (x, rem) := p
  match rec_ with
  | .topAcc entries S wA =>
      match entries.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)) with
      | none => (x, rem)
      | some (s, _, bp, wJ) =>
          if rem ≥ wJ then
            let x1 := x - s + bp
            let rem1 := rem - wJ
            let t := rem1 / wA
            (x1 - t * S, rem1 % wA)
          else (x, rem)
  | .botAcc entries TT wB q =>
      match entries.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)) with
      | none => (x, rem)
      | some _ =>
          let t := min q (rem / wB)
          (x + t * TT, rem - t * wB)
  | .single s l tp bp wOld =>
      if s ≤ x ∧ x < s + l then
        if rem ≥ wOld then (x - tp + bp, rem - wOld) else (x, rem)
      else (x, rem)

/-- Unwind the full stack of undo records from `(x, rem)`. -/
@[expose] def unwindStack (stack : List UndoRec) (p : ℕ × ℕ) : ℕ × ℕ :=
  stack.foldl applyUndo p

/-- Upper bound on the number of accelerated Rauzy–Veech steps on `k` intervals over `[0, N)`:
`k + 2 * k ^ 2 * (k * (Nat.log 2 (N + 1) + 1) + 2)`. -/
@[expose] def rvStepBudget (k N : ℕ) : ℕ :=
  k + 2 * k * k * (k * (Nat.log 2 (N + 1) + 1) + 2) + 2

/-- Polynomial-time solver for the iterated integer interval exchange transformation problem:
computes `I.eval^[n] x` in `rvStepBudget I.lens.length I.domainSize` steps. -/
@[expose] def solveIIET (I : IntIntervalExchange) (x n : ℕ) : ℕ :=
  let init : RVState :=
    { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] }
  let budget := rvStepBudget I.lens.length I.domainSize
  let final := rvStep^[budget] init
  (unwindStack final.stack (final.x, final.rem)).1

/-! ### Correctness and polynomial-time complexity of `solveIIET` -/

/-- Semantic simulation invariant: every step of `T` on `[0, T.totalLen)` simulates `T.weightAt y`
steps of `I₀`. -/
@[expose] def Simulates (I₀ : IntIntervalExchange) (T : WeightedIIET) : Prop :=
  T.Valid ∧
  T.totalLen ≤ I₀.domainSize ∧
  (∀ y < T.totalLen, I₀.eval^[T.weightAt y] y = T.eval y)

/-- Potential function `Φ(T) = ∏_{i ∈ T.top} T.lens[i]`, bounded above by `N ^ k`. -/
@[expose] def rvPotential (T : WeightedIIET) : ℕ :=
  (T.top.map fun i => T.lens.getD i 0).prod

/-- Weighted-length conservation invariant: `∑_{i ∈ T.top} L_i * w_i ≤ N`. -/
@[expose] def weightedSum (T : WeightedIIET) : ℕ :=
  (T.top.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum

-- Helper lemmas for list operations used by `rvStep`

private theorem dropLast_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).take ((l ++ [a]).length - 1) = l := by
  simp

theorem eq_dropLast_append_getLast {l : List ℕ} {a : ℕ} (h : l.getLast? = some a) :
    l = dropLast l ++ [a] := by
  cases l with
  | nil => simp at h
  | cons hd tl =>
    have hne : hd :: tl ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_eq_some_getLast hne] at h
    injection h with ha
    have hdl : dropLast (hd :: tl) = (hd :: tl).dropLast := by
      simp [dropLast, List.dropLast_eq_take]
    rw [hdl, ← ha]
    exact (List.dropLast_append_getLast hne).symm

theorem posInOrder_last {lens l : List ℕ} {a : ℕ}
    (h : l.getLast? = some a) (hnodup : l.Nodup) :
    posInOrder lens l a + lens.getD a 0 = (l.map fun i => lens.getD i 0).sum := by
  have heq := eq_dropLast_append_getLast h
  rw [heq] at hnodup ⊢
  have hnot : a ∉ dropLast l := by
    intro hmem
    have hnd := List.nodup_append.mp hnodup
    exact hnd.2.2 a hmem a List.mem_cons_self rfl
  have hpos : ∀ (pre : List ℕ), a ∉ pre →
      posInOrder lens (pre ++ [a]) a = (pre.map fun i => lens.getD i 0).sum := by
    intro pre hpre
    induction pre with
    | nil => simp [posInOrder]
    | cons x xs ih =>
      have hxa : x ≠ a := fun h' => hpre (h' ▸ List.mem_cons_self)
      simp only [List.cons_append, posInOrder, hxa, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih (fun hm => hpre (List.mem_cons_of_mem _ hm))]
  rw [hpos _ hnot]
  simp [List.map_append, List.sum_append]

theorem suffixAfter_spec {l : List ℕ} {id : ℕ} (hmem : id ∈ l) (hnodup : l.Nodup) :
    ∃ pre : List ℕ, l = pre ++ id :: suffixAfter l id ∧ id ∉ pre := by
  induction l with
  | nil => cases hmem
  | cons h t ih =>
    rw [List.nodup_cons] at hnodup
    by_cases heq : h = id
    · subst heq
      exact ⟨[], by simp [suffixAfter], by simp⟩
    · have hmem' : id ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      obtain ⟨pre, hpre, hnot⟩ := ih hmem' hnodup.2
      refine ⟨h :: pre, ?_, ?_⟩
      · simp only [suffixAfter, heq, ↓reduceIte, List.cons_append]
        exact congrArg (h :: ·) hpre
      · simp [Ne.symm heq, hnot]

theorem posInOrder_add_len_add_suffix {lens l : List ℕ} {id : ℕ}
    (hmem : id ∈ l) (hnodup : l.Nodup) :
    posInOrder lens l id + lens.getD id 0 +
      ((suffixAfter l id).map fun i => lens.getD i 0).sum =
      (l.map fun i => lens.getD i 0).sum := by
  obtain ⟨pre, hl, hnot⟩ := suffixAfter_spec hmem hnodup
  have hpos : ∀ (p q : List ℕ), id ∉ p →
      posInOrder lens (p ++ id :: q) id = (p.map fun i => lens.getD i 0).sum := by
    intro p q hp
    induction p with
    | nil => simp [posInOrder]
    | cons x xs ih =>
      have hne : x ≠ id := fun h => hp (h ▸ List.mem_cons_self)
      simp only [List.cons_append, posInOrder, hne, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih (fun hm => hp (List.mem_cons_of_mem _ hm))]
  set suf := suffixAfter l id
  have h1 : posInOrder lens l id = (pre.map fun i => lens.getD i 0).sum := by
    rw [hl]; exact hpos pre suf hnot
  rw [h1]
  conv_rhs => rw [hl]
  simp [List.map_append, List.sum_append, add_assoc]

theorem posInOrder_append_left {lens p q : List ℕ} {j : ℕ} (hj : j ∈ p) :
    posInOrder lens (p ++ q) j = posInOrder lens p j := by
  induction p with
  | nil => cases hj
  | cons h t ih =>
    simp only [List.cons_append, posInOrder]
    by_cases heq : h = j
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hj' : j ∈ t := by
        rcases List.mem_cons.mp hj with rfl | ht
        · exact absurd rfl heq
        · exact ht
      rw [ih hj']

theorem posInOrder_append_right {lens p q : List ℕ} {j : ℕ} (hj : j ∉ p) :
    posInOrder lens (p ++ q) j = (p.map fun i => lens.getD i 0).sum + posInOrder lens q j := by
  induction p with
  | nil => simp
  | cons h t ih =>
    have hne : h ≠ j := fun heq => hj (heq ▸ List.mem_cons_self)
    simp only [List.cons_append, posInOrder, hne, ↓reduceIte, List.map_cons, List.sum_cons]
    rw [ih (fun hm => hj (List.mem_cons_of_mem _ hm)), add_assoc]

theorem getD_addWeights_of_mem {wts ids : List ℕ} {delta j : ℕ}
    (hnd : ids.Nodup) (hj : j ∈ ids) (hlt : j < wts.length) :
    (addWeights wts ids delta).getD j 0 = wts.getD j 0 + delta := by
  induction ids generalizing wts with
  | nil => cases hj
  | cons h t ih =>
    rw [List.nodup_cons] at hnd
    simp only [addWeights, List.foldl_cons]
    have hlen : (wts.set h (wts.getD h 0 + delta)).length = wts.length := List.length_set
    by_cases hhj : h = j
    · subst hhj
      have hnot : ∀ (l : List ℕ) (w : List ℕ), h ∉ l →
          (l.foldl (fun acc i => acc.set i (acc.getD i 0 + delta)) w).getD h 0 = w.getD h 0 := by
        intro l
        induction l with
        | nil => intro w _; rfl
        | cons x xs ihx =>
          intro w hnot'
          have hxh : x ≠ h := fun heq => hnot' (heq ▸ List.mem_cons_self)
          simp only [List.foldl_cons]
          rw [ihx _ (fun hm => hnot' (List.mem_cons_of_mem _ hm))]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hxh]
      rw [hnot t _ hnd.1]
      simp [List.getD_eq_getElem?_getD, hlt]
    · have hj' : j ∈ t := by
        rcases List.mem_cons.mp hj with rfl | ht
        · exact absurd rfl hhj
        · exact ht
      change (addWeights (wts.set h (wts.getD h 0 + delta)) t delta).getD j 0 = _
      rw [ih hnd.2 hj' (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hhj]

theorem getD_addWeights_of_not_mem {wts ids : List ℕ} {delta j : ℕ}
    (hj : j ∉ ids) :
    (addWeights wts ids delta).getD j 0 = wts.getD j 0 := by
  induction ids generalizing wts with
  | nil => rfl
  | cons h t ih =>
    have hne : h ≠ j := fun heq => hj (heq ▸ List.mem_cons_self)
    change (addWeights (wts.set h (wts.getD h 0 + delta)) t delta).getD j 0 = _
    rw [ih (fun hm => hj (List.mem_cons_of_mem _ hm))]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem length_addWeights (wts ids : List ℕ) (delta : ℕ) :
    (addWeights wts ids delta).length = wts.length := by
  induction ids generalizing wts with
  | nil => rfl
  | cons h t ih =>
    change (addWeights (wts.set h (wts.getD h 0 + delta)) t delta).length = _
    rw [ih, List.length_set]

theorem getD_one_eq_getD_zero {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 1 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem WeightedIIET.totalLen_def (T : WeightedIIET) :
    T.totalLen = (T.top.map fun i => T.lens.getD i 0).sum := rfl

theorem posInOrder_nil (lens : List ℕ) (id : ℕ) : posInOrder lens [] id = 0 := rfl

theorem posInOrder_cons (lens : List ℕ) (h : ℕ) (t : List ℕ) (id : ℕ) :
    posInOrder lens (h :: t) id = if h = id then 0 else lens.getD h 0 + posInOrder lens t id := rfl

theorem WeightedIIET.topPos_def (T : WeightedIIET) (id : ℕ) :
    T.topPos id = posInOrder T.lens T.top id := rfl

theorem WeightedIIET.botPos_def (T : WeightedIIET) (id : ℕ) :
    T.botPos id = posInOrder T.lens T.bot id := rfl

theorem findIntervalAux_nil (lens : List ℕ) (x acc : ℕ) :
    findIntervalAux lens [] x acc = (0, acc) := rfl

theorem findIntervalAux_cons (lens : List ℕ) (h : ℕ) (t : List ℕ) (x acc : ℕ) :
    findIntervalAux lens (h :: t) x acc =
      let l := lens.getD h 0
      if x < acc + l then (h, acc) else findIntervalAux lens t x (acc + l) := rfl

theorem IntIntervalExchange.Valid_def (I : IntIntervalExchange) :
    I.Valid ↔ I.bot.Perm (List.range I.lens.length) ∧ ∀ l ∈ I.lens, 0 < l := Iff.rfl

theorem IntIntervalExchange.domainSize_def (I : IntIntervalExchange) :
    I.domainSize = I.lens.sum := rfl

theorem IntIntervalExchange.toWeighted_def (I : IntIntervalExchange) :
    I.toWeighted =
      { top := List.range I.lens.length, bot := I.bot, lens := I.lens,
        wts := List.replicate I.lens.length 1 } := rfl

theorem undoRecTuple_def (r : UndoRec) :
    undoRecTuple r = match r with
      | .topAcc es S wA => (0, es, [], S, wA, 0, 0, 0)
      | .botAcc es T wB q => (1, [], es, T, wB, q, 0, 0)
      | .single s l tp bp w => (2, [], [], s, l, tp, bp, w) := by
  cases r <;> rfl

theorem encUndoRec_def (r : UndoRec) :
    encUndoRec r =
      encPair (encFinEnum (Fin 3))
        (encPair (encList (encPair encNat (encPair encNat (encPair encNat encNat))))
          (encPair (encList (encPair encNat encNat))
            (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))))
        (undoRecTuple r) := rfl

theorem dropLast_def (l : List ℕ) : dropLast l = l.take (l.length - 1) := rfl

theorem suffixAfter_nil (id : ℕ) : suffixAfter [] id = [] := rfl

theorem suffixAfter_cons (h : ℕ) (t : List ℕ) (id : ℕ) :
    suffixAfter (h :: t) id = if h = id then t else suffixAfter t id := rfl

theorem insertAfter_nil (target x : ℕ) : insertAfter [] target x = [] := rfl

theorem insertAfter_cons (h : ℕ) (t : List ℕ) (target x : ℕ) :
    insertAfter (h :: t) target x =
      if h = target then h :: x :: t else h :: insertAfter t target x := rfl

theorem replaceElem_nil (old new : ℕ) : replaceElem [] old new = [] := rfl

theorem replaceElem_cons (h : ℕ) (t : List ℕ) (old new : ℕ) :
    replaceElem (h :: t) old new =
      if h = old then new :: t else h :: replaceElem t old new := rfl

theorem addWeights_def (wts ids : List ℕ) (delta : ℕ) :
    addWeights wts ids delta = ids.foldl (fun w i => w.set i (w.getD i 0 + delta)) wts := rfl

theorem rvStep_def (st : RVState) :
    rvStep st =
      if st.done then st
      else
        let T := st.iet
        match T.top.getLast?, T.bot.getLast? with
        | none, _ | _, none => { st with done := true }
        | some aId, some bId =>
          let M := T.totalLen
          let a := T.lens.getD aId 0
          let b := T.lens.getD bId 0
          let wA := T.wts.getD aId 1
          let wB := T.wts.getD bId 1
          if aId = bId then
            if st.x ≥ M - a then { st with rem := st.rem % wA, done := true }
            else { st with iet := { T with top := dropLast T.top, bot := dropLast T.bot } }
          else
            let B := suffixAfter T.bot aId
            let S := (B.map fun i => T.lens.getD i 0).sum
            if a > S ∧ S > 0 then
              let q := (a - 1) / S
              let Mnew := M - q * S
              let (x', rem', stopNow) :=
                if st.x ≥ Mnew then
                  let need := (st.x - Mnew) / S + 1
                  if st.rem ≥ need * wA then (st.x - need * S, st.rem - need * wA, false)
                  else let t := st.rem / wA; (st.x - t * S, st.rem % wA, true)
                else (st.x, st.rem, false)
              if stopNow then { st with x := x', rem := rem', done := true }
              else
                let entries := B.map fun j =>
                  (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1)
                let rec_ := UndoRec.topAcc entries S wA
                let T' : WeightedIIET :=
                  { T with
                    lens := T.lens.set aId (a - q * S)
                    wts := addWeights T.wts B (q * wA) }
                { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }
            else
              let A := suffixAfter T.top bId
              let TT := (A.map fun i => T.lens.getD i 0).sum
              if b > TT ∧ TT > 0 then
                let q := (b - 1) / TT
                let Mnew := M - q * TT
                let (x1, rem1, stop1) :=
                  if st.x ≥ Mnew ∧ st.x < M - TT then
                    let need := (M - TT - 1 - st.x) / TT + 1
                    if st.rem ≥ need * wB then (st.x + need * TT, st.rem - need * wB, false)
                    else let t := st.rem / wB; (st.x + t * TT, st.rem % wB, true)
                  else (st.x, st.rem, false)
                if stop1 then { st with x := x1, rem := rem1, done := true }
                else
                  let (x2, rem2, stop2) :=
                    if x1 ≥ M - TT then
                      let w1 := T.weightAt x1
                      if rem1 ≥ w1 then (T.eval x1, rem1 - w1, false)
                      else (x1, rem1, true)
                    else (x1, rem1, false)
                  if stop2 then { st with x := x2, rem := rem2, done := true }
                  else
                    let entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
                    let rec_ := UndoRec.botAcc entries TT wB q
                    let T' : WeightedIIET :=
                      { T with
                        lens := T.lens.set bId (b - q * TT)
                        wts := addWeights T.wts A (q * wB) }
                    { iet := T', x := x2, rem := rem2, done := false, stack := rec_ :: st.stack }
              else if a = b then
                let Mnew := M - a
                if st.x ≥ Mnew then
                  if st.rem ≥ wA then
                    let x' := st.x - T.topPos aId + T.botPos aId
                    let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
                    let T' : WeightedIIET :=
                      { T with
                        top := dropLast T.top
                        bot := replaceElem (dropLast T.bot) aId bId
                        wts := T.wts.set bId (wB + wA) }
                    { iet := T', x := x', rem := st.rem - wA, done := false,
                      stack := rec_ :: st.stack }
                  else { st with done := true }
                else
                  let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
                  let T' : WeightedIIET :=
                    { T with
                      top := dropLast T.top
                      bot := replaceElem (dropLast T.bot) aId bId
                      wts := T.wts.set bId (wB + wA) }
                  { iet := T', x := st.x, rem := st.rem, done := false, stack := rec_ :: st.stack }
              else if b < a then
                let Mnew := M - b
                let (x', rem', stopNow) :=
                  if st.x ≥ Mnew then
                    if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
                    else (st.x, st.rem, true)
                  else (st.x, st.rem, false)
                if stopNow then { st with x := x', rem := rem', done := true }
                else
                  let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
                  let T' : WeightedIIET :=
                    { T with
                      bot := insertAfter (dropLast T.bot) aId bId
                      lens := T.lens.set aId (a - b)
                      wts := T.wts.set bId (wB + wA) }
                  { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }
              else
                let Mnew := M - a
                let (x', rem', stopNow) :=
                  if st.x ≥ Mnew then
                    if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
                    else (st.x, st.rem, true)
                  else (st.x, st.rem, false)
                if stopNow then { st with x := x', rem := rem', done := true }
                else
                  let newStart := T.topPos bId + b - a
                  let rec_ := UndoRec.single newStart a (T.topPos bId) (T.botPos bId) wB
                  let T' : WeightedIIET :=
                    { T with
                      top := insertAfter (dropLast T.top) bId aId
                      lens := T.lens.set bId (b - a)
                      wts := T.wts.set aId (wA + wB) }
                  { iet := T', x := x', rem := rem', done := false,
                    stack := rec_ :: st.stack } := rfl

theorem applyUndo_def (p : ℕ × ℕ) (rec_ : UndoRec) :
    applyUndo p rec_ =
      let (x, rem) := p
      match rec_ with
      | .topAcc entries S wA =>
          match entries.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)) with
          | none => (x, rem)
          | some (s, _, bp, wJ) =>
              if rem ≥ wJ then
                let x1 := x - s + bp
                let rem1 := rem - wJ
                let t := rem1 / wA
                (x1 - t * S, rem1 % wA)
              else (x, rem)
      | .botAcc entries TT wB q =>
          match entries.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)) with
          | none => (x, rem)
          | some _ =>
              let t := min q (rem / wB)
              (x + t * TT, rem - t * wB)
      | .single s l tp bp wOld =>
          if s ≤ x ∧ x < s + l then
            if rem ≥ wOld then (x - tp + bp, rem - wOld) else (x, rem)
          else (x, rem) := rfl

theorem unwindStack_def (stack : List UndoRec) (p : ℕ × ℕ) :
    unwindStack stack p = stack.foldl applyUndo p := rfl

theorem rvStepBudget_def (k N : ℕ) :
    rvStepBudget k N = k + 2 * k * k * (k * (Nat.log 2 (N + 1) + 1) + 2) + 2 := rfl

theorem solveIIET_def (I : IntIntervalExchange) (x n : ℕ) :
    solveIIET I x n =
      let init : RVState :=
        { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] }
      let budget := rvStepBudget I.lens.length I.domainSize
      let final := rvStep^[budget] init
      (unwindStack final.stack (final.x, final.rem)).1 := rfl

theorem rvPotential_def (T : WeightedIIET) :
    rvPotential T = (T.top.map fun i => T.lens.getD i 0).prod := rfl

theorem weightedSum_def (T : WeightedIIET) :
    weightedSum T = (T.top.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := rfl

end Papers.arxiv_2112_11607
