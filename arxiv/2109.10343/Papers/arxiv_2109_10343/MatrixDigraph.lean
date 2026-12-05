module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.LinearAlgebra.Determinant.Condensation

/-!
# Matrix Support Digraphs, Acyclic Matrices, and Walk Weights

This module develops the weighted-digraph and walk-weight foundations for matrix-power invariance:

1. **Associated digraphs and matrix acyclicity**: `HasNoLongDirectedCycle` (no directed cycle
   of length at least `3`), the support digraph `supportDigraph A`, matrix acyclicity
   `IsAcyclicMatrix A`, and proofs that every `2 × 2` matrix (`isAcyclicMatrix_fin_two`) and every
   canonical tridiagonal matrix (`Matrix.IsTridiagonal`) is acyclic
   (`isAcyclicMatrix_of_isTridiagonal`).
2. **Walk reversal and multiplicative walk/cycle weights**: `reverseArrowWalk` reversing a directed
   walk when every traversed arc has its reverse present, multiplicative weights `walkWeight` on
   `TauCeti.ArrowWalk`, vertex-list weights `listWalkWeight`, and cyclic weights `cycleWeight`
   with reversal identities.

## Main declarations

* `Papers.arxiv_2109_10343.HasNoLongDirectedCycle`,
  `Papers.arxiv_2109_10343.supportDigraph`,
  `Papers.arxiv_2109_10343.IsAcyclicMatrix`,
  `Papers.arxiv_2109_10343.isAcyclicMatrix_fin_two`,
  `Papers.arxiv_2109_10343.isAcyclicMatrix_of_isTridiagonal`.
* `Papers.arxiv_2109_10343.reverseArrowWalk`,
  `Papers.arxiv_2109_10343.walkWeight`,
  `Papers.arxiv_2109_10343.listWalkWeight`,
  `Papers.arxiv_2109_10343.cycleWeight`.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 1 (line 72 and line 79): `HasNoLongDirectedCycle`, `supportDigraph`, `IsAcyclicMatrix`,
    `isAcyclicMatrix_fin_two`, `isAcyclicMatrix_of_isTridiagonal`.
  - Section 2 (line 119): `reverseArrowWalk`, `walkWeight`, `walkWeight_comp`, `listWalkWeight`,
    `cycleWeight`.
-/

namespace Papers.arxiv_2109_10343

open Finset Function
open scoped Matrix

public section

/-! ### 1. Associated Digraph and Acyclicity -/

section HasNoLongDirectedCycle

variable {V : Type*}

/-- A digraph `D` has no long directed cycle if every directed cycle in `D` has length strictly
less than `3` (equivalently, `D` contains no directed cycle of length `≥ 3`). -/
def HasNoLongDirectedCycle (D : Digraph V) : Prop :=
  ∀ C : List V, D.IsDirectedCycle C → C.length < 3

/-- Definitional unfolding of `HasNoLongDirectedCycle`. -/
lemma hasNoLongDirectedCycle_def (D : Digraph V) :
    HasNoLongDirectedCycle D = ∀ C : List V, D.IsDirectedCycle C → C.length < 3 := by
  rfl

/-- Characterization of `HasNoLongDirectedCycle`. -/
@[simp, grind =] theorem hasNoLongDirectedCycle_iff {D : Digraph V} :
    HasNoLongDirectedCycle D ↔ ∀ C : List V, D.IsDirectedCycle C → C.length < 3 := by
  rfl

end HasNoLongDirectedCycle

section SupportDigraph

variable {V R : Type*} [Zero R]

/-- The support digraph `D(A)` associated with a square matrix `A : Matrix V V R`, having a
directed arc from `i` to `j` if and only if `A i j ≠ 0`. -/
def supportDigraph (A : Matrix V V R) : Digraph V where
  Adj i j := A i j ≠ 0

/-- Definitional unfolding of `supportDigraph`. -/
lemma supportDigraph_def (A : Matrix V V R) :
    supportDigraph A = ⟨fun i j ↦ A i j ≠ 0⟩ := by
  rfl

/-- Adjacency in `supportDigraph A` is entry nonvanishing `A i j ≠ 0`. -/
@[simp, grind =] theorem supportDigraph_adj (A : Matrix V V R) (i j : V) :
    (supportDigraph A).Adj i j ↔ A i j ≠ 0 := by
  rfl

/-- The support digraph of the transpose `Aᵀ` is the reverse of `supportDigraph A`. -/
@[simp] theorem supportDigraph_transpose (A : Matrix V V R) :
    supportDigraph Aᵀ = (supportDigraph A).reverse := by
  ext i j
  simp [Digraph.reverse_adj]

/-- A square matrix `A` is acyclic if its support digraph `supportDigraph A` contains no directed
cycle of length at least `3`. -/
def IsAcyclicMatrix (A : Matrix V V R) : Prop :=
  HasNoLongDirectedCycle (supportDigraph A)

/-- Definitional unfolding of `IsAcyclicMatrix`. -/
lemma isAcyclicMatrix_def (A : Matrix V V R) :
    IsAcyclicMatrix A = HasNoLongDirectedCycle (supportDigraph A) := by
  rfl

/-- Characterization of `IsAcyclicMatrix`. -/
@[simp, grind =] theorem isAcyclicMatrix_iff {A : Matrix V V R} :
    IsAcyclicMatrix A ↔ HasNoLongDirectedCycle (supportDigraph A) := by
  rfl

end SupportDigraph

section TridiagonalAndSmall

/-- Every `2 × 2` matrix is acyclic, since any duplicate-free vertex list in `Fin 2` has length at
most `2`. -/
theorem isAcyclicMatrix_fin_two {R : Type*} [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    IsAcyclicMatrix A := by
  intro C hC
  have hle : C.length ≤ Fintype.card (Fin 2) := hC.nodup.length_le_card
  simp only [Fintype.card_fin] at hle
  omega

/-- Every canonical tridiagonal matrix (`Matrix.IsTridiagonal`) is acyclic: in any directed cycle of
length at least `3`, the maximum vertex would have two distinct neighbors strictly smaller than it
and within one index step. -/
theorem isAcyclicMatrix_of_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) : IsAcyclicMatrix A := by
  intro C hC
  by_contra hlen
  have h3 : 3 ≤ C.length := by omega
  have hne : C.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C hC.ne_nil
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  set m : Fin n := C.toFinset.max' hne
  have hm_mem : m ∈ C := List.mem_toFinset.mp (Finset.max'_mem C.toFinset hne)
  obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hm_mem
  let C' : List (Fin n) := C.rotate k
  have hC' : (supportDigraph A).IsDirectedCycle C' := hC.rotate k
  have hC'len : 3 ≤ C'.length := by simpa [C'] using h3
  have hC'max : ∀ x ∈ C', x ≤ m := fun x hx ↦
    Finset.le_max' C.toFinset x (List.mem_toFinset.mpr ((List.mem_rotate.mp hx)))
  have hC'head : C'.head hC'.ne_nil = m := by
    rw [List.head_eq_getElem_zero]
    have h0 : 0 < C'.length := by omega
    have hrot : C'[0]'h0 = C[(0 + k) % C.length]'(Nat.mod_lt _ (by omega)) :=
      List.getElem_rotate (l := C) (n := k) (k := 0) (h := h0)
    rw [hrot]
    simpa [Nat.zero_add, Nat.mod_eq_of_lt hk] using hCk
  rcases C' with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · simp at hC'len
  · simp at hC'len
  · simp at hC'len
  · simp only [List.head_cons] at hC'head
    subst a
    set c : Fin n := (m :: b :: d :: rest).getLast hC'.ne_nil
    have hc_eq : c = (d :: rest).getLast (List.cons_ne_nil d rest) := by
      simp [c]
    have hab : (supportDigraph A).Adj m b := (List.isChain_cons_cons.mp hC'.isChain).1
    have hca : (supportDigraph A).Adj c m := by
      simpa [c] using hC'.adj_getLast_head
    have hb_mem : b ∈ b :: d :: rest := List.mem_cons_self ..
    have hc_mem_dr : c ∈ d :: rest := hc_eq ▸ List.getLast_mem (List.cons_ne_nil d rest)
    have hc_mem : c ∈ b :: d :: rest := List.mem_cons_of_mem b hc_mem_dr
    have hnd := List.nodup_cons.mp hC'.nodup
    have hnd_b := List.nodup_cons.mp hnd.2
    have hba : b ≠ m := fun h ↦ hnd.1 (h ▸ hb_mem)
    have hca_ne : c ≠ m := fun h ↦ hnd.1 (h ▸ hc_mem)
    have hbc : b ≠ c := fun h ↦ hnd_b.1 (h ▸ hc_mem_dr)
    have hb_lt : b.1 < m.1 :=
      lt_of_le_of_ne (hC'max b (List.mem_cons_of_mem m hb_mem)) (fun h ↦ hba (Fin.ext h))
    have hc_lt : c.1 < m.1 :=
      lt_of_le_of_ne (hC'max c (List.mem_cons_of_mem m hc_mem)) (fun h ↦ hca_ne (Fin.ext h))
    have hm_le_b : m.1 ≤ b.1 + 1 := by
      by_contra hgt
      exact (supportDigraph_adj A m b).mp hab
        (Matrix.isTridiagonal_iff.mp hA m b (Or.inr (show (b : ℕ) + 1 < m from by omega)))
    have hm_le_c : m.1 ≤ c.1 + 1 := by
      by_contra hgt
      exact (supportDigraph_adj A c m).mp hca
        (Matrix.isTridiagonal_iff.mp hA c m (Or.inl (show (c : ℕ) + 1 < m from by omega)))
    exact hbc (Fin.ext (by omega))

end TridiagonalAndSmall

/-! ### 2. Walk Reversal, Walk Weights, and Cycle Weights -/

section ReverseArrowWalk

variable {V : Type*} {D : Digraph V}

/-- Reverse a directed walk `p : TauCeti.ArrowWalk D.AdjHom u v` into a directed walk from `v` to
`u`, given that the reverse of every arrow traversed by `p` is an arc of `D`. -/
def reverseArrowWalk {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk D.AdjHom u v),
      (∀ a ∈ p.arrows, D.Adj a.2.1 a.1) → TauCeti.ArrowWalk D.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil u
  | _, @Quiver.Path.cons _ .(_) _ x y p e, hrev =>
    let e' : D.AdjHom y x := ⟨hrev ⟨x, y, e⟩ (by simp)⟩
    ((TauCeti.ArrowWalk.nil y).cons e').comp
      (reverseArrowWalk p fun a ha ↦ hrev a (by simp [ha]))

/-- Reversing the empty walk yields the empty walk. -/
@[simp] theorem reverseArrowWalk_nil (u : V)
    (hrev : ∀ a ∈ (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u).arrows,
      D.Adj a.2.1 a.1) :
    reverseArrowWalk (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u) hrev =
      TauCeti.ArrowWalk.nil u := by
  rfl

/-- Unfolding `reverseArrowWalk` on a right-extended walk `p.cons e`. -/
theorem reverseArrowWalk_cons {u x y : V} (p : TauCeti.ArrowWalk D.AdjHom u x) (e : D.AdjHom x y)
    (hrev : ∀ a ∈ (p.cons e).arrows, D.Adj a.2.1 a.1) :
    reverseArrowWalk (p.cons e) hrev =
      ((TauCeti.ArrowWalk.nil y).cons ⟨hrev ⟨x, y, e⟩ (by simp)⟩).comp
        (reverseArrowWalk p fun a ha ↦ hrev a (by simp [ha])) := by
  rfl

/-- Reversing a walk preserves its length. -/
@[simp, grind =] theorem length_reverseArrowWalk {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, D.Adj a.2.1 a.1) :
    (reverseArrowWalk p hrev).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change D.AdjHom x y at e
    let e' : D.AdjHom y x := ⟨hrev ⟨x, y, e⟩ (by simp)⟩
    let s : TauCeti.ArrowWalk D.AdjHom y x := (TauCeti.ArrowWalk.nil y).cons e'
    have hcomp :
        (s.comp (reverseArrowWalk q fun a ha ↦ hrev a (by simp [ha]))).length =
          s.length + (reverseArrowWalk q fun a ha ↦ hrev a (by simp [ha])).length :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ y x s u _
    change (s.comp (reverseArrowWalk q fun a ha ↦ hrev a (by simp [ha]))).length =
      TauCeti.ArrowWalk.length q + 1
    rw [hcomp, ih]
    change 1 + TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length q + 1
    omega

/-- The vertex sequence of a reversed walk is the reverse of the original vertex sequence. -/
@[simp, grind =] theorem vertices_reverseArrowWalk {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, D.Adj a.2.1 a.1) :
    (reverseArrowWalk p hrev).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change D.AdjHom x y at e
    let e' : D.AdjHom y x := ⟨hrev ⟨x, y, e⟩ (by simp)⟩
    change (((TauCeti.ArrowWalk.nil y).cons e').comp
        (reverseArrowWalk q fun a ha ↦ hrev a (by simp [ha]))).vertices =
      (TauCeti.ArrowWalk.cons q e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Reversing a concatenated walk `p.comp q` reverses each factor and swaps their order. -/
theorem reverseArrowWalk_comp {u v w : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (q : TauCeti.ArrowWalk D.AdjHom v w)
    (hrev : ∀ a ∈ (p.comp q).arrows, D.Adj a.2.1 a.1) :
    reverseArrowWalk (p.comp q) hrev =
      (reverseArrowWalk q fun a ha ↦ hrev a (by simp [ha])).comp
        (reverseArrowWalk p fun a ha ↦ hrev a (by simp [ha])) := by
  induction q with
  | nil =>
    apply TauCeti.ArrowWalk.vertices_injective
    rw [TauCeti.ArrowWalk.vertices_comp, vertices_reverseArrowWalk, vertices_reverseArrowWalk,
      TauCeti.ArrowWalk.vertices_comp]
    simp
  | @cons x y q' e ih =>
    change D.AdjHom x y at e
    apply TauCeti.ArrowWalk.vertices_injective
    have hv := congrArg (TauCeti.ArrowWalk.vertices (Q := D.AdjHom))
      (ih fun a ha ↦ hrev a (by
        have hcomp_eq : p.comp (TauCeti.ArrowWalk.cons q' e) = (p.comp q').cons e :=
          @Quiver.Path.comp_cons V ⟨D.AdjHom⟩ _ _ _ _ p q' e
        rw [hcomp_eq, TauCeti.ArrowWalk.arrows_cons]
        exact List.mem_append_left _ ha))
    simp only [vertices_reverseArrowWalk, TauCeti.ArrowWalk.vertices_comp] at hv ⊢
    change (p.vertices.dropLast ++ (TauCeti.ArrowWalk.cons q' e).vertices).reverse =
      (TauCeti.ArrowWalk.cons q' e).vertices.reverse.dropLast ++ p.vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, ← List.append_assoc,
      List.reverse_append, List.reverse_singleton, List.singleton_append, hv,
      List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.dropLast_cons_of_ne_nil (by simp [@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩]),
      List.cons_append]

private lemma map_attach_reverse_eq_cons {α β : Type*} {l l' : List α} {x : α}
    (hl : l' = l ++ [x]) (f : ∀ a ∈ l', β) :
    l'.attach.reverse.map (fun ⟨a, ha⟩ ↦ f a ha) =
      f x (hl ▸ by simp) :: l.attach.reverse.map (fun ⟨a, ha⟩ ↦ f a (hl ▸ by simp [ha])) := by
  subst hl
  rw [List.attach_append, List.reverse_append, List.map_append]
  simp [List.map_reverse]

/-- The arrow list of `reverseArrowWalk p hrev` consists of the reversed arrows of `p` in reverse
order. -/
theorem arrows_reverseArrowWalk {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, D.Adj a.2.1 a.1) :
    (reverseArrowWalk p hrev).arrows =
      p.arrows.attach.reverse.map fun ⟨a, ha⟩ ↦ ⟨a.2.1, a.1, ⟨hrev a ha⟩⟩ := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change D.AdjHom x y at e
    have hcons := reverseArrowWalk_cons q e hrev
    change (reverseArrowWalk (TauCeti.ArrowWalk.cons q e) hrev).arrows =
      (TauCeti.ArrowWalk.cons q e).arrows.attach.reverse.map
        fun ⟨a, ha⟩ ↦ (⟨a.2.1, a.1, ⟨hrev a ha⟩⟩ : Σ a b, D.AdjHom a b)
    rw [hcons, TauCeti.ArrowWalk.arrows_comp, ih,
      map_attach_reverse_eq_cons (TauCeti.ArrowWalk.arrows_cons q e)
        (fun a ha ↦ (⟨a.2.1, a.1, ⟨hrev a ha⟩⟩ : Σ a b, D.AdjHom a b))]
    simp only [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append]

/-- Reversing a reversed directed walk recovers the original walk. -/
@[simp] theorem reverseArrowWalk_reverseArrowWalk {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, D.Adj a.2.1 a.1)
    (hrev' : ∀ a ∈ (reverseArrowWalk p hrev).arrows, D.Adj a.2.1 a.1) :
    reverseArrowWalk (reverseArrowWalk p hrev) hrev' = p :=
  TauCeti.ArrowWalk.vertices_injective (by simp)

end ReverseArrowWalk

section WalkAndCycleWeights

variable {V R : Type*} [CommSemiring R]

/-- Multiplicative weight of a directed walk in `supportDigraph A`, defined as the product of
entries `A x y` along all traversed arrows. -/
def walkWeight (A : Matrix V V R) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk (supportDigraph A).AdjHom u v → R
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => walkWeight A p * A x y

/-- The weight of the empty walk is `1`. -/
@[simp, grind =] theorem walkWeight_nil (A : Matrix V V R) (u : V) :
    walkWeight A (TauCeti.ArrowWalk.nil u) = 1 := by
  rfl

/-- Appending an arc `e` from `x` to `y` multiplies the walk weight by `A x y`. -/
@[simp, grind =] theorem walkWeight_cons (A : Matrix V V R) {u x y : V}
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u x) (e : (supportDigraph A).AdjHom x y) :
    walkWeight A (p.cons e) = walkWeight A p * A x y := by
  rfl

/-- The weight of a concatenated walk is the product of the weights of its factors. -/
@[simp, grind =] theorem walkWeight_comp (A : Matrix V V R) {u v w : V}
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u v)
    (q : TauCeti.ArrowWalk (supportDigraph A).AdjHom v w) :
    walkWeight A (p.comp q) = walkWeight A p * walkWeight A q := by
  induction q with
  | nil =>
    change walkWeight A p = walkWeight A p * walkWeight A (TauCeti.ArrowWalk.nil v)
    simp
  | @cons x y q e ih =>
    change (supportDigraph A).AdjHom x y at e
    change walkWeight A ((p.comp q).cons e) = walkWeight A p * (walkWeight A q * A x y)
    rw [walkWeight_cons, ih, mul_assoc]

/-- The weight of a walk equals the product of `A a.1 a.2.1` over its arrow list. -/
theorem walkWeight_eq_prod_arrows (A : Matrix V V R) {u v : V}
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u v) :
    walkWeight A p = (p.arrows.map fun a ↦ A a.1 a.2.1).prod := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- The weight of a reversed walk equals the product of the reversed-arc weights `A a.2.1 a.1`
along the original walk. -/
theorem walkWeight_reverseArrowWalk (A : Matrix V V R) {u v : V}
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, (supportDigraph A).Adj a.2.1 a.1) :
    walkWeight A (reverseArrowWalk p hrev) =
      (p.arrows.map fun a ↦ A a.2.1 a.1).prod := by
  rw [walkWeight_eq_prod_arrows, arrows_reverseArrowWalk, List.map_map,
    List.map_reverse, List.prod_reverse]
  congr 1
  trans (p.arrows.attach.map fun i ↦ A i.1.2.1 i.1.1)
  · apply List.map_congr_left
    rintro ⟨a, ha⟩ _
    rfl
  · exact List.attach_map_val (f := fun a : Σ x y, (supportDigraph A).AdjHom x y ↦ A a.2.1 a.1)

/-- Multiplicative weight of a vertex list `l : List V`, equal to the product of `A u v` over all
consecutive pairs `(u, v)` in `l`. -/
def listWalkWeight (A : Matrix V V R) : List V → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => A u v * listWalkWeight A (v :: rest)

/-- The vertex-list weight of `[]` is `1`. -/
@[simp, grind =] theorem listWalkWeight_nil (A : Matrix V V R) :
    listWalkWeight A [] = 1 := by
  rfl

/-- The vertex-list weight of a singleton `[u]` is `1`. -/
@[simp, grind =] theorem listWalkWeight_singleton (A : Matrix V V R) (u : V) :
    listWalkWeight A [u] = 1 := by
  rfl

/-- Recursive unfolding of `listWalkWeight` on a list of length at least `2`. -/
@[simp, grind =] theorem listWalkWeight_cons_cons (A : Matrix V V R) (u v : V) (rest : List V) :
    listWalkWeight A (u :: v :: rest) = A u v * listWalkWeight A (v :: rest) := by
  rfl

/-- Splitting `listWalkWeight` at an interior vertex `v`. -/
theorem listWalkWeight_append (A : Matrix V V R) (l₁ : List V) (v : V) (l₂ : List V) :
    listWalkWeight A (l₁ ++ v :: l₂) =
      listWalkWeight A (l₁ ++ [v]) * listWalkWeight A (v :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons w rest =>
      simp only [List.cons_append, listWalkWeight_cons_cons]
      rw [← List.cons_append, ih, List.cons_append, mul_assoc]

/-- Reversing a vertex list replaces `A` by its transpose `Aᵀ` in `listWalkWeight`. -/
theorem listWalkWeight_reverse (A : Matrix V V R) (l : List V) :
    listWalkWeight A l.reverse = listWalkWeight Aᵀ l := by
  induction l with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v rest =>
      have hsplit : (v :: rest).reverse.dropLast ++ [v] = (v :: rest).reverse := by simp
      calc
        listWalkWeight A (u :: v :: rest).reverse
            = listWalkWeight A ((v :: rest).reverse ++ [u]) := by simp
        _ = listWalkWeight A (((v :: rest).reverse.dropLast ++ [v]) ++ [u]) := by
              rw [hsplit]
        _ = listWalkWeight A ((v :: rest).reverse.dropLast ++ v :: [u]) := by
              rw [List.append_assoc]; rfl
        _ = listWalkWeight A ((v :: rest).reverse.dropLast ++ [v]) *
              listWalkWeight A [v, u] :=
              listWalkWeight_append A _ v [u]
        _ = listWalkWeight A (v :: rest).reverse * A v u := by
              rw [hsplit]; simp
        _ = A v u * listWalkWeight Aᵀ (v :: rest) := by rw [ih, mul_comm]
        _ = listWalkWeight Aᵀ (u :: v :: rest) := by simp

/-- The weight of a directed walk equals the vertex-list weight of its vertex sequence. -/
theorem walkWeight_eq_listWalkWeight_vertices (A : Matrix V V R) {u v : V}
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u v) :
    walkWeight A p = listWalkWeight A p.vertices := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change (supportDigraph A).AdjHom x y at e
    have hsplit : (TauCeti.ArrowWalk.vertices q).dropLast ++ [x] = TauCeti.ArrowWalk.vertices q :=
      @Quiver.Path.dropLast_append_end_eq V ⟨(supportDigraph A).AdjHom⟩ _ _ q
    calc
      walkWeight A (TauCeti.ArrowWalk.cons q e) =
          listWalkWeight A (TauCeti.ArrowWalk.vertices q) * A x y := by
        rw [walkWeight_cons, ih]
      _ = listWalkWeight A ((TauCeti.ArrowWalk.vertices q).dropLast ++ [x]) *
            listWalkWeight A [x, y] := by
        rw [hsplit]; simp
      _ = listWalkWeight A ((TauCeti.ArrowWalk.vertices q).dropLast ++ x :: [y]) :=
        (listWalkWeight_append A _ x [y]).symm
      _ = listWalkWeight A (((TauCeti.ArrowWalk.vertices q).dropLast ++ [x]) ++ [y]) := by
        rw [List.append_assoc]; rfl
      _ = listWalkWeight A (TauCeti.ArrowWalk.vertices q ++ [y]) := by
        rw [hsplit]
      _ = listWalkWeight A (TauCeti.ArrowWalk.cons q e).vertices := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

/-- Cyclic weight of a vertex list `C`, defined as the product of consecutive edge weights
`listWalkWeight A C` multiplied by the closing edge weight from `C.getLast` back to `C.head`. -/
def cycleWeight (A : Matrix V V R) : List V → R
  | [] => 1
  | u :: rest =>
    listWalkWeight A (u :: rest) * A ((u :: rest).getLast (List.cons_ne_nil u rest)) u

/-- The cycle weight of the empty list is `1`. -/
@[simp, grind =] theorem cycleWeight_nil (A : Matrix V V R) :
    cycleWeight A [] = 1 := by
  rfl

/-- The cycle weight of a nonempty list `u :: rest` is `listWalkWeight A (u :: rest)` times
the closing edge weight back to `u`. -/
theorem cycleWeight_cons (A : Matrix V V R) (u : V) (rest : List V) :
    cycleWeight A (u :: rest) =
      listWalkWeight A (u :: rest) * A ((u :: rest).getLast (List.cons_ne_nil u rest)) u := by
  rfl

/-- The cycle weight of a singleton `[u]` is the loop entry `A u u`. -/
@[simp, grind =] theorem cycleWeight_singleton (A : Matrix V V R) (u : V) :
    cycleWeight A [u] = A u u := by
  simp [cycleWeight_cons]

/-- Explicit cycle weight of a directed triple `[i, j, k]`. -/
theorem cycleWeight_triple (A : Matrix V V R) (i j k : V) :
    cycleWeight A [i, j, k] = A i j * A j k * A k i := by
  simp [cycleWeight_cons, mul_assoc]

/-- Explicit cycle weight of the reversed triple `[i, j, k].reverse`. -/
theorem cycleWeight_triple_reverse (A : Matrix V V R) (i j k : V) :
    cycleWeight A [i, j, k].reverse = A j i * A k j * A i k := by
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    cycleWeight_cons, listWalkWeight_cons_cons, listWalkWeight_singleton, mul_one,
    List.getLast_cons_cons, List.getLast_singleton]
  rw [mul_comm (A k j) (A j i)]

/-- Reversing a vertex list replaces `A` by its transpose `Aᵀ` in `cycleWeight`. -/
theorem cycleWeight_reverse (A : Matrix V V R) (C : List V) :
    cycleWeight A C.reverse = cycleWeight Aᵀ C := by
  cases C with
  | nil => simp
  | cons u rest =>
    have hne : (u :: rest).reverse ≠ [] := by simp
    set v : V := (u :: rest).getLast (List.cons_ne_nil u rest)
    have hhead : (u :: rest).reverse.head hne = v := by
      rw [List.head_reverse]
    have hlast : (u :: rest).reverse.getLast hne = u := by
      simp
    rcases hrev_eq : (u :: rest).reverse with _ | ⟨x, xs⟩
    · exact (hne hrev_eq).elim
    · have hx : x = v := by simpa [hrev_eq] using hhead
      have hxs_last : (x :: xs).getLast (List.cons_ne_nil x xs) = u := by
        simpa [hrev_eq] using hlast
      rw [cycleWeight_cons, hxs_last, ← hrev_eq, hx, listWalkWeight_reverse, cycleWeight_cons]
      simp [v]

private lemma listWalkWeight_eq_prod_zip_tail (A : Matrix V V R) (l : List V) :
    listWalkWeight A l = ((l.zip l.tail).map fun e ↦ A e.1 e.2).prod := by
  induction l with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v rest =>
      simp only [listWalkWeight_cons_cons, List.tail_cons, List.zip_cons_cons, List.map_cons,
        List.prod_cons]
      simpa [List.tail_cons] using congrArg (A u v * ·) ih

private lemma zip_dropLast_self_tail (l : List V) :
    l.dropLast.zip l.tail = l.zip l.tail := by
  induction l with
  | nil => rfl
  | cons u t ih =>
    cases t with
    | nil => rfl
    | cons v rest =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest), List.tail_cons,
        List.zip_cons_cons]
      simpa [List.tail_cons] using congrArg ((u, v) :: ·) ih

/-- Expresses `cycleWeight A C` as the product of edge weights `A u v` along `C.zip (C.rotate 1)`.
-/
theorem cycleWeight_eq_prod_zip_rotate (A : Matrix V V R) (C : List V) :
    cycleWeight A C = ((C.zip (C.rotate 1)).map fun e ↦ A e.1 e.2).prod := by
  cases C with
  | nil => simp
  | cons u rest =>
    have hne : u :: rest ≠ [] := List.cons_ne_nil u rest
    have hrot : (u :: rest).rotate 1 = rest ++ [u] := by
      simp [List.rotate_cons_succ]
    have hsplit : (u :: rest).dropLast ++ [(u :: rest).getLast hne] = u :: rest :=
      List.dropLast_append_getLast hne
    have hlen : (u :: rest).dropLast.length = rest.length := by
      simp
    rw [cycleWeight_cons, hrot]
    conv_rhs => rw [← hsplit]
    rw [List.zip_append hlen, List.map_append, List.prod_append, List.zip_cons_cons,
      List.zip_nil_right, List.map_singleton, List.prod_singleton]
    congr 1
    rw [listWalkWeight_eq_prod_zip_tail]
    congr 2
    simpa [List.tail_cons] using (zip_dropLast_self_tail (u :: rest)).symm

/-- Expresses `cycleWeight A C.reverse` as the product of reversed edge weights `A v u` along the
cyclic edges `C.zip (C.rotate 1)` of `C`. -/
theorem cycleWeight_reverse_eq (A : Matrix V V R) (C : List V) :
    cycleWeight A C.reverse = ((C.zip (C.rotate 1)).map fun e ↦ A e.2 e.1).prod := by
  rw [cycleWeight_reverse, cycleWeight_eq_prod_zip_rotate]
  rfl

end WalkAndCycleWeights

end

end Papers.arxiv_2109_10343
