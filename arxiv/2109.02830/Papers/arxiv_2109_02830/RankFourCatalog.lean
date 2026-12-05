module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies

/-!
# Explicit Catalog of Reduced Rank-4 Signed Graphs (Figures 2, 3, and 4)

This module constructs the explicit finite families of reduced non-isolated signed simple graphs of
rank $4$ referenced in Lemmas 2.5, 2.6, 3.9, and Theorem 3.10 of Yong Lu and Qi Wu,
*"The rank of a signed graph in terms of girth"* (`arXiv:2109.02830v1`, citing Zhang and Yu,
*Linear Multilinear Algebra* 65 (2017) 635–652):

* **Figure 2** (`figure2Graph`, `figure2Sign`, indexed by `Fin 7`): the $7$ switching-equivalence
  classes of reduced non-isolated bipartite signed graphs of rank $4$, with index `0` representing
  $(G_1, \sigma) = 2K_2$ (the unique disconnected member) and indices `1..6` representing $P_4$,
  $P_5$, unbalanced $C_4^-$, $C_4^-$ with one pendant edge, $C_4^-$ with two pendant edges at
  opposite vertices, and unbalanced $C_6^-$.
* **Figures 3 and 4** (`figure3And4Graph`, `figure3And4Sign`, indexed by `Fin 37`): the $37$
  switching-equivalence classes of reduced non-isolated non-bipartite signed graphs of rank $4$
  (all of order $4 \le n \le 9$ and containing the triangle `{0, 1, 2}`).

## Main declarations

* `Papers.«arxiv-2109.02830».specGraph`, `specSign`: builds a concrete signed simple graph on
  `Fin n` from an upper-triangular signed edge list.
* `Papers.«arxiv-2109.02830».figure2Spec`, `figure2Graph`, `figure2Sign`,
  `IsSwitchingEquivFigure2`, `IsSwitchingEquivFigure2ExceptG1`: the Figure 2 catalog and switching
  predicates (with index `0` equal to $(G_1, \sigma) = 2K_2$).
* `Papers.«arxiv-2109.02830».figure3And4Spec`, `figure3And4Graph`, `figure3And4Sign`,
  `IsSwitchingEquivFigure3Or4`: the Figures 3–4 catalog and switching predicate.

## Source correspondence

* Lemma 2.5 (`\label{le:2.5}`, lines 159–162), Lemma 2.6 (`\label{le:2.6}`, lines 167–169),
  Lemma 3.9(a) (`\label{le:3.9}`, line 387), and Theorem 3.10(f) (`\label{th:3.10}`, line 407),
  `arXiv:2109.02830v1`.

## Formalization notes

See `Papers/arxiv-2109.02830/README.md` (`## Formalization Notes`) for isolated-vertex notes on
Lemmas 2.5 and 2.6.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Signed Graph Builder from Explicit Signed Edge Lists -/

/-- Underlying simple graph on `Fin n` defined by an undirected signed edge list
`edges : List (ℕ × ℕ × Bool)`. -/
@[expose] def specGraph (n : ℕ) (edges : List (ℕ × ℕ × Bool)) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.1, v.1, true) ∈ edges ∨ (u.1, v.1, false) ∈ edges ∨
       (v.1, u.1, true) ∈ edges ∨ (v.1, u.1, false) ∈ edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem specGraph_adj (n : ℕ) (edges : List (ℕ × ℕ × Bool)) (u v : Fin n) :
    (specGraph n edges).Adj u v ↔
      u ≠ v ∧
        ((u.1, v.1, true) ∈ edges ∨ (u.1, v.1, false) ∈ edges ∨
         (v.1, u.1, true) ∈ edges ∨ (v.1, u.1, false) ∈ edges) := by rfl

/-- Decidability of adjacency for `specGraph n edges`. -/
instance instDecidableRelSpecGraphAdj (n : ℕ) (edges : List (ℕ × ℕ × Bool)) :
    DecidableRel (specGraph n edges).Adj := fun u v ↦
  decidable_of_iff _ (specGraph_adj n edges u v).symm

/-- Edge-sign assignment on `Sym2 (Fin n)` from `edges`: `-1` when `(min, max, false) ∈ edges`,
and `1` otherwise. -/
@[expose] def specSign (n : ℕ) (edges : List (ℕ × ℕ × Bool)) : Sym2 (Fin n) → ℤˣ :=
  Sym2.lift ⟨fun u v ↦
    if (min u.1 v.1, max u.1 v.1, false) ∈ edges then -1 else 1,
    fun u v ↦ by simp [Nat.min_comm, Nat.max_comm]⟩

theorem specSign_mk (n : ℕ) (edges : List (ℕ × ℕ × Bool)) (u v : Fin n) :
    specSign n edges s(u, v) =
      if (min u.1 v.1, max u.1 v.1, false) ∈ edges then -1 else 1 := by rfl

/-! ### 2. Figure 2: Reduced Bipartite Signed Graphs of Rank 4 -/

/-- Specification `(order, signedEdges)` of the 7 reduced bipartite signed graphs of rank 4 in
Figure 2, with index `0` denoting $(G_1, \sigma) = 2K_2$. -/
@[expose] def figure2Spec (i : Fin 7) : ℕ × List (ℕ × ℕ × Bool) :=
  match i.1 with
  | 0 => (4, [(0, 2, true), (1, 3, true)])
  | 1 => (4, [(0, 1, true), (1, 2, true), (2, 3, true)])
  | 2 => (5, [(0, 1, true), (1, 2, true), (2, 3, true), (3, 4, true)])
  | 3 => (4, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false)])
  | 4 => (5, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false), (0, 4, true)])
  | 5 => (6, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false), (0, 4, true),
              (2, 5, true)])
  | _ => (6, [(0, 1, true), (1, 2, true), (2, 3, true), (3, 4, true), (4, 5, true),
              (0, 5, false)])

theorem figure2Spec_def (i : Fin 7) :
    figure2Spec i =
      match i.1 with
      | 0 => (4, [(0, 2, true), (1, 3, true)])
      | 1 => (4, [(0, 1, true), (1, 2, true), (2, 3, true)])
      | 2 => (5, [(0, 1, true), (1, 2, true), (2, 3, true), (3, 4, true)])
      | 3 => (4, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false)])
      | 4 => (5, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false), (0, 4, true)])
      | 5 => (6, [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false), (0, 4, true),
                  (2, 5, true)])
      | _ => (6, [(0, 1, true), (1, 2, true), (2, 3, true), (3, 4, true), (4, 5, true),
                  (0, 5, false)]) := by rfl

/-- Underlying graph of the `i`-th signed graph in Figure 2. -/
@[expose] def figure2Graph (i : Fin 7) : SimpleGraph (Fin (figure2Spec i).1) :=
  specGraph (figure2Spec i).1 (figure2Spec i).2

theorem figure2Graph_def (i : Fin 7) :
    figure2Graph i = specGraph (figure2Spec i).1 (figure2Spec i).2 := by rfl

/-- Edge-sign function of the `i`-th signed graph in Figure 2. -/
@[expose] def figure2Sign (i : Fin 7) : Sym2 (Fin (figure2Spec i).1) → ℤˣ :=
  specSign (figure2Spec i).1 (figure2Spec i).2

theorem figure2Sign_def (i : Fin 7) :
    figure2Sign i = specSign (figure2Spec i).1 (figure2Spec i).2 := by rfl

/-- `(G, σ)` is switching equivalent to one of the 7 signed graphs in Figure 2. -/
def IsSwitchingEquivFigure2 {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∃ i : Fin 7, IsSwitchingEquiv G σ (figure2Graph i) (figure2Sign i)

theorem isSwitchingEquivFigure2_def {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSwitchingEquivFigure2 G σ ↔
      ∃ i : Fin 7, IsSwitchingEquiv G σ (figure2Graph i) (figure2Sign i) := by rfl

/-- `(G, σ)` is switching equivalent to one of the signed graphs in Figure 2 except for
$(G_1, \sigma)$ (`i = 0`, the disconnected graph $2K_2$). -/
def IsSwitchingEquivFigure2ExceptG1 {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∃ i : Fin 7, i ≠ 0 ∧ IsSwitchingEquiv G σ (figure2Graph i) (figure2Sign i)

theorem isSwitchingEquivFigure2ExceptG1_def {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSwitchingEquivFigure2ExceptG1 G σ ↔
      ∃ i : Fin 7, i ≠ 0 ∧ IsSwitchingEquiv G σ (figure2Graph i) (figure2Sign i) := by rfl

/-! ### 3. Figures 3 and 4: Reduced Non-Bipartite Signed Graphs of Rank 4 -/

/-- Specification `(order, signedEdges)` of the 37 reduced non-bipartite signed graphs of rank 4
in Figures 3 and 4. -/
@[expose] def figure3And4Spec (i : Fin 37) : ℕ × List (ℕ × ℕ × Bool) :=
  match i.1 with
  | 0 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 3, false),
              (2, 3, false)])
  | 1 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 3, false),
              (2, 3, true)])
  | 2 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true)])
  | 3 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (2, 3, true)])
  | 4 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false)])
  | 5 => (4, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false), (1, 3, true),
              (2, 3, true)])
  | 6 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
              (1, 3, false), (1, 4, true), (2, 3, true), (2, 4, false), (3, 4, false)])
  | 7 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
              (3, 4, false)])
  | 8 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
              (2, 4, true)])
  | 9 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 4, false)])
  | 10 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 4, false),
               (3, 4, true)])
  | 11 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 4, false),
               (2, 4, true), (3, 4, false)])
  | 12 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 4, true), (2, 3, true), (3, 4, true)])
  | 13 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false), (1, 4, false)])
  | 14 => (5, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false), (1, 4, false),
               (3, 4, true)])
  | 15 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (3, 4, false), (4, 5, true)])
  | 16 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 5, true), (3, 4, false), (3, 5, false), (4, 5, true)])
  | 17 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (0, 5, false),
               (1, 2, true), (1, 5, true), (2, 4, true), (4, 5, true)])
  | 18 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 4, true), (4, 5, false)])
  | 19 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 4, true), (3, 5, true), (4, 5, true)])
  | 20 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 4, true), (2, 5, true), (3, 5, true), (4, 5, true)])
  | 21 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (2, 4, true), (2, 5, false)])
  | 22 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 4, false),
               (2, 5, false), (4, 5, true)])
  | 23 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true), (1, 4, false),
               (2, 5, false), (3, 4, true), (3, 5, true), (4, 5, true)])
  | 24 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false), (1, 4, false),
               (2, 5, false), (4, 5, false)])
  | 25 => (6, [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, false), (1, 4, false),
               (2, 5, false), (3, 4, true), (3, 5, true), (4, 5, false)])
  | 26 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (1, 6, false), (3, 4, false), (3, 6, true), (4, 5, true),
               (5, 6, false)])
  | 27 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (1, 6, false), (2, 6, true), (3, 4, false), (3, 6, false),
               (4, 5, true), (4, 6, true)])
  | 28 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 6, false), (3, 4, false), (4, 5, true), (4, 6, true),
               (5, 6, true)])
  | 29 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 6, false), (3, 4, false), (3, 6, true), (4, 5, true)])
  | 30 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (0, 5, false),
               (1, 2, true), (1, 5, true), (1, 6, false), (2, 4, true), (4, 5, true),
               (4, 6, false)])
  | 31 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (2, 4, true), (2, 6, false), (4, 5, false), (5, 6, true)])
  | 32 => (7, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (1, 6, false), (2, 4, true), (2, 6, true), (3, 5, true),
               (3, 6, true), (4, 5, true), (4, 6, true)])
  | 33 => (8, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (1, 6, false), (2, 7, false), (3, 4, false), (3, 6, true),
               (4, 5, true), (4, 7, true), (5, 6, false), (5, 7, true)])
  | 34 => (8, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
               (1, 5, false), (1, 6, false), (2, 6, true), (2, 7, false), (3, 4, false),
               (3, 6, false), (3, 7, true), (4, 5, true), (4, 6, true)])
  | 35 => (8, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (0, 5, false),
               (1, 2, true), (1, 5, true), (1, 6, false), (2, 4, true), (2, 7, false),
               (4, 5, true), (4, 6, false), (5, 7, false), (6, 7, true)])
  | _ => (9, [(0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false), (1, 2, true),
              (1, 5, false), (1, 6, false), (2, 7, false), (2, 8, false), (3, 4, false),
              (3, 6, true), (3, 8, true), (4, 5, true), (4, 7, true), (5, 6, false),
              (5, 7, true), (6, 8, true), (7, 8, false)])

/-- Underlying graph of the `i`-th signed graph in Figures 3 and 4. -/
@[expose] def figure3And4Graph (i : Fin 37) : SimpleGraph (Fin (figure3And4Spec i).1) :=
  specGraph (figure3And4Spec i).1 (figure3And4Spec i).2

theorem figure3And4Graph_def (i : Fin 37) :
    figure3And4Graph i = specGraph (figure3And4Spec i).1 (figure3And4Spec i).2 := by rfl

/-- Edge-sign function of the `i`-th signed graph in Figures 3 and 4. -/
@[expose] def figure3And4Sign (i : Fin 37) : Sym2 (Fin (figure3And4Spec i).1) → ℤˣ :=
  specSign (figure3And4Spec i).1 (figure3And4Spec i).2

theorem figure3And4Sign_def (i : Fin 37) :
    figure3And4Sign i = specSign (figure3And4Spec i).1 (figure3And4Spec i).2 := by rfl

/-- `(G, σ)` is switching equivalent to one of the 37 signed graphs in Figures 3 and 4. -/
def IsSwitchingEquivFigure3Or4 {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∃ i : Fin 37, IsSwitchingEquiv G σ (figure3And4Graph i) (figure3And4Sign i)

theorem isSwitchingEquivFigure3Or4_def {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSwitchingEquivFigure3Or4 G σ ↔
      ∃ i : Fin 37, IsSwitchingEquiv G σ (figure3And4Graph i) (figure3And4Sign i) := by rfl

end Papers.arxiv_2109_02830
