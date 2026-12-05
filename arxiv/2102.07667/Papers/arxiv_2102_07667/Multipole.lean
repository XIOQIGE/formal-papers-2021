module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# Multipoles, Two-Vertex-Colourings, and the Petersen Four-Pole

Foundational definitions and structural properties of two-vertex colourings, multipoles,
dangling-edge joining operations, and the Petersen $4$-pole from Jean Paul Zerafa,
*"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667`, under standard Lean axioms:

1. **Two-colour palette and balanced colourings** (`Manuscript.tex` Section 1, lines 40–42):
   `VertexColor`, `VertexColor.swap`, `VertexColor.equivBool`, `IsBalancedVertexColoring`, and
   `IsUnbalancedVertexColoring`.
2. **Multipoles, $k$-poles, and dangling-edge joining** (`Manuscript.tex` Section 2, lines 64–66):
   `Multipole V D`, `Multipole.IsKPole`, `Multipole.totalDegree`, `Multipole.joinDanglingEdges`,
   and `Multipole.joinDanglingToVertex`.
3. **The Petersen $4$-pole** (`Manuscript.tex` Section 2, lines 68–76, Figure 1
   `petersen4pole.pdf`): `PetersenDangling`, `PetersenPoleVert`, `petersenPoleGraph`,
   `petersenFourPole`, $D_4$ automorphisms (`swapLeftIso`, `swapRightIso`, `swapSidesIso`),
   isomorphisms grounding `petersenPoleGraph` on deleting any adjacent pair from
   `SimpleGraph.petersenGraph` (`petersenPoleIsoBase`, `exists_petersenPoleIso_of_adj`), and the
   proper $3$-edge-colouring boundary-pair theorem
   (`petersenFourPole_dangling_color_eq_of_isProperThreeEdgeColoring`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

/-! ### 1. Two-colour palette and balanced $2$-vertex-colourings -/

/-- Two-colour vertex palette representing colours $1$ (black) and $2$ (white). -/
inductive VertexColor : Type
  | one | two
  deriving DecidableEq, Repr

instance instInhabitedVertexColor : Inhabited VertexColor := ⟨.one⟩

instance instFintypeVertexColor : Fintype VertexColor where
  elems := {.one, .two}
  complete c := by cases c <;> simp

@[simp] theorem card_vertexColor : Fintype.card VertexColor = 2 := by rfl

/-- Involution interchanging the two vertex colours `one` and `two`. -/
@[expose] def VertexColor.swap : VertexColor → VertexColor
  | .one => .two | .two => .one

theorem VertexColor.swap_def : VertexColor.swap = fun | .one => .two | .two => .one := by rfl
@[simp] theorem VertexColor.swap_one : VertexColor.one.swap = .two := by rfl
@[simp] theorem VertexColor.swap_two : VertexColor.two.swap = .one := by rfl
@[simp] theorem VertexColor.swap_swap (c : VertexColor) : c.swap.swap = c := by cases c <;> rfl
theorem VertexColor.swap_involutive : Function.Involutive VertexColor.swap :=
  VertexColor.swap_swap
theorem VertexColor.swap_bijective : Function.Bijective VertexColor.swap :=
  VertexColor.swap_involutive.bijective
@[simp] theorem VertexColor.swap_ne_self (c : VertexColor) : c.swap ≠ c := by cases c <;> decide
@[simp] theorem VertexColor.self_ne_swap (c : VertexColor) : c ≠ c.swap := by cases c <;> decide
theorem VertexColor.eq_or_eq_swap (c d : VertexColor) : c = d ∨ c = d.swap := by
  cases c <;> cases d <;> simp
theorem VertexColor.ne_iff_eq_swap {c d : VertexColor} : c ≠ d ↔ c = d.swap := by
  cases c <;> cases d <;> simp
@[simp] theorem VertexColor.swap_eq_one_iff {c : VertexColor} : c.swap = .one ↔ c = .two := by
  cases c <;> simp
@[simp] theorem VertexColor.swap_eq_two_iff {c : VertexColor} : c.swap = .two ↔ c = .one := by
  cases c <;> simp

/-- Canonical equivalence between `VertexColor` and `Bool` (`one ↦ true`, `two ↦ false`). -/
@[expose] def VertexColor.equivBool : VertexColor ≃ Bool where
  toFun | .one => true | .two => false
  invFun | true => .one | false => .two
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

@[simp] theorem VertexColor.equivBool_one : VertexColor.equivBool .one = true := by rfl
@[simp] theorem VertexColor.equivBool_two : VertexColor.equivBool .two = false := by rfl
@[simp] theorem VertexColor.equivBool_symm_true : VertexColor.equivBool.symm true = .one := by rfl
@[simp] theorem VertexColor.equivBool_symm_false : VertexColor.equivBool.symm false = .two := by
  rfl
@[simp] theorem VertexColor.equivBool_swap (c : VertexColor) :
    VertexColor.equivBool c.swap = !VertexColor.equivBool c := by cases c <;> rfl

/-- A $2$-vertex-colouring of a finite vertex type is *balanced* when its two colour classes have
equal cardinality. -/
def IsBalancedVertexColoring {V : Type*} [Fintype V] (c : V → VertexColor) : Prop :=
  (Finset.univ.filter fun v ↦ c v = .one).card = (Finset.univ.filter fun v ↦ c v = .two).card

theorem isBalancedVertexColoring_def {V : Type*} [Fintype V] :
    IsBalancedVertexColoring (V := V) = fun c ↦
      (Finset.univ.filter fun v ↦ c v = .one).card =
        (Finset.univ.filter fun v ↦ c v = .two).card := by rfl

theorem isBalancedVertexColoring_iff {V : Type*} [Fintype V] (c : V → VertexColor) :
    IsBalancedVertexColoring c ↔
      (Finset.univ.filter fun v ↦ c v = .one).card =
        (Finset.univ.filter fun v ↦ c v = .two).card := by rfl

theorem card_filter_one_add_card_filter_two {V : Type*} [Fintype V] (c : V → VertexColor) :
    (Finset.univ.filter fun v ↦ c v = .one).card +
      (Finset.univ.filter fun v ↦ c v = .two).card = Fintype.card V := by
  have h : Finset.univ.filter (fun v ↦ c v = .two) = Finset.univ.filter (fun v ↦ ¬ c v = .one) :=
    by ext v; cases hv : c v <;> simp [hv]
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

@[simp] theorem isBalancedVertexColoring_swap_comp {V : Type*} [Fintype V] (c : V → VertexColor) :
    IsBalancedVertexColoring (VertexColor.swap ∘ c) ↔ IsBalancedVertexColoring c := by
  rw [isBalancedVertexColoring_iff, isBalancedVertexColoring_iff, eq_comm]; simp

theorem isBalancedVertexColoring_swap {V : Type*} [Fintype V] (c : V → VertexColor) :
    IsBalancedVertexColoring (fun v ↦ (c v).swap) ↔ IsBalancedVertexColoring c :=
  isBalancedVertexColoring_swap_comp c

/-- A $2$-vertex-colouring of a finite vertex type is *unbalanced* when its two colour classes do
not have equal cardinality. -/
def IsUnbalancedVertexColoring {V : Type*} [Fintype V] (c : V → VertexColor) : Prop :=
  ¬ IsBalancedVertexColoring c

theorem isUnbalancedVertexColoring_def {V : Type*} [Fintype V] :
    IsUnbalancedVertexColoring (V := V) = fun c ↦ ¬ IsBalancedVertexColoring c := by rfl

theorem isUnbalancedVertexColoring_iff {V : Type*} [Fintype V] (c : V → VertexColor) :
    IsUnbalancedVertexColoring c ↔ ¬ IsBalancedVertexColoring c := by rfl

@[simp] theorem isUnbalancedVertexColoring_swap_comp {V : Type*} [Fintype V]
    (c : V → VertexColor) :
    IsUnbalancedVertexColoring (VertexColor.swap ∘ c) ↔ IsUnbalancedVertexColoring c := by
  simp [isUnbalancedVertexColoring_iff]

theorem isUnbalancedVertexColoring_swap {V : Type*} [Fintype V] (c : V → VertexColor) :
    IsUnbalancedVertexColoring (fun v ↦ (c v).swap) ↔ IsUnbalancedVertexColoring c :=
  isUnbalancedVertexColoring_swap_comp c

/-! ### 2. Multipoles, $k$-poles, and dangling-edge joining -/

/-- A *multipole* on vertex type `V` and dangling-edge type `D`, consisting of an internal simple
graph `graph : SimpleGraph V` and an incidence map `endVertex : D → V`. -/
@[ext]
structure Multipole (V : Type u) (D : Type v) where
  /-- Internal simple graph on the vertex set `V`. -/
  graph : SimpleGraph V
  /-- Unique endvertex in `V` of each dangling edge in `D`. -/
  endVertex : D → V

section MultipoleAPI

variable {V : Type u} {D : Type v}

/-- A multipole `M` on a finite dangling-edge type `D` is a *$k$-pole* if `Fintype.card D = k`. -/
def Multipole.IsKPole [Fintype D] (_ : Multipole V D) (k : ℕ) : Prop := Fintype.card D = k

theorem Multipole.isKPole_def [Fintype D] (M : Multipole V D) (k : ℕ) :
    M.IsKPole k = (Fintype.card D = k) := by rfl

@[simp, grind =]
theorem Multipole.isKPole_iff [Fintype D] (M : Multipole V D) (k : ℕ) :
    M.IsKPole k ↔ Fintype.card D = k := by rfl

/-- Total generalized degree of a vertex `v` in a finite multipole `M`. -/
def Multipole.totalDegree [Fintype V] [DecidableEq V] [Fintype D] (M : Multipole V D)
    [DecidableRel M.graph.Adj] (v : V) : ℕ :=
  M.graph.degree v + (Finset.univ.filter fun d : D ↦ M.endVertex d = v).card

theorem Multipole.totalDegree_def [Fintype V] [DecidableEq V] [Fintype D] (M : Multipole V D)
    [DecidableRel M.graph.Adj] :
    M.totalDegree = fun v ↦
      M.graph.degree v + (Finset.univ.filter fun d : D ↦ M.endVertex d = v).card := by rfl

@[simp] theorem Multipole.totalDegree_apply [Fintype V] [DecidableEq V] [Fintype D]
    (M : Multipole V D) [DecidableRel M.graph.Adj] (v : V) :
    M.totalDegree v =
      M.graph.degree v + (Finset.univ.filter fun d : D ↦ M.endVertex d = v).card := by rfl

private def addSingleEdge (G : SimpleGraph V) {a b : V} (hne : a ≠ b) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm.symm _ _ := by
    rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless.irrefl _ := by
    rintro (h | ⟨rfl, heq⟩ | ⟨rfl, heq⟩)
    · exact G.loopless.irrefl _ h
    · exact hne heq
    · exact hne heq.symm

private theorem addSingleEdge_eq_sup (G : SimpleGraph V) {a b : V} (hne : a ≠ b) :
    addSingleEdge G hne = G ⊔ SimpleGraph.fromEdgeSet {s(a, b)} := by
  ext u v
  simp only [addSingleEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun hp ↦ Or.inr ⟨hp, hp.elim
    (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hne) (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hne.symm)⟩,
    fun h ↦ h.elim Or.inl fun hp ↦ Or.inr hp.1⟩

/-- *Joining two dangling edges* `d₁` and `d₂` of `M`: deletes both `d₁` and `d₂` and makes their
distinct endvertices adjacent. -/
def Multipole.joinDanglingEdges (M : Multipole V D) (d₁ d₂ : D)
    (hne : M.endVertex d₁ ≠ M.endVertex d₂) : Multipole V {d : D // d ≠ d₁ ∧ d ≠ d₂} where
  graph := addSingleEdge M.graph hne
  endVertex d := M.endVertex d.1

@[simp] theorem Multipole.joinDanglingEdges_endVertex (M : Multipole V D) (d₁ d₂ : D)
    (hne : M.endVertex d₁ ≠ M.endVertex d₂) (d : {d : D // d ≠ d₁ ∧ d ≠ d₂}) :
    (M.joinDanglingEdges d₁ d₂ hne).endVertex d = M.endVertex d.1 := by rfl

@[simp] theorem Multipole.joinDanglingEdges_adj (M : Multipole V D) (d₁ d₂ : D)
    (hne : M.endVertex d₁ ≠ M.endVertex d₂) (u v : V) :
    (M.joinDanglingEdges d₁ d₂ hne).graph.Adj u v ↔
      M.graph.Adj u v ∨ (u = M.endVertex d₁ ∧ v = M.endVertex d₂) ∨
        (u = M.endVertex d₂ ∧ v = M.endVertex d₁) := by rfl

theorem Multipole.joinDanglingEdges_graph (M : Multipole V D) (d₁ d₂ : D)
    (hne : M.endVertex d₁ ≠ M.endVertex d₂) :
    (M.joinDanglingEdges d₁ d₂ hne).graph =
      M.graph ⊔ SimpleGraph.fromEdgeSet {s(M.endVertex d₁, M.endVertex d₂)} :=
  addSingleEdge_eq_sup M.graph hne

theorem Multipole.joinDanglingEdges_adj_endVertex (M : Multipole V D) (d₁ d₂ : D)
    (hne : M.endVertex d₁ ≠ M.endVertex d₂) :
    (M.joinDanglingEdges d₁ d₂ hne).graph.Adj (M.endVertex d₁) (M.endVertex d₂) := by simp

theorem Multipole.isKPole_joinDanglingEdges [Fintype D] [DecidableEq D] (M : Multipole V D)
    {d₁ d₂ : D} (hd : d₁ ≠ d₂) (hne : M.endVertex d₁ ≠ M.endVertex d₂) {k : ℕ}
    (hk : M.IsKPole (k + 2)) : (M.joinDanglingEdges d₁ d₂ hne).IsKPole k := by
  rw [isKPole_iff] at hk ⊢; rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun d : D ↦ d ≠ d₁ ∧ d ≠ d₂) =
      (Finset.univ.erase d₁).erase d₂ := by ext d; simp [and_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hk]; omega

/-- *Joining a dangling edge to a vertex* `y`: deletes `d₀` and makes `M.endVertex d₀` adjacent to
`y`. -/
def Multipole.joinDanglingToVertex (M : Multipole V D) (d₀ : D) (y : V)
    (hne : M.endVertex d₀ ≠ y) : Multipole V {d : D // d ≠ d₀} where
  graph := addSingleEdge M.graph hne
  endVertex d := M.endVertex d.1

@[simp] theorem Multipole.joinDanglingToVertex_endVertex (M : Multipole V D) (d₀ : D) (y : V)
    (hne : M.endVertex d₀ ≠ y) (d : {d : D // d ≠ d₀}) :
    (M.joinDanglingToVertex d₀ y hne).endVertex d = M.endVertex d.1 := by rfl

@[simp] theorem Multipole.joinDanglingToVertex_adj (M : Multipole V D) (d₀ : D) (y : V)
    (hne : M.endVertex d₀ ≠ y) (u v : V) :
    (M.joinDanglingToVertex d₀ y hne).graph.Adj u v ↔
      M.graph.Adj u v ∨ (u = M.endVertex d₀ ∧ v = y) ∨ (u = y ∧ v = M.endVertex d₀) := by rfl

theorem Multipole.joinDanglingToVertex_graph (M : Multipole V D) (d₀ : D) (y : V)
    (hne : M.endVertex d₀ ≠ y) :
    (M.joinDanglingToVertex d₀ y hne).graph =
      M.graph ⊔ SimpleGraph.fromEdgeSet {s(M.endVertex d₀, y)} :=
  addSingleEdge_eq_sup M.graph hne

theorem Multipole.joinDanglingToVertex_adj_endVertex (M : Multipole V D) (d₀ : D) (y : V)
    (hne : M.endVertex d₀ ≠ y) :
    (M.joinDanglingToVertex d₀ y hne).graph.Adj (M.endVertex d₀) y := by simp

theorem Multipole.isKPole_joinDanglingToVertex [Fintype D] [DecidableEq D] (M : Multipole V D)
    (d₀ : D) (y : V) (hne : M.endVertex d₀ ≠ y) {k : ℕ} (hk : M.IsKPole (k + 1)) :
    (M.joinDanglingToVertex d₀ y hne).IsKPole k := by
  rw [isKPole_iff] at hk ⊢; rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun d : D ↦ d ≠ d₀) = Finset.univ.erase d₀ := by ext d; simp
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hk]; omega

/-- A pair `(c_int, c_dang)` is a *proper $3$-edge-colouring* of `M` if at each vertex of `M`, all
incident generalized edges receive pairwise distinct colours in `Fin 3`. -/
def Multipole.IsProperThreeEdgeColoring (M : Multipole V D) (c_int : Sym2 V → Fin 3)
    (c_dang : D → Fin 3) : Prop :=
  (∀ {v u₁ u₂ : V}, M.graph.Adj v u₁ → M.graph.Adj v u₂ → u₁ ≠ u₂ →
    c_int s(v, u₁) ≠ c_int s(v, u₂)) ∧
  (∀ {v u : V} {d : D}, M.graph.Adj v u → M.endVertex d = v → c_int s(v, u) ≠ c_dang d) ∧
  (∀ {d₁ d₂ : D}, M.endVertex d₁ = M.endVertex d₂ → d₁ ≠ d₂ → c_dang d₁ ≠ c_dang d₂)

theorem Multipole.isProperThreeEdgeColoring_iff (M : Multipole V D) (c_int : Sym2 V → Fin 3)
    (c_dang : D → Fin 3) :
    M.IsProperThreeEdgeColoring c_int c_dang ↔
      (∀ {v u₁ u₂ : V}, M.graph.Adj v u₁ → M.graph.Adj v u₂ → u₁ ≠ u₂ →
        c_int s(v, u₁) ≠ c_int s(v, u₂)) ∧
      (∀ {v u : V} {d : D}, M.graph.Adj v u → M.endVertex d = v → c_int s(v, u) ≠ c_dang d) ∧
      (∀ {d₁ d₂ : D}, M.endVertex d₁ = M.endVertex d₂ → d₁ ≠ d₂ →
        c_dang d₁ ≠ c_dang d₂) := by rfl

end MultipoleAPI

/-! ### 3. The Petersen $4$-pole and its $D_4$ symmetries -/

/-- The four ordered dangling edges of the Petersen $4$-pole: left `(l₁, l₂)` and right
`(r₁, r₂)`. -/
inductive PetersenDangling : Type
  | l₁ | l₂ | r₁ | r₂
  deriving DecidableEq, Repr

instance instInhabitedPetersenDangling : Inhabited PetersenDangling := ⟨.l₁⟩

instance instFintypePetersenDangling : Fintype PetersenDangling where
  elems := {.l₁, .l₂, .r₁, .r₂}
  complete d := by cases d <;> simp

@[simp] theorem card_petersenDangling : Fintype.card PetersenDangling = 4 := by rfl

/-- Boolean indicator distinguishing the left dangling pair `(l₁, l₂)` from `(r₁, r₂)`. -/
@[expose] def PetersenDangling.isLeft : PetersenDangling → Bool
  | .l₁ | .l₂ => true | .r₁ | .r₂ => false

@[simp] theorem PetersenDangling.isLeft_l₁ : PetersenDangling.l₁.isLeft = true := by rfl
@[simp] theorem PetersenDangling.isLeft_l₂ : PetersenDangling.l₂.isLeft = true := by rfl
@[simp] theorem PetersenDangling.isLeft_r₁ : PetersenDangling.r₁.isLeft = false := by rfl
@[simp] theorem PetersenDangling.isLeft_r₂ : PetersenDangling.r₂.isLeft = false := by rfl

/-- The eight vertices of the Petersen $4$-pole: boundary vertices `l₁, l₂, r₁, r₂` of internal
degree $2$ and internal degree-$3$ vertices `m₁, m₂, m₃, m₄`. -/
inductive PetersenPoleVert : Type
  | l₁ | l₂ | r₁ | r₂ | m₁ | m₂ | m₃ | m₄
  deriving DecidableEq, Repr

instance instInhabitedPetersenPoleVert : Inhabited PetersenPoleVert := ⟨.l₁⟩

instance instFintypePetersenPoleVert : Fintype PetersenPoleVert where
  elems := {.l₁, .l₂, .r₁, .r₂, .m₁, .m₂, .m₃, .m₄}
  complete v := by cases v <;> simp

@[simp] theorem card_petersenPoleVert : Fintype.card PetersenPoleVert = 8 := by rfl

/-- Boolean adjacency predicate for the $10$ internal edges of the Petersen $4$-pole. -/
@[expose] def petersenPoleAdj : PetersenPoleVert → PetersenPoleVert → Bool
  | .l₁, .m₁ | .l₁, .m₂ | .l₂, .m₃ | .l₂, .m₄ => true
  | .r₁, .m₁ | .r₁, .m₃ | .r₂, .m₂ | .r₂, .m₄ => true
  | .m₁, .l₁ | .m₁, .r₁ | .m₁, .m₄ | .m₂, .l₁ | .m₂, .r₂ | .m₂, .m₃ => true
  | .m₃, .l₂ | .m₃, .r₁ | .m₃, .m₂ | .m₄, .l₂ | .m₄, .r₂ | .m₄, .m₁ => true
  | _, _ => false

/-- Underlying $8$-vertex, $10$-edge simple graph of the Petersen $4$-pole. -/
@[expose] def petersenPoleGraph : SimpleGraph PetersenPoleVert where
  Adj u v := petersenPoleAdj u v = true
  symm.symm u v := by cases u <;> cases v <;> decide
  loopless.irrefl u := by cases u <;> decide

instance instDecidableRelPetersenPoleGraphAdj : DecidableRel petersenPoleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (petersenPoleAdj u v = true))

theorem petersenPoleGraph_def (u v : PetersenPoleVert) :
    petersenPoleGraph.Adj u v = (petersenPoleAdj u v = true) := by rfl

@[simp, grind =] theorem petersenPoleGraph_adj (u v : PetersenPoleVert) :
    petersenPoleGraph.Adj u v ↔ petersenPoleAdj u v = true := by rfl

theorem card_petersenPoleGraph_edgeFinset : petersenPoleGraph.edgeFinset.card = 10 := by decide

@[simp] theorem degree_petersenPoleGraph (v : PetersenPoleVert) :
    petersenPoleGraph.degree v =
      match v with | .l₁ | .l₂ | .r₁ | .r₂ => 2 | .m₁ | .m₂ | .m₃ | .m₄ => 3 := by
  cases v <;> decide

/-- Endvertex map assigning each dangling edge of the Petersen $4$-pole its boundary vertex. -/
@[expose] def petersenPoleEndVertex : PetersenDangling → PetersenPoleVert
  | .l₁ => .l₁ | .l₂ => .l₂ | .r₁ => .r₁ | .r₂ => .r₂

/-- The canonical *Petersen $4$-pole* as a `Multipole PetersenPoleVert PetersenDangling`. -/
@[expose] def petersenFourPole : Multipole PetersenPoleVert PetersenDangling where
  graph := petersenPoleGraph
  endVertex := petersenPoleEndVertex

instance instDecidableRelPetersenFourPoleAdj : DecidableRel petersenFourPole.graph.Adj :=
  instDecidableRelPetersenPoleGraphAdj

@[simp] theorem petersenFourPole_graph : petersenFourPole.graph = petersenPoleGraph := by rfl
@[simp] theorem petersenFourPole_endVertex_l₁ : petersenFourPole.endVertex .l₁ = .l₁ := by rfl
@[simp] theorem petersenFourPole_endVertex_l₂ : petersenFourPole.endVertex .l₂ = .l₂ := by rfl
@[simp] theorem petersenFourPole_endVertex_r₁ : petersenFourPole.endVertex .r₁ = .r₁ := by rfl
@[simp] theorem petersenFourPole_endVertex_r₂ : petersenFourPole.endVertex .r₂ = .r₂ := by rfl
theorem isKPole_petersenFourPole : petersenFourPole.IsKPole 4 := by simp
theorem totalDegree_petersenFourPole (v : PetersenPoleVert) :
    petersenFourPole.totalDegree v = 3 := by cases v <;> decide

private def mkPoleInvIso (f : PetersenPoleVert → PetersenPoleVert) (hinv : ∀ v, f (f v) = v)
    (hadj : ∀ u v, petersenPoleGraph.Adj (f u) (f v) ↔ petersenPoleGraph.Adj u v) :
    petersenPoleGraph ≃g petersenPoleGraph :=
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv, map_rel_iff' := hadj _ _ }

/-- Automorphism of `petersenPoleGraph` interchanging `l₁ ↔ l₂` while fixing `r₁, r₂`. -/
def swapLeftIso : petersenPoleGraph ≃g petersenPoleGraph :=
  mkPoleInvIso (fun v ↦ match v with
      | .l₁ => .l₂ | .l₂ => .l₁ | .r₁ => .r₁ | .r₂ => .r₂
      | .m₁ => .m₃ | .m₂ => .m₄ | .m₃ => .m₁ | .m₄ => .m₂)
    (fun v ↦ by cases v <;> rfl) (fun u v ↦ by cases u <;> cases v <;> decide)

@[simp] theorem swapLeftIso_apply (v : PetersenPoleVert) :
    swapLeftIso v = match v with
      | .l₁ => .l₂ | .l₂ => .l₁ | .r₁ => .r₁ | .r₂ => .r₂
      | .m₁ => .m₃ | .m₂ => .m₄ | .m₃ => .m₁ | .m₄ => .m₂ := by cases v <;> rfl
@[simp] theorem swapLeftIso_symm : swapLeftIso.symm = swapLeftIso := by rfl

/-- Automorphism of `petersenPoleGraph` interchanging `r₁ ↔ r₂` while fixing `l₁, l₂`. -/
def swapRightIso : petersenPoleGraph ≃g petersenPoleGraph :=
  mkPoleInvIso (fun v ↦ match v with
      | .l₁ => .l₁ | .l₂ => .l₂ | .r₁ => .r₂ | .r₂ => .r₁
      | .m₁ => .m₂ | .m₂ => .m₁ | .m₃ => .m₄ | .m₄ => .m₃)
    (fun v ↦ by cases v <;> rfl) (fun u v ↦ by cases u <;> cases v <;> decide)

@[simp] theorem swapRightIso_apply (v : PetersenPoleVert) :
    swapRightIso v = match v with
      | .l₁ => .l₁ | .l₂ => .l₂ | .r₁ => .r₂ | .r₂ => .r₁
      | .m₁ => .m₂ | .m₂ => .m₁ | .m₃ => .m₄ | .m₄ => .m₃ := by cases v <;> rfl
@[simp] theorem swapRightIso_symm : swapRightIso.symm = swapRightIso := by rfl

/-- Automorphism of `petersenPoleGraph` interchanging the left and right sides (`l₁ ↔ r₁`,
`l₂ ↔ r₂`, fixing `m₁, m₄`, and swapping `m₂ ↔ m₃`). -/
def swapSidesIso : petersenPoleGraph ≃g petersenPoleGraph :=
  mkPoleInvIso (fun v ↦ match v with
      | .l₁ => .r₁ | .l₂ => .r₂ | .r₁ => .l₁ | .r₂ => .l₂
      | .m₁ => .m₁ | .m₂ => .m₃ | .m₃ => .m₂ | .m₄ => .m₄)
    (fun v ↦ by cases v <;> rfl) (fun u v ↦ by cases u <;> cases v <;> decide)

@[simp] theorem swapSidesIso_apply (v : PetersenPoleVert) :
    swapSidesIso v = match v with
      | .l₁ => .r₁ | .l₂ => .r₂ | .r₁ => .l₁ | .r₂ => .l₂
      | .m₁ => .m₁ | .m₂ => .m₃ | .m₃ => .m₂ | .m₄ => .m₄ := by cases v <;> rfl
@[simp] theorem swapSidesIso_symm : swapSidesIso.symm = swapSidesIso := by rfl

/-! ### 4. Grounding on `SimpleGraph.petersenGraph` -/

/-- Multipole obtained from `SimpleGraph.petersenGraph` by deleting `s` and `t`, with left
dangling edges from neighbors of `s` other than `t` and right dangling edges from neighbors of `t`
other than `s`. -/
def petersenDeletedMultipole (s t : Fin 5 × Bool) :
    Multipole {w : Fin 5 × Bool // w ≠ s ∧ w ≠ t}
      ({w : Fin 5 × Bool // petersenGraph.Adj s w ∧ w ≠ t} ⊕
        {w : Fin 5 × Bool // petersenGraph.Adj t w ∧ w ≠ s}) where
  graph := petersenGraph.induce {w : Fin 5 × Bool | w ≠ s ∧ w ≠ t}
  endVertex
    | Sum.inl u => ⟨u.1, u.2.1.ne', u.2.2⟩
    | Sum.inr u => ⟨u.1, u.2.2, u.2.1.ne'⟩

/-- Explicit graph isomorphism between `petersenPoleGraph` and the subgraph of
`SimpleGraph.petersenGraph` obtained by deleting the adjacent vertices `s = (0, false)` and
`t = (1, false)`, mapping `(l₁, l₂)` to `((4, false), (0, true))` and `(r₁, r₂)` to
`((2, false), (1, true))`. -/
def petersenPoleIsoBase :
    petersenPoleGraph ≃g petersenGraph.induce {w : Fin 5 × Bool | w ≠ (0, false) ∧ w ≠ (1, false)}
    where
  toFun
    | .l₁ => ⟨(4, false), by decide⟩ | .l₂ => ⟨(0, true), by decide⟩
    | .r₁ => ⟨(2, false), by decide⟩ | .r₂ => ⟨(1, true), by decide⟩
    | .m₁ => ⟨(3, false), by decide⟩ | .m₂ => ⟨(4, true), by decide⟩
    | .m₃ => ⟨(2, true), by decide⟩  | .m₄ => ⟨(3, true), by decide⟩
  invFun w := match hw : w.1 with
    | (0, false) => absurd hw w.2.1 | (1, false) => absurd hw w.2.2
    | (4, false) => .l₁ | (0, true) => .l₂ | (2, false) => .r₁ | (1, true) => .r₂
    | (3, false) => .m₁ | (4, true) => .m₂ | (2, true) => .m₃  | (3, true) => .m₄
  left_inv v := by cases v <;> rfl
  right_inv := by
    rintro ⟨⟨i, b⟩, hw⟩
    fin_cases i <;> cases b <;> first | exact absurd rfl hw.1 | exact absurd rfl hw.2 | rfl
  map_rel_iff' {u v} := by cases u <;> cases v <;> decide

@[simp] theorem petersenPoleIsoBase_l₁ : (petersenPoleIsoBase .l₁).1 = (4, false) := by rfl
@[simp] theorem petersenPoleIsoBase_l₂ : (petersenPoleIsoBase .l₂).1 = (0, true) := by rfl
@[simp] theorem petersenPoleIsoBase_r₁ : (petersenPoleIsoBase .r₁).1 = (2, false) := by rfl
@[simp] theorem petersenPoleIsoBase_r₂ : (petersenPoleIsoBase .r₂).1 = (1, true) := by rfl

private def petersenRotIso (k : Fin 5) : petersenGraph ≃g petersenGraph where
  toFun x := (x.1 + k, x.2)
  invFun x := (x.1 - k, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_rel_iff' {x y} := by
    rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩
    cases bx <;> cases by_ <;> simp [add_right_comm _ k]

private def petersenSwapRingIso : petersenGraph ≃g petersenGraph where
  toFun x := (2 * x.1, !x.2)
  invFun x := (3 * x.1, !x.2)
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  right_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  map_rel_iff' {x y} := by
    rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩
    fin_cases i <;> fin_cases j <;> cases bx <;> cases by_ <;> decide

private def petersenSpokeSwapFun : Fin 5 × Bool → Fin 5 × Bool
  | (1, false) => (0, true) | (0, true) => (1, false)
  | (2, false) => (3, true) | (3, true) => (2, false)
  | (1, true) => (2, true)  | (2, true) => (1, true) | x => x

private def petersenSpokeSwapIso : petersenGraph ≃g petersenGraph where
  toFun := petersenSpokeSwapFun
  invFun := petersenSpokeSwapFun
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  right_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩
    fin_cases i <;> fin_cases j <;> cases bx <;> cases by_ <;> decide

private theorem exists_petersenGraph_aut_of_adj {s t : Fin 5 × Bool}
    (hadj : petersenGraph.Adj s t) :
    ∃ φ : petersenGraph ≃g petersenGraph, φ (0, false) = s ∧ φ (1, false) = t := by
  rcases s with ⟨i, bs⟩; rcases t with ⟨j, bt⟩; cases bs <;> cases bt
  · rcases (petersenGraph_adj (i, false) (j, false)).mp hadj with rfl | rfl
    · exact ⟨petersenRotIso i, by simp [petersenRotIso], by simp [petersenRotIso, add_comm]⟩
    · refine ⟨(petersenRotIso (j + 1)).comp
        (petersenSwapRingIso.comp petersenSwapRingIso), ?_, ?_⟩ <;> (fin_cases j <;> decide)
  · obtain rfl : i = j := (petersenGraph_adj (i, false) (j, true)).mp hadj
    refine ⟨(petersenRotIso i).comp petersenSpokeSwapIso, ?_, ?_⟩ <;> (fin_cases i <;> decide)
  · obtain rfl : i = j := (petersenGraph_adj (i, true) (j, false)).mp hadj
    refine ⟨(petersenRotIso i).comp (petersenSwapRingIso.comp petersenSpokeSwapIso), ?_, ?_⟩ <;>
      (fin_cases i <;> decide)
  · rcases (petersenGraph_adj (i, true) (j, true)).mp hadj with rfl | rfl
    · refine ⟨(petersenRotIso i).comp petersenSwapRingIso, ?_, ?_⟩ <;> (fin_cases i <;> decide)
    · refine ⟨(petersenRotIso (j + 2)).comp
        (petersenSwapRingIso.comp (petersenSwapRingIso.comp petersenSwapRingIso)), ?_, ?_⟩ <;>
        (fin_cases j <;> decide)

private def autNeighborEquiv (φ : petersenGraph ≃g petersenGraph) (a b : Fin 5 × Bool) :
    {w : Fin 5 × Bool // petersenGraph.Adj a w ∧ w ≠ b} ≃
      {w : Fin 5 × Bool // petersenGraph.Adj (φ a) w ∧ w ≠ φ b} where
  toFun u := ⟨φ u.1, φ.map_rel_iff.mpr u.2.1, φ.injective.ne u.2.2⟩
  invFun u := ⟨φ.symm u.1, by rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact u.2.1,
    fun h ↦ u.2.2 (by have := congrArg φ h; simpa using this)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv u := Subtype.ext (φ.apply_symm_apply u.1)

theorem isKPole_petersenDeletedMultipole {s t : Fin 5 × Bool} (hadj : petersenGraph.Adj s t) :
    (petersenDeletedMultipole s t).IsKPole 4 := by
  obtain ⟨φ, rfl, rfl⟩ := exists_petersenGraph_aut_of_adj hadj
  rw [Multipole.isKPole_iff, Fintype.card_sum,
    ← Fintype.card_congr (autNeighborEquiv φ (0, false) (1, false)),
    ← Fintype.card_congr (autNeighborEquiv φ (1, false) (0, false))]
  decide

private def induceDeletedIso {s t : Fin 5 × Bool} (φ : petersenGraph ≃g petersenGraph)
    (hs : φ (0, false) = s) (ht : φ (1, false) = t) :
    petersenGraph.induce {w : Fin 5 × Bool | w ≠ (0, false) ∧ w ≠ (1, false)} ≃g
      petersenGraph.induce {w : Fin 5 × Bool | w ≠ s ∧ w ≠ t} where
  toFun w := ⟨φ w.1, fun h ↦ w.2.1 (φ.injective (h.trans hs.symm)),
    fun h ↦ w.2.2 (φ.injective (h.trans ht.symm))⟩
  invFun w := ⟨φ.symm w.1,
    fun h ↦ w.2.1 (by have := congrArg φ h; rw [φ.apply_symm_apply, hs] at this; exact this),
    fun h ↦ w.2.2 (by have := congrArg φ h; rw [φ.apply_symm_apply, ht] at this; exact this)⟩
  left_inv w := Subtype.ext (φ.symm_apply_apply w.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := φ.map_rel_iff

private theorem pair_eq_or_swap {φ : petersenGraph ≃g petersenGraph} {u₁ u₂ a b : Fin 5 × Bool}
    (h₁ : φ.symm u₁ = a ∨ φ.symm u₁ = b) (h₂ : φ.symm u₂ = a ∨ φ.symm u₂ = b) (hne : u₁ ≠ u₂) :
    (u₁ = φ a ∧ u₂ = φ b) ∨ (u₁ = φ b ∧ u₂ = φ a) := by
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
  · exact absurd (φ.symm.injective (h1.trans h2.symm)) hne
  · exact Or.inl ⟨by rw [← h1, φ.apply_symm_apply], by rw [← h2, φ.apply_symm_apply]⟩
  · exact Or.inr ⟨by rw [← h1, φ.apply_symm_apply], by rw [← h2, φ.apply_symm_apply]⟩
  · exact absurd (φ.symm.injective (h1.trans h2.symm)) hne

/-- Symmetry of the Petersen $4$-pole: for **every** pair of adjacent vertices `s, t` in
`SimpleGraph.petersenGraph` and **every** ordering `(u_l₁, u_l₂)` of the neighbors of `s` other
than `t` and `(u_r₁, u_r₂)` of the neighbors of `t` other than `s`, there exists a graph
isomorphism `e : petersenPoleGraph ≃g petersenGraph.induce {w | w ≠ s ∧ w ≠ t}` mapping
`(l₁, l₂, r₁, r₂)` to `(u_l₁, u_l₂, u_r₁, u_r₂)`. -/
theorem exists_petersenPoleIso_of_adj {s t u_l₁ u_l₂ u_r₁ u_r₂ : Fin 5 × Bool}
    (hadj : petersenGraph.Adj s t)
    (hl₁ : petersenGraph.Adj s u_l₁ ∧ u_l₁ ≠ t)
    (hl₂ : petersenGraph.Adj s u_l₂ ∧ u_l₂ ≠ t) (hl_ne : u_l₁ ≠ u_l₂)
    (hr₁ : petersenGraph.Adj t u_r₁ ∧ u_r₁ ≠ s)
    (hr₂ : petersenGraph.Adj t u_r₂ ∧ u_r₂ ≠ s) (hr_ne : u_r₁ ≠ u_r₂) :
    ∃ e : petersenPoleGraph ≃g petersenGraph.induce {w : Fin 5 × Bool | w ≠ s ∧ w ≠ t},
      (e .l₁).1 = u_l₁ ∧ (e .l₂).1 = u_l₂ ∧ (e .r₁).1 = u_r₁ ∧ (e .r₂).1 = u_r₂ := by
  obtain ⟨φ, rfl, rfl⟩ := exists_petersenGraph_aut_of_adj hadj
  let e₀ := (induceDeletedIso φ rfl rfl).comp petersenPoleIsoBase
  have hbL : ∀ {w : Fin 5 × Bool}, petersenGraph.Adj (0, false) w ∧ w ≠ (1, false) →
      w = (4, false) ∨ w = (0, true) := by rintro ⟨i, b⟩ h; fin_cases i <;> cases b <;> simp_all
  have hbR : ∀ {w : Fin 5 × Bool}, petersenGraph.Adj (1, false) w ∧ w ≠ (0, false) →
      w = (2, false) ∨ w = (1, true) := by rintro ⟨i, b⟩ h; fin_cases i <;> cases b <;> simp_all
  have hpL (u) (hu) := hbL ((autNeighborEquiv φ (0, false) (1, false)).symm ⟨u, hu⟩).2
  have hpR (u) (hu) := hbR ((autNeighborEquiv φ (1, false) (0, false)).symm ⟨u, hu⟩).2
  rcases pair_eq_or_swap (hpL u_l₁ hl₁) (hpL u_l₂ hl₂) hl_ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pair_eq_or_swap (hpR u_r₁ hr₁) (hpR u_r₂ hr₂) hr_ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨e₀, rfl, rfl, rfl, rfl⟩
  · exact ⟨e₀.comp swapRightIso, rfl, rfl, rfl, rfl⟩
  · exact ⟨e₀.comp swapLeftIso, rfl, rfl, rfl, rfl⟩
  · exact ⟨e₀.comp (swapLeftIso.comp swapRightIso), rfl, rfl, rfl, rfl⟩

/-! ### 5. Proper $3$-edge-colourings of the Petersen $4$-pole -/

private theorem exists_perm_fin3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide

private theorem fin3_eq_neg_add {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    z = -(x + y) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> first | contradiction | decide

private theorem fin3_petersen_core (x₂ y₃ z₄ w : Fin 3)
    (hx₂ : x₂ ≠ 0) (hy₃ : y₃ ≠ 1) (hz₄ : z₄ ≠ 2) (hwx₂ : x₂ ≠ w) (hwy₃ : y₃ ≠ w)
    (hl₂ : -(y₃ + w) ≠ z₄) (hr₂ : -(x₂ + w) ≠ -(2 + z₄)) :
    -(0 + x₂) = -(z₄ + -(y₃ + w)) ∧ -(1 + y₃) = -(-(x₂ + w) + -(2 + z₄)) := by
  fin_cases x₂ <;> fin_cases y₃ <;> fin_cases z₄ <;> fin_cases w <;>
    first | contradiction | decide

/-- **Boundary-pair equality for proper $3$-edge-colourings of the Petersen $4$-pole**: in every
proper `Fin 3`-edge-colouring of `petersenFourPole`, the two left dangling edges receive the same
colour (`c_dang .l₁ = c_dang .l₂`) and the two right dangling edges receive the same colour
(`c_dang .r₁ = c_dang .r₂`). -/
theorem petersenFourPole_dangling_color_eq_of_isProperThreeEdgeColoring
    {c_int : Sym2 PetersenPoleVert → Fin 3} {c_dang : PetersenDangling → Fin 3}
    (hc : petersenFourPole.IsProperThreeEdgeColoring c_int c_dang) :
    c_dang .l₁ = c_dang .l₂ ∧ c_dang .r₁ = c_dang .r₂ := by
  rcases hc with ⟨hint, hdang, _⟩
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm_fin3
    (@hint .m₁ .l₁ .r₁ (by decide) (by decide) (by decide))
    (@hint .m₁ .l₁ .m₄ (by decide) (by decide) (by decide))
    (@hint .m₁ .r₁ .m₄ (by decide) (by decide) (by decide))
  let ci : Sym2 PetersenPoleVert → Fin 3 := σ ∘ c_int
  let cd : PetersenDangling → Fin 3 := σ ∘ c_dang
  have hc0 : ci s(.m₁, .l₁) = 0 := h0
  have hc1 : ci s(.m₁, .r₁) = 1 := h1
  have hc2 : ci s(.m₁, .m₄) = 2 := h2
  have hsym (u v) : ci s(u, v) = ci s(v, u) := congrArg ci Sym2.eq_swap
  have hI (v u₁ u₂ : PetersenPoleVert) (h₁ : petersenPoleGraph.Adj v u₁ := by decide)
      (h₂ : petersenPoleGraph.Adj v u₂ := by decide) (hne : u₁ ≠ u₂ := by decide) :
      ci s(v, u₁) ≠ ci s(v, u₂) := σ.injective.ne (hint h₁ h₂ hne)
  have hD (v u : PetersenPoleVert) (d : PetersenDangling)
      (hv : petersenPoleGraph.Adj v u := by decide)
      (he : petersenFourPole.endVertex d = v := by rfl) :
      ci s(v, u) ≠ cd d := σ.injective.ne (hdang hv he)
  have hm₄_r₂ : ci s(.m₄, .r₂) = -(2 + ci s(.m₄, .l₂)) := by
    rw [← (hsym .m₄ .m₁).trans hc2]
    exact fin3_eq_neg_add (hI .m₄ .m₁ .l₂) (hI .m₄ .m₁ .r₂) (hI .m₄ .l₂ .r₂)
  have hm₂_r₂ : ci s(.m₂, .r₂) = -(ci s(.m₂, .l₁) + ci s(.m₂, .m₃)) :=
    fin3_eq_neg_add (hI .m₂ .l₁ .m₃) (hI .m₂ .l₁ .r₂) (hI .m₂ .m₃ .r₂)
  have hm₃_l₂ : ci s(.m₃, .l₂) = -(ci s(.m₃, .r₁) + ci s(.m₂, .m₃)) := by
    rw [hsym .m₂ .m₃]; exact fin3_eq_neg_add (hI .m₃ .r₁ .m₂) (hI .m₃ .r₁ .l₂) (hI .m₃ .m₂ .l₂)
  have hdl₁ : cd .l₁ = -(0 + ci s(.m₂, .l₁)) := by
    rw [← (hsym .l₁ .m₁).trans hc0, hsym .m₂ .l₁]
    exact fin3_eq_neg_add (hI .l₁ .m₁ .m₂) (hD .l₁ .m₁ .l₁) (hD .l₁ .m₂ .l₁)
  have hdl₂ : cd .l₂ = -(ci s(.m₄, .l₂) + -(ci s(.m₃, .r₁) + ci s(.m₂, .m₃))) := by
    rw [← hm₃_l₂, hsym .m₄ .l₂, hsym .m₃ .l₂]
    exact fin3_eq_neg_add (hI .l₂ .m₄ .m₃) (hD .l₂ .m₄ .l₂) (hD .l₂ .m₃ .l₂)
  have hdr₁ : cd .r₁ = -(1 + ci s(.m₃, .r₁)) := by
    rw [← (hsym .r₁ .m₁).trans hc1, hsym .m₃ .r₁]
    exact fin3_eq_neg_add (hI .r₁ .m₁ .m₃) (hD .r₁ .m₁ .r₁) (hD .r₁ .m₃ .r₁)
  have hdr₂ : cd .r₂ = -(-(ci s(.m₂, .l₁) + ci s(.m₂, .m₃)) + -(2 + ci s(.m₄, .l₂))) := by
    rw [← hm₂_r₂, ← hm₄_r₂, hsym .m₂ .r₂, hsym .m₄ .r₂]
    exact fin3_eq_neg_add (hI .r₂ .m₂ .m₄) (hD .r₂ .m₂ .r₂) (hD .r₂ .m₄ .r₂)
  have hcore := fin3_petersen_core (ci s(.m₂, .l₁)) (ci s(.m₃, .r₁))
    (ci s(.m₄, .l₂)) (ci s(.m₂, .m₃))
    (by rw [← hc0, hsym .m₂ .l₁, hsym .m₁ .l₁]; exact hI .l₁ .m₂ .m₁)
    (by rw [← hc1, hsym .m₃ .r₁, hsym .m₁ .r₁]; exact hI .r₁ .m₃ .m₁)
    (by rw [← hc2, hsym .m₁ .m₄]; exact hI .m₄ .l₂ .m₁) (hI .m₂ .l₁ .m₃)
    (by rw [hsym .m₂ .m₃]; exact hI .m₃ .r₁ .m₂)
    (by rw [← hm₃_l₂, hsym .m₃ .l₂, hsym .m₄ .l₂]; exact hI .l₂ .m₃ .m₄)
    (by rw [← hm₂_r₂, ← hm₄_r₂, hsym .m₂ .r₂, hsym .m₄ .r₂]; exact hI .r₂ .m₂ .m₄)
  exact ⟨σ.injective (hdl₁.trans (hcore.1.trans hdl₂.symm)),
    σ.injective (hdr₁.trans (hcore.2.trans hdr₂.symm))⟩

private def sampleEdgeColorFun : PetersenPoleVert → PetersenPoleVert → Fin 3
  | .m₁, .l₁ | .l₁, .m₁ | .m₄, .l₂ | .l₂, .m₄ | .m₂, .r₂ | .r₂, .m₂ | .m₃, .r₁ | .r₁, .m₃ => 0
  | .m₁, .r₁ | .r₁, .m₁ | .m₄, .r₂ | .r₂, .m₄ | .m₂, .l₁ | .l₁, .m₂ | .m₃, .l₂ | .l₂, .m₃ => 1
  | _, _ => 2

/-- Non-vacuity witness: `petersenFourPole` admits a proper `Fin 3`-edge-colouring. -/
theorem exists_isProperThreeEdgeColoring_petersenFourPole :
    ∃ (c_int : Sym2 PetersenPoleVert → Fin 3) (c_dang : PetersenDangling → Fin 3),
      petersenFourPole.IsProperThreeEdgeColoring c_int c_dang := by
  refine ⟨Sym2.lift ⟨sampleEdgeColorFun, fun u v ↦ by cases u <;> cases v <;> rfl⟩,
    fun _ ↦ 2, ?_, ?_, ?_⟩
  · intro v u₁ u₂; cases v <;> cases u₁ <;> cases u₂ <;> decide
  · intro v u d; cases d <;> cases v <;> cases u <;> decide
  · intro d₁ d₂; cases d₁ <;> cases d₂ <;> decide

end Papers.arxiv_2102_07667
