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

public import PaperLib.Combinatorics.InternalPartition.MonochromaticBisection
public import Papers.arxiv_2102_07667.Multipole

/-!
# Monochromatic-Bounded Colourings of the Petersen Four-Pole

This module formalizes the Section 1 bridge between `VertexColor` $2$-vertex-colourings and
$k$-bisections (`Manuscript.tex` lines 40–47, Conjecture 1 ``), the
three families of monochromatic-bounded colourings of the Petersen $4$-pole (`Manuscript.tex`
lines 89–114, Figures 2–4: `typea.pdf`, `typeb.pdf`, `typec.pdf`), their complete $18$-colouring
classification (`Manuscript.tex` line 116), and the Case I / Case III single-terminal
boundary-recolouring lemmas (`Manuscript.tex` lines 147, 158) from Jean Paul Zerafa,
*"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667`, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

/-! ### 1. Bridge from `VertexColor` colourings to $k$-bisections and Ban–Linial's Conjecture -/

section VertexColorBridge
variable {V : Type*}

/-- A $2$-vertex-colouring `c : V → VertexColor` is monochromatically `k`-bounded on `G` if every
connected component induced by each colour class `{v | c v = col}` is finite of size at most
`k`. -/
def IsVertexColorMonoBounded (G : SimpleGraph V) (k : ℕ) (c : V → VertexColor) : Prop :=
  ∀ col : VertexColor, G.HasComponentCardLe k {v : V | c v = col}
theorem isVertexColorMonoBounded_def (G : SimpleGraph V) (k : ℕ) :
    IsVertexColorMonoBounded G k =
      fun c ↦ ∀ col : VertexColor, G.HasComponentCardLe k {v : V | c v = col} := by rfl
@[simp, grind =] theorem isVertexColorMonoBounded_iff {G : SimpleGraph V} {k : ℕ}
    {c : V → VertexColor} : IsVertexColorMonoBounded G k c ↔
      ∀ col : VertexColor, G.HasComponentCardLe k {v : V | c v = col} := by rfl

theorem isVertexColorMonoBounded_iff_equivBool {G : SimpleGraph V} {k : ℕ}
    (c : V → VertexColor) :
    IsVertexColorMonoBounded G k c ↔ G.IsMonochromaticBounded k (VertexColor.equivBool ∘ c) := by
  have h1 : {v : V | (VertexColor.equivBool ∘ c) v = true} = {v : V | c v = .one} := by
    ext v; cases hcv : c v <;> simp [hcv]
  have h2 : {v : V | (VertexColor.equivBool ∘ c) v = false} = {v : V | c v = .two} := by
    ext v; cases hcv : c v <;> simp [hcv]
  rw [isVertexColorMonoBounded_iff, isMonochromaticBounded_iff, h1, h2]
  exact ⟨fun h ↦ ⟨h .one, h .two⟩, fun ⟨ho, ht⟩ col ↦ by cases col; exacts [ho, ht]⟩

theorem isVertexColorMonoBounded_two_iff {G : SimpleGraph V} {c : V → VertexColor} :
    IsVertexColorMonoBounded G 2 c ↔
      ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w := by
  rw [isVertexColorMonoBounded_iff_equivBool, isMonochromaticBounded_two_iff]
  simp [VertexColor.equivBool.injective.eq_iff]

theorem isBalancedVertexColoring_iff_equivBool [Fintype V] (c : V → VertexColor) :
    IsBalancedVertexColoring c ↔ IsBalancedColoring (VertexColor.equivBool ∘ c) := by
  have h1 : (Finset.univ.filter fun v ↦ (VertexColor.equivBool ∘ c) v = true) =
      Finset.univ.filter fun v ↦ c v = .one := by ext v; cases hcv : c v <;> simp [hcv]
  have h2 : (Finset.univ.filter fun v ↦ (VertexColor.equivBool ∘ c) v = false) =
      Finset.univ.filter fun v ↦ c v = .two := by ext v; cases hcv : c v <;> simp [hcv]
  rw [isBalancedVertexColoring_iff, isBalancedColoring_iff, h1, h2]

/-- A $2$-vertex-colouring `c : V → VertexColor` induces a `k`-bisection of a finite graph `G` if
it is balanced and monochromatically `k`-bounded on `G`. -/
def HasVertexColorBisection [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : V → VertexColor) : Prop :=
  IsBalancedVertexColoring c ∧ IsVertexColorMonoBounded G k c
theorem hasVertexColorBisection_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    HasVertexColorBisection G k =
      fun c ↦ IsBalancedVertexColoring c ∧ IsVertexColorMonoBounded G k c := by rfl
@[simp, grind =] theorem hasVertexColorBisection_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {c : V → VertexColor} : HasVertexColorBisection G k c ↔
      IsBalancedVertexColoring c ∧ IsVertexColorMonoBounded G k c := by rfl

theorem hasVertexColorBisection_two_iff [Fintype V] {G : SimpleGraph V} {c : V → VertexColor} :
    HasVertexColorBisection G 2 c ↔ IsBalancedVertexColoring c ∧
      ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w := by
  rw [hasVertexColorBisection_iff, isVertexColorMonoBounded_two_iff]

/-- Equivalence between `SimpleGraph.HasKBisection` and existence of a balanced,
monochromatically `k`-bounded `VertexColor` colouring on any finite graph. -/
theorem hasKBisection_iff_exists_vertexColor [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasKBisection k ↔ ∃ c : V → VertexColor, HasVertexColorBisection G k c := by
  rw [hasKBisection_iff_exists_coloring]
  refine ⟨fun ⟨b, hb, hm⟩ ↦ ⟨VertexColor.equivBool.symm ∘ b, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨VertexColor.equivBool ∘ c, ?_⟩⟩
  · have hcomp : VertexColor.equivBool ∘ (VertexColor.equivBool.symm ∘ b) = b := by ext v; simp
    rw [hasVertexColorBisection_iff, isBalancedVertexColoring_iff_equivBool,
      isVertexColorMonoBounded_iff_equivBool, hcomp]; exact ⟨hb, hm⟩
  · rwa [hasVertexColorBisection_iff, isBalancedVertexColoring_iff_equivBool,
      isVertexColorMonoBounded_iff_equivBool] at hc

/-- Equivalence between `G.HasKBisection 2` and existence of a balanced `VertexColor` colouring
in which every vertex has at most one same-colour neighbour. -/
theorem hasKBisection_two_iff_exists_vertexColor [Fintype V] {G : SimpleGraph V} :
    G.HasKBisection 2 ↔ ∃ c : V → VertexColor, IsBalancedVertexColoring c ∧
      ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w := by
  rw [hasKBisection_iff_exists_vertexColor]; simp_rw [hasVertexColorBisection_two_iff]
end VertexColorBridge

/-- Formulation of Ban–Linial's Conjecture (`SimpleGraph.BanLinialConjecture`) in terms of
`VertexColor` $2$-bisections on arbitrary finite vertex types. -/
theorem banLinialConjecture_iff_vertexColor.{w} :
    PaperLib.SimpleGraph.BanLinialConjecture ↔
      ∀ (V : Type w) [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → G.IsRegularOfDegree 3 → G.IsBridgeless →
          Nonempty (G ≃g petersenGraph) ∨
            ∃ c : V → VertexColor, HasVertexColorBisection G 2 c := by
  rw [banLinialConjecture_iff_fintype.{w}]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ or_congr_right hasKBisection_iff_exists_vertexColor

/-! ### 2. The monochromatic property on the Petersen $4$-pole -/

/-- A $2$-vertex-colouring `c` of the Petersen $4$-pole satisfies the *monochromatic property* if
every monochromatic connected component of `petersenPoleGraph` has at most $2$ vertices. -/
def HasPoleMonochromaticProp (c : PetersenPoleVert → VertexColor) : Prop :=
  ∀ col : VertexColor,
    ∀ C : (petersenPoleGraph.induce {v : PetersenPoleVert | c v = col}).ConnectedComponent,
      Nat.card C ≤ 2
theorem hasPoleMonochromaticProp_def : HasPoleMonochromaticProp = fun c ↦ ∀ col : VertexColor,
    ∀ C : (petersenPoleGraph.induce {v : PetersenPoleVert | c v = col}).ConnectedComponent,
      Nat.card C ≤ 2 := by rfl
theorem hasPoleMonochromaticProp_iff_card (c : PetersenPoleVert → VertexColor) :
    HasPoleMonochromaticProp c ↔ ∀ col : VertexColor,
      ∀ C : (petersenPoleGraph.induce {v : PetersenPoleVert | c v = col}).ConnectedComponent,
        Nat.card C ≤ 2 := by rfl

theorem hasPoleMonochromaticProp_iff_hasComponentCardLe (c : PetersenPoleVert → VertexColor) :
    HasPoleMonochromaticProp c ↔ ∀ col : VertexColor,
      petersenPoleGraph.HasComponentCardLe 2 {v : PetersenPoleVert | c v = col} := by
  simp_rw [hasComponentCardLe_iff]
  exact ⟨fun h col C ↦ ⟨inferInstance, h col C⟩, fun h col C ↦ (h col C).2⟩

theorem hasPoleMonochromaticProp_iff_isVertexColorMonoBounded
    (c : PetersenPoleVert → VertexColor) :
    HasPoleMonochromaticProp c ↔ IsVertexColorMonoBounded petersenPoleGraph 2 c :=
  hasPoleMonochromaticProp_iff_hasComponentCardLe c

/-- Decidable local degree-$\le 1$ formulation of the monochromatic property on
`petersenPoleGraph`: no vertex has two distinct internal neighbours of its own colour. -/
def HasPoleLocalMonoBound (c : PetersenPoleVert → VertexColor) : Prop :=
  ∀ u v w : PetersenPoleVert,
    c u = c v → c u = c w → petersenPoleGraph.Adj u v → petersenPoleGraph.Adj u w → v = w
theorem hasPoleLocalMonoBound_def : HasPoleLocalMonoBound = fun c ↦ ∀ u v w : PetersenPoleVert,
    c u = c v → c u = c w → petersenPoleGraph.Adj u v → petersenPoleGraph.Adj u w → v = w := by
  rfl
theorem hasPoleLocalMonoBound_iff (c : PetersenPoleVert → VertexColor) :
    HasPoleLocalMonoBound c ↔ ∀ u v w : PetersenPoleVert,
      c u = c v → c u = c w → petersenPoleGraph.Adj u v → petersenPoleGraph.Adj u w → v = w := by
  rfl
instance instDecidablePredHasPoleLocalMonoBound : DecidablePred HasPoleLocalMonoBound :=
  fun c ↦ inferInstanceAs (Decidable (∀ u v w : PetersenPoleVert,
    c u = c v → c u = c w → petersenPoleGraph.Adj u v → petersenPoleGraph.Adj u w → v = w))

/-- Equivalence between `HasPoleMonochromaticProp` and `HasPoleLocalMonoBound`. -/
theorem hasPoleMonochromaticProp_iff_local {c : PetersenPoleVert → VertexColor} :
    HasPoleMonochromaticProp c ↔ HasPoleLocalMonoBound c :=
  (hasPoleMonochromaticProp_iff_isVertexColorMonoBounded c).trans isVertexColorMonoBounded_two_iff
instance instDecidablePredHasPoleMonochromaticProp : DecidablePred HasPoleMonochromaticProp :=
  fun _ ↦ decidable_of_iff _ hasPoleMonochromaticProp_iff_local.symm

/-- Predicate stating that vertex `u` of `petersenPoleGraph` has an internal neighbour of the same
colour under `c`. -/
def HasInternalSameNeighbor (c : PetersenPoleVert → VertexColor) (u : PetersenPoleVert) : Prop :=
  ∃ w : PetersenPoleVert, petersenPoleGraph.Adj u w ∧ c w = c u
theorem hasInternalSameNeighbor_def : HasInternalSameNeighbor = fun c u ↦
    ∃ w : PetersenPoleVert, petersenPoleGraph.Adj u w ∧ c w = c u := by rfl
theorem hasInternalSameNeighbor_iff {c : PetersenPoleVert → VertexColor} {u : PetersenPoleVert} :
    HasInternalSameNeighbor c u ↔
      ∃ w : PetersenPoleVert, petersenPoleGraph.Adj u w ∧ c w = c u := by rfl
instance instDecidableHasInternalSameNeighbor (c : PetersenPoleVert → VertexColor)
    (u : PetersenPoleVert) : Decidable (HasInternalSameNeighbor c u) :=
  inferInstanceAs (Decidable (∃ w : PetersenPoleVert, petersenPoleGraph.Adj u w ∧ c w = c u))

section PoleSymmetry
variable (c : PetersenPoleVert → VertexColor)
@[simp] theorem hasPoleMonochromaticProp_swap_comp :
    HasPoleMonochromaticProp (VertexColor.swap ∘ c) ↔ HasPoleMonochromaticProp c := by
  simp only [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff, Function.comp_apply,
    VertexColor.swap_bijective.injective.eq_iff]
theorem hasPoleMonochromaticProp_swap :
    HasPoleMonochromaticProp (fun v ↦ (c v).swap) ↔ HasPoleMonochromaticProp c :=
  hasPoleMonochromaticProp_swap_comp c
theorem hasPoleMonochromaticProp_comp_iso (e : petersenPoleGraph ≃g petersenPoleGraph) :
    HasPoleMonochromaticProp (c ∘ e) ↔ HasPoleMonochromaticProp c := by
  simp only [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff, Function.comp_apply]
  refine ⟨fun h u v w huv huw hadjv hadjw ↦ e.symm.injective (h (e.symm u) (e.symm v) (e.symm w)
    (by simpa using huv) (by simpa using huw)
    (e.symm.map_adj_iff.mpr hadjv) (e.symm.map_adj_iff.mpr hadjw)),
    fun h u v w huv huw hadjv hadjw ↦ e.injective (h (e u) (e v) (e w) huv huw
      (e.map_adj_iff.mpr hadjv) (e.map_adj_iff.mpr hadjw))⟩
@[simp] theorem hasPoleMonochromaticProp_comp_swapLeftIso :
    HasPoleMonochromaticProp (c ∘ swapLeftIso) ↔ HasPoleMonochromaticProp c :=
  hasPoleMonochromaticProp_comp_iso c swapLeftIso
@[simp] theorem hasPoleMonochromaticProp_comp_swapRightIso :
    HasPoleMonochromaticProp (c ∘ swapRightIso) ↔ HasPoleMonochromaticProp c :=
  hasPoleMonochromaticProp_comp_iso c swapRightIso
@[simp] theorem hasPoleMonochromaticProp_comp_swapSidesIso :
    HasPoleMonochromaticProp (c ∘ swapSidesIso) ↔ HasPoleMonochromaticProp c :=
  hasPoleMonochromaticProp_comp_iso c swapSidesIso
@[simp] theorem hasInternalSameNeighbor_swap_comp (u : PetersenPoleVert) :
    HasInternalSameNeighbor (VertexColor.swap ∘ c) u ↔ HasInternalSameNeighbor c u := by
  simp [hasInternalSameNeighbor_iff, VertexColor.swap_bijective.injective.eq_iff]
theorem hasInternalSameNeighbor_comp_iso (e : petersenPoleGraph ≃g petersenPoleGraph)
    (u : PetersenPoleVert) :
    HasInternalSameNeighbor (c ∘ e) u ↔ HasInternalSameNeighbor c (e u) :=
  ⟨fun ⟨w, hadj, heq⟩ ↦ ⟨e w, e.map_adj_iff.mpr hadj, heq⟩,
    fun ⟨w, hadj, heq⟩ ↦ ⟨e.symm w, by rw [← e.map_adj_iff, e.apply_symm_apply]; exact hadj,
      by simpa using heq⟩⟩
end PoleSymmetry

/-! ### 3. Type A: all $1$-balanced and all $2$-balanced Petersen $4$-pole colourings -/

/-- Type A balanced colouring of the Petersen $4$-pole assigning `col` to `l₁, l₂, r₁, r₂` and
`col.swap` to `m₁, m₂, m₃, m₄`. -/
def allBalancedPoleColoring (col : VertexColor) : PetersenPoleVert → VertexColor
  | .l₁ | .l₂ | .r₁ | .r₂ => col
  | .m₁ | .m₂ | .m₃ | .m₄ => col.swap
theorem allBalancedPoleColoring_def (col : VertexColor) : allBalancedPoleColoring col =
    fun | .l₁ | .l₂ | .r₁ | .r₂ => col | .m₁ | .m₂ | .m₃ | .m₄ => col.swap := by rfl

section TypeA
variable (col : VertexColor)
@[simp] theorem allBalancedPoleColoring_l₁ : allBalancedPoleColoring col .l₁ = col := by rfl
@[simp] theorem allBalancedPoleColoring_l₂ : allBalancedPoleColoring col .l₂ = col := by rfl
@[simp] theorem allBalancedPoleColoring_r₁ : allBalancedPoleColoring col .r₁ = col := by rfl
@[simp] theorem allBalancedPoleColoring_r₂ : allBalancedPoleColoring col .r₂ = col := by rfl
@[simp] theorem allBalancedPoleColoring_m₁ : allBalancedPoleColoring col .m₁ = col.swap := by rfl
@[simp] theorem allBalancedPoleColoring_m₂ : allBalancedPoleColoring col .m₂ = col.swap := by rfl
@[simp] theorem allBalancedPoleColoring_m₃ : allBalancedPoleColoring col .m₃ = col.swap := by rfl
@[simp] theorem allBalancedPoleColoring_m₄ : allBalancedPoleColoring col .m₄ = col.swap := by rfl
@[simp] theorem allBalancedPoleColoring_endVertex (d : PetersenDangling) :
    allBalancedPoleColoring col (petersenFourPole.endVertex d) = col := by cases d <;> rfl
@[simp] theorem swap_comp_allBalancedPoleColoring :
    VertexColor.swap ∘ allBalancedPoleColoring col = allBalancedPoleColoring col.swap := by
  ext v; cases v <;> simp
theorem hasPoleMonochromaticProp_allBalancedPoleColoring :
    HasPoleMonochromaticProp (allBalancedPoleColoring col) := by
  rw [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff]
  cases col <;> (intro u; cases u <;> decide)
@[simp] theorem card_filter_allBalancedPoleColoring (c₀ : VertexColor) :
    (Finset.univ.filter fun v ↦ allBalancedPoleColoring col v = c₀).card = 4 := by
  cases col <;> cases c₀ <;> decide
theorem isBalancedVertexColoring_allBalancedPoleColoring :
    IsBalancedVertexColoring (allBalancedPoleColoring col) := by
  simp [isBalancedVertexColoring_iff]
@[simp] theorem not_hasInternalSameNeighbor_allBalancedPoleColoring_l₁ :
    ¬ HasInternalSameNeighbor (allBalancedPoleColoring col) .l₁ := by cases col <;> decide
@[simp] theorem not_hasInternalSameNeighbor_allBalancedPoleColoring_l₂ :
    ¬ HasInternalSameNeighbor (allBalancedPoleColoring col) .l₂ := by cases col <;> decide
@[simp] theorem not_hasInternalSameNeighbor_allBalancedPoleColoring_r₁ :
    ¬ HasInternalSameNeighbor (allBalancedPoleColoring col) .r₁ := by cases col <;> decide
@[simp] theorem not_hasInternalSameNeighbor_allBalancedPoleColoring_r₂ :
    ¬ HasInternalSameNeighbor (allBalancedPoleColoring col) .r₂ := by cases col <;> decide
theorem not_hasInternalSameNeighbor_allBalancedPoleColoring_endVertex (d : PetersenDangling) :
    ¬ HasInternalSameNeighbor (allBalancedPoleColoring col) (petersenFourPole.endVertex d) := by
  cases d <;> simp
end TypeA

/-- The all $1$-balanced colouring of the Petersen $4$-pole. -/
def allOneBalanced : PetersenPoleVert → VertexColor := allBalancedPoleColoring .one
theorem allOneBalanced_def : allOneBalanced = allBalancedPoleColoring .one := by rfl
@[simp] theorem allOneBalanced_apply (v : PetersenPoleVert) :
    allOneBalanced v = allBalancedPoleColoring .one v := by rfl
theorem hasPoleMonochromaticProp_allOneBalanced : HasPoleMonochromaticProp allOneBalanced :=
  hasPoleMonochromaticProp_allBalancedPoleColoring .one
theorem isBalancedVertexColoring_allOneBalanced : IsBalancedVertexColoring allOneBalanced :=
  isBalancedVertexColoring_allBalancedPoleColoring .one

/-- The all $2$-balanced colouring of the Petersen $4$-pole. -/
def allTwoBalanced : PetersenPoleVert → VertexColor := allBalancedPoleColoring .two
theorem allTwoBalanced_def : allTwoBalanced = allBalancedPoleColoring .two := by rfl
@[simp] theorem allTwoBalanced_apply (v : PetersenPoleVert) :
    allTwoBalanced v = allBalancedPoleColoring .two v := by rfl
theorem hasPoleMonochromaticProp_allTwoBalanced : HasPoleMonochromaticProp allTwoBalanced :=
  hasPoleMonochromaticProp_allBalancedPoleColoring .two
theorem isBalancedVertexColoring_allTwoBalanced : IsBalancedVertexColoring allTwoBalanced :=
  isBalancedVertexColoring_allBalancedPoleColoring .two

/-! ### 4. Type B: $(i, j)$-balanced Petersen $4$-pole colourings -/

/-- Side selector (`left` or `right`) indicating which pair of boundary vertices in an
`ijBalancedPoleColoring` has internal same-colour neighbours. -/
inductive PoleSide : Type
  | left | right
  deriving DecidableEq, Repr
instance instInhabitedPoleSide : Inhabited PoleSide := ⟨.left⟩
instance instFintypePoleSide : Fintype PoleSide where
  elems := {.left, .right}
  complete s := by cases s <;> simp
@[simp] theorem card_poleSide : Fintype.card PoleSide = 2 := by rfl

/-- Type B $(i, j)$-balanced colouring of the Petersen $4$-pole with boundary colours
`(l₁, l₂, r₁, r₂) = (i, i.swap, j, j.swap)` and internal same-colour neighbours on `side`. -/
def ijBalancedPoleColoring (side : PoleSide) (i j : VertexColor) :
    PetersenPoleVert → VertexColor
  | .l₁ => i | .l₂ => i.swap | .r₁ => j | .r₂ => j.swap
  | .m₁ => match side with | .left => j.swap | .right => i.swap
  | .m₂ => match side with | .left => j      | .right => i.swap
  | .m₃ => match side with | .left => j.swap | .right => i
  | .m₄ => match side with | .left => j      | .right => i
theorem ijBalancedPoleColoring_def (side : PoleSide) (i j : VertexColor) :
    ijBalancedPoleColoring side i j = fun
      | .l₁ => i | .l₂ => i.swap | .r₁ => j | .r₂ => j.swap
      | .m₁ => match side with | .left => j.swap | .right => i.swap
      | .m₂ => match side with | .left => j      | .right => i.swap
      | .m₃ => match side with | .left => j.swap | .right => i
      | .m₄ => match side with | .left => j      | .right => i := by rfl

section TypeB
variable (side : PoleSide) (i j : VertexColor)
@[simp] theorem ijBalancedPoleColoring_l₁ : ijBalancedPoleColoring side i j .l₁ = i := by rfl
@[simp] theorem ijBalancedPoleColoring_l₂ : ijBalancedPoleColoring side i j .l₂ = i.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_r₁ : ijBalancedPoleColoring side i j .r₁ = j := by rfl
@[simp] theorem ijBalancedPoleColoring_r₂ : ijBalancedPoleColoring side i j .r₂ = j.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_left_m₁ :
    ijBalancedPoleColoring .left i j .m₁ = j.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_left_m₂ :
    ijBalancedPoleColoring .left i j .m₂ = j := by rfl
@[simp] theorem ijBalancedPoleColoring_left_m₃ :
    ijBalancedPoleColoring .left i j .m₃ = j.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_left_m₄ :
    ijBalancedPoleColoring .left i j .m₄ = j := by rfl
@[simp] theorem ijBalancedPoleColoring_right_m₁ :
    ijBalancedPoleColoring .right i j .m₁ = i.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_right_m₂ :
    ijBalancedPoleColoring .right i j .m₂ = i.swap := by rfl
@[simp] theorem ijBalancedPoleColoring_right_m₃ :
    ijBalancedPoleColoring .right i j .m₃ = i := by rfl
@[simp] theorem ijBalancedPoleColoring_right_m₄ :
    ijBalancedPoleColoring .right i j .m₄ = i := by rfl
@[simp] theorem swap_comp_ijBalancedPoleColoring :
    VertexColor.swap ∘ ijBalancedPoleColoring side i j =
      ijBalancedPoleColoring side i.swap j.swap := by ext v; cases side <;> cases v <;> simp
@[simp] theorem ijBalancedPoleColoring_left_comp_swapSidesIso :
    ijBalancedPoleColoring .left i j ∘ swapSidesIso = ijBalancedPoleColoring .right j i := by
  ext v; cases v <;> simp
@[simp] theorem ijBalancedPoleColoring_right_comp_swapSidesIso :
    ijBalancedPoleColoring .right i j ∘ swapSidesIso = ijBalancedPoleColoring .left j i := by
  ext v; cases v <;> simp
theorem hasPoleMonochromaticProp_ijBalancedPoleColoring :
    HasPoleMonochromaticProp (ijBalancedPoleColoring side i j) := by
  rw [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff]
  cases side <;> cases i <;> cases j <;> (intro u; cases u <;> decide)
@[simp] theorem card_filter_ijBalancedPoleColoring (c₀ : VertexColor) :
    (Finset.univ.filter fun v ↦ ijBalancedPoleColoring side i j v = c₀).card = 4 := by
  cases side <;> cases i <;> cases j <;> cases c₀ <;> decide
theorem isBalancedVertexColoring_ijBalancedPoleColoring :
    IsBalancedVertexColoring (ijBalancedPoleColoring side i j) := by
  simp [isBalancedVertexColoring_iff]
@[simp] theorem hasInternalSameNeighbor_ijBalancedPoleColoring_l₁ :
    HasInternalSameNeighbor (ijBalancedPoleColoring side i j) .l₁ ↔ side = .left := by
  cases side <;> cases i <;> cases j <;> decide
@[simp] theorem hasInternalSameNeighbor_ijBalancedPoleColoring_l₂ :
    HasInternalSameNeighbor (ijBalancedPoleColoring side i j) .l₂ ↔ side = .left := by
  cases side <;> cases i <;> cases j <;> decide
@[simp] theorem hasInternalSameNeighbor_ijBalancedPoleColoring_r₁ :
    HasInternalSameNeighbor (ijBalancedPoleColoring side i j) .r₁ ↔ side = .right := by
  cases side <;> cases i <;> cases j <;> decide
@[simp] theorem hasInternalSameNeighbor_ijBalancedPoleColoring_r₂ :
    HasInternalSameNeighbor (ijBalancedPoleColoring side i j) .r₂ ↔ side = .right := by
  cases side <;> cases i <;> cases j <;> decide
end TypeB

/-! ### 5. Type C: unbalanced Petersen $4$-pole colourings -/

/-- Type C unbalanced colouring of the Petersen $4$-pole in which the boundary vertex of `d`
receives `maj.swap`, the other three boundary vertices receive `maj`, and the internal vertices
receive the unique monochromatic-bounded assignment (`5` of `maj`, `3` of `maj.swap`). -/
def unbalancedPoleColoring (d : PetersenDangling) (maj : VertexColor) :
    PetersenPoleVert → VertexColor
  | .l₁ => if d = .l₁ then maj.swap else maj
  | .l₂ => if d = .l₂ then maj.swap else maj
  | .r₁ => if d = .r₁ then maj.swap else maj
  | .r₂ => if d = .r₂ then maj.swap else maj
  | .m₁ => if d = .l₁ ∨ d = .r₁ then maj else maj.swap
  | .m₂ => if d = .l₁ ∨ d = .r₂ then maj else maj.swap
  | .m₃ => if d = .l₂ ∨ d = .r₁ then maj else maj.swap
  | .m₄ => if d = .l₂ ∨ d = .r₂ then maj else maj.swap
theorem unbalancedPoleColoring_def (d : PetersenDangling) (maj : VertexColor) :
    unbalancedPoleColoring d maj = fun
      | .l₁ => if d = .l₁ then maj.swap else maj
      | .l₂ => if d = .l₂ then maj.swap else maj
      | .r₁ => if d = .r₁ then maj.swap else maj
      | .r₂ => if d = .r₂ then maj.swap else maj
      | .m₁ => if d = .l₁ ∨ d = .r₁ then maj else maj.swap
      | .m₂ => if d = .l₁ ∨ d = .r₂ then maj else maj.swap
      | .m₃ => if d = .l₂ ∨ d = .r₁ then maj else maj.swap
      | .m₄ => if d = .l₂ ∨ d = .r₂ then maj else maj.swap := by rfl

section TypeC
variable (d : PetersenDangling) (maj : VertexColor)
@[simp] theorem unbalancedPoleColoring_apply_l₁ :
    unbalancedPoleColoring d maj .l₁ = if d = .l₁ then maj.swap else maj := by rfl
@[simp] theorem unbalancedPoleColoring_apply_l₂ :
    unbalancedPoleColoring d maj .l₂ = if d = .l₂ then maj.swap else maj := by rfl
@[simp] theorem unbalancedPoleColoring_apply_r₁ :
    unbalancedPoleColoring d maj .r₁ = if d = .r₁ then maj.swap else maj := by rfl
@[simp] theorem unbalancedPoleColoring_apply_r₂ :
    unbalancedPoleColoring d maj .r₂ = if d = .r₂ then maj.swap else maj := by rfl
@[simp] theorem unbalancedPoleColoring_apply_m₁ :
    unbalancedPoleColoring d maj .m₁ = if d = .l₁ ∨ d = .r₁ then maj else maj.swap := by rfl
@[simp] theorem unbalancedPoleColoring_apply_m₂ :
    unbalancedPoleColoring d maj .m₂ = if d = .l₁ ∨ d = .r₂ then maj else maj.swap := by rfl
@[simp] theorem unbalancedPoleColoring_apply_m₃ :
    unbalancedPoleColoring d maj .m₃ = if d = .l₂ ∨ d = .r₁ then maj else maj.swap := by rfl
@[simp] theorem unbalancedPoleColoring_apply_m₄ :
    unbalancedPoleColoring d maj .m₄ = if d = .l₂ ∨ d = .r₂ then maj else maj.swap := by rfl
@[simp] theorem unbalancedPoleColoring_endVertex_self :
    unbalancedPoleColoring d maj (petersenFourPole.endVertex d) = maj.swap := by cases d <;> rfl
@[simp] theorem swap_comp_unbalancedPoleColoring :
    VertexColor.swap ∘ unbalancedPoleColoring d maj = unbalancedPoleColoring d maj.swap := by
  ext v; cases d <;> cases v <;> simp
theorem hasPoleMonochromaticProp_unbalancedPoleColoring :
    HasPoleMonochromaticProp (unbalancedPoleColoring d maj) := by
  rw [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff]
  cases d <;> cases maj <;> (intro u; cases u <;> decide)
@[simp] theorem card_filter_unbalancedPoleColoring (c₀ : VertexColor) :
    (Finset.univ.filter fun v ↦ unbalancedPoleColoring d maj v = c₀).card =
      if maj = c₀ then 5 else 3 := by cases d <;> cases maj <;> cases c₀ <;> decide
theorem card_filter_maj_unbalancedPoleColoring :
    (Finset.univ.filter fun v ↦ unbalancedPoleColoring d maj v = maj).card = 5 := by simp
theorem card_filter_swap_unbalancedPoleColoring :
    (Finset.univ.filter fun v ↦ unbalancedPoleColoring d maj v = maj.swap).card = 3 := by simp
theorem isUnbalancedVertexColoring_unbalancedPoleColoring :
    IsUnbalancedVertexColoring (unbalancedPoleColoring d maj) := by
  rw [isUnbalancedVertexColoring_iff, isBalancedVertexColoring_iff]; cases maj <;> simp
@[simp] theorem hasInternalSameNeighbor_unbalancedPoleColoring_l₁ :
    HasInternalSameNeighbor (unbalancedPoleColoring d maj) .l₁ ↔ d = .r₁ ∨ d = .r₂ := by
  cases d <;> cases maj <;> decide
@[simp] theorem hasInternalSameNeighbor_unbalancedPoleColoring_l₂ :
    HasInternalSameNeighbor (unbalancedPoleColoring d maj) .l₂ ↔ d = .r₁ ∨ d = .r₂ := by
  cases d <;> cases maj <;> decide
@[simp] theorem hasInternalSameNeighbor_unbalancedPoleColoring_r₁ :
    HasInternalSameNeighbor (unbalancedPoleColoring d maj) .r₁ ↔ d = .l₁ ∨ d = .l₂ := by
  cases d <;> cases maj <;> decide
@[simp] theorem hasInternalSameNeighbor_unbalancedPoleColoring_r₂ :
    HasInternalSameNeighbor (unbalancedPoleColoring d maj) .r₂ ↔ d = .l₁ ∨ d = .l₂ := by
  cases d <;> cases maj <;> decide
end TypeC

theorem unbalancedPoleColoring_endVertex_of_ne {d d' : PetersenDangling} (hne : d' ≠ d)
    (maj : VertexColor) : unbalancedPoleColoring d maj (petersenFourPole.endVertex d') = maj := by
  cases d <;> cases d' <;> first | exact absurd rfl hne | rfl

/-- Upper-left minority unbalanced colouring (${}^{c'} c$-unbalanced, minority at `l₁`). -/
def upperLeftUnbalanced (maj : VertexColor) : PetersenPoleVert → VertexColor :=
  unbalancedPoleColoring .l₁ maj
theorem upperLeftUnbalanced_def (maj : VertexColor) :
    upperLeftUnbalanced maj = unbalancedPoleColoring .l₁ maj := by rfl
@[simp] theorem upperLeftUnbalanced_apply (maj : VertexColor) (v : PetersenPoleVert) :
    upperLeftUnbalanced maj v = unbalancedPoleColoring .l₁ maj v := by rfl

/-- Lower-left minority unbalanced colouring (${}_{c'} c$-unbalanced, minority at `l₂`). -/
def lowerLeftUnbalanced (maj : VertexColor) : PetersenPoleVert → VertexColor :=
  unbalancedPoleColoring .l₂ maj
theorem lowerLeftUnbalanced_def (maj : VertexColor) :
    lowerLeftUnbalanced maj = unbalancedPoleColoring .l₂ maj := by rfl
@[simp] theorem lowerLeftUnbalanced_apply (maj : VertexColor) (v : PetersenPoleVert) :
    lowerLeftUnbalanced maj v = unbalancedPoleColoring .l₂ maj v := by rfl

/-- Upper-right minority unbalanced colouring ($c^{c'}$-unbalanced, minority at `r₁`). -/
def upperRightUnbalanced (maj : VertexColor) : PetersenPoleVert → VertexColor :=
  unbalancedPoleColoring .r₁ maj
theorem upperRightUnbalanced_def (maj : VertexColor) :
    upperRightUnbalanced maj = unbalancedPoleColoring .r₁ maj := by rfl
@[simp] theorem upperRightUnbalanced_apply (maj : VertexColor) (v : PetersenPoleVert) :
    upperRightUnbalanced maj v = unbalancedPoleColoring .r₁ maj v := by rfl

/-- Lower-right minority unbalanced colouring ($c_{c'}$-unbalanced, minority at `r₂`). -/
def lowerRightUnbalanced (maj : VertexColor) : PetersenPoleVert → VertexColor :=
  unbalancedPoleColoring .r₂ maj
theorem lowerRightUnbalanced_def (maj : VertexColor) :
    lowerRightUnbalanced maj = unbalancedPoleColoring .r₂ maj := by rfl
@[simp] theorem lowerRightUnbalanced_apply (maj : VertexColor) (v : PetersenPoleVert) :
    lowerRightUnbalanced maj v = unbalancedPoleColoring .r₂ maj v := by rfl

/-! ### 6. Complete $18$-colouring classification and boundary-recolouring lemmas -/

private lemma center_eq_swap_of_localMono {c : PetersenPoleVert → VertexColor}
    (hc : HasPoleLocalMonoBound c) (u v w : PetersenPoleVert)
    (huv : petersenPoleGraph.Adj u v := by decide)
    (huw : petersenPoleGraph.Adj u w := by decide) (hvw : v ≠ w := by decide)
    {col : VertexColor} (hv : c v = col) (hw : c w = col) : c u = col.swap :=
  (VertexColor.eq_or_eq_swap (c u) col).resolve_left fun hu ↦
    hvw (hc u v w (hu.trans hv.symm) (hu.trans hw.symm) huv huw)

private lemma neighbor_eq_swap_of_localMono {c : PetersenPoleVert → VertexColor}
    (hc : HasPoleLocalMonoBound c) (u v w : PetersenPoleVert)
    (huv : petersenPoleGraph.Adj u v := by decide)
    (huw : petersenPoleGraph.Adj u w := by decide) (hvw : v ≠ w := by decide)
    {col : VertexColor} (hu : c u = col) (hv : c v = col) : c w = col.swap :=
  (VertexColor.eq_or_eq_swap (c w) col).resolve_left fun hw ↦
    hvw (hc u v w (hu.trans hv.symm) (hu.trans hw.symm) huv huw)

/-- **Complete classification of monochromatic-bounded colourings of the Petersen $4$-pole**:
`c` satisfies `HasPoleMonochromaticProp` iff `c` is one of the $2$ Type A colourings
(`allBalancedPoleColoring`), $8$ Type B colourings (`ijBalancedPoleColoring`), or $8$ Type C
colourings (`unbalancedPoleColoring`). -/
theorem hasPoleMonochromaticProp_iff (c : PetersenPoleVert → VertexColor) :
    HasPoleMonochromaticProp c ↔
      (∃ col, c = allBalancedPoleColoring col) ∨
      (∃ side i j, c = ijBalancedPoleColoring side i j) ∨
      (∃ d maj, c = unbalancedPoleColoring d maj) := by
  refine ⟨fun hmono ↦ ?_, ?_⟩
  · have hc : HasPoleLocalMonoBound c := hasPoleMonochromaticProp_iff_local.mp hmono
    set col := c .l₁; have hl₁ : c .l₁ = col := rfl
    rcases VertexColor.eq_or_eq_swap (c .l₂) col with hl₂ | hl₂ <;>
      rcases VertexColor.eq_or_eq_swap (c .r₁) col with hr₁ | hr₁ <;>
      rcases VertexColor.eq_or_eq_swap (c .r₂) col with hr₂ | hr₂
    · have := center_eq_swap_of_localMono hc .m₁ .l₁ .r₁ (hv := hl₁) (hw := hr₁)
      have := center_eq_swap_of_localMono hc .m₂ .l₁ .r₂ (hv := hl₁) (hw := hr₂)
      have := center_eq_swap_of_localMono hc .m₃ .l₂ .r₁ (hv := hl₂) (hw := hr₁)
      have := center_eq_swap_of_localMono hc .m₄ .l₂ .r₂ (hv := hl₂) (hw := hr₂)
      exact Or.inl ⟨col, by ext v; cases v <;> simp_all⟩
    · have hm₁ := center_eq_swap_of_localMono hc .m₁ .l₁ .r₁ (hv := hl₁) (hw := hr₁)
      have hm₃ := center_eq_swap_of_localMono hc .m₃ .l₂ .r₁ (hv := hl₂) (hw := hr₁)
      have := center_eq_swap_of_localMono hc .m₂ .r₂ .m₃ (hv := hr₂) (hw := hm₃)
      have := center_eq_swap_of_localMono hc .m₄ .r₂ .m₁ (hv := hr₂) (hw := hm₁)
      exact Or.inr (Or.inr ⟨.r₂, col, by ext v; cases v <;> simp_all⟩)
    · have hm₂ := center_eq_swap_of_localMono hc .m₂ .l₁ .r₂ (hv := hl₁) (hw := hr₂)
      have hm₄ := center_eq_swap_of_localMono hc .m₄ .l₂ .r₂ (hv := hl₂) (hw := hr₂)
      have := center_eq_swap_of_localMono hc .m₁ .r₁ .m₄ (hv := hr₁) (hw := hm₄)
      have := center_eq_swap_of_localMono hc .m₃ .r₁ .m₂ (hv := hr₁) (hw := hm₂)
      exact Or.inr (Or.inr ⟨.r₁, col, by ext v; cases v <;> simp_all⟩)
    · exfalso; rcases VertexColor.eq_or_eq_swap (c .m₁) col with hm₁ | hm₁
      · have hm₂ := neighbor_eq_swap_of_localMono hc .l₁ .m₁ .m₂ (hu := hl₁) (hv := hm₁)
        have hm₄ := neighbor_eq_swap_of_localMono hc .m₁ .l₁ .m₄ (hu := hm₁) (hv := hl₁)
        have hbad := center_eq_swap_of_localMono hc .r₂ .m₂ .m₄ (hv := hm₂) (hw := hm₄)
        exact col.self_ne_swap (by simpa [hr₂] using hbad.symm)
      · have hm₃ := neighbor_eq_swap_of_localMono hc .r₁ .m₁ .m₃ (hu := hr₁) (hv := hm₁)
        have hm₄ := neighbor_eq_swap_of_localMono hc .m₁ .r₁ .m₄ (hu := hm₁) (hv := hr₁)
        simp only [VertexColor.swap_swap] at hm₃ hm₄
        exact col.self_ne_swap
          (hl₂.symm.trans (center_eq_swap_of_localMono hc .l₂ .m₃ .m₄ (hv := hm₃) (hw := hm₄)))
    · have hm₁ := center_eq_swap_of_localMono hc .m₁ .l₁ .r₁ (hv := hl₁) (hw := hr₁)
      have hm₂ := center_eq_swap_of_localMono hc .m₂ .l₁ .r₂ (hv := hl₁) (hw := hr₂)
      have := center_eq_swap_of_localMono hc .m₃ .l₂ .m₂ (hv := hl₂) (hw := hm₂)
      have := center_eq_swap_of_localMono hc .m₄ .l₂ .m₁ (hv := hl₂) (hw := hm₁)
      exact Or.inr (Or.inr ⟨.l₂, col, by ext v; cases v <;> simp_all⟩)
    · have := center_eq_swap_of_localMono hc .m₁ .l₁ .r₁ (hv := hl₁) (hw := hr₁)
      have := center_eq_swap_of_localMono hc .m₄ .l₂ .r₂ (hv := hl₂) (hw := hr₂)
      rcases VertexColor.eq_or_eq_swap (c .m₂) col with hm₂ | hm₂
      · have := neighbor_eq_swap_of_localMono hc .m₂ .l₁ .m₃ (hu := hm₂) (hv := hl₁)
        exact Or.inr (Or.inl ⟨.left, col, col, by ext v; cases v <;> simp_all⟩)
      · have := neighbor_eq_swap_of_localMono hc .m₂ .r₂ .m₃ (hu := hm₂) (hv := hr₂)
        exact Or.inr (Or.inl ⟨.right, col, col, by ext v; cases v <;> simp_all⟩)
    · have := center_eq_swap_of_localMono hc .m₂ .l₁ .r₂ (hv := hl₁) (hw := hr₂)
      have := center_eq_swap_of_localMono hc .m₃ .l₂ .r₁ (hv := hl₂) (hw := hr₁)
      rcases VertexColor.eq_or_eq_swap (c .m₁) col with hm₁ | hm₁
      · have := neighbor_eq_swap_of_localMono hc .m₁ .l₁ .m₄ (hu := hm₁) (hv := hl₁)
        exact Or.inr (Or.inl ⟨.left, col, col.swap, by ext v; cases v <;> simp_all⟩)
      · have := neighbor_eq_swap_of_localMono hc .m₁ .r₁ .m₄ (hu := hm₁) (hv := hr₁)
        exact Or.inr (Or.inl ⟨.right, col, col.swap, by ext v; cases v <;> simp_all⟩)
    · have hm₃ := center_eq_swap_of_localMono hc .m₃ .l₂ .r₁ (hv := hl₂) (hw := hr₁)
      have hm₄ := center_eq_swap_of_localMono hc .m₄ .l₂ .r₂ (hv := hl₂) (hw := hr₂)
      have := center_eq_swap_of_localMono hc .m₁ .l₁ .m₄ (hv := by simpa using hl₁) (hw := hm₄)
      have := center_eq_swap_of_localMono hc .m₂ .l₁ .m₃ (hv := by simpa using hl₁) (hw := hm₃)
      exact Or.inr (Or.inr ⟨.l₁, col.swap, by ext v; cases v <;> simp_all⟩)
  · rintro (⟨col, rfl⟩ | ⟨side, i, j, rfl⟩ | ⟨d, maj, rfl⟩)
    exacts [hasPoleMonochromaticProp_allBalancedPoleColoring col,
      hasPoleMonochromaticProp_ijBalancedPoleColoring side i j,
      hasPoleMonochromaticProp_unbalancedPoleColoring d maj]

section BoundaryFlips
variable (col : VertexColor)
@[simp] theorem update_r₂_unbalancedPoleColoring_l₁ :
    Function.update (unbalancedPoleColoring .l₁ col) .r₂ col.swap =
      ijBalancedPoleColoring .right col.swap col := by ext v; cases v <;> simp
@[simp] theorem update_r₂_unbalancedPoleColoring_l₂ :
    Function.update (unbalancedPoleColoring .l₂ col) .r₂ col.swap =
      ijBalancedPoleColoring .right col col := by ext v; cases v <;> simp
@[simp] theorem update_r₁_ijBalancedPoleColoring_right_self :
    Function.update (ijBalancedPoleColoring .right col col) .r₁ col.swap =
      unbalancedPoleColoring .l₁ col.swap := by ext v; cases v <;> simp
@[simp] theorem update_r₁_ijBalancedPoleColoring_right_swap :
    Function.update (ijBalancedPoleColoring .right col.swap col) .r₁ col.swap =
      unbalancedPoleColoring .l₂ col.swap := by ext v; cases v <;> simp
@[simp] theorem update_r₂_ijBalancedPoleColoring_right_swap_right :
    Function.update (ijBalancedPoleColoring .right col col.swap) .r₂ col.swap =
      unbalancedPoleColoring .l₁ col.swap := by ext v; cases v <;> simp
@[simp] theorem update_r₂_ijBalancedPoleColoring_right_swap_both :
    Function.update (ijBalancedPoleColoring .right col.swap col.swap) .r₂ col.swap =
      unbalancedPoleColoring .l₂ col.swap := by ext v; cases v <;> simp
end BoundaryFlips

section RecolorLemmas
variable {c : PetersenPoleVert → VertexColor} {col : VertexColor}

/-- In Case I, if `HasPoleMonochromaticProp c`, `c .r₁ = col`, `c .r₂ = col`, and
`HasInternalSameNeighbor c .r₂`, then `c` is `unbalancedPoleColoring .l₁ col` or `.l₂ col`. -/
theorem eq_unbalanced_l₁_or_l₂_of_r₁_r₂ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col)
    (hr₂ : c .r₂ = col) (hin : HasInternalSameNeighbor c .r₂) :
    c = unbalancedPoleColoring .l₁ col ∨ c = unbalancedPoleColoring .l₂ col := by
  rcases (hasPoleMonochromaticProp_iff c).mp hc with
    ⟨c₀, rfl⟩ | ⟨side, i, j, rfl⟩ | ⟨d, maj, rfl⟩
  · simp at hin
  · exfalso; simp only [ijBalancedPoleColoring_r₁, ijBalancedPoleColoring_r₂] at hr₁ hr₂
    exact j.self_ne_swap (hr₁.trans hr₂.symm)
  · simp only [hasInternalSameNeighbor_unbalancedPoleColoring_r₂] at hin
    rcases hin with rfl | rfl <;>
      simp only [unbalancedPoleColoring_apply_r₁, reduceCtorEq, ↓reduceIte] at hr₁
    exacts [Or.inl (by rw [hr₁]), Or.inr (by rw [hr₁])]

/-- **Case I single-terminal boundary flip**: flipping only `.r₂` to `col.swap` turns `c` into
`ijBalancedPoleColoring .right col.swap col` or `.right col col`, preserves
`HasPoleMonochromaticProp`, keeps `HasInternalSameNeighbor` false on `.l₁, .l₂`, and shifts colour
counts from `(5, 3)` to balanced `(4, 4)`. -/
theorem caseI_recolor_r₂ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col)
    (hr₂ : c .r₂ = col) (hin : HasInternalSameNeighbor c .r₂) :
    (Function.update c .r₂ col.swap = ijBalancedPoleColoring .right col.swap col ∨
      Function.update c .r₂ col.swap = ijBalancedPoleColoring .right col col) ∧
    HasPoleMonochromaticProp (Function.update c .r₂ col.swap) ∧
    IsBalancedVertexColoring (Function.update c .r₂ col.swap) ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₂ col.swap) .l₁ ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₂ col.swap) .l₂ ∧
    (Finset.univ.filter fun v ↦ c v = col).card = 5 ∧
    (Finset.univ.filter fun v ↦ c v = col.swap).card = 3 := by
  rcases eq_unbalanced_l₁_or_l₂_of_r₁_r₂ hc hr₁ hr₂ hin with rfl | rfl <;>
    simp [hasPoleMonochromaticProp_ijBalancedPoleColoring,
      isBalancedVertexColoring_ijBalancedPoleColoring]

/-- In Case III, if `HasPoleMonochromaticProp c`, `c .r₁ = col`, `c .r₂ = col.swap`, and
`HasInternalSameNeighbor c .r₁`, then `c` is `ijBalancedPoleColoring .right col col` or
`.right col.swap col`. -/
theorem eq_ijBalanced_right_of_r₁_ne_r₂ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col)
    (hr₂ : c .r₂ = col.swap) (hin : HasInternalSameNeighbor c .r₁) :
    c = ijBalancedPoleColoring .right col col ∨
      c = ijBalancedPoleColoring .right col.swap col := by
  rcases (hasPoleMonochromaticProp_iff c).mp hc with
    ⟨c₀, rfl⟩ | ⟨side, i, j, rfl⟩ | ⟨d, maj, rfl⟩
  · simp at hin
  · obtain rfl : side = .right := by simpa using hin
    obtain rfl : j = col := hr₁
    rcases VertexColor.eq_or_eq_swap i j with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
  · exfalso; simp only [hasInternalSameNeighbor_unbalancedPoleColoring_r₁] at hin
    rcases hin with rfl | rfl <;>
      simp only [unbalancedPoleColoring_apply_r₁, unbalancedPoleColoring_apply_r₂,
        reduceCtorEq, ↓reduceIte] at hr₁ hr₂ <;>
      exact col.self_ne_swap (hr₁.symm.trans hr₂)

/-- **Case III single-terminal boundary flip at `.r₁`**: flipping only `.r₁` to `col.swap` turns
`c` into `unbalancedPoleColoring .l₁ col.swap` or `.l₂ col.swap`, preserves
`HasPoleMonochromaticProp`, keeps `HasInternalSameNeighbor` false on `.l₁, .l₂`, and shifts colour
counts from balanced `(4, 4)` to `(3` of `col`, `5` of `col.swap)`. -/
theorem caseIII_recolor_r₁ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col)
    (hr₂ : c .r₂ = col.swap) (hin : HasInternalSameNeighbor c .r₁) :
    (Function.update c .r₁ col.swap = unbalancedPoleColoring .l₁ col.swap ∨
      Function.update c .r₁ col.swap = unbalancedPoleColoring .l₂ col.swap) ∧
    HasPoleMonochromaticProp (Function.update c .r₁ col.swap) ∧
    IsBalancedVertexColoring c ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₁ col.swap) .l₁ ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₁ col.swap) .l₂ ∧
    (Finset.univ.filter fun v ↦ Function.update c .r₁ col.swap v = col).card = 3 ∧
    (Finset.univ.filter fun v ↦ Function.update c .r₁ col.swap v = col.swap).card = 5 := by
  rcases eq_ijBalanced_right_of_r₁_ne_r₂ hc hr₁ hr₂ hin with rfl | rfl <;>
    simp [hasPoleMonochromaticProp_unbalancedPoleColoring,
      isBalancedVertexColoring_ijBalancedPoleColoring]

/-- Symmetric Case III classification at `.r₂`: when `c .r₁ = col.swap`, `c .r₂ = col`, and
`HasInternalSameNeighbor c .r₂`, `c` is `ijBalancedPoleColoring .right col col.swap` or
`.right col.swap col.swap`. -/
theorem eq_ijBalanced_right_of_r₂_ne_r₁ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col.swap)
    (hr₂ : c .r₂ = col) (hin : HasInternalSameNeighbor c .r₂) :
    c = ijBalancedPoleColoring .right col col.swap ∨
      c = ijBalancedPoleColoring .right col.swap col.swap := by
  have hcomp := (hasPoleMonochromaticProp_comp_swapRightIso c).mpr hc
  have hin' := (hasInternalSameNeighbor_comp_iso c swapRightIso .r₁).mpr (by simpa using hin)
  rcases eq_ijBalanced_right_of_r₁_ne_r₂ hcomp (by simpa using hr₂) (by simpa using hr₁) hin' with
    h | h
  · left; ext v; have := congrFun h (swapRightIso v); cases v <;> simpa using this
  · right; ext v; have := congrFun h (swapRightIso v); cases v <;> simpa using this

/-- **Case III single-terminal boundary flip at `.r₂`**: symmetric counterpart to
`caseIII_recolor_r₁` when `c .r₁ = col.swap`, `c .r₂ = col`, and
`HasInternalSameNeighbor c .r₂`. -/
theorem caseIII_recolor_r₂ (hc : HasPoleMonochromaticProp c) (hr₁ : c .r₁ = col.swap)
    (hr₂ : c .r₂ = col) (hin : HasInternalSameNeighbor c .r₂) :
    (Function.update c .r₂ col.swap = unbalancedPoleColoring .l₁ col.swap ∨
      Function.update c .r₂ col.swap = unbalancedPoleColoring .l₂ col.swap) ∧
    HasPoleMonochromaticProp (Function.update c .r₂ col.swap) ∧
    IsBalancedVertexColoring c ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₂ col.swap) .l₁ ∧
    ¬ HasInternalSameNeighbor (Function.update c .r₂ col.swap) .l₂ ∧
    (Finset.univ.filter fun v ↦ Function.update c .r₂ col.swap v = col).card = 3 ∧
    (Finset.univ.filter fun v ↦ Function.update c .r₂ col.swap v = col.swap).card = 5 := by
  rcases eq_ijBalanced_right_of_r₂_ne_r₁ hc hr₁ hr₂ hin with rfl | rfl <;>
    simp [hasPoleMonochromaticProp_unbalancedPoleColoring,
      isBalancedVertexColoring_ijBalancedPoleColoring]
end RecolorLemmas

end Papers.arxiv_2102_07667
