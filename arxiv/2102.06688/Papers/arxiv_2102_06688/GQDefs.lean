module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangleParameters
public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Generalized Quadrangle Chambers and Opposition Graph

This module defines chambers (incident point-line flags) of a block-incidence structure
`blocks : L → Finset P`, their opposition graph `gqOppGraph`, point stars `gqPointStar`,
line stars `gqLineStar`, isomorphism and duality graph isomorphisms, cardinalities,
maximality of point and line stars as independent sets, and basic incidence helpers for
finite generalized quadrangles `GQ(s, t)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

open BlockIncidence

section ChambersAndGraph

variable {P L : Type*}

/-- A chamber (incident point-line flag) of a block-incidence structure `blocks : L → Finset P`. -/
@[ext]
structure GQChamber (blocks : L → Finset P) where
  /-- The point of the chamber. -/
  point : P
  /-- The line of the chamber. -/
  line : L
  /-- Incidence between the point and line of the chamber. -/
  mem : point ∈ blocks line

/-- Equivalence between `GQChamber blocks` and the sigma type of lines paired with their
incident points. -/
def GQChamber.toSigmaEquiv (blocks : L → Finset P) :
    GQChamber blocks ≃ Σ l : L, {p : P // p ∈ blocks l} where
  toFun c := ⟨c.line, ⟨c.point, c.mem⟩⟩
  invFun x := ⟨x.2.1, x.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `GQChamber.toSigmaEquiv`. -/
theorem GQChamber.toSigmaEquiv_def (blocks : L → Finset P) (c : GQChamber blocks) :
    GQChamber.toSigmaEquiv blocks c = ⟨c.line, ⟨c.point, c.mem⟩⟩ := by rfl

/-- Forward application of `GQChamber.toSigmaEquiv`. -/
@[simp] theorem GQChamber.toSigmaEquiv_apply (blocks : L → Finset P) (c : GQChamber blocks) :
    GQChamber.toSigmaEquiv blocks c = ⟨c.line, ⟨c.point, c.mem⟩⟩ := by rfl

/-- Inverse application of `GQChamber.toSigmaEquiv`. -/
@[simp] theorem GQChamber.toSigmaEquiv_symm_apply (blocks : L → Finset P)
    (x : Σ l : L, {p : P // p ∈ blocks l}) :
    (GQChamber.toSigmaEquiv blocks).symm x = ⟨x.2.1, x.1, x.2.2⟩ := by rfl

instance instDecidableEqGQChamber [DecidableEq P] [DecidableEq L] (blocks : L → Finset P) :
    DecidableEq (GQChamber blocks) := fun c₁ c₂ ↦
  decidable_of_iff (c₁.point = c₂.point ∧ c₁.line = c₂.line) (GQChamber.ext_iff).symm

instance instFintypeGQChamber [Fintype L] (blocks : L → Finset P) :
    Fintype (GQChamber blocks) :=
  Fintype.ofEquiv _ (GQChamber.toSigmaEquiv blocks).symm

/-- The opposition graph on chambers of `blocks : L → Finset P`: two chambers are adjacent iff
their lines are disjoint and their points are not collinear. -/
def gqOppGraph (blocks : L → Finset P) : SimpleGraph (GQChamber blocks) where
  Adj c₁ c₂ := Disjoint (blocks c₁.line) (blocks c₂.line) ∧ ¬ Collinear blocks c₁.point c₂.point
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩⟩
  loopless := ⟨fun c h ↦ h.2 ⟨c.line, c.mem, c.mem⟩⟩

/-- Definitional unfolding of the adjacency relation of `gqOppGraph`. -/
theorem gqOppGraph_def (blocks : L → Finset P) :
    (gqOppGraph blocks).Adj = fun c₁ c₂ ↦
      Disjoint (blocks c₁.line) (blocks c₂.line) ∧ ¬ Collinear blocks c₁.point c₂.point := by rfl

/-- Adjacency characterization for `gqOppGraph`. -/
@[simp] theorem gqOppGraph_adj (blocks : L → Finset P) (c₁ c₂ : GQChamber blocks) :
    (gqOppGraph blocks).Adj c₁ c₂ ↔
      Disjoint (blocks c₁.line) (blocks c₂.line) ∧ ¬ Collinear blocks c₁.point c₂.point := by rfl

/-- Non-adjacency characterization for `gqOppGraph`. -/
theorem not_gqOppGraph_adj_iff (blocks : L → Finset P) (c₁ c₂ : GQChamber blocks) :
    ¬ (gqOppGraph blocks).Adj c₁ c₂ ↔
      (∃ q, q ∈ blocks c₁.line ∧ q ∈ blocks c₂.line) ∨ Collinear blocks c₁.point c₂.point := by
  rw [gqOppGraph_adj, not_and_or, Finset.not_disjoint_iff, not_not]

/-- The point star `C(p)` of chambers whose line passes through `p`. -/
def gqPointStar (blocks : L → Finset P) (p : P) : Set (GQChamber blocks) :=
  {c | p ∈ blocks c.line}

/-- The line star `C(l)` of chambers whose point lies on `l`. -/
def gqLineStar (blocks : L → Finset P) (l : L) : Set (GQChamber blocks) :=
  {c | c.point ∈ blocks l}

/-- Definitional unfolding of `gqPointStar`. -/
theorem gqPointStar_def (blocks : L → Finset P) (p : P) :
    gqPointStar blocks p = {c | p ∈ blocks c.line} := by rfl

/-- Definitional unfolding of `gqLineStar`. -/
theorem gqLineStar_def (blocks : L → Finset P) (l : L) :
    gqLineStar blocks l = {c | c.point ∈ blocks l} := by rfl

/-- Membership characterization for `gqPointStar`. -/
@[simp] theorem mem_gqPointStar (blocks : L → Finset P) (p : P) (c : GQChamber blocks) :
    c ∈ gqPointStar blocks p ↔ p ∈ blocks c.line := by rfl

/-- Membership characterization for `gqLineStar`. -/
@[simp] theorem mem_gqLineStar (blocks : L → Finset P) (l : L) (c : GQChamber blocks) :
    c ∈ gqLineStar blocks l ↔ c.point ∈ blocks l := by rfl

/-- Every point star `gqPointStar blocks p` is an independent set in `gqOppGraph blocks`. -/
theorem isIndepSet_gqPointStar (blocks : L → Finset P) (p : P) :
    (gqOppGraph blocks).IsIndepSet (gqPointStar blocks p) := by
  intro c₁ hc₁ c₂ hc₂ _ hadj
  exact Finset.disjoint_left.mp hadj.1 hc₁ hc₂

/-- Every line star `gqLineStar blocks l` is an independent set in `gqOppGraph blocks`. -/
theorem isIndepSet_gqLineStar (blocks : L → Finset P) (l : L) :
    (gqOppGraph blocks).IsIndepSet (gqLineStar blocks l) := by
  intro c₁ hc₁ c₂ hc₂ _ hadj
  exact hadj.2 ⟨l, hc₁, hc₂⟩

/-- Two point stars are disjoint iff their defining points are not collinear. -/
theorem disjoint_gqPointStar_iff (blocks : L → Finset P) {p₁ p₂ : P} :
    Disjoint (gqPointStar blocks p₁) (gqPointStar blocks p₂) ↔ ¬ Collinear blocks p₁ p₂ := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨l, h₁, h₂⟩
    exact h ⟨p₁, l, h₁⟩ ⟨h₁, h₂⟩
  · intro h c ⟨h₁, h₂⟩
    exact h ⟨c.line, h₁, h₂⟩

/-- Two line stars are disjoint iff their defining lines are disjoint. -/
theorem disjoint_gqLineStar_iff (blocks : L → Finset P) {l₁ l₂ : L} :
    Disjoint (gqLineStar blocks l₁) (gqLineStar blocks l₂) ↔
      Disjoint (blocks l₁) (blocks l₂) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem, Finset.disjoint_left]
  constructor
  · intro h p hp₁ hp₂
    exact h ⟨p, l₁, hp₁⟩ ⟨hp₁, hp₂⟩
  · intro h c ⟨h₁, h₂⟩
    exact h h₁ h₂

end ChambersAndGraph

section IsomorphismAndDuality

/-- Transport of chambers and the opposition graph along an incidence isomorphism. -/
def gqOppGraphIsoOfIso {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) :
    gqOppGraph blocks₁ ≃g gqOppGraph blocks₂ where
  toFun c := ⟨e.pointEquiv c.point, Iso.blockEquiv e c.line,
    (Iso.mem_blocks_iff e c.point c.line).mpr c.mem⟩
  invFun d := ⟨e.pointEquiv.symm d.point, (Iso.blockEquiv e).symm d.line, by
    rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact d.mem⟩
  left_inv c := by
    ext <;> simp
  right_inv d := by
    ext <;> simp
  map_rel_iff' {c₁ c₂} := by
    simp only [gqOppGraph_adj, Finset.disjoint_left, collinear_iff]
    constructor
    · rintro ⟨hdisj, hncol⟩
      refine ⟨fun p hp₁ hp₂ ↦ hdisj ((Iso.mem_blocks_iff e p c₁.line).mpr hp₁)
        ((Iso.mem_blocks_iff e p c₂.line).mpr hp₂), ?_⟩
      rintro ⟨l, hl₁, hl₂⟩
      exact hncol ⟨Iso.blockEquiv e l, (Iso.mem_blocks_iff e _ _).mpr hl₁,
        (Iso.mem_blocks_iff e _ _).mpr hl₂⟩
    · rintro ⟨hdisj, hncol⟩
      refine ⟨fun q hq₁ hq₂ ↦ hdisj ((Iso.mem_blocks_symm_iff e q c₁.line).mpr hq₁)
        ((Iso.mem_blocks_symm_iff e q c₂.line).mpr hq₂), ?_⟩
      rintro ⟨l, hl₁, hl₂⟩
      refine hncol ⟨(Iso.blockEquiv e).symm l, ?_, ?_⟩
      · rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]; exact hl₁
      · rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]; exact hl₂

/-- Definitional unfolding of `gqOppGraphIsoOfIso` on point and line fields. -/
theorem gqOppGraphIsoOfIso_def {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (c : GQChamber blocks₁) :
    (gqOppGraphIsoOfIso e c).point = e.pointEquiv c.point ∧
      (gqOppGraphIsoOfIso e c).line = Iso.blockEquiv e c.line := by exact ⟨rfl, rfl⟩

/-- Point projection of `gqOppGraphIsoOfIso`. -/
@[simp] theorem gqOppGraphIsoOfIso_point {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (c : GQChamber blocks₁) :
    (gqOppGraphIsoOfIso e c).point = e.pointEquiv c.point := by rfl

/-- Line projection of `gqOppGraphIsoOfIso`. -/
@[simp] theorem gqOppGraphIsoOfIso_line {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (c : GQChamber blocks₁) :
    (gqOppGraphIsoOfIso e c).line = Iso.blockEquiv e c.line := by rfl

/-- Point projection of the inverse of `gqOppGraphIsoOfIso`. -/
@[simp] theorem gqOppGraphIsoOfIso_symm_point {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (d : GQChamber blocks₂) :
    ((gqOppGraphIsoOfIso e).symm d).point = e.pointEquiv.symm d.point := by rfl

/-- Line projection of the inverse of `gqOppGraphIsoOfIso`. -/
@[simp] theorem gqOppGraphIsoOfIso_symm_line {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (d : GQChamber blocks₂) :
    ((gqOppGraphIsoOfIso e).symm d).line = (Iso.blockEquiv e).symm d.line := by rfl

/-- `gqOppGraphIsoOfIso` maps point stars to point stars. -/
theorem gqOppGraphIsoOfIso_image_gqPointStar {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (p : P₁) :
    gqOppGraphIsoOfIso e '' gqPointStar blocks₁ p = gqPointStar blocks₂ (e.pointEquiv p) := by
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (Iso.mem_blocks_iff e p c.line).mpr hc
  · intro hd
    refine ⟨(gqOppGraphIsoOfIso e).symm d, ?_, (gqOppGraphIsoOfIso e).apply_symm_apply d⟩
    rw [mem_gqPointStar, gqOppGraphIsoOfIso_symm_line, ← Iso.mem_blocks_iff e,
      Equiv.apply_symm_apply]
    exact hd

/-- `gqOppGraphIsoOfIso` maps line stars to line stars. -/
theorem gqOppGraphIsoOfIso_image_gqLineStar {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (l : L₁) :
    gqOppGraphIsoOfIso e '' gqLineStar blocks₁ l =
      gqLineStar blocks₂ (Iso.blockEquiv e l) := by
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (Iso.mem_blocks_iff e c.point l).mpr hc
  · intro hd
    refine ⟨(gqOppGraphIsoOfIso e).symm d, ?_, (gqOppGraphIsoOfIso e).apply_symm_apply d⟩
    rw [mem_gqLineStar, gqOppGraphIsoOfIso_symm_point, ← Iso.mem_blocks_iff e,
      Equiv.apply_symm_apply]
    exact hd

/-- Duality graph isomorphism between the opposition graph of `blocks` and that of its dual
block system `pointPencil blocks`, given by swapping points and lines in each chamber. -/
noncomputable def gqOppGraphDualIso {P L : Type*} [Fintype L] (blocks : L → Finset P) :
    gqOppGraph blocks ≃g gqOppGraph (pointPencil blocks) where
  toFun c := ⟨c.line, c.point, (mem_pointPencil blocks).mpr c.mem⟩
  invFun d := ⟨d.line, d.point, (mem_pointPencil blocks).mp d.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {c₁ c₂} := by
    simp only [gqOppGraph_adj, Finset.disjoint_left, collinear_iff, mem_pointPencil]
    push Not
    tauto

/-- Definitional unfolding of `gqOppGraphDualIso` on point and line fields. -/
theorem gqOppGraphDualIso_def {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (c : GQChamber blocks) :
    (gqOppGraphDualIso blocks c).point = c.line ∧
      (gqOppGraphDualIso blocks c).line = c.point := by exact ⟨rfl, rfl⟩

/-- Point projection of `gqOppGraphDualIso`. -/
@[simp] theorem gqOppGraphDualIso_point {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (c : GQChamber blocks) : (gqOppGraphDualIso blocks c).point = c.line := by rfl

/-- Line projection of `gqOppGraphDualIso`. -/
@[simp] theorem gqOppGraphDualIso_line {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (c : GQChamber blocks) : (gqOppGraphDualIso blocks c).line = c.point := by rfl

/-- Point projection of the inverse of `gqOppGraphDualIso`. -/
@[simp] theorem gqOppGraphDualIso_symm_point {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (d : GQChamber (pointPencil blocks)) :
    ((gqOppGraphDualIso blocks).symm d).point = d.line := by rfl

/-- Line projection of the inverse of `gqOppGraphDualIso`. -/
@[simp] theorem gqOppGraphDualIso_symm_line {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (d : GQChamber (pointPencil blocks)) :
    ((gqOppGraphDualIso blocks).symm d).line = d.point := by rfl

/-- Point-line duality maps point stars of `blocks` to line stars of `pointPencil blocks`. -/
theorem gqOppGraphDualIso_image_gqPointStar {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (p : P) :
    gqOppGraphDualIso blocks '' gqPointStar blocks p = gqLineStar (pointPencil blocks) p := by
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (mem_pointPencil blocks).mpr hc
  · intro hd
    exact ⟨(gqOppGraphDualIso blocks).symm d, (mem_pointPencil blocks).mp hd, rfl⟩

/-- Point-line duality maps line stars of `blocks` to point stars of `pointPencil blocks`. -/
theorem gqOppGraphDualIso_image_gqLineStar {P L : Type*} [Fintype L] (blocks : L → Finset P)
    (l : L) :
    gqOppGraphDualIso blocks '' gqLineStar blocks l = gqPointStar (pointPencil blocks) l := by
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (mem_pointPencil blocks).mpr hc
  · intro hd
    exact ⟨(gqOppGraphDualIso blocks).symm d, (mem_pointPencil blocks).mp hd, rfl⟩

end IsomorphismAndDuality

section GQIncidenceAndCounting

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

/-- Two distinct lines in a generalized quadrangle share at most one point. -/
theorem eq_or_eq_of_mem_inter [IsGeneralizedQuadrangle blocks s t] {p₁ p₂ : P} {l₁ l₂ : L}
    (h₁₁ : p₁ ∈ blocks l₁) (h₂₁ : p₂ ∈ blocks l₁)
    (h₁₂ : p₁ ∈ blocks l₂) (h₂₂ : p₂ ∈ blocks l₂) : p₁ = p₂ ∨ l₁ = l₂ := by
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · exact Or.inr (IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t) hp h₁₁ h₂₁ h₁₂ h₂₂)

/-- A generalized quadrangle contains no triangles: any three pairwise collinear points lie on a
common line. -/
theorem no_triangle [IsGeneralizedQuadrangle blocks s t] {p₁ p₂ p₃ : P}
    (h₁₂ : Collinear blocks p₁ p₂) (h₂₃ : Collinear blocks p₂ p₃)
    (h₁₃ : Collinear blocks p₁ p₃) :
    ∃ l : L, p₁ ∈ blocks l ∧ p₂ ∈ blocks l ∧ p₃ ∈ blocks l := by
  by_cases hp : p₁ = p₂
  · subst hp
    obtain ⟨l, hl₁, hl₃⟩ := h₁₃
    exact ⟨l, hl₁, hl₁, hl₃⟩
  · obtain ⟨l, hl₁, hl₂⟩ := h₁₂
    have hl₃ : p₃ ∈ blocks l :=
      IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear (s := s) (t := t)
        hp hl₁ hl₂ h₁₃.symm h₂₃.symm
    exact ⟨l, hl₁, hl₂, hl₃⟩

/-- For any non-incident point `p` and line `l`, there is a unique point on `l` collinear with
`p`. -/
theorem exists_unique_collinear_on_line [hQ : IsGeneralizedQuadrangle blocks s t]
    {p : P} {l : L} (hp : p ∉ blocks l) :
    ∃! q : P, q ∈ blocks l ∧ Collinear blocks p q :=
  hQ.existsUnique_collinear_on_line p l hp

/-- For any non-incident point `p` and line `l`, there is a unique line through `p` meeting
`l`. -/
theorem exists_unique_line_meeting_line [IsGeneralizedQuadrangle blocks s t]
    {p : P} {l : L} (hp : p ∉ blocks l) :
    ∃! h : L, p ∈ blocks h ∧ ¬ Disjoint (blocks h) (blocks l) := by
  obtain ⟨q, ⟨hql, hcol⟩, hq_uniq⟩ :=
    exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t) hp
  obtain ⟨h, hph, hqh⟩ := hcol
  refine ⟨h, ⟨hph, Finset.not_disjoint_iff.mpr ⟨q, hqh, hql⟩⟩, ?_⟩
  rintro h' ⟨hph', hnd⟩
  obtain ⟨q', hq'h', hq'l⟩ := Finset.not_disjoint_iff.mp hnd
  have hq'_eq : q' = q := hq_uniq q' ⟨hq'l, h', hph', hq'h'⟩
  subst hq'_eq
  have hpq : p ≠ q' := fun heq ↦ hp (heq ▸ hql)
  exact IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t) hpq hph' hq'h' hph hqh

/-- For `p ∉ blocks l` with `0 < t`, there exists a line through `p` disjoint from `l`. -/
theorem exists_line_through_disjoint_of_not_mem [hQ : IsGeneralizedQuadrangle blocks s t]
    (ht : 0 < t) {p : P} {l : L} (hp : p ∉ blocks l) :
    ∃ h : L, p ∈ blocks h ∧ Disjoint (blocks h) (blocks l) := by
  obtain ⟨h₀, ⟨_, _⟩, hh₀_uniq⟩ :=
    exists_unique_line_meeting_line (blocks := blocks) (s := s) (t := t) hp
  have hcard : 1 < (pointPencil blocks p).card := by
    rw [hQ.card_pointPencil p]
    omega
  obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hpick : ∃ h ∈ pointPencil blocks p, h ≠ h₀ := by
    by_cases h1 : h₁ = h₀
    · exact ⟨h₂, hh₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨h₁, hh₁, h1⟩
  obtain ⟨h, hh, hne₀⟩ := hpick
  refine ⟨h, (mem_pointPencil blocks).mp hh, ?_⟩
  by_contra hnd
  exact hne₀ (hh₀_uniq h ⟨(mem_pointPencil blocks).mp hh, hnd⟩)

/-- For `p ∉ blocks l` with `0 < s`, there exists a point on `l` not collinear with `p`. -/
theorem exists_point_on_line_not_collinear [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 0 < s) {p : P} {l : L} (hp : p ∉ blocks l) :
    ∃ q ∈ blocks l, ¬ Collinear blocks p q := by
  obtain ⟨q₀, ⟨_, _⟩, hq₀_uniq⟩ :=
    exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t) hp
  have hcard : 1 < (blocks l).card := by
    rw [hQ.card_lines l]
    omega
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hpick : ∃ q ∈ blocks l, q ≠ q₀ := by
    by_cases h1 : q₁ = q₀
    · exact ⟨q₂, hq₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨q₁, hq₁, h1⟩
  obtain ⟨q, hql, hne₀⟩ := hpick
  exact ⟨q, hql, fun hcol ↦ hne₀ (hq₀_uniq q ⟨hql, hcol⟩)⟩

/-- Every point star is a maximal independent set in `gqOppGraph blocks` when `0 < s` and
`0 < t`. -/
theorem maximal_isIndepSet_gqPointStar [IsGeneralizedQuadrangle blocks s t]
    (hs : 0 < s) (ht : 0 < t) (p : P) :
    Maximal (gqOppGraph blocks).IsIndepSet (gqPointStar blocks p) := by
  refine ⟨isIndepSet_gqPointStar blocks p, ?_⟩
  intro S hS hsub c hcS
  by_contra hpc
  rw [mem_gqPointStar] at hpc
  obtain ⟨l', hpl', hdisj⟩ :=
    exists_line_through_disjoint_of_not_mem (blocks := blocks) (s := s) (t := t) ht hpc
  have hcnot : c.point ∉ blocks l' := Finset.disjoint_right.mp hdisj c.mem
  obtain ⟨q, hql', hncol⟩ :=
    exists_point_on_line_not_collinear (blocks := blocks) (s := s) (t := t) hs hcnot
  let c' : GQChamber blocks := ⟨q, l', hql'⟩
  have hc'S : c' ∈ S := hsub hpl'
  have hadj : (gqOppGraph blocks).Adj c c' := ⟨hdisj.symm, hncol⟩
  have hne : c ≠ c' := fun heq ↦ (gqOppGraph blocks).loopless.irrefl c (heq ▸ hadj)
  exact hS hcS hc'S hne hadj

/-- Every line star is a maximal independent set in `gqOppGraph blocks` when `0 < s` and
`0 < t`. -/
theorem maximal_isIndepSet_gqLineStar [IsGeneralizedQuadrangle blocks s t]
    (hs : 0 < s) (ht : 0 < t) (l : L) :
    Maximal (gqOppGraph blocks).IsIndepSet (gqLineStar blocks l) := by
  let _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  let _ : Fintype P := Fintype.ofFinite P
  let _ : IsGeneralizedQuadrangle (pointPencil blocks) t s := PaperLib.IsGeneralizedQuadrangle.dual
  have hdual := maximal_isIndepSet_gqPointStar (blocks := pointPencil blocks) (s := t) (t := s)
    ht hs l
  refine ⟨isIndepSet_gqLineStar blocks l, ?_⟩
  intro S hS hsub c hcS
  let e := gqOppGraphDualIso blocks
  have hS' : (gqOppGraph (pointPencil blocks)).IsIndepSet (e '' S) := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne hadj
    exact hS hc₁ hc₂ (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hsub' : gqPointStar (pointPencil blocks) l ⊆ e '' S := by
    rw [← gqOppGraphDualIso_image_gqLineStar blocks l]
    exact Set.image_mono hsub
  have hec : e c ∈ gqPointStar (pointPencil blocks) l := hdual.2 hS' hsub' ⟨c, hcS, rfl⟩
  rw [← gqOppGraphDualIso_image_gqLineStar blocks l] at hec
  obtain ⟨c', hc', hcc'⟩ := hec
  exact (e.injective hcc') ▸ hc'

/-- Total number of chambers of a finite generalized quadrangle `GQ(s, t)`. -/
theorem natCard_gqChamber [hQ : IsGeneralizedQuadrangle blocks s t] :
    Nat.card (GQChamber blocks) = (s + 1) * (t + 1) * (s * t + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (GQChamber.toSigmaEquiv blocks),
    Fintype.card_sigma]
  simp only [Fintype.card_coe, hQ.card_lines, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    IsGeneralizedQuadrangle.card_lines_eq (blocks := blocks) (s := s) (t := t)]
  ring

/-- Cardinality of a point star `gqPointStar blocks p` in `GQ(s, t)`. -/
theorem natCard_gqPointStar [hQ : IsGeneralizedQuadrangle blocks s t] (p : P) :
    Nat.card (gqPointStar blocks p) = (s + 1) * (t + 1) := by
  let e : gqPointStar blocks p ≃
      Σ l : {l : L // l ∈ pointPencil blocks p}, {q : P // q ∈ blocks l.1} :=
    { toFun := fun c ↦ ⟨⟨c.1.line, (mem_pointPencil blocks).mpr c.2⟩, ⟨c.1.point, c.1.mem⟩⟩
      invFun := fun x ↦ ⟨⟨x.2.1, x.1.1, x.2.2⟩, (mem_pointPencil blocks).mp x.1.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe, hQ.card_lines, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hQ.card_pointPencil]
  ring

/-- `Set.ncard` of a point star `gqPointStar blocks p` in `GQ(s, t)`. -/
theorem ncard_gqPointStar [IsGeneralizedQuadrangle blocks s t] (p : P) :
    (gqPointStar blocks p).ncard = (s + 1) * (t + 1) := by
  rw [← Nat.card_coe_set_eq, natCard_gqPointStar (blocks := blocks) (s := s) (t := t) p]

/-- Cardinality of a line star `gqLineStar blocks l` in `GQ(s, t)`. -/
theorem natCard_gqLineStar [hQ : IsGeneralizedQuadrangle blocks s t] (l : L) :
    Nat.card (gqLineStar blocks l) = (s + 1) * (t + 1) := by
  let e : gqLineStar blocks l ≃
      Σ q : {q : P // q ∈ blocks l}, {h : L // h ∈ pointPencil blocks q.1} :=
    { toFun := fun c ↦ ⟨⟨c.1.point, c.2⟩, ⟨c.1.line, (mem_pointPencil blocks).mpr c.1.mem⟩⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2.1, (mem_pointPencil blocks).mp x.2.2⟩, x.1.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe, hQ.card_pointPencil, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hQ.card_lines]

/-- `Set.ncard` of a line star `gqLineStar blocks l` in `GQ(s, t)`. -/
theorem ncard_gqLineStar [IsGeneralizedQuadrangle blocks s t] (l : L) :
    (gqLineStar blocks l).ncard = (s + 1) * (t + 1) := by
  rw [← Nat.card_coe_set_eq, natCard_gqLineStar (blocks := blocks) (s := s) (t := t) l]

/-- Every point star meets every line star in a generalized quadrangle. -/
theorem gqPointStar_inter_gqLineStar_nonempty [IsGeneralizedQuadrangle blocks s t]
    (p : P) (l : L) : (gqPointStar blocks p ∩ gqLineStar blocks l).Nonempty := by
  by_cases hp : p ∈ blocks l
  · exact ⟨⟨p, l, hp⟩, hp, hp⟩
  · obtain ⟨q, ⟨hql, h, hph, hqh⟩, _⟩ :=
      exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t) hp
    exact ⟨⟨q, h, hqh⟩, hph, hql⟩

end GQIncidenceAndCounting

end Papers.arxiv_2102_06688
