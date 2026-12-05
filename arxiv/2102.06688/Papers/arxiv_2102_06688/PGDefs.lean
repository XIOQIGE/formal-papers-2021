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

public import PaperLib.LinearAlgebra.Projectivization.FlagKneser
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Projective 3-Space Chambers, Opposition Graph, Duality, and Incidence Counting

This module defines chambers (complete flags `point ≤ line ≤ plane`) of the projective 3-space
`PG(3, F)` associated to a 4-dimensional vector space `V` over a field `F`, their opposition
graph `pgOppGraph`, point stars `pgPointStar`, plane stars `pgPlaneStar`, projective duality
graph isomorphism `pgOppGraphDualIso`, maximality of point and plane stars as independent sets,
subspace and chamber counting formulas over finite fields, and the classical classification of
pairwise-intersecting families of lines in `PG(3, F)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

section ChambersAndGraph

/-- A chamber (complete point-line-plane flag) in the projective 3-space `PG(V)`: nested
subspaces `point ≤ line ≤ plane` of `F`-dimensions `1`, `2`, and `3`. -/
@[ext]
structure PGChamber (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  /-- The 1-dimensional subspace (projective point) of the chamber. -/
  point : Submodule F V
  /-- The 2-dimensional subspace (projective line) of the chamber. -/
  line : Submodule F V
  /-- The 3-dimensional subspace (projective plane) of the chamber. -/
  plane : Submodule F V
  /-- The point subspace has dimension 1. -/
  finrank_point : Module.finrank F point = 1
  /-- The line subspace has dimension 2. -/
  finrank_line : Module.finrank F line = 2
  /-- The plane subspace has dimension 3. -/
  finrank_plane : Module.finrank F plane = 3
  /-- Incidence `point ≤ line`. -/
  point_le_line : point ≤ line
  /-- Incidence `line ≤ plane`. -/
  line_le_plane : line ≤ plane

/-- The point of a chamber lies in its plane. -/
theorem PGChamber.point_le_plane {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (c : PGChamber F V) : c.point ≤ c.plane :=
  c.point_le_line.trans c.line_le_plane

instance instFinitePGChamber {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [FiniteDimensional F V] : Finite (PGChamber F V) := by
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  refine Finite.of_injective
    (fun c : PGChamber F V ↦ (c.point, c.line, c.plane)) ?_
  intro c₁ c₂ h
  simp only [Prod.mk.injEq] at h
  exact PGChamber.ext h.1 h.2.1 h.2.2

/-- The opposition graph on chambers of `PG(V)`: two chambers are adjacent iff each point lies
outside the other plane and their lines are disjoint. -/
def pgOppGraph (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    SimpleGraph (PGChamber F V) where
  Adj c₁ c₂ := ¬ c₁.point ≤ c₂.plane ∧ Disjoint c₁.line c₂.line ∧ ¬ c₂.point ≤ c₁.plane
  symm := ⟨fun _ _ h ↦ ⟨h.2.2, h.2.1.symm, h.1⟩⟩
  loopless := ⟨fun c h ↦ h.1 c.point_le_plane⟩

/-- Definitional unfolding of the adjacency relation of `pgOppGraph`. -/
theorem pgOppGraph_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    (pgOppGraph F V).Adj = fun c₁ c₂ ↦
      ¬ c₁.point ≤ c₂.plane ∧ Disjoint c₁.line c₂.line ∧ ¬ c₂.point ≤ c₁.plane := by rfl

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Adjacency characterization for `pgOppGraph`. -/
@[simp] theorem pgOppGraph_adj (c₁ c₂ : PGChamber F V) :
    (pgOppGraph F V).Adj c₁ c₂ ↔
      ¬ c₁.point ≤ c₂.plane ∧ Disjoint c₁.line c₂.line ∧ ¬ c₂.point ≤ c₁.plane := by rfl

/-- Non-adjacency characterization for `pgOppGraph`. -/
theorem not_pgOppGraph_adj_iff (c₁ c₂ : PGChamber F V) :
    ¬ (pgOppGraph F V).Adj c₁ c₂ ↔
      c₁.point ≤ c₂.plane ∨ ¬ Disjoint c₁.line c₂.line ∨ c₂.point ≤ c₁.plane := by
  rw [pgOppGraph_adj]
  tauto

/-- The point star `C(P)` of chambers whose line passes through the point `P`. -/
def pgPointStar (P : Submodule F V) : Set (PGChamber F V) :=
  {c | P ≤ c.line}

/-- The plane star `C(π)` of chambers whose line lies in the plane `π`. -/
def pgPlaneStar (π : Submodule F V) : Set (PGChamber F V) :=
  {c | c.line ≤ π}

/-- Definitional unfolding of `pgPointStar`. -/
theorem pgPointStar_def (P : Submodule F V) :
    pgPointStar P = {c : PGChamber F V | P ≤ c.line} := by rfl

/-- Definitional unfolding of `pgPlaneStar`. -/
theorem pgPlaneStar_def (π : Submodule F V) :
    pgPlaneStar π = {c : PGChamber F V | c.line ≤ π} := by rfl

/-- Membership characterization for `pgPointStar`. -/
@[simp] theorem mem_pgPointStar (P : Submodule F V) (c : PGChamber F V) :
    c ∈ pgPointStar P ↔ P ≤ c.line := by rfl

/-- Membership characterization for `pgPlaneStar`. -/
@[simp] theorem mem_pgPlaneStar (π : Submodule F V) (c : PGChamber F V) :
    c ∈ pgPlaneStar π ↔ c.line ≤ π := by rfl

/-- Every point star `pgPointStar P` (for a 1-dimensional subspace `P`) is an independent set
in `pgOppGraph F V`. -/
theorem isIndepSet_pgPointStar {P : Submodule F V} (hP : Module.finrank F P = 1) :
    (pgOppGraph F V).IsIndepSet (pgPointStar P) := by
  intro c₁ hc₁ c₂ hc₂ _ hadj
  have hle : P ≤ c₁.line ⊓ c₂.line := le_inf hc₁ hc₂
  rw [hadj.2.1.eq_bot, le_bot_iff] at hle
  rw [hle, finrank_bot] at hP
  omega

/-- Every plane star `pgPlaneStar π` (for a 3-dimensional subspace `π`) is an independent set
in `pgOppGraph F V`. -/
theorem isIndepSet_pgPlaneStar {π : Submodule F V} (hπ : Module.finrank F π = 3) :
    (pgOppGraph F V).IsIndepSet (pgPlaneStar π) := by
  intro c₁ hc₁ c₂ hc₂ _ hadj
  have _ : FiniteDimensional F c₁.line :=
    Module.finite_of_finrank_pos (by rw [c₁.finrank_line]; omega)
  have _ : FiniteDimensional F c₂.line :=
    Module.finite_of_finrank_pos (by rw [c₂.finrank_line]; omega)
  have _ : FiniteDimensional F π := Module.finite_of_finrank_pos (by rw [hπ]; omega)
  have hsup_le : c₁.line ⊔ c₂.line ≤ π := sup_le hc₁ hc₂
  have hfin_sup : Module.finrank F (c₁.line ⊔ c₂.line : Submodule F V) ≤ 3 :=
    (Submodule.finrank_mono hsup_le).trans hπ.le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq c₁.line c₂.line
  rw [c₁.finrank_line, c₂.finrank_line, hadj.2.1.eq_bot, finrank_bot] at hgrass
  omega

end ChambersAndGraph

section ProjectiveDuality

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Dual chamber in `PG(Module.Dual F V)` obtained by taking dual annihilators in reverse order
when `Module.finrank F V = 4`. -/
def PGChamber.dual (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    PGChamber F (Module.Dual F V) :=
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  { point := c.plane.dualAnnihilator
    line := c.line.dualAnnihilator
    plane := c.point.dualAnnihilator
    finrank_point := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq c.plane
      have hc := c.finrank_plane; omega
    finrank_line := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq c.line
      have hc := c.finrank_line; omega
    finrank_plane := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq c.point
      have hc := c.finrank_point; omega
    point_le_line := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr c.line_le_plane
    line_le_plane := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr c.point_le_line }

/-- Definitional unfolding of `PGChamber.dual` on point, line, and plane fields. -/
theorem PGChamber.dual_def (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    (c.dual hV).point = c.plane.dualAnnihilator ∧
      (c.dual hV).line = c.line.dualAnnihilator ∧
      (c.dual hV).plane = c.point.dualAnnihilator := by exact ⟨rfl, rfl, rfl⟩

/-- Point field of `PGChamber.dual`. -/
@[simp] theorem PGChamber.dual_point (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    (c.dual hV).point = c.plane.dualAnnihilator := by rfl

/-- Line field of `PGChamber.dual`. -/
@[simp] theorem PGChamber.dual_line (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    (c.dual hV).line = c.line.dualAnnihilator := by rfl

/-- Plane field of `PGChamber.dual`. -/
@[simp] theorem PGChamber.dual_plane (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    (c.dual hV).plane = c.point.dualAnnihilator := by rfl

/-- Primal chamber in `PG(V)` recovered from a dual chamber via dual coannihilators when
`Module.finrank F V = 4`. -/
def PGChamber.codual (hV : Module.finrank F V = 4) (d : PGChamber F (Module.Dual F V)) :
    PGChamber F V :=
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  { point := d.plane.dualCoannihilator
    line := d.line.dualCoannihilator
    plane := d.point.dualCoannihilator
    finrank_point := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.plane
      have hd := d.finrank_plane; omega
    finrank_line := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.line
      have hd := d.finrank_line; omega
    finrank_plane := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.point
      have hd := d.finrank_point; omega
    point_le_line := by
      rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        Subspace.dualCoannihilator_dualAnnihilator_eq,
        Subspace.dualCoannihilator_dualAnnihilator_eq]
      exact d.line_le_plane
    line_le_plane := by
      rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        Subspace.dualCoannihilator_dualAnnihilator_eq,
        Subspace.dualCoannihilator_dualAnnihilator_eq]
      exact d.point_le_line }

/-- Definitional unfolding of `PGChamber.codual` on point, line, and plane fields. -/
theorem PGChamber.codual_def (hV : Module.finrank F V = 4) (d : PGChamber F (Module.Dual F V)) :
    (d.codual hV).point = d.plane.dualCoannihilator ∧
      (d.codual hV).line = d.line.dualCoannihilator ∧
      (d.codual hV).plane = d.point.dualCoannihilator := by exact ⟨rfl, rfl, rfl⟩

/-- Point field of `PGChamber.codual`. -/
@[simp] theorem PGChamber.codual_point (hV : Module.finrank F V = 4)
    (d : PGChamber F (Module.Dual F V)) :
    (d.codual hV).point = d.plane.dualCoannihilator := by rfl

/-- Line field of `PGChamber.codual`. -/
@[simp] theorem PGChamber.codual_line (hV : Module.finrank F V = 4)
    (d : PGChamber F (Module.Dual F V)) :
    (d.codual hV).line = d.line.dualCoannihilator := by rfl

/-- Plane field of `PGChamber.codual`. -/
@[simp] theorem PGChamber.codual_plane (hV : Module.finrank F V = 4)
    (d : PGChamber F (Module.Dual F V)) :
    (d.codual hV).plane = d.point.dualCoannihilator := by rfl

/-- `PGChamber.codual` is a left inverse to `PGChamber.dual`. -/
@[simp] theorem PGChamber.codual_dual (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    (c.dual hV).codual hV = c := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  ext1 <;> exact Subspace.dualAnnihilator_dualCoannihilator_eq

/-- `PGChamber.codual` is a right inverse to `PGChamber.dual`. -/
@[simp] theorem PGChamber.dual_codual (hV : Module.finrank F V = 4)
    (d : PGChamber F (Module.Dual F V)) : (d.codual hV).dual hV = d := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  ext1 <;> exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-- Projective duality graph isomorphism between `pgOppGraph F V` and
`pgOppGraph F (Module.Dual F V)` when `Module.finrank F V = 4`. -/
def pgOppGraphDualIso (hV : Module.finrank F V = 4) :
    pgOppGraph F V ≃g pgOppGraph F (Module.Dual F V) where
  toFun := PGChamber.dual hV
  invFun := PGChamber.codual hV
  left_inv := PGChamber.codual_dual hV
  right_inv := PGChamber.dual_codual hV
  map_rel_iff' {c₁ c₂} := by
    let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
    change (pgOppGraph F (Module.Dual F V)).Adj (c₁.dual hV) (c₂.dual hV) ↔
      (pgOppGraph F V).Adj c₁ c₂
    have hsum : Module.finrank F c₁.line + Module.finrank F c₂.line = Module.finrank F V := by
      rw [c₁.finrank_line, c₂.finrank_line, hV]
    simp only [pgOppGraph_adj, PGChamber.dual_point, PGChamber.dual_line, PGChamber.dual_plane,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Submodule.disjoint_dualAnnihilator_iff_disjoint_of_finrank_add_eq hsum]
    tauto

/-- Definitional unfolding of `pgOppGraphDualIso`. -/
theorem pgOppGraphDualIso_def (hV : Module.finrank F V = 4) :
    (pgOppGraphDualIso hV : PGChamber F V → PGChamber F (Module.Dual F V)) =
      PGChamber.dual hV := by rfl

/-- Forward application of `pgOppGraphDualIso`. -/
@[simp] theorem pgOppGraphDualIso_apply (hV : Module.finrank F V = 4) (c : PGChamber F V) :
    pgOppGraphDualIso hV c = c.dual hV := by rfl

/-- Inverse application of `pgOppGraphDualIso`. -/
@[simp] theorem pgOppGraphDualIso_symm_apply (hV : Module.finrank F V = 4)
    (d : PGChamber F (Module.Dual F V)) :
    (pgOppGraphDualIso hV).symm d = d.codual hV := by rfl

/-- Projective duality maps the point star `pgPointStar P` to the plane star
`pgPlaneStar P.dualAnnihilator`. -/
theorem pgOppGraphDualIso_image_pgPointStar (hV : Module.finrank F V = 4) (P : Submodule F V) :
    pgOppGraphDualIso hV '' pgPointStar P = pgPlaneStar P.dualAnnihilator := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_pgPlaneStar, pgOppGraphDualIso_apply, PGChamber.dual_line,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff]
    exact hc
  · intro hd
    refine ⟨d.codual hV, ?_, PGChamber.dual_codual hV d⟩
    rw [mem_pgPointStar, PGChamber.codual_line, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact hd

/-- Projective duality maps the plane star `pgPlaneStar π` to the point star
`pgPointStar π.dualAnnihilator`. -/
theorem pgOppGraphDualIso_image_pgPlaneStar (hV : Module.finrank F V = 4) (π : Submodule F V) :
    pgOppGraphDualIso hV '' pgPlaneStar π = pgPointStar π.dualAnnihilator := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_pgPointStar, pgOppGraphDualIso_apply, PGChamber.dual_line,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff]
    exact hc
  · intro hd
    refine ⟨d.codual hV, ?_, PGChamber.dual_codual hV d⟩
    rw [mem_pgPlaneStar, PGChamber.codual_line, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact hd

/-- Every point star `pgPointStar P` is a maximal independent set in `pgOppGraph F V` when
`Module.finrank F V = 4`. -/
theorem maximal_isIndepSet_pgPointStar (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    Maximal (pgOppGraph F V).IsIndepSet (pgPointStar P) := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  refine ⟨isIndepSet_pgPointStar hP, ?_⟩
  intro S hS hsub c hcS
  by_contra hPc
  rw [mem_pgPointStar] at hPc
  obtain ⟨l', hPl', hl', hdisj⟩ := Submodule.exists_finrank_le_and_disjoint
    (A := c.line) (r := 2) hP hPc (by omega) (by rw [c.finrank_line, hV])
  have hnot_le_plane : ¬ l' ≤ c.plane := by
    intro hle
    have hsup : c.line ⊔ l' ≤ c.plane := sup_le c.line_le_plane hle
    have hfin_sup : Module.finrank F (c.line ⊔ l' : Submodule F V) ≤ 3 :=
      (Submodule.finrank_mono hsup).trans c.finrank_plane.le
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq c.line l'
    rw [c.finrank_line, hl', hdisj.eq_bot, finrank_bot] at hgrass
    omega
  obtain ⟨v, hvl', hvnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le_plane
  have hv0 : v ≠ 0 := fun h0 ↦ hvnot (h0 ▸ c.plane.zero_mem)
  let P' : Submodule F V := F ∙ v
  have hP'_fin : Module.finrank F P' = 1 := finrank_span_singleton hv0
  have hP'_le : P' ≤ l' := (Submodule.span_singleton_le_iff_mem v l').mpr hvl'
  have hP'_not : ¬ P' ≤ c.plane := fun hle ↦ hvnot (hle (Submodule.mem_span_singleton_self v))
  have hcpt_not : ¬ c.point ≤ l' := by
    intro hle
    have hinf : c.point ≤ c.line ⊓ l' := le_inf c.point_le_line hle
    rw [hdisj.eq_bot, le_bot_iff] at hinf
    have := c.finrank_point
    rw [hinf, finrank_bot] at this
    omega
  obtain ⟨π', hl'π', hπ'_fin, hdisj_pt⟩ := Submodule.exists_le_and_disjoint_of_not_le
    c.finrank_point hcpt_not (by rw [hl', hV]; omega)
  have hπ'_3 : Module.finrank F π' = 3 := by rw [hπ'_fin, hl']
  have hcpt_not_π' : ¬ c.point ≤ π' := by
    intro hle
    have hbot : c.point = ⊥ := le_bot_iff.mp (hdisj_pt (le_refl c.point) hle)
    have := c.finrank_point
    rw [hbot, finrank_bot] at this
    omega
  let c' : PGChamber F V := ⟨P', l', π', hP'_fin, hl', hπ'_3, hP'_le, hl'π'⟩
  have hc'S : c' ∈ S := hsub hPl'
  have hadj : (pgOppGraph F V).Adj c c' := ⟨hcpt_not_π', hdisj, hP'_not⟩
  have hne : c ≠ c' := fun heq ↦ (pgOppGraph F V).loopless.irrefl c (heq ▸ hadj)
  exact hS hcS hc'S hne hadj

/-- Every plane star `pgPlaneStar π` is a maximal independent set in `pgOppGraph F V` when
`Module.finrank F V = 4`. -/
theorem maximal_isIndepSet_pgPlaneStar (hV : Module.finrank F V = 4)
    {π : Submodule F V} (hπ : Module.finrank F π = 3) :
    Maximal (pgOppGraph F V).IsIndepSet (pgPlaneStar π) := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hV' : Module.finrank F (Module.Dual F V) = 4 := by
    rw [Subspace.dual_finrank_eq, hV]
  have hπ' : Module.finrank F π.dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq π
    omega
  have hdual := maximal_isIndepSet_pgPointStar hV' hπ'
  refine ⟨isIndepSet_pgPlaneStar hπ, ?_⟩
  intro S hS hsub c hcS
  let e := pgOppGraphDualIso hV
  have hS' : (pgOppGraph F (Module.Dual F V)).IsIndepSet (e '' S) := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne hadj
    exact hS hc₁ hc₂ (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hsub' : pgPointStar π.dualAnnihilator ⊆ e '' S := by
    rw [← pgOppGraphDualIso_image_pgPlaneStar hV π]
    exact Set.image_mono hsub
  have hec : e c ∈ pgPointStar π.dualAnnihilator := hdual.2 hS' hsub' ⟨c, hcS, rfl⟩
  rw [← pgOppGraphDualIso_image_pgPlaneStar hV π] at hec
  obtain ⟨c', hc', hcc'⟩ := hec
  exact (e.injective hcc') ▸ hc'

end ProjectiveDuality

section IncidenceAndCounting

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma qBinom_three_two (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  have h := qBinom_symm q (n := 3) (k := 1) (by omega)
  simpa using h.trans (qBinom_three_one q)

private lemma qBinom_four_two (q : ℕ) : qBinom q 4 2 = (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  rw [qBinom_succ_succ, qBinom_three_two, qBinom_three_one]
  ring

/-- A 2-dimensional subspace (line) over a finite field contains `Nat.card F + 1` points. -/
theorem natCard_points_on_line [Finite F] (hV : Module.finrank F V = 4)
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    Nat.card {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1} = Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rw [Submodule.natCard_le_and_finrank_eq l 1, hl, qBinom_two_one]

/-- A line in `PG(3, F)` lies in `Nat.card F + 1` planes. -/
theorem natCard_planes_on_line [Finite F] (hV : Module.finrank F V = 4)
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    Nat.card {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3} = Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have heq : {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3} ≃
      {π : Submodule F V // l ≤ π ∧ π ≤ ⊤ ∧ Module.finrank F π = Module.finrank F l + 1} :=
    Equiv.subtypeEquivRight (fun π ↦ by simp [hl])
  rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq (u := l) (a := ⊤) le_top 1,
    finrank_top, hV, hl]
  exact qBinom_two_one (Nat.card F)

/-- A point in `PG(3, F)` lies on `Nat.card F ^ 2 + Nat.card F + 1` lines. -/
theorem natCard_lines_on_point [Finite F] (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    Nat.card {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have heq : {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2} ≃
      {l : Submodule F V // P ≤ l ∧ l ≤ ⊤ ∧ Module.finrank F l = Module.finrank F P + 1} :=
    Equiv.subtypeEquivRight (fun l ↦ by simp [hP])
  rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq (u := P) (a := ⊤) le_top 1,
    finrank_top, hV, hP]
  exact qBinom_three_one (Nat.card F)

/-- A plane in `PG(3, F)` contains `Nat.card F ^ 2 + Nat.card F + 1` lines. -/
theorem natCard_lines_in_plane [Finite F] (hV : Module.finrank F V = 4)
    {π : Submodule F V} (hπ : Module.finrank F π = 3) :
    Nat.card {l : Submodule F V // l ≤ π ∧ Module.finrank F l = 2} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rw [Submodule.natCard_le_and_finrank_eq π 2, hπ, qBinom_three_two]

/-- For an incident point-plane pair `P ≤ π` in `PG(3, F)`, there are `Nat.card F + 1` lines
through `P` inside `π`. -/
theorem natCard_lines_on_point_in_plane [Finite F] (hV : Module.finrank F V = 4)
    {P π : Submodule F V} (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3)
    (hPπ : P ≤ π) :
    Nat.card {l : Submodule F V // P ≤ l ∧ l ≤ π ∧ Module.finrank F l = 2} =
      Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have heq : {l : Submodule F V // P ≤ l ∧ l ≤ π ∧ Module.finrank F l = 2} ≃
      {l : Submodule F V // P ≤ l ∧ l ≤ π ∧ Module.finrank F l = Module.finrank F P + 1} :=
    Equiv.subtypeEquivRight (fun l ↦ by simp [hP])
  rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq hPπ 1, hπ, hP]
  exact qBinom_two_one (Nat.card F)

/-- Total number of lines in `PG(3, F)`. -/
theorem natCard_lines_total [Finite F] (hV : Module.finrank F V = 4) :
    Nat.card {l : Submodule F V // Module.finrank F l = 2} =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rw [Submodule.natCard_finrank_eq 2, hV, qBinom_four_two]

/-- Number of chambers in `PG(3, F)` with a given line `l`. -/
theorem natCard_chambers_with_line [Finite F] (hV : Module.finrank F V = 4)
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    Nat.card {c : PGChamber F V // c.line = l} = (Nat.card F + 1) ^ 2 := by
  let e : {c : PGChamber F V // c.line = l} ≃
      {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1} ×
      {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3} :=
    { toFun := fun ⟨c, hc⟩ ↦
        (⟨c.point, hc ▸ c.point_le_line, c.finrank_point⟩,
         ⟨c.plane, hc ▸ c.line_le_plane, c.finrank_plane⟩)
      invFun := fun p ↦
        ⟨⟨p.1.1, l, p.2.1, p.1.2.2, hl, p.2.2.2, p.1.2.1, p.2.2.1⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        exact PGChamber.ext rfl hc.symm rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_points_on_line hV hl,
    natCard_planes_on_line hV hl, sq]

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {m : ℕ} (h : ∀ a, Nat.card (β a) = m) :
    Nat.card (Σ a : α, β a) = Nat.card α * m := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Total number of chambers in `PG(3, F)`. -/
theorem natCard_pgChamber [Finite F] (hV : Module.finrank F V = 4) :
    Nat.card (PGChamber F V) =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let e : PGChamber F V ≃
      Σ l : {l : Submodule F V // Module.finrank F l = 2},
        {c : PGChamber F V // c.line = l.1} :=
    { toFun := fun c ↦ ⟨⟨c.line, c.finrank_line⟩, ⟨c, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨c, hc⟩⟩ ↦ by cases hc; rfl }
  rw [Nat.card_congr e, natCard_sigma_const (fun l ↦ natCard_chambers_with_line hV l.2),
    natCard_lines_total hV]

/-- Cardinality of a point star `pgPointStar P` in `PG(3, F)`. -/
theorem natCard_pgPointStar [Finite F] (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    Nat.card (pgPointStar P) = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let e : pgPointStar P ≃
      Σ l : {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2},
        {c : PGChamber F V // c.line = l.1} :=
    { toFun := fun c ↦ ⟨⟨c.1.line, c.2, c.1.finrank_line⟩, ⟨c.1, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, by rw [mem_pgPointStar, x.2.2]; exact x.1.2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨c, hc⟩⟩ ↦ by cases hc; rfl }
  rw [Nat.card_congr e, natCard_sigma_const (fun l ↦ natCard_chambers_with_line hV l.2.2),
    natCard_lines_on_point hV hP]

/-- `Set.ncard` of a point star `pgPointStar P` in `PG(3, F)`. -/
theorem ncard_pgPointStar [Finite F] (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    (pgPointStar P).ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  rw [← Nat.card_coe_set_eq, natCard_pgPointStar hV hP]

/-- Cardinality of a plane star `pgPlaneStar π` in `PG(3, F)`. -/
theorem natCard_pgPlaneStar [Finite F] (hV : Module.finrank F V = 4)
    {π : Submodule F V} (hπ : Module.finrank F π = 3) :
    Nat.card (pgPlaneStar π) = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let e : pgPlaneStar π ≃
      Σ l : {l : Submodule F V // l ≤ π ∧ Module.finrank F l = 2},
        {c : PGChamber F V // c.line = l.1} :=
    { toFun := fun c ↦ ⟨⟨c.1.line, c.2, c.1.finrank_line⟩, ⟨c.1, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, by rw [mem_pgPlaneStar, x.2.2]; exact x.1.2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨c, hc⟩⟩ ↦ by cases hc; rfl }
  rw [Nat.card_congr e, natCard_sigma_const (fun l ↦ natCard_chambers_with_line hV l.2.2),
    natCard_lines_in_plane hV hπ]

/-- `Set.ncard` of a plane star `pgPlaneStar π` in `PG(3, F)`. -/
theorem ncard_pgPlaneStar [Finite F] (hV : Module.finrank F V = 4)
    {π : Submodule F V} (hπ : Module.finrank F π = 3) :
    (pgPlaneStar π).ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  rw [← Nat.card_coe_set_eq, natCard_pgPlaneStar hV hπ]

/-- For a point `P` not on a line `h`, a line `l` through `P` meets `h` iff `l ≤ P ⊔ h`. -/
theorem not_disjoint_line_iff_le_sup {P h l : Submodule F V}
    (hP : Module.finrank F P = 1) (hh : Module.finrank F h = 2) (hl : Module.finrank F l = 2)
    (hPh : ¬ P ≤ h) (hPl : P ≤ l) :
    ¬ Disjoint l h ↔ l ≤ P ⊔ h := by
  have _ : FiniteDimensional F P := Module.finite_of_finrank_pos (by rw [hP]; omega)
  have _ : FiniteDimensional F h := Module.finite_of_finrank_pos (by rw [hh]; omega)
  have _ : FiniteDimensional F l := Module.finite_of_finrank_pos (by rw [hl]; omega)
  have hdisjPh : Disjoint P h := (Submodule.disjoint_of_finrank_eq_one_of_not_le hP hPh).symm
  have hsup_dim : Module.finrank F (P ⊔ h : Submodule F V) = 3 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P h
    rw [hP, hh, hdisjPh.eq_bot, finrank_bot] at hgrass
    omega
  constructor
  · intro hnd
    have hne : l ⊓ h ≠ ⊥ := fun hb ↦ hnd (disjoint_iff.mpr hb)
    obtain ⟨v, hvlh, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvnotP : v ∉ P := fun hvP ↦
      hv0 ((Submodule.mem_bot F).mp (hdisjPh.eq_bot ▸ ⟨hvP, hvlh.2⟩))
    have hspan_le : P ⊔ F ∙ v ≤ l :=
      sup_le hPl ((Submodule.span_singleton_le_iff_mem v l).mpr hvlh.1)
    have hlt : P < P ⊔ F ∙ v := lt_of_le_of_ne le_sup_left fun heq ↦
      hvnotP (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hdim_gt : 1 < Module.finrank F (P ⊔ F ∙ v : Submodule F V) := by
      rw [← hP]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le : Module.finrank F (P ⊔ F ∙ v : Submodule F V) ≤ 2 :=
      (Submodule.finrank_mono hspan_le).trans hl.le
    have hle_eq : P ⊔ F ∙ v = l := Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
    rw [← hle_eq]
    exact sup_le le_sup_left
      (le_trans ((Submodule.span_singleton_le_iff_mem v h).mpr hvlh.2) le_sup_right)
  · intro hle hdisj
    have hsup_le : l ⊔ h ≤ P ⊔ h := sup_le hle le_sup_right
    have _ : FiniteDimensional F (P ⊔ h : Submodule F V) :=
      Module.finite_of_finrank_pos (by rw [hsup_dim]; omega)
    have hfin : Module.finrank F (l ⊔ h : Submodule F V) ≤ 3 :=
      (Submodule.finrank_mono hsup_le).trans hsup_dim.le
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l h
    rw [hl, hh, hdisj.eq_bot, finrank_bot] at hgrass
    omega

/-- For a point `P` not on a line `h` in `PG(3, F)`, the number of lines through `P` meeting `h`
is `Nat.card F + 1`. -/
theorem natCard_lines_on_point_meet_line [Finite F] (hV : Module.finrank F V = 4)
    {P h : Submodule F V} (hP : Module.finrank F P = 1) (hh : Module.finrank F h = 2)
    (hPh : ¬ P ≤ h) :
    Nat.card {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2 ∧ ¬ Disjoint l h} =
      Nat.card F + 1 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hdisjPh : Disjoint P h := (Submodule.disjoint_of_finrank_eq_one_of_not_le hP hPh).symm
  have hπ : Module.finrank F (P ⊔ h : Submodule F V) = 3 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P h
    rw [hP, hh, hdisjPh.eq_bot, finrank_bot] at hgrass
    omega
  have heq : {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2 ∧ ¬ Disjoint l h} ≃
      {l : Submodule F V // P ≤ l ∧ l ≤ P ⊔ h ∧ Module.finrank F l = 2} :=
    Equiv.subtypeEquivRight fun l ↦
      ⟨fun ⟨hPl, hl, hnd⟩ ↦ ⟨hPl, (not_disjoint_line_iff_le_sup hP hh hl hPh hPl).mp hnd, hl⟩,
       fun ⟨hPl, hle, hl⟩ ↦ ⟨hPl, hl, (not_disjoint_line_iff_le_sup hP hh hl hPh hPl).mpr hle⟩⟩
  rw [Nat.card_congr heq, natCard_lines_on_point_in_plane hV hP hπ le_sup_left]

/-- For a point `P` not on a line `h` in `PG(3, F)`, the number of lines through `P` disjoint from
`h` is `Nat.card F ^ 2`. -/
theorem natCard_lines_on_point_disjoint_line [Finite F] (hV : Module.finrank F V = 4)
    {P h : Submodule F V} (hP : Module.finrank F P = 1) (hh : Module.finrank F h = 2)
    (hPh : ¬ P ≤ h) :
    Nat.card {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2 ∧ Disjoint l h} =
      Nat.card F ^ 2 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  classical
  let α := {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2}
  let e : α ≃ {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2 ∧ Disjoint l h} ⊕
      {l : Submodule F V // P ≤ l ∧ Module.finrank F l = 2 ∧ ¬ Disjoint l h} :=
    { toFun := fun x ↦ if hd : Disjoint x.1 h then
        Sum.inl ⟨x.1, x.2.1, x.2.2, hd⟩ else Sum.inr ⟨x.1, x.2.1, x.2.2, hd⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩)
      left_inv := fun x ↦ by by_cases hd : Disjoint x.1 h <;> simp [hd]
      right_inv := fun x ↦ by
        rcases x with ⟨l, hPl, hl, hd⟩ | ⟨l, hPl, hl, hnd⟩
        · simp [hd]
        · simp [hnd] }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, natCard_lines_on_point hV hP,
    natCard_lines_on_point_meet_line hV hP hh hPh] at hsum
  omega

/-- Classical classification of pairwise-intersecting families of lines in `PG(3, F)`:
any set `S` of 2-dimensional subspaces of a 4-dimensional vector space `V` that pairwise meet
either all pass through a common point or all lie in a common plane. -/
theorem exists_point_or_plane_of_pairwise_not_disjoint (hV : Module.finrank F V = 4)
    {S : Set (Submodule F V)} (hS : ∀ l ∈ S, Module.finrank F l = 2)
    (hmeet : ∀ l₁ ∈ S, ∀ l₂ ∈ S, ¬ Disjoint l₁ l₂) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ l ∈ S, P ≤ l) ∨
      (∃ π : Submodule F V, Module.finrank F π = 3 ∧ ∀ l ∈ S, l ≤ π) := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  by_cases hsub : S.Subsingleton
  · rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
    · obtain ⟨P, _, hP⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := 1)
        (by rw [finrank_top, hV]; omega)
      exact Or.inl ⟨P, hP, fun _ hl ↦ False.elim hl⟩
    · obtain ⟨P, hPl₀, hP⟩ := Submodule.exists_le_and_finrank_eq l₀ (h := 1)
        (by rw [hS l₀ hl₀]; omega)
      refine Or.inl ⟨P, hP, fun l hl ↦ ?_⟩
      rw [hsub hl hl₀]
      exact hPl₀
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := hsub
    have hdim₁ := hS l₁ hl₁
    have hdim₂ := hS l₂ hl₂
    have hnd₁₂ := hmeet l₁ hl₁ l₂ hl₂
    let P : Submodule F V := l₁ ⊓ l₂
    let π : Submodule F V := l₁ ⊔ l₂
    have hP_pos : 0 < Module.finrank F P :=
      Nat.pos_of_ne_zero fun h0 ↦ hnd₁₂ (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0))
    have hP_lt : Module.finrank F P < 2 := by
      have hle : Module.finrank F P ≤ 2 := (Submodule.finrank_mono inf_le_left).trans hdim₁.le
      by_contra hge
      have heq₁ : P = l₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have heq₂ : P = l₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact hne (heq₁.symm.trans heq₂)
    have hP : Module.finrank F P = 1 := by omega
    have hπ : Module.finrank F π = 3 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₁ l₂
      change Module.finrank F π + Module.finrank F P =
        Module.finrank F l₁ + Module.finrank F l₂ at hgrass
      omega
    by_cases hall : ∀ l ∈ S, P ≤ l
    · exact Or.inl ⟨P, hP, hall⟩
    · push Not at hall
      obtain ⟨l₃, hl₃, hnotP₃⟩ := hall
      have hle_of_notP : ∀ l ∈ S, ¬ P ≤ l → l ≤ π := by
        intro l hl hnotP
        have hdiml := hS l hl
        have hnd₁ := hmeet l hl l₁ hl₁
        have hnd₂ := hmeet l hl l₂ hl₂
        obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (fun hb ↦ hnd₁ (disjoint_iff.mpr hb))
        obtain ⟨v₂, hv₂, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (fun hb ↦ hnd₂ (disjoint_iff.mpr hb))
        have hv₁not₂ : v₁ ∉ l₂ := by
          intro hv₁l₂
          have hspan_le_P : F ∙ v₁ ≤ P :=
            (Submodule.span_singleton_le_iff_mem v₁ P).mpr ⟨hv₁.2, hv₁l₂⟩
          have hspan_eq_P : F ∙ v₁ = P :=
            Submodule.eq_of_le_of_finrank_eq hspan_le_P (by rw [finrank_span_singleton hv₁0, hP])
          exact hnotP (hspan_eq_P ▸ (Submodule.span_singleton_le_iff_mem v₁ l).mpr hv₁.1)
        have hspan_lt : F ∙ v₁ < F ∙ v₁ ⊔ F ∙ v₂ := by
          refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
          have hv₂_in : v₂ ∈ F ∙ v₁ := heq ▸ Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self v₂)
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₂_in
          have hc0 : c ≠ 0 := by
            intro h0; rw [h0, zero_smul] at hc; exact hv₂0 hc.symm
          have hv₁_in : v₁ ∈ l₂ := by
            have : c⁻¹ • v₂ = v₁ := by rw [← hc, inv_smul_smul₀ hc0]
            rw [← this]
            exact l₂.smul_mem c⁻¹ hv₂.2
          exact hv₁not₂ hv₁_in
        have hspan_le_l : F ∙ v₁ ⊔ F ∙ v₂ ≤ l :=
          sup_le ((Submodule.span_singleton_le_iff_mem v₁ l).mpr hv₁.1)
            ((Submodule.span_singleton_le_iff_mem v₂ l).mpr hv₂.1)
        have hdim_gt : 1 < Module.finrank F (F ∙ v₁ ⊔ F ∙ v₂ : Submodule F V) := by
          rw [← finrank_span_singleton (K := F) hv₁0]
          exact Submodule.finrank_lt_finrank_of_lt hspan_lt
        have hdim_le : Module.finrank F (F ∙ v₁ ⊔ F ∙ v₂ : Submodule F V) ≤ 2 :=
          (Submodule.finrank_mono hspan_le_l).trans hdiml.le
        have hspan_eq_l : F ∙ v₁ ⊔ F ∙ v₂ = l :=
          Submodule.eq_of_le_of_finrank_eq hspan_le_l (by omega)
        rw [← hspan_eq_l]
        exact sup_le
          (le_trans ((Submodule.span_singleton_le_iff_mem v₁ l₁).mpr hv₁.2) le_sup_left)
          (le_trans ((Submodule.span_singleton_le_iff_mem v₂ l₂).mpr hv₂.2) le_sup_right)
      have hl₃_le : l₃ ≤ π := hle_of_notP l₃ hl₃ hnotP₃
      refine Or.inr ⟨π, hπ, fun l hl ↦ ?_⟩
      by_cases hPl : P ≤ l
      · by_contra hnot_le
        have hlt_l : l ⊓ π < l := lt_of_le_of_ne inf_le_left fun heq ↦
          hnot_le (heq ▸ inf_le_right)
        have hdim_lt : Module.finrank F (l ⊓ π : Submodule F V) < 2 := by
          rw [← hS l hl]
          exact Submodule.finrank_lt_finrank_of_lt hlt_l
        have hP_le_inf : P ≤ l ⊓ π := le_inf hPl (inf_le_left.trans le_sup_left)
        have hdim_ge : 1 ≤ Module.finrank F (l ⊓ π : Submodule F V) := by
          rw [← hP]
          exact Submodule.finrank_mono hP_le_inf
        have hinf_eq : P = l ⊓ π :=
          Submodule.eq_of_le_of_finrank_eq hP_le_inf (by omega)
        obtain ⟨w, hwl₃, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (fun hb ↦ hmeet l hl l₃ hl₃ (disjoint_iff.mpr hb))
        have hwP : w ∈ P := hinf_eq ▸ ⟨hwl₃.1, hl₃_le hwl₃.2⟩
        have hspan_eq : F ∙ w = P :=
          Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem w P).mpr hwP)
            (by rw [finrank_span_singleton hw0, hP])
        exact hnotP₃ (hspan_eq ▸ (Submodule.span_singleton_le_iff_mem w l₃).mpr hwl₃.2)
      · exact hle_of_notP l hl hPl

end IncidenceAndCounting

end Papers.arxiv_2102_06688
