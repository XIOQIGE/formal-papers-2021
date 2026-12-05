module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13887.Groupoids
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Misalignment, Coupled Compatibility, and Complementary Squares

Formalizes Sections 4.4–4.5 of Marcelo Epstein, *Double groupoids in the theory of material
uniformity* (`arXiv:2112.13887v1`), under standard Lean axioms (`main.tex`, lines 564–655):

* **§4.4 (`main.tex:564–597`)**: `IsTriclinicUniform`, `triclinicArrow`, `misalignment`
  (`fig:misalign1`), `misalignment_configChange` and `misalignment_diffeo_configChange` (`double2`),
  `AreOneCompatible`, `AreTwoCompatible`, `areOneCompatible_iff_exists_configChange_model`, and the
  centralizer characterization `areTwoCompatible_iff_comm_of_areOneCompatible`.
* **§4.5 (`main.tex:598–655`)**: `IsCommutingSquare`, `cond1`–`cond3` (`fig:complementary`),
  `twoCompatible_of_isCommutingSquare`, `oneCompatible_of_isCommutingSquare`, and
  Proposition 4.1 (`prop_4_1_complementary_eq_transpose_iff`, `prop_4_1_subset_iff_eq`).
-/

public section

open CategoryTheory StrictDoubleCategory Manifold Module
open scoped ContDiff

namespace Papers.arxiv_2112_13887

noncomputable section

section TriclinicAndMisalignment

open OneJetObj hiding mk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma hom_ext_toCLE {a b : OneJetObj I M} {f g : a ⟶ b} (h : toCLE f = toCLE g) :
    f = g := by
  rw [← ofCLE_toCLE f, ← ofCLE_toCLE g]
  exact congrArg ofCLE h

/-- A subgroupoid `H ≤ Π¹(M, M)` is triclinic uniform if every ordered pair `(x, y)` is
connected by a unique arrow in `H` (`main.tex:566`). -/
def IsTriclinicUniform (H : Subgroupoid (OneJetObj I M)) : Prop :=
  ∀ x y : OneJetObj I M, ∃! g : x ⟶ y, g ∈ H.arrows x y

theorem isTriclinicUniform_def (H : Subgroupoid (OneJetObj I M)) :
    IsTriclinicUniform H = ∀ x y : OneJetObj I M, ∃! g : x ⟶ y, g ∈ H.arrows x y := by rfl

@[simp]
theorem isTriclinicUniform_iff (H : Subgroupoid (OneJetObj I M)) :
    IsTriclinicUniform H ↔ ∀ x y : OneJetObj I M, ∃! g : x ⟶ y, g ∈ H.arrows x y := by rfl

theorem IsTriclinicUniform.mem_objs {G : Subgroupoid (OneJetObj I M)} (hG : IsTriclinicUniform G)
    (x : OneJetObj I M) : x ∈ G.objs := by
  obtain ⟨g, hg, _⟩ := hG x x
  exact G.mem_objs_of_src hg

theorem IsTriclinicUniform.isWide {G : Subgroupoid (OneJetObj I M)} (hG : IsTriclinicUniform G) :
    G.IsWide :=
  ⟨fun x ↦ G.id_mem_of_nonempty_isotropy x (hG.mem_objs x)⟩

theorem IsTriclinicUniform.isTransitive {G : Subgroupoid (OneJetObj I M)}
    (hG : IsTriclinicUniform G) : IsTransitive G.objs := by
  rw [isTransitive_iff]
  intro x y
  obtain ⟨g, hg, _⟩ := hG x.1 y.1
  exact ⟨⟨g, hg⟩⟩

theorem IsTriclinicUniform.vertexSubgroup_subsingleton {G : Subgroupoid (OneJetObj I M)}
    (hG : IsTriclinicUniform G) (x : OneJetObj I M) (hx : x ∈ G.objs) :
    Subsingleton (G.vertexSubgroup hx) :=
  ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨_, _, huniq⟩ := hG x x
    exact (huniq a.1 a.2).trans (huniq b.1 b.2).symm⟩

/-- Equivalence between `IsTriclinicUniform` and being wide, transitive, with trivial vertex
subgroups (`main.tex:566`). -/
theorem isTriclinicUniform_iff_isTransitive_and_trivial_vertex (G : Subgroupoid (OneJetObj I M)) :
    IsTriclinicUniform G ↔
      G.IsWide ∧ IsTransitive G.objs ∧ ∀ (x : OneJetObj I M) (hx : x ∈ G.objs),
        Subsingleton (G.vertexSubgroup hx) := by
  refine ⟨fun hG ↦ ⟨hG.isWide, hG.isTransitive, hG.vertexSubgroup_subsingleton⟩, ?_⟩
  rintro ⟨hw, htr, hsub⟩ x y
  rw [isTransitive_iff] at htr
  let hx : x ∈ G.objs := G.mem_objs_of_src (hw.id_mem x)
  let hy : y ∈ G.objs := G.mem_objs_of_src (hw.id_mem y)
  obtain ⟨⟨g, hg⟩⟩ := htr ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  have hloop : g' ≫ CategoryTheory.inv g ∈ G.vertexSubgroup hx := by
    rw [← Groupoid.inv_eq_inv]; exact G.mul hg' (G.inv hg)
  have hid : g' ≫ CategoryTheory.inv g = 𝟙 x :=
    congrArg Subtype.val ((hsub x hx).elim ⟨_, hloop⟩ 1)
  calc
    g' = (g' ≫ CategoryTheory.inv g) ≫ g := by simp
    _ = 𝟙 x ≫ g := by rw [hid]
    _ = g := Category.id_comp g

/-- Every smooth frame field `P` generates a triclinic uniform subgroupoid
`P.materialSubgroupoid`. -/
theorem FrameField.materialSubgroupoid_isTriclinicUniform [IsManifold I ∞ M]
    (P : FrameField I M) : IsTriclinicUniform P.materialSubgroupoid := by
  intro x y
  refine ⟨ofCLE (P.materialIso x.as y.as), ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [FrameField.mem_materialSubgroupoid_arrows, toCLE_ofCLE]
  · dsimp only at hg
    rw [FrameField.mem_materialSubgroupoid_arrows] at hg
    simpa only [ofCLE_toCLE] using congrArg ofCLE hg

/-- The unique arrow `x ⟶ y` in a triclinic uniform subgroupoid `H`. -/
def triclinicArrow {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    (x y : OneJetObj I M) : x ⟶ y :=
  (hH x y).choose

theorem triclinicArrow_mem {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    (x y : OneJetObj I M) : triclinicArrow hH x y ∈ H.arrows x y :=
  (hH x y).choose_spec.1

theorem triclinicArrow_unique {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : g ∈ H.arrows x y) :
    g = triclinicArrow hH x y :=
  (hH x y).choose_spec.2 g hg

@[simp]
theorem triclinicArrow_self {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    (x : OneJetObj I M) : triclinicArrow hH x x = 𝟙 x :=
  (triclinicArrow_unique hH (hH.isWide.id_mem x)).symm

@[simp]
theorem triclinicArrow_comp {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    (x y z : OneJetObj I M) :
    triclinicArrow hH x y ≫ triclinicArrow hH y z = triclinicArrow hH x z :=
  triclinicArrow_unique hH (H.mul (triclinicArrow_mem hH x y) (triclinicArrow_mem hH y z))

@[simp]
theorem triclinicArrow_inv {H : Subgroupoid (OneJetObj I M)} (hH : IsTriclinicUniform H)
    (x y : OneJetObj I M) :
    CategoryTheory.inv (triclinicArrow hH x y) = triclinicArrow hH y x := by
  rw [← Groupoid.inv_eq_inv]
  exact triclinicArrow_unique hH (H.inv (triclinicArrow_mem hH x y))

@[simp]
theorem FrameField.triclinicArrow_materialSubgroupoid [IsManifold I ∞ M] (P : FrameField I M)
    (x y : OneJetObj I M) :
    triclinicArrow P.materialSubgroupoid_isTriclinicUniform x y =
      ofCLE (P.materialIso x.as y.as) := by
  symm
  refine triclinicArrow_unique P.materialSubgroupoid_isTriclinicUniform ?_
  rw [FrameField.mem_materialSubgroupoid_arrows, toCLE_ofCLE]

/-- Discrete misalignment of `y` with respect to `x` for two triclinic uniform subgroupoids
`H₁, H₂`: `m = (u*)⁻¹ ∘ u` in function-application order, i.e., `u ≫ inv u*` diagrammatically
(`main.tex:566`, `fig:misalign1`). -/
def misalignment {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) : x ⟶ x :=
  triclinicArrow h₁ x y ≫ CategoryTheory.inv (triclinicArrow h₂ x y)

theorem misalignment_def {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    misalignment h₁ h₂ x y =
      triclinicArrow h₁ x y ≫ CategoryTheory.inv (triclinicArrow h₂ x y) := by rfl

theorem toCLE_misalignment {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    toCLE (misalignment h₁ h₂ x y) =
      (toCLE (triclinicArrow h₁ x y)).trans (toCLE (triclinicArrow h₂ x y)).symm := by
  rw [misalignment, toCLE_comp, toCLE_inv]

@[simp]
theorem misalignment_self {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x : OneJetObj I M) :
    misalignment h₁ h₂ x x = 𝟙 x := by
  simp [misalignment]

/-- Vanishing misalignment `m = ε(x)` iff `u = u*` (`main.tex:566`). -/
theorem misalignment_eq_id_iff {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    misalignment h₁ h₂ x y = 𝟙 x ↔ triclinicArrow h₁ x y = triclinicArrow h₂ x y := by
  rw [misalignment]
  constructor
  · intro hm
    calc
      triclinicArrow h₁ x y =
          (triclinicArrow h₁ x y ≫ CategoryTheory.inv (triclinicArrow h₂ x y)) ≫
            triclinicArrow h₂ x y := by simp
      _ = 𝟙 x ≫ triclinicArrow h₂ x y := by rw [hm]
      _ = triclinicArrow h₂ x y := Category.id_comp _
  · intro heq; rw [heq, IsIso.hom_inv_id]

/-- Two points are connected in the Brown–Mackenzie core of `materialDoubleGroupoid H₁ H₂` iff
their misalignment vanishes (`main.tex:566, 596`). -/
theorem misalignment_eq_id_iff_mem_core {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    misalignment h₁ h₂ x y = 𝟙 x ↔
      Nonempty (CoreGroupoid.mk (CommutingSubdouble.mk x :
          materialDoubleGroupoid H₁ H₂ h₁.isWide h₂.isWide) ⟶
        CoreGroupoid.mk (CommutingSubdouble.mk y)) := by
  rw [misalignment_eq_id_iff]
  let e := CommutingSubdouble.coreHomEquiv H₁ H₂ h₁.isWide h₂.isWide x y
  refine ⟨fun heq ↦ ⟨e.symm ⟨triclinicArrow h₁ x y, triclinicArrow_mem h₁ x y,
    heq ▸ triclinicArrow_mem h₂ x y⟩⟩, fun ⟨α⟩ ↦ ?_⟩
  have hf := e α
  exact (triclinicArrow_unique h₁ hf.2.1).symm.trans (triclinicArrow_unique h₂ hf.2.2)

/-- Frame-field misalignment: `(P₂(x) ∘ P₂(y)⁻¹) ∘ (P₁(y) ∘ P₁(x)⁻¹)` (`main.tex:566`). -/
theorem FrameField.misalignment_eq [IsManifold I ∞ M] (P₁ P₂ : FrameField I M)
    (x y : OneJetObj I M) :
    toCLE (misalignment P₁.materialSubgroupoid_isTriclinicUniform
        P₂.materialSubgroupoid_isTriclinicUniform x y) =
      ((P₁ x.as).symm.trans (P₁ y.as)).trans ((P₂ y.as).symm.trans (P₂ x.as)) :=
  DFunLike.ext _ _ fun v ↦ by
    simp [toCLE_misalignment, FrameField.materialIso_def]

end TriclinicAndMisalignment

section ConfigChange

open OneJetObj hiding mk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Pushforward of a 1-jet subgroupoid `G ≤ Π¹(M, M)` along a configuration change `(φ, J)` with
`J x : T_x M ≃L[ℝ] T_{φ x} M'` (`main.tex:584–588`). -/
def pushforwardSubgroupoid (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x))
    (G : Subgroupoid (OneJetObj I M)) : Subgroupoid (OneJetObj I' M') where
  arrows u v :=
    {f | ofCLE ((J (φ.symm u.as)).trans ((toCLE f).trans (J (φ.symm v.as)).symm)) ∈
      G.arrows (OneJetObj.mk (φ.symm u.as)) (OneJetObj.mk (φ.symm v.as))}
  inv := fun {u v} {f} hf ↦ by
    rw [Set.mem_ofPred_eq] at hf ⊢
    have harg : (J (φ.symm v.as)).trans
          ((toCLE (Groupoid.inv f)).trans (J (φ.symm u.as)).symm) =
        toCLE (Groupoid.inv (ofCLE ((J (φ.symm u.as)).trans
          ((toCLE f).trans (J (φ.symm v.as)).symm)))) := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, toCLE_inv, toCLE_inv, toCLE_ofCLE]
      exact DFunLike.ext _ _ fun _ ↦ rfl
    rw [congrArg ofCLE harg, ofCLE_toCLE]
    exact G.inv hf
  mul := fun {u v w} {f} hf {g} hg ↦ by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    have harg : (J (φ.symm u.as)).trans ((toCLE (f ≫ g)).trans (J (φ.symm w.as)).symm) =
        toCLE (ofCLE ((J (φ.symm u.as)).trans ((toCLE f).trans (J (φ.symm v.as)).symm)) ≫
          ofCLE ((J (φ.symm v.as)).trans ((toCLE g).trans (J (φ.symm w.as)).symm))) := by
      rw [toCLE_comp, toCLE_comp, toCLE_ofCLE, toCLE_ofCLE]
      exact DFunLike.ext _ _ fun z ↦
        (congrArg (fun a ↦ (J (φ.symm w.as)).symm (toCLE g a))
          ((J (φ.symm v.as)).apply_symm_apply _)).symm
    rw [congrArg ofCLE harg, ofCLE_toCLE]
    exact G.mul hf hg

@[simp]
theorem mem_pushforwardSubgroupoid_arrows (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x))
    (G : Subgroupoid (OneJetObj I M)) {x y : M}
    (f : OneJetObj.mk (φ x) ⟶ OneJetObj.mk (φ y)) :
    f ∈ (pushforwardSubgroupoid φ J G).arrows (OneJetObj.mk (φ x)) (OneJetObj.mk (φ y)) ↔
      ofCLE ((J x).trans ((toCLE f).trans (J y).symm)) ∈
        G.arrows (OneJetObj.mk x) (OneJetObj.mk y) := by
  have hrel : ∀ (x' y' : M) (_hx : x' = x) (_hy : y' = y),
      (ofCLE ((J x').trans ((toCLE f).trans (J y').symm)) ∈
        G.arrows (OneJetObj.mk x') (OneJetObj.mk y')) ↔
      (ofCLE ((J x).trans ((toCLE f).trans (J y).symm)) ∈
        G.arrows (OneJetObj.mk x) (OneJetObj.mk y)) := by
    rintro _ _ rfl rfl; rfl
  exact hrel (φ.symm (φ x)) (φ.symm (φ y)) (φ.symm_apply_apply x) (φ.symm_apply_apply y)

theorem IsTriclinicUniform.pushforward {G : Subgroupoid (OneJetObj I M)}
    (hG : IsTriclinicUniform G) (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x)) :
    IsTriclinicUniform (pushforwardSubgroupoid φ J G) := by
  intro u v
  let x := φ.symm u.as
  let y := φ.symm v.as
  let g := triclinicArrow hG (OneJetObj.mk x) (OneJetObj.mk y)
  refine ⟨ofCLE ((J x).symm.trans ((toCLE g).trans (J y))), ?_, fun f hf ↦ ?_⟩
  · change ofCLE ((J x).trans ((toCLE (ofCLE ((J x).symm.trans ((toCLE g).trans (J y))))).trans
      (J y).symm)) ∈ G.arrows (OneJetObj.mk x) (OneJetObj.mk y)
    have hback : (J x).trans ((toCLE (ofCLE ((J x).symm.trans ((toCLE g).trans (J y))))).trans
        (J y).symm) = toCLE g := by
      rw [toCLE_ofCLE]; exact DFunLike.ext _ _ fun w ↦ by simp
    rw [congrArg ofCLE hback, ofCLE_toCLE]
    exact triclinicArrow_mem hG (OneJetObj.mk x) (OneJetObj.mk y)
  · have hg' : ofCLE ((J x).trans ((toCLE f).trans (J y).symm)) = g :=
      triclinicArrow_unique hG hf
    have hcle := congrArg (fun a : OneJetObj.mk x ⟶ OneJetObj.mk y ↦
      (J x).symm.trans ((toCLE a).trans (J y))) hg'
    have hfback : (J x).symm.trans (((J x).trans ((toCLE f).trans (J y).symm)).trans (J y)) =
        toCLE f := DFunLike.ext _ _ fun w ↦ by
      have h1 : (J x) ((J x).symm w) = w := (J x).apply_symm_apply _
      have h2 : (J y) ((J y).symm ((toCLE f) w)) = (toCLE f) w := (J y).apply_symm_apply _
      exact (congrArg (fun a ↦ (J y) ((J y).symm ((toCLE f) a))) h1).trans h2
    rw [toCLE_ofCLE] at hcle
    exact hom_ext_toCLE (hfback.symm.trans hcle)

theorem triclinicArrow_pushforward {G : Subgroupoid (OneJetObj I M)}
    (hG : IsTriclinicUniform G) (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x)) (x y : M) :
    toCLE (triclinicArrow (hG.pushforward φ J) (OneJetObj.mk (φ x)) (OneJetObj.mk (φ y))) =
      (J x).symm.trans ((toCLE (triclinicArrow hG (OneJetObj.mk x) (OneJetObj.mk y))).trans
        (J y)) := by
  have hmem : ofCLE ((J x).symm.trans ((toCLE (triclinicArrow hG
      (OneJetObj.mk x) (OneJetObj.mk y))).trans (J y))) ∈
      (pushforwardSubgroupoid φ J G).arrows (OneJetObj.mk (φ x)) (OneJetObj.mk (φ y)) := by
    rw [mem_pushforwardSubgroupoid_arrows]
    have heq : (J x).trans ((toCLE (ofCLE ((J x).symm.trans
        ((toCLE (triclinicArrow hG (OneJetObj.mk x) (OneJetObj.mk y))).trans (J y))))).trans
        (J y).symm) = toCLE (triclinicArrow hG (OneJetObj.mk x) (OneJetObj.mk y)) := by
      rw [toCLE_ofCLE]; exact DFunLike.ext _ _ fun w ↦ by simp
    rw [congrArg ofCLE heq, ofCLE_toCLE]
    exact triclinicArrow_mem hG (OneJetObj.mk x) (OneJetObj.mk y)
  exact (congrArg toCLE (triclinicArrow_unique (hG.pushforward φ J) hmem)).symm.trans
    (toCLE_ofCLE _)

theorem triclinicArrow_pushforward_obj {G : Subgroupoid (OneJetObj I M)}
    (hG : IsTriclinicUniform G) (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x)) (x y : OneJetObj I M) :
    toCLE (triclinicArrow (hG.pushforward φ J)
        (OneJetObj.mk (φ x.as)) (OneJetObj.mk (φ y.as))) =
      (J x.as).symm.trans ((toCLE (triclinicArrow hG x y)).trans (J y.as)) :=
  triclinicArrow_pushforward hG φ J x.as y.as

/-- Equation (`double2`, `main.tex:586`): under a configuration change `(φ, J)`, the misalignment
transforms by `φ(m) = H ∘ m ∘ H⁻¹` with `H = J x`, independent of `J y`. -/
theorem misalignment_configChange {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x)) (x y : OneJetObj I M) :
    toCLE (misalignment (h₁.pushforward φ J) (h₂.pushforward φ J)
        (OneJetObj.mk (φ x.as)) (OneJetObj.mk (φ y.as))) =
      (J x.as).symm.trans ((toCLE (misalignment h₁ h₂ x y)).trans (J x.as)) := by
  rw [toCLE_misalignment, toCLE_misalignment,
    triclinicArrow_pushforward_obj h₁ φ J, triclinicArrow_pushforward_obj h₂ φ J]
  exact DFunLike.ext _ _ fun w ↦ by simp

/-- Smooth diffeomorphism specialization of `double2` (`main.tex:586`), with `H = j¹_x φ`. -/
theorem misalignment_diffeo_configChange {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂)
    {n : ℕ∞ω} (φ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0) (x y : OneJetObj I M) :
    let J : ∀ z : M, TangentSpace I z ≃L[ℝ] TangentSpace I' (φ z) :=
      fun z ↦ φ.mfderivToContinuousLinearEquiv hn z
    toCLE (misalignment (h₁.pushforward φ.toEquiv J) (h₂.pushforward φ.toEquiv J)
        (OneJetObj.mk (φ x.as)) (OneJetObj.mk (φ y.as))) =
      (J x.as).symm.trans ((toCLE (misalignment h₁ h₂ x y)).trans (J x.as)) :=
  misalignment_configChange h₁ h₂ φ.toEquiv (φ.mfderivToContinuousLinearEquiv hn) x y

end ConfigChange

section Compatibility

open OneJetObj hiding mk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pairs `(x, y)` and `(x', y')` are 1-compatible if `m' = H ∘ m ∘ H⁻¹` for the unique arrow
`H : x ⟶ x'` of component 1 (`main.tex:590–592`). -/
def AreOneCompatible {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y x' y' : OneJetObj I M) :
    Prop :=
  misalignment h₁ h₂ x' y' =
    CategoryTheory.inv (triclinicArrow h₁ x x') ≫ misalignment h₁ h₂ x y ≫ triclinicArrow h₁ x x'

theorem areOneCompatible_def {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y x' y' : OneJetObj I M) :
    AreOneCompatible h₁ h₂ x y x' y' = (misalignment h₁ h₂ x' y' =
      CategoryTheory.inv (triclinicArrow h₁ x x') ≫
        misalignment h₁ h₂ x y ≫ triclinicArrow h₁ x x') := by rfl

theorem areOneCompatible_refl {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    AreOneCompatible h₁ h₂ x y x y := by
  simp [AreOneCompatible]

theorem areOneCompatible_symm {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' : OneJetObj I M}
    (h : AreOneCompatible h₁ h₂ x y x' y') : AreOneCompatible h₁ h₂ x' y' x y := by
  rw [AreOneCompatible] at h ⊢
  calc
    misalignment h₁ h₂ x y
      = triclinicArrow h₁ x x' ≫
          (CategoryTheory.inv (triclinicArrow h₁ x x') ≫ misalignment h₁ h₂ x y ≫
            triclinicArrow h₁ x x') ≫
          CategoryTheory.inv (triclinicArrow h₁ x x') := by
        simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    _ = CategoryTheory.inv (triclinicArrow h₁ x' x) ≫ misalignment h₁ h₂ x' y' ≫
          triclinicArrow h₁ x' x := by
        rw [← h, triclinicArrow_inv h₁ x' x, triclinicArrow_inv h₁ x x']

theorem areOneCompatible_trans {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' x'' y'' : OneJetObj I M}
    (h12 : AreOneCompatible h₁ h₂ x y x' y') (h23 : AreOneCompatible h₁ h₂ x' y' x'' y'') :
    AreOneCompatible h₁ h₂ x y x'' y'' := by
  rw [AreOneCompatible] at h12 h23 ⊢
  rw [h23, h12]
  calc
    CategoryTheory.inv (triclinicArrow h₁ x' x'') ≫
        (CategoryTheory.inv (triclinicArrow h₁ x x') ≫ misalignment h₁ h₂ x y ≫
          triclinicArrow h₁ x x') ≫ triclinicArrow h₁ x' x''
      = (triclinicArrow h₁ x'' x' ≫ triclinicArrow h₁ x' x) ≫ misalignment h₁ h₂ x y ≫
          (triclinicArrow h₁ x x' ≫ triclinicArrow h₁ x' x'') := by
        simp only [triclinicArrow_inv, Category.assoc]
    _ = CategoryTheory.inv (triclinicArrow h₁ x x'') ≫ misalignment h₁ h₂ x y ≫
          triclinicArrow h₁ x x'' := by
        rw [triclinicArrow_comp, triclinicArrow_comp, triclinicArrow_inv]

/-- Equivalence with the physical definition of 1-compatibility on the model space `E`
(`main.tex:590`): there exists a rereferencing `(Equiv.refl E, J)` bringing component 1 at `x`
and `x'` to the same Euclidean state (a Euclidean translation) under which the misalignments
coincide in `E`. -/
theorem areOneCompatible_iff_exists_configChange_model
    {H₁ H₂ : Subgroupoid (OneJetObj 𝓘(ℝ, E) E)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y x' y' : OneJetObj 𝓘(ℝ, E) E) :
    AreOneCompatible h₁ h₂ x y x' y' ↔
      ∃ (J : ∀ z : E, TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] TangentSpace 𝓘(ℝ, E) z),
        ((NormedSpace.fromTangentSpace x.as).symm.trans
          ((toCLE (triclinicArrow (h₁.pushforward (Equiv.refl E) J) x x')).trans
            (NormedSpace.fromTangentSpace x'.as))) = ContinuousLinearEquiv.refl ℝ E ∧
        ((NormedSpace.fromTangentSpace x.as).symm.trans
          ((toCLE (misalignment (h₁.pushforward (Equiv.refl E) J)
            (h₂.pushforward (Equiv.refl E) J) x y)).trans
              (NormedSpace.fromTangentSpace x.as))) =
          ((NormedSpace.fromTangentSpace x'.as).symm.trans
            ((toCLE (misalignment (h₁.pushforward (Equiv.refl E) J)
              (h₂.pushforward (Equiv.refl E) J) x' y')).trans
                (NormedSpace.fromTangentSpace x'.as))) := by
  constructor
  · intro hone
    let J : ∀ z : E, TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] TangentSpace 𝓘(ℝ, E) ((Equiv.refl E) z) :=
      fun z ↦ (toCLE (triclinicArrow h₁ (OneJetObj.mk z) x)).trans
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).trans
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm)
    have hJx_pos : J x.as = ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, E) x.as) :=
      DFunLike.ext _ _ fun v ↦ by
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as)
            ((toCLE (triclinicArrow h₁ x x)) v)) = v
        simp
    have hJx'_comp : (J x'.as).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as) =
        (toCLE (triclinicArrow h₁ x' x)).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as) :=
      DFunLike.ext _ _ fun v ↦ by
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as).symm
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as)
              ((toCLE (triclinicArrow h₁ x' x)) v))) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as) ((toCLE (triclinicArrow h₁ x' x)) v)
        simp
    refine ⟨J, ?_, ?_⟩
    · have hp := triclinicArrow_pushforward_obj h₁ (Equiv.refl E) J x x'
      change toCLE (triclinicArrow (h₁.pushforward (Equiv.refl E) J) x x') = _ at hp
      rw [hp]
      refine DFunLike.ext _ _ fun w ↦ ?_
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as) ((J x'.as)
        ((toCLE (triclinicArrow h₁ x x'))
          ((J x.as).symm ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).symm w)))) = w
      rw [hJx_pos]
      change ((J x'.as).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as))
        ((toCLE (triclinicArrow h₁ x x'))
          ((ContinuousLinearEquiv.refl ℝ _).symm
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).symm w))) = w
      rw [hJx'_comp]
      have hcomp := congrArg (fun g : x ⟶ x ↦
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as)
          (toCLE g ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).symm w)))
        ((triclinicArrow_comp h₁ x x' x).trans (triclinicArrow_self h₁ x))
      rw [toCLE_comp, toCLE_id, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.refl_apply] at hcomp
      exact hcomp
    · have hpush (a b : OneJetObj 𝓘(ℝ, E) E) :
          toCLE (misalignment (h₁.pushforward (Equiv.refl E) J)
            (h₂.pushforward (Equiv.refl E) J) a b) =
            (J a.as).symm.trans ((toCLE (misalignment h₁ h₂ a b)).trans (J a.as)) :=
        misalignment_configChange h₁ h₂ (Equiv.refl E) J a b
      rw [hpush x y, hpush x' y']
      rw [AreOneCompatible] at hone
      rw [hone]
      refine DFunLike.ext _ _ fun w ↦ ?_
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as) ((J x.as)
        ((toCLE (misalignment h₁ h₂ x y)) ((J x.as).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.as).symm w)))) =
        ((J x'.as).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as))
          ((toCLE (CategoryTheory.inv (triclinicArrow h₁ x x') ≫
              misalignment h₁ h₂ x y ≫ triclinicArrow h₁ x x'))
            (((J x'.as).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x'.as)).symm w))
      rw [hJx_pos, hJx'_comp]
      rw [show CategoryTheory.inv (triclinicArrow h₁ x x') = triclinicArrow h₁ x' x from
        triclinicArrow_inv h₁ x x']
      rw [show triclinicArrow h₁ x x' = CategoryTheory.inv (triclinicArrow h₁ x' x) from
        (triclinicArrow_inv h₁ x' x).symm]
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
        toCLE_comp, toCLE_inv, ContinuousLinearEquiv.apply_symm_apply]
      rfl
  · rintro ⟨J, hJ₁, hJm⟩
    let Φ (z : E) : TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] E :=
      (J z).trans (NormedSpace.fromTangentSpace z)
    have htr : (Φ x.as).symm.trans ((toCLE (triclinicArrow h₁ x x')).trans (Φ x'.as)) =
        ContinuousLinearEquiv.refl ℝ E := by
      have hp := triclinicArrow_pushforward_obj h₁ (Equiv.refl E) J x x'
      change toCLE (triclinicArrow (h₁.pushforward (Equiv.refl E) J) x x') = _ at hp
      refine DFunLike.ext _ _ fun w ↦ ?_
      have hw := congrArg (fun f : E ≃L[ℝ] E ↦ f w) hJ₁
      rw [hp] at hw
      dsimp only [Φ]
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.symm_trans_apply] at hw ⊢
      exact hw
    have hu : toCLE (triclinicArrow h₁ x x') = (Φ x.as).trans (Φ x'.as).symm :=
      DFunLike.ext _ _ fun w ↦ by
        have hv := congrArg (fun f : E ≃L[ℝ] E ↦ (Φ x'.as).symm (f (Φ x.as w))) htr
        simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply,
          ContinuousLinearEquiv.symm_apply_apply] at hv ⊢
        exact hv
    have hm_eq : (Φ x.as).symm.trans ((toCLE (misalignment h₁ h₂ x y)).trans (Φ x.as)) =
        (Φ x'.as).symm.trans ((toCLE (misalignment h₁ h₂ x' y')).trans (Φ x'.as)) := by
      have hm1 := misalignment_configChange h₁ h₂ (Equiv.refl E) J x y
      have hm2 := misalignment_configChange h₁ h₂ (Equiv.refl E) J x' y'
      change toCLE (misalignment (h₁.pushforward (Equiv.refl E) J)
          (h₂.pushforward (Equiv.refl E) J) x y) = _ at hm1
      change toCLE (misalignment (h₁.pushforward (Equiv.refl E) J)
          (h₂.pushforward (Equiv.refl E) J) x' y') = _ at hm2
      refine DFunLike.ext _ _ fun w ↦ ?_
      have hw := congrArg (fun f : E ≃L[ℝ] E ↦ f w) hJm
      rw [hm1, hm2] at hw
      dsimp only [Φ]
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply] at hw ⊢
      exact hw
    rw [AreOneCompatible]
    apply hom_ext_toCLE
    simp only [toCLE_comp, toCLE_inv]
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hw := congrArg (fun f : E ≃L[ℝ] E ↦ (Φ x'.as).symm (f (Φ x'.as w))) hm_eq.symm
    rw [hu]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply] at hw ⊢
    exact hw

/-- Pairs `(x, y)` and `(x', y')` are 2-compatible if `m' = H* ∘ m ∘ (H*)⁻¹` for the unique
arrow `H* : x ⟶ x'` of component 2 (`main.tex:594`). -/
def AreTwoCompatible {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y x' y' : OneJetObj I M) :
    Prop :=
  misalignment h₁ h₂ x' y' =
    CategoryTheory.inv (triclinicArrow h₂ x x') ≫ misalignment h₁ h₂ x y ≫ triclinicArrow h₂ x x'

theorem areTwoCompatible_def {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y x' y' : OneJetObj I M) :
    AreTwoCompatible h₁ h₂ x y x' y' = (misalignment h₁ h₂ x' y' =
      CategoryTheory.inv (triclinicArrow h₂ x x') ≫
        misalignment h₁ h₂ x y ≫ triclinicArrow h₂ x x') := by rfl

theorem areTwoCompatible_refl {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (x y : OneJetObj I M) :
    AreTwoCompatible h₁ h₂ x y x y := by
  simp [AreTwoCompatible]

theorem areTwoCompatible_symm {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' : OneJetObj I M}
    (h : AreTwoCompatible h₁ h₂ x y x' y') : AreTwoCompatible h₁ h₂ x' y' x y := by
  rw [AreTwoCompatible] at h ⊢
  calc
    misalignment h₁ h₂ x y
      = triclinicArrow h₂ x x' ≫
          (CategoryTheory.inv (triclinicArrow h₂ x x') ≫ misalignment h₁ h₂ x y ≫
            triclinicArrow h₂ x x') ≫
          CategoryTheory.inv (triclinicArrow h₂ x x') := by
        simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    _ = CategoryTheory.inv (triclinicArrow h₂ x' x) ≫ misalignment h₁ h₂ x' y' ≫
          triclinicArrow h₂ x' x := by
        rw [← h, triclinicArrow_inv h₂ x' x, triclinicArrow_inv h₂ x x']

theorem areTwoCompatible_trans {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' x'' y'' : OneJetObj I M}
    (h12 : AreTwoCompatible h₁ h₂ x y x' y') (h23 : AreTwoCompatible h₁ h₂ x' y' x'' y'') :
    AreTwoCompatible h₁ h₂ x y x'' y'' := by
  rw [AreTwoCompatible] at h12 h23 ⊢
  rw [h23, h12]
  calc
    CategoryTheory.inv (triclinicArrow h₂ x' x'') ≫
        (CategoryTheory.inv (triclinicArrow h₂ x x') ≫ misalignment h₁ h₂ x y ≫
          triclinicArrow h₂ x x') ≫ triclinicArrow h₂ x' x''
      = (triclinicArrow h₂ x'' x' ≫ triclinicArrow h₂ x' x) ≫ misalignment h₁ h₂ x y ≫
          (triclinicArrow h₂ x x' ≫ triclinicArrow h₂ x' x'') := by
        simp only [triclinicArrow_inv, Category.assoc]
    _ = CategoryTheory.inv (triclinicArrow h₂ x x'') ≫ misalignment h₁ h₂ x y ≫
          triclinicArrow h₂ x x'' := by
        rw [triclinicArrow_comp, triclinicArrow_comp, triclinicArrow_inv]

/-- When `x` and `x'` are materially isomorphic in the composite (`n = 𝟙 x`), 1-compatibility
and 2-compatibility coincide (`main.tex:594`). -/
theorem areOneCompatible_iff_areTwoCompatible_of_misalignment_eq_id
    {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' : OneJetObj I M}
    (hn : misalignment h₁ h₂ x x' = 𝟙 x) :
    AreOneCompatible h₁ h₂ x y x' y' ↔ AreTwoCompatible h₁ h₂ x y x' y' := by
  rw [misalignment_eq_id_iff] at hn
  simp only [AreOneCompatible, AreTwoCompatible, hn]

/-- Centralizer characterization (`main.tex:594`): given 1-compatibility of `(x, y)` and
`(x', y')`, 2-compatibility holds iff `n = misalignment h₁ h₂ x x'` commutes with
`m = misalignment h₁ h₂ x y` in `Aut(T_x M)`. -/
theorem areTwoCompatible_iff_comm_of_areOneCompatible
    {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {x y x' y' : OneJetObj I M}
    (h1c : AreOneCompatible h₁ h₂ x y x' y') :
    AreTwoCompatible h₁ h₂ x y x' y' ↔
      misalignment h₁ h₂ x y ≫ misalignment h₁ h₂ x x' =
        misalignment h₁ h₂ x x' ≫ misalignment h₁ h₂ x y := by
  let s := triclinicArrow h₁ x x'
  let sStar := triclinicArrow h₂ x x'
  let m := misalignment h₁ h₂ x y
  let m' := misalignment h₁ h₂ x' y'
  let n := misalignment h₁ h₂ x x'
  have hm' : m' = CategoryTheory.inv s ≫ m ≫ s := h1c
  change m' = CategoryTheory.inv sStar ≫ m ≫ sStar ↔ m ≫ n = n ≫ m
  rw [hm']
  constructor
  · intro h
    calc
      m ≫ n = (s ≫ CategoryTheory.inv s) ≫ m ≫ (s ≫ CategoryTheory.inv sStar) := by
        simp only [IsIso.hom_inv_id, Category.id_comp]; rfl
      _ = s ≫ (CategoryTheory.inv s ≫ m ≫ s) ≫ CategoryTheory.inv sStar := by
        simp only [Category.assoc]
      _ = s ≫ (CategoryTheory.inv sStar ≫ m ≫ sStar) ≫ CategoryTheory.inv sStar := by rw [h]
      _ = n ≫ m := by
        simp only [n, misalignment, Category.assoc, IsIso.hom_inv_id, Category.comp_id]; rfl
  · intro hcomm
    have hns : n ≫ sStar = s := by
      change (s ≫ CategoryTheory.inv sStar) ≫ sStar = s
      simp
    have hsinv : CategoryTheory.inv sStar ≫ CategoryTheory.inv n = CategoryTheory.inv s := by
      rw [← hns, IsIso.inv_comp]
    calc
      CategoryTheory.inv s ≫ m ≫ s
        = (CategoryTheory.inv sStar ≫ CategoryTheory.inv n) ≫ m ≫ (n ≫ sStar) := by
          rw [hns, hsinv]
      _ = CategoryTheory.inv sStar ≫ (CategoryTheory.inv n ≫ m ≫ n) ≫ sStar := by
        simp only [Category.assoc]
      _ = CategoryTheory.inv sStar ≫ (CategoryTheory.inv n ≫ n ≫ m) ≫ sStar := by rw [hcomm]
      _ = CategoryTheory.inv sStar ≫ m ≫ sStar := by rw [IsIso.inv_hom_id_assoc]

end Compatibility

section CommutationAndProp41

open OneJetObj hiding mk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Commutation predicate `ŝ ≫ t = s ≫ t̂` (`double1` / `cond1`) on corners `(W, X, Y, Z)` for two
triclinic uniform subgroupoids `H₁, H₂` (`main.tex:558, 640`). -/
def IsCommutingSquare {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (W X Y Z : OneJetObj I M) : Prop :=
  triclinicArrow h₂ W X ≫ triclinicArrow h₁ X Z =
    triclinicArrow h₁ W Y ≫ triclinicArrow h₂ Y Z

theorem isCommutingSquare_def {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (W X Y Z : OneJetObj I M) :
    IsCommutingSquare h₁ h₂ W X Y Z = (triclinicArrow h₂ W X ≫ triclinicArrow h₁ X Z =
      triclinicArrow h₁ W Y ≫ triclinicArrow h₂ Y Z) := by rfl

/-- `IsCommutingSquare` is invariant under arbitrary configuration changes `(φ, J)`. -/
theorem isCommutingSquare_pushforward_iff {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (φ : M ≃ M')
    (J : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I' (φ x)) (W X Y Z : OneJetObj I M) :
    IsCommutingSquare (h₁.pushforward φ J) (h₂.pushforward φ J)
        (OneJetObj.mk (φ W.as)) (OneJetObj.mk (φ X.as))
        (OneJetObj.mk (φ Y.as)) (OneJetObj.mk (φ Z.as)) ↔
      IsCommutingSquare h₁ h₂ W X Y Z := by
  have hp1 := triclinicArrow_pushforward_obj h₁ φ J
  have hp2 := triclinicArrow_pushforward_obj h₂ φ J
  rw [IsCommutingSquare, IsCommutingSquare]
  constructor
  · intro hc
    have hcle := congrArg toCLE hc
    rw [toCLE_comp, toCLE_comp, hp2 W X, hp1 X Z, hp1 W Y, hp2 Y Z] at hcle
    apply hom_ext_toCLE
    simp only [toCLE_comp]
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hv := congrArg (fun f : TangentSpace I' (φ W.as) ≃L[ℝ] TangentSpace I' (φ Z.as) ↦
      (J Z.as).symm (f (J W.as v))) hcle
    simpa using hv
  · intro hc
    have hcle := congrArg toCLE hc
    apply hom_ext_toCLE
    rw [toCLE_comp, toCLE_comp, hp2 W X, hp1 X Z, hp1 W Y, hp2 Y Z]
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hv := congrArg (fun f : TangentSpace I W.as ≃L[ℝ] TangentSpace I Z.as ↦
      J Z.as (f ((J W.as).symm v))) hcle
    simpa [toCLE_comp] using hv

/-- `IsCommutingSquare` holds iff the unique boundary quadruple bounds a square in
`materialDoubleGroupoid H₁ H₂ h₁.isWide h₂.isWide`. -/
theorem isCommutingSquare_iff_sq {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (W X Y Z : OneJetObj I M) :
    let D := materialDoubleGroupoid H₁ H₂ h₁.isWide h₂.isWide
    let W' : D := CommutingSubdouble.mk W
    let X' : D := CommutingSubdouble.mk X
    let Y' : D := CommutingSubdouble.mk Y
    let Z' : D := CommutingSubdouble.mk Z
    let s : Pro W' Y' := ⟨triclinicArrow h₁ W Y, triclinicArrow_mem h₁ W Y⟩
    let sHat : W' ⟶ X' := ⟨triclinicArrow h₂ W X, triclinicArrow_mem h₂ W X⟩
    let tHat : Y' ⟶ Z' := ⟨triclinicArrow h₂ Y Z, triclinicArrow_mem h₂ Y Z⟩
    let t : Pro X' Z' := ⟨triclinicArrow h₁ X Z, triclinicArrow_mem h₁ X Z⟩
    IsCommutingSquare h₁ h₂ W X Y Z ↔ Nonempty (Sq s sHat tHat t) := by
  intro D W' X' Y' Z' s sHat tHat t
  exact (double1_comm_comp_iff s t sHat tHat).symm

/-- Complementary square `A*` (`fig:complementary`, `main.tex:600–635`) commutes in
`CommutingSubdouble H₂ H₁` iff it bounds a square in
`TransposeDouble (materialDoubleGroupoid H₁ H₂ h₁.isWide h₂.isWide)`. -/
theorem isCommutingSquare_rev_iff_sq_transpose {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (W X Y Z : OneJetObj I M) :
    let D := materialDoubleGroupoid H₁ H₂ h₁.isWide h₂.isWide
    let W' : TransposeDouble D := TransposeDouble.mk (CommutingSubdouble.mk W)
    let X' : TransposeDouble D := TransposeDouble.mk (CommutingSubdouble.mk X)
    let Y' : TransposeDouble D := TransposeDouble.mk (CommutingSubdouble.mk Y)
    let Z' : TransposeDouble D := TransposeDouble.mk (CommutingSubdouble.mk Z)
    let sStar : Pro W' Y' := ⟨triclinicArrow h₂ W Y, triclinicArrow_mem h₂ W Y⟩
    let sHatStar : W' ⟶ X' := ⟨triclinicArrow h₁ W X, triclinicArrow_mem h₁ W X⟩
    let tHatStar : Y' ⟶ Z' := ⟨triclinicArrow h₁ Y Z, triclinicArrow_mem h₁ Y Z⟩
    let tStar : Pro X' Z' := ⟨triclinicArrow h₂ X Z, triclinicArrow_mem h₂ X Z⟩
    IsCommutingSquare h₂ h₁ W X Y Z ↔ Nonempty (Sq sStar sHatStar tHatStar tStar) := by
  intro D W' X' Y' Z' sStar sHatStar tHatStar tStar
  rw [IsCommutingSquare, transpose_sq_eq (u := sStar) (M := sHatStar) (N := tHatStar) (v := tStar),
    eq_comm]
  exact (double1_comm_comp_iff sHatStar tHatStar sStar tStar).symm

/-- Condition (1) (`cond1`, `main.tex:640`): `ŝ ≫ t = s ≫ t̂` for a square in `Q`. -/
theorem cond1 {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {W X Y Z : OneJetObj I M}
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    triclinicArrow h₂ W X ≫ triclinicArrow h₁ X Z =
      triclinicArrow h₁ W Y ≫ triclinicArrow h₂ Y Z := hsq

/-- Condition (2) (`cond2`, `main.tex:641`): `ŝ* ≫ t = s ≫ t̂*` by triclinic uniformity of `H₁`. -/
theorem cond2 {H₁ : Subgroupoid (OneJetObj I M)} (h₁ : IsTriclinicUniform H₁)
    (W X Y Z : OneJetObj I M) :
    triclinicArrow h₁ W X ≫ triclinicArrow h₁ X Z =
      triclinicArrow h₁ W Y ≫ triclinicArrow h₁ Y Z := by
  rw [triclinicArrow_comp, triclinicArrow_comp]

/-- Condition (3) (`cond3`, `main.tex:642`): `ŝ ≫ t* = s* ≫ t̂` by triclinic uniformity of `H₂`. -/
theorem cond3 {H₂ : Subgroupoid (OneJetObj I M)} (h₂ : IsTriclinicUniform H₂)
    (W X Y Z : OneJetObj I M) :
    triclinicArrow h₂ W X ≫ triclinicArrow h₂ X Z =
      triclinicArrow h₂ W Y ≫ triclinicArrow h₂ Y Z := by
  rw [triclinicArrow_comp, triclinicArrow_comp]

private lemma inv_left_eq_right_inv {G : Type*} [Groupoid G] {w x y z : G}
    {a : w ⟶ x} {b : x ⟶ z} {c : w ⟶ y} {d : y ⟶ z} (h : a ≫ b = c ≫ d) :
    CategoryTheory.inv a ≫ c = b ≫ CategoryTheory.inv d := by
  calc
    CategoryTheory.inv a ≫ c
      = CategoryTheory.inv a ≫ (c ≫ d) ≫ CategoryTheory.inv d := by simp
    _ = CategoryTheory.inv a ≫ (a ≫ b) ≫ CategoryTheory.inv d := by rw [← h]
    _ = b ≫ CategoryTheory.inv d := by simp [← Category.assoc]

/-- Direct deduction from `cond1` and `cond3` (`main.tex:647`): for any commuting square in `Q`,
the pairs `(W, Y)` and `(X, Z)` are 2-compatible. -/
theorem twoCompatible_of_isCommutingSquare {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {W X Y Z : OneJetObj I M}
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    AreTwoCompatible h₁ h₂ W Y X Z := by
  rw [AreTwoCompatible, misalignment, misalignment]
  have h1 := inv_left_eq_right_inv (cond1 h₁ h₂ hsq)
  have h3 := inv_left_eq_right_inv (cond3 h₂ W X Y Z).symm
  calc
    triclinicArrow h₁ X Z ≫ CategoryTheory.inv (triclinicArrow h₂ X Z)
      = (triclinicArrow h₁ X Z ≫ CategoryTheory.inv (triclinicArrow h₂ Y Z)) ≫
          (triclinicArrow h₂ Y Z ≫ CategoryTheory.inv (triclinicArrow h₂ X Z)) := by
        simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = (CategoryTheory.inv (triclinicArrow h₂ W X) ≫ triclinicArrow h₁ W Y) ≫
          (CategoryTheory.inv (triclinicArrow h₂ W Y) ≫ triclinicArrow h₂ W X) := by
        rw [h1, h3]
    _ = CategoryTheory.inv (triclinicArrow h₂ W X) ≫
          (triclinicArrow h₁ W Y ≫ CategoryTheory.inv (triclinicArrow h₂ W Y)) ≫
          triclinicArrow h₂ W X := by simp only [Category.assoc]

/-- Direct deduction from `cond1` and `cond2` (`main.tex:649`): for any commuting square in `Q`,
the pairs `(W, X)` and `(Y, Z)` are 1-compatible. -/
theorem oneCompatible_of_isCommutingSquare {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {W X Y Z : OneJetObj I M}
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    AreOneCompatible h₁ h₂ W X Y Z := by
  rw [AreOneCompatible, misalignment, misalignment]
  have h1 := inv_left_eq_right_inv (cond1 h₁ h₂ hsq)
  have h2 := inv_left_eq_right_inv (cond2 h₁ W X Y Z).symm
  calc
    triclinicArrow h₁ Y Z ≫ CategoryTheory.inv (triclinicArrow h₂ Y Z)
      = (triclinicArrow h₁ Y Z ≫ CategoryTheory.inv (triclinicArrow h₁ X Z)) ≫
          (triclinicArrow h₁ X Z ≫ CategoryTheory.inv (triclinicArrow h₂ Y Z)) := by
        simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = (CategoryTheory.inv (triclinicArrow h₁ W Y) ≫ triclinicArrow h₁ W X) ≫
          (CategoryTheory.inv (triclinicArrow h₂ W X) ≫ triclinicArrow h₁ W Y) := by
        rw [h2, h1]
    _ = CategoryTheory.inv (triclinicArrow h₁ W Y) ≫
          (triclinicArrow h₁ W X ≫ CategoryTheory.inv (triclinicArrow h₂ W X)) ≫
          triclinicArrow h₁ W Y := by simp only [Category.assoc]

/-- Pointwise equivalence for a square `A ∈ Q`: `A*` commutes (`A* ∈ Qᵀ`) iff `(W, Y)` and `(X, Z)`
are simultaneously 1- and 2-compatible (`main.tex:649–653`). -/
theorem complementary_comm_iff_compatible {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {W X Y Z : OneJetObj I M}
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    IsCommutingSquare h₂ h₁ W X Y Z ↔
      (AreOneCompatible h₁ h₂ W Y X Z ∧ AreTwoCompatible h₁ h₂ W Y X Z) := by
  have h2wy : AreTwoCompatible h₁ h₂ W Y X Z := twoCompatible_of_isCommutingSquare h₁ h₂ hsq
  refine ⟨fun hrev ↦ ⟨?_, h2wy⟩, fun ⟨h1wy, _⟩ ↦ ?_⟩
  · rw [AreOneCompatible, misalignment, misalignment]
    have hc2 := inv_left_eq_right_inv (cond2 h₁ W X Y Z)
    have hr := inv_left_eq_right_inv hrev.symm
    calc
      triclinicArrow h₁ X Z ≫ CategoryTheory.inv (triclinicArrow h₂ X Z)
        = (triclinicArrow h₁ X Z ≫ CategoryTheory.inv (triclinicArrow h₁ Y Z)) ≫
            (triclinicArrow h₁ Y Z ≫ CategoryTheory.inv (triclinicArrow h₂ X Z)) := by
          simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = (CategoryTheory.inv (triclinicArrow h₁ W X) ≫ triclinicArrow h₁ W Y) ≫
            (CategoryTheory.inv (triclinicArrow h₂ W Y) ≫ triclinicArrow h₁ W X) := by
          rw [hc2, hr]
      _ = CategoryTheory.inv (triclinicArrow h₁ W X) ≫
            (triclinicArrow h₁ W Y ≫ CategoryTheory.inv (triclinicArrow h₂ W Y)) ≫
            triclinicArrow h₁ W X := by simp only [Category.assoc]
  · rw [AreOneCompatible, misalignment, misalignment] at h1wy
    have hmul : (triclinicArrow h₁ W Y ≫ triclinicArrow h₁ Y Z) ≫
        CategoryTheory.inv (triclinicArrow h₂ X Z) =
        (triclinicArrow h₁ W Y ≫ CategoryTheory.inv (triclinicArrow h₂ W Y)) ≫
          triclinicArrow h₁ W X := by
      rw [← cond2 h₁ W X Y Z, Category.assoc, h1wy, ← Category.assoc, ← Category.assoc,
        IsIso.hom_inv_id, Category.id_comp]
    have hfin : triclinicArrow h₁ Y Z =
        CategoryTheory.inv (triclinicArrow h₂ W Y) ≫ triclinicArrow h₁ W X ≫
          triclinicArrow h₂ X Z := by
      calc
        triclinicArrow h₁ Y Z
          = CategoryTheory.inv (triclinicArrow h₁ W Y) ≫
              ((triclinicArrow h₁ W Y ≫ triclinicArrow h₁ Y Z) ≫
                CategoryTheory.inv (triclinicArrow h₂ X Z)) ≫ triclinicArrow h₂ X Z := by
            simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
              IsIso.inv_hom_id_assoc]
        _ = CategoryTheory.inv (triclinicArrow h₁ W Y) ≫
              ((triclinicArrow h₁ W Y ≫ CategoryTheory.inv (triclinicArrow h₂ W Y)) ≫
                triclinicArrow h₁ W X) ≫ triclinicArrow h₂ X Z := by
            rw [hmul]
        _ = CategoryTheory.inv (triclinicArrow h₂ W Y) ≫ triclinicArrow h₁ W X ≫
              triclinicArrow h₂ X Z := by
            simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [IsCommutingSquare, hfin]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- Opposite-pair variant of `complementary_comm_iff_compatible`: `A* ∈ Qᵀ` iff `(W, X)` and
`(Y, Z)` are simultaneously 1- and 2-compatible (`main.tex:653`). -/
theorem complementary_comm_iff_compatible_wx_yz {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) {W X Y Z : OneJetObj I M}
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    IsCommutingSquare h₂ h₁ W X Y Z ↔
      (AreOneCompatible h₁ h₂ W X Y Z ∧ AreTwoCompatible h₁ h₂ W X Y Z) := by
  have h1wx : AreOneCompatible h₁ h₂ W X Y Z := oneCompatible_of_isCommutingSquare h₁ h₂ hsq
  refine ⟨fun hrev ↦ ⟨h1wx, ?_⟩, fun ⟨_, h2wx⟩ ↦ ?_⟩
  · rw [AreTwoCompatible, misalignment, misalignment]
    have hc3 := inv_left_eq_right_inv (cond3 h₂ W X Y Z)
    have hr := inv_left_eq_right_inv hrev.symm
    calc
      triclinicArrow h₁ Y Z ≫ CategoryTheory.inv (triclinicArrow h₂ Y Z)
        = (triclinicArrow h₁ Y Z ≫ CategoryTheory.inv (triclinicArrow h₂ X Z)) ≫
            (triclinicArrow h₂ X Z ≫ CategoryTheory.inv (triclinicArrow h₂ Y Z)) := by
          simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = (CategoryTheory.inv (triclinicArrow h₂ W Y) ≫ triclinicArrow h₁ W X) ≫
            (CategoryTheory.inv (triclinicArrow h₂ W X) ≫ triclinicArrow h₂ W Y) := by
          rw [← hr, ← hc3]
      _ = CategoryTheory.inv (triclinicArrow h₂ W Y) ≫
            (triclinicArrow h₁ W X ≫ CategoryTheory.inv (triclinicArrow h₂ W X)) ≫
            triclinicArrow h₂ W Y := by simp only [Category.assoc]
  · rw [AreTwoCompatible, misalignment, misalignment] at h2wx
    have hmul : triclinicArrow h₂ W Y ≫ (triclinicArrow h₁ Y Z ≫
        CategoryTheory.inv (triclinicArrow h₂ Y Z)) =
        (triclinicArrow h₁ W X ≫ triclinicArrow h₂ X Z) ≫
          CategoryTheory.inv (triclinicArrow h₂ Y Z) := by
      rw [h2wx, ← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
        Category.assoc, inv_left_eq_right_inv (cond3 h₂ W X Y Z), ← Category.assoc]
    have hfin := congrArg (fun f : W ⟶ Y ↦ f ≫ triclinicArrow h₂ Y Z) hmul
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at hfin
    exact hfin.symm

/-- **Proposition 4.1** (`main.tex:653`): the collection of complementary squares of `Q` coincides
with `Qᵀ` iff the opposite pairs of every square of `Q` are simultaneously 1- and 2-compatible. -/
theorem prop_4_1_complementary_eq_transpose_iff {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) :
    (∀ W X Y Z : OneJetObj I M,
        IsCommutingSquare h₁ h₂ W X Y Z ↔ IsCommutingSquare h₂ h₁ W X Y Z) ↔
      (∀ W X Y Z : OneJetObj I M, IsCommutingSquare h₁ h₂ W X Y Z →
        AreOneCompatible h₁ h₂ W Y X Z ∧ AreTwoCompatible h₁ h₂ W Y X Z ∧
          AreOneCompatible h₁ h₂ W X Y Z ∧ AreTwoCompatible h₁ h₂ W X Y Z) := by
  constructor
  · intro heq W X Y Z hsq
    have hrev : IsCommutingSquare h₂ h₁ W X Y Z := (heq W X Y Z).mp hsq
    have hwy := (complementary_comm_iff_compatible h₁ h₂ hsq).mp hrev
    have hwx := (complementary_comm_iff_compatible_wx_yz h₁ h₂ hsq).mp hrev
    exact ⟨hwy.1, hwy.2, hwx.1, hwx.2⟩
  · intro hcompat
    have hfwd (W X Y Z : OneJetObj I M) (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
        IsCommutingSquare h₂ h₁ W X Y Z :=
      (complementary_comm_iff_compatible h₁ h₂ hsq).mpr
        ⟨(hcompat W X Y Z hsq).1, (hcompat W X Y Z hsq).2.1⟩
    intro W X Y Z
    refine ⟨hfwd W X Y Z, fun hrev ↦ ?_⟩
    have hswap : IsCommutingSquare h₁ h₂ W Y X Z := by
      simpa [IsCommutingSquare] using hrev.symm
    simpa [IsCommutingSquare] using (hfwd W Y X Z hswap).symm

/-- Inclusion-only variant of Proposition 4.1 (`∀ A ∈ Q, A* ∈ Qᵀ`) is equivalent to full set
coincidence `{A* | A ∈ Q} = Qᵀ`. -/
theorem prop_4_1_subset_iff_eq {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) :
    (∀ W X Y Z : OneJetObj I M,
        IsCommutingSquare h₁ h₂ W X Y Z → IsCommutingSquare h₂ h₁ W X Y Z) ↔
      (∀ W X Y Z : OneJetObj I M,
        IsCommutingSquare h₁ h₂ W X Y Z ↔ IsCommutingSquare h₂ h₁ W X Y Z) := by
  refine ⟨fun hfwd W X Y Z ↦ ⟨hfwd W X Y Z, fun hrev ↦ ?_⟩, fun heq W X Y Z ↦ (heq W X Y Z).mp⟩
  have hswap : IsCommutingSquare h₁ h₂ W Y X Z := by
    simpa [IsCommutingSquare] using hrev.symm
  simpa [IsCommutingSquare] using (hfwd W Y X Z hswap).symm

end CommutationAndProp41

end

end Papers.arxiv_2112_13887
