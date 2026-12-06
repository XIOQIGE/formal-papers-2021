module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Kumar Tewari, "Fundamental Theorem of
   Projective Geometry over Semirings", arXiv:2108.01918, https://arxiv.org/abs/2108.01918.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2108_01918.SemiringLinearAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith

/-!
# Projectivity in the Classical and Tropical Plane

Formalization of Section 4 of Ayush Kumar Tewari, *Fundamental Theorem of Projective Geometry
over Semirings* (`arXiv:2108.01918`): classical perspectivities and projectivities in
`ℙ K (Fin 3 → K)` (`thm_axiom_ax1`, `thm_uniq_proj`), and tropical pencils, reduced pencils,
perspectivities, projectivities, diagram verifications, and uniqueness up to coaxial equivalence
(`thm_uniq_proj_trop_reduced`, `thm_uniq_proj_trop`, `thm_uniq_proj_trop_sameRay`,
`nonvacuity_thm_uniq_proj_trop`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open scoped LinearAlgebra.Projectivization

/-! ### Classical Perspectivities and Projectivities -/

section ClassicalProjectivities

open Projectivization (joinLine mk_eq_mk_iff mk_rep rep_ne_zero submodule_mk submodule_joinLine
  finrank_submodule finrank_submodule_joinLine_eq_two_iff mem_joinLine_left mem_joinLine_right
  joinLine_le_iff submodule_injective)

/-- A projective line in `ℙ K (Fin 3 → K)`: a projective subspace of vector dimension `2`. -/
@[ext]
structure ProjectiveLine (K : Type*) [Field K] where
  /-- The underlying projective subspace of `ℙ K (Fin 3 → K)`. -/
  subspace : Projectivization.Subspace K (Fin 3 → K)
  /-- The underlying vector subspace is `2`-dimensional. -/
  finrank_eq_two : Module.finrank K (subspace.submodule : Submodule K (Fin 3 → K)) = 2

variable {K : Type*} [Field K]

/-- The pencil of points lying on a projective line `l` in `ℙ K (Fin 3 → K)`. -/
abbrev LinePoints (l : ProjectiveLine K) := {p : ℙ K (Fin 3 → K) // p ∈ l.subspace}

private abbrev LSub (l : ProjectiveLine K) : Submodule K (Fin 3 → K) := l.subspace.submodule
private lemma mem_subspace_iff_submodule_le {L : Projectivization.Subspace K (Fin 3 → K)}
    {p : ℙ K (Fin 3 → K)} : p ∈ L ↔ p.submodule ≤ L.submodule := by
  simpa only [Projectivization.Subspace.submodule.symm_apply_apply L] using
    Submodule.mem_projectivization_iff_submodule_le L.submodule p
private lemma rep_mem_submodule_iff {L : Projectivization.Subspace K (Fin 3 → K)}
    {p : ℙ K (Fin 3 → K)} : p.rep ∈ L.submodule ↔ p ∈ L := by
  rw [Projectivization.Subspace.mem_submodule_iff L (rep_ne_zero p), mk_rep]
private lemma mk_mem_subspace_iff {L : Projectivization.Subspace K (Fin 3 → K)}
    {v : Fin 3 → K} (hv : v ≠ 0) : Projectivization.mk K v hv ∈ L ↔ v ∈ L.submodule :=
  (Projectivization.Subspace.mem_submodule_iff L hv).symm

/-- Canonical equivalence between `ℙ K l.subspace.submodule` and `LinePoints l`. -/
noncomputable def linePointsEquivProj (l : ProjectiveLine K) :
    ℙ K l.subspace.submodule ≃ LinePoints l where
  toFun p := ⟨Projectivization.map (LSub l).subtype (Submodule.injective_subtype _) p, by
    induction p using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk]; exact (mk_mem_subspace_iff _).mpr v.2⟩
  invFun x := Projectivization.mk K ⟨x.1.rep, rep_mem_submodule_iff.mpr x.2⟩
    (fun h ↦ rep_ne_zero x.1 (congr_arg Subtype.val h))
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      have hw : (v : Fin 3 → K) ≠ 0 := fun h ↦ hv (Subtype.ext h)
      have hmap : Projectivization.map (LSub l).subtype (Submodule.injective_subtype _)
          (Projectivization.mk K v hv) = Projectivization.mk K (v : Fin 3 → K) hw :=
        Projectivization.map_mk _ _ _ _
      obtain ⟨a, ha⟩ :=
        (mk_eq_mk_iff _ _ _ _ _).mp (mk_rep (Projectivization.mk K (v : Fin 3 → K) hw))
      refine (mk_eq_mk_iff K _ _ _ _).mpr ⟨a, Subtype.ext ?_⟩
      change ((a • v : LSub l) : Fin 3 → K) = (Projectivization.map (LSub l).subtype
        (Submodule.injective_subtype _) (Projectivization.mk K v hv)).rep
      rw [Units.smul_def, SetLike.val_smul, ← Units.smul_def, hmap, ha]
  right_inv x := Subtype.ext (mk_rep x.1)

/-- The bijection `LinePoints l₁ ≃ LinePoints l₂` induced by a linear isomorphism
`e : l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule`. -/
noncomputable def inducedLineEquiv {l₁ l₂ : ProjectiveLine K}
    (e : l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule) : LinePoints l₁ ≃ LinePoints l₂ :=
  (linePointsEquivProj l₁).symm.trans ((Projectivization.mapEquiv e).trans (linePointsEquivProj l₂))

private lemma linePointsEquivProj_mk (l : ProjectiveLine K) (v : LSub l) (hv : v ≠ 0) :
    (linePointsEquivProj l (Projectivization.mk K v hv) : ℙ K (Fin 3 → K)) =
      Projectivization.mk K (v : Fin 3 → K) (fun h ↦ hv (Subtype.ext h)) := by
  change Projectivization.map (LSub l).subtype (Submodule.injective_subtype _)
    (Projectivization.mk K v hv) = _; rw [Projectivization.map_mk]; rfl
private lemma inducedLineEquiv_apply_mk {l₁ l₂ : ProjectiveLine K} (e : LSub l₁ ≃ₗ[K] LSub l₂)
    (v : LSub l₁) (hv : v ≠ 0) : (inducedLineEquiv e ⟨Projectivization.mk K (v : Fin 3 → K)
      (fun h ↦ hv (Subtype.ext h)), (mk_mem_subspace_iff _).mpr v.2⟩ : ℙ K (Fin 3 → K)) =
      Projectivization.mk K ((e v : LSub l₂) : Fin 3 → K)
        (fun h ↦ hv (e.injective (by rw [map_zero]; exact Subtype.ext h))) := by
  have h1 : (linePointsEquivProj l₁).symm ⟨Projectivization.mk K (v : Fin 3 → K)
      (fun h ↦ hv (Subtype.ext h)), (mk_mem_subspace_iff _).mpr v.2⟩ =
      Projectivization.mk K v hv := (linePointsEquivProj l₁).injective (by
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (linePointsEquivProj_mk l₁ v hv).symm)
  change (linePointsEquivProj l₂
    (Projectivization.mapEquiv e ((linePointsEquivProj l₁).symm _)) : ℙ K (Fin 3 → K)) = _
  rw [h1, Projectivization.mapEquiv_mk, linePointsEquivProj_mk]
private lemma linePoint_eq_mk_rep {l : ProjectiveLine K} (X : LinePoints l) :
    let v : LSub l := ⟨X.1.rep, rep_mem_submodule_iff.mpr X.2⟩
    ∃ hv : v ≠ 0, X = ⟨Projectivization.mk K (v : Fin 3 → K) (fun h ↦ hv (Subtype.ext h)),
      (mk_mem_subspace_iff _).mpr v.2⟩ :=
  ⟨fun h ↦ rep_ne_zero X.1 (congr_arg Subtype.val h), Subtype.ext (mk_rep X.1).symm⟩
private lemma inducedLineEquiv_refl (l : ProjectiveLine K) :
    inducedLineEquiv (LinearEquiv.refl K (LSub l)) = Equiv.refl (LinePoints l) := by
  ext x; simp only [inducedLineEquiv, Equiv.trans_apply, Equiv.refl_apply,
    Projectivization.mapEquiv_refl]
  exact congr_arg Subtype.val ((linePointsEquivProj l).apply_symm_apply x)
private lemma inducedLineEquiv_trans {l₁ l₂ l₃ : ProjectiveLine K} (e₁ : LSub l₁ ≃ₗ[K] LSub l₂)
    (e₂ : LSub l₂ ≃ₗ[K] LSub l₃) :
    inducedLineEquiv (e₁.trans e₂) = (inducedLineEquiv e₁).trans (inducedLineEquiv e₂) := by
  ext x; simp only [inducedLineEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Projectivization.mapEquiv_trans]
private lemma inducedLineEquiv_smul {l₁ l₂ : ProjectiveLine K} (e : LSub l₁ ≃ₗ[K] LSub l₂)
    (c : Kˣ) : inducedLineEquiv (c • e) = inducedLineEquiv e := by
  ext x; obtain ⟨hv, hxv⟩ := linePoint_eq_mk_rep x
  rw [hxv, inducedLineEquiv_apply_mk (c • e) _ hv, inducedLineEquiv_apply_mk e _ hv, mk_eq_mk_iff]
  exact ⟨c, rfl⟩

/-- A classical perspectivity between distinct projective lines `l₁, l₂` in `ℙ K (Fin 3 → K)` with
center `P ∉ l₁ ∪ l₂`: a bijection `f : LinePoints l₁ ≃ LinePoints l₂` with `f X ∈ joinLine P X`. -/
def IsClassicalPerspectivity (l₁ l₂ : ProjectiveLine K) (P : ℙ K (Fin 3 → K))
    (f : LinePoints l₁ ≃ LinePoints l₂) : Prop :=
  l₁ ≠ l₂ ∧ P ∉ l₁.subspace ∧ P ∉ l₂.subspace ∧
    ∀ X : LinePoints l₁, (f X : ℙ K (Fin 3 → K)) ∈ joinLine P X.1
theorem isClassicalPerspectivity_def (l₁ l₂ : ProjectiveLine K) (P : ℙ K (Fin 3 → K))
    (f : LinePoints l₁ ≃ LinePoints l₂) : IsClassicalPerspectivity l₁ l₂ P f =
      (l₁ ≠ l₂ ∧ P ∉ l₁.subspace ∧ P ∉ l₂.subspace ∧
        ∀ X : LinePoints l₁, (f X : ℙ K (Fin 3 → K)) ∈ joinLine P X.1) := by rfl
@[simp] theorem isClassicalPerspectivity_iff {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    {f : LinePoints l₁ ≃ LinePoints l₂} : IsClassicalPerspectivity l₁ l₂ P f ↔
      (l₁ ≠ l₂ ∧ P ∉ l₁.subspace ∧ P ∉ l₂.subspace ∧
        ∀ X : LinePoints l₁, (f X : ℙ K (Fin 3 → K)) ∈ joinLine P X.1) := by rfl

private lemma finrank_plane : Module.finrank K (Fin 3 → K) = 3 := by simp
private lemma isCompl_point_line {l : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    (hP : P ∉ l.subspace) : IsCompl P.submodule (LSub l) := by
  have hdisj : Disjoint P.submodule (LSub l) := by
    rw [Submodule.disjoint_def]; intro x hxP hxl; by_contra hx0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      (by simpa only [Projectivization.submodule_eq] using hxP : x ∈ K ∙ P.rep)
    exact hP ((((mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 a (fun h ↦ hx0 (by simp [h])), rfl⟩).trans
      (mk_rep P)) ▸ (mk_mem_subspace_iff hx0).mpr hxl)
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq P.submodule (LSub l)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_submodule, l.finrank_eq_two] at hadd
  rw [hadd, finrank_plane]
private lemma joinLine_inf_line_unique {l : ProjectiveLine K} {P X Y Z : ℙ K (Fin 3 → K)}
    (hPl : P ∉ l.subspace) (hPX : P ≠ X) (hYl : Y ∈ l.subspace) (hZl : Z ∈ l.subspace)
    (hY : Y ∈ joinLine P X) (hZ : Z ∈ joinLine P X) : Y = Z := by
  let J := (joinLine P X).submodule; let L := LSub l
  have hne : J ≠ L := fun heq ↦ by
    have hPJ : P.submodule ≤ J := mem_subspace_iff_submodule_le.mp (mem_joinLine_left P X)
    rw [heq] at hPJ; exact hPl (mem_subspace_iff_submodule_le.mpr hPJ)
  have hfrJ := finrank_submodule_joinLine_eq_two_iff.mpr hPX
  have hlt : Module.finrank K ↥(J ⊓ L) < 2 := by_contra fun hge ↦ by
    push Not at hge
    have heq := le_antisymm ((Submodule.finrank_mono inf_le_left).trans_eq hfrJ) hge
    exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans hfrJ.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans l.finrank_eq_two.symm)))
  have hYinf : Y.submodule ≤ J ⊓ L :=
    le_inf (mem_subspace_iff_submodule_le.mp hY) (mem_subspace_iff_submodule_le.mp hYl)
  have hZinf : Z.submodule ≤ J ⊓ L :=
    le_inf (mem_subspace_iff_submodule_le.mp hZ) (mem_subspace_iff_submodule_le.mp hZl)
  have hfr1 : Module.finrank K ↥(J ⊓ L) = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt)
    ((finrank_submodule Y).symm.trans_le (Submodule.finrank_mono hYinf))
  exact submodule_injective ((Submodule.eq_of_le_of_finrank_eq hYinf
    ((finrank_submodule Y).trans hfr1.symm)).trans
    (Submodule.eq_of_le_of_finrank_eq hZinf ((finrank_submodule Z).trans hfr1.symm)).symm)

/-- Symmetry of classical perspectivities. -/
theorem IsClassicalPerspectivity.symm {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    {f : LinePoints l₁ ≃ LinePoints l₂} (hf : IsClassicalPerspectivity l₁ l₂ P f) :
    IsClassicalPerspectivity l₂ l₁ P f.symm := by
  rcases hf with ⟨hne, hP1, hP2, hcol⟩; refine ⟨hne.symm, hP2, hP1, fun Y ↦ ?_⟩
  have hY : Y.1 ∈ joinLine P (f.symm Y).1 := by simpa [Equiv.apply_symm_apply] using hcol (f.symm Y)
  have hPY : P ≠ Y.1 := fun h ↦ hP2 (by rw [h]; exact Y.2)
  have hPX : P ≠ (f.symm Y).1 := fun h ↦ hP1 (by rw [h]; exact (f.symm Y).2)
  have heq := Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone
      (joinLine_le_iff.mpr ⟨mem_joinLine_left P _, hY⟩))
    ((finrank_submodule_joinLine_eq_two_iff.mpr hPY).trans
      (finrank_submodule_joinLine_eq_two_iff.mpr hPX).symm)
  rw [mem_subspace_iff_submodule_le, heq]
  exact mem_subspace_iff_submodule_le.mp (mem_joinLine_right P _)

private noncomputable def perspectivityLinearEquiv {l₁ l₂ : ProjectiveLine K}
    {P : ℙ K (Fin 3 → K)} (hP1 : P ∉ l₁.subspace) (hP2 : P ∉ l₂.subspace) :
    LSub l₁ ≃ₗ[K] LSub l₂ := by
  have hC2 := (isCompl_point_line hP2).symm
  let φ := (Submodule.projectionOnto (LSub l₂) P.submodule hC2).comp (LSub l₁).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hbot : (v : Fin 3 → K) ∈ P.submodule ⊓ LSub l₁ :=
      ⟨(Submodule.ker_projectionOnto hC2) ▸ hv, v.2⟩
    rw [(isCompl_point_line hP1).disjoint.eq_bot] at hbot
    exact Subtype.ext ((Submodule.mem_bot K).mp hbot)
  exact (LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hinj).trans (l₁.finrank_eq_two.trans l₂.finrank_eq_two.symm))))
private lemma perspectivityLinearEquiv_isPersp {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    (hne : l₁ ≠ l₂) (hP1 : P ∉ l₁.subspace) (hP2 : P ∉ l₂.subspace) :
    IsClassicalPerspectivity l₁ l₂ P (inducedLineEquiv (perspectivityLinearEquiv hP1 hP2)) := by
  refine ⟨hne, hP1, hP2, fun X ↦ ?_⟩; obtain ⟨hv, hXv⟩ := linePoint_eq_mk_rep X
  rw [hXv, inducedLineEquiv_apply_mk _ _ hv, mk_mem_subspace_iff, submodule_joinLine]
  have hC2 := (isCompl_point_line hP2).symm
  let proj := Submodule.projectionOnto (LSub l₂) P.submodule hC2
  have hker : X.1.rep - (proj X.1.rep : Fin 3 → K) ∈ P.submodule := by
    rw [← Submodule.ker_projectionOnto hC2, LinearMap.mem_ker, map_sub,
      Submodule.projectionOnto_apply_left hC2, sub_self]
  change (proj X.1.rep : Fin 3 → K) ∈ _
  rw [show (proj X.1.rep : Fin 3 → K) = X.1.rep - (X.1.rep - (proj X.1.rep : Fin 3 → K)) by abel]
  refine Submodule.sub_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left hker)
  rw [submodule_mk]; exact Submodule.subset_span rfl

/-- Existence and uniqueness of a classical perspectivity between distinct lines with center
`P ∉ l₁ ∪ l₂`. -/
theorem existsUnique_classicalPerspectivity {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    (hne : l₁ ≠ l₂) (hP1 : P ∉ l₁.subspace) (hP2 : P ∉ l₂.subspace) :
    ∃! f : LinePoints l₁ ≃ LinePoints l₂, IsClassicalPerspectivity l₁ l₂ P f := by
  have h0 := perspectivityLinearEquiv_isPersp hne hP1 hP2
  refine ⟨inducedLineEquiv (perspectivityLinearEquiv hP1 hP2), h0, fun g hg ↦ ?_⟩
  ext X; exact joinLine_inf_line_unique hP2 (fun h ↦ hP1 (h ▸ X.2)) (g X).2
    (inducedLineEquiv (perspectivityLinearEquiv hP1 hP2) X).2 (hg.2.2.2 X) (h0.2.2.2 X)

/-- Every classical perspectivity is induced by a linear isomorphism of the `2`-spaces. -/
theorem IsClassicalPerspectivity.exists_linearEquiv {l₁ l₂ : ProjectiveLine K}
    {P : ℙ K (Fin 3 → K)} {f : LinePoints l₁ ≃ LinePoints l₂}
    (hf : IsClassicalPerspectivity l₁ l₂ P f) :
    ∃ e : l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule, f = inducedLineEquiv e := by
  obtain ⟨_, _, huniq⟩ := existsUnique_classicalPerspectivity hf.1 hf.2.1 hf.2.2.1
  exact ⟨perspectivityLinearEquiv hf.2.1 hf.2.2.1,
    (huniq f hf).trans (huniq _ (perspectivityLinearEquiv_isPersp hf.1 hf.2.1 hf.2.2.1)).symm⟩

private lemma exists_mem_not_mem_of_ne {l₁ l₂ : ProjectiveLine K} (hne : l₁ ≠ l₂) :
    ∃ u : Fin 3 → K, u ∈ LSub l₁ ∧ u ∉ LSub l₂ :=
  IsConcreteLE.not_le_iff_exists.mp fun hle ↦ hne (ProjectiveLine.ext
    (Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq hle (l₁.finrank_eq_two.trans l₂.finrank_eq_two.symm))))
private lemma exists_inter_span {l₁ l₂ : ProjectiveLine K} (hne : l₁ ≠ l₂) :
    ∃ q : Fin 3 → K, q ≠ 0 ∧ q ∈ LSub l₁ ∧ q ∈ LSub l₂ ∧ LSub l₁ ⊓ LSub l₂ = K ∙ q := by
  have hsup : LSub l₁ ⊔ LSub l₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have hlt : 2 < Module.finrank K ↥(LSub l₁ ⊔ LSub l₂) := by_contra fun hle ↦ by
      push Not at hle; exact hne (ProjectiveLine.ext (Projectivization.Subspace.submodule.injective
        ((Submodule.eq_of_le_of_finrank_eq le_sup_left (le_antisymm (Submodule.finrank_mono
          le_sup_left) (hle.trans_eq l₁.finrank_eq_two.symm))).trans
        (Submodule.eq_of_le_of_finrank_eq le_sup_right (le_antisymm (Submodule.finrank_mono
          le_sup_right) (hle.trans_eq l₂.finrank_eq_two.symm))).symm)))
    have := (Submodule.finrank_le (LSub l₁ ⊔ LSub l₂)).trans_eq finrank_plane
    rw [finrank_plane]; omega)
  have hfr : Module.finrank K ↥(LSub l₁ ⊓ LSub l₂) = 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LSub l₁) (LSub l₂)
    rw [hsup, finrank_top, finrank_plane, l₁.finrank_eq_two, l₂.finrank_eq_two] at hadd; omega
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LSub l₁ ⊓ LSub l₂ ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hfr; omega)
  exact ⟨q, hq0, hq.1, hq.2, (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem q (LSub l₁ ⊓ LSub l₂)).mpr hq)
    (by rw [finrank_span_singleton hq0, hfr])).symm⟩
private noncomputable def lineOfLinearIndep {u v : Fin 3 → K}
    (hli : LinearIndependent K ![u, v]) : ProjectiveLine K where
  subspace := (Submodule.span K (Set.range ![u, v])).projectivization
  finrank_eq_two := by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, finrank_span_eq_card hli,
      Fintype.card_fin]
private lemma lineOf_mem {u v : Fin 3 → K} (hli : LinearIndependent K ![u, v]) (i : Fin 2) :
    ![u, v] i ∈ LSub (lineOfLinearIndep hli) := by
  rw [LSub, lineOfLinearIndep, Projectivization.Subspace.submodule.apply_symm_apply]
  exact Submodule.subset_span ⟨i, rfl⟩
private noncomputable def basisOfPair {l : ProjectiveLine K} {u v : Fin 3 → K}
    (hu : u ∈ LSub l) (hv : v ∈ LSub l) (hli : LinearIndependent K ![u, v]) :
    Module.Basis (Fin 2) K (LSub l) :=
  have hli' : LinearIndependent K (![⟨u, hu⟩, ⟨v, hv⟩] : Fin 2 → LSub l) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp hli g
      (by simpa [Fin.sum_univ_two] using congr_arg Subtype.val hg)
  Module.Basis.mk hli' (le_of_eq (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hli').trans (by rw [Fintype.card_fin, l.finrank_eq_two]))).symm)
private lemma comp_basis_equiv_eq {l₁ l₂ l₃ : ProjectiveLine K}
    (b₁ : Module.Basis (Fin 2) K (LSub l₁)) (b₃ : Module.Basis (Fin 2) K (LSub l₃))
    (b₂ : Module.Basis (Fin 2) K (LSub l₂)) (e : LSub l₁ ≃ₗ[K] LSub l₂)
    (h0 : (e (b₁ 0) : Fin 3 → K) = b₂ 0) (h1 : (e (b₁ 1) : Fin 3 → K) = b₂ 1) :
    (b₁.equiv b₃ (Equiv.refl (Fin 2))).trans (b₃.equiv b₂ (Equiv.refl (Fin 2))) = e :=
  LinearEquiv.toLinearMap_injective (b₁.ext fun i ↦ by
    change (b₃.equiv b₂ (Equiv.refl (Fin 2))) ((b₁.equiv b₃ (Equiv.refl (Fin 2))) (b₁ i)) = e (b₁ i)
    rw [b₁.equiv_apply i b₃ (Equiv.refl (Fin 2)), Equiv.refl_apply,
      b₃.equiv_apply i b₂ (Equiv.refl (Fin 2)), Equiv.refl_apply]
    fin_cases i <;> [exact Subtype.ext h0.symm; exact Subtype.ext h1.symm])
private lemma linearIndep_two {u v : Fin 3 → K} (hv : v ≠ 0) (h : ∀ c : K, u ≠ c • v) :
    LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg0 : g 0 = 0 := by_contra fun hne0 ↦ h (-(g 0)⁻¹ * g 1) (by
    rw [neg_mul, neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h0,
      inv_smul_smul₀ hne0])
  rw [hg0, zero_smul, zero_add] at h0
  have hg1 : g 1 = 0 := (smul_eq_zero.mp h0).resolve_right hv
  intro i; fin_cases i <;> assumption
private lemma linearIndep_pair_of_not_mem {L : Submodule K (Fin 3 → K)} {u q : Fin 3 → K}
    (hq0 : q ≠ 0) (hq : q ∈ L) (hu : u ∉ L) : LinearIndependent K ![u, q] :=
  linearIndep_two hq0 fun c hc ↦ hu (hc ▸ L.smul_mem c hq)
private lemma apply_not_mem_left {l₁ l₂ : ProjectiveLine K} (e : LSub l₁ ≃ₗ[K] LSub l₂)
    {q u : Fin 3 → K} (hq1 : q ∈ LSub l₁) (hq2 : q ∈ LSub l₂) (hu1 : u ∈ LSub l₁)
    (hu2 : u ∉ LSub l₂) (hinf : LSub l₁ ⊓ LSub l₂ = K ∙ q) (heq : (e ⟨q, hq1⟩ : Fin 3 → K) = q) :
    (e ⟨u, hu1⟩ : Fin 3 → K) ∉ LSub l₁ := by
  intro heu1; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (e ⟨u, hu1⟩ : Fin 3 → K) ∈ K ∙ q by rw [← hinf]; exact ⟨heu1, (e ⟨u, hu1⟩).2⟩)
  have huq : (⟨u, hu1⟩ : LSub l₁) = c • ⟨q, hq1⟩ :=
    e.injective (Subtype.ext (by rw [map_smul, SetLike.val_smul, heq]; exact hc.symm))
  exact hu2 ((show u = c • q from congr_arg Subtype.val huq) ▸ (LSub l₂).smul_mem c hq2)
private lemma isClassicalPerspectivity_of_fixes_inter {l₁ l₂ : ProjectiveLine K} (hne : l₁ ≠ l₂)
    (e : LSub l₁ ≃ₗ[K] LSub l₂) {q : Fin 3 → K} (hq0 : q ≠ 0) (hq1 : q ∈ LSub l₁)
    (hq2 : q ∈ LSub l₂) (heq : (e ⟨q, hq1⟩ : Fin 3 → K) = q) :
    ∃ P : ℙ K (Fin 3 → K), IsClassicalPerspectivity l₁ l₂ P (inducedLineEquiv e) := by
  obtain ⟨u, hu1, hu2⟩ := exists_mem_not_mem_of_ne hne
  obtain ⟨q₀, hq₀0, _, _, hinf_eq⟩ := exists_inter_span hne
  have hq_span : LSub l₁ ⊓ LSub l₂ = K ∙ q := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem q (LSub l₁ ⊓ LSub l₂)).mpr ⟨hq1, hq2⟩)
    (by rw [finrank_span_singleton hq0, hinf_eq, finrank_span_singleton hq₀0])).symm
  let u' : LSub l₁ := ⟨u, hu1⟩; let q' : LSub l₁ := ⟨q, hq1⟩
  let p : Fin 3 → K := u - (e u' : Fin 3 → K)
  have hp1 : p ∉ LSub l₁ := fun hp ↦ apply_not_mem_left e hq1 hq2 hu1 hu2 hq_span heq
    ((show (e u' : Fin 3 → K) = u - p by simp [p]) ▸ (LSub l₁).sub_mem hu1 hp)
  have hp2 : p ∉ LSub l₂ := fun hp ↦
    hu2 ((show u = p + (e u' : Fin 3 → K) by simp [p]) ▸ (LSub l₂).add_mem hp (e u').2)
  have hp0 : p ≠ 0 := fun h ↦ hp1 (h ▸ (LSub l₁).zero_mem)
  let bas := basisOfPair hu1 hq1 (linearIndep_pair_of_not_mem hq0 hq2 hu2)
  refine ⟨Projectivization.mk K p hp0, hne, fun h ↦ hp1 ((mk_mem_subspace_iff hp0).mp h),
    fun h ↦ hp2 ((mk_mem_subspace_iff hp0).mp h), fun X ↦ ?_⟩
  obtain ⟨hv, hXv⟩ := linePoint_eq_mk_rep X
  let v : LSub l₁ := ⟨X.1.rep, rep_mem_submodule_iff.mpr X.2⟩
  rw [hXv, inducedLineEquiv_apply_mk e v hv, mk_mem_subspace_iff, submodule_joinLine]
  let a := bas.repr v 0; let b := bas.repr v 1
  have hab : a • u' + b • q' = v := by
    simpa [Fin.sum_univ_two, bas, basisOfPair, u', q', a, b] using bas.sum_repr v
  have hev : ((e v : LSub l₂) : Fin 3 → K) = (-a) • p + (v : Fin 3 → K) := by
    have h1 := congr_arg Subtype.val (show e v = a • e u' + b • e q' by
      rw [← hab, map_add, map_smul, map_smul])
    have h2 := congr_arg Subtype.val hab
    simp only [Submodule.coe_add, SetLike.val_smul] at h1 h2
    rw [h1, ← h2, heq]; simp only [p, u', q', smul_sub, neg_smul]; abel
  rw [hev]; refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [submodule_mk]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [submodule_mk]; exact Submodule.subset_span rfl
private lemma persp_basis_fix {l₁ l₂ : ProjectiveLine K} (hne : l₁ ≠ l₂)
    (b₁ : Module.Basis (Fin 2) K (LSub l₁)) (b₂ : Module.Basis (Fin 2) K (LSub l₂)) (i : Fin 2)
    {q : Fin 3 → K} (hq0 : q ≠ 0) (hq1 : q ∈ LSub l₁) (hq2 : q ∈ LSub l₂)
    (hb1 : (b₁ i : Fin 3 → K) = q) (hb2 : (b₂ i : Fin 3 → K) = q) :
    ∃ P, IsClassicalPerspectivity l₁ l₂ P
      (inducedLineEquiv (b₁.equiv b₂ (Equiv.refl (Fin 2)))) :=
  isClassicalPerspectivity_of_fixes_inter hne _ hq0 hq1 hq2 (by
    rw [show (⟨q, hq1⟩ : LSub l₁) = b₁ i from Subtype.ext hb1.symm,
      b₁.equiv_apply i b₂ (Equiv.refl (Fin 2)), Equiv.refl_apply, hb2])

/-- A classical projectivity between projective lines `l₁, l₂` is a finite composition of one or
more classical perspectivities. -/
inductive IsClassicalProjectivity :
    (l₁ l₂ : ProjectiveLine K) → (LinePoints l₁ ≃ LinePoints l₂) → Prop
  | single {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)} {f : LinePoints l₁ ≃ LinePoints l₂} :
      IsClassicalPerspectivity l₁ l₂ P f → IsClassicalProjectivity l₁ l₂ f
  | trans {l₁ l₂ l₃ : ProjectiveLine K} {f : LinePoints l₁ ≃ LinePoints l₂}
      {g : LinePoints l₂ ≃ LinePoints l₃} :
      IsClassicalProjectivity l₁ l₂ f → IsClassicalProjectivity l₂ l₃ g →
      IsClassicalProjectivity l₁ l₃ (f.trans g)

/-- Symmetry of classical projectivities. -/
theorem IsClassicalProjectivity.symm {l₁ l₂ : ProjectiveLine K}
    {f : LinePoints l₁ ≃ LinePoints l₂} (hf : IsClassicalProjectivity l₁ l₂ f) :
    IsClassicalProjectivity l₂ l₁ f.symm := by
  induction hf with | single h => exact .single h.symm | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- Every classical projectivity is induced by a linear isomorphism of the `2`-spaces. -/
theorem IsClassicalProjectivity.exists_linearEquiv {l₁ l₂ : ProjectiveLine K}
    {f : LinePoints l₁ ≃ LinePoints l₂} (hf : IsClassicalProjectivity l₁ l₂ f) :
    ∃ e : l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule, f = inducedLineEquiv e := by
  induction hf with
  | single h => exact h.exists_linearEquiv
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, rfl⟩ := ih₁; obtain ⟨e₂, rfl⟩ := ih₂
    exact ⟨e₁.trans e₂, (inducedLineEquiv_trans e₁ e₂).symm⟩

private lemma persp_comp_two_of_bases {l₁ l₂ l₃ : ProjectiveLine K} (hne13 : l₁ ≠ l₃)
    (hne32 : l₃ ≠ l₂) (b₁ : Module.Basis (Fin 2) K (LSub l₁))
    (b₃ : Module.Basis (Fin 2) K (LSub l₃)) (b₂ : Module.Basis (Fin 2) K (LSub l₂))
    (e : LSub l₁ ≃ₗ[K] LSub l₂) (i₁ i₂ : Fin 2)
    (h1 : (b₁ i₁ : Fin 3 → K) = b₃ i₁) (h2 : (b₃ i₂ : Fin 3 → K) = b₂ i₂)
    (he0 : (e (b₁ 0) : Fin 3 → K) = b₂ 0) (he1 : (e (b₁ 1) : Fin 3 → K) = b₂ 1) :
    ∃ (P₁ P₂ : ℙ K (Fin 3 → K)) (f₁ : LinePoints l₁ ≃ LinePoints l₃)
      (f₂ : LinePoints l₃ ≃ LinePoints l₂), IsClassicalPerspectivity l₁ l₃ P₁ f₁ ∧
      IsClassicalPerspectivity l₃ l₂ P₂ f₂ ∧ inducedLineEquiv e = f₁.trans f₂ := by
  obtain ⟨P₁, hP₁⟩ := persp_basis_fix hne13 b₁ b₃ i₁ (fun h ↦ b₁.ne_zero i₁ (Subtype.ext h))
    (b₁ i₁).2 (h1 ▸ (b₃ i₁).2) rfl h1.symm
  obtain ⟨P₂, hP₂⟩ := persp_basis_fix hne32 b₃ b₂ i₂ (fun h ↦ b₃.ne_zero i₂ (Subtype.ext h))
    (b₃ i₂).2 (h2 ▸ (b₂ i₂).2) rfl h2.symm
  exact ⟨P₁, P₂, _, _, hP₁, hP₂, by
    rw [← inducedLineEquiv_trans, comp_basis_equiv_eq b₁ b₃ b₂ e he0 he1]⟩

/-- Over any field `K`, every single classical perspectivity factors as a composition of two
classical perspectivities. -/
theorem IsClassicalPerspectivity.eq_comp_two {l₁ l₂ : ProjectiveLine K} {P : ℙ K (Fin 3 → K)}
    {f : LinePoints l₁ ≃ LinePoints l₂} (hf : IsClassicalPerspectivity l₁ l₂ P f) :
    ∃ (l₃ : ProjectiveLine K) (P₁ P₂ : ℙ K (Fin 3 → K))
      (f₁ : LinePoints l₁ ≃ LinePoints l₃) (f₂ : LinePoints l₃ ≃ LinePoints l₂),
      IsClassicalPerspectivity l₁ l₃ P₁ f₁ ∧ IsClassicalPerspectivity l₃ l₂ P₂ f₂ ∧
      f = f₁.trans f₂ := by
  obtain ⟨e, rfl⟩ := hf.exists_linearEquiv; rcases hf with ⟨hne, hP1, hP2, hcol⟩
  obtain ⟨q, hq0, hq1, hq2, hinf_eq⟩ := exists_inter_span hne
  let Q₁ : LinePoints l₁ := ⟨Projectivization.mk K q hq0, (mk_mem_subspace_iff hq0).mpr hq1⟩
  have hQ_fix : (inducedLineEquiv e Q₁ : ℙ K (Fin 3 → K)) = Projectivization.mk K q hq0 :=
    joinLine_inf_line_unique hP2 (fun h ↦ hP1 (h ▸ Q₁.2)) (inducedLineEquiv e Q₁).2
      ((mk_mem_subspace_iff hq0).mpr hq2) (hcol Q₁) (mem_joinLine_right P _)
  rw [inducedLineEquiv_apply_mk e ⟨q, hq1⟩ (fun h ↦ hq0 (congr_arg Subtype.val h)),
    mk_eq_mk_iff] at hQ_fix
  obtain ⟨a, ha⟩ := hQ_fix; let e' := a⁻¹ • e
  have he'q : (e' ⟨q, hq1⟩ : Fin 3 → K) = q := by
    change ((a⁻¹ • e ⟨q, hq1⟩ : LSub l₂) : Fin 3 → K) = q
    rw [Units.smul_def, SetLike.val_smul, ← Units.smul_def, ← ha, inv_smul_smul]
  obtain ⟨u, hu1, hu2⟩ := exists_mem_not_mem_of_ne hne
  let v : Fin 3 → K := (e' ⟨u, hu1⟩ : Fin 3 → K); have hv2 : v ∈ LSub l₂ := (e' _).2
  have hv1 : v ∉ LSub l₁ := apply_not_mem_left e' hq1 hq2 hu1 hu2 hinf_eq he'q
  have hli_mid : LinearIndependent K ![u + v, q] := linearIndep_two hq0 fun c hc ↦
    hu2 ((show u = c • q - v by rw [← hc]; abel) ▸ (LSub l₂).sub_mem ((LSub l₂).smul_mem c hq2) hv2)
  let l₃ := lineOfLinearIndep hli_mid
  have huv3 := lineOf_mem hli_mid 0; have hq3 := lineOf_mem hli_mid 1
  have hne13 : l₁ ≠ l₃ := fun h ↦
    hv1 ((show v = (u + v) - u by abel) ▸ (LSub l₁).sub_mem (h ▸ huv3) hu1)
  have hne32 : l₃ ≠ l₂ := fun h ↦
    hu2 ((show u = (u + v) - v by abel) ▸ (LSub l₂).sub_mem (h ▸ huv3) hv2)
  obtain ⟨P₁, P₂, f₁, f₂, h1, h2, hfac⟩ := persp_comp_two_of_bases hne13 hne32
    (basisOfPair hu1 hq1 (linearIndep_pair_of_not_mem hq0 hq2 hu2)) (basisOfPair huv3 hq3 hli_mid)
    (basisOfPair hv2 hq2 (linearIndep_pair_of_not_mem hq0 hq1 hv1)) e' 1 1
    (by simp [basisOfPair]) (by simp [basisOfPair])
    (by simp [basisOfPair, v]) (by simp [basisOfPair, he'q])
  exact ⟨l₃, P₁, P₂, f₁, f₂, h1, h2, (inducedLineEquiv_smul e a⁻¹).symm.trans hfac⟩

private lemma isClassicalProjectivity_inducedLineEquiv_of_ne {l₁ l₂ : ProjectiveLine K}
    (hne : l₁ ≠ l₂) (e : LSub l₁ ≃ₗ[K] LSub l₂) :
    IsClassicalProjectivity l₁ l₂ (inducedLineEquiv e) := by
  obtain ⟨q, hq0, hq1, hq2, hinf_eq⟩ := exists_inter_span hne
  by_cases hfix : (e ⟨q, hq1⟩ : Fin 3 → K) ∈ LSub l₁
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (e ⟨q, hq1⟩ : Fin 3 → K) ∈ K ∙ q by rw [← hinf_eq]; exact ⟨hfix, (e ⟨q, hq1⟩).2⟩)
    have hc0 : c ≠ 0 := fun h ↦ hq0 (congr_arg Subtype.val (e.injective (show e ⟨q, hq1⟩ = e 0 by
      rw [map_zero]; exact Subtype.ext (by rw [← hc, h, zero_smul]; rfl))))
    let cU : Kˣ := Units.mk0 c hc0; let e' := cU⁻¹ • e
    have he'q : (e' ⟨q, hq1⟩ : Fin 3 → K) = q := by
      change ((cU⁻¹ • e ⟨q, hq1⟩ : LSub l₂) : Fin 3 → K) = q
      rw [Units.smul_def, SetLike.val_smul, ← hc, smul_smul]; simp [cU, inv_mul_cancel₀ hc0]
    obtain ⟨P, hP⟩ := isClassicalPerspectivity_of_fixes_inter hne e' hq0 hq1 hq2 he'q
    rw [← inducedLineEquiv_smul e cU⁻¹]; exact .single hP
  · let u' := e.symm ⟨q, hq2⟩; let u : Fin 3 → K := u'; let v : Fin 3 → K := (e ⟨q, hq1⟩).1
    have hu1 : u ∈ LSub l₁ := u'.2; have hv2 : v ∈ LSub l₂ := (e _).2
    have hv1 : v ∉ LSub l₁ := hfix
    have hu2 : u ∉ LSub l₂ := fun hu2' ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show u ∈ K ∙ q by rw [← hinf_eq]; exact ⟨hu1, hu2'⟩)
      have hq_eq : q = c • v := by
        simpa [u', v] using congr_arg Subtype.val (show e u' = c • e ⟨q, hq1⟩ by
          rw [show u' = c • ⟨q, hq1⟩ from Subtype.ext hc.symm, map_smul])
      have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [hq_eq, h, zero_smul])
      exact hv1 ((show v = c⁻¹ • q by rw [hq_eq, inv_smul_smul₀ hc0]) ▸ (LSub l₁).smul_mem c⁻¹ hq1)
    have hv0 : v ≠ 0 := fun h ↦ hv1 (h ▸ (LSub l₁).zero_mem)
    have hli_uv : LinearIndependent K ![u, v] :=
      linearIndep_two hv0 fun c hc ↦ hu2 (hc ▸ (LSub l₂).smul_mem c hv2)
    have hli_qv : LinearIndependent K ![q, v] := linearIndep_two hv0 fun c hc ↦ by
      by_cases hc0 : c = 0
      · exact hq0 (by rw [hc, hc0, zero_smul])
      · exact hv1 ((show v = c⁻¹ • q by rw [hc, inv_smul_smul₀ hc0]) ▸ (LSub l₁).smul_mem c⁻¹ hq1)
    let l₃ := lineOfLinearIndep hli_uv
    have hu3 := lineOf_mem hli_uv 0; have hv3 := lineOf_mem hli_uv 1
    have hne13 : l₁ ≠ l₃ := fun h ↦ hv1 (by rw [h]; exact hv3)
    have hne32 : l₃ ≠ l₂ := fun h ↦ hu2 (by rw [← h]; exact hu3)
    obtain ⟨_, _, _, _, hP₁, hP₂, hfac⟩ := persp_comp_two_of_bases hne13 hne32
      (basisOfPair hu1 hq1 (linearIndep_pair_of_not_mem hq0 hq2 hu2)) (basisOfPair hu3 hv3 hli_uv)
      (basisOfPair hq2 hv2 hli_qv) e 0 1 (by simp [basisOfPair]) (by simp [basisOfPair])
      (by simp [basisOfPair, u, u']) (by simp [basisOfPair, v])
    exact hfac ▸ .trans (.single hP₁) (.single hP₂)
private lemma exists_ne_projectiveLine (l : ProjectiveLine K) :
    ∃ l' : ProjectiveLine K, l ≠ l' := by
  have hne_top : LSub l ≠ ⊤ := fun h ↦ by
    have := l.finrank_eq_two; rw [show l.subspace.submodule = ⊤ from h, finrank_top,
      finrank_plane] at this; omega
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → K, w ∉ LSub l := by_contra fun h ↦
    hne_top (Submodule.eq_top_iff'.mpr (by push Not at h; exact h))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LSub l ≠ ⊥ from fun h ↦ by
    have := l.finrank_eq_two; rw [show l.subspace.submodule = ⊥ from h, finrank_bot] at this; omega)
  have hli := linearIndep_pair_of_not_mem hu0 hu hw
  exact ⟨lineOfLinearIndep hli, fun heq ↦ hw (heq ▸ lineOf_mem hli 0)⟩

/-- Exact algebraic characterization of classical projectivities over an arbitrary field `K`:
a bijection `LinePoints l₁ ≃ LinePoints l₂` is a classical projectivity if and only if it is
induced by a linear isomorphism `l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule`. -/
theorem isClassicalProjectivity_iff_exists_linearEquiv {l₁ l₂ : ProjectiveLine K}
    (f : LinePoints l₁ ≃ LinePoints l₂) : IsClassicalProjectivity l₁ l₂ f ↔
      ∃ e : l₁.subspace.submodule ≃ₗ[K] l₂.subspace.submodule, f = inducedLineEquiv e := by
  refine ⟨IsClassicalProjectivity.exists_linearEquiv, fun ⟨e, hfe⟩ ↦ ?_⟩; subst hfe
  by_cases hne : l₁ ≠ l₂
  · exact isClassicalProjectivity_inducedLineEquiv_of_ne hne e
  · push Not at hne; subst hne; obtain ⟨l₃, hne13⟩ := exists_ne_projectiveLine l₁
    let e₁ := LinearEquiv.ofFinrankEq _ _ (l₁.finrank_eq_two.trans l₃.finrank_eq_two.symm)
    rw [show e = e₁.trans (e₁.symm.trans e) by ext x; simp, inducedLineEquiv_trans]
    exact .trans (isClassicalProjectivity_inducedLineEquiv_of_ne hne13 e₁)
      (isClassicalProjectivity_inducedLineEquiv_of_ne hne13.symm _)

/-- The identity bijection on any projective line is a classical projectivity. -/
theorem isClassicalProjectivity_refl (l : ProjectiveLine K) :
    IsClassicalProjectivity l l (Equiv.refl (LinePoints l)) :=
  (isClassicalProjectivity_iff_exists_linearEquiv _).mpr
    ⟨LinearEquiv.refl K l.subspace.submodule, (inducedLineEquiv_refl l).symm⟩

/-- Over any field `K`, every classical projectivity is a composition of at least two
perspectivities. -/
theorem isClassicalProjectivity_iff_two_or_more {l₁ l₂ : ProjectiveLine K}
    (f : LinePoints l₁ ≃ LinePoints l₂) : IsClassicalProjectivity l₁ l₂ f ↔
      ∃ (l₃ : ProjectiveLine K) (P : ℙ K (Fin 3 → K)) (f₁ : LinePoints l₁ ≃ LinePoints l₃)
        (f₂ : LinePoints l₃ ≃ LinePoints l₂), IsClassicalPerspectivity l₁ l₃ P f₁ ∧
        IsClassicalProjectivity l₃ l₂ f₂ ∧ f = f₁.trans f₂ := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, _, h₁, h₂, h⟩ ↦ h ▸ .trans (.single h₁) h₂⟩
  induction hf with
  | single h => obtain ⟨l₃, P₁, _, f₁, f₂, h₁, h₂, rfl⟩ := h.eq_comp_two
                exact ⟨l₃, P₁, f₁, f₂, h₁, .single h₂, rfl⟩
  | trans _ h₂ ih₁ _ => obtain ⟨l₄, P, f₁, g₁, hP, hg₁, rfl⟩ := ih₁
                        exact ⟨l₄, P, f₁, g₁.trans _, hP, .trans hg₁ h₂, Equiv.trans_assoc _ _ _⟩

private lemma eq_of_rep_smul {l : ProjectiveLine K} {X Y : LinePoints l} {c : K}
    (hc : c ≠ 0) (h : c • Y.1.rep = X.1.rep) : X = Y :=
  Subtype.ext (by rw [← mk_rep X.1, ← mk_rep Y.1, mk_eq_mk_iff]; exact ⟨Units.mk0 c hc, h⟩)
private lemma basis_sum_ne_zero {l : ProjectiveLine K}
    (b : Module.Basis (Fin 2) K (LSub l)) : b 0 + b 1 ≠ 0 :=
  fun h ↦ one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndependent ![1, 1]
    (by simpa [Fin.sum_univ_two] using h) 0)
private lemma inducedLineEquiv_val_of_eq {l₁ l₂ : ProjectiveLine K} (e : LSub l₁ ≃ₗ[K] LSub l₂)
    {v : LSub l₁} (hv : v ≠ 0) {X : LinePoints l₁}
    (hX : X.1 = Projectivization.mk K (v : Fin 3 → K) (fun h ↦ hv (Subtype.ext h))) :
    (inducedLineEquiv e X : ℙ K (Fin 3 → K)) =
      Projectivization.mk K ((e v : LSub l₂) : Fin 3 → K)
        (fun h ↦ hv (e.injective (by rw [map_zero]; exact Subtype.ext h))) := by
  rw [show X = ⟨Projectivization.mk K (v : Fin 3 → K) (fun h ↦ hv (Subtype.ext h)),
    (mk_mem_subspace_iff _).mpr v.2⟩ from Subtype.ext hX, inducedLineEquiv_apply_mk e v hv]
private lemma exists_frame_basis_of_three_distinct {l : ProjectiveLine K}
    {A B C : LinePoints l} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ (b : Module.Basis (Fin 2) K (LSub l)),
      A.1 = Projectivization.mk K (b 0 : Fin 3 → K) (fun h ↦ b.ne_zero 0 (Subtype.ext h)) ∧
      B.1 = Projectivization.mk K (b 1 : Fin 3 → K) (fun h ↦ b.ne_zero 1 (Subtype.ext h)) ∧
      C.1 = Projectivization.mk K ((b 0 + b 1 : LSub l) : Fin 3 → K)
        (fun h ↦ basis_sum_ne_zero b (Subtype.ext h)) := by
  classical
  let a₀ : LSub l := ⟨A.1.rep, rep_mem_submodule_iff.mpr A.2⟩
  let b₀ : LSub l := ⟨B.1.rep, rep_mem_submodule_iff.mpr B.2⟩
  let c₀ : LSub l := ⟨C.1.rep, rep_mem_submodule_iff.mpr C.2⟩
  have hli : LinearIndependent K ![A.1.rep, B.1.rep] := linearIndep_two (rep_ne_zero B.1)
    fun c hc ↦ if hc0 : c = 0 then rep_ne_zero A.1 (by rw [hc, hc0, zero_smul])
      else hAB (eq_of_rep_smul hc0 hc.symm)
  let bas₀ := basisOfPair a₀.2 b₀.2 hli; let α := bas₀.repr c₀ 0; let β := bas₀.repr c₀ 1
  have hc_sum : α • A.1.rep + β • B.1.rep = C.1.rep := by
    simpa [Fin.sum_univ_two, bas₀, basisOfPair, α, β, a₀, b₀, c₀] using
      congr_arg Subtype.val (bas₀.sum_repr c₀)
  have hα : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hc_sum
    exact hBC (eq_of_rep_smul (fun h1 ↦ rep_ne_zero C.1 (by rw [← hc_sum, h1, zero_smul]))
      hc_sum).symm
  have hβ : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, add_zero] at hc_sum; exact hAC (eq_of_rep_smul hα hc_sum).symm
  have hli' : LinearIndependent K ![α • A.1.rep, β • B.1.rep] :=
    linearIndep_two (smul_ne_zero hβ (rep_ne_zero B.1)) fun c hc ↦ by
      have hc0 : c ≠ 0 := fun h0 ↦ smul_ne_zero hα (rep_ne_zero A.1) (by rw [hc, h0, zero_smul])
      exact hAB (eq_of_rep_smul (mul_ne_zero (inv_ne_zero hα) (mul_ne_zero hc0 hβ))
        (by rw [mul_smul, mul_smul, ← hc, inv_smul_smul₀ hα]))
  refine ⟨basisOfPair ((LSub l).smul_mem α a₀.2) ((LSub l).smul_mem β b₀.2) hli', ?_, ?_, ?_⟩
  · rw [← mk_rep A.1, mk_eq_mk_iff]
    exact ⟨Units.mk0 α⁻¹ (inv_ne_zero hα), by simp [basisOfPair, a₀, inv_smul_smul₀ hα]⟩
  · rw [← mk_rep B.1, mk_eq_mk_iff]
    exact ⟨Units.mk0 β⁻¹ (inv_ne_zero hβ), by simp [basisOfPair, b₀, inv_smul_smul₀ hβ]⟩
  · rw [← mk_rep C.1, mk_eq_mk_iff]; exact ⟨1, by simpa [basisOfPair, a₀, b₀] using hc_sum⟩

/-- If a classical projectivity on a projective line `l` leaves three distinct points of `l`
invariant, then it leaves every point of `l` invariant (`axiom:ax1`). -/
theorem thm_axiom_ax1 {l : ProjectiveLine K} {f : LinePoints l ≃ LinePoints l}
    (hf : IsClassicalProjectivity l l f) {A B C : LinePoints l}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : f A = A) (hB : f B = B) (hC : f C = C) : f = Equiv.refl (LinePoints l) := by
  obtain ⟨e, rfl⟩ := hf.exists_linearEquiv
  obtain ⟨b, hAb, hBb, hCb⟩ := exists_frame_basis_of_three_distinct hAB hAC hBC
  have hfix : ∀ (v : LSub l) (hv : v ≠ 0) (X : LinePoints l),
      X.1 = Projectivization.mk K (v : Fin 3 → K) (fun h ↦ hv (Subtype.ext h)) →
      inducedLineEquiv e X = X → ∃ c : Kˣ, e v = (c : K) • v := fun v hv X hXv hX ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff _ _ _ _ _).mp
      ((inducedLineEquiv_val_of_eq e hv hXv).symm.trans ((congr_arg Subtype.val hX).trans hXv))
    exact ⟨c, Subtype.ext hc.symm⟩
  obtain ⟨c₁, hc₁⟩ := hfix (b 0) (b.ne_zero 0) A hAb hA
  obtain ⟨c₂, hc₂⟩ := hfix (b 1) (b.ne_zero 1) B hBb hB
  obtain ⟨c₃, hc₃⟩ := hfix (b 0 + b 1) (basis_sum_ne_zero b) C hCb hC
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![(c₁ : K) - c₃, (c₂ : K) - c₃]
    (by have h1 : (c₁ : K) • b 0 + (c₂ : K) • b 1 = (c₃ : K) • b 0 + (c₃ : K) • b 1 := by
          rw [← hc₁, ← hc₂, ← map_add, hc₃, smul_add]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
        rw [show (c₁ : K) • b 0 - (c₃ : K) • b 0 + ((c₂ : K) • b 1 - (c₃ : K) • b 1) =
          (c₁ : K) • b 0 + (c₂ : K) • b 1 - ((c₃ : K) • b 0 + (c₃ : K) • b 1) by abel, h1]
        exact sub_self _)
  have heq : e = c₃ • LinearEquiv.refl K (LSub l) := LinearEquiv.toLinearMap_injective (b.ext fun i
    ↦ by fin_cases i <;> [change e (b 0) = (c₃ : K) • b 0; change e (b 1) = (c₃ : K) • b 1] <;>
        simp [hc₁, hc₂, sub_eq_zero.mp (hlin 0), sub_eq_zero.mp (hlin 1)])
  rw [heq, inducedLineEquiv_smul, inducedLineEquiv_refl]

/-- Uniqueness part of the fundamental theorem of classical projectivities: two classical
projectivities agreeing on three distinct points are equal. -/
theorem thm_uniq_proj_unique {l₁ l₂ : ProjectiveLine K} {f g : LinePoints l₁ ≃ LinePoints l₂}
    (hf : IsClassicalProjectivity l₁ l₂ f) (hg : IsClassicalProjectivity l₁ l₂ g)
    {A B C : LinePoints l₁} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : f A = g A) (hB : f B = g B) (hC : f C = g C) : f = g := by
  have hid := thm_axiom_ax1 (hf.trans hg.symm) hAB hAC hBC
    (by simp [hA]) (by simp [hB]) (by simp [hC])
  ext x; simpa using congr_arg (fun e : LinePoints l₁ ≃ LinePoints l₁ ↦ g (e x)) hid

/-- Fundamental theorem of classical projectivities (`thm:uniq_proj`): for any two projective lines
`l₁, l₂`, distinct `A, B, C ∈ l₁`, and distinct `A', B', C' ∈ l₂`, there exists a unique classical
projectivity mapping `A ↦ A'`, `B ↦ B'`, and `C ↦ C'`. -/
theorem thm_uniq_proj {l₁ l₂ : ProjectiveLine K}
    {A B C : LinePoints l₁} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {A' B' C' : LinePoints l₂} (hAB' : A' ≠ B') (hAC' : A' ≠ C') (hBC' : B' ≠ C') :
    ∃! f : LinePoints l₁ ≃ LinePoints l₂,
      IsClassicalProjectivity l₁ l₂ f ∧ f A = A' ∧ f B = B' ∧ f C = C' := by
  obtain ⟨b₁, hAb₁, hBb₁, hCb₁⟩ := exists_frame_basis_of_three_distinct hAB hAC hBC
  obtain ⟨b₂, hAb₂, hBb₂, hCb₂⟩ := exists_frame_basis_of_three_distinct hAB' hAC' hBC'
  let e := b₁.equiv b₂ (Equiv.refl (Fin 2))
  have hA : inducedLineEquiv e A = A' := Subtype.ext
    ((inducedLineEquiv_val_of_eq e (b₁.ne_zero 0) hAb₁).trans (by rw [hAb₂]; congr 1; simp [e]))
  have hB : inducedLineEquiv e B = B' := Subtype.ext
    ((inducedLineEquiv_val_of_eq e (b₁.ne_zero 1) hBb₁).trans (by rw [hBb₂]; congr 1; simp [e]))
  have hC : inducedLineEquiv e C = C' := Subtype.ext
    ((inducedLineEquiv_val_of_eq e (basis_sum_ne_zero b₁) hCb₁).trans
      (by rw [hCb₂]; congr 1; simp [e, map_add]))
  have hp := (isClassicalProjectivity_iff_exists_linearEquiv (inducedLineEquiv e)).mpr ⟨e, rfl⟩
  exact ⟨inducedLineEquiv e, ⟨hp, hA, hB, hC⟩, fun g ⟨hg, hgA, hgB, hgC⟩ ↦
    thm_uniq_proj_unique hg hp hAB hAC hBC (hgA.trans hA.symm) (hgB.trans hB.symm)
      (hgC.trans hC.symm)⟩

end ClassicalProjectivities

/-! ### Tropical Open Rays, Pencils, Reduced Pencils, and Compatibility -/

section TropicalPencils

/-- The three open half-rays of a tropical line in `ℝ²`: `negX` in direction `(-1, 0)`, `negY` in
direction `(0, -1)`, and `diag` in direction `(1, 1)`. -/
inductive TropicalRay : Type
  | negX | negY | diag
  deriving DecidableEq

/-- The open half-ray of a tropical line `L` in direction `r` (excluding the vertex). -/
def TropicalLine.openRay (L : TropicalLine) : TropicalRay → Set (ℝ × ℝ)
  | .negX => {p | p.1 < L.vertex.1 ∧ p.2 = L.vertex.2}
  | .negY => {p | p.1 = L.vertex.1 ∧ p.2 < L.vertex.2}
  | .diag => {p | L.vertex.1 < p.1 ∧ p.1 - L.vertex.1 = p.2 - L.vertex.2}
@[simp] theorem TropicalLine.mem_openRay_negX {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.openRay .negX ↔ p.1 < L.vertex.1 ∧ p.2 = L.vertex.2 := by rfl
@[simp] theorem TropicalLine.mem_openRay_negY {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.openRay .negY ↔ p.1 = L.vertex.1 ∧ p.2 < L.vertex.2 := by rfl
@[simp] theorem TropicalLine.mem_openRay_diag {L : TropicalLine} {p : ℝ × ℝ} :
    p ∈ L.openRay .diag ↔ L.vertex.1 < p.1 ∧ p.1 - L.vertex.1 = p.2 - L.vertex.2 := by rfl

/-- Every open half-ray of a tropical line is contained in `L.points`. -/
theorem TropicalLine.openRay_subset_points (L : TropicalLine) (r : TropicalRay) :
    L.openRay r ⊆ L.points := fun _ hp ↦ by
  rw [TropicalLine.mem_points, TropicalLine.mem_westRay, TropicalLine.mem_southRay,
    TropicalLine.mem_neRay]
  cases r <;> [exact Or.inl ⟨le_of_lt hp.1, hp.2⟩; exact Or.inr (Or.inl ⟨hp.1, le_of_lt hp.2⟩);
    exact Or.inr (Or.inr ⟨le_of_lt hp.1, hp.2⟩)]

/-- Distinct open half-rays of a tropical line are disjoint. -/
theorem TropicalLine.openRay_disjoint (L : TropicalLine) {r₁ r₂ : TropicalRay} (h : r₁ ≠ r₂) :
    Disjoint (L.openRay r₁) (L.openRay r₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
  cases r₁ <;> cases r₂ <;> first
    | exact h rfl | (rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩; linarith)

/-- Any two points on the same open half-ray of a tropical line are coaxial. -/
theorem TropicalLine.coaxialPoints_of_mem_openRay {L : TropicalLine} {r : TropicalRay}
    {p q : ℝ × ℝ} (hp : p ∈ L.openRay r) (hq : q ∈ L.openRay r) : CoaxialPoints p q := by
  rw [coaxialPoints_iff]
  cases r <;> [exact Or.inl (hp.2.trans hq.2.symm); exact Or.inr (Or.inl (hp.1.trans hq.1.symm));
    exact Or.inr (Or.inr (by linarith [hp.2, hq.2]))]

/-- Any two points on distinct open half-rays of the same tropical line are non-coaxial. -/
theorem TropicalLine.not_coaxialPoints_of_mem_openRay_ne {L : TropicalLine}
    {r₁ r₂ : TropicalRay} (hne : r₁ ≠ r₂) {p q : ℝ × ℝ}
    (hp : p ∈ L.openRay r₁) (hq : q ∈ L.openRay r₂) : ¬ CoaxialPoints p q := by
  rw [coaxialPoints_iff]; intro hcoax; cases r₁ <;> cases r₂ <;> first
    | exact hne rfl | (rcases hcoax with h | h | h <;> linarith [hp.1, hp.2, hq.1, hq.2])

/-- On a tropical line's open rays, coaxiality detects exact equality of rays. -/
theorem TropicalLine.coaxialPoints_iff_ray_eq {L : TropicalLine} {r₁ r₂ : TropicalRay}
    {p q : ℝ × ℝ} (hp : p ∈ L.openRay r₁) (hq : q ∈ L.openRay r₂) :
    CoaxialPoints p q ↔ r₁ = r₂ :=
  ⟨fun h ↦ by_contra fun hne ↦ L.not_coaxialPoints_of_mem_openRay_ne hne hp hq h,
   by rintro rfl; exact L.coaxialPoints_of_mem_openRay hp hq⟩

/-- A tropical pencil `l(p, q, r)`: a tropical line together with finite sets of points on its
`(1, 1)`, `(-1, 0)`, and `(0, -1)` open half-rays. -/
structure TropicalPencil where
  /-- The underlying tropical line. -/
  line : TropicalLine
  /-- The `p` points on the `(1, 1)` open half-ray. -/
  ptsDiag : Finset (ℝ × ℝ)
  /-- The `q` points on the `(-1, 0)` open half-ray. -/
  ptsNegX : Finset (ℝ × ℝ)
  /-- The `r` points on the `(0, -1)` open half-ray. -/
  ptsNegY : Finset (ℝ × ℝ)
  /-- Every point of `ptsDiag` lies on the `(1, 1)` open half-ray. -/
  mem_diag : ∀ p ∈ ptsDiag, p ∈ line.openRay .diag
  /-- Every point of `ptsNegX` lies on the `(-1, 0)` open half-ray. -/
  mem_negX : ∀ p ∈ ptsNegX, p ∈ line.openRay .negX
  /-- Every point of `ptsNegY` lies on the `(0, -1)` open half-ray. -/
  mem_negY : ∀ p ∈ ptsNegY, p ∈ line.openRay .negY

/-- The finite set of points on ray `r` of a tropical pencil `P`. -/
def TropicalPencil.ptsOnRay (P : TropicalPencil) : TropicalRay → Finset (ℝ × ℝ)
  | .negX => P.ptsNegX | .negY => P.ptsNegY | .diag => P.ptsDiag
theorem TropicalPencil.mem_openRay_of_mem_ptsOnRay (P : TropicalPencil) (r : TropicalRay)
    {p : ℝ × ℝ} (hp : p ∈ P.ptsOnRay r) : p ∈ P.line.openRay r := by
  cases r <;> [exact P.mem_negX p hp; exact P.mem_negY p hp; exact P.mem_diag p hp]
private lemma TropicalPencil.disjoint_ptsOnRay (P : TropicalPencil) (r₁ r₂ : TropicalRay)
    (hne : r₁ ≠ r₂) : Disjoint (P.ptsOnRay r₁) (P.ptsOnRay r₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (P.line.openRay_disjoint hne)
    (P.mem_openRay_of_mem_ptsOnRay r₁ h1) (P.mem_openRay_of_mem_ptsOnRay r₂ h2)

/-- The union of all points in a tropical pencil `l(p, q, r)`. -/
noncomputable def TropicalPencil.allPoints (P : TropicalPencil) : Finset (ℝ × ℝ) := by
  classical exact P.ptsDiag ∪ P.ptsNegX ∪ P.ptsNegY
theorem TropicalPencil.mem_allPoints (P : TropicalPencil) {p : ℝ × ℝ} :
    p ∈ P.allPoints ↔ p ∈ P.ptsDiag ∨ p ∈ P.ptsNegX ∨ p ∈ P.ptsNegY := by
  classical
  change p ∈ P.ptsDiag ∪ P.ptsNegX ∪ P.ptsNegY ↔ _
  simp only [Finset.mem_union, or_assoc]

theorem TropicalPencil.mem_allPoints_of_mem_ptsOnRay (P : TropicalPencil) {r : TropicalRay}
    {p : ℝ × ℝ} (hp : p ∈ P.ptsOnRay r) : p ∈ P.allPoints :=
  P.mem_allPoints.mpr <| by
    cases r <;> [exact Or.inr (Or.inl hp); exact Or.inr (Or.inr hp); exact Or.inl hp]
/-- A tropical pencil `l(p, q, r)` has total cardinality `n = p + q + r`. -/
theorem TropicalPencil.card_allPoints (P : TropicalPencil) :
    P.allPoints.card = P.ptsDiag.card + P.ptsNegX.card + P.ptsNegY.card := by
  classical
  have h1 : Disjoint P.ptsDiag P.ptsNegX := P.disjoint_ptsOnRay .diag .negX (by decide)
  have h2 : Disjoint (P.ptsDiag ∪ P.ptsNegX) P.ptsNegY := Finset.disjoint_union_left.mpr
    ⟨P.disjoint_ptsOnRay .diag .negY (by decide), P.disjoint_ptsOnRay .negX .negY (by decide)⟩
  rw [TropicalPencil.allPoints, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]

/-- A reduced tropical pencil: a tropical line with at most one representative point per ray. -/
structure ReducedTropicalPencil where
  /-- The underlying tropical line. -/
  line : TropicalLine
  /-- Optional representative point on each open half-ray. -/
  rep : TropicalRay → Option (ℝ × ℝ)
  /-- Each chosen representative lies on its corresponding open half-ray. -/
  mem_openRay : ∀ r p, rep r = some p → p ∈ line.openRay r
/-- The finite set of points belonging to a reduced tropical pencil. -/
noncomputable def ReducedTropicalPencil.pointSet (R : ReducedTropicalPencil) : Finset (ℝ × ℝ) := by
  classical exact (R.rep .negX).toFinset ∪ (R.rep .negY).toFinset ∪ (R.rep .diag).toFinset
/-- Any reduced tropical pencil has at most three points. -/
theorem ReducedTropicalPencil.card_pointSet_le_three (R : ReducedTropicalPencil) :
    R.pointSet.card ≤ 3 := by
  classical
  have hle : ∀ o : Option (ℝ × ℝ), o.toFinset.card ≤ 1 := fun o ↦ by cases o <;> simp
  exact (Finset.card_union_le _ _).trans (by
    have := Finset.card_union_le (R.rep .negX).toFinset (R.rep .negY).toFinset
    have := hle (R.rep .negX); have := hle (R.rep .negY); have := hle (R.rep .diag); omega)

/-- A full reduced tropical pencil `l(Ā, B̄, C̄)`: a tropical line with one representative point on
each of its three open half-rays. -/
@[ext]
structure FullReducedTropicalPencil where
  /-- The underlying tropical line. -/
  line : TropicalLine
  /-- The representative point on each open half-ray. -/
  pt : TropicalRay → ℝ × ℝ
  /-- Each representative lies on its open half-ray. -/
  mem_openRay : ∀ r, pt r ∈ line.openRay r
/-- Coercion from a full reduced tropical pencil to a general reduced tropical pencil. -/
def FullReducedTropicalPencil.toReduced (R : FullReducedTropicalPencil) :
    ReducedTropicalPencil where
  line := R.line; rep r := some (R.pt r); mem_openRay r _ h := Option.some.inj h ▸ R.mem_openRay r
/-- Distinct representatives of a full reduced tropical pencil are non-coaxial. -/
theorem FullReducedTropicalPencil.not_coaxial_of_ne (R : FullReducedTropicalPencil)
    {r₁ r₂ : TropicalRay} (hne : r₁ ≠ r₂) : ¬ CoaxialPoints (R.pt r₁) (R.pt r₂) :=
  R.line.not_coaxialPoints_of_mem_openRay_ne hne (R.mem_openRay r₁) (R.mem_openRay r₂)
/-- The three representative points of a full reduced tropical pencil are pairwise distinct. -/
theorem FullReducedTropicalPencil.pt_injective (R : FullReducedTropicalPencil) :
    Function.Injective R.pt := fun _ _ h ↦
  by_contra fun hne ↦ R.not_coaxial_of_ne hne (h ▸ coaxialPoints_refl _)
/-- Construct a `FullReducedTropicalPencil` from a vertex and positive ray distances `(a, b, c)`. -/
def FullReducedTropicalPencil.ofParams (v : ℝ × ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : FullReducedTropicalPencil where
  line := ⟨v⟩
  pt | .negX => (v.1 - a, v.2) | .negY => (v.1, v.2 - b) | .diag => (v.1 + c, v.2 + c)
  mem_openRay r := by cases r <;> simp <;> linarith

/-- A full reduced tropical pencil `R` is a reduction of `P` if it shares the same tropical line
and picks one representative from each open ray of `P`. -/
def TropicalPencil.IsReduction (P : TropicalPencil) (R : FullReducedTropicalPencil) : Prop :=
  R.line = P.line ∧ ∀ r : TropicalRay, R.pt r ∈ P.ptsOnRay r
theorem TropicalPencil.isReduction_def (P : TropicalPencil) (R : FullReducedTropicalPencil) :
    P.IsReduction R = (R.line = P.line ∧ ∀ r : TropicalRay, R.pt r ∈ P.ptsOnRay r) := by rfl
@[simp] theorem TropicalPencil.isReduction_iff {P : TropicalPencil}
    {R : FullReducedTropicalPencil} :
    P.IsReduction R ↔ R.line = P.line ∧ ∀ r : TropicalRay, R.pt r ∈ P.ptsOnRay r := by rfl
/-- Every tropical pencil with nonempty rays admits a full reduced tropical pencil. -/
theorem TropicalPencil.exists_fullReduction (P : TropicalPencil)
    (hdiag : P.ptsDiag.Nonempty) (hnegX : P.ptsNegX.Nonempty) (hnegY : P.ptsNegY.Nonempty) :
    ∃ R : FullReducedTropicalPencil, P.IsReduction R := by
  obtain ⟨c, hc⟩ := hdiag; obtain ⟨a, ha⟩ := hnegX; obtain ⟨b, hb⟩ := hnegY
  exact ⟨⟨P.line, fun | .negX => a | .negY => b | .diag => c,
    fun r ↦ by cases r <;> [exact P.mem_negX a ha; exact P.mem_negY b hb; exact P.mem_diag c hc]⟩,
    rfl, fun r ↦ by cases r <;> assumption⟩
/-- Any two reductions of the same tropical pencil are ray-by-ray coaxial. -/
theorem TropicalPencil.isReduction_coaxial {P : TropicalPencil}
    {R₁ R₂ : FullReducedTropicalPencil} (h₁ : P.IsReduction R₁) (h₂ : P.IsReduction R₂)
    (r : TropicalRay) : CoaxialPoints (R₁.pt r) (R₂.pt r) :=
  P.line.coaxialPoints_of_mem_openRay
    (P.mem_openRay_of_mem_ptsOnRay r (h₁.2 r)) (P.mem_openRay_of_mem_ptsOnRay r (h₂.2 r))

/-- Two tropical pencils are compatible if their underlying tropical lines are non-coaxial and they
have equal point counts on each half-ray. -/
def CompatibleTropicalPencils (P₁ P₂ : TropicalPencil) : Prop :=
  ¬ CoaxialLines P₁.line P₂.line ∧ P₁.ptsDiag.card = P₂.ptsDiag.card ∧
    P₁.ptsNegX.card = P₂.ptsNegX.card ∧ P₁.ptsNegY.card = P₂.ptsNegY.card
theorem compatibleTropicalPencils_def (P₁ P₂ : TropicalPencil) :
    CompatibleTropicalPencils P₁ P₂ = (¬ CoaxialLines P₁.line P₂.line ∧
      P₁.ptsDiag.card = P₂.ptsDiag.card ∧ P₁.ptsNegX.card = P₂.ptsNegX.card ∧
      P₁.ptsNegY.card = P₂.ptsNegY.card) := by rfl
@[simp] theorem compatibleTropicalPencils_iff {P₁ P₂ : TropicalPencil} :
    CompatibleTropicalPencils P₁ P₂ ↔ (¬ CoaxialLines P₁.line P₂.line ∧
      P₁.ptsDiag.card = P₂.ptsDiag.card ∧ P₁.ptsNegX.card = P₂.ptsNegX.card ∧
      P₁.ptsNegY.card = P₂.ptsNegY.card) := by rfl
theorem CompatibleTropicalPencils.symm {P₁ P₂ : TropicalPencil}
    (h : CompatibleTropicalPencils P₁ P₂) : CompatibleTropicalPencils P₂ P₁ :=
  ⟨fun hc ↦ h.1 ((coaxialLines_iff _ _).mpr (coaxialPoints_symm ((coaxialLines_iff _ _).mp hc))),
   h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
end TropicalPencils

/-! ### Tropical Perspectivities, Projectivities, Diagrams, and Uniqueness -/

section TropicalProjectivities

open FullReducedTropicalPencil (ofParams)

/-- A tropical perspectivity between two full reduced tropical pencils `R₁, R₂` with center `P`
and ray bijection `σ`. -/
def IsTropicalPerspectivity (R₁ R₂ : FullReducedTropicalPencil) (P : ℝ × ℝ)
    (σ : Equiv.Perm TropicalRay) : Prop :=
  ¬ CoaxialLines R₁.line R₂.line ∧ P ∉ R₁.line.points ∧ P ∉ R₂.line.points ∧
    ∀ r : TropicalRay, ∃ L : TropicalLine,
      R₁.pt r ∈ L.points ∧ R₂.pt (σ r) ∈ L.points ∧ P ∈ L.points
theorem isTropicalPerspectivity_def (R₁ R₂ : FullReducedTropicalPencil) (P : ℝ × ℝ)
    (σ : Equiv.Perm TropicalRay) : IsTropicalPerspectivity R₁ R₂ P σ =
      (¬ CoaxialLines R₁.line R₂.line ∧ P ∉ R₁.line.points ∧ P ∉ R₂.line.points ∧
        ∀ r : TropicalRay, ∃ L : TropicalLine,
          R₁.pt r ∈ L.points ∧ R₂.pt (σ r) ∈ L.points ∧ P ∈ L.points) := by rfl
@[simp] theorem isTropicalPerspectivity_iff {R₁ R₂ : FullReducedTropicalPencil} {P : ℝ × ℝ}
    {σ : Equiv.Perm TropicalRay} : IsTropicalPerspectivity R₁ R₂ P σ ↔
      (¬ CoaxialLines R₁.line R₂.line ∧ P ∉ R₁.line.points ∧ P ∉ R₂.line.points ∧
        ∀ r : TropicalRay, ∃ L : TropicalLine,
          R₁.pt r ∈ L.points ∧ R₂.pt (σ r) ∈ L.points ∧ P ∈ L.points) := by rfl
/-- Symmetry of tropical perspectivities. -/
theorem IsTropicalPerspectivity.symm {R₁ R₂ : FullReducedTropicalPencil} {P : ℝ × ℝ}
    {σ : Equiv.Perm TropicalRay} (h : IsTropicalPerspectivity R₁ R₂ P σ) :
    IsTropicalPerspectivity R₂ R₁ P σ.symm := by
  rcases h with ⟨hnc, hP1, hP2, hL⟩
  refine ⟨fun hc ↦ hnc ((coaxialLines_iff _ _).mpr
      (coaxialPoints_symm ((coaxialLines_iff _ _).mp hc))), hP2, hP1, fun r ↦ ?_⟩
  obtain ⟨L, h1, h2, hP⟩ := hL (σ.symm r); rw [Equiv.apply_symm_apply] at h2; exact ⟨L, h2, h1, hP⟩

/-- A tropical projectivity between two full reduced tropical pencils `R₁, R₂` with ray bijection
`σ` is a finite composition of one or more tropical perspectivities. -/
inductive IsTropicalProjectivity :
    FullReducedTropicalPencil → FullReducedTropicalPencil → Equiv.Perm TropicalRay → Prop
  | single {R₁ R₂ : FullReducedTropicalPencil} {P : ℝ × ℝ} {σ : Equiv.Perm TropicalRay} :
      IsTropicalPerspectivity R₁ R₂ P σ → IsTropicalProjectivity R₁ R₂ σ
  | trans {R₁ R₂ R₃ : FullReducedTropicalPencil} {σ₁ σ₂ : Equiv.Perm TropicalRay} :
      IsTropicalProjectivity R₁ R₂ σ₁ → IsTropicalProjectivity R₂ R₃ σ₂ →
      IsTropicalProjectivity R₁ R₃ (σ₁.trans σ₂)
/-- Symmetry of tropical projectivities. -/
theorem IsTropicalProjectivity.symm {R₁ R₂ : FullReducedTropicalPencil}
    {σ : Equiv.Perm TropicalRay} (h : IsTropicalProjectivity R₁ R₂ σ) :
    IsTropicalProjectivity R₂ R₁ σ.symm := by
  induction h with | single h => exact .single h.symm | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

private lemma mem_points_west {L : TropicalLine} {p : ℝ × ℝ} (h1 : p.1 ≤ L.vertex.1)
    (h2 : p.2 = L.vertex.2) : p ∈ L.points :=
  (TropicalLine.mem_points).mpr (Or.inl ((TropicalLine.mem_westRay).mpr ⟨h1, h2⟩))
private lemma mem_points_south {L : TropicalLine} {p : ℝ × ℝ} (h1 : p.1 = L.vertex.1)
    (h2 : p.2 ≤ L.vertex.2) : p ∈ L.points :=
  (TropicalLine.mem_points).mpr (Or.inr (Or.inl ((TropicalLine.mem_southRay).mpr ⟨h1, h2⟩)))
private lemma mem_points_ne {L : TropicalLine} {p : ℝ × ℝ} (h1 : L.vertex.1 ≤ p.1)
    (h2 : p.1 - L.vertex.1 = p.2 - L.vertex.2) : p ∈ L.points :=
  (TropicalLine.mem_points).mpr (Or.inr (Or.inr ((TropicalLine.mem_neRay).mpr ⟨h1, h2⟩)))
private lemma not_mem_tropicalLine_of_lt {x y xP yP : ℝ} (hy : yP < y) (hx : xP ≠ x)
    (hd : xP - x ≠ yP - y) : (xP, yP) ∉ (TropicalLine.mk (x, y)).points := by
  rw [TropicalLine.mem_points, TropicalLine.mem_westRay, TropicalLine.mem_southRay,
    TropicalLine.mem_neRay]
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> first | exact hx h | exact hd h | (dsimp at h; linarith)
private lemma persp_swap_negX_diag {x y x' y' a b c a' b' c' xP yP : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : 0 < a') (hb' : 0 < b') (hc' : 0 < c')
    (hy : y < y') (hxP : x + c ≤ xP) (hyP : yP < y - b) (hxP_eq : xP = x' - y' + y)
    (hb_eq : b' = b) (hL3 : (x' - a', y') ∈ (TropicalLine.mk (xP, y + c)).points) :
    IsTropicalPerspectivity (ofParams (x, y) ha hb hc) (ofParams (x', y') ha' hb' hc')
      (xP, yP) (Equiv.swap .negX .diag) := by
  refine ⟨?_, not_mem_tropicalLine_of_lt (by linarith) (by linarith) (by linarith),
    not_mem_tropicalLine_of_lt (by linarith) (by linarith) (by linarith), fun r ↦ ?_⟩
  · rw [coaxialLines_iff, coaxialPoints_iff]
    rintro (h | h | h) <;> dsimp [ofParams] at h <;> linarith
  · cases r
    · rw [Equiv.swap_apply_left]; refine ⟨⟨(xP, y)⟩, mem_points_west ?_ rfl, mem_points_ne ?_ ?_,
        mem_points_south rfl (by linarith)⟩ <;> (dsimp [ofParams]; linarith)
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; refine ⟨⟨(xP, y - b)⟩,
        mem_points_west ?_ rfl, mem_points_ne ?_ ?_, mem_points_south rfl (by linarith)⟩ <;>
        (dsimp [ofParams]; linarith)
    · rw [Equiv.swap_apply_right]
      exact ⟨⟨(xP, y + c)⟩, mem_points_west (by dsimp [ofParams]; linarith) rfl, hL3,
        mem_points_south rfl (by linarith)⟩

/-- Verification of the tropical perspectivity diagram (`fig:trop_perspec`). -/
theorem fig_trop_perspec_isTropicalPerspectivity :
    let R₁ := ofParams (0, 0) (a := 3) (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    let R₂ := ofParams (9, 3) (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num)
    IsTropicalPerspectivity R₁ R₂ (6, -5) (Equiv.swap .negX .diag) := by
  refine persp_swap_negX_diag _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ (mem_points_ne ?_ ?_) <;> norm_num
/-- Verification of the two-step tropical projectivity diagram (`fig:perspectivity`). -/
theorem fig_perspectivity_isTropicalProjectivity :
    let R₁ := ofParams (0, 0) (a := 2) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    let R₂ := ofParams (12, 4) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num)
    IsTropicalProjectivity R₁ R₂ (Equiv.refl TropicalRay) := by
  let R' := ofParams (7, 2) (a := 5) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show Equiv.refl TropicalRay = (Equiv.swap TropicalRay.negX .diag).trans
    (Equiv.swap .negX .diag) by ext r; cases r <;> rfl]
  refine .trans (.single (R₂ := R') (P := (5, -3)) ?_) (.single (P := (10, -3)) ?_) <;>
    (refine persp_swap_negX_diag _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ (mem_points_west ?_ ?_) <;> norm_num)

private lemma moveSwapNegXDiag (x y x' y' : ℝ) {a b c c' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hc' : 0 < c') (hy : y + c < y') (hd : x - y + c < x' - y') :
    ∃ P : ℝ × ℝ, IsTropicalPerspectivity (ofParams (x, y) ha hb hc)
      (ofParams (x', y') hc hb hc') P (Equiv.swap .negX .diag) :=
  ⟨(x' - y' + y, y - b - 1), persp_swap_negX_diag ha hb hc hc hb hc' (by linarith) (by linarith)
    (by linarith) rfl rfl (mem_points_ne (by linarith) (by linarith))⟩
private def reflectLine (L : TropicalLine) : TropicalLine := ⟨(L.vertex.2, L.vertex.1)⟩
private lemma mem_reflectLine_points {L : TropicalLine} {p : ℝ × ℝ} :
    (p.2, p.1) ∈ (reflectLine L).points ↔ p ∈ L.points := by
  simp only [TropicalLine.mem_points, TropicalLine.mem_westRay, TropicalLine.mem_southRay,
    TropicalLine.mem_neRay, reflectLine]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | exact Or.inr (Or.inl ⟨h2, h1⟩) | exact Or.inl ⟨h2, h1⟩ |
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
private def reflectPencil (R : FullReducedTropicalPencil) : FullReducedTropicalPencil where
  line := reflectLine R.line
  pt r := ((R.pt (Equiv.swap .negX .negY r)).2, (R.pt (Equiv.swap .negX .negY r)).1)
  mem_openRay r := by
    cases r with
    | negX => exact ⟨(R.mem_openRay .negY).2, (R.mem_openRay .negY).1⟩
    | negY => exact ⟨(R.mem_openRay .negX).2, (R.mem_openRay .negX).1⟩
    | diag =>
      have h := R.mem_openRay .diag
      rw [TropicalLine.mem_openRay_diag, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      refine ⟨?_, ?_⟩ <;> (dsimp [reflectLine]; linarith [h.1, h.2])
private lemma reflectPencil_involutive (R : FullReducedTropicalPencil) :
    reflectPencil (reflectPencil R) = R := by ext r <;> first | rfl | (cases r <;> rfl)
private lemma isTropicalPerspectivity_reflect {R₁ R₂ : FullReducedTropicalPencil} {P : ℝ × ℝ}
    {σ : Equiv.Perm TropicalRay} (h : IsTropicalPerspectivity R₁ R₂ P σ) :
    IsTropicalPerspectivity (reflectPencil R₁) (reflectPencil R₂) (P.2, P.1)
      (((Equiv.swap TropicalRay.negX .negY).trans σ).trans (Equiv.swap .negX .negY)) := by
  rcases h with ⟨hnc, hP1, hP2, hL⟩
  refine ⟨?_, fun hp ↦ hP1 (mem_reflectLine_points.mp hp),
    fun hp ↦ hP2 (mem_reflectLine_points.mp hp), fun r ↦ ?_⟩
  · rw [coaxialLines_iff, coaxialPoints_iff]
    rintro (h | h | h) <;> exact hnc ((coaxialLines_iff _ _).mpr ((coaxialPoints_iff _ _).mpr
      (by dsimp [reflectPencil, reflectLine] at h; first
        | exact Or.inr (Or.inl h) | exact Or.inl h | exact Or.inr (Or.inr (by linarith)))))
  · obtain ⟨L, h1, h2, hP⟩ := hL (Equiv.swap .negX .negY r)
    refine ⟨reflectLine L, mem_reflectLine_points.mpr h1, ?_, mem_reflectLine_points.mpr hP⟩
    dsimp [reflectPencil, Equiv.trans_apply]; rw [Equiv.swap_apply_self]
    exact mem_reflectLine_points.mpr h2
private lemma isTropicalProjectivity_reflect {R₁ R₂ : FullReducedTropicalPencil}
    {σ : Equiv.Perm TropicalRay} (h : IsTropicalProjectivity R₁ R₂ σ) :
    IsTropicalProjectivity (reflectPencil R₁) (reflectPencil R₂)
      (((Equiv.swap TropicalRay.negX .negY).trans σ).trans (Equiv.swap .negX .negY)) := by
  induction h with
  | single h => exact .single (isTropicalPerspectivity_reflect h)
  | trans _ _ ih₁ ih₂ =>
    rename_i σ₁ σ₂ _ _; rw [show ((Equiv.swap TropicalRay.negX .negY).trans (σ₁.trans σ₂)).trans
        (Equiv.swap .negX .negY) = (((Equiv.swap .negX .negY).trans σ₁).trans
        (Equiv.swap .negX .negY)).trans (((Equiv.swap .negX .negY).trans σ₂).trans
        (Equiv.swap .negX .negY)) by ext r; simp [Equiv.trans_apply]]
    exact .trans ih₁ ih₂
private lemma fullReducedTropicalPencil_eq_ofParams (R : FullReducedTropicalPencil) :
    ∃ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), R = ofParams R.line.vertex ha hb hc := by
  have hx := R.mem_openRay .negX; have hy := R.mem_openRay .negY; have hd := R.mem_openRay .diag
  refine ⟨R.line.vertex.1 - (R.pt .negX).1, R.line.vertex.2 - (R.pt .negY).2,
    (R.pt .diag).1 - R.line.vertex.1, by linarith [hx.1], by linarith [hy.2], by linarith [hd.1],
    by ext r <;> first | rfl | (cases r <;> dsimp [ofParams] <;>
      linarith [hx.1, hx.2, hy.1, hy.2, hd.1, hd.2])⟩
private lemma isTropicalProjectivity_change_vertex_and_a (x₁ y₁ x₂ y₂ : ℝ) {a₁ a₂ b c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb : 0 < b) (hc : 0 < c) :
    IsTropicalProjectivity (ofParams (x₁, y₁) ha₁ hb hc) (ofParams (x₂, y₂) ha₂ hb hc)
      (Equiv.refl TropicalRay) := by
  let Y : ℝ := max y₁ y₂ + c + 1; let X : ℝ := Y + max (x₁ - y₁) (x₂ - y₂) + c + 1
  obtain ⟨_, hP₁⟩ := moveSwapNegXDiag x₁ y₁ X Y ha₁ hb hc (c' := 1) one_pos
    (by linarith [le_max_left y₁ y₂]) (by linarith [le_max_left (x₁ - y₁) (x₂ - y₂)])
  obtain ⟨_, hP₂⟩ := moveSwapNegXDiag x₂ y₂ X Y ha₂ hb hc (c' := 1) one_pos
    (by linarith [le_max_right y₁ y₂]) (by linarith [le_max_right (x₁ - y₁) (x₂ - y₂)])
  rw [show Equiv.refl TropicalRay = (Equiv.swap TropicalRay.negX .diag).trans
    (Equiv.swap .negX .diag).symm by ext r; cases r <;> rfl]
  exact .trans (.single hP₁) (.single hP₂.symm)
private lemma isTropicalProjectivity_change_b (x y : ℝ) {a b₁ b₂ c : ℝ} (ha : 0 < a)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc : 0 < c) : IsTropicalProjectivity (ofParams (x, y) ha hb₁ hc)
      (ofParams (x, y) ha hb₂ hc) (Equiv.refl TropicalRay) := by
  have href := isTropicalProjectivity_reflect
    (isTropicalProjectivity_change_vertex_and_a y x y x hb₁ hb₂ ha hc)
  have hrf : ∀ b (hb : 0 < b), reflectPencil (ofParams (y, x) hb ha hc) =
      ofParams (x, y) ha hb hc := fun _ _ ↦ by ext r <;> first | rfl | (cases r <;> rfl)
  rwa [show (((Equiv.swap TropicalRay.negX .negY).trans (Equiv.refl _)).trans
    (Equiv.swap .negX .negY)) = Equiv.refl TropicalRay by ext r; cases r <;> rfl,
    hrf b₁ hb₁, hrf b₂ hb₂] at href
private lemma isTropicalProjectivity_change_c (x y : ℝ) {a b c₁ c₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : IsTropicalProjectivity (ofParams (x, y) ha hb hc₁)
      (ofParams (x, y) ha hb hc₂) (Equiv.refl TropicalRay) := by
  let M : ℝ := max c₁ c₂; let Y : ℝ := y + M + 1; let X : ℝ := Y + (x - y) + M + 1
  obtain ⟨_, hP₁⟩ := moveSwapNegXDiag x y X Y ha hb hc₁ hc₂
    (by linarith [le_max_left c₁ c₂]) (by linarith [le_max_left c₁ c₂])
  obtain ⟨_, hP₂⟩ := moveSwapNegXDiag x y X Y ha hb hc₂ hc₂
    (by linarith [le_max_right c₁ c₂]) (by linarith [le_max_right c₁ c₂])
  rw [show Equiv.refl TropicalRay = ((Equiv.swap TropicalRay.negX .diag).trans
    (Equiv.refl _)).trans (Equiv.swap .negX .diag).symm by ext r; cases r <;> rfl]
  exact .trans (.trans (.single hP₁)
    (isTropicalProjectivity_change_vertex_and_a X Y X Y hc₁ hc₂ hb hc₂)) (.single hP₂.symm)

/-- Any two full reduced tropical pencils are connected by a tropical projectivity with identity
ray permutation. -/
theorem isTropicalProjectivity_refl_all (R₁ R₂ : FullReducedTropicalPencil) :
    IsTropicalProjectivity R₁ R₂ (Equiv.refl TropicalRay) := by
  obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hR₁⟩ := fullReducedTropicalPencil_eq_ofParams R₁
  obtain ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hR₂⟩ := fullReducedTropicalPencil_eq_ofParams R₂
  rw [hR₁, hR₂]
  exact .trans (.trans (isTropicalProjectivity_change_vertex_and_a R₁.line.vertex.1 R₁.line.vertex.2
      R₂.line.vertex.1 R₂.line.vertex.2 ha₁ ha₂ hb₁ hc₁)
    (isTropicalProjectivity_change_b R₂.line.vertex.1 R₂.line.vertex.2 ha₂ hb₁ hb₂ hc₁))
    (isTropicalProjectivity_change_c R₂.line.vertex.1 R₂.line.vertex.2 ha₂ hb₂ hc₁ hc₂)
private lemma isTropicalProjectivity_swap_negX_diag (R₁ R₂ : FullReducedTropicalPencil) :
    IsTropicalProjectivity R₁ R₂ (Equiv.swap .negX .diag) := by
  obtain ⟨a, b, c, ha, hb, hc, hR₁⟩ := fullReducedTropicalPencil_eq_ofParams R₁; rw [hR₁]
  let Y := R₁.line.vertex.2 + c + 1; let X := Y + (R₁.line.vertex.1 - R₁.line.vertex.2) + c + 1
  obtain ⟨_, hP⟩ := moveSwapNegXDiag R₁.line.vertex.1 R₁.line.vertex.2 X Y ha hb hc one_pos
    (by linarith) (by linarith)
  exact .trans (.single hP) (isTropicalProjectivity_refl_all (ofParams (X, Y) hc hb one_pos) R₂)
private lemma isTropicalProjectivity_swap_negY_diag (R₁ R₂ : FullReducedTropicalPencil) :
    IsTropicalProjectivity R₁ R₂ (Equiv.swap .negY .diag) := by
  have href := isTropicalProjectivity_reflect
    (isTropicalProjectivity_swap_negX_diag (reflectPencil R₁) (reflectPencil R₂))
  rwa [reflectPencil_involutive, reflectPencil_involutive,
    show (((Equiv.swap TropicalRay.negX .negY).trans (Equiv.swap .negX .diag)).trans
      (Equiv.swap .negX .negY)) = Equiv.swap .negY .diag by ext r; cases r <;> rfl] at href

/-- General existence of tropical projectivities: for any two full reduced tropical pencils
`R₁, R₂` and any ray permutation `σ : Equiv.Perm TropicalRay`, there exists a tropical
projectivity from `R₁` to `R₂` realizing `σ`. -/
theorem isTropicalProjectivity_all (R₁ R₂ : FullReducedTropicalPencil)
    (σ : Equiv.Perm TropicalRay) : IsTropicalProjectivity R₁ R₂ σ := by
  let s1 := Equiv.swap TropicalRay.negX .diag; let s2 := Equiv.swap TropicalRay.negY .diag
  have h1 := isTropicalProjectivity_swap_negX_diag R₁ R₁
  have h2 := isTropicalProjectivity_swap_negY_diag R₁ R₁
  have h12 := isTropicalProjectivity_swap_negX_diag R₁ R₂
  have h22 := isTropicalProjectivity_swap_negY_diag R₁ R₂
  have hc : ∀ τ : Equiv.Perm TropicalRay,
      (σ .negX = τ .negX ∧ σ .negY = τ .negY ∧ σ .diag = τ .diag) → σ = τ :=
    fun τ ⟨a, b, c⟩ ↦ by ext r; cases r <;> assumption
  cases hX : σ .negX <;> cases hY : σ .negY <;> cases hD : σ .diag <;> first
    | exact absurd (σ.injective (hX.trans hY.symm)) (by decide)
    | exact absurd (σ.injective (hX.trans hD.symm)) (by decide)
    | exact absurd (σ.injective (hY.trans hD.symm)) (by decide)
    | (rw [hc (Equiv.refl _) ⟨hX, hY, hD⟩]; exact isTropicalProjectivity_refl_all R₁ R₂)
    | (rw [hc s1 ⟨hX, hY, hD⟩]; exact h12) | (rw [hc s2 ⟨hX, hY, hD⟩]; exact h22)
    | (rw [hc (s1.trans s2) ⟨hX, hY, hD⟩]; exact .trans h1 h22)
    | (rw [hc (s2.trans s1) ⟨hX, hY, hD⟩]; exact .trans h2 h12)
    | (rw [hc ((s1.trans s2).trans s1) ⟨hX, hY, hD⟩]; exact .trans (.trans h1 h2) h12)

/-- Specification of three pairs of corresponding points on two tropical lines, one from each
coaxiality class (open ray). -/
def RespectsCorrespondingPairs (R₁ R₂ : FullReducedTropicalPencil)
    (σ : Equiv.Perm TropicalRay) (p₁ q₁ : TropicalRay → ℝ × ℝ) : Prop :=
  ∀ r : TropicalRay, CoaxialPoints (p₁ r) (R₁.pt r) → CoaxialPoints (R₂.pt (σ r)) (q₁ r)
theorem respectsCorrespondingPairs_def (R₁ R₂ : FullReducedTropicalPencil)
    (σ : Equiv.Perm TropicalRay) (p₁ q₁ : TropicalRay → ℝ × ℝ) :
    RespectsCorrespondingPairs R₁ R₂ σ p₁ q₁ = ∀ r : TropicalRay,
      CoaxialPoints (p₁ r) (R₁.pt r) → CoaxialPoints (R₂.pt (σ r)) (q₁ r) := by rfl
@[simp] theorem respectsCorrespondingPairs_iff {R₁ R₂ : FullReducedTropicalPencil}
    {σ : Equiv.Perm TropicalRay} {p₁ q₁ : TropicalRay → ℝ × ℝ} :
    RespectsCorrespondingPairs R₁ R₂ σ p₁ q₁ ↔ ∀ r : TropicalRay,
      CoaxialPoints (p₁ r) (R₁.pt r) → CoaxialPoints (R₂.pt (σ r)) (q₁ r) := by rfl

/-- Reduced-pencil form of the fundamental theorem of tropical projectivities
(`thm:uniq_proj_trop`). -/
theorem thm_uniq_proj_trop_reduced (R₁ R₂ : FullReducedTropicalPencil)
    (τ : Equiv.Perm TropicalRay) : ∃! σ : Equiv.Perm TropicalRay,
      IsTropicalProjectivity R₁ R₂ σ ∧
      ∀ r : TropicalRay, CoaxialPoints (R₂.pt (σ r)) (R₂.pt (τ r)) :=
  ⟨τ, ⟨isTropicalProjectivity_all R₁ R₂ τ, fun _ ↦ coaxialPoints_refl _⟩, fun σ ⟨_, hcoax⟩ ↦ by
    ext r; exact (R₂.line.coaxialPoints_iff_ray_eq (R₂.mem_openRay _) (R₂.mem_openRay _)).mp
      (hcoax r)⟩

/-- Uniqueness up to coaxial equivalence across reductions of compatible tropical pencils. -/
theorem thm_uniq_proj_trop_unique_coaxial {P₁ P₂ : TropicalPencil}
    {R₁ R₁' R₂ R₂' : FullReducedTropicalPencil}
    (hR₁ : P₁.IsReduction R₁) (hR₁' : P₁.IsReduction R₁')
    (hR₂ : P₂.IsReduction R₂) (hR₂' : P₂.IsReduction R₂')
    {σ₁ σ₂ : Equiv.Perm TropicalRay} {A B : TropicalRay → ℝ × ℝ}
    (hA : ∀ r, A r ∈ P₁.line.openRay r) (hB : ∀ r, ∃ s, B r ∈ P₂.line.openRay s)
    (h₁ : RespectsCorrespondingPairs R₁ R₂ σ₁ A B)
    (h₂ : RespectsCorrespondingPairs R₁' R₂' σ₂ A B) :
    σ₁ = σ₂ ∧ ∀ r : TropicalRay, CoaxialPoints (R₂.pt (σ₁ r)) (R₂'.pt (σ₂ r)) := by
  have heq : σ₁ = σ₂ := by
    ext r; obtain ⟨s, hs⟩ := hB r
    exact ((P₂.line.coaxialPoints_iff_ray_eq (P₂.mem_openRay_of_mem_ptsOnRay _ (hR₂.2 _)) hs).mp
      (h₁ r (P₁.line.coaxialPoints_of_mem_openRay (hA r)
        (P₁.mem_openRay_of_mem_ptsOnRay r (hR₁.2 r))))).trans
      ((P₂.line.coaxialPoints_iff_ray_eq (P₂.mem_openRay_of_mem_ptsOnRay _ (hR₂'.2 _)) hs).mp
        (h₂ r (P₁.line.coaxialPoints_of_mem_openRay (hA r)
          (P₁.mem_openRay_of_mem_ptsOnRay r (hR₁'.2 r))))).symm
  exact ⟨heq, fun r ↦ heq ▸ P₂.isReduction_coaxial hR₂ hR₂' (σ₁ r)⟩

private noncomputable def finsetEquivOfCardEqPointing {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset α} (hcard : s₁.card = s₂.card) {a b : α} (ha : a ∈ s₁) (hb : b ∈ s₂) :
    s₁ ≃ s₂ :=
  let hcard' : (s₁.erase a).card = (s₂.erase b).card := by
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hcard]
  let e' : s₁.erase a ≃ s₂.erase b := Finset.equivOfCardEq hcard'
  { toFun := fun x ↦
      if hx : x.1 = a then ⟨b, hb⟩
      else ⟨(e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
        Finset.mem_of_mem_erase (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
    invFun := fun y ↦
      if hy : y.1 = b then ⟨a, ha⟩
      else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
        Finset.mem_of_mem_erase (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
    left_inv := fun x ↦ by
      dsimp only
      by_cases hx : x.1 = a
      · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
      · have hne : (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 ≠ b :=
          Finset.ne_of_mem_erase (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2
        simp only [hx, ↓reduceDIte, hne]
        ext; change (e'.symm (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)).1 = x.1; simp
    right_inv := fun y ↦ by
      dsimp only
      by_cases hy : y.1 = b
      · simp only [hy, ↓reduceDIte]; exact Subtype.ext hy.symm
      · have hne : (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a :=
          Finset.ne_of_mem_erase (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2
        simp only [hy, ↓reduceDIte, hne]
        ext; change (e' (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩)).1 = y.1; simp }

private lemma finsetEquivOfCardEqPointing_apply_left {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset α} (hcard : s₁.card = s₂.card) {a b : α} (ha : a ∈ s₁) (hb : b ∈ s₂) :
    (finsetEquivOfCardEqPointing hcard ha hb ⟨a, ha⟩).1 = b := by
  simp [finsetEquivOfCardEqPointing]

private noncomputable def tropicalPencilRaySumEquiv (P : TropicalPencil)
    (σ : Equiv.Perm TropicalRay) :
    P.allPoints ≃
      (P.ptsOnRay (σ .diag) ⊕ P.ptsOnRay (σ .negX)) ⊕ P.ptsOnRay (σ .negY) := by
  classical
  have hmem : ∀ p ∈ P.allPoints,
      p ∈ P.ptsOnRay (σ .diag) ∨ p ∈ P.ptsOnRay (σ .negX) ∨ p ∈ P.ptsOnRay (σ .negY) := by
    intro p hp
    have hor : ∃ r : TropicalRay, p ∈ P.ptsOnRay r := by
      rcases P.mem_allPoints.mp hp with h | h | h
      · exact ⟨.diag, h⟩
      · exact ⟨.negX, h⟩
      · exact ⟨.negY, h⟩
    rcases hor with ⟨r, hr⟩
    have hsurj : σ.symm r = .diag ∨ σ.symm r = .negX ∨ σ.symm r = .negY := by
      cases σ.symm r <;> simp
    rcases hsurj with h | h | h
    · left; rw [← (Equiv.symm_apply_eq σ).mp h]; exact hr
    · right; left; rw [← (Equiv.symm_apply_eq σ).mp h]; exact hr
    · right; right; rw [← (Equiv.symm_apply_eq σ).mp h]; exact hr
  have hDX : Disjoint (P.ptsOnRay (σ .diag)) (P.ptsOnRay (σ .negX)) :=
    P.disjoint_ptsOnRay _ _ (σ.injective.ne (by decide))
  have hDY : Disjoint (P.ptsOnRay (σ .diag)) (P.ptsOnRay (σ .negY)) :=
    P.disjoint_ptsOnRay _ _ (σ.injective.ne (by decide))
  have hXY : Disjoint (P.ptsOnRay (σ .negX)) (P.ptsOnRay (σ .negY)) :=
    P.disjoint_ptsOnRay _ _ (σ.injective.ne (by decide))
  exact {
    toFun := fun p ↦
      if hd : p.1 ∈ P.ptsOnRay (σ .diag) then Sum.inl (Sum.inl ⟨p.1, hd⟩)
      else if hx : p.1 ∈ P.ptsOnRay (σ .negX) then Sum.inl (Sum.inr ⟨p.1, hx⟩)
      else Sum.inr ⟨p.1, ((hmem p.1 p.2).resolve_left hd).resolve_left hx⟩
    invFun := fun
      | Sum.inl (Sum.inl p) => ⟨p.1, P.mem_allPoints_of_mem_ptsOnRay p.2⟩
      | Sum.inl (Sum.inr p) => ⟨p.1, P.mem_allPoints_of_mem_ptsOnRay p.2⟩
      | Sum.inr p => ⟨p.1, P.mem_allPoints_of_mem_ptsOnRay p.2⟩
    left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
    right_inv := fun s ↦ by
      rcases s with (p | p) | p <;> simp [p.2,
        Finset.disjoint_right.mp hDX, Finset.disjoint_right.mp hDY, Finset.disjoint_right.mp hXY] }

/-- Fundamental theorem of tropical projectivities (`thm:uniq_proj_trop`): given compatible
tropical pencils `P₁, P₂` with nonempty rays (`hdiag₁`, `hnegX₁`, `hnegY₁`) and three
corresponding point pairs `(A r, B r)` with `A r ∈ P₁.line.openRay r` and
`B r ∈ P₂.line.openRay (τ r)`, there exist full reductions `R₁, R₂` and a unique ray permutation
`σ` realized by a tropical projectivity matching `(A, B)` up to coaxiality; whenever ray
cardinalities match along `σ`, `σ` lifts to a ray-mapping bijection `P₁.allPoints ≃ P₂.allPoints`
extending `R₁.pt r ↦ R₂.pt (σ r)`; and all matching reductions agree on `σ` and are ray-by-ray
coaxial. -/
theorem thm_uniq_proj_trop {P₁ P₂ : TropicalPencil}
    (hcompat : CompatibleTropicalPencils P₁ P₂)
    (hdiag₁ : P₁.ptsDiag.Nonempty) (hnegX₁ : P₁.ptsNegX.Nonempty) (hnegY₁ : P₁.ptsNegY.Nonempty)
    (τ : Equiv.Perm TropicalRay) (A B : TropicalRay → ℝ × ℝ)
    (hA : ∀ r, A r ∈ P₁.line.openRay r) (hB : ∀ r, B r ∈ P₂.line.openRay (τ r)) :
    (∃ R₁ R₂ : FullReducedTropicalPencil, ∃ hR₁ : P₁.IsReduction R₁, P₂.IsReduction R₂ ∧
      (∃! σ : Equiv.Perm TropicalRay,
        IsTropicalProjectivity R₁ R₂ σ ∧ RespectsCorrespondingPairs R₁ R₂ σ A B) ∧
      (∀ σ : Equiv.Perm TropicalRay,
        IsTropicalProjectivity R₁ R₂ σ → RespectsCorrespondingPairs R₁ R₂ σ A B →
        (∀ r, (P₁.ptsOnRay r).card = (P₂.ptsOnRay (σ r)).card) →
        ∃ e : P₁.allPoints ≃ P₂.allPoints,
          (∀ r : TropicalRay,
            (e ⟨R₁.pt r, P₁.mem_allPoints_of_mem_ptsOnRay
              ((P₁.isReduction_iff.mp hR₁).2 r)⟩ : ℝ × ℝ) = R₂.pt (σ r)) ∧
          (∀ r : TropicalRay, ∀ p : P₁.allPoints,
            (p : ℝ × ℝ) ∈ P₁.ptsOnRay r → (e p : ℝ × ℝ) ∈ P₂.ptsOnRay (σ r)))) ∧
    (∀ R₁ R₁' R₂ R₂' σ₁ σ₂,
      P₁.IsReduction R₁ → P₁.IsReduction R₁' → P₂.IsReduction R₂ → P₂.IsReduction R₂' →
      RespectsCorrespondingPairs R₁ R₂ σ₁ A B → RespectsCorrespondingPairs R₁' R₂' σ₂ A B →
      σ₁ = σ₂ ∧ ∀ r, CoaxialPoints (R₂.pt (σ₁ r)) (R₂'.pt (σ₂ r))) := by
  classical
  refine ⟨?_, fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    thm_uniq_proj_trop_unique_coaxial h1 h2 h3 h4 hA (fun r ↦ ⟨τ r, hB r⟩) h5 h6⟩
  obtain ⟨R₁, hR₁⟩ := P₁.exists_fullReduction hdiag₁ hnegX₁ hnegY₁
  obtain ⟨R₂, hR₂⟩ := P₂.exists_fullReduction
    (Finset.card_pos.mp (hcompat.2.1 ▸ Finset.card_pos.mpr hdiag₁))
    (Finset.card_pos.mp (hcompat.2.2.1 ▸ Finset.card_pos.mpr hnegX₁))
    (Finset.card_pos.mp (hcompat.2.2.2 ▸ Finset.card_pos.mpr hnegY₁))
  have hrespτ : RespectsCorrespondingPairs R₁ R₂ τ A B := fun r _ ↦
    P₂.line.coaxialPoints_of_mem_openRay (P₂.mem_openRay_of_mem_ptsOnRay _ (hR₂.2 _)) (hB r)
  have huniq : ∀ σ : Equiv.Perm TropicalRay,
      RespectsCorrespondingPairs R₁ R₂ σ A B → σ = τ := fun σ hresp ↦
    (thm_uniq_proj_trop_unique_coaxial hR₁ hR₁ hR₂ hR₂ hA (fun r ↦ ⟨τ r, hB r⟩) hresp hrespτ).1
  refine ⟨R₁, R₂, hR₁, hR₂, ⟨τ, ⟨isTropicalProjectivity_all R₁ R₂ τ, hrespτ⟩,
    fun σ ⟨_, hresp⟩ ↦ huniq σ hresp⟩, fun σ _ _ hcard ↦ ?_⟩
  let eD := finsetEquivOfCardEqPointing (hcard .diag) (hR₁.2 .diag) (hR₂.2 (σ .diag))
  let eX := finsetEquivOfCardEqPointing (hcard .negX) (hR₁.2 .negX) (hR₂.2 (σ .negX))
  let eY := finsetEquivOfCardEqPointing (hcard .negY) (hR₁.2 .negY) (hR₂.2 (σ .negY))
  let e1 : P₁.allPoints ≃ (P₁.ptsOnRay .diag ⊕ P₁.ptsOnRay .negX) ⊕ P₁.ptsOnRay .negY :=
    tropicalPencilRaySumEquiv P₁ (Equiv.refl TropicalRay)
  let e2 := tropicalPencilRaySumEquiv P₂ σ
  let eMid := Equiv.sumCongr (Equiv.sumCongr eD eX) eY
  let e : P₁.allPoints ≃ P₂.allPoints := (e1.trans eMid).trans e2.symm
  refine ⟨e, fun r ↦ ?_, fun r p hp ↦ ?_⟩
  · cases r with
    | diag =>
      have hs : e1 ⟨R₁.pt .diag, P₁.mem_allPoints_of_mem_ptsOnRay
          ((P₁.isReduction_iff.mp hR₁).2 .diag)⟩ =
          Sum.inl (Sum.inl ⟨R₁.pt .diag, (P₁.isReduction_iff.mp hR₁).2 .diag⟩) :=
        e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 ⟨R₁.pt .diag, _⟩)) : ℝ × ℝ) = R₂.pt (σ .diag)
      rw [hs]
      exact finsetEquivOfCardEqPointing_apply_left (hcard .diag) (hR₁.2 .diag) (hR₂.2 (σ .diag))
    | negX =>
      have hs : e1 ⟨R₁.pt .negX, P₁.mem_allPoints_of_mem_ptsOnRay
          ((P₁.isReduction_iff.mp hR₁).2 .negX)⟩ =
          Sum.inl (Sum.inr ⟨R₁.pt .negX, (P₁.isReduction_iff.mp hR₁).2 .negX⟩) :=
        e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 ⟨R₁.pt .negX, _⟩)) : ℝ × ℝ) = R₂.pt (σ .negX)
      rw [hs]
      exact finsetEquivOfCardEqPointing_apply_left (hcard .negX) (hR₁.2 .negX) (hR₂.2 (σ .negX))
    | negY =>
      have hs : e1 ⟨R₁.pt .negY, P₁.mem_allPoints_of_mem_ptsOnRay
          ((P₁.isReduction_iff.mp hR₁).2 .negY)⟩ =
          Sum.inr ⟨R₁.pt .negY, (P₁.isReduction_iff.mp hR₁).2 .negY⟩ :=
        e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 ⟨R₁.pt .negY, _⟩)) : ℝ × ℝ) = R₂.pt (σ .negY)
      rw [hs]
      exact finsetEquivOfCardEqPointing_apply_left (hcard .negY) (hR₁.2 .negY) (hR₂.2 (σ .negY))
  · cases r with
    | diag =>
      have hs : e1 p = Sum.inl (Sum.inl ⟨p.1, hp⟩) := e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 p)) : ℝ × ℝ) ∈ P₂.ptsOnRay (σ .diag)
      rw [hs]; exact (eD ⟨p.1, hp⟩).2
    | negX =>
      have hs : e1 p = Sum.inl (Sum.inr ⟨p.1, hp⟩) := e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 p)) : ℝ × ℝ) ∈ P₂.ptsOnRay (σ .negX)
      rw [hs]; exact (eX ⟨p.1, hp⟩).2
    | negY =>
      have hs : e1 p = Sum.inr ⟨p.1, hp⟩ := e1.eq_symm_apply.mp rfl
      change (e2.symm (eMid (e1 p)) : ℝ × ℝ) ∈ P₂.ptsOnRay (σ .negY)
      rw [hs]; exact (eY ⟨p.1, hp⟩).2

/-- Same-ray specialization of `thm_uniq_proj_trop` (`τ = 1`, matching the proof construction at
`fund_thm_trop_proj.tex:1283`), where compatibility automatically yields the coupled full-pencil
bijection `P₁.allPoints ≃ P₂.allPoints` extending `R₁.pt r ↦ R₂.pt r`. -/
theorem thm_uniq_proj_trop_sameRay {P₁ P₂ : TropicalPencil}
    (hcompat : CompatibleTropicalPencils P₁ P₂)
    (hdiag₁ : P₁.ptsDiag.Nonempty) (hnegX₁ : P₁.ptsNegX.Nonempty) (hnegY₁ : P₁.ptsNegY.Nonempty)
    (A B : TropicalRay → ℝ × ℝ)
    (hA : ∀ r, A r ∈ P₁.line.openRay r) (hB : ∀ r, B r ∈ P₂.line.openRay r) :
    ∃ R₁ R₂ : FullReducedTropicalPencil, ∃ hR₁ : P₁.IsReduction R₁, P₂.IsReduction R₂ ∧
      IsTropicalProjectivity R₁ R₂ (Equiv.refl TropicalRay) ∧
      RespectsCorrespondingPairs R₁ R₂ (Equiv.refl TropicalRay) A B ∧
      (∀ σ : Equiv.Perm TropicalRay,
        IsTropicalProjectivity R₁ R₂ σ →
        RespectsCorrespondingPairs R₁ R₂ σ A B → σ = Equiv.refl TropicalRay) ∧
      (∃ e : P₁.allPoints ≃ P₂.allPoints,
        (∀ r : TropicalRay,
          (e ⟨R₁.pt r, P₁.mem_allPoints_of_mem_ptsOnRay
            ((P₁.isReduction_iff.mp hR₁).2 r)⟩ : ℝ × ℝ) = R₂.pt r) ∧
        (∀ r : TropicalRay, ∀ p : P₁.allPoints,
          (p : ℝ × ℝ) ∈ P₁.ptsOnRay r → (e p : ℝ × ℝ) ∈ P₂.ptsOnRay r)) := by
  classical
  have hmain := thm_uniq_proj_trop hcompat hdiag₁ hnegX₁ hnegY₁ (Equiv.refl TropicalRay) A B hA hB
  rcases hmain.1 with ⟨R₁, R₂, hR₁, hR₂, ⟨σ₀, ⟨hproj₀, hresp₀⟩, huniq₀⟩, hbij⟩
  have hσ₀ : σ₀ = Equiv.refl TropicalRay := by
    refine (huniq₀ (Equiv.refl TropicalRay)
      ⟨isTropicalProjectivity_all R₁ R₂ _, fun r _ ↦ ?_⟩).symm
    exact P₂.line.coaxialPoints_of_mem_openRay (P₂.mem_openRay_of_mem_ptsOnRay r (hR₂.2 r)) (hB r)
  subst hσ₀
  have hcard : ∀ r, (P₁.ptsOnRay r).card = (P₂.ptsOnRay ((Equiv.refl TropicalRay) r)).card := by
    intro r; cases r <;> [exact hcompat.2.2.1; exact hcompat.2.2.2; exact hcompat.2.1]
  obtain ⟨e, heR, heray⟩ := hbij (Equiv.refl TropicalRay) hproj₀ hresp₀ hcard
  exact ⟨R₁, R₂, hR₁, hR₂, hproj₀, hresp₀, fun σ h1 h2 ↦ huniq₀ σ ⟨h1, h2⟩, ⟨e, heR, heray⟩⟩

/-- Non-vacuity witness for `thm_uniq_proj_trop` and `thm_uniq_proj_trop_sameRay` on the two
non-coaxial tropical pencils from `fig:perspectivity` (`(0, 0)` and `(12, 4)`). -/
theorem nonvacuity_thm_uniq_proj_trop :
    ∃ (P₁ P₂ : TropicalPencil) (A B : TropicalRay → ℝ × ℝ),
      CompatibleTropicalPencils P₁ P₂ ∧
      P₁.ptsDiag.Nonempty ∧ P₁.ptsNegX.Nonempty ∧ P₁.ptsNegY.Nonempty ∧
      (∀ r, A r ∈ P₁.line.openRay r) ∧ (∀ r, B r ∈ P₂.line.openRay r) := by
  let L₁ : TropicalLine := ⟨(0, 0)⟩
  let L₂ : TropicalLine := ⟨(12, 4)⟩
  let P₁ : TropicalPencil :=
    { line := L₁
      ptsDiag := {(2, 2)}
      ptsNegX := {(-2, 0)}
      ptsNegY := {(0, -2)}
      mem_diag := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₁]
      mem_negX := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₁]
      mem_negY := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₁] }
  let P₂ : TropicalPencil :=
    { line := L₂
      ptsDiag := {(15, 7)}
      ptsNegX := {(9, 4)}
      ptsNegY := {(12, 2)}
      mem_diag := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₂]
      mem_negX := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₂]
      mem_negY := fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; norm_num [L₂] }
  let A : TropicalRay → ℝ × ℝ | .diag => (2, 2) | .negX => (-2, 0) | .negY => (0, -2)
  let B : TropicalRay → ℝ × ℝ | .diag => (15, 7) | .negX => (9, 4) | .negY => (12, 2)
  refine ⟨P₁, P₂, A, B, ⟨?_, rfl, rfl, rfl⟩, ⟨(2, 2), by simp [P₁]⟩,
    ⟨(-2, 0), by simp [P₁]⟩, ⟨(0, -2), by simp [P₁]⟩, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [coaxialLines_iff, coaxialPoints_iff]; norm_num [L₁, L₂]
  · cases r <;> norm_num [A, P₁, L₁]
  · cases r <;> norm_num [B, P₂, L₂]

end TropicalProjectivities
end Papers.arxiv_2108_01918
