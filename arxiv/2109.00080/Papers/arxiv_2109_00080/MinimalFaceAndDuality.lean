module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080, https://arxiv.org/abs/2109.00080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00080.ImmobileAndReformulation
public import Papers.arxiv_2109_00080.SIPDuality
public import Mathlib.Analysis.Convex.Exposed

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Face Regularization, Explicit Characterization, and One-Step Duality

Formalization of Sections 3.1 and 3.2 under standard Lean axioms: minimal-face regularization
(Eqs. (9)–(10)), generalized Slater condition and strong duality, Theorem 2 (`T3`, Eq. (22))
identifying $\mathbf{F}_{min} = K_{min}(1) = K_{min}(2)$, dual cones $\mathcal{P}^*$,
$\mathcal{K}_0^*$, $\mathbf{K}_0^*$, Erratum 1 (disproof of literal Eq. (19) and sharp conic-hull
repair), one-step strong duality, and face/exposed-face geometry.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace Pointwise

variable {n p : ℕ}

/-! ### Part A: Section 3.1 — Minimal Face Regularization -/

private lemma exists_pos_line_mem_intrinsic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {xStar x : E} (hxStar : xStar ∈ intrinsicInterior ℝ s) (hx : x ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) • xStar - ε • x ∈ s := by
  rcases mem_intrinsicInterior.mp hxStar with ⟨xA, hxA, rfl⟩
  have hmem : ∀ ε : ℝ, (1 + ε) • (xA : E) - ε • x ∈ affineSpan ℝ s := fun ε ↦ by
    have hpt := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ ε
      (AffineSubspace.vsub_mem_direction xA.2 (subset_affineSpan ℝ s hx))) xA.2
    have heq : ε • ((xA : E) -ᵥ x) +ᵥ (xA : E) = (1 + ε) • (xA : E) - ε • x := by
      simp only [vsub_eq_sub, vadd_eq_add, smul_sub, add_smul, one_smul]; abel
    rwa [heq] at hpt
  let f : ℝ → affineSpan ℝ s := fun ε ↦ ⟨(1 + ε) • (xA : E) - ε • x, hmem ε⟩
  have hpre : f ⁻¹' (((↑) : affineSpan ℝ s → E) ⁻¹' s) ∈ nhds (0 : ℝ) :=
    (Continuous.subtype_mk (by fun_prop) hmem).continuousAt.preimage_mem_nhds
      (by convert mem_interior_iff_mem_nhds.mp hxA using 1; ext; simp)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith

private lemma coe_affineSpan_eq_span_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) :
    (affineSpan ℝ (K : Set E) : Set E) = (Submodule.span ℝ (K : Set E) : Set E) := by
  ext x
  refine ⟨fun hx ↦ (affineSpan_le.mpr Submodule.subset_span :
      affineSpan ℝ (K : Set E) ≤ (Submodule.span ℝ (K : Set E)).toAffineSubspace) hx, fun hx ↦ ?_⟩
  have hdir : x ∈ (affineSpan ℝ (K : Set E)).direction := by
    rw [direction_affineSpan]
    exact (Submodule.span_le.mpr fun k hk ↦ by simpa using vsub_mem_vectorSpan ℝ hk K.zero_mem) hx
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ K.zero_mem)

private lemma mem_intrinsicInterior_cone_iff_mem_interior_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : PointedCone ℝ E) (y : Submodule.span ℝ (K : Set E)) :
    (y : E) ∈ intrinsicInterior ℝ (K : Set E) ↔
      y ∈ interior (((↑) : Submodule.span ℝ (K : Set E) → E) ⁻¹' (K : Set E)) := by
  let L := Submodule.span ℝ (K : Set E); let A := affineSpan ℝ (K : Set E)
  have hcoe : (A : Set E) = (L : Set E) := coe_affineSpan_eq_span_cone K
  constructor
  · intro hy; rcases mem_intrinsicInterior.mp hy with ⟨z, hz_int, hz_eq⟩
    rcases isOpen_induced_iff.mp (isOpen_interior (s := ((↑) : A → E) ⁻¹' (K : Set E))) with
      ⟨U, hU_open, hU_eq⟩
    have hU_mem : (y : E) ∈ U := by
      have : z ∈ ((↑) : A → E) ⁻¹' U := hU_eq ▸ hz_int; simpa [hz_eq] using this
    refine mem_interior.mpr ⟨((↑) : L → E) ⁻¹' U, fun w hw ↦ ?_,
      hU_open.preimage continuous_subtype_val, hU_mem⟩
    have hwA : (w : E) ∈ (A : Set E) := hcoe.symm ▸ w.2
    have hw_int : (⟨(w : E), hwA⟩ : A) ∈ interior (((↑) : A → E) ⁻¹' (K : Set E)) :=
      hU_eq.symm ▸ hw
    have hw_mem := interior_subset hw_int; exact hw_mem
  · intro hy
    rcases isOpen_induced_iff.mp (isOpen_interior (s := ((↑) : L → E) ⁻¹' (K : Set E))) with
      ⟨U, hU_open, hU_eq⟩
    have hU_mem : (y : E) ∈ U := show y ∈ ((↑) : L → E) ⁻¹' U from hU_eq ▸ hy
    have hyA : (y : E) ∈ (A : Set E) := hcoe.symm ▸ y.2
    refine mem_intrinsicInterior.mpr ⟨⟨(y : E), hyA⟩, mem_interior.mpr ⟨((↑) : A → E) ⁻¹' U,
      fun w hw ↦ ?_, hU_open.preimage continuous_subtype_val, hU_mem⟩, rfl⟩
    have hwL : (w : E) ∈ (L : Set E) := hcoe ▸ w.2
    have hw_int : (⟨(w : E), hwL⟩ : L) ∈ interior (((↑) : L → E) ⁻¹' (K : Set E)) :=
      hU_eq.symm ▸ hw
    have hw_mem := interior_subset hw_int; exact hw_mem

private lemma exists_strict_subface_of_not_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : PointedCone ℝ E}
    (F : PointedCone.Face C) {DStar : E} (hDStar : DStar ∈ F)
    (hnot : DStar ∉ intrinsicInterior ℝ (F : Set E)) :
    ∃ G : PointedCone.Face C, DStar ∈ G ∧ ∃ D₀ ∈ F, D₀ ∉ G := by
  let Fc : PointedCone ℝ E := F.toPointedCone
  let L : Submodule ℝ E := Submodule.span ℝ (Fc : Set E)
  let F_L : Set L := ((↑) : L → E) ⁻¹' (Fc : Set E)
  let yStar : L := ⟨DStar, Submodule.subset_span hDStar⟩
  have hyStar_not : yStar ∉ interior F_L :=
    fun h ↦ hnot ((mem_intrinsicInterior_cone_iff_mem_interior_span Fc yStar).mpr h)
  rcases (intrinsicInterior_nonempty Fc.convex).mpr ⟨0, Fc.zero_mem⟩ with ⟨D₀, hD₀_int⟩
  have hD₀ : D₀ ∈ Fc := intrinsicInterior_subset hD₀_int
  let y₀ : L := ⟨D₀, Submodule.subset_span hD₀⟩
  have hy₀_int : y₀ ∈ interior F_L :=
    (mem_intrinsicInterior_cone_iff_mem_interior_span Fc y₀).mp hD₀_int
  rcases geometric_hahn_banach_point_open (Fc.convex.linear_preimage L.subtype).interior
      isOpen_interior hyStar_not with ⟨f, hf⟩
  have hy₀_add : ∀ w ∈ F_L, y₀ + w ∈ interior F_L := fun w hw ↦ by
    rcases mem_interior.mp hy₀_int with ⟨V, hVF, hVopen, hy₀V⟩
    exact mem_interior.mpr ⟨(· + w) '' V, by rintro _ ⟨u, hu, rfl⟩; exact Fc.add_mem (hVF hu) hw,
      (Homeomorph.addRight w).isOpenMap V hVopen, ⟨y₀, hy₀V, rfl⟩⟩
  have hy₀_smul : ∀ {δ : ℝ}, 0 < δ → δ • y₀ ∈ interior F_L := fun {δ} hδ ↦ by
    rcases mem_interior.mp hy₀_int with ⟨V, hVF, hVopen, hy₀V⟩
    exact mem_interior.mpr ⟨(δ • ·) '' V,
      by rintro _ ⟨u, hu, rfl⟩; exact Fc.smul_mem hδ.le (hVF hu),
      (Homeomorph.smulOfNeZero δ hδ.ne').isOpenMap V hVopen, ⟨y₀, hy₀V, rfl⟩⟩
  have hf_nn : ∀ w ∈ F_L, 0 ≤ f w := fun w hw ↦ by
    by_contra hneg; push Not at hneg
    set M : ℝ := max 1 ((f y₀ - f yStar + 1) / (-f w))
    have hsep := hf (y₀ + M • w) (hy₀_add (M • w) (Fc.smul_mem (le_trans zero_le_one
      (le_max_left _ _)) hw))
    rw [map_add, map_smul, smul_eq_mul] at hsep
    have hmul : f y₀ - f yStar + 1 ≤ M * (-f w) :=
      (div_le_iff₀ (neg_pos.mpr hneg)).mp (le_max_right _ _)
    linarith
  have hf_star_le : f yStar ≤ 0 := by
    by_contra hpos; push Not at hpos; have hfy₀ : 0 ≤ f y₀ := hf_nn y₀ hD₀
    set δ : ℝ := f yStar / (2 * (f y₀ + 1)); have hδ : 0 < δ := div_pos hpos (by positivity)
    have hsep := hf (δ • y₀) (hy₀_smul hδ); rw [map_smul, smul_eq_mul] at hsep
    have h1 : δ * f y₀ ≤ δ * (f y₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h2 : δ * (f y₀ + 1) = f yStar / 2 := by
      dsimp [δ]; field_simp [show (f y₀ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hf_star : f yStar = 0 := le_antisymm hf_star_le (hf_nn yStar hDStar)
  have hf_y₀_pos : 0 < f y₀ := by linarith [hf y₀ hy₀_int]
  let Gcone : PointedCone ℝ E :=
    { carrier := {D | ∃ hD : D ∈ Fc, f ⟨D, Submodule.subset_span hD⟩ = 0}
      zero_mem' := ⟨Fc.zero_mem, map_zero f⟩
      add_mem' := fun {D₁ D₂} ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩ ↦ ⟨Fc.add_mem h₁ h₂, by
        change f (⟨D₁, Submodule.subset_span h₁⟩ + ⟨D₂, Submodule.subset_span h₂⟩) = 0
        rw [map_add, hf₁, hf₂, add_zero]⟩
      smul_mem' := fun ⟨c, hc⟩ {D} ⟨hD, hfD⟩ ↦ ⟨Fc.smul_mem hc hD, by
        change f (c • ⟨D, Submodule.subset_span hD⟩) = 0; rw [map_smul, hfD, smul_zero]⟩ }
  let G : PointedCone.Face C :=
    { toSubmodule := Gcone
      isFaceOf := ⟨fun _ hD ↦ F.toPointedCone_le hD.1,
        fun {D₁ D₂ a} hD₁ hD₂ ha ⟨hsumF, hsumf⟩ ↦ by
          have h1F : D₁ ∈ Fc := F.isFaceOf.mem_of_smul_add_mem hD₁ hD₂ ha hsumF
          have h2F : D₂ ∈ Fc := F.isFaceOf.mem_of_add_mem_right (C.smul_mem ha.le hD₁) hD₂ hsumF
          have h1nn := hf_nn ⟨D₁, Submodule.subset_span h1F⟩ h1F
          have h2nn := hf_nn ⟨D₂, Submodule.subset_span h2F⟩ h2F
          have hlin : a * f ⟨D₁, Submodule.subset_span h1F⟩ +
              f ⟨D₂, Submodule.subset_span h2F⟩ = 0 := by
            have := hsumf
            change f (a • ⟨D₁, Submodule.subset_span h1F⟩ + ⟨D₂, Submodule.subset_span h2F⟩) = 0
              at this
            rwa [map_add, map_smul, smul_eq_mul] at this
          exact ⟨h1F, by nlinarith⟩⟩ }
  exact ⟨G, ⟨hDStar, hf_star⟩, D₀, hD₀, fun hG ↦ by linarith [hG.2]⟩

/-- The minimal-face regularized primal feasible set coincides with the original feasible set. -/
theorem LinearCoP.conicPrimalFeasible_minimalFace_eq (P : LinearCoP n p) :
    P.conicPrimalFeasible (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) = P.feasibleSet := by
  ext x; simp only [LinearCoP.mem_conicPrimalFeasible_iff, SetLike.mem_coe]
  exact ⟨fun h ↦ P.mem_feasibleSet_iff.mpr (P.minimalFace.toPointedCone_le h),
    fun h ↦ P.constraintImage_subset_minimalFace (P.mem_constraintImage_iff.mpr ⟨x, h, rfl⟩)⟩

/-- Generalized Slater condition for the minimal-face regularization: when $X \neq \emptyset$,
there exists $\bar{x} \in X$ with $\mathcal{A}(\bar{x}) \in \mathrm{relint}\,\mathbf{F}_{min}$. -/
theorem LinearCoP.exists_mem_intrinsicInterior_minimalFace (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) :
    ∃ xBar ∈ P.feasibleSet,
      P.eval xBar ∈ intrinsicInterior ℝ (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) := by
  rcases (intrinsicInterior_nonempty P.convex_feasibleSet).mpr hX with ⟨xStar, hxStar⟩
  have hxStar_mem : xStar ∈ P.feasibleSet := intrinsicInterior_subset hxStar
  have hDStar : P.eval xStar ∈ P.minimalFace :=
    P.constraintImage_subset_minimalFace (P.mem_constraintImage_iff.mpr ⟨xStar, hxStar_mem, rfl⟩)
  refine ⟨xStar, hxStar_mem, ?_⟩; by_contra hnot_int
  rcases exists_strict_subface_of_not_mem_intrinsicInterior P.minimalFace hDStar hnot_int with
    ⟨G, hDStarG, D₀, hD₀, hD₀_notG⟩
  have himg_sub : P.constraintImage ⊆ (G : Set (Matrix.SymmFrobenius (Fin p))) := fun D hD ↦ by
    rcases P.mem_constraintImage_iff.mp hD with ⟨x, hx, rfl⟩
    rcases exists_pos_line_mem_intrinsic hxStar hx with ⟨ε, hε, hz⟩
    have heval_z : P.eval ((1 + ε) • xStar - ε • x) =
        (1 + ε) • P.eval xStar + (-ε) • P.eval x := by
      rw [show (1 + ε) • xStar - ε • x = (1 + ε) • xStar + (-ε) • x by simp [sub_eq_add_neg]]
      exact P.eval_add_smul xStar x (1 + ε) (-ε) (by ring)
    have hcomb : ε • P.eval x + P.eval ((1 + ε) • xStar - ε • x) = (1 + ε) • P.eval xStar := by
      rw [heval_z, neg_smul]; abel
    exact G.isFaceOf.mem_of_smul_add_mem (P.mem_feasibleSet_iff.mp hx)
      (P.mem_feasibleSet_iff.mp hz) hε (hcomb ▸ G.toPointedCone.smul_mem (by linarith) hDStarG)
  exact hD₀_notG (P.minimalFace_le himg_sub hD₀)

/-- Strong duality and dual attainment for the minimal-face conic primal-dual pair. -/
theorem LinearCoP.minimalFace_strong_duality (P : LinearCoP n p) (hX : P.feasibleSet.Nonempty) :
    P.conicDualVal (ProperCone.innerDual
        (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) =
      P.conicPrimalVal (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) ∧
    (⊥ < P.conicPrimalVal (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) →
      ∃ U ∈ P.conicDualFeasible (ProperCone.innerDual
          (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) :
          Set (Matrix.SymmFrobenius (Fin p))),
        (P.conicDualObj U : EReal) =
          P.conicPrimalVal (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p)))) := by
  rcases P.exists_mem_intrinsicInterior_minimalFace hX with ⟨xBar, _, hxBar⟩
  exact P.strong_duality_of_mem_intrinsicInterior P.minimalFace.toPointedCone hxBar

/-! ### Part B: Section 3.2 — Explicit Description of $\mathbf{F}_{min}$ (Theorem 2) -/

/-- The active index set $M(t) := \{k \in P : (\mathcal{A}(x) t)_k = 0 \ \forall x \in X\}$. -/
noncomputable def LinearCoP.zeroMulVecIndices (P : LinearCoP n p) (t : Fin p → ℝ) :
    Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun k ↦ ∀ x ∈ P.feasibleSet, ((P.eval x).toMatrix.mulVec t) k = 0
lemma LinearCoP.zeroMulVecIndices_def (P : LinearCoP n p) (t : Fin p → ℝ) :
    P.zeroMulVecIndices t = by
      classical
      exact Finset.univ.filter fun k ↦
        ∀ x ∈ P.feasibleSet, ((P.eval x).toMatrix.mulVec t) k = 0 := by rfl
@[simp] lemma LinearCoP.mem_zeroMulVecIndices_iff (P : LinearCoP n p) {t : Fin p → ℝ} {k : Fin p} :
    k ∈ P.zeroMulVecIndices t ↔ ∀ x ∈ P.feasibleSet, ((P.eval x).toMatrix.mulVec t) k = 0 := by
  classical simp [LinearCoP.zeroMulVecIndices_def]

/-- For every immobile index $t \in T_{im}$, its positive support $P_+(t)$ lies in $M(t)$. -/
lemma LinearCoP.posSupport_subset_zeroMulVecIndices (P : LinearCoP n p) {t : Fin p → ℝ}
    (ht : t ∈ P.immobileIndices) : posSupport t ⊆ P.zeroMulVecIndices t := fun k hk ↦
  P.mem_zeroMulVecIndices_iff.mpr fun x hx ↦
    (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
      (mem_simplexSet_iff.mp (P.mem_immobileIndices_iff.mp ht).1).1
      ((P.mem_immobileIndices_iff.mp ht).2 x hx)).2 k hk

/-- The cone $K_{min}(1) := \{D \in \mathcal{COP}^p : (D t)_k = 0 \ \forall t \in W,\ \forall
k \in M(t)\}$. -/
def LinearCoP.coneKmin1 (P : LinearCoP n p) : Set (Matrix.SymmFrobenius (Fin p)) :=
  {D ∈ copositiveCone (Fin p) |
    ∀ t ∈ P.immobileVertices, ∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0}
lemma LinearCoP.coneKmin1_def (P : LinearCoP n p) :
    P.coneKmin1 = {D ∈ copositiveCone (Fin p) |
      ∀ t ∈ P.immobileVertices, ∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0} := by rfl
@[simp] lemma LinearCoP.mem_coneKmin1_iff (P : LinearCoP n p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ P.coneKmin1 ↔ D ∈ copositiveCone (Fin p) ∧
      ∀ t ∈ P.immobileVertices, ∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0 := by rfl

/-- The cone $K_{min}(2) := \{D \in \mathcal{COP}^p : (D t)_k = 0 \ \forall k \in M(t),\
(D t)_k \ge 0 \ \forall k \notin M(t),\ \forall t \in W\}$. -/
def LinearCoP.coneKmin2 (P : LinearCoP n p) : Set (Matrix.SymmFrobenius (Fin p)) :=
  {D ∈ copositiveCone (Fin p) |
    ∀ t ∈ P.immobileVertices,
      (∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0) ∧
      (∀ k, k ∉ P.zeroMulVecIndices t → 0 ≤ (D.toMatrix.mulVec t) k)}
lemma LinearCoP.coneKmin2_def (P : LinearCoP n p) :
    P.coneKmin2 = {D ∈ copositiveCone (Fin p) |
      ∀ t ∈ P.immobileVertices,
        (∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0) ∧
        (∀ k, k ∉ P.zeroMulVecIndices t → 0 ≤ (D.toMatrix.mulVec t) k)} := by rfl
@[simp] lemma LinearCoP.mem_coneKmin2_iff (P : LinearCoP n p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ P.coneKmin2 ↔ D ∈ copositiveCone (Fin p) ∧
      ∀ t ∈ P.immobileVertices,
        (∀ k ∈ P.zeroMulVecIndices t, (D.toMatrix.mulVec t) k = 0) ∧
        (∀ k, k ∉ P.zeroMulVecIndices t → 0 ≤ (D.toMatrix.mulVec t) k) := by rfl

private lemma quadForm_eq_zero_of_mem_coneKmin1 (P : LinearCoP n p) (hX : P.feasibleSet.Nonempty)
    {D : Matrix.SymmFrobenius (Fin p)} (hD : D ∈ P.coneKmin1) {t : Fin p → ℝ}
    (ht : t ∈ P.immobileVertices) : quadForm D t = 0 := by
  have htim := P.immobileVertices_subset_immobileIndices hX t ht
  have ht_nn := (mem_simplexSet_iff.mp (P.mem_immobileIndices_iff.mp htim).1).1
  rw [quadForm_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k ∈ posSupport t
  · rw [hD.2 t ht k (P.posSupport_subset_zeroMulVecIndices htim hk), mul_zero]
  · rw [le_antisymm (not_lt.mp (by simpa using hk)) (ht_nn k), zero_mul]

/-- Explicit description of the minimal face $\mathbf{F}_{min}$ in terms of the vertices $W$ of
$\mathrm{conv}\, T_{im}$ and the active index sets $M(t)$:
$\mathbf{F}_{min} = K_{min}(1) = K_{min}(2)$. -/
theorem LinearCoP.theorem2_minimalFace_eq_Kmin1_and_Kmin2 (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) :
    (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) = P.coneKmin1 ∧
    (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) = P.coneKmin2 := by
  classical
  have hK12 : P.coneKmin1 = P.coneKmin2 := by
    ext D; simp only [P.mem_coneKmin1_iff, P.mem_coneKmin2_iff]
    refine ⟨fun ⟨hDcop, hDz⟩ ↦ ⟨hDcop, fun t ht ↦ ⟨hDz t ht, fun k _ ↦ ?_⟩⟩,
      fun ⟨hDcop, hD⟩ ↦ ⟨hDcop, fun t ht ↦ (hD t ht).1⟩⟩
    have htim := P.immobileVertices_subset_immobileIndices hX t ht
    exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hDcop
      (mem_simplexSet_iff.mp (P.mem_immobileIndices_iff.mp htim).1).1
      (quadForm_eq_zero_of_mem_coneKmin1 P hX ⟨hDcop, hDz⟩ ht)).1 k
  suffices hF1 : (P.minimalFace : Set _) = P.coneKmin1 from ⟨hF1, hF1.trans hK12⟩
  by_cases hEmpty : P.immobileIndices = ∅
  · have hW_empty : P.immobileVertices = ∅ := Finset.eq_empty_of_forall_notMem fun t ht ↦ by
      have := P.immobileVertices_subset_immobileIndices hX t ht; simp [hEmpty] at this
    rw [show P.coneKmin1 = (copositiveCone (Fin p) : Set _) by
      ext D; simp [P.mem_coneKmin1_iff, hW_empty]]
    have hS := (P.hasSlater_iff_immobileIndices_eq_empty hX).mpr hEmpty
    rw [P.hasSlater_def] at hS; rcases hS with ⟨xBar, hxBar_int⟩
    have hEval_F : P.eval xBar ∈ P.minimalFace := P.constraintImage_subset_minimalFace
      (P.mem_constraintImage_iff.mpr ⟨xBar, P.mem_feasibleSet_iff.mpr (interior_subset hxBar_int),
        rfl⟩)
    refine Subset.antisymm (fun _ hD ↦ P.minimalFace.toPointedCone_le hD) fun D hD ↦ ?_
    have hpre : (fun ε : ℝ ↦ P.eval xBar - ε • D) ⁻¹'
        (copositiveCone (Fin p) : Set _) ∈ nhds (0 : ℝ) :=
      (Continuous.sub continuous_const (continuous_id.smul continuous_const)).continuousAt
        |>.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hxBar_int)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
    set ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ
    have hsub_cop : P.eval xBar - ε • D ∈ copositivePointedCone p := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp [ε]; linarith
    have hsum : ε • D + (P.eval xBar - ε • D) = P.eval xBar := add_sub_cancel _ _
    exact P.minimalFace.isFaceOf.mem_of_smul_add_mem hD hsub_cop hε (by rwa [hsum])
  · have hTim : P.immobileIndices.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hWne : P.immobileVertices.Nonempty := P.immobileVertices_nonempty hX hTim
    have hWT : ∀ τ ∈ P.immobileVertices, τ ∈ simplexSet p := fun τ hτ ↦
      (P.mem_immobileIndices_iff.mp (P.immobileVertices_subset_immobileIndices hX τ hτ)).1
    refine Subset.antisymm ?_ ?_
    · let K1cone : PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) :=
        { carrier := P.coneKmin1
          zero_mem' := ⟨(copositiveCone (Fin p)).zero_mem, fun _ _ _ _ ↦ by simp⟩
          add_mem' := fun {D₁ D₂} h₁ h₂ ↦ ⟨(copositiveCone (Fin p)).add_mem h₁.1 h₂.1,
            fun t ht k hk ↦ by
              rw [map_add, Matrix.add_mulVec, Pi.add_apply, h₁.2 t ht k hk, h₂.2 t ht k hk,
                add_zero]⟩
          smul_mem' := fun ⟨c, hc⟩ {D} hD ↦ ⟨(copositiveCone (Fin p)).toPointedCone.smul_mem hc
            hD.1, fun t ht k hk ↦ by
              change (((c : ℝ) • D).toMatrix.mulVec t) k = 0
              rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hD.2 t ht k hk,
                mul_zero]⟩ }
      let F1 : PointedCone.Face (copositivePointedCone p) :=
        { toSubmodule := K1cone
          isFaceOf := ⟨fun _ h ↦ h.1, fun {D₁ D₂ a} hD₁ hD₂ ha hsum ↦ by
            refine ⟨hD₁, fun t ht k hk ↦ ?_⟩
            have ht_nn := (mem_simplexSet_iff.mp (hWT t ht)).1
            have hqsum := quadForm_eq_zero_of_mem_coneKmin1 P hX hsum ht
            rw [quadForm_add_matrix, quadForm_smul_matrix] at hqsum
            have hq1_nn := quadForm_nonneg_of_mem_copositiveCone hD₁ ht_nn
            have hq2_nn := quadForm_nonneg_of_mem_copositiveCone hD₂ ht_nn
            have h1_nn := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hD₁ ht_nn
              (by nlinarith)).1 k
            have h2_nn := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hD₂ ht_nn
              (by nlinarith)).1 k
            have hcomb := hsum.2 t ht k hk
            rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul] at hcomb; nlinarith⟩ }
      exact P.minimalFace_le (F := F1) fun D hD ↦ by
        rcases P.mem_constraintImage_iff.mp hD with ⟨x, hx, rfl⟩
        exact ⟨P.mem_feasibleSet_iff.mp hx, fun t _ k hk ↦ (P.mem_zeroMulVecIndices_iff.mp hk) x hx⟩
    · intro D hD
      rcases P.exists_slater_type_and_mulVec_pos hX hTim with ⟨xBar, hxBar, hpos_om, hpos_mul⟩
      have hEval_F : P.eval xBar ∈ P.minimalFace :=
        P.constraintImage_subset_minimalFace (P.mem_constraintImage_iff.mpr ⟨xBar, hxBar, rfl⟩)
      have hε₁_ex : ∃ ε₁ : ℝ, 0 < ε₁ ∧
          ∀ t ∈ omegaSet P.immobileVertices, 0 ≤ quadForm (P.eval xBar - ε₁ • D) t := by
        by_cases hom : (omegaSet P.immobileVertices).Nonempty
        · have hcomp := isCompact_omegaSet hWne
          rcases hcomp.exists_isMinOn hom (continuous_quadForm (P.eval xBar)).continuousOn with
            ⟨t₁, ht₁, hmin⟩
          rcases hcomp.exists_isMaxOn hom (continuous_quadForm D).continuousOn with ⟨t₂, _, hmax⟩
          set m := quadForm (P.eval xBar) t₁; set M := max 0 (quadForm D t₂)
          have hm : 0 < m := hpos_om t₁ ht₁
          refine ⟨m / (M + 1), div_pos hm (by positivity), fun t ht ↦ ?_⟩
          rw [sub_eq_add_neg, quadForm_add_matrix, ← neg_smul, quadForm_smul_matrix]
          have h1 : m ≤ quadForm (P.eval xBar) t := hmin ht
          have h2 : quadForm D t ≤ M := le_trans (hmax ht) (le_max_right _ _)
          have h3 : (m / (M + 1)) * quadForm D t ≤ (m / (M + 1)) * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hm (by positivity)).le
          rw [div_mul_cancel₀ _ (by positivity)] at h3; linarith
        · exact ⟨1, zero_lt_one, fun t ht ↦ (hom ⟨t, ht⟩).elim⟩
      rcases hε₁_ex with ⟨ε₁, hε₁, hε₁_om⟩
      let S : Finset ((Fin p → ℝ) × Fin p) :=
        (P.immobileVertices ×ˢ (Finset.univ : Finset (Fin p))).filter
          fun q ↦ q.2 ∉ P.zeroMulVecIndices q.1
      have hS_pos : ∀ q ∈ S, 0 < ((P.eval xBar).toMatrix.mulVec q.1) q.2 := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_not⟩
        have hτW := (Finset.mem_product.mp hq_prod).1
        rw [P.mem_zeroMulVecIndices_iff] at hq_not; push Not at hq_not
        rcases hq_not with ⟨x, hx, hne⟩
        have htim := P.immobileVertices_subset_immobileIndices hX q.1 hτW
        have hge := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
          (mem_simplexSet_iff.mp (P.mem_immobileIndices_iff.mp htim).1).1
          ((P.mem_immobileIndices_iff.mp htim).2 x hx)).1 q.2
        exact hpos_mul q.1 hτW q.2 ⟨x, hx, lt_of_le_of_ne hge (Ne.symm hne)⟩
      have hε₂_ex : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ q ∈ S,
          ε₂ * |(D.toMatrix.mulVec q.1) q.2| ≤ ((P.eval xBar).toMatrix.mulVec q.1) q.2 := by
        by_cases hSne : S.Nonempty
        · let g : (Fin p → ℝ) × Fin p → ℝ := fun q ↦
            ((P.eval xBar).toMatrix.mulVec q.1) q.2 / (|(D.toMatrix.mulVec q.1) q.2| + 1)
          set ε₂ := S.inf' hSne g
          have hε₂_pos : 0 < ε₂ := by
            rcases Finset.exists_mem_eq_inf' hSne g with ⟨q₀, hq₀, heq⟩
            rw [show ε₂ = g q₀ from heq]; exact div_pos (hS_pos q₀ hq₀) (by positivity)
          refine ⟨ε₂, hε₂_pos, fun q hq ↦ ?_⟩
          have h1 : ε₂ * (|(D.toMatrix.mulVec q.1) q.2| + 1) ≤
              ((P.eval xBar).toMatrix.mulVec q.1) q.2 :=
            (le_div_iff₀ (by positivity)).mp (Finset.inf'_le g hq)
          nlinarith
        · exact ⟨1, zero_lt_one, fun q hq ↦ (hSne ⟨q, hq⟩).elim⟩
      rcases hε₂_ex with ⟨ε₂, hε₂, hε₂_S⟩
      set ε : ℝ := min ε₁ ε₂; have hε_pos : 0 < ε := lt_min hε₁ hε₂
      have hsub_K0 : P.eval xBar - ε • D ∈ coneK0 P.immobileVertices := by
        refine mem_coneK0_iff.mpr ⟨fun t ht ↦ ?_, fun τ hτ k ↦ ?_⟩
        · have h1 := hε₁_om t ht
          have hqD_nn := quadForm_nonneg_of_mem_copositiveCone hD.1
            (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp ht).1).1
          rw [sub_eq_add_neg, quadForm_add_matrix, ← neg_smul, quadForm_smul_matrix] at h1 ⊢
          have hε_le : ε ≤ ε₁ := min_le_left _ _; nlinarith
        · rw [map_sub, map_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          by_cases hk : k ∈ P.zeroMulVecIndices τ
          · rw [(P.mem_zeroMulVecIndices_iff.mp hk) xBar hxBar, hD.2 τ hτ k hk, mul_zero, sub_zero]
          · have h1 := hε₂_S (τ, k) (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hτ, Finset.mem_univ k⟩, hk⟩)
            have h2 : ε * (D.toMatrix.mulVec τ) k ≤ ε₂ * |(D.toMatrix.mulVec τ) k| :=
              le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le)
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
            linarith
      have hsum : ε • D + (P.eval xBar - ε • D) = P.eval xBar := add_sub_cancel _ _
      exact P.minimalFace.isFaceOf.mem_of_smul_add_mem hD.1
        (coneK0_le_copositiveCone hWne hWT hsub_K0) hε_pos (by rwa [hsum])

/-! ### Part C: Dual Cones $\mathcal{P}^*$, $\mathcal{K}_0^*$, $\mathbf{K}_0^*$, and Erratum 1 -/

private def symmOuterMat (u v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ u i * v j + v i * u j
private lemma isSymm_symmOuterMat (u v : Fin p → ℝ) : (symmOuterMat u v).IsSymm := by
  ext i j; change u j * v i + v j * u i = u i * v j + v i * u j; ring

/-- Symmetric rank-2 outer product $u v^\top + v u^\top \in \mathcal{S}(p)$. -/
def symmOuter (u v : Fin p → ℝ) : Matrix.SymmFrobenius (Fin p) :=
  Matrix.SymmFrobenius.ofIsSymm (symmOuterMat u v) (isSymm_symmOuterMat u v)
@[simp] lemma toMatrix_symmOuter_apply (u v : Fin p → ℝ) (i j : Fin p) :
    (symmOuter u v).toMatrix i j = u i * v j + v i * u j := by
  rw [symmOuter, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; rfl

/-- Frobenius inner product with `symmOuter`: $D \bullet (u v^\top + v u^\top) = 2 u^\top D v$. -/
lemma inner_symmOuter_right (D : Matrix.SymmFrobenius (Fin p)) (u v : Fin p → ℝ) :
    inner ℝ D (symmOuter u v) = 2 * dotProduct u (D.toMatrix.mulVec v) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [toMatrix_symmOuter_apply, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (u i * v j) =
      dotProduct u (D.toMatrix.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (v i * u j) =
      dotProduct u (D.toMatrix.mulVec v) := by
    rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [D.toMatrix_apply_comm i j]; ring
  rw [h1, h2]; ring

private lemma symmOuter_zero_left (v : Fin p → ℝ) : symmOuter (0 : Fin p → ℝ) v = 0 := by
  apply Matrix.SymmFrobenius.ext; intro i j; simp
private lemma symmOuter_add_left (u₁ u₂ v : Fin p → ℝ) :
    symmOuter (u₁ + u₂) v = symmOuter u₁ v + symmOuter u₂ v := by
  apply Matrix.SymmFrobenius.ext; intro i j; simp; ring
private lemma symmOuter_smul_left (c : ℝ) (u v : Fin p → ℝ) :
    symmOuter (c • u) v = c • symmOuter u v := by
  apply Matrix.SymmFrobenius.ext; intro i j; simp; ring

/-- The polyhedral cone $\mathcal{P}^*(V) := \{\sum_{\tau \in V} (\lambda(\tau)\tau^\top +
\tau \lambda(\tau)^\top) : \lambda(\tau) \ge 0\}$. -/
def conePStar (V : Finset (Fin p → ℝ)) : PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) where
  carrier := {D | ∃ lam : (Fin p → ℝ) → (Fin p → ℝ),
    (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ lam τ k) ∧ D = ∑ τ ∈ V, symmOuter (lam τ) τ}
  zero_mem' := ⟨0, fun _ _ _ ↦ le_rfl, by simp [symmOuter_zero_left]⟩
  add_mem' := fun {D₁ D₂} ⟨lam₁, h₁, hD₁⟩ ⟨lam₂, h₂, hD₂⟩ ↦
    ⟨fun τ ↦ lam₁ τ + lam₂ τ, fun τ hτ k ↦ add_nonneg (h₁ τ hτ k) (h₂ τ hτ k),
      by rw [hD₁, hD₂]; simp only [symmOuter_add_left, Finset.sum_add_distrib]⟩
  smul_mem' := fun ⟨c, hc⟩ {D} ⟨lam, hlam, hD⟩ ↦
    ⟨fun τ ↦ c • lam τ, fun τ hτ k ↦ mul_nonneg hc (hlam τ hτ k), by
      change c • D = _; rw [hD]; simp only [symmOuter_smul_left, Finset.smul_sum]⟩
lemma conePStar_def (V : Finset (Fin p → ℝ)) :
    (conePStar V : Set (Matrix.SymmFrobenius (Fin p))) =
      {D | ∃ lam : (Fin p → ℝ) → (Fin p → ℝ),
        (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ lam τ k) ∧ D = ∑ τ ∈ V, symmOuter (lam τ) τ} := by rfl
@[simp] lemma mem_conePStar_iff {V : Finset (Fin p → ℝ)} {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ conePStar V ↔ ∃ lam : (Fin p → ℝ) → (Fin p → ℝ),
      (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ lam τ k) ∧ D = ∑ τ ∈ V, symmOuter (lam τ) τ := by rfl

/-- Literal convex hull $\mathcal{CP}(V) := \mathrm{conv}\{t t^\top : t \in \Omega(V)\}$. -/
noncomputable def cpSetLiteral (V : Finset (Fin p → ℝ)) : Set (Matrix.SymmFrobenius (Fin p)) :=
  convexHull ℝ ((fun t ↦ Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) '' omegaSet V)
lemma cpSetLiteral_def (V : Finset (Fin p → ℝ)) :
    cpSetLiteral V =
      convexHull ℝ ((fun t ↦ Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) '' omegaSet V) := by
  rfl

/-- Repaired conic hull $\mathrm{cone}\{t t^\top : t \in \Omega(V)\}$. -/
noncomputable def cpCone (V : Finset (Fin p → ℝ)) :
    PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) :=
  PointedCone.hull ℝ ((fun t ↦ Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) '' omegaSet V)
lemma cpCone_def (V : Finset (Fin p → ℝ)) :
    cpCone V = PointedCone.hull ℝ
      ((fun t ↦ Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) '' omegaSet V) := by rfl

/-- The explicit dual cone $\mathbf{K}_0^*(V) := \mathcal{CP}^p \oplus \mathcal{P}^*(V)$. -/
noncomputable def coneK0StarBold (V : Finset (Fin p → ℝ)) :
    PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) :=
  (completelyPositiveCone (Fin p)).toPointedCone ⊔ conePStar V
lemma coneK0StarBold_def (V : Finset (Fin p → ℝ)) :
    coneK0StarBold V = (completelyPositiveCone (Fin p)).toPointedCone ⊔ conePStar V := by rfl

private lemma innerDual_cpCone_sup_conePStar (V : Finset (Fin p → ℝ)) :
    ProperCone.innerDual
      (((cpCone V ⊔ conePStar V : PointedCone ℝ (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p)))) = coneK0 V := by
  classical
  ext D; rw [ProperCone.mem_innerDual, mem_coneK0_iff]; constructor
  · intro hD; refine ⟨fun t ht ↦ ?_, fun τ hτ k ↦ ?_⟩
    · have h0 := hD (Submodule.mem_sup_left (PointedCone.subset_hull ⟨t, ht, rfl⟩))
      rwa [real_inner_comm, ← quadForm_eq_inner_outerSelf] at h0
    · let lam : (Fin p → ℝ) → (Fin p → ℝ) := fun τ' ↦ if τ' = τ then Pi.single k 1 else 0
      have hlam_nn : ∀ τ' ∈ V, ∀ j : Fin p, 0 ≤ lam τ' j := fun τ' _ j ↦ by
        dsimp [lam]; split_ifs
        · simp [Pi.single_apply]; split_ifs <;> linarith
        · simp
      have hsum : ∑ τ' ∈ V, symmOuter (lam τ') τ' = symmOuter (Pi.single k 1) τ := by
        rw [Finset.sum_eq_single τ]
        · simp [lam]
        · intro τ' _ hne; simp [lam, hne, symmOuter_zero_left]
        · intro hnot; exact (hnot hτ).elim
      have h0 := hD (Submodule.mem_sup_right ⟨lam, hlam_nn, hsum.symm⟩)
      rw [real_inner_comm, inner_symmOuter_right] at h0
      have hdot : dotProduct (Pi.single k (1 : ℝ)) (D.toMatrix.mulVec τ) =
          (D.toMatrix.mulVec τ) k := by simp [dotProduct, Pi.single_apply]
      rw [hdot] at h0; linarith
  · rintro ⟨h1, h2⟩ X hX; rw [real_inner_comm]
    rcases Submodule.mem_sup.mp hX with ⟨X₁, hX₁, X₂, hX₂, rfl⟩; rw [inner_add_right]
    refine add_nonneg ?_ ?_
    · refine Submodule.span_induction (p := fun Z _ ↦ 0 ≤ inner ℝ D Z) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right]; exact add_nonneg ha hb)
        (fun ⟨c, hc⟩ _ _ ha ↦ by
          change 0 ≤ inner ℝ D (c • _); rw [real_inner_smul_right]; exact mul_nonneg hc ha) hX₁
      rintro _ ⟨t, ht, rfl⟩; rw [← quadForm_eq_inner_outerSelf]; exact h1 t ht
    · rcases mem_conePStar_iff.mp hX₂ with ⟨lam, hlam, rfl⟩; rw [inner_sum]
      refine Finset.sum_nonneg fun τ hτ ↦ ?_; rw [inner_symmOuter_right]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hlam τ hτ k) (h2 τ hτ k))

/-- Sharp repair of the dual-cone identity for $\mathcal{K}_0$: replacing the convex hull by the
conic hull `cpCone V` gives
$\mathcal{K}_0(V)^* = \mathrm{cl}(\mathrm{cone}\{t t^\top : t \in \Omega(V)\} \oplus
\mathcal{P}^*(V))$. -/
theorem innerDual_coneK0_eq_closure_cpCone_add_conePStar (V : Finset (Fin p → ℝ)) :
    (ProperCone.innerDual (coneK0 V : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) =
      closure (((cpCone V ⊔ conePStar V : PointedCone ℝ (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p)))) := by
  rw [← innerDual_cpCone_sup_conePStar V]
  exact innerDual_innerDual_eq_closure_pointedCone (cpCone V ⊔ conePStar V)

/-- Concrete $p = 2$, $n = 1$ linear copositive problem with $A_0 = e_2 e_2^\top$, $A_1 = 0$,
$c = 0$, serving as a non-vacuous witness for Erratum 1 and face-geometry counterexamples. -/
noncomputable def erratum1Problem : LinearCoP 1 2 where
  c := 0
  A₀ := Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2)
  A := fun _ ↦ 0

private lemma erratum1Problem_eval (x : Fin 1 → ℝ) :
    erratum1Problem.eval x = Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2) := by
  simp [LinearCoP.eval_def, erratum1Problem]
private lemma erratum1Problem_feasibleSet : erratum1Problem.feasibleSet = Set.univ := by
  ext x; simp only [LinearCoP.mem_feasibleSet_iff, erratum1Problem_eval, Set.mem_univ, iff_true]
  exact ProperCone.psdCone_le_copositiveCone (n := Fin 2)
    (ProperCone.symmSingle_self_mem_psdCone (1 : Fin 2))
private lemma erratum1Problem_immobileIndices :
    erratum1Problem.immobileIndices = {(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)} := by
  ext t
  simp only [LinearCoP.mem_immobileIndices_iff, erratum1Problem_feasibleSet, Set.mem_univ,
    forall_true_left, erratum1Problem_eval, Set.mem_singleton_iff]
  have hq : quadForm (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2)) t = (t 1) ^ 2 := by
    rw [quadForm_eq_inner_outerSelf, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply]; ring
  rw [hq]; constructor
  · rintro ⟨htT, ht0⟩; have ht1 : t 1 = 0 := sq_eq_zero_iff.mp (ht0 0)
    have hsum := (mem_simplexSet_iff.mp htT).2; rw [Fin.sum_univ_two, ht1, add_zero] at hsum
    ext k; fin_cases k
    · simpa [Pi.single_apply] using hsum
    · simpa [Pi.single_apply] using ht1
  · rintro rfl; exact ⟨single_mem_simplexSet (0 : Fin 2), fun _ ↦ by simp⟩
private lemma erratum1Problem_immobileVertices :
    erratum1Problem.immobileVertices = {(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)} := by
  have hX : erratum1Problem.feasibleSet.Nonempty := ⟨0, by simp [erratum1Problem_feasibleSet]⟩
  ext t
  rw [erratum1Problem.mem_immobileVertices_iff hX, erratum1Problem_immobileIndices,
    convexHull_singleton, extremePoints_singleton, Set.mem_singleton_iff, Finset.mem_singleton]
private lemma erratum1Problem_nonempty :
    erratum1Problem.feasibleSet.Nonempty ∧ erratum1Problem.immobileIndices.Nonempty :=
  ⟨⟨0, by simp [erratum1Problem_feasibleSet]⟩,
    ⟨Pi.single (0 : Fin 2) (1 : ℝ), by simp [erratum1Problem_immobileIndices]⟩⟩
private lemma symmSingle_01_mem_copositive :
    Matrix.SymmFrobenius.symmSingle (0 : Fin 2) (1 : Fin 2) ∈ copositiveCone (Fin 2) :=
  ProperCone.mem_copositiveCone_of_nonneg_entries fun i j ↦ by
    simp only [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num

/-- Counterexample refuting the literal dual-cone formula with convex hull $\mathcal{CP}(W)$ under
all standing hypotheses ($p = 2 > 1$, $X \neq \emptyset$, $T_{im} \neq \emptyset$). -/
theorem erratum1_eq19_literal_false :
    1 < 2 ∧ erratum1Problem.feasibleSet.Nonempty ∧ erratum1Problem.immobileIndices.Nonempty ∧
    (ProperCone.innerDual
        (coneK0 erratum1Problem.immobileVertices : Set (Matrix.SymmFrobenius (Fin 2))) :
        Set (Matrix.SymmFrobenius (Fin 2))) ≠
      closure (cpSetLiteral erratum1Problem.immobileVertices +
        (conePStar erratum1Problem.immobileVertices : Set (Matrix.SymmFrobenius (Fin 2)))) := by
  rcases erratum1Problem_nonempty with ⟨hX, hTim⟩
  refine ⟨by norm_num, hX, hTim, fun heq ↦ ?_⟩
  set Z : Matrix.SymmFrobenius (Fin 2) :=
    (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2)
  have hZ_dual : Z ∈ ProperCone.innerDual
      (coneK0 erratum1Problem.immobileVertices : Set (Matrix.SymmFrobenius (Fin 2))) := by
    rw [ProperCone.mem_innerDual]; intro D hD
    have hDcop : D ∈ copositiveCone (Fin 2) :=
      coneK0_le_copositiveCone (erratum1Problem.immobileVertices_nonempty hX hTim)
        (fun τ hτ ↦ (erratum1Problem.mem_immobileIndices_iff.mp
          (erratum1Problem.immobileVertices_subset_immobileIndices hX τ hτ)).1) hD
    rw [real_inner_smul_right, Matrix.SymmFrobenius.inner_symmSingle_self_right]
    exact mul_nonneg (by norm_num) ((mem_copositiveCone_iff.mp hDcop).diag_nonneg 1)
  have hbound : ∀ M ∈ cpSetLiteral erratum1Problem.immobileVertices +
      (conePStar erratum1Problem.immobileVertices : Set (Matrix.SymmFrobenius (Fin 2))),
      M.toMatrix 1 1 ≤ 1 := by
    rintro M ⟨X, hX_cp, Y, hY_P, rfl⟩
    have hX_le : X.toMatrix 1 1 ≤ 1 := by
      have hconv : Convex ℝ {A : Matrix.SymmFrobenius (Fin 2) | A.toMatrix 1 1 ≤ 1} := by
        intro A hA B hB a b ha hb hab; change (a • A + b • B).toMatrix 1 1 ≤ 1
        simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        nlinarith [show A.toMatrix 1 1 ≤ 1 from hA, show B.toMatrix 1 1 ≤ 1 from hB]
      refine (convexHull_min ?_ hconv) hX_cp; rintro _ ⟨t, ht, rfl⟩
      change (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)).toMatrix 1 1 ≤ 1
      rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      have htT := mem_simplexSet_iff.mp (mem_omegaSet_iff.mp ht).1
      have hsum := htT.2; rw [Fin.sum_univ_two] at hsum; nlinarith [htT.1 0, htT.1 1]
    have hY_zero : Y.toMatrix 1 1 = 0 := by
      rw [SetLike.mem_coe, erratum1Problem_immobileVertices, mem_conePStar_iff] at hY_P
      rcases hY_P with ⟨lam, _, rfl⟩; simp
    simp only [map_add, Matrix.add_apply, hY_zero, add_zero]; exact hX_le
  have hZ_cl : Z ∈ closure (cpSetLiteral erratum1Problem.immobileVertices +
      (conePStar erratum1Problem.immobileVertices : Set (Matrix.SymmFrobenius (Fin 2)))) :=
    heq ▸ (SetLike.mem_coe.mpr hZ_dual)
  have hZ_le : Z.toMatrix 1 1 ≤ 1 := closure_minimal (fun M hM ↦ hbound M hM)
    (isClosed_le (Matrix.SymmFrobenius.continuous_toMatrix_apply 1 1) continuous_const) hZ_cl
  have hZ_val : Z.toMatrix 1 1 = 2 := by
    simp [Z, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  linarith

/-- Characterization of the completely positive cone as the convex hull of nonnegative rank-one
outer products $\mathcal{CP}^p = \mathrm{conv}\{t t^\top : t \in \mathbb{R}^p_+\}$. -/
theorem completelyPositiveCone_eq_convexHull_outerSelf :
    (completelyPositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))) =
      convexHull ℝ {D | ∃ t : Fin p → ℝ, (∀ k, 0 ≤ t k) ∧
        D = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)} := by
  let S : Set (Matrix.SymmFrobenius (Fin p)) :=
    {D | ∃ t : Fin p → ℝ, (∀ k, 0 ≤ t k) ∧ D = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)}
  refine Subset.antisymm ?_ (convexHull_min (fun _ ⟨t, ht, h⟩ ↦ h ▸
    ProperCone.outerSelf_mem_completelyPositiveCone ht) (completelyPositiveCone (Fin p)).convex)
  intro X hX
  rcases ProperCone.mem_completelyPositiveCone_iff_exists_sum_outerSelf.mp hX with
    ⟨k, v, hv_nn, rfl⟩
  by_cases hk : k = 0
  · subst hk; exact subset_convexHull ℝ S ⟨0, fun _ ↦ le_rfl, by
      simp [Matrix.SymmFrobenius.outerSelf_zero]⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [show ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j) =
        ∑ j : Fin k, (k : ℝ)⁻¹ • Matrix.SymmFrobenius.outerSelf (Real.sqrt (k : ℝ) • v j) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt hk_pos.le, smul_smul,
          inv_mul_cancel₀ hk_pos.ne', one_smul]]
    exact (convex_convexHull ℝ S).sum_mem (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
      (by simp [hk_pos.ne']) fun j _ ↦ subset_convexHull ℝ S
        ⟨fun i ↦ Real.sqrt (k : ℝ) * (v j).ofLp i,
          fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (hv_nn j i), rfl⟩

/-! ### Part D: One-Step Strong Duality for $\mathbf{K}_0^*$ and $\mathcal{K}_0^*$ -/

/-- Inclusion $\mathbf{K}_0^*(V) \subseteq \mathcal{K}_0(V)^*$ for any nonempty finite
$V \subseteq T$. -/
theorem coneK0StarBold_subset_innerDual_coneK0 {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) :
    (coneK0StarBold V : Set (Matrix.SymmFrobenius (Fin p))) ⊆
      (ProperCone.innerDual (coneK0 V : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) := by
  intro U hU; change U ∈ ProperCone.innerDual (coneK0 V : Set (Matrix.SymmFrobenius (Fin p)))
  rw [ProperCone.mem_innerDual]; intro D hD
  rcases Submodule.mem_sup.mp hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩; rw [inner_add_right]
  refine add_nonneg (ProperCone.mem_innerDual.mp (show U₁ ∈ ProperCone.innerDual
      (copositiveCone (Fin p) : Set _) by rwa [ProperCone.innerDual_copositiveCone])
      (coneK0_le_copositiveCone hVne hV hD)) ?_
  rcases mem_conePStar_iff.mp hU₂ with ⟨lam, hlam, rfl⟩; rw [inner_sum]
  refine Finset.sum_nonneg fun τ hτ ↦ ?_; rw [inner_symmOuter_right]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hlam τ hτ k) ((mem_coneK0_iff.mp hD).2 τ hτ k))

/-- Strong duality and dual attainment for the one-step regularized problem with the explicit
dual cone $\mathbf{K}_0^* = \mathcal{CP}^p \oplus \mathcal{P}^*$. -/
theorem LinearCoP.oneStep_strong_duality_boldK0Star (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    P.conicDualVal (coneK0StarBold P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) =
      P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ∧
    (⊥ < P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) →
      ∃ U ∈ P.conicDualFeasible
          (coneK0StarBold P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))),
        (P.conicDualObj U : EReal) =
          P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p)))) := by
  classical
  set W := P.immobileVertices
  have hWne := P.immobileVertices_nonempty hX hTim
  have hWim := P.immobileVertices_subset_immobileIndices hX
  have hWT : ∀ τ ∈ W, τ ∈ simplexSet p := fun τ hτ ↦ (P.mem_immobileIndices_iff.mp (hWim τ hτ)).1
  have hweak := P.conicDualVal_le_conicPrimalVal (coneK0StarBold_subset_innerDual_coneK0 hWne hWT)
  rcases P.exists_slater_type_on_omegaSet hX hTim with ⟨xBar, hxBar, hBar_om⟩
  have hBar_K0 : P.eval xBar ∈ coneK0 W := (P.mem_feasibleSet_iff_mem_coneK0 hWne hWim).mp hxBar
  have hval_lt_top : P.conicPrimalVal (coneK0 W : Set _) < ⊤ := by
    rw [P.conicPrimalVal_def]
    exact lt_of_le_of_lt (iInf₂_le xBar (P.mem_conicPrimalFeasible_iff.mpr hBar_K0))
      (EReal.coe_lt_top (P.obj xBar))
  by_cases hbot : P.conicPrimalVal (coneK0 W : Set _) = ⊥
  · exact ⟨le_antisymm hweak (hbot ▸ bot_le), fun hlt ↦ (lt_irrefl _ (hbot ▸ hlt)).elim⟩
  · set v : ℝ := (P.conicPrimalVal (coneK0 W : Set _)).toReal
    have hv_eq : (v : EReal) = P.conicPrimalVal (coneK0 W : Set _) :=
      EReal.coe_toReal hval_lt_top.ne hbot
    let a : (Fin p → ℝ) → (Fin n → ℝ) := fun t j ↦ quadForm (P.A j) t
    let a₀ : (Fin p → ℝ) → ℝ := fun t ↦ quadForm P.A₀ t
    let b : (↥W × Fin p) → (Fin n → ℝ) := fun q j ↦ ((P.A j).toMatrix.mulVec q.1.1) q.2
    let b₀ : (↥W × Fin p) → ℝ := fun q ↦ (P.A₀.toMatrix.mulVec q.1.1) q.2
    have hquad_eval : ∀ (z : Fin n → ℝ) (t : Fin p → ℝ),
        a₀ t + dotProduct (a t) z = quadForm (P.eval z) t := fun z t ↦ by
      simp only [a, a₀, LinearCoP.eval_def, quadForm_eq_inner_outerSelf, inner_add_left,
        sum_inner, real_inner_smul_left, dotProduct]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hmul_eval : ∀ (z : Fin n → ℝ) (q : ↥W × Fin p),
        b₀ q + dotProduct (b q) z = ((P.eval z).toMatrix.mulVec q.1.1) q.2 := fun z q ↦ by
      simp only [b, b₀, LinearCoP.eval_def, map_add, map_sum, map_smul, Matrix.add_mulVec,
        Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, dotProduct]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rcases sip_farkas_of_slater (isCompact_omegaSet hWne)
        (continuous_pi fun j ↦ continuous_quadForm (P.A j)).continuousOn
        (continuous_quadForm P.A₀).continuousOn (b := b) (b₀ := b₀) (zBar := xBar) (c := P.c)
        (v := v) (fun t ht ↦ by rw [hquad_eval]; exact hBar_om t ht)
        (fun q ↦ by rw [hmul_eval]; exact (mem_coneK0_iff.mp hBar_K0).2 q.1.1 q.1.2 q.2)
        (fun z hz_om hz_lin ↦ by
          have hz_K0 : P.eval z ∈ coneK0 W := mem_coneK0_iff.mpr
            ⟨fun t ht ↦ by rw [← hquad_eval]; exact hz_om t ht,
             fun τ hτ k ↦ by rw [← hmul_eval z (⟨τ, hτ⟩, k)]; exact hz_lin (⟨τ, hτ⟩, k)⟩
          rw [← LinearCoP.obj_def, ← EReal.coe_le_coe_iff, hv_eq, P.conicPrimalVal_def]
          exact iInf₂_le z (P.mem_conicPrimalFeasible_iff.mpr hz_K0)) with
      ⟨m, t, γ, η, ht, hγ, hη, hc_eq, hv_le⟩
    let U₁ : Matrix.SymmFrobenius (Fin p) :=
      ∑ r : Fin m, γ r • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (t r))
    let lam : (Fin p → ℝ) → (Fin p → ℝ) :=
      fun τ k ↦ if hτ : τ ∈ W then (1 / 2 : ℝ) * η (⟨τ, hτ⟩, k) else 0
    let U₂ : Matrix.SymmFrobenius (Fin p) := ∑ τ ∈ W, symmOuter (lam τ) τ
    let U : Matrix.SymmFrobenius (Fin p) := U₁ + U₂
    have hU₁_cp : U₁ ∈ completelyPositiveCone (Fin p) :=
      Submodule.sum_mem (completelyPositiveCone (Fin p)).toPointedCone fun r _ ↦
        (completelyPositiveCone (Fin p)).toPointedCone.smul_mem (hγ r).le
          (ProperCone.outerSelf_mem_completelyPositiveCone
            (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp (ht r)).1).1)
    have hU₂_P : U₂ ∈ conePStar W :=
      ⟨lam, fun τ hτ k ↦ by simp only [lam, hτ, ↓reduceDIte]; positivity [hη (⟨τ, hτ⟩, k)], rfl⟩
    have hinner_U : ∀ D : Matrix.SymmFrobenius (Fin p),
        inner ℝ D U = ∑ r : Fin m, γ r * quadForm D (t r) +
          ∑ q : ↥W × Fin p, η q * (D.toMatrix.mulVec q.1.1) q.2 := fun D ↦ by
      rw [inner_add_right]; congr 1
      · simp only [U₁, inner_sum, real_inner_smul_right, quadForm_eq_inner_outerSelf]
      · simp only [U₂, inner_sum, inner_symmOuter_right, dotProduct]
        rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort W]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [lam, τ.2, ↓reduceDIte]; ring
    have hU_feas : U ∈ P.conicDualFeasible (coneK0StarBold W : Set _) :=
      P.mem_conicDualFeasible_iff.mpr ⟨fun j ↦ by
        rw [hinner_U (P.A j)]
        simpa [a, b, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          (congrFun hc_eq j).symm, Submodule.mem_sup.mpr ⟨U₁, hU₁_cp, U₂, hU₂_P, rfl⟩⟩
    have hU_le_dual : (P.conicDualObj U : EReal) ≤ P.conicDualVal (coneK0StarBold W : Set _) := by
      rw [P.conicDualVal_def]; exact le_iSup₂_of_le U hU_feas le_rfl
    have hU_eq : (P.conicDualObj U : EReal) = P.conicPrimalVal (coneK0 W : Set _) :=
      le_antisymm (hU_le_dual.trans hweak)
        (hv_eq ▸ EReal.coe_le_coe_iff.mpr (by rwa [LinearCoP.conicDualObj_def, hinner_U P.A₀]))
    exact ⟨le_antisymm hweak (hU_eq ▸ hU_le_dual), fun _ ↦ ⟨U, hU_feas, hU_eq⟩⟩

/-- Strong duality and dual attainment for the one-step regularized problem with the exact dual
cone $\mathcal{K}_0^*$. -/
theorem LinearCoP.oneStep_strong_duality_K0Star (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    P.conicDualVal (ProperCone.innerDual
        (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) =
      P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ∧
    (⊥ < P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) →
      ∃ U ∈ P.conicDualFeasible (ProperCone.innerDual
          (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) :
          Set (Matrix.SymmFrobenius (Fin p))),
        (P.conicDualObj U : EReal) =
          P.conicPrimalVal (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p)))) := by
  set W := P.immobileVertices
  have hsub := coneK0StarBold_subset_innerDual_coneK0 (P.immobileVertices_nonempty hX hTim)
    (fun τ hτ ↦ (P.mem_immobileIndices_iff.mp
      (P.immobileVertices_subset_immobileIndices hX τ hτ)).1)
  have hweak := P.conicDualVal_le_conicPrimalVal (K := (coneK0 W : Set _)) Subset.rfl
  rcases P.oneStep_strong_duality_boldK0Star hX hTim with ⟨hgap, hatt⟩
  have hmono : P.conicDualVal (coneK0StarBold W : Set (Matrix.SymmFrobenius (Fin p))) ≤
      P.conicDualVal (ProperCone.innerDual (coneK0 W : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) := by
    rw [P.conicDualVal_def, P.conicDualVal_def]
    exact iSup₂_le fun U hU ↦ le_iSup₂_of_le U (P.mem_conicDualFeasible_iff.mpr
      ⟨(P.mem_conicDualFeasible_iff.mp hU).1, hsub (P.mem_conicDualFeasible_iff.mp hU).2⟩) le_rfl
  refine ⟨le_antisymm hweak (hgap ▸ hmono), fun hlt ↦ ?_⟩
  rcases hatt hlt with ⟨U, hU, hUeq⟩
  exact ⟨U, P.mem_conicDualFeasible_iff.mpr
    ⟨(P.mem_conicDualFeasible_iff.mp hU).1, hsub (P.mem_conicDualFeasible_iff.mp hU).2⟩, hUeq⟩

/-! ### Part E: Face Inclusions and Exposed / Non-Face Geometry -/

private lemma mem_coneK0Bar_iff_quadForm_eq_zero {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ coneK0Bar V ↔ D ∈ copositiveCone (Fin p) ∧ ∀ τ ∈ V, quadForm D τ = 0 := by
  constructor
  · intro hD; refine ⟨coneK0Bar_le_copositiveCone hVne hV hD, fun τ hτ ↦ ?_⟩
    have hτ_nn := (mem_simplexSet_iff.mp (hV τ hτ)).1
    rw [quadForm_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ posSupport τ
    · rw [((mem_coneK0Bar_iff.mp hD).2 τ hτ).1 k hk, mul_zero]
    · rw [le_antisymm (not_lt.mp (by simpa using hk)) (hτ_nn k), zero_mul]
  · rintro ⟨hDcop, hD0⟩
    refine mem_coneK0Bar_iff.mpr ⟨fun t ht ↦ quadForm_nonneg_of_mem_copositiveCone hDcop
      (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp ht).1).1, fun τ hτ ↦ ?_⟩
    have hfirst := mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hDcop
      (mem_simplexSet_iff.mp (hV τ hτ)).1 (hD0 τ hτ)
    exact ⟨hfirst.2, fun k _ ↦ hfirst.1 k⟩

/-- The sharpened cone $\overline{\mathcal{K}}_0(V)$ is an exposed face of $\mathcal{COP}^p$ for
every nonempty finite $V \subseteq T$. -/
theorem isExposed_coneK0Bar {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) :
    IsExposed ℝ (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p)))
      (coneK0Bar V : Set (Matrix.SymmFrobenius (Fin p))) := by
  intro _
  let Y : Matrix.SymmFrobenius (Fin p) :=
    ∑ τ ∈ V, Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 τ)
  let l : StrongDual ℝ (Matrix.SymmFrobenius (Fin p)) := -(InnerProductSpace.toDual ℝ _ Y)
  have hl_apply : ∀ D : Matrix.SymmFrobenius (Fin p), l D = -∑ τ ∈ V, quadForm D τ := fun D ↦ by
    change -(inner ℝ Y D) = _; rw [real_inner_comm, inner_sum]; simp [quadForm_eq_inner_outerSelf]
  refine ⟨l, ?_⟩; ext D
  change D ∈ coneK0Bar V ↔
    D ∈ copositiveCone (Fin p) ∧ ∀ E ∈ copositiveCone (Fin p), l E ≤ l D
  rw [mem_coneK0Bar_iff_quadForm_eq_zero hVne hV]
  refine ⟨fun ⟨hDcop, hD0⟩ ↦ ⟨hDcop, fun E hE ↦ ?_⟩, fun ⟨hDcop, hmax⟩ ↦ ⟨hDcop, fun τ hτ ↦ ?_⟩⟩
  · rw [hl_apply, hl_apply, Finset.sum_eq_zero fun τ hτ ↦ hD0 τ hτ, neg_zero]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun τ hτ ↦
      quadForm_nonneg_of_mem_copositiveCone hE (mem_simplexSet_iff.mp (hV τ hτ)).1)
  · have h0 := hmax 0 (copositiveCone (Fin p)).zero_mem; rw [map_zero, hl_apply] at h0
    have hnn : ∀ τ' ∈ V, 0 ≤ quadForm D τ' := fun τ' hτ' ↦
      quadForm_nonneg_of_mem_copositiveCone hDcop (mem_simplexSet_iff.mp (hV τ' hτ')).1
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by linarith [Finset.sum_nonneg hnn]) τ hτ

/-- The sharpened cone $\overline{\mathcal{K}}_0(V)$ is a face of $\mathcal{COP}^p$ for every
nonempty finite $V \subseteq T$. -/
theorem isFaceOf_coneK0Bar {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) :
    (coneK0Bar V).toPointedCone.IsFaceOf (copositivePointedCone p) where
  le := coneK0Bar_le_copositiveCone hVne hV
  mem_of_smul_add_mem {D₁ D₂ a} hD₁ hD₂ ha hsum := by
    rw [ProperCone.mem_toPointedCone, mem_coneK0Bar_iff_quadForm_eq_zero hVne hV] at hsum ⊢
    refine ⟨hD₁, fun τ hτ ↦ ?_⟩
    have hτ_nn := (mem_simplexSet_iff.mp (hV τ hτ)).1
    have hq := hsum.2 τ hτ; rw [quadForm_add_matrix, quadForm_smul_matrix] at hq
    have h1 := quadForm_nonneg_of_mem_copositiveCone hD₁ hτ_nn
    have h2 := quadForm_nonneg_of_mem_copositiveCone hD₂ hτ_nn; nlinarith

/-- Chain of inclusions $\mathbf{F}_{min} \subseteq \overline{\mathcal{K}}_0(W) \subseteq
\mathcal{K}_0(W) \subseteq \mathcal{COP}^p$. -/
theorem LinearCoP.minimalFace_subset_coneK0Bar_subset_coneK0 (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) ⊆
      (coneK0Bar P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ∧
    (coneK0Bar P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ⊆
      (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ∧
    (coneK0 P.immobileVertices : Set (Matrix.SymmFrobenius (Fin p))) ⊆
      (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))) := by
  have hWne := P.immobileVertices_nonempty hX hTim
  have hWim := P.immobileVertices_subset_immobileIndices hX
  have hWT : ∀ τ ∈ P.immobileVertices, τ ∈ simplexSet p := fun τ hτ ↦
    (P.mem_immobileIndices_iff.mp (hWim τ hτ)).1
  refine ⟨?_, coneK0Bar_le_coneK0 P.immobileVertices, coneK0_le_copositiveCone hWne hWT⟩
  let Fbar : PointedCone.Face (copositivePointedCone p) :=
    ⟨(coneK0Bar P.immobileVertices).toPointedCone, isFaceOf_coneK0Bar hWne hWT⟩
  exact P.minimalFace_le (F := Fbar) fun D hD ↦ by
    rcases P.mem_constraintImage_iff.mp hD with ⟨x, hx, rfl⟩
    exact (P.mem_feasibleSet_iff_mem_coneK0Bar hWne hWim).mp hx

/-- Witness that $\mathcal{K}_0(W)$ is not in general a face of $\mathcal{COP}^p$. -/
theorem exists_coneK0_not_isFaceOf :
    ∃ (P : LinearCoP 1 2), P.feasibleSet.Nonempty ∧ P.immobileIndices.Nonempty ∧
      ¬ (coneK0 P.immobileVertices).toPointedCone.IsFaceOf (copositivePointedCone 2) := by
  rcases erratum1Problem_nonempty with ⟨hX, hTim⟩
  refine ⟨erratum1Problem, hX, hTim, fun hface ↦ ?_⟩
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let D₁ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (![(1 : ℝ), -1]))
  let D₂ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) (1 : Fin 2)
  have hD₁_cop : D₁ ∈ copositivePointedCone 2 :=
    ProperCone.psdCone_le_copositiveCone (n := Fin 2) (ProperCone.outerSelf_mem_psdCone _)
  have hsum_eq : D₁ + D₂ = Matrix.SymmFrobenius.symmSingle (0 : Fin 2) (0 : Fin 2) +
      Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2) := by
    apply Matrix.SymmFrobenius.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D₁, D₂, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hsum_K0 : D₁ + D₂ ∈ (coneK0 erratum1Problem.immobileVertices).toPointedCone := by
    change D₁ + D₂ ∈ coneK0 erratum1Problem.immobileVertices
    rw [erratum1Problem_immobileVertices, mem_coneK0_iff]
    refine ⟨fun t ht ↦ quadForm_nonneg_of_mem_copositiveCone
      ((copositiveCone (Fin 2)).add_mem hD₁_cop symmSingle_01_mem_copositive)
      (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp ht).1).1, fun τ hτ k ↦ ?_⟩
    rw [Finset.mem_singleton] at hτ; subst hτ; rw [hsum_eq]
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hD₁_K0 : D₁ ∈ coneK0 erratum1Problem.immobileVertices :=
    hface.mem_of_add_mem_left hD₁_cop symmSingle_01_mem_copositive hsum_K0
  rw [erratum1Problem_immobileVertices, mem_coneK0_iff] at hD₁_K0
  have hbad := hD₁_K0.2 e₀ (Finset.mem_singleton_self e₀) 1
  simp [D₁, e₀, Matrix.mulVec, dotProduct, Pi.single_apply] at hbad; linarith

/-- Witness that the minimal face $\mathbf{F}_{min}$ is not in general an exposed face of
$\mathcal{COP}^p$. -/
theorem exists_minimalFace_not_isExposed :
    ∃ (P : LinearCoP 1 2), P.feasibleSet.Nonempty ∧ P.immobileIndices.Nonempty ∧
      ¬ IsExposed ℝ (copositiveCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2)))
        (P.minimalFace : Set (Matrix.SymmFrobenius (Fin 2))) := by
  rcases erratum1Problem_nonempty with ⟨hX, hTim⟩
  refine ⟨erratum1Problem, hX, hTim, fun hexp ↦ ?_⟩
  have hzero_F : (0 : Matrix.SymmFrobenius (Fin 2)) ∈ (erratum1Problem.minimalFace : Set _) :=
    erratum1Problem.minimalFace.toPointedCone.zero_mem
  rcases hexp ⟨0, hzero_F⟩ with ⟨l, hl⟩
  let Y : Matrix.SymmFrobenius (Fin 2) := (InnerProductSpace.toDual ℝ _).symm (-l)
  have hl_eq : ∀ D : Matrix.SymmFrobenius (Fin 2), l D = -inner ℝ D Y := fun D ↦ by
    have h := congrArg (fun φ : StrongDual ℝ _ ↦ φ D)
      ((InnerProductSpace.toDual ℝ _).apply_symm_apply (-l))
    change inner ℝ Y D = -l D at h; rw [real_inner_comm] at h; linarith
  have h0_max : ∀ E ∈ copositiveCone (Fin 2), l E ≤ 0 := fun E hE ↦ by
    have h0' : (0 : Matrix.SymmFrobenius (Fin 2)) ∈
        {D ∈ copositiveCone (Fin 2) | ∀ E ∈ copositiveCone (Fin 2), l E ≤ l D} := hl ▸ hzero_F
    simpa using h0'.2 E hE
  have hY_cp : Y ∈ completelyPositiveCone (Fin 2) := by
    rw [← ProperCone.innerDual_copositiveCone, ProperCone.mem_innerDual]
    intro E hE; linarith [h0_max E hE, hl_eq E]
  have hY_psd : Y.toMatrix.PosSemidef :=
    ProperCone.mem_psdCone_iff.mp (ProperCone.completelyPositiveCone_le_psdCone (n := Fin 2) hY_cp)
  have hA0_F : Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2) ∈
      (erratum1Problem.minimalFace : Set _) :=
    erratum1Problem.constraintImage_subset_minimalFace (erratum1Problem.mem_constraintImage_iff.mpr
      ⟨0, by simp [erratum1Problem_feasibleSet], erratum1Problem_eval 0⟩)
  have hA0_max : 0 ≤ l (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2)) := by
    have hA0' : Matrix.SymmFrobenius.symmSingle (1 : Fin 2) (1 : Fin 2) ∈
        {D ∈ copositiveCone (Fin 2) | ∀ E ∈ copositiveCone (Fin 2), l E ≤ l D} := hl ▸ hA0_F
    simpa using hA0'.2 0 (copositiveCone (Fin 2)).zero_mem
  have hY11 : Y.toMatrix 1 1 = 0 :=
    le_antisymm
      (by rw [hl_eq, Matrix.SymmFrobenius.inner_symmSingle_self_left] at hA0_max; linarith)
      (ProperCone.entrywise_nonneg_of_mem_completelyPositiveCone hY_cp 1 1)
  have hY01 : Y.toMatrix 0 1 = 0 := by
    have hq_all : ∀ α : ℝ, 0 ≤ Y.toMatrix 0 0 + 2 * α * Y.toMatrix 0 1 := fun α ↦ by
      have h := (Matrix.SymmFrobenius.posSemidef_toMatrix_iff.mp hY_psd) (WithLp.toLp 2 ![1, α])
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
        Matrix.SymmFrobenius.inner_outerSelf_left] at h
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hY11, Y.toMatrix_apply_comm 1 0] at h; linarith
    by_contra hne
    have hbad := hq_all (-(Y.toMatrix 0 0 + 1) / (2 * Y.toMatrix 0 1))
    have hcalc : 2 * (-(Y.toMatrix 0 0 + 1) / (2 * Y.toMatrix 0 1)) * Y.toMatrix 0 1 =
        -(Y.toMatrix 0 0 + 1) := by field_simp [mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne]
    linarith
  let E₀₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) (1 : Fin 2)
  have hE₀₁_l : l E₀₁ = 0 := by
    rw [hl_eq, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1),
      hY01, mul_zero, neg_zero]
  have hE₀₁_F : E₀₁ ∈ (erratum1Problem.minimalFace : Set _) :=
    hl.symm ▸ ⟨symmSingle_01_mem_copositive, fun E hE ↦ by rw [hE₀₁_l]; exact h0_max E hE⟩
  rw [(erratum1Problem.theorem2_minimalFace_eq_Kmin1_and_Kmin2 hX).1,
    erratum1Problem.mem_coneKmin1_iff, erratum1Problem_immobileVertices] at hE₀₁_F
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  have h1_mem : (1 : Fin 2) ∈ erratum1Problem.zeroMulVecIndices e₀ :=
    erratum1Problem.mem_zeroMulVecIndices_iff.mpr fun x _ ↦ by
      simp [erratum1Problem_eval, e₀, Matrix.mulVec, dotProduct, Pi.single_apply,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hbad := hE₀₁_F.2 e₀ (Finset.mem_singleton_self e₀) 1 h1_mem
  simp [E₀₁, e₀, Matrix.mulVec, dotProduct, Pi.single_apply,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hbad

end Papers.arxiv_2109_00080
