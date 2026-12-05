module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Bozóki, Gábor Domokos, Flórián
   Kovács, Krisztina Regős, "Mono-monostatic polyhedra with uniform point masses have at least 8
   vertices", arXiv:2103.12769, https://arxiv.org/abs/2103.12769, DOI:
   https://doi.org/10.1016/j.ijsolstr.2021.111276. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2103_12769.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Stable Equilibria and Face Shadowing of Convex Polytopes

Formalization of Section 2.3 and the stable-equilibrium half of Section 2.1 of Bozóki, Domokos,
Kovács, and Regős, *Mono-monostatic polyhedra with uniform point masses have at least 8 vertices*
(`arXiv:2103.12769`).

Given a full-dimensional convex polytope `P` in a finite-dimensional real inner product space `E`
with center of mass `o ∈ interior P`, we formalize:
- orthogonal projections `faceProj` and face vectors `faceVec` (`q_i`),
- nondegenerate, weak, and degenerate stable static equilibria on facets (`def:stable`) and their
  count `S(P)` (`stableEquilibriumCount`),
- strict and weak face shadowing (`lem:1_dual`, `cor:q_sh_outwards`, `lem:2_dual`) and the face
  shadowing matrix `S̄(P)` (`def:shadowmatrix_dual`),
- the exact floor-sum formula for `S(P)` (`thm:dual`), proved unconditionally without genericity.

## Main declarations

- `Papers.«arxiv-2103.12769».faceProj`, `Papers.«arxiv-2103.12769».faceVec`
- `Papers.«arxiv-2103.12769».IsStableEquilibrium`,
  `Papers.«arxiv-2103.12769».IsWeakStableEquilibrium`,
  `Papers.«arxiv-2103.12769».stableEquilibriumCount`
- `Papers.«arxiv-2103.12769».FaceShadows`, `Papers.«arxiv-2103.12769».WeakFaceShadows`,
  `Papers.«arxiv-2103.12769».faceShadowingMatrix`
- `Papers.«arxiv-2103.12769».stableEquilibriumCount_eq_sum_floor`

## Source correspondence

- `def:stable` (`main.tex:235-238`) → `IsStableEquilibrium`, `stableEquilibriumCount`
- `thm:dual` (`main.tex:240-245`) → `stableEquilibriumCount_eq_sum_floor`
- `lem:1_dual`, `cor:q_sh_outwards`, `lem:2_dual`, `def:shadowmatrix_dual` (`main.tex:322-368`) →
  `faceShadows_iff`, `norm_lt_of_faceShadows`,
  `isStableEquilibrium_iff_forall_not_weakFaceShadows`, `faceShadowingMatrix`

## Formalization Notes

As in the vertex case (`Basic.lean`), distinct face distances do not exclude boundary right-angle
configurations `⟪q_j - q_i, q_j⟫ = 0` where `proj_{aff(f_i)}(o)` lies on the relative boundary of
`f_i` (a degenerate stable equilibrium). Thus `lem:1_dual` + `lem:2_dual` require weak shadowing
`⟪q_j - q_i, q_j⟫ ≤ 0` or the nondegeneracy condition `⟪q_j - q_i, q_j⟫ ≠ 0` (`j ≠ i`), while
`thm:dual` holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex Set

section FaceShadowingDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict face shadowing (`lem:1_dual`): face `q_j` strictly shadows face `q_i` if
`⟪q_j - q_i, q_j⟫ < 0`, equivalently `‖q_j‖ ^ 2 < ⟪q_i, q_j⟫`. -/
def FaceShadows (q_i q_j : E) : Prop :=
  ⟪q_j - q_i, q_j⟫ < 0

theorem faceShadows_def (q_i q_j : E) :
    FaceShadows q_i q_j = (⟪q_j - q_i, q_j⟫ < 0) := rfl

@[simp]
theorem faceShadows_iff {q_i q_j : E} :
    FaceShadows q_i q_j ↔ ⟪q_j - q_i, q_j⟫ < 0 := Iff.rfl

/-- Weak face shadowing: face `q_j` weakly shadows face `q_i` if `⟪q_j - q_i, q_j⟫ ≤ 0`,
equivalently `‖q_j‖ ^ 2 ≤ ⟪q_i, q_j⟫`, which prohibits `f_i` from carrying a nondegenerate stable
equilibrium. -/
def WeakFaceShadows (q_i q_j : E) : Prop :=
  ⟪q_j - q_i, q_j⟫ ≤ 0

theorem weakFaceShadows_def (q_i q_j : E) :
    WeakFaceShadows q_i q_j = (⟪q_j - q_i, q_j⟫ ≤ 0) := rfl

@[simp]
theorem weakFaceShadows_iff {q_i q_j : E} :
    WeakFaceShadows q_i q_j ↔ ⟪q_j - q_i, q_j⟫ ≤ 0 := Iff.rfl

theorem FaceShadows.weak {q_i q_j : E} (h : FaceShadows q_i q_j) :
    WeakFaceShadows q_i q_j := h.le

theorem faceShadows_iff_norm_sq_lt_inner {q_i q_j : E} :
    FaceShadows q_i q_j ↔ ‖q_j‖ ^ 2 < ⟪q_i, q_j⟫ := by
  simp only [faceShadows_iff, inner_sub_left, real_inner_self_eq_norm_sq, sub_lt_zero]

theorem weakFaceShadows_iff_norm_sq_le_inner {q_i q_j : E} :
    WeakFaceShadows q_i q_j ↔ ‖q_j‖ ^ 2 ≤ ⟪q_i, q_j⟫ := by
  simp only [weakFaceShadows_iff, inner_sub_left, real_inner_self_eq_norm_sq, sub_nonpos]

/-- Corollary `cor:q_sh_outwards` (strengthened to weak face shadowing with `q_i ≠ q_j`): if face
`f_j` weakly shadows face `f_i` and `q_i ≠ q_j`, then `‖q_j‖ < ‖q_i‖`. -/
theorem norm_lt_of_weakFaceShadows {q_i q_j : E} (hne : q_i ≠ q_j)
    (h : WeakFaceShadows q_i q_j) : ‖q_j‖ < ‖q_i‖ :=
  norm_lt_of_weakVertexShadows hne.symm h

/-- Corollary `cor:q_sh_outwards`: if face `f_j` strictly shadows face `f_i`, then
`‖q_j‖ < ‖q_i‖`. -/
theorem norm_lt_of_faceShadows {q_i q_j : E} (h : FaceShadows q_i q_j) :
    ‖q_j‖ < ‖q_i‖ :=
  norm_lt_of_vertexShadows h

/-- Face shadowing matrix `S̄(P)` (`def:shadowmatrix_dual`): entry `(i, j)` is
`Real.sign ⟪q j - q i, q j⟫`. -/
noncomputable def faceShadowingMatrix {F : ℕ} (q : Fin F → E) : Matrix (Fin F) (Fin F) ℝ :=
  Matrix.of fun i j ↦ Real.sign ⟪q j - q i, q j⟫

theorem faceShadowingMatrix_def {F : ℕ} (q : Fin F → E) :
    faceShadowingMatrix q = Matrix.of fun i j ↦ Real.sign ⟪q j - q i, q j⟫ := rfl

@[simp]
theorem faceShadowingMatrix_apply {F : ℕ} (q : Fin F → E) (i j : Fin F) :
    faceShadowingMatrix q i j = Real.sign ⟪q j - q i, q j⟫ := rfl

theorem faceShadowingMatrix_diag {F : ℕ} (q : Fin F → E) (i : Fin F) :
    faceShadowingMatrix q i i = 0 := by
  simp [faceShadowingMatrix_apply]

private lemma vectorSpan_eq_top_of_nonempty_interior {K : Set E} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; exact Submodule.zero_mem _
  · have htpos : 0 < r / (2 * ‖v‖) := by positivity
    set t : ℝ := r / (2 * ‖v‖)
    have hx0K : x₀ ∈ K := interior_subset hx₀
    have hmem : x₀ + t • v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos.le, show t * ‖v‖ = r / 2 by
          dsimp only [t]; field_simp [norm_ne_zero_iff.mpr hv]]
      linarith))
    have hsub : t • v ∈ vectorSpan ℝ K := by
      have := vsub_mem_vectorSpan ℝ hmem hx0K
      simpa [vsub_eq_sub] using this
    have hinv := Submodule.smul_mem (vectorSpan ℝ K) t⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at hinv

end FaceShadowingDefs

section FaceGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection of the center of mass `o` onto the affine span of a nonempty facet `F`.
Returns `o` if `F` is empty. -/
noncomputable def faceProj (o : E) (F : Set E) : E := by
  classical
  exact if h : F.Nonempty then
    h.some + (vectorSpan ℝ F).starProjection (o - h.some)
  else o

/-- Face vector `q` from the center of mass `o` to its orthogonal projection onto the affine
hyperplane spanned by a face `F`. -/
noncomputable def faceVec (o : E) (F : Set E) : E := faceProj o F - o

theorem faceVec_def (o : E) (F : Set E) : faceVec o F = faceProj o F - o := rfl

/-- The orthogonal projection `faceProj o F` lies in `affineSpan ℝ F` whenever `F` is nonempty. -/
theorem faceProj_mem_affineSpan {o : E} {F : Set E} (hF : F.Nonempty) :
    faceProj o F ∈ affineSpan ℝ F := by
  classical
  simp only [faceProj]
  split_ifs
  have h0 : hF.some ∈ affineSpan ℝ F := subset_affineSpan ℝ F hF.some_mem
  have hv : (vectorSpan ℝ F).starProjection (o - hF.some) ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact Submodule.starProjection_apply_mem (vectorSpan ℝ F) (o - hF.some)
  simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv h0

/-- The residual vector `o - faceProj o F` is orthogonal to `vectorSpan ℝ F`. -/
theorem sub_faceProj_mem_orthogonal {o : E} {F : Set E} (hF : F.Nonempty) :
    o - faceProj o F ∈ (vectorSpan ℝ F)ᗮ := by
  classical
  simp only [faceProj]
  split_ifs
  have hsub := Submodule.sub_starProjection_mem_orthogonal (K := vectorSpan ℝ F) (o - hF.some)
  convert hsub using 1
  abel

/-- Uniqueness characterization of `faceProj`: any point `p ∈ affineSpan ℝ F` whose residual
`o - p` is orthogonal to `vectorSpan ℝ F` equals `faceProj o F`. -/
theorem faceProj_eq_of_mem_affineSpan_of_sub_mem_orthogonal {o p : E} {F : Set E}
    (hp : p ∈ affineSpan ℝ F) (horth : o - p ∈ (vectorSpan ℝ F)ᗮ) :
    faceProj o F = p := by
  classical
  have hF : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hp' : p ∈ (⊥ : AffineSubspace ℝ E) := by simpa using hp
    exact AffineSubspace.notMem_bot ℝ E p hp'
  simp only [faceProj]
  split_ifs
  have hmem : p - hF.some ∈ vectorSpan ℝ F := by
    have h0 : hF.some ∈ affineSpan ℝ F := subset_affineSpan ℝ F hF.some_mem
    simpa [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hp h0
  have hsub : (o - hF.some) - (p - hF.some) ∈ (vectorSpan ℝ F)ᗮ := by
    simpa [sub_sub_sub_cancel_right] using horth
  have hproj := Submodule.eq_starProjection_of_mem_orthogonal hmem hsub
  rw [hproj]
  abel

/-- A facet `F` of a convex polytope `P` carries a (nondegenerate) stable static equilibrium point
with respect to center of mass `o` if the orthogonal projection of `o` onto `affineSpan ℝ F` lies
in the relative (intrinsic) interior of `F`. -/
def IsStableEquilibrium (P : Set E) (o : E) (F : Set E) : Prop :=
  IsFacet P F ∧ faceProj o F ∈ intrinsicInterior ℝ F

theorem isStableEquilibrium_def (P : Set E) (o : E) (F : Set E) :
    IsStableEquilibrium P o F = (IsFacet P F ∧ faceProj o F ∈ intrinsicInterior ℝ F) := rfl

@[simp]
theorem isStableEquilibrium_iff {P : Set E} {o : E} {F : Set E} :
    IsStableEquilibrium P o F ↔ IsFacet P F ∧ faceProj o F ∈ intrinsicInterior ℝ F := Iff.rfl

/-- A facet `F` of `P` carries a weak (possibly degenerate) stable static equilibrium if the
orthogonal projection of `o` onto `affineSpan ℝ F` belongs to `F`. -/
def IsWeakStableEquilibrium (P : Set E) (o : E) (F : Set E) : Prop :=
  IsFacet P F ∧ faceProj o F ∈ F

/-- A facet `F` of `P` carries a degenerate stable static equilibrium if the orthogonal projection
of `o` onto `affineSpan ℝ F` lies on the relative boundary `intrinsicFrontier ℝ F`. -/
def IsDegenerateStableEquilibrium (P : Set E) (o : E) (F : Set E) : Prop :=
  IsFacet P F ∧ faceProj o F ∈ intrinsicFrontier ℝ F

/-- Number `S(P)` of nondegenerate stable static equilibrium facets of `P` with respect to center
of mass `o`. -/
noncomputable def stableEquilibriumCount (P : Set E) (o : E) : ℕ :=
  {F : Set E | IsStableEquilibrium P o F}.ncard

theorem stableEquilibriumCount_def (P : Set E) (o : E) :
    stableEquilibriumCount P o = {F : Set E | IsStableEquilibrium P o F}.ncard := rfl

/-- `S(P) ≤ F`: the number of stable equilibria does not exceed the number of facets. -/
theorem stableEquilibriumCount_le_card_facets {P : Set E} (hP : IsPolytope P) (o : E) :
    stableEquilibriumCount P o ≤ {F : Set E | IsFacet P F}.ncard :=
  Set.ncard_le_ncard (fun _ hF ↦ hF.1) hP.finite_facets

/-- The affine span of a facet `F` of a full-dimensional set `P` equals the supporting
hyperplane `{x | ⟪x, u⟫ = c}` determined by a unit normal `u ∈ normalCone P F`. -/
lemma affineSpan_facet_eq_hyperplane {P F : Set E}
    (hPint : (interior P).Nonempty) (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ normalCone P F) {c : ℝ} (hc : ∀ x ∈ F, ⟪x, u⟫ = c) :
    (affineSpan ℝ F : Set E) = {x : E | ⟪x, u⟫ = c} := by
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_norm
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  have hle_dir : (affineSpan ℝ F).direction ≤ (Submodule.span ℝ {u})ᗮ := by
    rw [direction_affineSpan]
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hsub := normalCone_subset_orthogonal_vectorSpan P F hu_mem
    rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hsub
    rw [real_inner_comm]
    exact hsub v hv
  have hdim_F : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Module.finrank ℝ E := by
    rw [direction_affineSpan, hF.finrank_vectorSpan,
      vectorSpan_eq_top_of_nonempty_interior hPint, finrank_top]
  have hdim_orth : Module.finrank ℝ (Submodule.span ℝ {u})ᗮ + 1 = Module.finrank ℝ E := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    rw [finrank_span_singleton hu_ne] at h
    omega
  have hdir_eq : (affineSpan ℝ F).direction = (Submodule.span ℝ {u})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle_dir (by omega)
  ext x
  simp only [SetLike.mem_coe, mem_ofPred_eq]
  have hy₀_mem : y₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hy₀
  constructor
  · intro hx
    have hv : x -ᵥ y₀ ∈ (affineSpan ℝ F).direction :=
      AffineSubspace.vsub_mem_direction hx hy₀_mem
    rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
      vsub_eq_sub, inner_sub_left, hc y₀ hy₀, sub_eq_zero] at hv
    exact hv
  · intro hx
    have hv : x -ᵥ y₀ ∈ (affineSpan ℝ F).direction := by
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
        vsub_eq_sub, inner_sub_left, hc y₀ hy₀, hx, sub_self]
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hv hy₀_mem
    simpa [vsub_vadd] using hadd

/-- For a full-dimensional set `P`, facet `F`, and unit outward normal `u ∈ normalCone P F` with
support value `c`, the orthogonal projection of `o` onto `affineSpan ℝ F` is
`o + (c - ⟪o, u⟫) • u`, and `faceVec o F = (c - ⟪o, u⟫) • u`. -/
theorem faceProj_and_faceVec_of_isFacet {P F : Set E}
    (hPint : (interior P).Nonempty) (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ normalCone P F) {c : ℝ} (hc : ∀ x ∈ F, ⟪x, u⟫ = c) (o : E) :
    faceProj o F = o + (c - ⟪o, u⟫) • u ∧ faceVec o F = (c - ⟪o, u⟫) • u := by
  have : Nonempty (affineSpan ℝ F) :=
    ⟨⟨hF.nonempty.some, subset_affineSpan ℝ F hF.nonempty.some_mem⟩⟩
  have hspan := affineSpan_facet_eq_hyperplane hPint hF hu_norm hu_mem hc
  have hu_sq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  set p : E := o + (c - ⟪o, u⟫) • u
  have hp_mem : p ∈ affineSpan ℝ F := by
    change p ∈ (affineSpan ℝ F : Set E)
    rw [hspan, mem_ofPred_eq, inner_add_left, real_inner_smul_left, hu_sq]
    ring
  have horth : o - p ∈ (vectorSpan ℝ F)ᗮ := by
    rw [show o - p = -(c - ⟪o, u⟫) • u by
      dsimp only [p]; rw [neg_smul]; abel]
    exact Submodule.smul_mem _ _ (normalCone_subset_orthogonal_vectorSpan P F hu_mem)
  have hfp : faceProj o F = p :=
    faceProj_eq_of_mem_affineSpan_of_sub_mem_orthogonal hp_mem horth
  refine ⟨hfp, ?_⟩
  rw [faceVec_def, hfp]
  dsimp only [p]
  rw [add_sub_cancel_left]

/-- For an interior point `o ∈ interior P` and facet `F` with outward unit normal `u` and support
value `c`, the distance `c - ⟪o, u⟫` is strictly positive, so `faceVec o F ≠ 0`. -/
lemma support_sub_inner_pos_of_mem_interior {P F : Set E} (hP : IsPolytope P)
    {o : E} (ho : o ∈ interior P) (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ normalCone P F) {c : ℝ} (hc : ∀ x ∈ F, ⟪x, u⟫ = c) :
    0 < c - ⟪o, u⟫ := by
  obtain ⟨y, hyF⟩ := hF.nonempty
  have hle : ⟪o, u⟫ ≤ c := by
    rw [← hc y hyF]
    exact (hu_mem hyF).2 o (interior_subset ho)
  refine sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦ hF.ne ?_)
  have hsupp : F = supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet ⟨o, ho⟩ hF hu_norm hu_mem).1
  have hoF : o ∈ F := by
    rw [hsupp, mem_supportFaceSet_iff]
    exact ⟨interior_subset ho, fun z hz ↦ by
      rw [heq, ← hc y hyF]; exact (hu_mem hyF).2 z hz⟩
  exact IsExposed.eq_of_mem_intrinsicInterior (isFace_iff.mp hF.isFace) hoF
    (interior_subset_intrinsicInterior ho)

/-- Exact characterization of nondegenerate stable equilibria via weak face shadowing
(unconditional version of Lemmas `lem:1_dual` and `lem:2_dual`): for a convex polytope `P` with
`o ∈ interior P` and facet `F` of `P`, `F` carries a nondegenerate stable equilibrium if and only
if no other facet `G` of `P` weakly shadows `F`. -/
theorem isStableEquilibrium_iff_forall_not_weakFaceShadows {P F : Set E} (hP : IsPolytope P)
    {o : E} (ho : o ∈ interior P) (hF : IsFacet P F) :
    IsStableEquilibrium P o F ↔
      ∀ G : Set E, IsFacet P G → G ≠ F → ¬ WeakFaceShadows (faceVec o F) (faceVec o G) := by
  classical
  obtain ⟨u, c, huc, hP_inter⟩ := hP.eq_iInter_facet_halfspace ⟨o, ho⟩
  have hq : ∀ G : {G : Set E // IsFacet P G},
      faceProj o G.1 = o + (c G - ⟪o, u G⟫) • u G ∧
        faceVec o G.1 = (c G - ⟪o, u G⟫) • u G ∧
        0 < c G - ⟪o, u G⟫ := fun G ↦ by
    have h12 := faceProj_and_faceVec_of_isFacet ⟨o, ho⟩ G.2 (huc G).1 (huc G).2.1
      (huc G).2.2.2 o
    have h3 := support_sub_inner_pos_of_mem_interior hP ho G.2 (huc G).1 (huc G).2.1
      (huc G).2.2.2
    exact ⟨h12.1, h12.2, h3⟩
  have hsh_iff : ∀ (G : {G : Set E // IsFacet P G}),
      ¬ WeakFaceShadows (faceVec o F) (faceVec o G.1) ↔ ⟪faceProj o F, u G⟫ < c G := by
    intro G
    rw [weakFaceShadows_iff_norm_sq_le_inner, not_le, faceVec_def, (hq G).2.1]
    have hnorm : ‖(c G - ⟪o, u G⟫) • u G‖ ^ 2 = (c G - ⟪o, u G⟫) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hq G).2.2.le, (huc G).1, mul_one]
    have hinner : ⟪faceProj o F - o, (c G - ⟪o, u G⟫) • u G⟫ =
        (c G - ⟪o, u G⟫) * (⟪faceProj o F, u G⟫ - ⟪o, u G⟫) := by
      rw [real_inner_smul_right, inner_sub_left]
    rw [hnorm, hinner]
    have hpos := (hq G).2.2
    constructor
    · intro hlt; nlinarith
    · intro hlt; nlinarith
  have hmem_F_iff : ∀ x ∈ affineSpan ℝ F,
      x ∈ F ↔ ∀ G : {G : Set E // IsFacet P G}, ⟪x, u G⟫ ≤ c G := by
    intro x hx
    constructor
    · intro hxF G
      have hxP : x ∈ P := hF.isFace.subset hxF
      rw [hP_inter, mem_iInter] at hxP
      exact hxP G
    · intro hle
      have hxP : x ∈ P := by
        rw [hP_inter, mem_iInter]; exact hle
      have hspan := affineSpan_facet_eq_hyperplane ⟨o, ho⟩ hF (huc ⟨F, hF⟩).1
        (huc ⟨F, hF⟩).2.1 (huc ⟨F, hF⟩).2.2.2
      have hxe : ⟪x, u ⟨F, hF⟩⟫ = c ⟨F, hF⟩ := by
        have hx' : x ∈ (affineSpan ℝ F : Set E) := hx
        rwa [hspan, mem_ofPred_eq] at hx'
      have hFsupp : F = supportFaceSet P (u ⟨F, hF⟩) := (huc ⟨F, hF⟩).2.2.1
      rw [hFsupp, mem_supportFaceSet_iff]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      rw [hP_inter, mem_iInter] at hyP
      rw [hxe]
      exact hyP ⟨F, hF⟩
  have hproj_mem_span : faceProj o F ∈ affineSpan ℝ F := faceProj_mem_affineSpan hF.nonempty
  rw [isStableEquilibrium_iff]
  constructor
  · rintro ⟨-, hint⟩ G hG hGF
    rw [hsh_iff ⟨G, hG⟩]
    have hprojF : faceProj o F ∈ F := intrinsicInterior_subset hint
    have hle : ⟪faceProj o F, u ⟨G, hG⟩⟫ ≤ c ⟨G, hG⟩ :=
      (hmem_F_iff _ hproj_mem_span).mp hprojF ⟨G, hG⟩
    refine lt_of_le_of_ne hle fun heq ↦ hGF ?_
    let g : E →ᵃ[ℝ] ℝ :=
      { toFun := fun y ↦ c ⟨G, hG⟩ - ⟪y, u ⟨G, hG⟩⟫
        linear := -(innerSL ℝ (u ⟨G, hG⟩)).toLinearMap
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, inner_add_left]
          rw [real_inner_comm (u ⟨G, hG⟩) p, real_inner_comm (u ⟨G, hG⟩) v]
          ring }
    have hg_nonneg : ∀ y ∈ F, 0 ≤ g y := fun y hy ↦ by
      have hyP : y ∈ P := hF.isFace.subset hy
      rw [hP_inter, mem_iInter] at hyP
      have hyG : ⟪y, u ⟨G, hG⟩⟫ ≤ c ⟨G, hG⟩ := hyP ⟨G, hG⟩
      change 0 ≤ c ⟨G, hG⟩ - ⟪y, u ⟨G, hG⟩⟫
      linarith
    have hg_zero : g (faceProj o F) = 0 := by
      change c ⟨G, hG⟩ - ⟪faceProj o F, u ⟨G, hG⟩⟫ = 0
      linarith
    have hFsubG : F ⊆ G := by
      intro y hyF
      have hgy : g y = 0 :=
        TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg hint hg_zero hyF
      have hye : ⟪y, u ⟨G, hG⟩⟫ = c ⟨G, hG⟩ := by
        change c ⟨G, hG⟩ - ⟪y, u ⟨G, hG⟩⟫ = 0 at hgy; linarith
      have hGsupp : G = supportFaceSet P (u ⟨G, hG⟩) := (huc ⟨G, hG⟩).2.2.1
      rw [hGsupp, mem_supportFaceSet_iff]
      refine ⟨hF.isFace.subset hyF, fun z hzP ↦ ?_⟩
      rw [hP_inter, mem_iInter] at hzP
      rw [hye]
      exact hzP ⟨G, hG⟩
    have hG_fin : Module.finrank ℝ (vectorSpan ℝ G) = Module.finrank ℝ (vectorSpan ℝ F) := by
      have h1 := hG.finrank_vectorSpan
      have h2 := hF.finrank_vectorSpan
      omega
    have hdir_eq : (affineSpan ℝ F).direction = (affineSpan ℝ G).direction :=
      Submodule.eq_of_le_of_finrank_eq
        (AffineSubspace.direction_le (affineSpan_mono ℝ hFsubG))
        (by rw [direction_affineSpan, direction_affineSpan, hG_fin])
    have hspan_eq : affineSpan ℝ F = affineSpan ℝ G := by
      obtain ⟨y₀, hy₀⟩ := hF.nonempty
      have hy₀F : y₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hy₀
      have hy₀G : y₀ ∈ affineSpan ℝ G := subset_affineSpan ℝ G (hFsubG hy₀)
      ext z
      constructor
      · intro hz
        exact affineSpan_mono ℝ hFsubG hz
      · intro hz
        have hv : z -ᵥ y₀ ∈ (affineSpan ℝ F).direction := by
          rw [hdir_eq]; exact AffineSubspace.vsub_mem_direction hz hy₀G
        simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hy₀F
    have hFG_eq : F = G := by
      refine Subset.antisymm hFsubG fun y hyG ↦ ?_
      have hy_spanF : y ∈ affineSpan ℝ F := by
        rw [hspan_eq]; exact subset_affineSpan ℝ G hyG
      exact (hmem_F_iff y hy_spanF).mpr fun H ↦ by
        have hyP : y ∈ P := hG.isFace.subset hyG
        rw [hP_inter, mem_iInter] at hyP; exact hyP H
    exact hFG_eq.symm
  · intro hall
    refine ⟨hF, ?_⟩
    have hlt_all : ∀ G : {G : Set E // IsFacet P G}, G.1 ≠ F → ⟪faceProj o F, u G⟫ < c G :=
      fun G hGF ↦ (hsh_iff G).mp (hall G.1 G.2 hGF)
    have hU_open : IsOpen (⋂ G : {G : Set E // IsFacet P G ∧ G ≠ F},
        {y : E | ⟪y, u ⟨G.1, G.2.1⟩⟫ < c ⟨G.1, G.2.1⟩}) := by
      have hfin_set : {G : Set E | IsFacet P G ∧ G ≠ F}.Finite :=
        hP.finite_facets.subset (fun _ h ↦ h.1)
      have : Finite {G : Set E // IsFacet P G ∧ G ≠ F} := hfin_set.to_subtype
      refine isOpen_iInter_of_finite fun G ↦ ?_
      exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hproj_mem_U : faceProj o F ∈ ⋂ G : {G : Set E // IsFacet P G ∧ G ≠ F},
        {y : E | ⟪y, u ⟨G.1, G.2.1⟩⟫ < c ⟨G.1, G.2.1⟩} := by
      rw [mem_iInter]
      intro G
      exact hlt_all ⟨G.1, G.2.1⟩ G.2.2
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨hproj_mem_span, ?_⟩
    filter_upwards [hU_open.mem_nhds hproj_mem_U] with y hy hy_span
    rw [hmem_F_iff y hy_span]
    intro G
    by_cases hGF : G.1 = F
    · have hGeq : G = ⟨F, hF⟩ := Subtype.ext hGF
      rw [hGeq]
      have hspan := affineSpan_facet_eq_hyperplane ⟨o, ho⟩ hF (huc ⟨F, hF⟩).1
        (huc ⟨F, hF⟩).2.1 (huc ⟨F, hF⟩).2.2.2
      have hy' : y ∈ (affineSpan ℝ F : Set E) := hy_span
      rw [hspan, mem_ofPred_eq] at hy'
      exact hy'.le
    · rw [mem_iInter] at hy
      exact (hy ⟨G.1, G.2, hGF⟩).le

/-- Weak-equilibrium form of Lemma `lem:2_dual`: for a convex polytope `P` with `o ∈ interior P`
and facet `F`, `F` carries a weak (possibly degenerate) stable equilibrium if and only if no other
facet `G` strictly shadows `F`. -/
theorem isWeakStableEquilibrium_iff_forall_not_faceShadows {P F : Set E} (hP : IsPolytope P)
    {o : E} (ho : o ∈ interior P) (hF : IsFacet P F) :
    IsWeakStableEquilibrium P o F ↔
      ∀ G : Set E, IsFacet P G → G ≠ F → ¬ FaceShadows (faceVec o F) (faceVec o G) := by
  classical
  obtain ⟨u, c, huc, hP_inter⟩ := hP.eq_iInter_facet_halfspace ⟨o, ho⟩
  have hq : ∀ G : {G : Set E // IsFacet P G},
      faceVec o G.1 = (c G - ⟪o, u G⟫) • u G ∧ 0 < c G - ⟪o, u G⟫ := fun G ↦
    ⟨(faceProj_and_faceVec_of_isFacet ⟨o, ho⟩ G.2 (huc G).1 (huc G).2.1 (huc G).2.2.2 o).2,
      support_sub_inner_pos_of_mem_interior hP ho G.2 (huc G).1 (huc G).2.1 (huc G).2.2.2⟩
  have hsh_iff : ∀ (G : {G : Set E // IsFacet P G}),
      ¬ FaceShadows (faceVec o F) (faceVec o G.1) ↔ ⟪faceProj o F, u G⟫ ≤ c G := by
    intro G
    rw [faceShadows_iff_norm_sq_lt_inner, not_lt, faceVec_def, (hq G).1]
    have hnorm : ‖(c G - ⟪o, u G⟫) • u G‖ ^ 2 = (c G - ⟪o, u G⟫) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hq G).2.le, (huc G).1, mul_one]
    have hinner : ⟪faceProj o F - o, (c G - ⟪o, u G⟫) • u G⟫ =
        (c G - ⟪o, u G⟫) * (⟪faceProj o F, u G⟫ - ⟪o, u G⟫) := by
      rw [real_inner_smul_right, inner_sub_left]
    rw [hnorm, hinner]
    have hpos := (hq G).2
    constructor
    · intro hle; nlinarith
    · intro hle; nlinarith
  have hproj_mem_span : faceProj o F ∈ affineSpan ℝ F := faceProj_mem_affineSpan hF.nonempty
  have hproj_eq_c : ⟪faceProj o F, u ⟨F, hF⟩⟫ = c ⟨F, hF⟩ := by
    have hspan := affineSpan_facet_eq_hyperplane ⟨o, ho⟩ hF (huc ⟨F, hF⟩).1
      (huc ⟨F, hF⟩).2.1 (huc ⟨F, hF⟩).2.2.2
    have hx' : faceProj o F ∈ (affineSpan ℝ F : Set E) := hproj_mem_span
    rwa [hspan, mem_ofPred_eq] at hx'
  constructor
  · rintro ⟨-, hmem⟩ G hG _
    rw [hsh_iff ⟨G, hG⟩]
    have hxP : faceProj o F ∈ P := hF.isFace.subset hmem
    rw [hP_inter, mem_iInter] at hxP
    exact hxP ⟨G, hG⟩
  · intro hall
    refine ⟨hF, ?_⟩
    have hxP : faceProj o F ∈ P := by
      rw [hP_inter, mem_iInter]
      intro G
      rw [mem_ofPred_eq]
      by_cases hGF : G.1 = F
      · have hGeq : G = ⟨F, hF⟩ := Subtype.ext hGF
        rw [hGeq, hproj_eq_c]
      · exact (hsh_iff G).mp (hall G.1 G.2 hGF)
    have hFsupp : F = supportFaceSet P (u ⟨F, hF⟩) := (huc ⟨F, hF⟩).2.2.1
    have hmem_supp : faceProj o F ∈ supportFaceSet P (u ⟨F, hF⟩) := by
      rw [mem_supportFaceSet_iff]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      rw [hP_inter, mem_iInter] at hyP
      rw [hproj_eq_c]
      exact hyP ⟨F, hF⟩
    rwa [← hFsupp] at hmem_supp

/-- Repaired strict-shadowing Lemma `lem:2_dual`: under the nondegeneracy condition that no other
facet `G ≠ F` satisfies `⟪faceVec o G - faceVec o F, faceVec o G⟫ = 0`, facet `F` carries a
nondegenerate stable equilibrium if and only if no other facet strictly shadows `F`. -/
theorem isStableEquilibrium_iff_forall_not_faceShadows_of_nondeg {P F : Set E} (hP : IsPolytope P)
    {o : E} (ho : o ∈ interior P) (hF : IsFacet P F)
    (hnd : ∀ G : Set E, IsFacet P G → G ≠ F →
      ⟪faceVec o G - faceVec o F, faceVec o G⟫ ≠ 0) :
    IsStableEquilibrium P o F ↔
      ∀ G : Set E, IsFacet P G → G ≠ F → ¬ FaceShadows (faceVec o F) (faceVec o G) := by
  rw [isStableEquilibrium_iff_forall_not_weakFaceShadows hP ho hF]
  refine ⟨fun h G hG hGF hsh ↦ h G hG hGF hsh.weak, fun h G hG hGF hsh ↦ ?_⟩
  exact h G hG hGF (lt_of_le_of_ne hsh (hnd G hG hGF))

/-- **Theorem `thm:dual`**: for any convex polytope `P` with center of mass `o ∈ interior P` and
`F ≥ 2` facets enumerated by a bijection `f : Fin F ≃ {G : Set E // IsFacet P G}`, the number
`S(P)` of nondegenerate stable static equilibria equals the exact floor sum over the face
shadowing matrix. This holds unconditionally without any genericity hypothesis. -/
theorem stableEquilibriumCount_eq_sum_floor {P : Set E} (hP : IsPolytope P)
    {F : ℕ} (hF : 2 ≤ F) {o : E} (ho : o ∈ interior P)
    (f : Fin F ≃ {G : Set E // IsFacet P G}) :
    (stableEquilibriumCount P o : ℤ) =
      ∑ i : Fin F,
        ⌊(1 : ℝ) / 2 +
          (∑ j : Fin F,
            Real.sign ⟪faceVec o (f j).1 - faceVec o (f i).1,
              faceVec o (f j).1⟫) / (2 * ((F : ℝ) - 1))⌋ := by
  classical
  have hterm : ∀ i : Fin F,
      ⌊(1 : ℝ) / 2 +
        (∑ j : Fin F,
          Real.sign ⟪faceVec o (f j).1 - faceVec o (f i).1,
            faceVec o (f j).1⟫) / (2 * ((F : ℝ) - 1))⌋ =
        if IsStableEquilibrium P o (f i).1 then (1 : ℤ) else 0 := by
    intro i
    rw [floor_half_add_sign_sum_eq_ite hF i
      (fun j ↦ Real.sign ⟪faceVec o (f j).1 - faceVec o (f i).1, faceVec o (f j).1⟫)
      (by simp) (fun j ↦ Real.sign_apply_eq _)]
    congr 1
    rw [propext_iff]
    rw [isStableEquilibrium_iff_forall_not_weakFaceShadows hP ho (f i).2]
    constructor
    · intro h G hG hGF hsh
      let j : Fin F := f.symm ⟨G, hG⟩
      have hjne : j ≠ i := fun heq ↦ hGF (by
        have := congrArg (fun k ↦ (f k).1) heq
        simpa [j] using this)
      have h1 : Real.sign ⟪faceVec o G - faceVec o (f i).1, faceVec o G⟫ = 1 := by
        simpa [j] using h j hjne
      have hpos : ¬ WeakFaceShadows (faceVec o (f i).1) (faceVec o G) := by
        rw [weakFaceShadows_iff, not_le]
        rcases lt_trichotomy ⟪faceVec o G - faceVec o (f i).1, faceVec o G⟫ 0 with
          hlt | heq | hgt
        · rw [Real.sign_of_neg hlt] at h1; norm_num at h1
        · rw [heq, Real.sign_zero] at h1; norm_num at h1
        · exact hgt
      exact hpos hsh
    · intro h j hji
      have hfne : (f j).1 ≠ (f i).1 := fun heq ↦ hji (f.injective (Subtype.ext heq))
      have hnot := h (f j).1 (f j).2 hfne
      rw [weakFaceShadows_iff, not_le] at hnot
      exact Real.sign_of_pos hnot
  simp_rw [hterm, Finset.sum_boole]
  rw [stableEquilibriumCount_def]
  have hset : {G : Set E | IsStableEquilibrium P o G} =
      (fun i : Fin F ↦ (f i).1) '' {i : Fin F | IsStableEquilibrium P o (f i).1} := by
    ext G
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hG
      exact ⟨f.symm ⟨G, hG.1⟩, by simpa using hG, by simp⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  have hinj : Function.Injective (fun i : Fin F ↦ (f i).1) :=
    Subtype.val_injective.comp f.injective
  rw [hset, Set.ncard_image_of_injective _ hinj]
  have hfin : ({i : Fin F | IsStableEquilibrium P o (f i).1}).ncard =
      (Finset.univ.filter fun i : Fin F ↦ IsStableEquilibrium P o (f i).1).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  rw [hfin]

end FaceGeometry

end Papers.arxiv_2103_12769
