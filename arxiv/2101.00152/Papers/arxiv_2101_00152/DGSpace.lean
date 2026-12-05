module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discontinuous Galerkin Finite Element Space and Piecewise $L^2$ Projection

This module formalizes the broken degree-`k` polynomial discontinuous Galerkin (DG) Hilbert
subspace $V_h \le L^2(\Omega)$ on a $(\sigma, Q)$-conforming simplicial mesh, the cellwise
polynomial extractor and assembly linear isomorphism $V_h \simeq \prod_{K \in \mathcal{T}_h}
P^k(K)$, exact dimension $\dim V_h = |\mathcal{T}_h| \binom{d+k}{k}$, canonical embeddings from
global polynomials and conforming Lagrange elements, and the piecewise $L^2$-orthogonal projection
$\Pi : L^2(\Omega) \to V_h$ in Lean under standard Lean axioms for Hailiang Liu and Peimeng
Yin, *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.dgSubmodule`: the DG subspace
  $V_h = \{v \in L^2(\Omega) : v|_K \in P^k(K)\ \forall K \in \mathcal{T}_h\}$.
* `Papers.arxiv_2101_00152.dgCellPoly`, `Papers.arxiv_2101_00152.dgAssemble`,
  `Papers.arxiv_2101_00152.dgCellPolyEquiv`: unique cellwise polynomial representative,
  assembly operator, and linear equivalence $V_h \simeq \prod_{K \in \mathcal{T}_h} P^k(K)$.
* `Papers.arxiv_2101_00152.finrank_dgSubmodule`,
  `Papers.arxiv_2101_00152.finrank_dgSubmodule_pos`: exact dimension and nontriviality of $V_h$.
* `Papers.arxiv_2101_00152.dgPolyEmbed`, `Papers.arxiv_2101_00152.dgConst`,
  `Papers.arxiv_2101_00152.scalarFEToDG`: embeddings of global polynomials, constants, and
  conforming scalar finite elements into $V_h$.
* `Papers.arxiv_2101_00152.dgProj`,
  `Papers.arxiv_2101_00152.setIntegral_dgCellPoly_dgProj_mul`: piecewise $L^2$-orthogonal
  projection $\Pi : L^2(\Omega) \to V_h$ and its cellwise variational characterization.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 2, broken polynomial space $V_h$ and initial $L^2$ projection $\Pi$: `dgSubmodule`,
  `dgCellPoly`, `dgAssemble`, `dgCellPolyEquiv`, `finrank_dgSubmodule`, `dgProj`,
  `setIntegral_dgCellPoly_dgProj_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section DGSpaceAndProjection

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

private lemma restrict_closedInterior_eq_restrict_domain_inter' [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (volume.restrict Ω).restrict T.closedInterior = volume.restrict T.closedInterior := by
  have h1 := FiniteElement.ae_eq_volume_interior_closedInterior T
  have hsub : interior T.closedInterior ⊆ T.closedInterior ∩ Ω :=
    fun _ hx ↦ ⟨interior_subset hx, hmesh.interior_subset hT hx⟩
  have hae : (T.closedInterior ∩ Ω : Set Euc[d]) =ᵐ[volume] T.closedInterior := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
    · have hdiff : T.closedInterior \ (T.closedInterior ∩ Ω) ⊆
          T.closedInterior \ interior T.closedInterior :=
        Set.sdiff_subset_sdiff_right hsub
      exact measure_mono_null hdiff ((ae_eq_set.mp h1).2)
  rw [Measure.restrict_restrict (FiniteElement.isClosed_closedInterior T).measurableSet]
  exact Measure.restrict_congr_set hae

private lemma ae_eq_on_closedInterior_of_ae_eq_domain [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) {f g : Euc[d] → ℝ}
    (hfg : f =ᵐ[volume.restrict Ω] g) :
    f =ᵐ[volume.restrict T.closedInterior] g := by
  rw [← restrict_closedInterior_eq_restrict_domain_inter' hmesh hT]
  exact ae_restrict_of_ae hfg

private lemma polyFun_eq_of_ae_eq_closedInterior [NeZero d] {k : ℕ} (T : MeshSimplex[d])
    {p₁ p₂ : Euc[d] → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule Euc[d] k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Euc[d] k)
    (hae : p₁ =ᵐ[volume.restrict T.closedInterior] p₂) :
    p₁ = p₂ := by
  have hc₁ : Continuous p₁ :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp₁).1.continuous
  have hc₂ : Continuous p₂ :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp₂).1.continuous
  have hae_int : p₁ =ᵐ[volume.restrict (interior T.closedInterior)] p₂ :=
    (Measure.restrict_congr_set
      (FiniteElement.ae_eq_volume_interior_closedInterior T)).symm ▸ hae
  have heq_int : Set.EqOn p₁ p₂ (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq hae_int isOpen_interior hc₁.continuousOn hc₂.continuousOn
  have hne : (interior (interior T.closedInterior)).Nonempty := by
    rw [interior_interior]
    exact FiniteElement.nonempty_interior_closedInterior T
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hne
    (Submodule.sub_mem _ hp₁ hp₂) fun x hx ↦ sub_eq_zero.mpr (heq_int hx))

/-- The discontinuous Galerkin finite element space
$V_h = \{v \in L^2(\Omega) : v|_K \in P^k(K)\ \forall K \in \mathcal{T}_h\}$
on a $(\sigma, Q)$-conforming simplicial mesh. -/
def dgSubmodule [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) where
  carrier := {v | ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
    (v : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] p}
  zero_mem' T hT := by
    exact ⟨0, Submodule.zero_mem _,
      ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT (Lp.coeFn_zero ℝ 2 (volume.restrict Ω))⟩
  add_mem' {v₁ v₂} hv₁ hv₂ T hT := by
    obtain ⟨p₁, hp₁, h₁⟩ := hv₁ T hT
    obtain ⟨p₂, hp₂, h₂⟩ := hv₂ T hT
    have hadd : ((v₁ + v₂ : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
        =ᵐ[volume.restrict T.closedInterior] (v₁ : Euc[d] → ℝ) + (v₂ : Euc[d] → ℝ) :=
      ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT (Lp.coeFn_add v₁ v₂)
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, hadd.trans ?_⟩
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp [hx₁, hx₂]
  smul_mem' c {v} hv T hT := by
    obtain ⟨p, hp, h⟩ := hv T hT
    have hsm : ((c • v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
        =ᵐ[volume.restrict T.closedInterior] c • (v : Euc[d] → ℝ) :=
      ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT (Lp.coeFn_smul c v)
    refine ⟨c • p, Submodule.smul_mem _ c hp, hsm.trans ?_⟩
    filter_upwards [h] with x hx
    simp [hx]

theorem dgSubmodule_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    (dgSubmodule hmesh k : Set (Lp ℝ 2 (volume.restrict Ω))) =
      {v : Lp ℝ 2 (volume.restrict Ω) |
        ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
          (v : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] p} :=
  rfl

@[simp, grind =]
theorem mem_dgSubmodule_iff [NeZero d] {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ dgSubmodule hmesh k ↔
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
        (v : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] p :=
  Iff.rfl

theorem existsUnique_dgCellPoly [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {T : MeshSimplex[d]} (hT : T ∈ mesh) (v : dgSubmodule hmesh k) :
    ∃! p : Module.polyFunSubmodule Euc[d] k,
      ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] p.1 := by
  obtain ⟨p, hp, hae⟩ := v.2 T hT
  refine ⟨⟨p, hp⟩, hae, fun q hq ↦ Subtype.ext ?_⟩
  exact polyFun_eq_of_ae_eq_closedInterior T q.2 hp (hq.symm.trans hae)

/-- Bundled linear map extracting the unique degree-`≤ k` polynomial representative of a DG
function $v \in V_h$ on cell $T \in \mathcal{T}_h$. -/
def dgCellPoly [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    dgSubmodule hmesh k →ₗ[ℝ] Module.polyFunSubmodule Euc[d] k where
  toFun v := (existsUnique_dgCellPoly hmesh hT v).choose
  map_add' v₁ v₂ := by
    refine ((existsUnique_dgCellPoly hmesh hT (v₁ + v₂)).choose_spec.2 _ ?_).symm
    have hadd : ((v₁ + v₂ : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
        =ᵐ[volume.restrict T.closedInterior]
        ((v₁ : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) +
          ((v₂ : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :=
      ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT (Lp.coeFn_add v₁.1 v₂.1)
    have h₁ := (existsUnique_dgCellPoly hmesh hT v₁).choose_spec.1
    have h₂ := (existsUnique_dgCellPoly hmesh hT v₂).choose_spec.1
    refine hadd.trans ?_
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp [hx₁, hx₂]
  map_smul' c v := by
    refine ((existsUnique_dgCellPoly hmesh hT (c • v)).choose_spec.2 _ ?_).symm
    have hsm : ((c • v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
        =ᵐ[volume.restrict T.closedInterior]
        c • ((v : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :=
      ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT (Lp.coeFn_smul c v.1)
    have hv := (existsUnique_dgCellPoly hmesh hT v).choose_spec.1
    refine hsm.trans ?_
    filter_upwards [hv] with x hx
    simp [hx]

theorem ae_eq_dgCellPoly [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (v : dgSubmodule hmesh k) :
    ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior]
      (dgCellPoly hmesh hT v : Euc[d] → ℝ) :=
  (existsUnique_dgCellPoly hmesh hT v).choose_spec.1

theorem dgCellPoly_unique [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) {v : dgSubmodule hmesh k}
    {p : Module.polyFunSubmodule Euc[d] k}
    (hp : ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior]
      (p : Euc[d] → ℝ)) :
    dgCellPoly hmesh hT v = p :=
  ((existsUnique_dgCellPoly hmesh hT v).choose_spec.2 p hp).symm

theorem setIntegral_eq_dgCellPoly [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {T : MeshSimplex[d]} (hT : T ∈ mesh) (v : dgSubmodule hmesh k) (F : Euc[d] → ℝ → ℝ) :
    ∫ x in T.closedInterior, F x ((v : Lp ℝ 2 (volume.restrict Ω)) x) =
      ∫ x in T.closedInterior, F x ((dgCellPoly hmesh hT v : Euc[d] → ℝ) x) :=
  integral_congr_ae ((ae_eq_dgCellPoly hmesh hT v).mono fun x hx ↦ congrArg (F x) hx)

private lemma aeDisjoint_mesh_closedInterior [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    Pairwise (Function.onFun (AEDisjoint volume) fun T : mesh ↦ T.1.closedInterior) := by
  intro T₁ T₂ hne
  have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (Subtype.ext h)
  refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
    (FiniteElement.volume_frontier_closedInterior_eq_zero T₁.1)
    (FiniteElement.volume_frontier_closedInterior_eq_zero T₂.1))
  by_cases hi₁ : x ∈ interior T₁.1.closedInterior
  · exact Or.inr ((FiniteElement.isClosed_closedInterior T₂.1).frontier_eq ▸
      ⟨hx₂, Set.disjoint_left.mp (hmesh.disjoint_interior T₁.2 T₂.2 hTne) hi₁⟩)
  · exact Or.inl ((FiniteElement.isClosed_closedInterior T₁.1).frontier_eq ▸ ⟨hx₁, hi₁⟩)

private lemma measurableSet_mesh_cell (T : mesh) : MeasurableSet T.1.closedInterior :=
  (FiniteElement.isClosed_closedInterior T.1).measurableSet

private lemma iUnion_mesh_coe_closedInterior :
    (⋃ T ∈ mesh, T.closedInterior) = ⋃ T : mesh, T.1.closedInterior := by
  ext x; simp

private lemma memLp_assembleBrokenPolyFun [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (P : mesh → Module.polyFunSubmodule Euc[d] k) :
    MemLp (FiniteElement.assembleBrokenPolyFun (fun T : mesh ↦ T.1.closedInterior) P) 2
      (volume.restrict Ω) := by
  let cell : mesh → Set Euc[d] := fun T ↦ T.1.closedInterior
  have hmeas : ∀ T : mesh, MeasurableSet (cell T) := measurableSet_mesh_cell
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) cell) :=
    aeDisjoint_mesh_closedInterior hmesh
  have hcover : ∀ᵐ x ∂(volume.restrict Ω), ∃ T : mesh, x ∈ cell T := by
    have hcov : (⋃ T : mesh, cell T) = closure Ω := by
      rw [← hmesh.iUnion_closedInterior]
      exact iUnion_mesh_coe_closedInterior.symm
    have hae_cl : ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω :=
      (Measure.restrict_congr_set hmesh.ae_eq_closure) ▸
        ae_restrict_mem isClosed_closure.measurableSet
    filter_upwards [hae_cl] with x hx
    rw [← hcov] at hx
    exact Set.mem_iUnion.mp hx
  have hmem_bp : FiniteElement.assembleBrokenPolyFun cell P ∈
      FiniteElement.brokenPolySubmodule (volume.restrict Ω) k cell := by
    intro T
    refine ⟨(P T).1, (P T).2, ?_⟩
    rw [restrict_closedInterior_eq_restrict_domain_inter' hmesh T.2]
    exact FiniteElement.ae_eq_assembleBrokenPolyFun hmeas hdisj P T
  have haes : AEStronglyMeasurable (FiniteElement.assembleBrokenPolyFun cell P)
      (volume.restrict Ω) :=
    FiniteElement.aestronglyMeasurable_of_mem_brokenPolySubmodule hcover hmem_bp
  have hbdd_cell : ∀ T : mesh, ∃ M ≥ 0, ∀ x ∈ cell T, |(P T).1 x| ≤ M := fun T ↦ by
    have hcont : Continuous (P T).1 :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (P T).2).1.continuous
    obtain ⟨M, hM⟩ := (FiniteElement.isCompact_closedInterior T.1).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    exact (by simpa [Real.norm_eq_abs] using hM x hx : |(P T).1 x| ≤ M).trans (le_max_left _ _)
  choose M_vec hM_nn hM_le using hbdd_cell
  let M : ℝ := ∑ T : mesh, M_vec T
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun T _ ↦ hM_nn T
  have htop : MemLp (FiniteElement.assembleBrokenPolyFun cell P) ⊤ (volume.restrict Ω) := by
    refine memLp_top_of_bound haes M (.of_forall fun x ↦ ?_)
    have hle := FiniteElement.abs_assembleBrokenPoly_le volume k cell hmeas hdisj P (M := M)
      hM_nonneg (fun T y hy ↦ (hM_le T y hy).trans
        (Finset.single_le_sum (fun S _ ↦ hM_nn S) (Finset.mem_univ T))) x
    simpa [Real.norm_eq_abs] using hle
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact htop.mono_exponent le_top

private lemma ae_eq_assembleBrokenPolyFun_mesh [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (P : mesh → Module.polyFunSubmodule Euc[d] k) (T : mesh) :
    FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P
      =ᵐ[volume.restrict T.1.closedInterior] (P T).1 :=
  FiniteElement.ae_eq_assembleBrokenPolyFun measurableSet_mesh_cell
    (aeDisjoint_mesh_closedInterior hmesh) P T

private lemma ae_eq_restrict_of_closure [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {f g : Euc[d] → ℝ}
    (h : f =ᵐ[volume.restrict (closure Ω)] g) :
    f =ᵐ[volume.restrict Ω] g := by
  simpa only [EventuallyEq, Filter.Eventually, ae_iff,
    Measure.restrict_congr_set hmesh.ae_eq_closure] using h

/-- Cellwise assembly linear map gluing a cell-indexed family of degree-`≤ k` polynomials into
a global element of `dgSubmodule hmesh k`. -/
def dgAssemble [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    (mesh → Module.polyFunSubmodule Euc[d] k) →ₗ[ℝ] dgSubmodule hmesh k where
  toFun P :=
    ⟨MemLp.toLp (FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P)
        (by exact memLp_assembleBrokenPolyFun hmesh P),
      fun T hT ↦ by
        have h1 : ((MemLp.toLp
              (FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P)
              (by exact memLp_assembleBrokenPolyFun hmesh P) :
              Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
            =ᵐ[volume.restrict T.closedInterior]
            FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P :=
          ae_eq_on_closedInterior_of_ae_eq_domain hmesh hT
            (memLp_assembleBrokenPolyFun hmesh P).coeFn_toLp
        exact ⟨(P ⟨T, hT⟩).1, (P ⟨T, hT⟩).2,
          h1.trans (ae_eq_assembleBrokenPolyFun_mesh hmesh P ⟨T, hT⟩)⟩⟩
  map_add' P₁ P₂ := Subtype.ext <| Lp.ext <| by
    have hfun :
        FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) (P₁ + P₂) =
        FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P₁ +
          FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P₂ :=
      congrArg Subtype.val
        (FiniteElement.assembleBrokenPoly volume k _ measurableSet_mesh_cell
          (aeDisjoint_mesh_closedInterior hmesh) |>.map_add P₁ P₂)
    filter_upwards [(memLp_assembleBrokenPolyFun hmesh (P₁ + P₂)).coeFn_toLp,
      (memLp_assembleBrokenPolyFun hmesh P₁).coeFn_toLp,
      (memLp_assembleBrokenPolyFun hmesh P₂).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_assembleBrokenPolyFun hmesh P₁).toLp
          (FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P₁))
        ((memLp_assembleBrokenPolyFun hmesh P₂).toLp
          (FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P₂))]
      with x hx12 hx1 hx2 hxadd
    change ((MemLp.toLp _ (memLp_assembleBrokenPolyFun hmesh (P₁ + P₂)) :
          Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x =
      (((MemLp.toLp _ (memLp_assembleBrokenPolyFun hmesh P₁) +
          MemLp.toLp _ (memLp_assembleBrokenPolyFun hmesh P₂)) :
          Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x
    rw [hx12, hfun, Pi.add_apply, hxadd, Pi.add_apply, hx1, hx2]
  map_smul' c P := Subtype.ext <| Lp.ext <| by
    have hfun :
        FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) (c • P) =
        c • FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P :=
      congrArg Subtype.val
        (FiniteElement.assembleBrokenPoly volume k _ measurableSet_mesh_cell
          (aeDisjoint_mesh_closedInterior hmesh) |>.map_smul c P)
    filter_upwards [(memLp_assembleBrokenPolyFun hmesh (c • P)).coeFn_toLp,
      (memLp_assembleBrokenPolyFun hmesh P).coeFn_toLp,
      Lp.coeFn_smul c
        ((memLp_assembleBrokenPolyFun hmesh P).toLp
          (FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P))]
      with x hxc hx hxsm
    change ((MemLp.toLp _ (memLp_assembleBrokenPolyFun hmesh (c • P)) :
          Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x =
      ((c • MemLp.toLp _ (memLp_assembleBrokenPolyFun hmesh P) :
          Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x
    rw [hxc, hfun, Pi.smul_apply, hxsm, Pi.smul_apply, hx]

@[simp]
theorem dgCellPoly_dgAssemble [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (P : mesh → Module.polyFunSubmodule Euc[d] k) (T : mesh) :
    dgCellPoly hmesh T.2 (dgAssemble hmesh k P) = P T := by
  refine dgCellPoly_unique hmesh T.2 ?_
  have h1 : (((dgAssemble hmesh k P : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :
        Euc[d] → ℝ)
      =ᵐ[volume.restrict T.1.closedInterior]
      FiniteElement.assembleBrokenPolyFun (fun S : mesh ↦ S.1.closedInterior) P :=
    ae_eq_on_closedInterior_of_ae_eq_domain hmesh T.2
      (memLp_assembleBrokenPolyFun hmesh P).coeFn_toLp
  exact h1.trans (ae_eq_assembleBrokenPolyFun_mesh hmesh P T)

/-- Linear isomorphism identifying `dgSubmodule hmesh k` with the product of local polynomial
spaces $\prod_{T \in \mathcal{T}_h} P^k(T)$. -/
def dgCellPolyEquiv [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) : dgSubmodule hmesh k ≃ₗ[ℝ] (mesh → Module.polyFunSubmodule Euc[d] k) where
  toFun v T := dgCellPoly hmesh T.2 v
  map_add' _ _ := by ext T; simp [map_add]
  map_smul' _ _ := by ext T; simp [map_smul]
  invFun := dgAssemble hmesh k
  left_inv v := by
    refine Subtype.ext <| Lp.ext ?_
    let P : mesh → Module.polyFunSubmodule Euc[d] k := fun S ↦ dgCellPoly hmesh S.2 v
    have hae_cell : ∀ T : mesh,
        (((dgAssemble hmesh k P : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :
            Euc[d] → ℝ)
          =ᵐ[volume.restrict T.1.closedInterior]
        ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) := fun T ↦ by
      have hL : (((dgAssemble hmesh k P : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :
            Euc[d] → ℝ)
          =ᵐ[volume.restrict T.1.closedInterior] (P T : Euc[d] → ℝ) :=
        (ae_eq_on_closedInterior_of_ae_eq_domain hmesh T.2
          (memLp_assembleBrokenPolyFun hmesh P).coeFn_toLp).trans
          (ae_eq_assembleBrokenPolyFun_mesh hmesh P T)
      exact hL.trans (ae_eq_dgCellPoly hmesh T.2 v).symm
    have hae_union :
        (((dgAssemble hmesh k P : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω)) :
            Euc[d] → ℝ)
          =ᵐ[volume.restrict (closure Ω)]
        ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) := by
      rw [← hmesh.iUnion_closedInterior, iUnion_mesh_coe_closedInterior]
      exact (ae_restrict_iUnion_iff (fun T : mesh ↦ T.1.closedInterior) _).mpr hae_cell
    exact ae_eq_restrict_of_closure hmesh hae_union
  right_inv P := by
    ext T x
    exact congrArg (fun p : Module.polyFunSubmodule Euc[d] k ↦ (p : Euc[d] → ℝ) x)
      (dgCellPoly_dgAssemble hmesh k P T)

@[simp]
theorem dgCellPolyEquiv_apply [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (v : dgSubmodule hmesh k) (T : mesh) :
    dgCellPolyEquiv hmesh k v T = dgCellPoly hmesh T.2 v :=
  rfl

@[simp]
theorem dgCellPolyEquiv_symm_apply [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (P : mesh → Module.polyFunSubmodule Euc[d] k) :
    (dgCellPolyEquiv hmesh k).symm P = dgAssemble hmesh k P :=
  rfl

/-- Finite-dimensionality of the broken polynomial DG space `dgSubmodule hmesh k`. -/
instance instFiniteDimensionalDGSubmodule [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (dgSubmodule hmesh k) :=
  (dgCellPolyEquiv hmesh k).symm.finiteDimensional

/-- Completeness of `dgSubmodule hmesh k` as a finite-dimensional real subspace of $L^2(\Omega)$. -/
instance instCompleteSpaceDGSubmodule [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    CompleteSpace (dgSubmodule hmesh k) :=
  FiniteDimensional.completeSpace ℝ (dgSubmodule hmesh k)

/-- Exact vector-space dimension $\dim V_h = |\mathcal{T}_h| \cdot \binom{d+k}{k}$. -/
theorem finrank_dgSubmodule [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) :
    Module.finrank ℝ (dgSubmodule hmesh k) = mesh.card * (d + k).choose k := by
  rw [(dgCellPolyEquiv hmesh k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, Module.finrank_polyFunSubmodule,
    finrank_euclideanSpace_fin]

theorem finrank_dgSubmodule_pos [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) :
    0 < Module.finrank ℝ (dgSubmodule hmesh k) := by
  rw [finrank_dgSubmodule]
  exact mul_pos hmesh.nonempty.card_pos (Nat.choose_pos (Nat.le_add_left k d))

/-- Non-triviality of `dgSubmodule hmesh k` (`0 < dim V_h`). -/
instance instNontrivialDGSubmodule [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Nontrivial (dgSubmodule hmesh k) :=
  Module.nontrivial_of_finrank_pos (finrank_dgSubmodule_pos hmesh k)

/-- Embed a global degree-`≤ k` polynomial `p` into `dgSubmodule hmesh k` via $L^2(\Omega)$. -/
def dgPolyEmbed [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Module.polyFunSubmodule Euc[d] k →ₗ[ℝ] dgSubmodule hmesh k :=
  let diag : Module.polyFunSubmodule Euc[d] k →ₗ[ℝ]
      (mesh → Module.polyFunSubmodule Euc[d] k) :=
    { toFun := fun p _ ↦ p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (dgAssemble hmesh k).comp diag

@[simp]
theorem dgCellPoly_dgPolyEmbed [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {T : MeshSimplex[d]} (hT : T ∈ mesh) (p : Module.polyFunSubmodule Euc[d] k) :
    dgCellPoly hmesh hT (dgPolyEmbed hmesh k p) = p := by
  simpa [dgPolyEmbed] using dgCellPoly_dgAssemble hmesh k (fun _ ↦ p) ⟨T, hT⟩

theorem ae_eq_dgPolyEmbed [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p : Module.polyFunSubmodule Euc[d] k) :
    ((dgPolyEmbed hmesh k p : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (p : Euc[d] → ℝ) := by
  have hae_cl : ((dgPolyEmbed hmesh k p : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (closure Ω)] (p : Euc[d] → ℝ) := by
    rw [← hmesh.iUnion_closedInterior, iUnion_mesh_coe_closedInterior]
    refine (ae_restrict_iUnion_iff (fun T : mesh ↦ T.1.closedInterior) _).mpr fun T ↦ ?_
    have hcell := ae_eq_dgCellPoly hmesh T.2 (dgPolyEmbed hmesh k p)
    rw [dgCellPoly_dgPolyEmbed] at hcell
    exact hcell
  exact ae_eq_restrict_of_closure hmesh hae_cl

/-- Constant function `c` on $\Omega$ as an element of `dgSubmodule hmesh k`. -/
def dgConst [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (c : ℝ) :
    dgSubmodule hmesh k :=
  dgPolyEmbed hmesh k ⟨fun _ ↦ c, FiniteElement.const_mem_polyFunSubmodule k c⟩

theorem ae_eq_dgConst [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c : ℝ) :
    ((dgConst hmesh k c : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      fun _ ↦ c :=
  ae_eq_dgPolyEmbed hmesh k ⟨fun _ ↦ c, FiniteElement.const_mem_polyFunSubmodule k c⟩

@[simp]
theorem dgCellPoly_dgConst [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (c : ℝ) :
    (dgCellPoly hmesh hT (dgConst hmesh k c) : Euc[d] → ℝ) = fun _ ↦ c := by
  have h := dgCellPoly_dgPolyEmbed hmesh k hT
    ⟨fun _ ↦ c, FiniteElement.const_mem_polyFunSubmodule k c⟩
  exact congrArg Subtype.val h

theorem dgConst_ne_zero [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    dgConst hmesh k c ≠ 0 := by
  intro h0
  have hcp := congrArg (dgCellPoly hmesh hmesh.nonempty.choose_spec) h0
  rw [map_zero] at hcp
  have hval := congrFun (congrArg Subtype.val hcp) 0
  rw [dgCellPoly_dgConst] at hval
  exact hc hval

/-- Canonical isometric embedding of conforming scalar Lagrange elements into `dgSubmodule hmesh k`.
-/
def scalarFEToDG [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteElement.ConformingScalarFE hmesh k →ₗ[ℝ] dgSubmodule hmesh k where
  toFun q := dgAssemble hmesh k
    (fun T ↦ FiniteElement.localPolyRep T.2 (FiniteElement.ConformingFE.toSubmoduleLM q))
  map_add' q₁ q₂ := by
    rw [← map_add]
    congr 1
    ext T x
    simp [map_add]
  map_smul' c q := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext T x
    simp [map_smul]

theorem coe_scalarFEToDG_ae [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (q : FiniteElement.ConformingScalarFE hmesh k) :
    ((scalarFEToDG hmesh k q : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
      =ᵐ[volume.restrict Ω] (q : Euc[d] → ℝ) := by
  have hae_cl : ((scalarFEToDG hmesh k q : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (closure Ω)] (q : Euc[d] → ℝ) := by
    rw [← hmesh.iUnion_closedInterior, iUnion_mesh_coe_closedInterior]
    refine (ae_restrict_iUnion_iff (fun T : mesh ↦ T.1.closedInterior) _).mpr fun T ↦ ?_
    have hcell := ae_eq_dgCellPoly hmesh T.2 (scalarFEToDG hmesh k q)
    have hrep : dgCellPoly hmesh T.2 (scalarFEToDG hmesh k q) =
        FiniteElement.localPolyRep T.2 (FiniteElement.ConformingFE.toSubmoduleLM q) :=
      dgCellPoly_dgAssemble hmesh k _ T
    rw [hrep] at hcell
    refine hcell.trans ((ae_restrict_iff' (measurableSet_mesh_cell T)).mpr
      (.of_forall fun x hx ↦ ?_))
    exact (FiniteElement.eqOn_localPolyRep T.2 (FiniteElement.ConformingFE.toSubmoduleLM q) hx).symm
  exact ae_eq_restrict_of_closure hmesh hae_cl

/-- The piecewise $L^2(\Omega)$ orthogonal projection $\Pi : L^2(\Omega) \to V_h$ onto the
broken polynomial DG space `dgSubmodule hmesh k`. -/
def dgProj [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] dgSubmodule hmesh k :=
  (dgSubmodule hmesh k).orthogonalProjectionOnto

theorem dgProj_def [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    dgProj hmesh k u = (dgSubmodule hmesh k).orthogonalProjectionOnto u :=
  rfl

@[simp, grind =]
theorem dgProj_coe_self [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (v : dgSubmodule hmesh k) :
    dgProj hmesh k (v : Lp ℝ 2 (volume.restrict Ω)) = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

theorem inner_dgProj_left [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) (φ : dgSubmodule hmesh k) :
    ⟪(dgProj hmesh k u : Lp ℝ 2 (volume.restrict Ω)), (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ =
      ⟪u, (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := by
  have hperp : ⟪u - (dgSubmodule hmesh k).starProjection u,
      (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero u _ φ.2
  rw [inner_sub_left, sub_eq_zero] at hperp
  simpa [dgProj_def] using hperp.symm

theorem norm_dgProj_le [NeZero d] (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ‖(dgProj hmesh k u : Lp ℝ 2 (volume.restrict Ω))‖ ≤ ‖u‖ := by
  simpa [dgProj_def] using
    Submodule.norm_starProjection_apply_le (dgSubmodule hmesh k) u

/-- Local cellwise variational characterization of the piecewise $L^2$ projection $\Pi u$: on
every cell $K \in \mathcal{T}_h$, $\int_K (\Pi u)_K(x)\,p(x)\,\mathrm{d}x =
\int_K u(x)\,p(x)\,\mathrm{d}x$ for all $p \in P^k(K)$. -/
theorem setIntegral_dgCellPoly_dgProj_mul [NeZero d]
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : Lp ℝ 2 (volume.restrict Ω))
    {K : MeshSimplex[d]} (hK : K ∈ mesh) (p : Module.polyFunSubmodule Euc[d] k) :
    ∫ x in K.closedInterior,
        (dgCellPoly hmesh hK (dgProj hmesh k u) : Euc[d] → ℝ) x * (p : Euc[d] → ℝ) x =
      ∫ x in K.closedInterior, (u : Euc[d] → ℝ) x * (p : Euc[d] → ℝ) x := by
  classical
  let P_loc : mesh → Module.polyFunSubmodule Euc[d] k := fun T ↦
    if T.1 = K then p else 0
  let φ : dgSubmodule hmesh k := dgAssemble hmesh k P_loc
  have hφ_K : dgCellPoly hmesh hK φ = p := by
    simpa [φ, P_loc] using dgCellPoly_dgAssemble hmesh k P_loc ⟨K, hK⟩
  have hφ_other : ∀ T ∈ mesh, T ≠ K →
      ((φ : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) =ᵐ[volume.restrict T.closedInterior] 0 := by
    intro T hT hTK
    have hcell := ae_eq_dgCellPoly hmesh hT φ
    have hrep : dgCellPoly hmesh hT φ = 0 := by
      simpa [φ, P_loc, hTK] using dgCellPoly_dgAssemble hmesh k P_loc ⟨T, hT⟩
    rwa [hrep] at hcell
  have hφ_K_ae : ((φ : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
      =ᵐ[volume.restrict K.closedInterior] (p : Euc[d] → ℝ) := by
    simpa [hφ_K] using ae_eq_dgCellPoly hmesh hK φ
  have hinner := inner_dgProj_left hmesh k u φ
  have h_decomp : ∀ w : Lp ℝ 2 (volume.restrict Ω),
      ⟪w, (φ : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ =
        ∫ x in K.closedInterior, (w : Euc[d] → ℝ) x * (p : Euc[d] → ℝ) x := by
    intro w
    have hint_w : IntegrableOn (fun x ↦ (φ : Lp ℝ 2 (volume.restrict Ω)) x * w x) Ω volume :=
      (Lp.memLp (φ : Lp ℝ 2 (volume.restrict Ω))).integrable_mul (Lp.memLp w)
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    change ∫ x in Ω, (φ : Lp ℝ 2 (volume.restrict Ω)) x * w x = _
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_w, Finset.sum_eq_single K]
    · refine integral_congr_ae ?_
      filter_upwards [hφ_K_ae] with x hx
      rw [hx, mul_comm]
    · intro T hT hTK
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hφ_other T hT hTK] with x hx
      simp [hx]
    · intro hnot
      exact (hnot hK).elim
  rw [h_decomp (dgProj hmesh k u : Lp ℝ 2 (volume.restrict Ω)), h_decomp u] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_dgCellPoly hmesh hK (dgProj hmesh k u)] with x hx
  rw [hx]

end DGSpaceAndProjection

end Papers.arxiv_2101_00152

end
