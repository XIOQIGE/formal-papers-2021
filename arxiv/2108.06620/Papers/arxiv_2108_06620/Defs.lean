module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.Defs
public import Mathlib.Analysis.Convex.Segment

/-!
# Bar-Joint Frameworks, Rigidity Matrix, Self-Stresses, and Maxwell's Rule

This module formalizes Section 2.1 (``, lines 212--248) of Schulze, Millar,
Mazurek, and Baker (`arXiv:2108.06620v1`):

* **Planar bar-joint frameworks in $\mathbb{R}^2$**: non-crossing planar embeddings
  `IsNonCrossingBars` and `IsPlanarFramework` (distinct vertices, full affine span in
  $\mathbb{R}^2$, disjoint open bar segments, and no vertex lying on the open segment of any bar).
* **Rigidity operator and $e \times 2v$ rigidity matrix**: `rigidityOp` and `rigidityMatrix`,
  explicit row entries `(p_i - p_j)` and `(p_j - p_i)`, and equivalence of $\ker R(G, p)$ with
  infinitesimal motions `EuclideanGeometry.infinitesimalFlexSubmodule`.
* **Equilibrium self-stresses, mechanisms, isostaticity, and Maxwell's rule**: `IsSelfStress` and
  `selfStressSubmodule` (bridged to `EuclideanGeometry.equilibriumStressSubmodule`, to virtual work
  against `rigidityOp`, and to $R(G, p)^\top \omega = 0$), mechanism quotient `MechanismSpace`,
  dimensions `mechanismDim` ($m$) and `selfStressDim` ($s$), freedom number `freedomNumber`
  ($k = 2v - e - 3$), `IsIsostatic`, and Maxwell's rule (`maxwell_rule`, ``).

## Main declarations

* `Papers.arxiv_2108_06620.Plane`, `Papers.arxiv_2108_06620.IsNonCrossingBars`,
  `Papers.arxiv_2108_06620.IsPlanarFramework`.
* `Papers.arxiv_2108_06620.rigidityOp`, `Papers.arxiv_2108_06620.rigidityMatrix`,
  `Papers.arxiv_2108_06620.rigidityMatrix_apply_mk`,
  `Papers.arxiv_2108_06620.rigidityMatrix_mulVec_flatConfig`.
* `Papers.arxiv_2108_06620.IsSelfStress`, `Papers.arxiv_2108_06620.selfStressSubmodule`,
  `Papers.arxiv_2108_06620.selfStressEquivEquilibrium`,
  `Papers.arxiv_2108_06620.isSelfStress_iff_transpose_mulVec_eq_zero`,
  `Papers.arxiv_2108_06620.cokerEquivSelfStress`.
* `Papers.arxiv_2108_06620.MechanismSpace`, `Papers.arxiv_2108_06620.mechanismDim`,
  `Papers.arxiv_2108_06620.selfStressDim`, `Papers.arxiv_2108_06620.freedomNumber`,
  `Papers.arxiv_2108_06620.IsIsostatic`, `Papers.arxiv_2108_06620.maxwell_rule`,
  `Papers.arxiv_2108_06620.IsIsostatic.card_edgeSet_eq`,
  `Papers.arxiv_2108_06620.neg_freedomNumber_le_selfStressDim`,
  `Papers.arxiv_2108_06620.freedomNumber_le_mechanismDim`.

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Section 2.1 (lines 212--248):
  - Planar bar-joint frameworks $(G, p)$: `IsNonCrossingBars`, `IsPlanarFramework`.
  - Rigidity matrix $R(G, p)$ and infinitesimal motions: `rigidityOp`, `rigidityMatrix`,
    `rigidityMatrix_apply_mk`, `ker_rigidityOp`, `isInfinitesimallyRigid_iff_mechanismDim_eq_zero`.
  - Self-stresses and $R(G, p)^\top \omega = 0$: `IsSelfStress`, `selfStressSubmodule`,
    `isSelfStress_iff_transpose_mulVec_eq_zero`, `selfStressEquivEquilibrium`.
  - Equation (1) (``): `maxwell_rule`, `IsIsostatic.card_edgeSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry
open scoped InnerProductSpace Matrix

/-- Ambient Euclidean plane $\mathbb{R}^2$ for planar bar-joint frameworks. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

section PlanarFrameworks

variable {V : Type*}

/-- A realization $p \colon V \to \mathbb{R}^2$ of a simple graph $G$ has non-crossing bars and
joints if distinct bars have disjoint open line segments and no vertex lies on the open segment of
any bar. -/
def IsNonCrossingBars (G : SimpleGraph V) (p : V → Plane) : Prop :=
  (∀ ⦃i j i' j' : V⦄, G.Adj i j → G.Adj i' j' → s(i, j) ≠ s(i', j') →
    Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p i') (p j'))) ∧
  (∀ ⦃i j : V⦄ (k : V), G.Adj i j → p k ∉ openSegment ℝ (p i) (p j))

theorem isNonCrossingBars_def (G : SimpleGraph V) (p : V → Plane) :
    IsNonCrossingBars G p =
      ((∀ ⦃i j i' j' : V⦄, G.Adj i j → G.Adj i' j' → s(i, j) ≠ s(i', j') →
        Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p i') (p j'))) ∧
      (∀ ⦃i j : V⦄ (k : V), G.Adj i j → p k ∉ openSegment ℝ (p i) (p j))) := by
  rfl

@[simp, grind =]
theorem isNonCrossingBars_iff {G : SimpleGraph V} {p : V → Plane} :
    IsNonCrossingBars G p ↔
      (∀ ⦃i j i' j' : V⦄, G.Adj i j → G.Adj i' j' → s(i, j) ≠ s(i', j') →
        Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p i') (p j'))) ∧
      (∀ ⦃i j : V⦄ (k : V), G.Adj i j → p k ∉ openSegment ℝ (p i) (p j)) := by
  rfl

/-- Standing planar bar-joint framework conditions: distinct joint positions (`Injective p`), full
affine span in $\mathbb{R}^2$, and non-crossing bars and joints. -/
def IsPlanarFramework (G : SimpleGraph V) (p : V → Plane) : Prop :=
  Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ IsNonCrossingBars G p

theorem isPlanarFramework_def (G : SimpleGraph V) (p : V → Plane) :
    IsPlanarFramework G p =
      (Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ IsNonCrossingBars G p) := by
  rfl

@[simp, grind =]
theorem isPlanarFramework_iff {G : SimpleGraph V} {p : V → Plane} :
    IsPlanarFramework G p ↔
      Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ IsNonCrossingBars G p := by
  rfl

theorem IsPlanarFramework.injective {G : SimpleGraph V} {p : V → Plane}
    (hp : IsPlanarFramework G p) : Function.Injective p :=
  hp.1

theorem IsPlanarFramework.affineSpan_eq_top {G : SimpleGraph V} {p : V → Plane}
    (hp : IsPlanarFramework G p) : affineSpan ℝ (Set.range p) = ⊤ :=
  hp.2.1

theorem IsPlanarFramework.isNonCrossingBars {G : SimpleGraph V} {p : V → Plane}
    (hp : IsPlanarFramework G p) : IsNonCrossingBars G p :=
  hp.2.2

/-- Orientation-independent bar-joint rigidity operator $R(G, p) \colon (\mathbb{R}^2)^V \to
\mathbb{R}^{E(G)}$ sending a velocity assignment $u$ to the edge strains
$s(i, j) \mapsto \langle p_i - p_j, u_i - u_j \rangle$. -/
noncomputable def rigidityOp (G : SimpleGraph V) (p : V → Plane) :
    (V → Plane) →ₗ[ℝ] (G.edgeSet → ℝ) :=
  (symEdgeStrainLinearEquivEdgeSet G).toLinearMap ∘ₗ symRigidityMap G p

theorem rigidityOp_def (G : SimpleGraph V) (p : V → Plane) :
    rigidityOp G p = (symEdgeStrainLinearEquivEdgeSet G).toLinearMap ∘ₗ symRigidityMap G p := by
  rfl

@[simp, grind =]
theorem rigidityOp_apply_mk (G : SimpleGraph V) (p : V → Plane) (u : V → Plane)
    {i j : V} (hij : G.Adj i j) :
    rigidityOp G p u ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = ⟪p i - p j, u i - u j⟫_ℝ := by
  rw [rigidityOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    symEdgeStrainLinearEquivEdgeSet_apply]
  exact congr_fun (coe_symRigidityMap_apply G p u) ⟨(i, j), hij⟩

@[simp]
theorem ker_rigidityOp (G : SimpleGraph V) (p : V → Plane) :
    LinearMap.ker (rigidityOp G p) = infinitesimalFlexSubmodule G p := by
  ext u
  rw [LinearMap.mem_ker, rigidityOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, ker_symRigidityMap,
    ← infinitesimalFlexSubmodule_def]

/-- The $e \times 2v$ rigidity matrix $R(G, p)$ in joint coordinates $V \times \mathrm{Fin}\,2$. -/
noncomputable def rigidityMatrix [DecidableEq V] (G : SimpleGraph V) (p : V → Plane) :
    Matrix G.edgeSet (V × Fin 2) ℝ :=
  Matrix.of fun e vc ↦ rigidityOp G p (Pi.single vc.1 (EuclideanSpace.single vc.2 1)) e

theorem rigidityMatrix_def [DecidableEq V] (G : SimpleGraph V) (p : V → Plane) :
    rigidityMatrix G p =
      Matrix.of fun e vc ↦ rigidityOp G p (Pi.single vc.1 (EuclideanSpace.single vc.2 1)) e := by
  rfl

/-- Row entries of $R(G, p)$ for an edge $s(i, j)$: $(p_i - p_j)$ in the columns of $i$,
$(p_j - p_i)$ in the columns of $j$, and $0$ elsewhere. -/
theorem rigidityMatrix_apply_mk [DecidableEq V] (G : SimpleGraph V) (p : V → Plane)
    {i j : V} (hij : G.Adj i j) (k : V) (c : Fin 2) :
    rigidityMatrix G p ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ (k, c) =
      if k = i then p i c - p j c else if k = j then p j c - p i c else 0 := by
  have hne : i ≠ j := hij.ne
  rw [rigidityMatrix_def, Matrix.of_apply, rigidityOp_apply_mk G p _ hij]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, sub_zero,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, PiLp.sub_apply]
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_sub,
        inner_neg_right, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
        PiLp.sub_apply]
      ring
    · simp only [hki, hkj, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hki),
        Pi.single_eq_of_ne (Ne.symm hkj), sub_self, inner_zero_right]

private theorem sum_flatConfig_single [Fintype V] [DecidableEq V] (u : V → Plane) :
    (∑ vc : V × Fin 2, flatConfig u vc • Pi.single vc.1 (EuclideanSpace.single vc.2 1)) = u := by
  ext k c
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte, Fin.sum_univ_two, flatConfig_apply]
  fin_cases c <;> simp

/-- Matrix-vector product of `rigidityMatrix G p` with flattened vertex velocities recovers
`rigidityOp G p`. -/
theorem rigidityMatrix_mulVec_flatConfig [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p u : V → Plane) :
    rigidityMatrix G p *ᵥ flatConfig u = rigidityOp G p u := by
  ext e
  conv_rhs => rw [← sum_flatConfig_single u]
  rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, rigidityMatrix_def]
  refine Finset.sum_congr rfl fun vc _ ↦ ?_
  simp only [Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A function $\omega \colon E(G) \to \mathbb{R}$ is a state of self-stress of $(G, p)$ if at every
vertex $i \in V$ the axial bar forces $\omega(ij)(p_i - p_j)$ sum to zero. -/
def IsSelfStress [Fintype V] (G : SimpleGraph V) (p : V → Plane) (ω : G.edgeSet → ℝ) : Prop :=
  let _ := Classical.decRel G.Adj
  ∀ i : V, ∑ j : V,
    (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0

theorem isSelfStress_def [Fintype V] (G : SimpleGraph V) (p : V → Plane) (ω : G.edgeSet → ℝ) :
    IsSelfStress G p ω =
      (let _ := Classical.decRel G.Adj
       ∀ i : V, ∑ j : V,
        (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0) := by
  rfl

@[simp]
theorem isSelfStress_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → Plane}
    {ω : G.edgeSet → ℝ} :
    IsSelfStress G p ω ↔ ∀ i : V, ∑ j : V,
      (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0 := by
  rw [isSelfStress_def]
  refine forall_congr' fun i ↦ ?_
  congr! 2 with j
  by_cases h : G.Adj i j <;> simp [h]

/-- Subspace of equilibrium states of self-stress of $(G, p)$ inside $\mathbb{R}^{E(G)}$. -/
noncomputable def selfStressSubmodule [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {ω | IsSelfStress G p ω}
  zero_mem' i := by
    simp
  add_mem' {ω₁ ω₂} h₁ h₂ i := by
    let _ := Classical.decRel G.Adj
    have h₁' : ∑ j : V,
        (if h : G.Adj i j then ω₁ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0 := h₁ i
    have h₂' : ∑ j : V,
        (if h : G.Adj i j then ω₂ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0 := h₂ i
    have eq_add : ∀ j : V,
        (if h : G.Adj i j then (ω₁ + ω₂) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) =
          (if h : G.Adj i j then ω₁ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) +
          (if h : G.Adj i j then ω₂ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) := by
      intro j; split_ifs with h <;> simp [add_smul]
    change ∑ j : V,
      (if h : G.Adj i j then (ω₁ + ω₂) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0
    simp_rw [eq_add, Finset.sum_add_distrib, h₁', h₂', add_zero]
  smul_mem' c {ω} hω i := by
    let _ := Classical.decRel G.Adj
    have hω' : ∑ j : V,
        (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0 := hω i
    have eq_smul : ∀ j : V,
        (if h : G.Adj i j then (c • ω) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) =
          c • ((if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j)) := by
      intro j; split_ifs with h <;> simp [mul_smul]
    change ∑ j : V,
      (if h : G.Adj i j then (c • ω) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0
    simp_rw [eq_smul, ← Finset.smul_sum, hω', smul_zero]

@[simp, grind =]
theorem mem_selfStressSubmodule_iff [Fintype V] {G : SimpleGraph V} {p : V → Plane}
    {ω : G.edgeSet → ℝ} :
    ω ∈ selfStressSubmodule G p ↔ IsSelfStress G p ω := by
  rfl

/-- Canonical linear isomorphism between edge-indexed self-stresses `selfStressSubmodule G p` and
`EuclideanGeometry.equilibriumStressSubmodule G p`. -/
noncomputable def selfStressEquivEquilibrium [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    selfStressSubmodule G p ≃ₗ[ℝ] equilibriumStressSubmodule G p where
  toFun ω :=
    ⟨let _ := Classical.decRel G.Adj
     fun i j ↦ if h : G.Adj i j then ω.1 ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0, by
      let _ := Classical.decRel G.Adj
      rw [mem_equilibriumStressSubmodule_iff, isEquilibriumStress_iff, isFrameworkStress_iff]
      refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ by simp [hij]⟩, fun i ↦ ω.2 i⟩
      by_cases h : G.Adj i j
      · have h' : G.Adj j i := h.symm
        simp [h, h', Sym2.eq_swap]
      · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
        simp [h, h']⟩
  map_add' ω₁ ω₂ := by
    let _ := Classical.decRel G.Adj
    ext i j
    change (if h : G.Adj i j then (ω₁.1 + ω₂.1) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) =
      (if h : G.Adj i j then ω₁.1 ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) +
      (if h : G.Adj i j then ω₂.1 ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0)
    split_ifs <;> simp
  map_smul' c ω := by
    let _ := Classical.decRel G.Adj
    ext i j
    change (if h : G.Adj i j then (c • ω.1) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) =
      c * (if h : G.Adj i j then ω.1 ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0)
    split_ifs <;> simp
  invFun ω :=
    ⟨fun e ↦ Sym2.lift ⟨fun i j ↦ ω.1 i j, fun i j ↦ ω.2.1.symm i j⟩ e.1, by
      let _ := Classical.decRel G.Adj
      rw [mem_selfStressSubmodule_iff, isSelfStress_iff]
      intro i
      have hcongr : ∀ j : V,
          (if h : G.Adj i j then ω.1 i j else 0) = ω.1 i j := fun j ↦ by
        split_ifs with h
        · rfl
        · exact (ω.2.1.eq_zero_of_not_adj h).symm
      simpa [hcongr] using ω.2.sum_smul_sub_eq_zero i⟩
  left_inv ω := by
    let _ := Classical.decRel G.Adj
    ext ⟨e, he⟩
    rcases Sym2.mk_surjective e with ⟨⟨i, j⟩, rfl⟩
    have hij : G.Adj i j := G.mem_edgeSet.mp he
    change (if h : G.Adj i j then ω.1 ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) = ω.1 ⟨s(i, j), he⟩
    simp [hij]
  right_inv ω := by
    let _ := Classical.decRel G.Adj
    ext i j
    change (if h : G.Adj i j then ω.1 i j else 0) = ω.1 i j
    split_ifs with h
    · rfl
    · exact (ω.2.1.eq_zero_of_not_adj h).symm

/-- Principle of virtual work: for any $\omega \in \mathbb{R}^{E(G)}$ and velocity assignment $u$,
$\sum_{e \in E(G)} \omega(e) (R(G, p) u)(e) = \sum_{i \in V} \langle u_i, \sum_{j \sim i}
\omega(ij)(p_i - p_j) \rangle$. -/
theorem sum_mul_rigidityOp_eq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (p u : V → Plane) (ω : G.edgeSet → ℝ) :
    ∑ e : G.edgeSet, ω e * rigidityOp G p u e =
      (let _ := Classical.decRel G.Adj
       ∑ i : V, ⟪u i, ∑ j : V,
        (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j)⟫_ℝ) := by
  classical
  let ωMat : V → V → ℝ := fun i j ↦
    if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0
  have hcongr : ∀ i j : V,
      (@dite ℝ (G.Adj i j) (Classical.decRel G.Adj i j)
        (fun h ↦ ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩) (fun _ ↦ 0)) = ωMat i j := by
    intro i j; by_cases h : G.Adj i j <;> simp [ωMat, h]
  simp_rw [hcongr]
  have hω : IsFrameworkStress G ωMat := by
    rw [isFrameworkStress_iff]
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ by simp [ωMat, hij]⟩
    by_cases h : G.Adj i j
    · simp [ωMat, h, h.symm, Sym2.eq_swap]
    · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
      simp [ωMat, h, h']
  have hdir :
      ∑ d : {d : V × V // G.Adj d.1 d.2}, ωMat d.1.1 d.1.2 * asimowRothRigidityMap G p u d =
        2 * ∑ e : G.edgeSet, ω e * rigidityOp G p u e := by
    rw [Finset.mul_sum]
    let f : {d : V × V // G.Adj d.1 d.2} → G.edgeSet :=
      fun d ↦ ⟨s(d.1.1, d.1.2), G.mem_edgeSet.mpr d.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ hmem ↦ ?_
    clear hmem; revert he
    refine Sym2.ind (fun i j he ↦ ?_) e
    have hij : G.Adj i j := G.mem_edgeSet.mp he
    have hne : i ≠ j := hij.ne
    have hfib : Finset.filter (fun d : {d : V × V // G.Adj d.1 d.2} ↦
        f d = ⟨s(i, j), he⟩) Finset.univ = {⟨(i, j), hij⟩, ⟨(j, i), hij.symm⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Subtype.mk.injEq, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [hfib, Finset.sum_pair (by intro h; exact hne (congr_arg (·.1.1) h))]
    simp only [ωMat, hij, hij.symm, ↓reduceDIte, asimowRothRigidityMap_apply,
      rigidityOp_apply_mk G p u hij]
    have hinner : ⟪p j - p i, u j - u i⟫_ℝ = ⟪p i - p j, u i - u j⟫_ℝ := by
      rw [← neg_sub (p i) (p j), ← neg_sub (u i) (u j), inner_neg_neg]
    have hsym : ω ⟨s(j, i), G.mem_edgeSet.mpr hij.symm⟩ = ω ⟨s(i, j), he⟩ := by
      congr 1; exact Subtype.ext Sym2.eq_swap
    rw [hinner, hsym]
    ring
  have h1 := hω.sum_edge_asimowRothRigidityMap_eq p u
  have h2 := hω.sum_inner_sub_eq_two_mul_sum_inner p u
  linarith

/-- Self-stresses are precisely the vectors orthogonal to the image of `rigidityOp G p` under the
standard dot product on $\mathbb{R}^{E(G)}$. -/
theorem isSelfStress_iff_forall_sum_rigidityOp_eq_zero [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : V → Plane) (ω : G.edgeSet → ℝ) :
    IsSelfStress G p ω ↔ ∀ u : V → Plane, ∑ e : G.edgeSet, ω e * rigidityOp G p u e = 0 := by
  classical
  let _ := Classical.decRel G.Adj
  constructor
  · intro hω u
    rw [sum_mul_rigidityOp_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hω i, inner_zero_right]
  · intro horth i
    apply ext_inner_left ℝ
    intro v
    have h := horth (Pi.single i v)
    rw [sum_mul_rigidityOp_eq] at h
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)] at h
    simpa using h

/-- Row-dependence characterization of self-stresses: $\omega \in \mathbb{R}^{E(G)}$ is a
self-stress if and only if $R(G, p)^\top \omega = 0$. -/
theorem isSelfStress_iff_transpose_mulVec_eq_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : V → Plane) (ω : G.edgeSet → ℝ) :
    IsSelfStress G p ω ↔ (rigidityMatrix G p)ᵀ *ᵥ ω = 0 := by
  rw [isSelfStress_iff_forall_sum_rigidityOp_eq_zero]
  constructor
  · intro horth
    ext vc
    have h := horth (Pi.single vc.1 (EuclideanSpace.single vc.2 1))
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidityMatrix_def, mul_comm] using h
  · intro hmat u
    have hdot : ω ⬝ᵥ (rigidityMatrix G p *ᵥ flatConfig u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hmat, zero_dotProduct]
    simpa [rigidityMatrix_mulVec_flatConfig, dotProduct] using hdot

/-- Complementary decomposition $\mathbb{R}^{E(G)} = \mathrm{im}(R(G, p)) \oplus
\mathrm{selfStressSubmodule}(G, p)$. -/
theorem isCompl_range_rigidityOp_selfStressSubmodule [Fintype V] (G : SimpleGraph V)
    (p : V → Plane) :
    IsCompl (LinearMap.range (rigidityOp G p)) (selfStressSubmodule G p) := by
  classical
  let φ : EuclideanSpace ℝ G.edgeSet ≃ₗ[ℝ] (G.edgeSet → ℝ) :=
    (EuclideanSpace.equiv G.edgeSet ℝ).toLinearEquiv
  let U : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
    (LinearMap.range (rigidityOp G p)).comap φ.toLinearMap
  have hU_map : U.map φ.toLinearMap = LinearMap.range (rigidityOp G p) :=
    Submodule.map_comap_eq_of_surjective φ.surjective _
  have hperp_map : Uᗮ.map φ.toLinearMap = selfStressSubmodule G p := by
    ext ω
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_selfStressSubmodule_iff, isSelfStress_iff_forall_sum_rigidityOp_eq_zero]
      intro u
      have hmem : φ.symm (rigidityOp G p u) ∈ U := by simp [U]
      have h0 : ⟪φ.symm (rigidityOp G p u), x⟫_ℝ = 0 := hx _ hmem
      simpa [φ, PiLp.inner_apply, mul_comm] using h0
    · intro hω
      rw [mem_selfStressSubmodule_iff, isSelfStress_iff_forall_sum_rigidityOp_eq_zero] at hω
      refine ⟨φ.symm ω, ?_, φ.apply_symm_apply ω⟩
      rintro y ⟨u, hu⟩
      have hy : y = φ.symm (rigidityOp G p u) := φ.injective (by simpa using hu.symm)
      rw [hy]
      simpa [φ, PiLp.inner_apply, mul_comm] using hω u
  rw [← hU_map, ← hperp_map]
  refine IsCompl.of_eq ?_ ?_
  · rw [← Submodule.map_inf _ φ.injective, U.isCompl_orthogonal.inf_eq_bot, Submodule.map_bot]
  · rw [← Submodule.map_sup, U.isCompl_orthogonal.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr φ.surjective]

/-- Canonical linear isomorphism $\mathrm{coker}(R(G, p)) \simeq
\mathrm{selfStressSubmodule}(G, p)$. -/
noncomputable def cokerEquivSelfStress [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    ((G.edgeSet → ℝ) ⧸ LinearMap.range (rigidityOp G p)) ≃ₗ[ℝ] selfStressSubmodule G p :=
  (LinearMap.range (rigidityOp G p)).quotientEquivOfIsCompl (selfStressSubmodule G p)
    (isCompl_range_rigidityOp_selfStressSubmodule G p)

theorem cokerEquivSelfStress_def [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    cokerEquivSelfStress G p =
      (LinearMap.range (rigidityOp G p)).quotientEquivOfIsCompl (selfStressSubmodule G p)
        (isCompl_range_rigidityOp_selfStressSubmodule G p) := by
  rfl

@[simp, grind =]
theorem cokerEquivSelfStress_symm_apply [Fintype V] (G : SimpleGraph V) (p : V → Plane)
    (s : selfStressSubmodule G p) :
    (cokerEquivSelfStress G p).symm s = Submodule.Quotient.mk s.1 := by
  rfl

/-- Space of non-trivial infinitesimal motions (mechanisms)
$\ker R(G, p) / \mathcal{M}_{\mathrm{triv}}$. -/
abbrev MechanismSpace (G : SimpleGraph V) (p : V → Plane) : Type _ :=
  ↥(infinitesimalFlexSubmodule G p) ⧸
    (trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p)

/-- Dimension $m$ of the space of mechanisms (non-trivial infinitesimal motions) of $(G, p)$. -/
noncomputable def mechanismDim (G : SimpleGraph V) (p : V → Plane) : ℕ :=
  Module.finrank ℝ (MechanismSpace G p)

theorem mechanismDim_def (G : SimpleGraph V) (p : V → Plane) :
    mechanismDim G p = Module.finrank ℝ (MechanismSpace G p) := by
  rfl

/-- Dimension $s$ of the space of states of self-stress of $(G, p)$. -/
noncomputable def selfStressDim [Fintype V] (G : SimpleGraph V) (p : V → Plane) : ℕ :=
  Module.finrank ℝ (selfStressSubmodule G p)

theorem selfStressDim_def [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    selfStressDim G p = Module.finrank ℝ (selfStressSubmodule G p) := by
  rfl

/-- Freedom number $k = 2v - e - 3$ of a bar-joint framework on $G$. -/
noncomputable def freedomNumber (G : SimpleGraph V) : ℤ :=
  2 * (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) - 3

theorem freedomNumber_def (G : SimpleGraph V) :
    freedomNumber G = 2 * (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) - 3 := by
  rfl

theorem freedomNumber_eq_fintype_card [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    freedomNumber G = 2 * (Fintype.card V : ℤ) - (Fintype.card G.edgeSet : ℤ) - 3 := by
  simp [freedomNumber_def, Nat.card_eq_fintype_card]

/-- A framework $(G, p)$ is isostatic if $m = 0$ and $s = 0$. -/
def IsIsostatic [Fintype V] (G : SimpleGraph V) (p : V → Plane) : Prop :=
  mechanismDim G p = 0 ∧ selfStressDim G p = 0

theorem isIsostatic_def [Fintype V] (G : SimpleGraph V) (p : V → Plane) :
    IsIsostatic G p = (mechanismDim G p = 0 ∧ selfStressDim G p = 0) := by
  rfl

@[simp, grind =]
theorem isIsostatic_iff [Fintype V] {G : SimpleGraph V} {p : V → Plane} :
    IsIsostatic G p ↔ mechanismDim G p = 0 ∧ selfStressDim G p = 0 := by
  rfl

/-- Infinitesimal rigidity is equivalent to $m = 0$ on any finite vertex set. -/
theorem isInfinitesimallyRigid_iff_mechanismDim_eq_zero [Finite V] (G : SimpleGraph V)
    (p : V → Plane) :
    IsInfinitesimallyRigid G p ↔ mechanismDim G p = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle : trivialFlexSubmodule p ≤ infinitesimalFlexSubmodule G p := by
    rw [infinitesimalFlexSubmodule_def]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  rw [isInfinitesimallyRigid_iff, ← infinitesimalFlexSubmodule_def, mechanismDim_def]
  constructor
  · intro h
    change Module.finrank ℝ (↥(infinitesimalFlexSubmodule G p) ⧸
      (trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p)) = 0
    rw [Submodule.finrank_quotient,
      LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle), h, Nat.sub_self]
  · intro h0
    have hadd := Submodule.finrank_quotient_add_finrank
      ((trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p))
    rw [h0, zero_add, LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle)] at hadd
    exact (Submodule.eq_of_le_of_finrank_eq hle hadd).symm

/-- **Maxwell's rule** (``): for any framework $(G, p)$ in $\mathbb{R}^2$ whose
vertices affinely span the plane, $m - s = 2v - e - 3$. -/
theorem maxwell_rule [Fintype V] (G : SimpleGraph V) {p : V → Plane}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    (mechanismDim G p : ℤ) - (selfStressDim G p : ℤ) = freedomNumber G := by
  classical
  have hle : trivialFlexSubmodule p ≤ infinitesimalFlexSubmodule G p := by
    rw [infinitesimalFlexSubmodule_def]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  have htriv : Module.finrank ℝ (trivialFlexSubmodule p) = 3 :=
    finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp
  have hker_quot := Submodule.finrank_quotient_add_finrank
    ((trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p))
  change mechanismDim G p + _ = _ at hker_quot
  rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle), htriv] at hker_quot
  have hdom : Module.finrank ℝ (V → Plane) = 2 * Fintype.card V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      finrank_euclideanSpace, Fintype.card_fin, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker (rigidityOp G p)
  rw [ker_rigidityOp, hdom] at hrn
  have hcoker : Module.finrank ℝ (LinearMap.range (rigidityOp G p)) + selfStressDim G p =
      Fintype.card G.edgeSet := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (rigidityOp G p))
    rw [LinearEquiv.finrank_eq (cokerEquivSelfStress G p), ← selfStressDim_def,
      Module.finrank_pi, add_comm] at hq
    exact hq
  rw [freedomNumber_eq_fintype_card]
  omega

/-- Necessary edge-count condition for isostaticity: $e = 2v - 3$. -/
theorem IsIsostatic.card_edgeSet_eq [Fintype V] {G : SimpleGraph V}
    {p : V → Plane} (hp : affineSpan ℝ (Set.range p) = ⊤) (hiso : IsIsostatic G p) :
    (Nat.card G.edgeSet : ℤ) = 2 * (Nat.card V : ℤ) - 3 := by
  have hm := maxwell_rule G hp
  rw [hiso.1, hiso.2, freedomNumber_def] at hm
  omega

/-- When $k \le 0$, $(G, p)$ has at least $-k$ linearly independent states of self-stress. -/
theorem neg_freedomNumber_le_selfStressDim [Fintype V] (G : SimpleGraph V)
    {p : V → Plane} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    -freedomNumber G ≤ (selfStressDim G p : ℤ) := by
  have hm := maxwell_rule G hp
  have hnn : (0 : ℤ) ≤ mechanismDim G p := Nat.cast_nonneg _
  linarith

/-- When $k \ge 0$, $(G, p)$ has at least $k$ linearly independent mechanisms. -/
theorem freedomNumber_le_mechanismDim [Finite V] (G : SimpleGraph V)
    {p : V → Plane} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    freedomNumber G ≤ (mechanismDim G p : ℤ) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hm := maxwell_rule G hp
  have hnn : (0 : ℤ) ≤ selfStressDim G p := Nat.cast_nonneg _
  linarith

end PlanarFrameworks

end Papers.arxiv_2108_06620
