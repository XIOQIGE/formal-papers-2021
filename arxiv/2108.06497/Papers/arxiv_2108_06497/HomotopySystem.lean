module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# KKT-Based Homotopy Formulation for Linear Complementarity Problems

This module formalizes the foundational definitions, feasible sets, prior homotopy maps, and the
proposed KKT-based homotopy function of Dutta, Das, and Jana (`arXiv:2108.06497v2`, Sections 1–3):

1. **Topological homotopy & LCP formulation**: `IsHomotopic`, `linearHomotopy`, and `IsLCPSol`
   (wrapping `Complementarity.IsLCPSolution`).
2. **Feasible regions**: `feasibleSet` ($\mathcal{F}$), `clFeasibleSet` ($\bar{\mathcal{F}}$),
   `extendedFeasibleSet` ($\mathcal{F}_1$), `clExtendedFeasibleSet` ($\bar{\mathcal{F}}_1$), and
   `extendedFeasibleBoundary` ($\partial\mathcal{F}_1$).
3. **Prior homotopy maps**: `yuHomotopy`, `zhaoHomotopy`, `xuHomotopy`, and `wangHomotopy`.
4. **Proposed KKT homotopy and limiting system**: `kktHomotopy`, `kktHomotopyAt`,
   `homotopyZeroSet` ($\Gamma_y^{(0)}$), `limitingSystem`, endpoint characterizations at
   $\lambda = 1$ and $\lambda = 0$, smoothness (`contDiff_kktHomotopy`), and active-support index
   relations.

## Main declarations

- `Papers.arxiv_2108_06497.IsHomotopic`, `Papers.arxiv_2108_06497.linearHomotopy`,
  `Papers.arxiv_2108_06497.IsLCPSol`.
- `Papers.arxiv_2108_06497.feasibleSet`, `Papers.arxiv_2108_06497.clFeasibleSet`,
  `Papers.arxiv_2108_06497.ExtPoint`, `Papers.arxiv_2108_06497.extendedFeasibleSet`,
  `Papers.arxiv_2108_06497.clExtendedFeasibleSet`,
  `Papers.arxiv_2108_06497.extendedFeasibleBoundary`.
- `Papers.arxiv_2108_06497.yuHomotopy`, `Papers.arxiv_2108_06497.zhaoHomotopy`,
  `Papers.arxiv_2108_06497.xuHomotopy`, `Papers.arxiv_2108_06497.wangHomotopy`.
- `Papers.arxiv_2108_06497.kktHomotopy`, `Papers.arxiv_2108_06497.kktHomotopyAt`,
  `Papers.arxiv_2108_06497.kktHomotopyAt_apply`, `Papers.arxiv_2108_06497.homotopyZeroSet`,
  `Papers.arxiv_2108_06497.mem_homotopyZeroSet`, `Papers.arxiv_2108_06497.limitingSystem`,
  `Papers.arxiv_2108_06497.kktHomotopy_one_eq_zero_iff`,
  `Papers.arxiv_2108_06497.kktHomotopy_zero_eq_zero_iff`,
  `Papers.arxiv_2108_06497.contDiff_kktHomotopy`.

## Source correspondence

Read against `homotopy.tex`:

- Section 1 (`homotopy.tex:163`): `IsHomotopic`, `linearHomotopy`, `isHomotopic_of_continuous_real`.
- Eqs. ``–`` (`homotopy.tex:200-205`): `IsLCPSol`, `isLCPSol_iff`,
  `isLCPSol_iff_exists_w`.
- Section 2 (`homotopy.tex:190-193`): `allOnes`, `feasibleSet`, `clFeasibleSet`,
  `extendedFeasibleSet`, `clExtendedFeasibleSet`, `extendedFeasibleBoundary`.
- Eqs. ``, ``, ``, `` (`homotopy.tex:256-286`):
  `yuHomotopy`, `zhaoHomotopy`, `xuHomotopy`, `wangHomotopy`.
- Eq. `` and limiting system (`homotopy.tex:289-307`): `kktHomotopy`,
  `kktHomotopyAt`, `kktHomotopyAt_apply`, `homotopyZeroSet`, `mem_homotopyZeroSet`,
  `limitingSystem`, `kktHomotopy_self_one`,
  `kktHomotopy_one_eq_zero_iff`, `kktHomotopy_zero_eq_zero_iff`, `isLCPSol_of_support_subset`,
  `not_isLCPSol_of_coord_ne_zero`.
-/

public section

open Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_2108_06497

/-! ### Topological homotopy and linear complementarity problem -/

section HomotopyAndLCP

/-- Two continuous maps `f g : C(X, Y)` are homotopic if there exists a continuous homotopy from
`f` to `g` (`ContinuousMap.Homotopic`). -/
def IsHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)) : Prop :=
  ContinuousMap.Homotopic f g

/-- Homotopy is an equivalence relation on `C(X, Y)`. -/
theorem equivalence_isHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    Equivalence (@IsHomotopic X Y _ _) :=
  ⟨fun f ↦ ContinuousMap.Homotopic.refl f,
   fun h ↦ ContinuousMap.Homotopic.symm h,
   fun h₁ h₂ ↦ ContinuousMap.Homotopic.trans h₁ h₂⟩

/-- Straight-line homotopy `H(x, t) = (1 - t) f(x) + t g(x)` between two real functions. -/
def linearHomotopy (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.2) * f p.1 + p.2 * g p.1

/-- Continuity of the straight-line homotopy when `f` and `g` are continuous. -/
theorem linearHomotopy_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (linearHomotopy f g) := by
  unfold linearHomotopy
  fun_prop

/-- At `t = 0`, `linearHomotopy f g (x, 0) = f x`. -/
@[simp]
theorem linearHomotopy_zero (f g : ℝ → ℝ) (x : ℝ) : linearHomotopy f g (x, 0) = f x := by
  simp [linearHomotopy]

/-- At `t = 1`, `linearHomotopy f g (x, 1) = g x`. -/
@[simp]
theorem linearHomotopy_one (f g : ℝ → ℝ) (x : ℝ) : linearHomotopy f g (x, 1) = g x := by
  simp [linearHomotopy]

/-- Any two continuous maps `f g : C(ℝ, ℝ)` are homotopic via the straight-line homotopy. -/
theorem isHomotopic_of_continuous_real (f g : C(ℝ, ℝ)) : IsHomotopic f g :=
  ⟨{ toFun := fun p ↦ linearHomotopy f g (p.2, (p.1 : ℝ))
     continuous_toFun := by
       unfold linearHomotopy
       fun_prop
     map_zero_left := fun x ↦ by simp [linearHomotopy]
     map_one_left := fun x ↦ by simp [linearHomotopy] }⟩

/-- A vector `x : Fin n → ℝ` solves `LCP(q, A)` if `0 ≤ x`, `0 ≤ A *ᵥ x + q`, and
`x i * (A *ᵥ x + q) i = 0` for every coordinate `i`. -/
def IsLCPSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x : Fin n → ℝ) : Prop :=
  Complementarity.IsLCPSolution A q x

/-- Coordinatewise characterization of `IsLCPSol`. -/
theorem isLCPSol_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q x : Fin n → ℝ} :
    IsLCPSol A q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A *ᵥ x + q) i) ∧ ∀ i, x i * (A *ᵥ x + q) i = 0 :=
  Iff.rfl

/-- Primal-dual `(w, x)` formulation of `LCP(q, A)`: `w - A *ᵥ x = q`, `0 ≤ w`, `0 ≤ x`, and
`x ⬝ᵥ w = 0`. -/
theorem isLCPSol_iff_exists_w {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q x : Fin n → ℝ} :
    IsLCPSol A q x ↔
      ∃ w : Fin n → ℝ, w - A *ᵥ x = q ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ w = 0 := by
  rw [IsLCPSol, Complementarity.isLCPSolution_iff_dotProduct_eq_zero]
  refine ⟨fun ⟨hx, hw, hdot⟩ ↦ ⟨A *ᵥ x + q, add_sub_cancel_left _ _, hw, hx, hdot⟩, ?_⟩
  rintro ⟨w, hsub, hw, hx, hdot⟩
  have hweq : w = A *ᵥ x + q := eq_add_of_sub_eq' hsub
  subst hweq
  exact ⟨hx, hw, hdot⟩

end HomotopyAndLCP

/-! ### Feasible sets and extended primal-dual feasible sets -/

section FeasibleSets

/-- The all-ones vector `e ∈ ℝⁿ`. -/
def allOnes (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

@[simp]
theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = 1 := by
  simp [allOnes]

/-- Strictly feasible set `ℱ = {x ∈ ℝⁿ : x > 0, A x + q > 0}`. -/
def feasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x + q) i}

theorem mem_feasibleSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q x : Fin n → ℝ} :
    x ∈ feasibleSet A q ↔ (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x + q) i :=
  Iff.rfl

/-- Feasible set `ℱ̄ = {x ∈ ℝⁿ : x ≥ 0, A x + q ≥ 0}`. -/
def clFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A *ᵥ x + q) i}

theorem mem_clFeasibleSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q x : Fin n → ℝ} :
    x ∈ clFeasibleSet A q ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A *ᵥ x + q) i :=
  Iff.rfl

/-- Extended variable `y = (x, z₁, z₂) ∈ ℝⁿ × ℝⁿ × ℝⁿ`. -/
abbrev ExtPoint (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Strictly feasible extended set `ℱ₁ = ℱ × ℝⁿ₊₊ × ℝⁿ₊₊`. -/
def extendedFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Set (ExtPoint n) :=
  {y | y.1 ∈ feasibleSet A q ∧ (∀ i, 0 < y.2.1 i) ∧ ∀ i, 0 < y.2.2 i}

theorem mem_extendedFeasibleSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} :
    y ∈ extendedFeasibleSet A q ↔
      y.1 ∈ feasibleSet A q ∧ (∀ i, 0 < y.2.1 i) ∧ ∀ i, 0 < y.2.2 i :=
  Iff.rfl

/-- Extended feasible set `ℱ̄₁ = ℱ̄ × ℝⁿ₊ × ℝⁿ₊`. -/
def clExtendedFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Set (ExtPoint n) :=
  {y | y.1 ∈ clFeasibleSet A q ∧ (∀ i, 0 ≤ y.2.1 i) ∧ ∀ i, 0 ≤ y.2.2 i}

theorem mem_clExtendedFeasibleSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} :
    y ∈ clExtendedFeasibleSet A q ↔
      y.1 ∈ clFeasibleSet A q ∧ (∀ i, 0 ≤ y.2.1 i) ∧ ∀ i, 0 ≤ y.2.2 i :=
  Iff.rfl

/-- Boundary `∂ℱ₁` of `ℱ̄₁` in `ℝ³ⁿ`. -/
def extendedFeasibleBoundary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Set (ExtPoint n) :=
  frontier (clExtendedFeasibleSet A q)

private theorem isOpen_posOrthant (n : ℕ) : IsOpen {z : Fin n → ℝ | ∀ i, 0 < z i} := by
  have heq : {z : Fin n → ℝ | ∀ i, 0 < z i} = (univ : Set (Fin n)).pi fun _ ↦ Ioi 0 := by
    ext z; simp
  rw [heq]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi

private theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed {z : Fin n → ℝ | ∀ i, 0 ≤ z i} := by
  have heq : {z : Fin n → ℝ | ∀ i, 0 ≤ z i} =
      ⋂ i : Fin n, (fun z : Fin n → ℝ ↦ z i) ⁻¹' Ici 0 := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- `feasibleSet A q` is open in `Fin n → ℝ`. -/
theorem isOpen_feasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsOpen (feasibleSet A q) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x + q) :=
    (A.mulVecLin.toContinuousLinearMap.continuous).add continuous_const
  exact (isOpen_posOrthant n).inter ((isOpen_posOrthant n).preimage hcont)

/-- `extendedFeasibleSet A q` is open in `ExtPoint n`. -/
theorem isOpen_extendedFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsOpen (extendedFeasibleSet A q) :=
  (isOpen_feasibleSet A q).prod ((isOpen_posOrthant n).prod (isOpen_posOrthant n))

/-- `clFeasibleSet A q` is closed in `Fin n → ℝ`. -/
theorem isClosed_clFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsClosed (clFeasibleSet A q) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x + q) :=
    (A.mulVecLin.toContinuousLinearMap.continuous).add continuous_const
  exact (isClosed_nonnegOrthant n).inter ((isClosed_nonnegOrthant n).preimage hcont)

/-- `clExtendedFeasibleSet A q` is closed in `ExtPoint n`. -/
theorem isClosed_clExtendedFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsClosed (clExtendedFeasibleSet A q) :=
  (isClosed_clFeasibleSet A q).prod ((isClosed_nonnegOrthant n).prod (isClosed_nonnegOrthant n))

/-- `extendedFeasibleSet A q` is contained in `clExtendedFeasibleSet A q`. -/
theorem extendedFeasibleSet_subset_clExtendedFeasibleSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : extendedFeasibleSet A q ⊆ clExtendedFeasibleSet A q := by
  rintro ⟨x, z₁, z₂⟩ ⟨⟨hx, hAx⟩, hz₁, hz₂⟩
  exact ⟨⟨fun i ↦ (hx i).le, fun i ↦ (hAx i).le⟩, fun i ↦ (hz₁ i).le, fun i ↦ (hz₂ i).le⟩

/-- When `feasibleSet A q` is nonempty, `interior (clExtendedFeasibleSet A q)` equals
`extendedFeasibleSet A q`. -/
theorem interior_clExtendedFeasibleSet_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    (hfeas : (feasibleSet A q).Nonempty) :
    interior (clExtendedFeasibleSet A q) = extendedFeasibleSet A q := by
  refine Subset.antisymm ?_
    (interior_maximal (extendedFeasibleSet_subset_clExtendedFeasibleSet A q)
      (isOpen_extendedFeasibleSet A q))
  rintro ⟨x, z₁, z₂⟩ hy
  obtain ⟨x₀, hx₀, hAx₀⟩ := hfeas
  have hmem : ∀ᶠ p : ExtPoint n in 𝓝 (x, z₁, z₂), p ∈ clExtendedFeasibleSet A q :=
    mem_interior_iff_mem_nhds.mp hy
  have hcl : (x, z₁, z₂) ∈ clExtendedFeasibleSet A q := interior_subset hy
  have hpos_coord : ∀ (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
      (hnhds : ∀ᶠ u : Fin n → ℝ in 𝓝 w, ∀ i, 0 ≤ u i), ∀ i, 0 < w i := by
    intro w hw hnhds i
    refine (hw i).lt_of_ne' fun hwi ↦ ?_
    have hlim : Filter.Tendsto (fun t : ℝ ↦ w - t • Pi.single i 1) (𝓝[>] 0) (𝓝 w) := by
      have h0 : w - (0 : ℝ) • Pi.single i 1 = w := by simp
      nth_rw 2 [← h0]
      have hc : Continuous (fun t : ℝ ↦ w - t • Pi.single i 1) := by fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t, htw, ht0⟩ := ((hlim.eventually hnhds).and self_mem_nhdsWithin).exists
    have hneg := htw i
    simp [hwi] at hneg
    linarith
  have hx_nhds : ∀ᶠ u : Fin n → ℝ in 𝓝 x, ∀ i, 0 ≤ u i := by
    have hcont : Continuous (fun u : Fin n → ℝ ↦ (u, z₁, z₂)) := by fun_prop
    exact (hcont.continuousAt.tendsto.eventually hmem).mono fun u hu ↦ hu.1.1
  have hz₁_nhds : ∀ᶠ u : Fin n → ℝ in 𝓝 z₁, ∀ i, 0 ≤ u i := by
    have hcont : Continuous (fun u : Fin n → ℝ ↦ (x, u, z₂)) := by fun_prop
    exact (hcont.continuousAt.tendsto.eventually hmem).mono fun u hu ↦ hu.2.1
  have hz₂_nhds : ∀ᶠ u : Fin n → ℝ in 𝓝 z₂, ∀ i, 0 ≤ u i := by
    have hcont : Continuous (fun u : Fin n → ℝ ↦ (x, z₁, u)) := by fun_prop
    exact (hcont.continuousAt.tendsto.eventually hmem).mono fun u hu ↦ hu.2.2
  refine ⟨⟨hpos_coord x hcl.1.1 hx_nhds, fun i ↦ ?_⟩,
    hpos_coord z₁ hcl.2.1 hz₁_nhds, hpos_coord z₂ hcl.2.2 hz₂_nhds⟩
  refine (hcl.1.2 i).lt_of_ne' fun hAxi ↦ ?_
  have hAxi' : (A *ᵥ x + q) i = 0 := hAxi
  have hAx_nhds : ∀ᶠ u : Fin n → ℝ in 𝓝 x, 0 ≤ (A *ᵥ u + q) i := by
    have hcont : Continuous (fun u : Fin n → ℝ ↦ (u, z₁, z₂)) := by fun_prop
    exact (hcont.continuousAt.tendsto.eventually hmem).mono fun u hu ↦ hu.1.2 i
  have hlim : Filter.Tendsto (fun t : ℝ ↦ x - t • (x₀ - x)) (𝓝[>] 0) (𝓝 x) := by
    have h0 : x - (0 : ℝ) • (x₀ - x) = x := by simp
    conv_rhs => rw [← h0]
    have hc : Continuous (fun t : ℝ ↦ x - t • (x₀ - x)) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htw, ht0⟩ := ((hlim.eventually hAx_nhds).and self_mem_nhdsWithin).exists
  have hval : (A *ᵥ (x - t • (x₀ - x)) + q) i = -t * (A *ᵥ x₀ + q) i := by
    have hlin : A *ᵥ (x - t • (x₀ - x)) + q =
        (1 + t) • (A *ᵥ x + q) - t • (A *ᵥ x₀ + q) := by
      rw [mulVec_sub, mulVec_smul, mulVec_sub]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hlin]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAxi', mul_zero, zero_sub, neg_mul]
  rw [hval] at htw
  have hpos_prod : 0 < t * (A *ᵥ x₀ + q) i := mul_pos ht0 (hAx₀ i)
  linarith

/-- Any point of `clExtendedFeasibleSet A q` not in `extendedFeasibleSet A q` lies in
`extendedFeasibleBoundary A q` whenever `feasibleSet A q` is nonempty. -/
theorem mem_extendedFeasibleBoundary_of_mem_cl_notMem_open {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} (hfeas : (feasibleSet A q).Nonempty)
    {y : ExtPoint n} (hcl : y ∈ clExtendedFeasibleSet A q) (hnot : y ∉ extendedFeasibleSet A q) :
    y ∈ extendedFeasibleBoundary A q := by
  rw [extendedFeasibleBoundary, (isClosed_clExtendedFeasibleSet A q).frontier_eq,
    interior_clExtendedFeasibleSet_eq hfeas]
  exact ⟨hcl, hnot⟩

end FeasibleSets

/-! ### Prior homotopy mappings and proposed KKT-based homotopy -/

section HomotopyFunctions

/-- Homotopy mapping of Yu, Huang, and Wang (2006) for PSD matrices:
`((1 - λ)(A x + q - y) + λ(x - x⁽⁰⁾), X Y e - λ e)`. -/
def yuHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x₀ x y : Fin n → ℝ) (lam : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((1 - lam) • (A *ᵥ x + q - y) + lam • (x - x₀),
   diagonal x *ᵥ y - lam • allOnes n)

/-- Homotopy mapping of Zhao, Zhang, and Liu (2010) for N-matrices:
`((1 - λ)(y - A x - q) + λ(x - x⁽⁰⁾), X y - λ X⁽⁰⁾ y⁽⁰⁾)`. -/
def zhaoHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x₀ y₀ x y : Fin n → ℝ) (lam : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((1 - lam) • (y - A *ᵥ x - q) + lam • (x - x₀),
   diagonal x *ᵥ y - lam • (diagonal x₀ *ᵥ y₀))

/-- Homotopy mapping of Xu, Liu, and Miao (2010) for P-matrices:
`((1 - λ)(y - A x - q) - λ(x - x⁽⁰⁾), X y - λ X⁽⁰⁾ y⁽⁰⁾)`. -/
def xuHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x₀ y₀ x y : Fin n → ℝ) (lam : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((1 - lam) • (y - A *ᵥ x - q) - lam • (x - x₀),
   diagonal x *ᵥ y - lam • (diagonal x₀ *ᵥ y₀))

/-- Homotopy mapping of Wang, Jiang, and Liu (2010) for P*-matrices:
`((1 - λ)(A x + q) - y + λ y⁽⁰⁾, X y - λ X⁽⁰⁾ y⁽⁰⁾)`. -/
def wangHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x₀ y₀ x y : Fin n → ℝ) (lam : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((1 - lam) • (A *ᵥ x + q) - y + lam • y₀,
   diagonal x *ᵥ y - lam • (diagonal x₀ *ᵥ y₀))

/-- Proposed KKT-based homotopy function `H(y, y⁽⁰⁾, λ)` of Dutta, Das, and Jana:
1. `(1 - λ)[(A + Aᵀ)x + q - z₁ - Aᵀ z₂] + λ(x - x⁽⁰⁾)`
2. `Z₁ x - λ Z₁⁽⁰⁾ x⁽⁰⁾`
3. `Z₂ (A x + q) - λ Z₂⁽⁰⁾ (A x⁽⁰⁾ + q)` -/
def kktHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) (lam : ℝ) : ExtPoint n :=
  ((1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) + lam • (y.1 - y₀.1),
   diagonal y.2.1 *ᵥ y.1 - lam • (diagonal y₀.2.1 *ᵥ y₀.1),
   diagonal y.2.2 *ᵥ (A *ᵥ y.1 + q) - lam • (diagonal y₀.2.2 *ᵥ (A *ᵥ y₀.1 + q)))

/-- Curried homotopy map `H_{y⁽⁰⁾}(y, λ) = H(y, y⁽⁰⁾, λ)`. -/
def kktHomotopyAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) (p : ExtPoint n × ℝ) : ExtPoint n :=
  kktHomotopy A q y₀ p.1 p.2

@[simp]
theorem kktHomotopyAt_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) (p : ExtPoint n × ℝ) :
    kktHomotopyAt A q y₀ p = kktHomotopy A q y₀ p.1 p.2 := by
  simp [kktHomotopyAt]

/-- The homotopy solution path `Γ_y⁽⁰⁾ = {(y, λ) ∈ ℱ₁ × (0, 1] : H(y, y⁽⁰⁾, λ) = 0}`. -/
def homotopyZeroSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) : Set (ExtPoint n × ℝ) :=
  {p | p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0}

theorem mem_homotopyZeroSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} {p : ExtPoint n × ℝ} :
    p ∈ homotopyZeroSet A q y₀ ↔
      p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0 := by
  rfl

/-- Limiting system at `λ = 0`:
`(A + Aᵀ)x + q - z₁ - Aᵀ z₂ = 0`, `Z₁ x = 0`, and `Z₂ (A x + q) = 0`. -/
def limitingSystem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y : ExtPoint n) : Prop :=
  (A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2 = 0 ∧
    (∀ i, y.2.1 i * y.1 i = 0) ∧
    (∀ i, y.2.2 i * (A *ᵥ y.1 + q) i = 0)

@[simp]
theorem kktHomotopy_fst_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) (lam : ℝ) (i : Fin n) :
    (kktHomotopy A q y₀ y lam).1 i =
      (1 - lam) * (((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) i) + lam * (y.1 i - y₀.1 i) := by
  simp [kktHomotopy]

@[simp]
theorem kktHomotopy_snd_fst_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) (lam : ℝ) (i : Fin n) :
    (kktHomotopy A q y₀ y lam).2.1 i = y.2.1 i * y.1 i - lam * (y₀.2.1 i * y₀.1 i) := by
  simp [kktHomotopy, mulVec_diagonal]

@[simp]
theorem kktHomotopy_snd_snd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) (lam : ℝ) (i : Fin n) :
    (kktHomotopy A q y₀ y lam).2.2 i =
      y.2.2 i * (A *ᵥ y.1 + q) i - lam * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i) := by
  simp [kktHomotopy, mulVec_diagonal]

/-- At `λ = 1`, `y = y⁽⁰⁾` solves the homotopy equation: `H(y⁽⁰⁾, y⁽⁰⁾, 1) = 0`. -/
@[simp]
theorem kktHomotopy_self_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) : kktHomotopy A q y₀ y₀ 1 = 0 := by
  ext i <;> simp [kktHomotopy]

/-- If `y₀ ∈ ℱ₁`, then `(y₀, 1) ∈ homotopyZeroSet A q y₀`. -/
theorem self_one_mem_homotopyZeroSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    (y₀, (1 : ℝ)) ∈ homotopyZeroSet A q y₀ :=
  ⟨hy₀, right_mem_Ioc.mpr zero_lt_one, kktHomotopy_self_one A q y₀⟩

/-- For `y₀ ∈ ℱ₁`, `y₀` is the unique solution of `H(y, y⁽⁰⁾, 1) = 0`. -/
theorem kktHomotopy_one_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) (y : ExtPoint n) :
    kktHomotopy A q y₀ y 1 = 0 ↔ y = y₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ kktHomotopy_self_one A q y₀⟩
  obtain ⟨⟨hx₀, hAx₀⟩, _, _⟩ := hy₀
  have h1 : y.1 = y₀.1 := by
    ext i
    have hi := congrFun (congrArg Prod.fst h) i
    simp only [kktHomotopy_fst_apply, sub_self, zero_mul, zero_add, one_mul, Prod.fst_zero,
      Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  have h2 : y.2.1 = y₀.2.1 := by
    ext i
    have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) h) i
    simp only [kktHomotopy_snd_fst_apply, one_mul, Prod.snd_zero, Prod.fst_zero,
      Pi.zero_apply, sub_eq_zero, h1] at hi
    exact mul_right_cancel₀ (hx₀ i).ne' hi
  have h3 : y.2.2 = y₀.2.2 := by
    ext i
    have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) h) i
    simp only [kktHomotopy_snd_snd_apply, one_mul, Prod.snd_zero,
      Pi.zero_apply, sub_eq_zero, h1] at hi
    exact mul_right_cancel₀ (hAx₀ i).ne' hi
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- At `λ = 0`, `H(y, y⁽⁰⁾, 0) = 0` holds if and only if `y` satisfies `limitingSystem A q y`. -/
theorem kktHomotopy_zero_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) : kktHomotopy A q y₀ y 0 = 0 ↔ limitingSystem A q y := by
  simp only [limitingSystem, Prod.ext_iff, funext_iff, kktHomotopy_fst_apply,
    kktHomotopy_snd_fst_apply, kktHomotopy_snd_snd_apply, sub_zero, one_mul, zero_mul,
    add_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]

/-- Smoothness (`C^∞`) of the full homotopy map `(y, y₀, λ) ↦ H(y, y₀, λ)`. -/
theorem contDiff_kktHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun p : ExtPoint n × ExtPoint n × ℝ ↦ kktHomotopy A q p.2.1 p.1 p.2.2) := by
  let L₁ := (A + Aᵀ).mulVecLin.toContinuousLinearMap
  let L₂ := Aᵀ.mulVecLin.toContinuousLinearMap
  let L₃ := A.mulVecLin.toContinuousLinearMap
  rw [contDiff_prod_iff]
  refine ⟨?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    simp only [Function.comp_apply, kktHomotopy_fst_apply, Pi.add_apply, Pi.sub_apply]
    have hL₁ : ∀ v : Fin n → ℝ, ((A + Aᵀ) *ᵥ v) i = (L₁ v) i := fun _ ↦ rfl
    have hL₂ : ∀ v : Fin n → ℝ, (Aᵀ *ᵥ v) i = (L₂ v) i := fun _ ↦ rfl
    simp only [hL₁, hL₂]
    fun_prop
  · rw [contDiff_prod_iff]
    refine ⟨?_, ?_⟩
    · rw [contDiff_pi]
      intro i
      simp only [Function.comp_apply, kktHomotopy_snd_fst_apply]
      fun_prop
    · rw [contDiff_pi]
      intro i
      simp only [Function.comp_apply, kktHomotopy_snd_snd_apply, Pi.add_apply]
      have hL₃ : ∀ v : Fin n → ℝ, (A *ᵥ v) i = (L₃ v) i := fun _ ↦ rfl
      simp only [hL₃]
      fun_prop

/-- Smoothness (`C^∞`) of the curried homotopy map `(y, λ) ↦ H(y, y₀, λ)` for fixed `y₀`. -/
theorem contDiff_kktHomotopyAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) : ContDiff ℝ ⊤ (kktHomotopyAt A q y₀) := by
  have hcomp : kktHomotopyAt A q y₀ =
      (fun p : ExtPoint n × ExtPoint n × ℝ ↦ kktHomotopy A q p.2.1 p.1 p.2.2) ∘
        fun p : ExtPoint n × ℝ ↦ (p.1, y₀, p.2) := rfl
  rw [hcomp]
  exact (contDiff_kktHomotopy A q).comp (by fun_prop)

/-! ### Support-index conditions at `λ = 0` -/

/-- Support-index sufficient condition (`homotopy.tex:307`): if `y = (x, z₁, z₂) ∈ ℱ̄₁` has
`x` vanishing on `I₂`, `A x + q` vanishing on `J₂`, and `I₂ᶜ ⊆ J₂`, then `x` solves `LCP(q, A)`. -/
theorem isLCPSol_of_support_subset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hy : y ∈ clExtendedFeasibleSet A q)
    {I₂ J₂ : Set (Fin n)} (hx : ∀ i ∈ I₂, y.1 i = 0)
    (hw : ∀ i ∈ J₂, (A *ᵥ y.1 + q) i = 0) (hIJ : I₂ᶜ ⊆ J₂) : IsLCPSol A q y.1 := by
  refine ⟨hy.1.1, hy.1.2, fun i ↦ ?_⟩
  dsimp only
  by_cases hi : i ∈ I₂
  · rw [hx i hi, zero_mul]
  · rw [hw i (hIJ hi), mul_zero]

/-- Partition-cover sufficient condition (`homotopy.tex:307`): if `I₁ ∪ I₂ = univ`,
`J₁ ∪ J₂ = univ`, `I₁ ⊆ J₂`, and `x` vanishes on `I₂` while `A x + q` vanishes on `J₂`,
then `x` solves `LCP(q, A)`. -/
theorem isLCPSol_of_partition_support {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hy : y ∈ clExtendedFeasibleSet A q)
    {I₁ I₂ J₂ : Set (Fin n)} (hI : I₁ ∪ I₂ = univ)
    (hx : ∀ i ∈ I₂, y.1 i = 0) (hw : ∀ i ∈ J₂, (A *ᵥ y.1 + q) i = 0)
    (hI₁J₂ : I₁ ⊆ J₂) : IsLCPSol A q y.1 := by
  refine isLCPSol_of_support_subset hy hx hw fun i hi ↦ hI₁J₂ ?_
  have huniv : i ∈ I₁ ∪ I₂ := hI ▸ mem_univ i
  exact huniv.resolve_right hi

/-- Necessary failure criterion (`homotopy.tex:307`): if `x i ≠ 0` and `(A x + q) i ≠ 0` for some
coordinate `i`, then `x` cannot solve `LCP(q, A)`. -/
theorem not_isLCPSol_of_coord_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {x : Fin n → ℝ} {i : Fin n} (hxi : x i ≠ 0) (hwi : (A *ᵥ x + q) i ≠ 0) :
    ¬ IsLCPSol A q x := by
  intro hsol
  exact mul_ne_zero hxi hwi (hsol.2.2 i)

end HomotopyFunctions

end Papers.arxiv_2108_06497
