module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2103_06613.PolyhedralCalc
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Convex Projection Problem, Associated MOCP, Geometric Dual, and Scalarizations

Formalization of Section 1 and Section 2 (`sec:notation`) of Löhne–Zhao–Shao (`arXiv:2103.06613`),
excluding Theorem `thm:duality` (proved in `GeometricDuality.lean`):

- Extended-real convex constraint functions `g_i : ℝ^n → ℝ ∪ {∞}` (`IsExtendedConvex`), feasible
  region `X` (`cppFeasible`), and projected set `Y = G[X]` (`cppImage`), together with the proof
  that `Y` is a full-dimensional convex body whenever `G` has full row rank and `X` is a convex
  body (`isConvexBody_cppImage`).
- Associated multiobjective convex program `(MOCP)` lifting `Γ(x) = (Gx, -e^T Gx)` (`mocpLift`),
  upper images `upperImage` / `mocpUpperImage`, `prop:MOCP` (`prop_mocp`), and `prop:appY`
  (`prop_appY_outer`, `prop_appY_inner`).
- Geometric dual `(MOCP*)`: dual objective `D*(t)` (`dualObj`), cone `K` (`dualConeK`), feasible
  region `T` (`dualFeasibleRegion`), lower image `D` (`mocpLowerImage`), weak duality
  (`weak_duality_upperImage_lowerImage`), H-characterization (`mem_mocpLowerImage_iff`),
  closedness, convexity, and hyperplane/duality maps `H`, `H*`, `Ψ`, `Ψ^{-1}` (`primalHyperplane`,
  `dualHyperplane`, `dualityMap`, `invDualityMap`).
- Weighted-sum `(P₁(w))` / `(D₁(w))` and Pascoletti–Serafini / translative `(P₂(v))` / `(D₂(v))`
  scalarizations and their weak duality theorems (`weakDuality_P1_D1`, `weakDuality_P2_D2`).

## Main declarations

- `Papers.arxiv_2103_06613.IsExtendedConvex`
- `Papers.arxiv_2103_06613.cppFeasible`, `Papers.arxiv_2103_06613.cppImage`,
  `Papers.arxiv_2103_06613.isConvexBody_cppImage`
- `Papers.arxiv_2103_06613.mocpLift`, `Papers.arxiv_2103_06613.upperImage`,
  `Papers.arxiv_2103_06613.mocpUpperImage`
- `Papers.arxiv_2103_06613.prop_mocp`, `Papers.arxiv_2103_06613.prop_appY_outer`,
  `Papers.arxiv_2103_06613.prop_appY_inner`
- `Papers.arxiv_2103_06613.dualObj`, `Papers.arxiv_2103_06613.dualConeK`,
  `Papers.arxiv_2103_06613.dualFeasibleRegion`, `Papers.arxiv_2103_06613.mocpLowerImage`,
  `Papers.arxiv_2103_06613.weak_duality_upperImage_lowerImage`
- `Papers.arxiv_2103_06613.primalHyperplane`, `Papers.arxiv_2103_06613.dualHyperplane`,
  `Papers.arxiv_2103_06613.dualityMap`, `Papers.arxiv_2103_06613.invDualityMap`
- `Papers.arxiv_2103_06613.IsOptimalP1`, `Papers.arxiv_2103_06613.IsOptimalD1`,
  `Papers.arxiv_2103_06613.IsFeasibleP2`, `Papers.arxiv_2103_06613.IsOptimalP2`,
  `Papers.arxiv_2103_06613.IsFeasibleD2`, `Papers.arxiv_2103_06613.IsOptimalD2`

## Source correspondence

- `main.tex` §1–§2 (`L157-309`): `\ref{CPP}`, `\ref{MOCP}`,
  ``, ``, `\ref{dual_MOCP}`, `\ref{P1}`, `\ref{D1}`, `\ref{P2}`,
  `\ref{D2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Extended-real convex constraints and Convex Projection Problem (CPP) -/

section ConvexProjectionProblem

/-- A function `h : E → ℝ ∪ {∞}` is convex if its epigraph inequality holds on `EReal`
under the convention `0 * ∞ = 0`. -/
def IsExtendedConvex {E : Type*} [AddCommMonoid E] [Module ℝ E] (h : E → WithTop ℝ) : Prop :=
  ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (h (a • x + b • y)).toEReal ≤ (a : EReal) * (h x).toEReal + (b : EReal) * (h y).toEReal

/-- Definitional equality for `IsExtendedConvex`. -/
theorem isExtendedConvex_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (h : E → WithTop ℝ) :
    IsExtendedConvex h =
      (∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (h (a • x + b • y)).toEReal ≤
          (a : EReal) * (h x).toEReal + (b : EReal) * (h y).toEReal) := by rfl

/-- Membership characterization for `IsExtendedConvex`. -/
@[simp, grind =]
theorem isExtendedConvex_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {h : E → WithTop ℝ} :
    IsExtendedConvex h ↔
      ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (h (a • x + b • y)).toEReal ≤
          (a : EReal) * (h x).toEReal + (b : EReal) * (h y).toEReal := by rfl

/-- Every globally convex real-valued function gives an `IsExtendedConvex` function into
`WithTop ℝ`. -/
theorem isExtendedConvex_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : IsExtendedConvex (fun x ↦ (f x : WithTop ℝ)) := by
  intro x y a b ha hb hab
  simp only [WithTop.toEReal_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- The feasible set `X = {x ∈ ℝ^n | ∀ i, g i x ≤ 0}` of `(CPP)`. -/
def cppFeasible {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, g i x ≤ (0 : WithTop ℝ)}

/-- Definitional equality for `cppFeasible`. -/
theorem cppFeasible_def {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    cppFeasible g = {x : EuclideanSpace ℝ (Fin n) | ∀ i, g i x ≤ (0 : WithTop ℝ)} := by rfl

@[simp, grind =]
theorem mem_cppFeasible_iff {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cppFeasible g ↔ ∀ i, g i x ≤ (0 : WithTop ℝ) := by rfl

/-- The feasible set `X` of `(CPP)` is convex when each constraint `g i` is convex. -/
theorem convex_cppFeasible {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hg : ∀ i, IsExtendedConvex (g i)) : Convex ℝ (cppFeasible g) := by
  intro x hx y hy a b ha hb hab i
  have hzero : ((0 : ℝ) : WithTop ℝ) = (0 : WithTop ℝ) := rfl
  rw [← hzero, ← WithTop.toEReal_le_toEReal_iff, WithTop.toEReal_coe]
  have hconv := hg i ha hb hab (x := x) (y := y)
  have hxa : (a : EReal) * (g i x).toEReal ≤ (0 : EReal) := by
    have hgx : (g i x).toEReal ≤ (0 : EReal) := by
      have hx' : g i x ≤ ((0 : ℝ) : WithTop ℝ) := hx i
      rw [← WithTop.toEReal_le_toEReal_iff, WithTop.toEReal_coe] at hx'
      exact hx'
    calc (a : EReal) * (g i x).toEReal ≤ (a : EReal) * 0 :=
          mul_le_mul_of_nonneg_left hgx (EReal.coe_nonneg.mpr ha)
      _ = 0 := mul_zero _
  have hyb : (b : EReal) * (g i y).toEReal ≤ (0 : EReal) := by
    have hgy : (g i y).toEReal ≤ (0 : EReal) := by
      have hy' : g i y ≤ ((0 : ℝ) : WithTop ℝ) := hy i
      rw [← WithTop.toEReal_le_toEReal_iff, WithTop.toEReal_coe] at hy'
      exact hy'
    calc (b : EReal) * (g i y).toEReal ≤ (b : EReal) * 0 :=
          mul_le_mul_of_nonneg_left hgy (EReal.coe_nonneg.mpr hb)
      _ = 0 := mul_zero _
  exact hconv.trans (by simpa using add_le_add hxa hyb)

/-- The projected target set `Y = G[X] ⊆ ℝ^q` of `(CPP)`. -/
noncomputable def cppImage {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  (Matrix.toEuclideanLin G) '' cppFeasible g

/-- Definitional equality for `cppImage`. -/
theorem cppImage_def {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    cppImage G g = (Matrix.toEuclideanLin G) '' cppFeasible g := by rfl

@[simp, grind =]
theorem mem_cppImage_iff {q n m : ℕ} {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ} {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ cppImage G g ↔ ∃ x ∈ cppFeasible g, Matrix.toEuclideanLin G x = y := by rfl

/-- A full row rank matrix `G ∈ ℝ^{q×n}` induces a surjective linear map `ℝ^n → ℝ^q`. -/
theorem surjective_toEuclideanLin_of_rank_eq {q n : ℕ} {G : Matrix (Fin q) (Fin n) ℝ}
    (hG : G.rank = q) : Function.Surjective (Matrix.toEuclideanLin G) := by
  have hfin : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin G)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [← Matrix.rank_eq_finrank_range_toLin G
      (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    rw [hG, finrank_euclideanSpace_fin]
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)

/-- Under full row rank of `G`, the projection `Y = G[X]` of a convex body `X` is a convex
body. -/
theorem isConvexBody_cppImage {q n m : ℕ} {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hG : G.rank = q) (hX : Convex.IsConvexBody (cppFeasible g)) :
    Convex.IsConvexBody (cppImage G g) := by
  let gLin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  have hsurj : Function.Surjective gLin := by
    simpa [gLin] using surjective_toEuclideanLin_of_rank_eq hG
  have hopen : IsOpen (gLin '' interior (cppFeasible g)) :=
    gLin.isOpenMap hsurj _ isOpen_interior
  have hsub : gLin '' interior (cppFeasible g) ⊆ cppImage G g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, interior_subset hx, rfl⟩
  refine ⟨hX.convex.linear_image (Matrix.toEuclideanLin G),
    hX.isCompact.image gLin.continuous, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hX.nonempty_interior
  exact ⟨gLin x₀, interior_maximal hsub hopen ⟨x₀, hx₀, rfl⟩⟩

end ConvexProjectionProblem

/-! ### Associated MOCP, upper image, Proposition `prop:MOCP`, and Proposition `prop:appY` -/

section AssociatedMOCP

/-- The associated objective map `Γ(x) = (Gx, -e^T Gx)` from `ℝ^n` to `ℝ^{q+1}`. -/
noncomputable def mocpLift {q n : ℕ} (G : Matrix (Fin q) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (q + 1)) :=
  (liftToZeroSum q).comp (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))

/-- Definitional equality for `mocpLift`. -/
theorem mocpLift_def {q n : ℕ} (G : Matrix (Fin q) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mocpLift G x = liftToZeroSum q (Matrix.toEuclideanLin G x) := by rfl

theorem mocpLift_mem_zeroSumHyperplane {q n : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mocpLift G x ∈ zeroSumHyperplane q := by
  rw [mocpLift_def]
  exact liftToZeroSum_mem_zeroSumHyperplane q _

@[simp]
theorem dropLast_mocpLift {q n : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dropLast q (mocpLift G x) = Matrix.toEuclideanLin G x := by
  rw [mocpLift_def, dropLast_liftToZeroSum]

/-- The upper image `P = S + ℝ^{q+1}_+` associated to an objective image set `S ⊆ ℝ^{q+1}`. -/
def upperImage {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  S + nonnegOrthant (q + 1)

/-- Definitional equality for `upperImage`. -/
theorem upperImage_def {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    upperImage S = S + nonnegOrthant (q + 1) := by rfl

@[simp, grind =]
theorem mem_upperImage_iff {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ upperImage S ↔ ∃ s ∈ S, ∀ i, s i ≤ y i := by
  rw [upperImage_def, Set.mem_add]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    rw [mem_nonnegOrthant_iff] at ht
    exact ⟨s, hs, fun i ↦ by simpa using ht i⟩
  · rintro ⟨s, hs, hle⟩
    exact ⟨s, hs, y - s, mem_nonnegOrthant_iff.mpr fun i ↦ sub_nonneg.mpr (hle i),
      add_sub_cancel s y⟩

theorem subset_upperImage {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    S ⊆ upperImage S := fun s hs ↦
  Set.mem_add.mpr ⟨s, hs, 0, zero_mem_nonnegOrthant (q + 1), add_zero s⟩

theorem nonempty_interior_upperImage {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hS : S.Nonempty) : (interior (upperImage S)).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  let U : Set (EuclideanSpace ℝ (Fin (q + 1))) := {y | ∀ i, s i < y i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin (q + 1), {y : EuclideanSpace ℝ (Fin (q + 1)) | s i < y i} from by
      ext y; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hU_sub : U ⊆ upperImage S := fun y hy ↦
    mem_upperImage_iff.mpr ⟨s, hs, fun i ↦ (hy i).le⟩
  refine ⟨s + allOnes (q + 1), interior_maximal hU_sub hU_open fun i ↦ ?_⟩
  simp

theorem upperImage_add_nonnegOrthant {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    upperImage S + nonnegOrthant (q + 1) = upperImage S := by
  ext y
  rw [Set.mem_add, mem_upperImage_iff]
  constructor
  · rintro ⟨w, hw, t₂, ht₂, rfl⟩
    rw [mem_upperImage_iff] at hw
    rw [mem_nonnegOrthant_iff] at ht₂
    obtain ⟨s, hs, hle⟩ := hw
    exact ⟨s, hs, fun i ↦ by simpa using add_le_add (hle i) (ht₂ i)⟩
  · rintro ⟨s, hs, hle⟩
    exact ⟨y, mem_upperImage_iff.mpr ⟨s, hs, hle⟩, 0, zero_mem_nonnegOrthant (q + 1), add_zero y⟩

theorem isClosed_upperImage_of_isCompact {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hS : IsCompact S) : IsClosed (upperImage S) := by
  rw [upperImage_def]
  simpa [vadd_eq_add] using (isClosed_nonnegOrthant (q + 1)).vadd_left_of_isCompact hS

theorem closure_upperImage_eq_of_isCompact {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hS : IsCompact S) : closure (upperImage S) = upperImage S :=
  (isClosed_upperImage_of_isCompact hS).closure_eq

theorem convex_upperImage_of_convex {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hS : Convex ℝ S) : Convex ℝ (upperImage S) :=
  hS.add (convex_nonnegOrthant (q + 1))

/-- When an objective map `Γ` has componentwise convex coordinates on convex `X`, its upper
image `Γ[X] + ℝ^{q+1}_+` is convex even if `Γ[X]` itself is not. -/
theorem convex_upperImage_image {E : Type*} [AddCommMonoid E] [Module ℝ E] {q : ℕ}
    {X : Set E} (hX : Convex ℝ X) {Γ : E → EuclideanSpace ℝ (Fin (q + 1))}
    (hΓ : ∀ k, ConvexOn ℝ X (fun x ↦ Γ x k)) : Convex ℝ (upperImage (Γ '' X)) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_upperImage_iff] at hy₁ hy₂ ⊢
  obtain ⟨x₁, hx₁, hle₁⟩ := hy₁
  obtain ⟨x₂, hx₂, hle₂⟩ := hy₂
  obtain ⟨u₁, hu₁, rfl⟩ := hx₁
  obtain ⟨u₂, hu₂, rfl⟩ := hx₂
  refine ⟨Γ (a • u₁ + b • u₂), ⟨a • u₁ + b • u₂, hX hu₁ hu₂ ha hb hab, rfl⟩, fun k ↦ ?_⟩
  have hconv := (hΓ k).2 hu₁ hu₂ ha hb hab
  have hrhs : a * Γ u₁ k + b * Γ u₂ k ≤ a * y₁ k + b * y₂ k :=
    add_le_add (mul_le_mul_of_nonneg_left (hle₁ k) ha) (mul_le_mul_of_nonneg_left (hle₂ k) hb)
  exact hconv.trans hrhs

/-- The upper image `P = Γ[X] + ℝ^{q+1}_+` of the `(MOCP)` associated to `(CPP)`. -/
noncomputable def mocpUpperImage {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  upperImage (mocpLift G '' cppFeasible g)

/-- Definitional equality for `mocpUpperImage`. -/
theorem mocpUpperImage_def {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    mocpUpperImage G g = upperImage (mocpLift G '' cppFeasible g) := by rfl

theorem isCompact_mocpLift_image {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hX_comp : IsCompact (cppFeasible g)) :
    IsCompact (mocpLift G '' cppFeasible g) :=
  hX_comp.image (mocpLift G).continuous

theorem isClosed_mocpUpperImage {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hX_comp : IsCompact (cppFeasible g)) :
    IsClosed (mocpUpperImage G g) :=
  isClosed_upperImage_of_isCompact (isCompact_mocpLift_image G hX_comp)

theorem convex_mocpUpperImage {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hX_conv : Convex ℝ (cppFeasible g)) :
    Convex ℝ (mocpUpperImage G g) :=
  convex_upperImage_of_convex (hX_conv.linear_image (mocpLift G).toLinearMap)

/-- Proposition `prop:MOCP` (i): `Γ[X] = P ∩ H`. -/
theorem prop_mocp_fst {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    mocpLift G '' cppFeasible g = mocpUpperImage G g ∩ zeroSumHyperplane q := by
  ext y
  constructor
  · intro hy
    refine ⟨subset_upperImage _ hy, ?_⟩
    obtain ⟨x, _, rfl⟩ := hy
    exact mocpLift_mem_zeroSumHyperplane G x
  · rintro ⟨hyP, hyH⟩
    rw [mocpUpperImage_def, upperImage_def, Set.mem_add] at hyP
    obtain ⟨_, ⟨x, hx, rfl⟩, t, ht, rfl⟩ := hyP
    rw [mem_nonnegOrthant_iff] at ht
    rw [mem_zeroSumHyperplane_iff] at hyH
    have hsum_t : ∑ i : Fin (q + 1), t i = 0 := by
      have h0 : ∑ i : Fin (q + 1), mocpLift G x i = 0 :=
        mem_zeroSumHyperplane_iff.mp (mocpLift_mem_zeroSumHyperplane G x)
      simp only [PiLp.add_apply, Finset.sum_add_distrib, h0, zero_add] at hyH
      exact hyH
    have ht0 : t = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ht j)).mp hsum_t i (Finset.mem_univ i)
    rw [ht0, add_zero]
    exact ⟨x, hx, rfl⟩

/-- Proposition `prop:MOCP` (ii): `Y = π[Γ[X]]`. -/
theorem prop_mocp_snd {q n m : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ) :
    cppImage G g = dropLast q '' (mocpLift G '' cppFeasible g) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mocpLift G x, ⟨x, hx, rfl⟩, dropLast_mocpLift G x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (dropLast_mocpLift G x).symm⟩

/-- Proposition `prop:appY` (i): any outer approximation `P_outer ⊇ P` yields an outer
approximation `Y_outer = π[P_outer ∩ H] ⊇ Y`. -/
theorem prop_appY_outer {q n m : ℕ} {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {P_outer : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (houter : mocpUpperImage G g ⊆ P_outer) :
    cppImage G g ⊆ dropLast q '' (P_outer ∩ zeroSumHyperplane q) := by
  rw [prop_mocp_snd, prop_mocp_fst]
  exact Set.image_mono (Set.inter_subset_inter_left (zeroSumHyperplane q) houter)

/-- Proposition `prop:appY` (ii): any inner approximation `P_inner ⊆ P` yields an inner
approximation `Y_inner = π[P_inner ∩ H] ⊆ Y`. -/
theorem prop_appY_inner {q n m : ℕ} {G : Matrix (Fin q) (Fin n) ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {P_inner : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hinner : P_inner ⊆ mocpUpperImage G g) :
    dropLast q '' (P_inner ∩ zeroSumHyperplane q) ⊆ cppImage G g := by
  rw [prop_mocp_snd, prop_mocp_fst]
  exact Set.image_mono (Set.inter_subset_inter_left (zeroSumHyperplane q) hinner)

end AssociatedMOCP

/-! ### Geometric dual (MOCP*), lower image D, weak duality, and duality mappings -/

section GeometricDual

/-- Dual objective `D*(t) = (t₁, ..., t_q, inf_{y ∈ S} w(t)^T y)` for an MOCP with image `S`. -/
noncomputable def dualObj {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (t : EuclideanSpace ℝ (Fin (q + 1))) : EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin q ↦ t i.castSucc) (sInf {⟪dualWeight q t, y⟫ | y ∈ S}))

/-- Definitional equality for `dualObj`. -/
theorem dualObj_def {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (t : EuclideanSpace ℝ (Fin (q + 1))) :
    dualObj S t = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (fun i : Fin q ↦ t i.castSucc) (sInf {⟪dualWeight q t, y⟫ | y ∈ S})) := by rfl

@[simp]
theorem dualObj_apply_castSucc {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (t : EuclideanSpace ℝ (Fin (q + 1))) (i : Fin q) :
    dualObj S t i.castSucc = t i.castSucc := by
  rw [dualObj_def]
  simp [Fin.snoc_castSucc]

@[simp]
theorem dualObj_apply_last {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (t : EuclideanSpace ℝ (Fin (q + 1))) :
    dualObj S t (Fin.last q) = sInf {⟪dualWeight q t, y⟫ | y ∈ S} := by
  rw [dualObj_def]
  simp [Fin.snoc_last]

@[simp]
theorem dualWeight_dualObj {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (t : EuclideanSpace ℝ (Fin (q + 1))) :
    dualWeight q (dualObj S t) = dualWeight q t := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [dualWeight_apply_last]
  · simp [dualWeight_apply_castSucc]

theorem coupling_dualObj {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1))))
    (y t : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q y (dualObj S t) = ⟪dualWeight q t, y⟫ - sInf {⟪dualWeight q t, z⟫ | z ∈ S} := by
  simp [coupling_def]

/-- Dual ordering cone `K = ℝ_+ (0, ..., 0, 1)^T` in `ℝ^{q+1}`. -/
def dualConeK (q : ℕ) : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {z | (∀ i : Fin q, z i.castSucc = 0) ∧ 0 ≤ z (Fin.last q)}

/-- Definitional equality for `dualConeK`. -/
theorem dualConeK_def (q : ℕ) :
    dualConeK q =
      {z : EuclideanSpace ℝ (Fin (q + 1)) |
        (∀ i : Fin q, z i.castSucc = 0) ∧ 0 ≤ z (Fin.last q)} := by rfl

@[simp, grind =]
theorem mem_dualConeK_iff {q : ℕ} {z : EuclideanSpace ℝ (Fin (q + 1))} :
    z ∈ dualConeK q ↔ (∀ i : Fin q, z i.castSucc = 0) ∧ 0 ≤ z (Fin.last q) := by rfl

theorem zero_mem_dualConeK (q : ℕ) : (0 : EuclideanSpace ℝ (Fin (q + 1))) ∈ dualConeK q :=
  ⟨fun _ ↦ rfl, le_rfl⟩

theorem single_last_mem_dualConeK {q : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    EuclideanSpace.single (Fin.last q) r ∈ dualConeK q := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp [Fin.castSucc_ne_last]
  · simpa only [PiLp.single_eq_same] using hr

/-- Feasible region `T = {t ∈ ℝ^{q+1} | w(t) ≥ 0}` of the geometric dual `(MOCP*)`. -/
def dualFeasibleRegion (q : ℕ) : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {t | ∀ i, 0 ≤ dualWeight q t i}

/-- Definitional equality for `dualFeasibleRegion`. -/
theorem dualFeasibleRegion_def (q : ℕ) :
    dualFeasibleRegion q =
      {t : EuclideanSpace ℝ (Fin (q + 1)) | ∀ i, 0 ≤ dualWeight q t i} := by rfl

@[simp, grind =]
theorem mem_dualFeasibleRegion_iff {q : ℕ} {t : EuclideanSpace ℝ (Fin (q + 1))} :
    t ∈ dualFeasibleRegion q ↔ ∀ i, 0 ≤ dualWeight q t i := by rfl

theorem convex_dualFeasibleRegion (q : ℕ) : Convex ℝ (dualFeasibleRegion q) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab i
  rw [mem_dualFeasibleRegion_iff] at ht₁ ht₂
  rw [dualWeight_convexCombo q t₁ t₂ hab, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (ht₁ i)) (mul_nonneg hb (ht₂ i))

theorem isClosed_dualFeasibleRegion (q : ℕ) : IsClosed (dualFeasibleRegion q) := by
  rw [dualFeasibleRegion_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp (continuous_dualWeight q))

/-- The lower image `D = D*[T] - K` of `(MOCP*)` for an objective image `S ⊆ ℝ^{q+1}`. -/
noncomputable def mocpLowerImage {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  dualObj S '' dualFeasibleRegion q - dualConeK q

/-- Definitional equality for `mocpLowerImage`. -/
theorem mocpLowerImage_def {q : ℕ} (S : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    mocpLowerImage S = dualObj S '' dualFeasibleRegion q - dualConeK q := by rfl

theorem bddBelow_image_dualWeight_of_isCompact {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hS : IsCompact S)
    (t : EuclideanSpace ℝ (Fin (q + 1))) :
    BddBelow {⟪dualWeight q t, y⟫ | y ∈ S} := by
  have hcomp : IsCompact ((fun y ↦ ⟪dualWeight q t, y⟫) '' S) :=
    hS.image (innerSL ℝ (dualWeight q t)).continuous
  simpa [Set.image] using hcomp.bddBelow

/-- Characterization of `D` by dual inequalities: `y* ∈ D` iff `w(y*) ≥ 0` and
`φ(y, y*) ≥ 0` for all `y ∈ S` (when `S` is nonempty and compact). -/
theorem mem_mocpLowerImage_iff {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : S.Nonempty) (hScomp : IsCompact S) {yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    yStar ∈ mocpLowerImage S ↔
      yStar ∈ dualFeasibleRegion q ∧ ∀ y ∈ S, 0 ≤ coupling q y yStar := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, k, hk, rfl⟩
    rw [mem_dualConeK_iff] at hk
    have hdw_eq : dualWeight q (dualObj S t - k) = dualWeight q t := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [dualWeight_apply_last, PiLp.sub_apply, dualObj_apply_castSucc, hk.1, sub_zero]
      · simp [dualWeight_apply_castSucc, PiLp.sub_apply, hk.1 i]
    refine ⟨fun i ↦ hdw_eq ▸ ht i, fun y hy ↦ ?_⟩
    rw [coupling_def, hdw_eq, PiLp.sub_apply, dualObj_apply_last]
    have hinf : sInf {⟪dualWeight q t, z⟫ | z ∈ S} ≤ ⟪dualWeight q t, y⟫ :=
      csInf_le (bddBelow_image_dualWeight_of_isCompact hScomp t) ⟨y, hy, rfl⟩
    linarith [hk.2]
  · rintro ⟨hyT, hcoupl⟩
    have hle : yStar (Fin.last q) ≤ sInf {⟪dualWeight q yStar, y⟫ | y ∈ S} := by
      refine le_csInf ?_ ?_
      · obtain ⟨y₀, hy₀⟩ := hSne
        exact ⟨⟪dualWeight q yStar, y₀⟫, y₀, hy₀, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        have h1 := hcoupl y hy
        rw [coupling_def] at h1
        linarith
    let r : ℝ := sInf {⟪dualWeight q yStar, y⟫ | y ∈ S} - yStar (Fin.last q)
    have hr : 0 ≤ r := sub_nonneg.mpr hle
    refine ⟨dualObj S yStar, ⟨yStar, hyT, rfl⟩,
      EuclideanSpace.single (Fin.last q) r, single_last_mem_dualConeK hr, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [PiLp.sub_apply, dualObj_apply_last, PiLp.single_apply, ↓reduceIte, r]
      ring
    · simp [PiLp.sub_apply, Fin.castSucc_ne_last]

/-- Weak duality between upper image `P = S + ℝ^{q+1}_+` and lower image `D`: for all
`y ∈ P` and `y* ∈ D`, `φ(y, y*) ≥ 0`. -/
theorem weak_duality_upperImage_lowerImage {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : S.Nonempty) (hScomp : IsCompact S)
    {y yStar : EuclideanSpace ℝ (Fin (q + 1))}
    (hy : y ∈ upperImage S) (hyStar : yStar ∈ mocpLowerImage S) :
    0 ≤ coupling q y yStar := by
  obtain ⟨hyT, hS_nn⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp hyStar
  rw [upperImage_def, Set.mem_add] at hy
  obtain ⟨s, hs, r, hr, rfl⟩ := hy
  rw [mem_nonnegOrthant_iff] at hr
  rw [coupling_add_vector_left]
  have hs_nn := hS_nn s hs
  have hr_nn : 0 ≤ ⟪dualWeight q yStar, r⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonneg (hr i) (hyT i)
  linarith

/-- Weak duality characterization of `D`: `y* ∈ D` iff `w(y*) ≥ 0` and `φ(y, y*) ≥ 0` on `P`. -/
theorem mem_mocpLowerImage_iff_forall_upperImage {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    yStar ∈ mocpLowerImage S ↔
      yStar ∈ dualFeasibleRegion q ∧ ∀ y ∈ upperImage S, 0 ≤ coupling q y yStar := by
  constructor
  · intro hyStar
    exact ⟨((mem_mocpLowerImage_iff hSne hScomp).mp hyStar).1,
      fun y hy ↦ weak_duality_upperImage_lowerImage hSne hScomp hy hyStar⟩
  · rintro ⟨hyT, hP⟩
    exact (mem_mocpLowerImage_iff hSne hScomp).mpr
      ⟨hyT, fun s hs ↦ hP s (subset_upperImage S hs)⟩

theorem isClosed_mocpLowerImage {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : S.Nonempty) (hScomp : IsCompact S) : IsClosed (mocpLowerImage S) := by
  have heq : mocpLowerImage S =
      dualFeasibleRegion q ∩ ⋂ y ∈ S, {yStar | 0 ≤ coupling q y yStar} := by
    ext yStar
    simp [mem_mocpLowerImage_iff hSne hScomp]
  rw [heq]
  refine (isClosed_dualFeasibleRegion q).inter ?_
  refine isClosed_biInter fun y _ ↦ ?_
  exact isClosed_le continuous_const (continuous_coupling_right q y)

theorem convex_mocpLowerImage {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hSne : S.Nonempty) (hScomp : IsCompact S) : Convex ℝ (mocpLowerImage S) := by
  intro yStar₁ h₁ yStar₂ h₂ a b ha hb hab
  obtain ⟨hT₁, hS₁⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp h₁
  obtain ⟨hT₂, hS₂⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp h₂
  refine (mem_mocpLowerImage_iff hSne hScomp).mpr
    ⟨convex_dualFeasibleRegion q hT₁ hT₂ ha hb hab, fun y hy ↦ ?_⟩
  rw [coupling_convexCombo_right q y yStar₁ yStar₂ hab]
  exact add_nonneg (mul_nonneg ha (hS₁ y hy)) (mul_nonneg hb (hS₂ y hy))

/-- Bipolarity for the upper and lower images: when `S` is nonempty compact and `P = upperImage S`
is convex, `y ∈ P` iff `φ(y, y*) ≥ 0` for all `y* ∈ D`. -/
theorem mem_upperImage_iff_forall_mem_lowerImage {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S)) {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ upperImage S ↔ ∀ yStar ∈ mocpLowerImage S, 0 ≤ coupling q y yStar := by
  refine ⟨fun hy yStar hyStar ↦ weak_duality_upperImage_lowerImage hSne hScomp hy hyStar,
    fun h ↦ ?_⟩
  by_contra hyP
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let P := upperImage S
  have hPclosed : IsClosed P := isClosed_upperImage_of_isCompact hScomp
  obtain ⟨f, u, hfy, huf⟩ := geometric_hahn_banach_point_closed hPconv hPclosed hyP
  have ⟨s₀, hs₀⟩ := hSne
  have hs₀P : s₀ ∈ P := subset_upperImage S hs₀
  have hf_coord : ∀ i : Fin (q + 1), 0 ≤ f (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    by_contra hneg
    have hi_neg : f (EuclideanSpace.single i (1 : ℝ)) < 0 := lt_of_not_ge hneg
    let t : ℝ := (u - f s₀ - 1) / f (EuclideanSpace.single i (1 : ℝ))
    have hmem : s₀ + max t 0 • EuclideanSpace.single i (1 : ℝ) ∈ P := by
      refine Set.mem_add.mpr ⟨s₀, hs₀, max t 0 • EuclideanSpace.single i (1 : ℝ), ?_, rfl⟩
      refine smul_mem_nonnegOrthant (le_max_right t 0) (mem_nonnegOrthant_iff.mpr fun j ↦ ?_)
      simp [PiLp.single_apply]
      split_ifs <;> norm_num
    have hlt := huf _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht] at hlt
      have hmul : t * f (EuclideanSpace.single i (1 : ℝ)) = u - f s₀ - 1 :=
        div_mul_cancel₀ _ hi_neg.ne
      linarith
    · exact ht (div_nonneg_of_nonpos (by linarith [huf s₀ hs₀P]) hi_neg.le)
  let W : ℝ := ∑ i : Fin (q + 1), f (EuclideanSpace.single i (1 : ℝ))
  have hW_pos : 0 < W := by
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hf_coord i
    refine lt_of_le_of_ne hW_nn fun hW0 ↦ ?_
    have hcoord0 : ∀ i : Fin (q + 1), f (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hf_coord j)).mp hW0.symm i (Finset.mem_univ i)
    have hf0 : ∀ z : E, f z = 0 := fun z ↦ by
      have hdecomp : z = ∑ i : Fin (q + 1), z i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hdecomp, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [map_smul, hcoord0 i]
    have h1 := huf s₀ hs₀P
    rw [hf0 y] at hfy
    rw [hf0 s₀] at h1
    linarith
  let yStar : E := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin q ↦ f (EuclideanSpace.single i.castSucc (1 : ℝ)) / W) (u / W))
  have hdw_cast : ∀ i : Fin q,
      dualWeight q yStar i.castSucc = f (EuclideanSpace.single i.castSucc (1 : ℝ)) / W := by
    intro i
    rw [dualWeight_apply_castSucc]
    simp [yStar, Fin.snoc_castSucc]
  have hdw_last :
      dualWeight q yStar (Fin.last q) = f (EuclideanSpace.single (Fin.last q) (1 : ℝ)) / W := by
    rw [dualWeight_apply_last]
    have hsum_cast : ∑ i : Fin q, yStar i.castSucc =
        (∑ i : Fin q, f (EuclideanSpace.single i.castSucc (1 : ℝ))) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [yStar, Fin.snoc_castSucc]
    have hW_eq : W = (∑ i : Fin q, f (EuclideanSpace.single i.castSucc (1 : ℝ))) +
        f (EuclideanSpace.single (Fin.last q) (1 : ℝ)) := by
      dsimp [W]
      exact Fin.sum_univ_castSucc _
    rw [hsum_cast, one_sub_div hW_pos.ne', hW_eq]
    ring
  have hdw_nn : yStar ∈ dualFeasibleRegion q := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hdw_last]; exact div_nonneg (hf_coord (Fin.last q)) hW_pos.le
    · rw [hdw_cast j]; exact div_nonneg (hf_coord j.castSucc) hW_pos.le
  have hcoupling_eq : ∀ z : E, coupling q z yStar = (f z - u) / W := by
    intro z
    rw [coupling_def]
    have hlast_yStar : yStar (Fin.last q) = u / W := by
      simp [yStar, Fin.snoc_last]
    have hfz : f z = ∑ i : Fin (q + 1), z i * f (EuclideanSpace.single i (1 : ℝ)) := by
      have hdecomp : z = ∑ i : Fin (q + 1), z i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hdecomp, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul]
    have hinner : ⟪dualWeight q yStar, z⟫ = f z / W := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, hfz, Fin.sum_univ_castSucc, add_div,
        Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, hdw_cast i]
        ring
      · simp only [RCLike.inner_apply, conj_trivial, hdw_last]
        ring
    rw [hinner, hlast_yStar, sub_div]
  have hyStar_D : yStar ∈ mocpLowerImage S := by
    refine (mem_mocpLowerImage_iff hSne hScomp).mpr ⟨hdw_nn, fun s hs ↦ ?_⟩
    rw [hcoupling_eq s]
    exact div_nonneg (sub_nonneg.mpr (huf s (subset_upperImage S hs)).le) hW_pos.le
  have hy_nn := h yStar hyStar_D
  rw [hcoupling_eq y, le_div_iff₀ hW_pos, zero_mul, sub_nonneg] at hy_nn
  linarith

/-- Primal hyperplane `H(y*) = {y ∈ ℝ^{q+1} | φ(y, y*) = 0}`. -/
noncomputable def primalHyperplane (q : ℕ) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {y | coupling q y yStar = 0}

/-- Definitional equality for `primalHyperplane`. -/
theorem primalHyperplane_def (q : ℕ) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    primalHyperplane q yStar = {y : EuclideanSpace ℝ (Fin (q + 1)) | coupling q y yStar = 0} := by
  rfl

@[simp, grind =]
theorem mem_primalHyperplane_iff {q : ℕ} {y yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ primalHyperplane q yStar ↔ coupling q y yStar = 0 := by rfl

/-- Dual hyperplane `H*(y) = {y* ∈ ℝ^{q+1} | φ(y, y*) = 0}`. -/
noncomputable def dualHyperplane (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  {yStar | coupling q y yStar = 0}

/-- Definitional equality for `dualHyperplane`. -/
theorem dualHyperplane_def (q : ℕ) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    dualHyperplane q y = {yStar : EuclideanSpace ℝ (Fin (q + 1)) | coupling q y yStar = 0} := by
  rfl

@[simp, grind =]
theorem mem_dualHyperplane_iff {q : ℕ} {y yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    yStar ∈ dualHyperplane q y ↔ coupling q y yStar = 0 := by rfl

/-- Geometric duality mapping `Ψ(F*) = (⋂ y* ∈ F*, H(y*)) ∩ P`. -/
noncomputable def dualityMap (q : ℕ) (P FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  (⋂ yStar ∈ FStar, primalHyperplane q yStar) ∩ P

/-- Definitional equality for `dualityMap`. -/
theorem dualityMap_def (q : ℕ) (P FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    dualityMap q P FStar = (⋂ yStar ∈ FStar, primalHyperplane q yStar) ∩ P := by rfl

@[simp, grind =]
theorem mem_dualityMap_iff {q : ℕ} {P FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ dualityMap q P FStar ↔ y ∈ P ∧ ∀ yStar ∈ FStar, coupling q y yStar = 0 := by
  rw [dualityMap_def, Set.mem_inter_iff, Set.mem_iInter₂]
  simp [and_comm]

theorem dualityMap_antitone {q : ℕ} (P : Set (EuclideanSpace ℝ (Fin (q + 1))))
    {FStar₁ FStar₂ : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hsub : FStar₁ ⊆ FStar₂) :
    dualityMap q P FStar₂ ⊆ dualityMap q P FStar₁ := by
  intro y hy
  rw [mem_dualityMap_iff] at hy ⊢
  exact ⟨hy.1, fun yStar hyStar ↦ hy.2 yStar (hsub hyStar)⟩

/-- Inverse geometric duality mapping `Ψ^{-1}(F) = (⋂ y ∈ F, H*(y)) ∩ D`. -/
noncomputable def invDualityMap (q : ℕ) (D F : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  (⋂ y ∈ F, dualHyperplane q y) ∩ D

/-- Definitional equality for `invDualityMap`. -/
theorem invDualityMap_def (q : ℕ) (D F : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    invDualityMap q D F = (⋂ y ∈ F, dualHyperplane q y) ∩ D := by rfl

@[simp, grind =]
theorem mem_invDualityMap_iff {q : ℕ} {D F : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    {yStar : EuclideanSpace ℝ (Fin (q + 1))} :
    yStar ∈ invDualityMap q D F ↔ yStar ∈ D ∧ ∀ y ∈ F, coupling q y yStar = 0 := by
  rw [invDualityMap_def, Set.mem_inter_iff, Set.mem_iInter₂]
  simp [and_comm]

theorem invDualityMap_antitone {q : ℕ} (D : Set (EuclideanSpace ℝ (Fin (q + 1))))
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hsub : F₁ ⊆ F₂) :
    invDualityMap q D F₂ ⊆ invDualityMap q D F₁ := by
  intro yStar hyStar
  rw [mem_invDualityMap_iff] at hyStar ⊢
  exact ⟨hyStar.1, fun y hy ↦ hyStar.2 y (hsub hy)⟩

end GeometricDual

/-! ### Scalarization programs (P₁(w)), (D₁(w)), (P₂(v)), and (D₂(v)) -/

section Scalarizations

/-- Optimality of `x ∈ ℝ^n` for the weighted-sum scalarization `(P₁(w))`. -/
def IsOptimalP1 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ cppFeasible g ∧ ∀ x' ∈ cppFeasible g, ⟪w, Γ x⟫ ≤ ⟪w, Γ x'⟫

/-- Definitional equality for `IsOptimalP1`. -/
theorem isOptimalP1_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    IsOptimalP1 Γ g w x =
      (x ∈ cppFeasible g ∧ ∀ x' ∈ cppFeasible g, ⟪w, Γ x⟫ ≤ ⟪w, Γ x'⟫) := by rfl

@[simp, grind =]
theorem isOptimalP1_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {w : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)} :
    IsOptimalP1 Γ g w x ↔ x ∈ cppFeasible g ∧ ∀ x' ∈ cppFeasible g, ⟪w, Γ x⟫ ≤ ⟪w, Γ x'⟫ := by
  rfl

/-- Lagrangian `w^T Γ(x) + u^T g(x)` in `EReal` under the convention `0 * ∞ = 0`. -/
noncomputable def lagrangian {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((⟪w, Γ x⟫ : ℝ) : EReal) + ∑ i : Fin m, (u i : EReal) * (g i x).toEReal

/-- Definitional equality for `lagrangian`. -/
theorem lagrangian_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    lagrangian Γ g w u x =
      ((⟪w, Γ x⟫ : ℝ) : EReal) + ∑ i : Fin m, (u i : EReal) * (g i x).toEReal := by rfl

/-- Objective function of `(D₁(w))`: `inf_{x ∈ ℝ^n} [w^T Γ(x) + u^T g(x)]`. -/
noncomputable def dualObj1 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n), lagrangian Γ g w u x

/-- Definitional equality for `dualObj1`. -/
theorem dualObj1_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m)) :
    dualObj1 Γ g w u = ⨅ x : EuclideanSpace ℝ (Fin n), lagrangian Γ g w u x := by rfl

/-- Optimality of `u ∈ ℝ^m_+` for the Lagrangian dual `(D₁(w))`. -/
def IsOptimalD1 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ u' : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ u' i) →
    dualObj1 Γ g w u' ≤ dualObj1 Γ g w u

/-- Definitional equality for `IsOptimalD1`. -/
theorem isOptimalD1_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m)) :
    IsOptimalD1 Γ g w u =
      ((∀ i, 0 ≤ u i) ∧ ∀ u' : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ u' i) →
        dualObj1 Γ g w u' ≤ dualObj1 Γ g w u) := by rfl

@[simp, grind =]
theorem isOptimalD1_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {w : EuclideanSpace ℝ (Fin (q + 1))} {u : EuclideanSpace ℝ (Fin m)} :
    IsOptimalD1 Γ g w u ↔
      (∀ i, 0 ≤ u i) ∧ ∀ u' : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ u' i) →
        dualObj1 Γ g w u' ≤ dualObj1 Γ g w u := by rfl

/-- Weak duality between `(P₁(w))` and `(D₁(w))`: for `u ≥ 0` and `x ∈ X`,
`dualObj1 Γ g w u ≤ w^T Γ(x)`. -/
theorem weakDuality_P1_D1 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (w : EuclideanSpace ℝ (Fin (q + 1))) {u : EuclideanSpace ℝ (Fin m)}
    (hu : ∀ i, 0 ≤ u i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cppFeasible g) :
    dualObj1 Γ g w u ≤ ((⟪w, Γ x⟫ : ℝ) : EReal) := by
  refine (iInf_le (lagrangian Γ g w u) x).trans ?_
  rw [lagrangian_def]
  have hsum : ∑ i : Fin m, (u i : EReal) * (g i x).toEReal ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hgi : (g i x).toEReal ≤ (0 : EReal) := by
      have hgx : g i x ≤ ((0 : ℝ) : WithTop ℝ) := hx i
      rw [← WithTop.toEReal_le_toEReal_iff, WithTop.toEReal_coe] at hgx
      exact hgx
    calc (u i : EReal) * (g i x).toEReal ≤ (u i : EReal) * 0 :=
          mul_le_mul_of_nonneg_left hgi (EReal.coe_nonneg.mpr (hu i))
      _ = 0 := mul_zero _
  simpa using add_le_add_right hsum ((⟪w, Γ x⟫ : ℝ) : EReal)

/-- Feasibility for the Pascoletti–Serafini / translative scalarization `(P₂(v))`. -/
def IsFeasibleP2 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) : Prop :=
  x ∈ cppFeasible g ∧ ∀ k, Γ x k - z - v k ≤ 0

/-- Definitional equality for `IsFeasibleP2`. -/
theorem isFeasibleP2_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    IsFeasibleP2 Γ g v x z = (x ∈ cppFeasible g ∧ ∀ k, Γ x k - z - v k ≤ 0) := by rfl

@[simp, grind =]
theorem isFeasibleP2_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {v : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)} {z : ℝ} :
    IsFeasibleP2 Γ g v x z ↔ x ∈ cppFeasible g ∧ ∀ k, Γ x k ≤ v k + z := by
  rw [isFeasibleP2_def]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  constructor <;> intro h <;> linarith

/-- Optimality of `(x, z)` for the translative scalarization `(P₂(v))`. -/
def IsOptimalP2 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) : Prop :=
  IsFeasibleP2 Γ g v x z ∧ ∀ x' z', IsFeasibleP2 Γ g v x' z' → z ≤ z'

/-- Definitional equality for `IsOptimalP2`. -/
theorem isOptimalP2_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    IsOptimalP2 Γ g v x z =
      (IsFeasibleP2 Γ g v x z ∧ ∀ x' z', IsFeasibleP2 Γ g v x' z' → z ≤ z') := by rfl

/-- Feasibility for the dual program `(D₂(v))`. -/
def IsFeasibleD2 {q m : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k : Fin (q + 1), w k = 1

/-- Definitional equality for `IsFeasibleD2`. -/
theorem isFeasibleD2_def {q m : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) :
    IsFeasibleD2 u w =
      ((∀ i, 0 ≤ u i) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k : Fin (q + 1), w k = 1) := by rfl

@[simp, grind =]
theorem isFeasibleD2_iff {q m : ℕ} {u : EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin (q + 1))} :
    IsFeasibleD2 u w ↔ (∀ i, 0 ≤ u i) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k : Fin (q + 1), w k = 1 := by
  rfl

/-- Objective function of `(D₂(v))`: `inf_x [w^T Γ(x) + u^T g(x)] - w^T v`. -/
noncomputable def dualObj2 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) : EReal :=
  dualObj1 Γ g w u - ((⟪w, v⟫ : ℝ) : EReal)

/-- Definitional equality for `dualObj2`. -/
theorem dualObj2_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) :
    dualObj2 Γ g v u w = dualObj1 Γ g w u - ((⟪w, v⟫ : ℝ) : EReal) := by rfl

/-- Optimality of `(u, w)` for the dual program `(D₂(v))`. -/
def IsOptimalD2 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) : Prop :=
  IsFeasibleD2 u w ∧ ∀ u' w', IsFeasibleD2 u' w' →
    dualObj2 Γ g v u' w' ≤ dualObj2 Γ g v u w

/-- Definitional equality for `IsOptimalD2`. -/
theorem isOptimalD2_def {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (v : EuclideanSpace ℝ (Fin (q + 1))) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (q + 1))) :
    IsOptimalD2 Γ g v u w =
      (IsFeasibleD2 u w ∧ ∀ u' w', IsFeasibleD2 u' w' →
        dualObj2 Γ g v u' w' ≤ dualObj2 Γ g v u w) := by rfl

@[simp, grind =]
theorem isOptimalD2_iff {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {v : EuclideanSpace ℝ (Fin (q + 1))} {u : EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin (q + 1))} :
    IsOptimalD2 Γ g v u w ↔
      IsFeasibleD2 u w ∧ ∀ u' w', IsFeasibleD2 u' w' →
        dualObj2 Γ g v u' w' ≤ dualObj2 Γ g v u w := by rfl

/-- Weak duality between `(P₂(v))` and `(D₂(v))`: `dualObj2 Γ g v u w ≤ z`. -/
theorem weakDuality_P2_D2 {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    {v : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)} {z : ℝ}
    (hP2 : IsFeasibleP2 Γ g v x z) {u : EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin (q + 1))} (hD2 : IsFeasibleD2 u w) :
    dualObj2 Γ g v u w ≤ (z : EReal) := by
  obtain ⟨hx, hΓ⟩ := isFeasibleP2_iff.mp hP2
  obtain ⟨hu, hw, hw_sum⟩ := isFeasibleD2_iff.mp hD2
  have hw_le : ⟪w, Γ x⟫ - ⟪w, v⟫ ≤ z := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin (q + 1),
        ⟪w k, Γ x k⟫ - ⟪w k, v k⟫ ≤ w k * z := fun k ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      have hk := mul_le_mul_of_nonneg_left (hΓ k) (hw k)
      linarith
    calc ∑ k : Fin (q + 1), (⟪w k, Γ x k⟫ - ⟪w k, v k⟫)
        ≤ ∑ k : Fin (q + 1), w k * z := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : Fin (q + 1), w k) * z := by rw [Finset.sum_mul]
      _ = z := by rw [hw_sum, one_mul]
  have h1 := weakDuality_P1_D1 Γ g w hu hx
  have h2 : dualObj2 Γ g v u w ≤ ((⟪w, Γ x⟫ - ⟪w, v⟫ : ℝ) : EReal) := by
    rw [dualObj2, EReal.coe_sub]
    exact EReal.sub_le_sub h1 le_rfl
  exact h2.trans (EReal.coe_le_coe_iff.mpr hw_le)

end Scalarizations

/-! ### Projection norm bound for Theorems `prop:primaldis` and `Huas:dual` -/

section PolytopeNormBound

/-- Any vector `t ∈ ℝ^q` (`q ≥ 1`) satisfying `-e^T t ≤ ε` and `t ≤ ε e` (`ε ≥ 0`) has
Euclidean norm at most `ε * √(q^2 + q - 1)`. -/
theorem norm_le_of_neg_sum_le_and_coord_le {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    {t : EuclideanSpace ℝ (Fin q)} (hsum : -∑ i : Fin q, t i ≤ ε)
    (hcoord : ∀ i : Fin q, t i ≤ ε) :
    ‖t‖ ≤ ε * √((q : ℝ) ^ 2 + q - 1) := by
  let s : Fin q → ℝ := fun i ↦ ε - t i
  have hs_nn : ∀ i : Fin q, 0 ≤ s i := fun i ↦ sub_nonneg.mpr (hcoord i)
  let S : ℝ := ∑ i : Fin q, s i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hs_nn i
  have hS_le : S ≤ ((q : ℝ) + 1) * ε := by
    have hS_eq : S = (q : ℝ) * ε - ∑ i : Fin q, t i := by
      simp [S, s, Finset.sum_sub_distrib]
    linarith
  have hsum_sq_le : ∑ i : Fin q, s i ^ 2 ≤ S ^ 2 := by
    calc ∑ i : Fin q, s i ^ 2
        = ∑ i : Fin q, s i * s i := by refine Finset.sum_congr rfl fun i _ ↦ sq (s i)
      _ ≤ ∑ i : Fin q, s i * S := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hs_nn i)
          exact Finset.single_le_sum (fun j _ ↦ hs_nn j) (Finset.mem_univ i)
      _ = S * S := by rw [← Finset.sum_mul]
      _ = S ^ 2 := (sq S).symm
  have hnorm_sq : ‖t‖ ^ 2 = (q : ℝ) * ε ^ 2 - 2 * ε * S + ∑ i : Fin q, s i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin q, ‖t i‖ ^ 2 = ε ^ 2 - 2 * ε * s i + s i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      dsimp [s]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hquad : S ^ 2 - 2 * ε * S - ((q : ℝ) ^ 2 - 1) * ε ^ 2 ≤ 0 := by
    have hfac : S ^ 2 - 2 * ε * S - ((q : ℝ) ^ 2 - 1) * ε ^ 2 =
        (S - ((q : ℝ) + 1) * ε) * (S + ((q : ℝ) - 1) * ε) := by ring
    rw [hfac]
    have h1 : S - ((q : ℝ) + 1) * ε ≤ 0 := sub_nonpos.mpr hS_le
    have h2 : 0 ≤ S + ((q : ℝ) - 1) * ε := by
      have : 0 ≤ ((q : ℝ) - 1) * ε := mul_nonneg (sub_nonneg.mpr hq_ge) hε
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hrad_nn : 0 ≤ (q : ℝ) ^ 2 + q - 1 := by nlinarith
  have hbound_sq : ‖t‖ ^ 2 ≤ (ε * √((q : ℝ) ^ 2 + q - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
    linarith
  have hrhs_nn : 0 ≤ ε * √((q : ℝ) ^ 2 + q - 1) := mul_nonneg hε (Real.sqrt_nonneg _)
  exact le_of_sq_le_sq hbound_sq hrhs_nn

end PolytopeNormBound

end Papers.arxiv_2103_06613
