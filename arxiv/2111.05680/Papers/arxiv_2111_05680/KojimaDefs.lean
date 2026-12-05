module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2111_05680.UpperDefs

/-!
# Kojima Mapping, Generalized Equation, Strong Regularity, and Property A

Formalizes the componentwise positive/negative part maps, primal-dual state space, Kojima
mapping, generalized equation map, feasibility cone
`\mathcal{K}`, normal cone `N_{\mathcal{K}}` and bridge to `VariationalAnalysis.frechetNormalCone`,
local `$C^2$` perturbations, Robinson strong regularity,
local bi-Lipschitz homeomorphisms, and **Property A** from Dai and Zhang
(2021, `arXiv:2111.05680v1`).

## Main declarations

- `posPart`, `negPart`, `PrimalDual`: componentwise projection maps and primal-dual space.
- `ConstrainedMinimax.kojimaMap`, `ConstrainedMinimax.genEqMap`: Kojima and generalized
  equation operators.
- `kktCone`, `stateInner`, `kktNormalCone`, `stateInnerDual`: KKT cone and normal cone bridge.
- `IsLocalC2Perturbation`, `ConstrainedMinimax.IsStronglyRegular`, `IsLocalLipschitzHomeoAt`,
  `ConstrainedMinimax.HasPropertyA`: stability and regularity notions.

## Source correspondence

- `main.tex` (`arXiv:2111.05680v1`): Section 3 and Section 4.
-/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2111_05680

/-! ### 1. Positive/Negative Parts and Primal-Dual State Space -/

/-- Componentwise positive part `w^+_i = \max(0, w_i)`. -/
def posPart {ι : Type*} (w : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (w i)

/-- Componentwise negative part `w^-_i = \min(0, w_i)`. -/
def negPart {ι : Type*} (w : ι → ℝ) : ι → ℝ := fun i ↦ min 0 (w i)

@[simp, grind =]
theorem posPart_apply {ι : Type*} (w : ι → ℝ) (i : ι) : posPart w i = max 0 (w i) := rfl

@[simp, grind =]
theorem negPart_apply {ι : Type*} (w : ι → ℝ) (i : ι) : negPart w i = min 0 (w i) := rfl

/-- Decomposition `w^+ + w^- = w`. -/
theorem posPart_add_negPart {ι : Type*} (w : ι → ℝ) : posPart w + negPart w = w := by
  ext i; simp [posPart_apply, negPart_apply]

/-- Nonnegativity of `posPart`. -/
theorem posPart_nonneg {ι : Type*} (w : ι → ℝ) (i : ι) : 0 ≤ posPart w i := le_max_left 0 (w i)

/-- Nonpositivity of `negPart`. -/
theorem negPart_nonpos {ι : Type*} (w : ι → ℝ) (i : ι) : negPart w i ≤ 0 := min_le_left 0 (w i)

/-- Complementarity of `posPart` and `negPart`. -/
theorem posPart_mul_negPart {ι : Type*} (w : ι → ℝ) (i : ι) : posPart w i * negPart w i = 0 := by
  rcases le_total 0 (w i) with h | h <;> simp [posPart, negPart, h]

/-- Primal-dual state space `(X \times (\iota_H \to \Re) \times (\iota_G \to \Re)) \times
(Y \times (\iota_h \to \Re) \times (\iota_g \to \Re))`. -/
abbrev PrimalDual (X Y ιH ιG ιh ιg : Type*) :=
  (X × (ιH → ℝ) × (ιG → ℝ)) × (Y × (ιh → ℝ) × (ιg → ℝ))

/-! ### 2. Kojima Map and Generalized Equation Map -/

namespace ConstrainedMinimax

section Maps
variable {X Y ιH ιG ιh ιg : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Kojima mapping `F(x, u, w, y, \mu, \xi)` for constrained minimax
optimization. -/
noncomputable def kojimaMap (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) : PrimalDual X Y ιH ιG ιh ιg :=
  let x := z.1.1; let u := z.1.2.1; let w := z.1.2.2
  let y := z.2.1; let μ := z.2.2.1; let ξ := z.2.2.2
  (((InnerProductSpace.toDual ℝ X).symm
      (fderiv ℝ (fun x' ↦ P.lagrangian x' y μ (posPart ξ)) x +
        (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) +
        (∑ i : ιG, posPart w i • fderiv ℝ (P.upperIneq i) x)),
    fun j ↦ P.upperEq j x,
    fun i ↦ P.upperIneq i x - negPart w i),
   ((InnerProductSpace.toDual ℝ Y).symm
      (fderiv ℝ (fun y' ↦ P.lagrangian x y' μ (posPart ξ)) y),
    fun i ↦ P.lowerEq i x y,
    fun j ↦ -P.lowerIneq j x y + negPart ξ j))

/-- Definitional unfolding of `ConstrainedMinimax.kojimaMap`. -/
theorem kojimaMap_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) :
    P.kojimaMap z =
      (((InnerProductSpace.toDual ℝ X).symm
          (fderiv ℝ (fun x' ↦ P.lagrangian x' z.2.1 z.2.2.1 (posPart z.2.2.2)) z.1.1 +
            (∑ j : ιH, z.1.2.1 j • fderiv ℝ (P.upperEq j) z.1.1) +
            (∑ i : ιG, posPart z.1.2.2 i • fderiv ℝ (P.upperIneq i) z.1.1)),
        fun j ↦ P.upperEq j z.1.1,
        fun i ↦ P.upperIneq i z.1.1 - negPart z.1.2.2 i),
       ((InnerProductSpace.toDual ℝ Y).symm
          (fderiv ℝ (fun y' ↦ P.lagrangian z.1.1 y' z.2.2.1 (posPart z.2.2.2)) z.2.1),
        fun i ↦ P.lowerEq i z.1.1 z.2.1,
        fun j ↦ -P.lowerIneq j z.1.1 z.2.1 + negPart z.2.2.2 j)) := rfl

/-- Generalized equation base map `\mathcal{H}(x, u, v, y, \mu, \lambda)`. -/
noncomputable def genEqMap (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) : PrimalDual X Y ιH ιG ιh ιg :=
  let x := z.1.1; let u := z.1.2.1; let v := z.1.2.2
  let y := z.2.1; let μ := z.2.2.1; let lam := z.2.2.2
  (((InnerProductSpace.toDual ℝ X).symm
      (fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x +
        (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x) +
        (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x)),
    fun j ↦ P.upperEq j x,
    fun i ↦ -P.upperIneq i x),
   ((InnerProductSpace.toDual ℝ Y).symm
      (fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y),
    fun i ↦ P.lowerEq i x y,
    fun j ↦ -P.lowerIneq j x y))

/-- Definitional unfolding of `ConstrainedMinimax.genEqMap`. -/
theorem genEqMap_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) :
    P.genEqMap z =
      (((InnerProductSpace.toDual ℝ X).symm
          (fderiv ℝ (fun x' ↦ P.lagrangian x' z.2.1 z.2.2.1 z.2.2.2) z.1.1 +
            (∑ j : ιH, z.1.2.1 j • fderiv ℝ (P.upperEq j) z.1.1) +
            (∑ i : ιG, z.1.2.2 i • fderiv ℝ (P.upperIneq i) z.1.1)),
        fun j ↦ P.upperEq j z.1.1,
        fun i ↦ -P.upperIneq i z.1.1),
       ((InnerProductSpace.toDual ℝ Y).symm
          (fderiv ℝ (fun y' ↦ P.lagrangian z.1.1 y' z.2.2.1 z.2.2.2) z.2.1),
        fun i ↦ P.lowerEq i z.1.1 z.2.1,
        fun j ↦ -P.lowerIneq j z.1.1 z.2.1)) := rfl

end Maps

end ConstrainedMinimax

/-! ### 3. KKT Cone and Normal Cone -/

/-- Feasibility cone `\mathcal{K} = X \times \Re^{n_1} \times \Re^{n_2}_+ \times
Y \times \Re^{m_1} \times \Re^{m_2}_+` for the KKT generalized equation. -/
def kktCone {X Y ιH ιG ιh ιg : Type*} : Set (PrimalDual X Y ιH ιG ιh ιg) :=
  {z | (∀ i : ιG, 0 ≤ z.1.2.2 i) ∧ (∀ j : ιg, 0 ≤ z.2.2.2 j)}

/-- Definitional unfolding of `kktCone`. -/
theorem kktCone_def {X Y ιH ιG ιh ιg : Type*} :
    (kktCone : Set (PrimalDual X Y ιH ιG ιh ιg)) =
      {z | (∀ i : ιG, 0 ≤ z.1.2.2 i) ∧ (∀ j : ιg, 0 ≤ z.2.2.2 j)} := rfl

@[simp, grind =]
theorem mem_kktCone_iff {X Y ιH ιG ιh ιg : Type*} {z : PrimalDual X Y ιH ιG ιh ιg} :
    z ∈ (kktCone : Set (PrimalDual X Y ιH ιG ιh ιg)) ↔
      (∀ i : ιG, 0 ≤ z.1.2.2 i) ∧ (∀ j : ιg, 0 ≤ z.2.2.2 j) := Iff.rfl

/-- `kktCone` is convex. -/
theorem convex_kktCone {X Y ιH ιG ιh ιg : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] :
    Convex ℝ (kktCone : Set (PrimalDual X Y ιH ιG ιh ιg)) := by
  intro a ha b hb s t hs ht _
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · exact add_nonneg (mul_nonneg hs (ha.1 i)) (mul_nonneg ht (hb.1 i))
  · exact add_nonneg (mul_nonneg hs (ha.2 j)) (mul_nonneg ht (hb.2 j))

/-- Canonical inner product on `PrimalDual X Y ιH ιG ιh ιg`. -/
def stateInner {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (a b : PrimalDual X Y ιH ιG ιh ιg) : ℝ :=
  ⟪a.1.1, b.1.1⟫_ℝ + (∑ j : ιH, a.1.2.1 j * b.1.2.1 j) + (∑ i : ιG, a.1.2.2 i * b.1.2.2 i) +
    ⟪a.2.1, b.2.1⟫_ℝ + (∑ i : ιh, a.2.2.1 i * b.2.2.1 i) + (∑ j : ιg, a.2.2.2 j * b.2.2.2 j)

/-- Definitional unfolding of `stateInner`. -/
theorem stateInner_def {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (a b : PrimalDual X Y ιH ιG ιh ιg) :
    stateInner a b =
      ⟪a.1.1, b.1.1⟫_ℝ + (∑ j : ιH, a.1.2.1 j * b.1.2.1 j) + (∑ i : ιG, a.1.2.2 i * b.1.2.2 i) +
        ⟪a.2.1, b.2.1⟫_ℝ + (∑ i : ιh, a.2.2.1 i * b.2.2.1 i) +
        (∑ j : ιg, a.2.2.2 j * b.2.2.2 j) := rfl

/-- Normal cone `N_{\mathcal{K}}(z)` inside `PrimalDual X Y ιH ιG ιh ιg` with respect to
`stateInner`. -/
def kktNormalCone {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (z : PrimalDual X Y ιH ιG ιh ιg) : Set (PrimalDual X Y ιH ιG ιh ιg) :=
  {ξ | z ∈ kktCone ∧ ∀ z' ∈ kktCone, stateInner ξ (z' - z) ≤ 0}

/-- Definitional unfolding of `kktNormalCone`. -/
theorem kktNormalCone_def {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (z : PrimalDual X Y ιH ιG ιh ιg) :
    kktNormalCone z = {ξ | z ∈ kktCone ∧ ∀ z' ∈ kktCone, stateInner ξ (z' - z) ≤ 0} := rfl

private lemma stateInner_sub {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (ξ a b : PrimalDual X Y ιH ιG ιh ιg) :
    stateInner ξ (a - b) =
      ⟪ξ.1.1, a.1.1 - b.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * (a.1.2.1 j - b.1.2.1 j)) +
        (∑ i : ιG, ξ.1.2.2 i * (a.1.2.2 i - b.1.2.2 i)) + ⟪ξ.2.1, a.2.1 - b.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * (a.2.2.1 i - b.2.2.1 i)) +
        (∑ j : ιg, ξ.2.2.2 j * (a.2.2.2 j - b.2.2.2 j)) := rfl

/-- Componentwise characterization of `kktNormalCone`. -/
@[simp, grind =]
theorem mem_kktNormalCone_iff {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    {z ξ : PrimalDual X Y ιH ιG ιh ιg} :
    ξ ∈ kktNormalCone z ↔
      z ∈ kktCone ∧
      ξ.1.1 = 0 ∧ ξ.1.2.1 = 0 ∧
      (∀ i : ιG, ξ.1.2.2 i ≤ 0 ∧ ξ.1.2.2 i * z.1.2.2 i = 0) ∧
      ξ.2.1 = 0 ∧ ξ.2.2.1 = 0 ∧
      (∀ j : ιg, ξ.2.2.2 j ≤ 0 ∧ ξ.2.2.2 j * z.2.2.2 j = 0) := by
  classical
  constructor
  · rintro ⟨hz, hle⟩
    have hx0 : ξ.1.1 = 0 := by
      by_contra hne
      have hbad := hle ((z.1.1 + ξ.1.1, z.1.2.1, z.1.2.2), (z.2.1, z.2.2.1, z.2.2.2)) hz
      rw [stateInner_sub] at hbad
      simp only [add_sub_cancel_left, sub_self, mul_zero, Finset.sum_const_zero, add_zero,
        inner_zero_right] at hbad
      linarith [real_inner_self_pos.2 hne]
    have hy0 : ξ.2.1 = 0 := by
      by_contra hne
      have hbad := hle ((z.1.1, z.1.2.1, z.1.2.2), (z.2.1 + ξ.2.1, z.2.2.1, z.2.2.2)) hz
      rw [stateInner_sub] at hbad
      simp only [add_sub_cancel_left, sub_self, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, inner_zero_right] at hbad
      linarith [real_inner_self_pos.2 hne]
    have hu0 : ξ.1.2.1 = 0 := by
      ext j
      have hbad := hle ((z.1.1, z.1.2.1 + fun k ↦ if k = j then ξ.1.2.1 j else 0, z.1.2.2),
        (z.2.1, z.2.2.1, z.2.2.2)) hz
      rw [stateInner_sub] at hbad
      simp only [Pi.add_apply, sub_self, inner_zero_right, zero_add, add_sub_cancel_left, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero] at hbad
      exact (sq_nonpos_iff (ξ.1.2.1 j)).1 (by simpa [sq] using hbad)
    have hmu0 : ξ.2.2.1 = 0 := by
      ext i
      have hbad := hle ((z.1.1, z.1.2.1, z.1.2.2),
        (z.2.1, z.2.2.1 + fun k ↦ if k = i then ξ.2.2.1 i else 0, z.2.2.2)) hz
      rw [stateInner_sub] at hbad
      simp only [Pi.add_apply, sub_self, inner_zero_right, zero_add, add_sub_cancel_left, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero] at hbad
      exact (sq_nonpos_iff (ξ.2.2.1 i)).1 (by simpa [sq] using hbad)
    refine ⟨hz, hx0, hu0, fun i ↦ ?_, hy0, hmu0, fun j ↦ ?_⟩
    · have hle_i : ξ.1.2.2 i ≤ 0 := by
        have hmem : ((z.1.1, z.1.2.1, z.1.2.2 + fun k ↦ if k = i then (1 : ℝ) else 0),
            (z.2.1, z.2.2.1, z.2.2.2)) ∈ (kktCone : Set _) :=
          ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk, hz.1 k]; linarith [hz.1 i], hz.2⟩
        have hbad := hle _ hmem
        rw [stateInner_sub] at hbad
        simpa [add_sub_cancel_left, sub_self, mul_ite] using hbad
      have hcomp_i : ξ.1.2.2 i * z.1.2.2 i = 0 := by
        have hmem : ((z.1.1, z.1.2.1, fun k ↦ if k = i then 0 else z.1.2.2 k),
            (z.2.1, z.2.2.1, z.2.2.2)) ∈ (kktCone : Set _) :=
          ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk, hz.1 k], hz.2⟩
        have hbad := hle _ hmem
        rw [stateInner_sub] at hbad
        have hsum0 : ∑ k : ιG, ξ.1.2.2 k * ((if k = i then 0 else z.1.2.2 k) - z.1.2.2 k) =
            -(ξ.1.2.2 i * z.1.2.2 i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp only [sub_self, inner_zero_right, zero_add, mul_zero, Finset.sum_const_zero,
          add_zero] at hbad
        rw [hsum0] at hbad
        exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hle_i (hz.1 i)) (by linarith)
      exact ⟨hle_i, hcomp_i⟩
    · have hle_j : ξ.2.2.2 j ≤ 0 := by
        have hmem : ((z.1.1, z.1.2.1, z.1.2.2),
            (z.2.1, z.2.2.1, z.2.2.2 + fun k ↦ if k = j then (1 : ℝ) else 0)) ∈
            (kktCone : Set _) :=
          ⟨hz.1, fun k ↦ by by_cases hk : k = j <;> simp [hk, hz.2 k]; linarith [hz.2 j]⟩
        have hbad := hle _ hmem
        rw [stateInner_sub] at hbad
        simpa [add_sub_cancel_left, sub_self, mul_ite] using hbad
      have hcomp_j : ξ.2.2.2 j * z.2.2.2 j = 0 := by
        have hmem : ((z.1.1, z.1.2.1, z.1.2.2),
            (z.2.1, z.2.2.1, fun k ↦ if k = j then 0 else z.2.2.2 k)) ∈ (kktCone : Set _) :=
          ⟨hz.1, fun k ↦ by by_cases hk : k = j <;> simp [hk, hz.2 k]⟩
        have hbad := hle _ hmem
        rw [stateInner_sub] at hbad
        have hsum0 : ∑ k : ιg, ξ.2.2.2 k * ((if k = j then 0 else z.2.2.2 k) - z.2.2.2 k) =
            -(ξ.2.2.2 j * z.2.2.2 j) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp only [sub_self, inner_zero_right, zero_add, mul_zero, Finset.sum_const_zero,
          add_zero] at hbad
        rw [hsum0] at hbad
        exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hle_j (hz.2 j)) (by linarith)
      exact ⟨hle_j, hcomp_j⟩
  · rintro ⟨hz, hx0, hu0, hv, hy0, hmu0, hlam⟩
    refine ⟨hz, fun z' hz' ↦ ?_⟩
    rw [stateInner_sub]
    simp only [hx0, hu0, hy0, hmu0, Pi.zero_apply, inner_zero_left, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) (Finset.sum_nonpos fun j _ ↦ ?_)
    · rw [mul_sub, (hv i).2, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hv i).1 (hz'.1 i)
    · rw [mul_sub, (hlam j).2, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hlam j).1 (hz'.2 j)

/-- Bridge connecting `kktNormalCone` to `VariationalAnalysis.frechetNormalCone` via the Riesz
continuous linear functional induced by `stateInner`. -/
noncomputable def stateInnerDual {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (ξ : PrimalDual X Y ιH ιG ιh ιg) : StrongDual ℝ (PrimalDual X Y ιH ιG ιh ιg) where
  toFun z := stateInner ξ z
  map_add' a b := by
    change ⟪ξ.1.1, a.1.1 + b.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * (a.1.2.1 j + b.1.2.1 j)) +
        (∑ i : ιG, ξ.1.2.2 i * (a.1.2.2 i + b.1.2.2 i)) + ⟪ξ.2.1, a.2.1 + b.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * (a.2.2.1 i + b.2.2.1 i)) +
        (∑ j : ιg, ξ.2.2.2 j * (a.2.2.2 j + b.2.2.2 j)) =
      ⟪ξ.1.1, a.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * a.1.2.1 j) +
        (∑ i : ιG, ξ.1.2.2 i * a.1.2.2 i) + ⟪ξ.2.1, a.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * a.2.2.1 i) + (∑ j : ιg, ξ.2.2.2 j * a.2.2.2 j) +
      (⟪ξ.1.1, b.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * b.1.2.1 j) +
        (∑ i : ιG, ξ.1.2.2 i * b.1.2.2 i) + ⟪ξ.2.1, b.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * b.2.2.1 i) + (∑ j : ιg, ξ.2.2.2 j * b.2.2.2 j))
    simp only [inner_add_right, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    change ⟪ξ.1.1, c • a.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * (c * a.1.2.1 j)) +
        (∑ i : ιG, ξ.1.2.2 i * (c * a.1.2.2 i)) + ⟪ξ.2.1, c • a.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * (c * a.2.2.1 i)) +
        (∑ j : ιg, ξ.2.2.2 j * (c * a.2.2.2 j)) =
      c * (⟪ξ.1.1, a.1.1⟫_ℝ + (∑ j : ιH, ξ.1.2.1 j * a.1.2.1 j) +
        (∑ i : ιG, ξ.1.2.2 i * a.1.2.2 i) + ⟪ξ.2.1, a.2.1⟫_ℝ +
        (∑ i : ιh, ξ.2.2.1 i * a.2.2.1 i) + (∑ j : ιg, ξ.2.2.2 j * a.2.2.2 j))
    simp only [inner_smul_right, mul_left_comm, ← Finset.mul_sum]
    ring
  cont := by
    unfold stateInner
    fun_prop

@[simp, grind =]
theorem stateInnerDual_apply {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (ξ z : PrimalDual X Y ιH ιG ιh ιg) :
    stateInnerDual ξ z = stateInner ξ z := rfl

/-- Characterization of `kktNormalCone` via `VariationalAnalysis.frechetNormalCone`. -/
theorem mem_kktNormalCone_iff_frechetNormalCone {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    {z ξ : PrimalDual X Y ιH ιG ιh ιg} :
    ξ ∈ kktNormalCone z ↔
      stateInnerDual ξ ∈ VariationalAnalysis.frechetNormalCone kktCone z := by
  by_cases hz : z ∈ (kktCone : Set (PrimalDual X Y ιH ιG ιh ιg))
  · rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex convex_kktCone hz]
    simp [kktNormalCone, hz]
  · constructor
    · intro h; exact absurd h.1 hz
    · intro h; exact absurd (VariationalAnalysis.mem_frechetNormalCone_iff.1 h).1 hz

/-! ### 4. Perturbations, Strong Regularity, Lipschitz Homeomorphisms, and Property A -/

/-- Local `$C^2$` perturbation of `P` at `(xStar, yStar)` around `\theta_0`. -/
def IsLocalC2Perturbation {X Y Θ ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (Ppert : Θ → ConstrainedMinimax X Y ιH ιG ιh ιg)
    (xStar : X) (yStar : Y) (theta0 : Θ)
    (O1 : Set X) (O2 : Set Y) (T : Set Θ) : Prop :=
  IsOpen O1 ∧ IsOpen O2 ∧ IsOpen T ∧ xStar ∈ O1 ∧ yStar ∈ O2 ∧ theta0 ∈ T ∧
    Ppert theta0 = P ∧
    ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).obj p.1 p.2.1) (O1 ×ˢ O2 ×ˢ T) ∧
    (∀ i : ιh, ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).lowerEq i p.1 p.2.1)
      (O1 ×ˢ O2 ×ˢ T)) ∧
    (∀ j : ιg, ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).lowerIneq j p.1 p.2.1)
      (O1 ×ˢ O2 ×ˢ T)) ∧
    (∀ j : ιH, ContDiffOn ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperEq j p.1) (O1 ×ˢ T)) ∧
    (∀ i : ιG, ContDiffOn ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperIneq i p.1) (O1 ×ˢ T))

/-- Definitional unfolding of `IsLocalC2Perturbation`. -/
theorem isLocalC2Perturbation_def {X Y Θ ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (Ppert : Θ → ConstrainedMinimax X Y ιH ιG ιh ιg)
    (xStar : X) (yStar : Y) (theta0 : Θ)
    (O1 : Set X) (O2 : Set Y) (T : Set Θ) :
    IsLocalC2Perturbation P Ppert xStar yStar theta0 O1 O2 T =
      (IsOpen O1 ∧ IsOpen O2 ∧ IsOpen T ∧ xStar ∈ O1 ∧ yStar ∈ O2 ∧ theta0 ∈ T ∧
        Ppert theta0 = P ∧
        ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).obj p.1 p.2.1) (O1 ×ˢ O2 ×ˢ T) ∧
        (∀ i : ιh, ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).lowerEq i p.1 p.2.1)
          (O1 ×ˢ O2 ×ˢ T)) ∧
        (∀ j : ιg, ContDiffOn ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).lowerIneq j p.1 p.2.1)
          (O1 ×ˢ O2 ×ˢ T)) ∧
        (∀ j : ιH, ContDiffOn ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperEq j p.1) (O1 ×ˢ T)) ∧
        (∀ i : ιG, ContDiffOn ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperIneq i p.1)
          (O1 ×ˢ T))) := rfl

/-- Strong regularity of `zStar` as a solution to
`0 \in \mathcal{H}(z) + N_{\mathcal{K}}(z)`. -/
def ConstrainedMinimax.IsStronglyRegular {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (zStar : PrimalDual X Y ιH ιG ιh ιg) : Prop :=
  (0 : PrimalDual X Y ιH ιG ιh ιg) ∈ P.genEqMap zStar +ᵥ kktNormalCone zStar ∧
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0, ∃ zHat :
      PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg,
      (∀ η ∈ Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) δ,
        zHat η ∈ Metric.closedBall zStar ε ∧
        η ∈ (P.genEqMap zStar + fderiv ℝ P.genEqMap zStar (zHat η - zStar)) +ᵥ
          kktNormalCone (zHat η) ∧
        ∀ z ∈ Metric.closedBall zStar ε,
          η ∈ (P.genEqMap zStar + fderiv ℝ P.genEqMap zStar (z - zStar)) +ᵥ
            kktNormalCone z → z = zHat η) ∧
      LipschitzOnWith L zHat (Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) δ)

/-- Definitional unfolding of `ConstrainedMinimax.IsStronglyRegular`. -/
theorem ConstrainedMinimax.isStronglyRegular_def {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (zStar : PrimalDual X Y ιH ιG ιh ιg) :
    P.IsStronglyRegular zStar =
      ((0 : PrimalDual X Y ιH ιG ιh ιg) ∈ P.genEqMap zStar +ᵥ kktNormalCone zStar ∧
        ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0, ∃ zHat :
          PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg,
          (∀ η ∈ Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) δ,
            zHat η ∈ Metric.closedBall zStar ε ∧
            η ∈ (P.genEqMap zStar + fderiv ℝ P.genEqMap zStar (zHat η - zStar)) +ᵥ
              kktNormalCone (zHat η) ∧
            ∀ z ∈ Metric.closedBall zStar ε,
              η ∈ (P.genEqMap zStar + fderiv ℝ P.genEqMap zStar (z - zStar)) +ᵥ
                kktNormalCone z → z = zHat η) ∧
          LipschitzOnWith L zHat (Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) δ)) := rfl

/-- Local bi-Lipschitz homeomorphism at `x₀` (existence of open balls on which `G` is a bijection
onto a neighborhood of `G x₀`, with both `G` and its local inverse Lipschitz). -/
def IsLocalLipschitzHomeoAt {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (G : E → F) (x₀ : E) : Prop :=
  ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ H : F → E, ∃ L L' : ℝ≥0,
    Metric.ball (G x₀) r' ⊆ G '' Metric.ball x₀ r ∧
    Set.InjOn G (Metric.ball x₀ r) ∧
    LipschitzOnWith L G (Metric.ball x₀ r) ∧
    (∀ y ∈ Metric.ball (G x₀) r', H y ∈ Metric.ball x₀ r ∧ G (H y) = y) ∧
    (∀ x ∈ Metric.ball x₀ r, G x ∈ Metric.ball (G x₀) r' → H (G x) = x) ∧
    LipschitzOnWith L' H (Metric.ball (G x₀) r')

/-- Definitional unfolding of `IsLocalLipschitzHomeoAt`. -/
theorem isLocalLipschitzHomeoAt_def {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (G : E → F) (x₀ : E) :
    IsLocalLipschitzHomeoAt G x₀ =
      (∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ H : F → E, ∃ L L' : ℝ≥0,
        Metric.ball (G x₀) r' ⊆ G '' Metric.ball x₀ r ∧
        Set.InjOn G (Metric.ball x₀ r) ∧
        LipschitzOnWith L G (Metric.ball x₀ r) ∧
        (∀ y ∈ Metric.ball (G x₀) r', H y ∈ Metric.ball x₀ r ∧ G (H y) = y) ∧
        (∀ x ∈ Metric.ball x₀ r, G x ∈ Metric.ball (G x₀) r' → H (G x) = x) ∧
        LipschitzOnWith L' H (Metric.ball (G x₀) r')) := rfl

/-- **Property A** at `(x, u, v, y, \mu, \lambda)`:
upper KKT, upper LICQ, lower JUC, and strict positivity of the reduced Schur Hessian on
nonzero vectors in `\mathrm{Aff}\, C(x)`. -/
def ConstrainedMinimax.HasPropertyA {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasLowerJUC x y μ lam ∧
    ∀ d ∈ (affineSpan ℝ (P.upperCriticalCone x y μ lam) : Set (EuclideanSpace ℝ (Fin n))),
      d ≠ 0 →
      0 < d.ofLp ⬝ᵥ
        (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp)

/-- Definitional unfolding of `ConstrainedMinimax.HasPropertyA`. -/
theorem ConstrainedMinimax.hasPropertyA_def {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (x : EuclideanSpace ℝ (Fin n)) (u : ιH → ℝ) (v : ιG → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasPropertyA x u v y μ lam =
      (P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasLowerJUC x y μ lam ∧
        ∀ d ∈ (affineSpan ℝ (P.upperCriticalCone x y μ lam) : Set (EuclideanSpace ℝ (Fin n))),
          d ≠ 0 → 0 < d.ofLp ⬝ᵥ
            (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp)) := rfl

@[simp, grind =]
theorem ConstrainedMinimax.hasPropertyA_iff {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {u : ιH → ℝ} {v : ιG → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasPropertyA x u v y μ lam ↔
      P.HasUpperKKT x u v y μ lam ∧ P.HasUpperLICQ x ∧ P.HasLowerJUC x y μ lam ∧
        ∀ d ∈ (affineSpan ℝ (P.upperCriticalCone x y μ lam) : Set (EuclideanSpace ℝ (Fin n))),
          d ≠ 0 → 0 < d.ofLp ⬝ᵥ
            (P.schurReducedHessian (P.lowerActiveFinset x y) x u v y μ lam *ᵥ d.ofLp) := Iff.rfl

end Papers.arxiv_2111_05680
