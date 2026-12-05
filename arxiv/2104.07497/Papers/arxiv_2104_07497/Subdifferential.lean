module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.Differentiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `gH`-Subgradients, `gH`-Subdifferentials, and Norm-Scaled Examples

This module formalizes the core definitions, absolute-value and polynomial examples, and
norm-scaled subdifferential results of Section 3 (lines 518--708) of Debnath, Ghosh, Mesiar, and
Chauhan (`arXiv:2104.07497v1`) under standard Lean axioms:

1. **Vector and operator `gH`-subdifferentials**: `IsGHSubgradientVec`, `ghSubdiffVec`,
   `convexCombo_mem_ghSubdiffVec`, `isClosed_ghSubdiffVec`, `IsGHSubgradientLin`, `ghSubdiffLin`,
   `isGHSubgradientLin_intervalDot`, and `intervalGrad_mem_ghSubdiffVec`.
2. **Absolute-value and polynomial examples**: `ghSubdiffVec_abs_smul_eq`,
   `ghSubdiffVec_abs_smul_univ`, concrete `[1, 3]` witnesses
   `exists_distinct_mem_ghSubdiffVec_abs_smul_one_three`, boundary sharpness counterexample
   `exists_convex_domain_ghSubdiffVec_abs_smul_ne`, Zhang's subgradient `IsZhangSubgradientVec`,
   and the polynomial separation witness `polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec`.
3. **Subdifferential of `F(x) = ‖x‖ • C` at `0`**: forward operator-norm bound
   `ghSubdiffLin_norm_smul_subset`, singleton equality `ghSubdiffLin_norm_smul_pure_eq`,
   non-singleton counterexample `exists_ghOpNorm_le_not_mem_ghSubdiffLin`, and general
   characterization `ghSubdiffLin_norm_smul_eq`.

## Main declarations

* `Papers.arxiv_2104_07497.IsGHSubgradientVec`, `Papers.arxiv_2104_07497.ghSubdiffVec`,
  `Papers.arxiv_2104_07497.IsGHSubgradientLin`, `Papers.arxiv_2104_07497.ghSubdiffLin`,
  `Papers.arxiv_2104_07497.intervalGrad_mem_ghSubdiffVec`.
* `Papers.arxiv_2104_07497.ghSubdiffVec_abs_smul_eq`,
  `Papers.arxiv_2104_07497.ghSubdiffVec_abs_smul_univ`,
  `Papers.arxiv_2104_07497.exists_convex_domain_ghSubdiffVec_abs_smul_ne`,
  `Papers.arxiv_2104_07497.IsZhangSubgradientVec`,
  `Papers.arxiv_2104_07497.polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec`.
* `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_eq`,
  `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_subset`,
  `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_pure_eq`,
  `Papers.arxiv_2104_07497.exists_ghOpNorm_le_not_mem_ghSubdiffLin`.

## Source correspondence

* Section 3, lines 518--708: `IsGHSubgradientVec`, `ghSubdiffVec`, `IsGHSubgradientLin`,
  `ghSubdiffLin` (``, ``), `intervalGrad_mem_ghSubdiffVec`
  (``), `ghSubdiffVec_abs_smul_eq` (``), `IsZhangSubgradientVec` and
  `polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec` (``), and
  `ghSubdiffLin_norm_smul_subset` / `ghSubdiffLin_norm_smul_pure_eq` (``).

## Formalization Notes

* In Example 3.1 (``), when `0` lies on the boundary of a one-sided convex domain `X`
  such as `[0, 1]`, `ghSubdiffVec (fun x ↦ |x 0| • A) X 0` is strictly larger than
  `{G | (-1) • A ≼ G 0 ∧ G 0 ≼ A}` (`exists_convex_domain_ghSubdiffVec_abs_smul_ne`); exact
  equality holds whenever `X` contains points on both sides of `0` (`ghSubdiffVec_abs_smul_eq`).
* In Theorem 3.1 (``), the proof establishes the forward inclusion
  `ghOpNorm L ≤ ‖C‖` (`ghSubdiffLin_norm_smul_subset`); for non-singleton `C ∈ I(ℝ_+)`, the reverse
  inclusion fails (`exists_ghOpNorm_le_not_mem_ghSubdiffLin`), whereas equality holds for singleton
  `C = pure c` (`ghSubdiffLin_norm_smul_pure_eq`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### Definitions of `gH`-Subgradient and `gH`-Subdifferential -/

/-- Vector `gH`-subgradient of `F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ` on `X` at `x₀`:
`x₀ ∈ X` and `intervalDot (x - x₀) G ≼ F x ⊖_{gH} F x₀` for all `x ∈ X`. -/
def IsGHSubgradientVec {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) : Prop :=
  x₀ ∈ X ∧ ∀ x ∈ X, compLe (intervalDot (x - x₀) G) (markovSub (F x) (F x₀))

theorem isGHSubgradientVec_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    IsGHSubgradientVec F X x₀ G ↔
      x₀ ∈ X ∧ ∀ x ∈ X, compLe (intervalDot (x - x₀) G) (markovSub (F x) (F x₀)) := Iff.rfl

/-- Vector `gH`-subdifferential `∂F(x₀) ⊆ I(ℝ)^n` of `F` relative to `X` at `x₀`. -/
def ghSubdiffVec {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (Fin n → NonemptyInterval ℝ) :=
  {G | IsGHSubgradientVec F X x₀ G}

theorem ghSubdiffVec_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ghSubdiffVec F X x₀ = {G | IsGHSubgradientVec F X x₀ G} := rfl

@[simp, grind =]
theorem mem_ghSubdiffVec_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔ IsGHSubgradientVec F X x₀ G := Iff.rfl

/-- Outside the domain `X`, the vector `gH`-subdifferential `ghSubdiffVec F X x₀` is empty. -/
theorem ghSubdiffVec_eq_empty_of_not_mem {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ X) :
    ghSubdiffVec F X x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hG ↦ hx₀ hG.1

/-- Antitonicity of `ghSubdiffVec` in the domain `X` at any common point `x₀ ∈ X₁`. -/
theorem ghSubdiffVec_anti {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hsub : X₁ ⊆ X₂) (hx₀ : x₀ ∈ X₁) :
    ghSubdiffVec F X₂ x₀ ⊆ ghSubdiffVec F X₁ x₀ :=
  fun _ hG ↦ ⟨hx₀, fun x hx ↦ hG.2 x (hsub hx)⟩

/-- Closure of `ghSubdiffVec F X x₀` under nonnegative convex combinations `a • G₁ + b • G₂` with
`a + b = 1`. -/
theorem convexCombo_mem_ghSubdiffVec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G₁ G₂ : Fin n → NonemptyInterval ℝ}
    (hG₁ : G₁ ∈ ghSubdiffVec F X x₀) (hG₂ : G₂ ∈ ghSubdiffVec F X x₀)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • G₁ + b • G₂ ∈ ghSubdiffVec F X x₀ := by
  refine ⟨hG₁.1, fun x hx ↦ ?_⟩
  rw [intervalDot_add_right, intervalDot_smul_right, intervalDot_smul_right]
  have hsum := compLe_add (compLe_smul_of_nonneg ha (hG₁.2 x hx))
    (compLe_smul_of_nonneg hb (hG₂.2 x hx))
  rwa [← add_smul_of_mul_nonneg (mul_nonneg ha hb), hab, one_smul] at hsum

private lemma continuous_intervalDot_right {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun G : Fin n → NonemptyInterval ℝ ↦ intervalDot d G) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun G : Fin n → NonemptyInterval ℝ ↦ ∑ i ∈ s, d i • G i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const :
        Continuous fun _ : Fin n → NonemptyInterval ℝ ↦ (0 : NonemptyInterval ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact NonemptyInterval.continuous_add.comp
        ((NonemptyInterval.continuous_smul.comp
          (continuous_const.prodMk (continuous_apply i))).prodMk ih)
  exact hsum Finset.univ

/-- Closedness of `ghSubdiffVec F X x₀` in `Fin n → NonemptyInterval ℝ`. -/
theorem isClosed_ghSubdiffVec {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (ghSubdiffVec F X x₀) := by
  by_cases hx₀ : x₀ ∈ X
  · have heq : ghSubdiffVec F X x₀ =
        ⋂ x ∈ X, {G : Fin n → NonemptyInterval ℝ |
          compLe (intervalDot (x - x₀) G) (markovSub (F x) (F x₀))} := by
      ext G
      simp only [mem_ghSubdiffVec_iff, isGHSubgradientVec_def, hx₀, true_and, mem_iInter,
        mem_ofPred_eq]
    rw [heq]
    refine isClosed_biInter fun x _ ↦ ?_
    have hset : {G : Fin n → NonemptyInterval ℝ |
        compLe (intervalDot (x - x₀) G) (markovSub (F x) (F x₀))} =
        {G | (intervalDot (x - x₀) G).fst ≤ (markovSub (F x) (F x₀)).fst} ∩
          {G | (intervalDot (x - x₀) G).snd ≤ (markovSub (F x) (F x₀)).snd} := by
      ext G; simp [compLe_def]
    rw [hset]
    exact (isClosed_le (NonemptyInterval.continuous_fst.comp (continuous_intervalDot_right _))
        continuous_const).inter
      (isClosed_le (NonemptyInterval.continuous_snd.comp (continuous_intervalDot_right _))
        continuous_const)
  · rw [ghSubdiffVec_eq_empty_of_not_mem F hx₀]; exact isClosed_empty

/-- Continuous linear interval-valued `gH`-subgradient of `F : E → NonemptyInterval ℝ` on `X` at
`x₀`: `L` is a `gH`-continuous linear IVF, `x₀ ∈ X`, and `L (x - x₀) ≼ F x ⊖_{gH} F x₀` for all
`x ∈ X`. -/
def IsGHSubgradientLin {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) (X : Set E) (x₀ : E) (L : E → NonemptyInterval ℝ) : Prop :=
  IsGHContinuousLinearIVF L ∧ x₀ ∈ X ∧ ∀ x ∈ X, compLe (L (x - x₀)) (markovSub (F x) (F x₀))

theorem isGHSubgradientLin_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) (X : Set E) (x₀ : E) (L : E → NonemptyInterval ℝ) :
    IsGHSubgradientLin F X x₀ L ↔
      IsGHContinuousLinearIVF L ∧ x₀ ∈ X ∧
        ∀ x ∈ X, compLe (L (x - x₀)) (markovSub (F x) (F x₀)) := Iff.rfl

/-- Operator `gH`-subdifferential of `F : E → NonemptyInterval ℝ` on `X` at `x₀`, consisting of all
`gH`-continuous linear interval-valued functions satisfying the subgradient dominance inequality. -/
def ghSubdiffLin {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) (X : Set E) (x₀ : E) : Set (E → NonemptyInterval ℝ) :=
  {L | IsGHSubgradientLin F X x₀ L}

theorem ghSubdiffLin_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) (X : Set E) (x₀ : E) :
    ghSubdiffLin F X x₀ = {L | IsGHSubgradientLin F X x₀ L} := rfl

@[simp, grind =]
theorem mem_ghSubdiffLin_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {X : Set E} {x₀ : E} {L : E → NonemptyInterval ℝ} :
    L ∈ ghSubdiffLin F X x₀ ↔ IsGHSubgradientLin F X x₀ L := Iff.rfl

/-- Outside `X`, the operator `gH`-subdifferential `ghSubdiffLin F X x₀` is empty. -/
theorem ghSubdiffLin_eq_empty_of_not_mem {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) {X : Set E} {x₀ : E} (hx₀ : x₀ ∉ X) :
    ghSubdiffLin F X x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hL ↦ hx₀ hL.2.1

/-- Every vector `gH`-subgradient `G` induces a `gH`-continuous linear operator subgradient
`v ↦ intervalDot v G`. -/
theorem isGHSubgradientLin_intervalDot {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} (hG : IsGHSubgradientVec F X x₀ G) :
    IsGHSubgradientLin F X x₀ (fun v ↦ intervalDot v G) :=
  ⟨isGHContinuousLinearIVF_intervalDot G, hG.1, hG.2⟩

/-- Equivalence between `G ∈ ghSubdiffVec F X x₀` and
`(fun v ↦ intervalDot v G) ∈ ghSubdiffLin F X x₀`. -/
theorem intervalDot_mem_ghSubdiffLin_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} :
    (fun v ↦ intervalDot v G) ∈ ghSubdiffLin F X x₀ ↔ G ∈ ghSubdiffVec F X x₀ :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, isGHSubgradientLin_intervalDot⟩

/-- If `F` is convex on `X`, `x₀ ∈ X`, and `F` is `gH`-differentiable at `x₀`, then
`intervalGrad F x₀` is a vector `gH`-subgradient of `F` on `X` at `x₀`. -/
theorem intervalGrad_mem_ghSubdiffVec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ X) (hd : IsGHDiffAt F x₀) :
    intervalGrad F x₀ ∈ ghSubdiffVec F X x₀ :=
  ⟨hx₀, fun _ hx ↦ compLe_intervalDot_intervalGrad_markovSub hF hx₀ hx hd⟩

/-- Predicate form of `intervalGrad_mem_ghSubdiffVec`. -/
theorem isGHSubgradientVec_intervalGrad {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ X) (hd : IsGHDiffAt F x₀) :
    IsGHSubgradientVec F X x₀ (intervalGrad F x₀) :=
  intervalGrad_mem_ghSubdiffVec hF hx₀ hd

/-- Corollary of `intervalGrad_mem_ghSubdiffVec` under `IsGHDiffAtAdd`. -/
theorem intervalGrad_mem_ghSubdiffVec_of_isGHDiffAtAdd {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ X) (hd : IsGHDiffAtAdd F x₀) :
    intervalGrad F x₀ ∈ ghSubdiffVec F X x₀ :=
  intervalGrad_mem_ghSubdiffVec hF hx₀ hd.isGHDiffAt

/-! ### Absolute-Value Subdifferential Example and Comparison with Zhang Subgradients -/

/-- For `0 ≼ A` and convex `X ⊆ EuclideanSpace ℝ (Fin 1)`, the absolute-value interval function
`x ↦ |x 0| • A` is convex on `X`. -/
theorem isConvexIVF_abs_smul {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X)
    {A : NonemptyInterval ℝ} (hA : compLe 0 A) :
    IsConvexIVF X (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| • A) := by
  rcases (compLe_def 0 A).mp hA with ⟨hA1, hA2⟩
  change 0 ≤ A.fst at hA1
  change 0 ≤ A.snd at hA2
  have habs : ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) := by
    refine ⟨hX, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine isConvexIVF_iff_endpoints.mpr ⟨?_, ?_⟩
  · refine (habs.smul hA1).congr fun x _ ↦ ?_
    rw [smul_of_nonneg (abs_nonneg (x 0))]; exact mul_comm _ _
  · refine (habs.smul hA2).congr fun x _ ↦ ?_
    rw [smul_of_nonneg (abs_nonneg (x 0))]; exact mul_comm _ _

/-- On any domain `X ⊆ EuclideanSpace ℝ (Fin 1)` containing `0`, a point with negative coordinate,
and a point with positive coordinate, the `gH`-subdifferential of `x ↦ |x 0| • A` at `0` equals
`{G | (-1) • A ≼ G 0 ∧ G 0 ≼ A}`. -/
theorem ghSubdiffVec_abs_smul_eq (A : NonemptyInterval ℝ)
    {X : Set (EuclideanSpace ℝ (Fin 1))} (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X)
    (hneg : ∃ x ∈ X, x 0 < 0) (hpos : ∃ x ∈ X, 0 < x 0) :
    ghSubdiffVec (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| • A) X 0 =
      {G | compLe ((-1 : ℝ) • A) (G 0) ∧ compLe (G 0) A} := by
  ext G
  simp only [mem_ghSubdiffVec_iff, isGHSubgradientVec_def, mem_ofPred_eq]
  have hdot : ∀ x : EuclideanSpace ℝ (Fin 1), intervalDot (x - 0) G = x 0 • G 0 := fun x ↦ by
    rw [sub_zero, intervalDot_def, Fin.sum_univ_one]
  have hrhs : ∀ x : EuclideanSpace ℝ (Fin 1),
      markovSub (|x 0| • A) (|(0 : EuclideanSpace ℝ (Fin 1)) 0| • A) = |x 0| • A := fun x ↦ by
    simp
  constructor
  · rintro ⟨_, hG⟩
    rcases hneg with ⟨xn, hxnX, hxn⟩
    rcases hpos with ⟨xp, hxpX, hxp⟩
    have hn := hG xn hxnX
    rw [hdot, hrhs, abs_of_neg hxn] at hn
    have hn' := compLe_smul_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hxn).le) hn
    rw [← mul_smul_real, ← mul_smul_real, inv_mul_cancel₀ (neg_ne_zero.mpr hxn.ne), one_smul,
      show (-xn 0)⁻¹ * xn 0 = (-1 : ℝ) by field_simp [hxn.ne]] at hn'
    have hn'' : compLe ((-1 : ℝ) • A) (G 0) := by
      simpa [← mul_smul_real] using compLe_smul_of_nonpos (c := -1) (by norm_num) hn'
    have hp := hG xp hxpX
    rw [hdot, hrhs, abs_of_pos hxp] at hp
    have hp' := compLe_smul_of_nonneg (inv_nonneg.mpr hxp.le) hp
    rw [← mul_smul_real, ← mul_smul_real, inv_mul_cancel₀ hxp.ne', one_smul, one_smul] at hp'
    exact ⟨hn'', hp'⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨h0, fun x _ ↦ ?_⟩
    rw [hdot, hrhs]
    rcases le_total 0 (x 0) with hx | hx
    · rw [abs_of_nonneg hx]; exact compLe_smul_of_nonneg hx hhi
    · rw [abs_of_nonpos hx]
      simpa [← mul_smul_real] using compLe_smul_of_nonpos hx hlo

/-- Global specialization of `ghSubdiffVec_abs_smul_eq` on `Set.univ`:
`ghSubdiffVec (fun x ↦ |x 0| • A) univ 0 = {G | (-1) • A ≼ G 0 ∧ G 0 ≼ A}`. -/
theorem ghSubdiffVec_abs_smul_univ (A : NonemptyInterval ℝ) :
    ghSubdiffVec (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| • A) univ 0 =
      {G | compLe ((-1 : ℝ) • A) (G 0) ∧ compLe (G 0) A} :=
  ghSubdiffVec_abs_smul_eq A (mem_univ 0)
    ⟨EuclideanSpace.single 0 (-1), mem_univ _, by simp⟩
    ⟨EuclideanSpace.single 0 1, mem_univ _, by simp⟩

/-- When `0 ≼ A`, `0` belongs to `ghSubdiffVec (fun x ↦ |x 0| • A) univ 0`, so the subdifferential
is nonempty. -/
theorem zero_mem_ghSubdiffVec_abs_smul_univ {A : NonemptyInterval ℝ} (hA : compLe 0 A) :
    (0 : Fin 1 → NonemptyInterval ℝ) ∈
      ghSubdiffVec (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| • A) univ 0 := by
  rw [ghSubdiffVec_abs_smul_univ]
  exact ⟨by simpa using compLe_smul_of_nonpos (c := -1) (by norm_num) hA, hA⟩

/-- Concrete instantiation for `A = [1, 3]` and `F(x) = |x 0| • [1, 3]`: `F` is convex on `univ`,
and `G₁ = [-2, 1]` and `G₂ = [0, 2]` are two distinct `gH`-subgradients of `F` at `0`. -/
theorem exists_distinct_mem_ghSubdiffVec_abs_smul_one_three :
    let A : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ |x 0| • A
    let G₁ : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-2, 1), by norm_num⟩
    let G₂ : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 2), by norm_num⟩
    IsConvexIVF univ F ∧ G₁ ≠ G₂ ∧ G₁ ∈ ghSubdiffVec F univ 0 ∧ G₂ ∈ ghSubdiffVec F univ 0 := by
  dsimp only
  have hA : compLe 0 (⟨(1, 3), by norm_num⟩ : NonemptyInterval ℝ) := by
    rw [compLe_def]; exact ⟨by norm_num, by norm_num⟩
  refine ⟨isConvexIVF_abs_smul convex_univ hA, fun heq ↦ ?_, ?_, ?_⟩
  · have h0 := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) (congrFun heq 0)
    norm_num at h0
  · rw [ghSubdiffVec_abs_smul_univ, mem_ofPred_eq,
      smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), compLe_def, compLe_def]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [ghSubdiffVec_abs_smul_univ, mem_ofPred_eq,
      smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), compLe_def, compLe_def]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Boundary sharpness witness for `ghSubdiffVec_abs_smul_eq`: on `X = {x | x 0 ∈ [0, 1]}` with
`A = [1, 3]`, `fun _ ↦ pure (-4)` lies in `ghSubdiffVec (fun x ↦ |x 0| • A) X 0`, so
`ghSubdiffVec (fun x ↦ |x 0| • A) X 0 ≠ {G | (-1) • A ≼ G 0 ∧ G 0 ≼ A}`. -/
theorem exists_convex_domain_ghSubdiffVec_abs_smul_ne :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let A : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
    X.Nonempty ∧ Convex ℝ X ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧ compLe 0 A ∧
      ghSubdiffVec (fun x ↦ |x 0| • A) X 0 ≠
        {G | compLe ((-1 : ℝ) • A) (G 0) ∧ compLe (G 0) A} := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let A : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
  have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hX_conv : Convex ℝ X :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  refine ⟨⟨0, h0X⟩, hX_conv, h0X, (compLe_def 0 A).mpr ⟨by norm_num [A], by norm_num [A]⟩,
    fun heq ↦ ?_⟩
  let G₀ : Fin 1 → NonemptyInterval ℝ := fun _ ↦ pure (-4)
  have hmem : G₀ ∈ ghSubdiffVec (fun x ↦ |x 0| • A) X 0 := ⟨h0X, fun x hx ↦ by
    have hx0 : 0 ≤ x 0 := hx.1
    rw [sub_zero, intervalDot_def, Fin.sum_univ_one,
      show markovSub (|x 0| • A) (|(0 : EuclideanSpace ℝ (Fin 1)) 0| • A) = x 0 • A by
        simp [abs_of_nonneg hx0]]
    dsimp only [G₀]; rw [smul_pure, smul_of_nonneg hx0, compLe_def]
    exact ⟨by change x 0 * -4 ≤ x 0 * 1; linarith, by change x 0 * -4 ≤ x 0 * 3; linarith⟩⟩
  change ghSubdiffVec (fun x ↦ |x 0| • A) X 0 =
    {G | compLe ((-1 : ℝ) • A) (G 0) ∧ compLe (G 0) A} at heq
  rw [heq, mem_ofPred_eq, smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), compLe_def] at hmem
  have h1 : (-1 : ℝ) * A.snd ≤ (G₀ 0).fst := hmem.1.1
  norm_num [A, G₀] at h1

/-- Zhang's Minkowski-addition subgradient condition:
`x₀ ∈ X` and `intervalDot (x - x₀) G + F x₀ ≼ F x` for all `x ∈ X`. -/
def IsZhangSubgradientVec {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) : Prop :=
  x₀ ∈ X ∧ ∀ x ∈ X, compLe (intervalDot (x - x₀) G + F x₀) (F x)

theorem isZhangSubgradientVec_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    IsZhangSubgradientVec F X x₀ G ↔
      x₀ ∈ X ∧ ∀ x ∈ X, compLe (intervalDot (x - x₀) G + F x₀) (F x) := Iff.rfl

/-- Every Zhang subgradient is a `gH`-subgradient: `A + B ≼ C` always implies
`A ≼ C ⊖_{gH} B`. -/
theorem IsZhangSubgradientVec.isGHSubgradientVec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} (h : IsZhangSubgradientVec F X x₀ G) :
    IsGHSubgradientVec F X x₀ G := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases (compLe_def _ _).mp (h.2 x hx) with ⟨h1, h2⟩
  change (intervalDot (x - x₀) G).fst + (F x₀).fst ≤ (F x).fst at h1
  change (intervalDot (x - x₀) G).snd + (F x₀).snd ≤ (F x).snd at h2
  have h12 := (intervalDot (x - x₀) G).fst_le_snd
  rw [compLe_def, fst_markovSub, snd_markovSub]
  exact ⟨le_min (by linarith) (by linarith), le_max_of_le_right (by linarith)⟩

private lemma pow4_add_one_le_sq_add_40 {t : ℝ} (ht : |t| ≤ 5 / 2) :
    t ^ 4 + 1 ≤ t ^ 2 + 40 := by
  have hu0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hu : t ^ 2 ≤ 25 / 4 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rwa [sq_abs, show ((5 : ℝ) / 2) ^ 2 = 25 / 4 by norm_num] at hsq
  nlinarith

/-- Polynomial separation witness between `IsGHSubgradientVec` and `IsZhangSubgradientVec`:
for `F(x) = [x 0 ^ 4 + 1, x 0 ^ 2 + 40]` on `X = {x | x 0 ∈ [0, 5 / 2]}` at `x₀ = single 0 1`,
`F` is convex on `X` and `gH`-differentiable at `x₀` with `intervalGrad F x₀ = [2, 4]`, which
belongs to `ghSubdiffVec F X x₀` yet fails `IsZhangSubgradientVec` at `x = single 0 2`. -/
theorem polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) (5 / 2)}
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
      fun x ↦ unordered (x 0 ^ 4 + 1) (x 0 ^ 2 + 40)
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(2, 4), by norm_num⟩
    (∀ x ∈ X, (F x).fst = x 0 ^ 4 + 1 ∧ (F x).snd = x 0 ^ 2 + 40) ∧
      IsConvexIVF X F ∧
      IsGHDiffAt F x₀ ∧
      intervalGrad F x₀ = G ∧
      G ∈ ghSubdiffVec F X x₀ ∧
      ¬ IsZhangSubgradientVec F X x₀ G := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) (5 / 2)}
  let f : ℝ → NonemptyInterval ℝ := fun t ↦ unordered (t ^ 4 + 1) (t ^ 2 + 40)
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ f (x 0)
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(2, 4), by norm_num⟩
  have hX_conv : Convex ℝ X :=
    (convex_Icc (0 : ℝ) (5 / 2)).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hend_on : ∀ x ∈ X, (F x).fst = x 0 ^ 4 + 1 ∧ (F x).snd = x 0 ^ 2 + 40 := by
    intro x hx
    have habs : |x 0| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hle := pow4_add_one_le_sq_add_40 habs
    exact ⟨by simp [F, f, unordered_of_le hle], by simp [F, f, unordered_of_le hle]⟩
  have hconv : IsConvexIVF X F := by
    refine isConvexIVF_iff_endpoints.mpr ⟨⟨hX_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      ⟨hX_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
    · have hcomb : a • x + b • y ∈ X := hX_conv hx hy ha hb hab
      dsimp only
      rw [(hend_on _ hcomb).1, (hend_on x hx).1, (hend_on y hy).1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
        have hd : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
            a * b * (x 0 - y 0) ^ 2 := by
          rw [← one_mul (a * (x 0) ^ 2 + b * (y 0) ^ 2), ← hab]; ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
      have hsq2 : (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 ≤
          a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2 := by
        have hd : a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2 -
            (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 =
            a * b * ((x 0) ^ 2 - (y 0) ^ 2) ^ 2 := by
          rw [← one_mul (a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2), ← hab]; ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0) ^ 2 - (y 0) ^ 2))]
      have hpow4 : ((a * x 0 + b * y 0) ^ 2) ^ 2 ≤ (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have hlin : (a * x 0 + b * y 0) ^ 4 ≤ a * (x 0) ^ 4 + b * (y 0) ^ 4 := by
        calc (a * x 0 + b * y 0) ^ 4 = ((a * x 0 + b * y 0) ^ 2) ^ 2 := by ring
          _ ≤ a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2 := hpow4.trans hsq2
          _ = a * (x 0) ^ 4 + b * (y 0) ^ 4 := by ring
      linarith
    · have hcomb : a • x + b • y ∈ X := hX_conv hx hy ha hb hab
      dsimp only
      rw [(hend_on _ hcomb).2, (hend_on x hx).2, (hend_on y hy).2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hd : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        rw [← one_mul (a * (x 0) ^ 2 + b * (y 0) ^ 2), ← hab]; ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
  have hf_deriv : HasMarkovDerivAt f ⟨(2, 4), by norm_num⟩ 1 := by
    have hev1 : (fun t : ℝ ↦ (f t).fst) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t ^ 4 + 1 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with t ht
      have habs : |t| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [f, unordered_of_le (pow4_add_one_le_sq_add_40 habs)]
    have hev2 : (fun t : ℝ ↦ (f t).snd) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t ^ 2 + 40 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with t ht
      have habs : |t| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [f, unordered_of_le (pow4_add_one_le_sq_add_40 habs)]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (f t).fst) 4 1 :=
      (((hasDerivAt_id (1 : ℝ)).pow 4).add_const 1).congr_deriv (by norm_num)
        |>.congr_of_eventuallyEq hev1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (f t).snd) 2 1 :=
      (((hasDerivAt_id (1 : ℝ)).pow 2).add_const 40).congr_deriv (by norm_num)
        |>.congr_of_eventuallyEq hev2
    have h42 : unordered (4 : ℝ) 2 = ⟨(2, 4), by norm_num⟩ := unordered_of_ge (by norm_num)
    exact h42 ▸ HasMarkovDerivAt.of_endpoints hd1 hd2
  have hx₀0 : x₀ 0 = 1 := by simp [x₀]
  have hgh : HasGHDiffAt F G x₀ :=
    hasGHDiffAt_fin_one_iff_hasMarkovDerivAt.mpr (hx₀0 ▸ hf_deriv)
  have hisgh : IsGHDiffAt F x₀ := ⟨G, hgh⟩
  have hgrad : intervalGrad F x₀ = G := hgh.intervalGrad_eq
  have hx₀X : x₀ ∈ X := by simp only [X, mem_ofPred_eq, mem_Icc, hx₀0]; norm_num
  have hmem : G ∈ ghSubdiffVec F X x₀ := hgrad ▸ intervalGrad_mem_ghSubdiffVec hconv hx₀X hisgh
  refine ⟨hend_on, hconv, hisgh, hgrad, hmem, fun hzhang ↦ ?_⟩
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hx₂0 : x₂ 0 = 2 := by simp [x₂]
  have hx₂X : x₂ ∈ X := by simp only [X, mem_ofPred_eq, mem_Icc, hx₂0]; norm_num
  have hdom := hzhang.2 x₂ hx₂X
  change compLe (intervalDot (x₂ - x₀) G + F x₀) (F x₂) at hdom
  have hsub0 : (x₂ - x₀) 0 = 1 := by simp only [PiLp.sub_apply, hx₂0, hx₀0]; norm_num
  rw [intervalDot_def, Fin.sum_univ_one, hsub0, one_smul, compLe_def] at hdom
  have hsnd := hdom.2
  change (G 0).snd + (F x₀).snd ≤ (F x₂).snd at hsnd
  rw [(hend_on x₀ hx₀X).2, (hend_on x₂ hx₂X).2, hx₀0, hx₂0] at hsnd
  change (4 : ℝ) + (1 ^ 2 + 40) ≤ 2 ^ 2 + 40 at hsnd
  norm_num at hsnd

/-! ### Subdifferential of `F(x) = ‖x‖ • C` at `0` -/

/-- For any compact interval `C` with `0 ≤ C.fst` on a real seminormed space `Y`, the norm-scaled
interval-valued function `x ↦ ‖x‖ • C` is convex on `Set.univ`. -/
theorem isConvexIVF_norm_smul {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : NonemptyInterval ℝ} (hC : 0 ≤ C.fst) :
    IsConvexIVF univ (fun x : Y ↦ ‖x‖ • C) := by
  have hC2 : 0 ≤ C.snd := hC.trans C.fst_le_snd
  refine isConvexIVF_iff_endpoints.mpr ⟨?_, ?_⟩
  · refine ((convexOn_univ_norm (E := Y)).smul hC).congr fun x _ ↦ ?_
    rw [smul_of_nonneg (norm_nonneg x)]; exact mul_comm _ _
  · refine ((convexOn_univ_norm (E := Y)).smul hC2).congr fun x _ ↦ ?_
    rw [smul_of_nonneg (norm_nonneg x)]; exact mul_comm _ _

/-- Exact characterization of `ghSubdiffLin (fun x ↦ ‖x‖ • C) univ 0` on any real seminormed
space `Y`. -/
theorem ghSubdiffLin_norm_smul_eq {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : NonemptyInterval ℝ) :
    ghSubdiffLin (fun x : Y ↦ ‖x‖ • C) univ 0 =
      {L | IsGHContinuousLinearIVF L ∧ ∀ x : Y, compLe (L x) (‖x‖ • C)} := by
  ext L
  simp [mem_ghSubdiffLin_iff, isGHSubgradientLin_def]

/-- Unconditional inclusion for `F(x) = ‖x‖ • C` on a real normed space `Y`: every
`L ∈ ghSubdiffLin (fun x ↦ ‖x‖ • C) univ 0` satisfies `ghOpNorm L ≤ ‖C‖`. -/
theorem ghSubdiffLin_norm_smul_subset {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : NonemptyInterval ℝ) :
    ghSubdiffLin (fun x : Y ↦ ‖x‖ • C) univ 0 ⊆
      {L | IsGHContinuousLinearIVF L ∧ ghOpNorm L ≤ ‖C‖} := by
  rw [ghSubdiffLin_norm_smul_eq]
  exact fun _ ⟨hL, hdom⟩ ↦ ⟨hL, ghOpNorm_le_norm_of_compLe_smul hL.1 hdom⟩

/-- Elementwise form of `ghSubdiffLin_norm_smul_subset`. -/
theorem ghOpNorm_le_of_mem_ghSubdiffLin_norm_smul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {C : NonemptyInterval ℝ} {L : Y → NonemptyInterval ℝ}
    (hL : L ∈ ghSubdiffLin (fun x : Y ↦ ‖x‖ • C) univ 0) :
    ghOpNorm L ≤ ‖C‖ :=
  (ghSubdiffLin_norm_smul_subset C hL).2

/-- Exact operator-norm characterization of `ghSubdiffLin` at `0` for singleton nonnegative
`C = pure c` (`0 ≤ c`):
`ghSubdiffLin (fun x ↦ ‖x‖ • pure c) univ 0 = {L | IsGHContinuousLinearIVF L ∧ ghOpNorm L ≤ c}`. -/
theorem ghSubdiffLin_norm_smul_pure_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : ℝ} (hc : 0 ≤ c) :
    ghSubdiffLin (fun x : Y ↦ ‖x‖ • pure c) univ 0 =
      {L | IsGHContinuousLinearIVF L ∧ ghOpNorm L ≤ c} := by
  refine Subset.antisymm (fun L hL ↦ ?_) (fun L ⟨hL, hop⟩ ↦ ?_)
  · rcases ghSubdiffLin_norm_smul_subset (pure c) hL with ⟨hLc, hnorm⟩
    rw [NonemptyInterval.norm_pure, abs_of_nonneg hc] at hnorm
    exact ⟨hLc, hnorm⟩
  · rw [ghSubdiffLin_norm_smul_eq, mem_ofPred_eq]
    refine ⟨hL, fun x ↦ ?_⟩
    have hbd : ‖L x‖ ≤ ‖x‖ * c := by
      calc ‖L x‖ ≤ ghOpNorm L * ‖x‖ := norm_apply_le_ghOpNorm_mul_norm hL.isBoundedLinearIVF x
        _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg x)
        _ = ‖x‖ * c := mul_comm _ _
    rw [smul_pure, compLe_def]
    exact ⟨((le_abs_self _).trans (abs_fst_le_norm (L x))).trans hbd,
      ((le_abs_self _).trans (abs_snd_le_norm (L x))).trans hbd⟩

/-- Genuine counterexample showing that the reverse inclusion in `ghSubdiffLin_norm_smul_subset`
fails for non-singleton `C ∈ I(ℝ_+)`: on `EuclideanSpace ℝ (Fin 1)` with `C = [1, 2]` and
`L(x) = pure (2 * x 0)`, one has `0 < C.fst`, `IsConvexIVF univ (fun x ↦ ‖x‖ • C)`,
`IsGHContinuousLinearIVF L`, and `ghOpNorm L = 2 = ‖C‖`, yet
`L ∉ ghSubdiffLin (fun x ↦ ‖x‖ • C) univ 0`. -/
theorem exists_ghOpNorm_le_not_mem_ghSubdiffLin :
    let C : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ ‖x‖ • C
    let L : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ pure (2 * x 0)
    0 < C.fst ∧
      IsConvexIVF univ F ∧
      IsGHContinuousLinearIVF L ∧
      ghOpNorm L = 2 ∧
      ‖C‖ = 2 ∧
      ghOpNorm L ≤ ‖C‖ ∧
      L ∉ ghSubdiffLin F univ 0 := by
  let C : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ ‖x‖ • C
  let L : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ pure (2 * x 0)
  have hC_pos : 0 < C.fst := by norm_num [C]
  have hL_eq : L = fun x ↦ intervalDot x (fun _ : Fin 1 ↦ pure 2) := by
    ext x <;> simp [L, intervalDot_def, mul_comm]
  have hL_cont : IsGHContinuousLinearIVF L :=
    hL_eq ▸ isGHContinuousLinearIVF_intervalDot (fun _ : Fin 1 ↦ pure 2)
  have hnorm_fin1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hnorm_L_le : ghOpNorm L ≤ 2 :=
    ghOpNorm_le_of_bound (by norm_num) fun x ↦ by
      rw [NonemptyInterval.norm_pure, hnorm_fin1, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm_L_ge : 2 ≤ ghOpNorm L := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 1 → ℝ)) h) 0
      simp [e₀] at h0
    have he₀_norm : ‖e₀‖ = 1 := by simp [hnorm_fin1, e₀]
    have hLe₀ : ‖L e₀‖ = 2 := by simp [L, e₀]
    have hbd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖L x‖ / ‖x‖) '' {x | x ≠ 0}) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, hx : x ≠ 0, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hx), NonemptyInterval.norm_pure, hnorm_fin1, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hmem : (2 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖L x‖ / ‖x‖) '' {x | x ≠ 0} :=
      ⟨e₀, he₀_ne, by dsimp only; rw [hLe₀, he₀_norm, div_one]⟩
    exact le_csSup hbd hmem
  have hnorm_L : ghOpNorm L = 2 := le_antisymm hnorm_L_le hnorm_L_ge
  have hnorm_C : ‖C‖ = 2 := by rw [norm_eq]; norm_num [C]
  refine ⟨hC_pos, isConvexIVF_norm_smul hC_pos.le, hL_cont, hnorm_L, hnorm_C,
    by rw [hnorm_L, hnorm_C], fun hmem ↦ ?_⟩
  rw [ghSubdiffLin_norm_smul_eq, mem_ofPred_eq] at hmem
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hdom := hmem.2 e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [hnorm_fin1, e₀]
  rw [he₀_norm, one_smul, compLe_def] at hdom
  have hfst := hdom.1
  change (L e₀).fst ≤ C.fst at hfst
  have hLe₀_fst : (L e₀).fst = 2 := by simp [L, e₀]
  rw [hLe₀_fst] at hfst
  norm_num [C] at hfst


end Papers.arxiv_2104_07497
