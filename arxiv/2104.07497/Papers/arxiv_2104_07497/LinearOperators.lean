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

public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import PaperLib.Analysis.IntervalCalculus.Multivariate
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2104_07497.IntervalSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity, `gH`-Continuity, Directional Derivatives, and Linear Interval Operators

This module formalizes Section 2.2 (lines 300--464), the operator-norm theory of Section 3
(lines 652--676), and Appendices B, C, E, and F of Debnath, Ghosh, Mesiar, and Chauhan
(`arXiv:2104.07497v1`) under standard Lean axioms:

1. **Convexity, `gH`-continuity, and `gH`-Lipschitz continuity**: `IsConvexIVF`,
   `isConvexIVF_iff_endpoints`, `IsGHContinuousAt`, `IsGHContinuousOn`, automatic `gH`-continuity
   of convex IVFs on open sets, and `IsGHLipschitzOn`.
2. **One-dimensional and directional `gH`-derivatives**: `hasMarkovDerivAt_of_endpoints_eq`,
   converse counterexample `exists_hasMarkovDerivAt_not_differentiableAt_endpoints`,
   `HasGHDirDerivAt`, and `ghDirDeriv`.
3. **Linear and bounded linear interval-valued operators**: `IsLinearIVF`, `IsBoundedLinearIVF`,
   `IsGHContinuousLinearIVF`, operator norm `ghOpNorm` (Appendix E), and dominance-to-norm bounds
   `norm_le_of_compLe_smul` and `ghOpNorm_le_norm_of_compLe_smul` (Appendix F).

## Main declarations

* `Papers.arxiv_2104_07497.IsConvexIVF`, `Papers.arxiv_2104_07497.IsGHContinuousAt`,
  `Papers.arxiv_2104_07497.IsGHContinuousOn`,
  `Papers.arxiv_2104_07497.IsConvexIVF.isGHContinuousOn_of_isOpen`,
  `Papers.arxiv_2104_07497.IsGHLipschitzOn`.
* `Papers.arxiv_2104_07497.hasMarkovDerivAt_of_endpoints_eq`,
  `Papers.arxiv_2104_07497.exists_hasMarkovDerivAt_not_differentiableAt_endpoints`,
  `Papers.arxiv_2104_07497.HasGHDirDerivAt`, `Papers.arxiv_2104_07497.ghDirDeriv`.
* `Papers.arxiv_2104_07497.IsLinearIVF`, `Papers.arxiv_2104_07497.IsBoundedLinearIVF`,
  `Papers.arxiv_2104_07497.IsGHContinuousLinearIVF`, `Papers.arxiv_2104_07497.ghOpNorm`,
  `Papers.arxiv_2104_07497.norm_le_of_compLe_smul`,
  `Papers.arxiv_2104_07497.ghOpNorm_le_norm_of_compLe_smul`.

## Source correspondence

* Section 2.2 & Appendices B--C: `IsConvexIVF` (``, ``),
  `IsGHContinuousAt` / `IsGHContinuousOn` (``, ``, ``,
  ``), `IsGHLipschitzOn`, ``, `HasGHDirDerivAt` (``),
  `IsLinearIVF` (``, ``), `IsBoundedLinearIVF` (``,
  ``).
* Section 3 (lines 652--676) & Appendices E--F: `IsGHContinuousLinearIVF`, `ghOpNorm`
  (``), `norm_le_of_compLe_smul` / `ghOpNorm_le_norm_of_compLe_smul`
  (``, ``).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### Section 2.2: Convexity, `gH`-Continuity, and `gH`-Lipschitz Continuity -/

/-- Convexity (LU-convexity) of an interval-valued function `F : E → NonemptyInterval ℝ` on `X`. -/
def IsConvexIVF {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set E) (F : E → NonemptyInterval ℝ) : Prop :=
  Convex ℝ X ∧ ∀ ⦃x₁ : E⦄, x₁ ∈ X → ∀ ⦃x₂ : E⦄, x₂ ∈ X → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → compLe (F (a • x₁ + b • x₂)) (a • F x₁ + b • F x₂)

theorem isConvexIVF_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set E) (F : E → NonemptyInterval ℝ) :
    IsConvexIVF X F ↔ Convex ℝ X ∧ ∀ ⦃x₁ : E⦄, x₁ ∈ X → ∀ ⦃x₂ : E⦄, x₂ ∈ X → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → compLe (F (a • x₁ + b • x₂)) (a • F x₁ + b • F x₂) := Iff.rfl

/-- Endpoint characterization of convex interval-valued functions: `F` is convex on `X` if and
only if both `x ↦ (F x).fst` and `x ↦ (F x).snd` are `ConvexOn ℝ X`. -/
theorem isConvexIVF_iff_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} :
    IsConvexIVF X F ↔ ConvexOn ℝ X (fun x ↦ (F x).fst) ∧ ConvexOn ℝ X (fun x ↦ (F x).snd) := by
  rw [isConvexIVF_def, ConvexOn, ConvexOn]
  refine ⟨fun ⟨hX, hF⟩ ↦ ⟨⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
      ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩⟩,
    fun ⟨⟨hX, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩⟩
  · have hc := ((compLe_def _ _).mp (hF hx₁ hx₂ ha hb hab)).1
    rwa [smul_of_nonneg ha, smul_of_nonneg hb] at hc
  · have hc := ((compLe_def _ _).mp (hF hx₁ hx₂ ha hb hab)).2
    rwa [smul_of_nonneg ha, smul_of_nonneg hb] at hc
  · rw [compLe_def, smul_of_nonneg ha, smul_of_nonneg hb]
    exact ⟨h1 hx₁ hx₂ ha hb hab, h2 hx₁ hx₂ ha hb hab⟩

/-- `gH`-continuity of `F : E → NonemptyInterval ℝ` within `X` at `x₀`:
`markovSub (F y) (F x₀) → 0` as `y → x₀` within `X`. -/
def IsGHContinuousAt {E : Type*} [TopologicalSpace E]
    (X : Set E) (F : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  Tendsto (fun y ↦ markovSub (F y) (F x₀)) (𝓝[X] x₀) (𝓝 0)

/-- `gH`-continuity of `F` on `X`: `F` is `gH`-continuous within `X` at every `x₀ ∈ X`. -/
def IsGHContinuousOn {E : Type*} [TopologicalSpace E]
    (X : Set E) (F : E → NonemptyInterval ℝ) : Prop := ∀ x₀ ∈ X, IsGHContinuousAt X F x₀

theorem isGHContinuousAt_def {E : Type*} [TopologicalSpace E]
    (X : Set E) (F : E → NonemptyInterval ℝ) (x₀ : E) :
    IsGHContinuousAt X F x₀ ↔ Tendsto (fun y ↦ markovSub (F y) (F x₀)) (𝓝[X] x₀) (𝓝 0) := Iff.rfl

theorem isGHContinuousOn_def {E : Type*} [TopologicalSpace E]
    (X : Set E) (F : E → NonemptyInterval ℝ) :
    IsGHContinuousOn X F ↔ ∀ x₀ ∈ X, IsGHContinuousAt X F x₀ := Iff.rfl

/-- `IsGHContinuousAt X F x₀` is equivalent to `ContinuousWithinAt F X x₀`. -/
theorem isGHContinuousAt_iff_continuousWithinAt {E : Type*} [TopologicalSpace E]
    {X : Set E} {F : E → NonemptyInterval ℝ} {x₀ : E} :
    IsGHContinuousAt X F x₀ ↔ ContinuousWithinAt F X x₀ := by
  rw [isGHContinuousAt_def, ContinuousWithinAt,
    tendsto_iff_dist_tendsto_zero (f := fun y ↦ markovSub (F y) (F x₀)),
    tendsto_iff_dist_tendsto_zero (f := F)]
  exact tendsto_congr fun _ ↦ by rw [← norm_eq_dist_zero, norm_markovSub]

/-- At an interior point `x₀ ∈ interior X` in a normed space, `IsGHContinuousAt X F x₀` is
equivalent to `(F (x₀ + d) ⊖_{gH} F x₀) → 0` as `d → 0`. -/
theorem isGHContinuousAt_iff_tendsto_zero_of_mem_interior
    {E : Type*} [SeminormedAddCommGroup E] {X : Set E} {F : E → NonemptyInterval ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ interior X) :
    IsGHContinuousAt X F x₀ ↔
      Tendsto (fun d : E ↦ markovSub (F (x₀ + d)) (F x₀)) (𝓝 0) (𝓝 0) := by
  rw [isGHContinuousAt_iff_continuousWithinAt, continuousWithinAt_iff_continuousAt
    (mem_interior_iff_mem_nhds.mp hx₀), ContinuousAt]
  have hmap : 𝓝 x₀ = Filter.map (fun d : E ↦ x₀ + d) (𝓝 0) := by simp
  rw [hmap, Filter.tendsto_map'_iff, tendsto_iff_dist_tendsto_zero (f := F ∘ fun d ↦ x₀ + d),
    tendsto_iff_dist_tendsto_zero (f := fun d ↦ markovSub (F (x₀ + d)) (F x₀))]
  exact tendsto_congr fun _ ↦ by
    dsimp only [Function.comp_def]; rw [← norm_eq_dist_zero, norm_markovSub]

/-- Pointwise endpoint characterization of `gH`-continuity. -/
theorem isGHContinuousAt_iff_endpoints {E : Type*} [TopologicalSpace E]
    {X : Set E} {F : E → NonemptyInterval ℝ} {x₀ : E} :
    IsGHContinuousAt X F x₀ ↔
      ContinuousWithinAt (fun x ↦ (F x).fst) X x₀ ∧
        ContinuousWithinAt (fun x ↦ (F x).snd) X x₀ := by
  rw [isGHContinuousAt_iff_continuousWithinAt, ContinuousWithinAt, tendsto_iff_endpoints]; rfl

/-- `IsGHContinuousOn X F` is equivalent to `ContinuousOn F X`. -/
theorem isGHContinuousOn_iff_continuousOn {E : Type*} [TopologicalSpace E]
    {X : Set E} {F : E → NonemptyInterval ℝ} : IsGHContinuousOn X F ↔ ContinuousOn F X :=
  forall₂_congr fun _ _ ↦ isGHContinuousAt_iff_continuousWithinAt

/-- Global endpoint characterization of `gH`-continuity on `X`. -/
theorem isGHContinuousOn_iff_endpoints {E : Type*} [TopologicalSpace E]
    {X : Set E} {F : E → NonemptyInterval ℝ} :
    IsGHContinuousOn X F ↔
      ContinuousOn (fun x ↦ (F x).fst) X ∧ ContinuousOn (fun x ↦ (F x).snd) X := by
  rw [isGHContinuousOn_def, ContinuousOn, ContinuousOn]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (isGHContinuousAt_iff_endpoints.mp (h x hx)).1,
      fun x hx ↦ (isGHContinuousAt_iff_endpoints.mp (h x hx)).2⟩,
    fun ⟨h1, h2⟩ x hx ↦ isGHContinuousAt_iff_endpoints.mpr ⟨h1 x hx, h2 x hx⟩⟩

/-- Every convex interval-valued function on an open convex subset of a finite-dimensional real
normed space is `gH`-continuous on `X`. -/
theorem IsConvexIVF.isGHContinuousOn_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hOpen : IsOpen X) (hF : IsConvexIVF X F) :
    IsGHContinuousOn X F :=
  let ⟨hfst, hsnd⟩ := isConvexIVF_iff_endpoints.mp hF
  isGHContinuousOn_iff_endpoints.mpr ⟨hfst.continuousOn hOpen, hsnd.continuousOn hOpen⟩

/-- Every convex interval-valued function on an open subset of a finite-dimensional real normed
space is continuous on `X`. -/
theorem IsConvexIVF.continuousOn_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hOpen : IsOpen X) (hF : IsConvexIVF X F) :
    ContinuousOn F X :=
  isGHContinuousOn_iff_continuousOn.mp (hF.isGHContinuousOn_of_isOpen hOpen)

/-- Every convex interval-valued function on a subset `X` of a finite-dimensional real normed space
is continuous on `interior X`. -/
theorem IsConvexIVF.continuousOn_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF X F) :
    ContinuousOn F (interior X) :=
  let ⟨hfst, hsnd⟩ := isConvexIVF_iff_endpoints.mp hF
  isGHContinuousOn_iff_continuousOn.mp
    (isGHContinuousOn_iff_endpoints.mpr ⟨hfst.continuousOn_interior, hsnd.continuousOn_interior⟩)

/-- `gH`-Lipschitz continuity of `F : E → NonemptyInterval ℝ` on `X`:
there exists `L > 0` such that `‖F x ⊖_{gH} F y‖ ≤ L * ‖x - y‖` for all `x, y ∈ X`. -/
def IsGHLipschitzOn {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (F : E → NonemptyInterval ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → ‖markovSub (F x) (F y)‖ ≤ L * ‖x - y‖

theorem isGHLipschitzOn_def {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (F : E → NonemptyInterval ℝ) :
    IsGHLipschitzOn X F ↔ ∃ L : ℝ, 0 < L ∧ ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
      ‖markovSub (F x) (F y)‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Every `gH`-Lipschitz interval-valued function on `X` is `gH`-continuous on `X`. -/
theorem IsGHLipschitzOn.isGHContinuousOn {E : Type*} [SeminormedAddCommGroup E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (h : IsGHLipschitzOn X F) : IsGHContinuousOn X F := by
  rcases h with ⟨L, hL, hLip⟩
  refine isGHContinuousOn_iff_continuousOn.mpr fun x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy hyx ↦ ?_⟩
  have h1 := hLip hy hx
  rw [norm_markovSub, ← dist_eq_norm] at h1
  exact h1.trans_lt ((mul_lt_mul_of_pos_left hyx hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

/-! ### `gH`-Derivatives, Directional `gH`-Derivatives, and Linear Interval-Valued Operators -/

/-- If both real endpoint functions `t ↦ (F t).fst` and `t ↦ (F t).snd` are differentiable at `x₀`,
then `F` has `gH`-derivative
`unordered (deriv (fun t ↦ (F t).fst) x₀) (deriv (fun t ↦ (F t).snd) x₀)`. -/
theorem hasMarkovDerivAt_of_endpoints_eq {F : ℝ → NonemptyInterval ℝ} {x₀ : ℝ}
    (hfst : DifferentiableAt ℝ (fun t ↦ (F t).fst) x₀)
    (hsnd : DifferentiableAt ℝ (fun t ↦ (F t).snd) x₀) :
    HasMarkovDerivAt F
      (unordered (deriv (fun t ↦ (F t).fst) x₀) (deriv (fun t ↦ (F t).snd) x₀)) x₀ :=
  HasMarkovDerivAt.of_endpoints hfst.hasDerivAt hsnd.hasDerivAt

private lemma not_differentiableAt_abs_zero_aux :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro hd
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hp1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    (hlim.mono_left (nhdsGT_le_nhdsNE 0)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [slope_def_field, abs_of_pos ht, div_self ht.ne'])
  have hn1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    (hlim.mono_left (nhdsLT_le_nhdsNE 0)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp [slope_def_field, abs_of_neg ht, neg_div, div_self ht.ne])
  linarith [tendsto_nhds_unique hp1 tendsto_const_nhds,
    tendsto_nhds_unique hn1 tendsto_const_nhds]

/-- Witness that the converse of endpoint differentiability fails for `gH`-derivatives:
`F(t) = [-|t|, |t|]` has `gH`-derivative `[-1, 1]` at `0`, yet neither endpoint `t ↦ -|t|` nor
`t ↦ |t|` is differentiable at `0`. -/
theorem exists_hasMarkovDerivAt_not_differentiableAt_endpoints :
    ∃ (F : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ),
      HasMarkovDerivAt F f' 0 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ (F t).fst) 0 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ (F t).snd) 0 := by
  let F : ℝ → NonemptyInterval ℝ := fun t ↦ unordered t (-t)
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
  have hd : HasMarkovDerivAt F (unordered 1 (-1)) 0 :=
    HasMarkovDerivAt.of_unordered_endpoints hid hid.neg
  have hfst_eq : (fun t : ℝ ↦ (F t).fst) = fun t ↦ -|t| := by
    ext t; simp only [F, fst_unordered]; rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, min_eq_right (by linarith)]
    · rw [abs_of_nonpos ht, neg_neg, min_eq_left (by linarith)]
  have hsnd_eq : (fun t : ℝ ↦ (F t).snd) = fun t ↦ |t| := by
    ext t; simp only [F, snd_unordered]; rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left (by linarith)]
    · rw [abs_of_nonpos ht, max_eq_right (by linarith)]
  have hnot_neg_abs : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ -|t|) 0 := fun h ↦
    not_differentiableAt_abs_zero_aux (by simpa using h.hasDerivAt.neg.differentiableAt)
  exact ⟨F, unordered 1 (-1), hd, hfst_eq ▸ hnot_neg_abs,
    hsnd_eq ▸ not_differentiableAt_abs_zero_aux⟩

/-- Right-sided directional `gH`-derivative of `F : E → NonemptyInterval ℝ` at `x₀` in direction
`h`: `lim_{t → 0+} t⁻¹ • (F (x₀ + t • h) ⊖_{gH} F x₀) = L`. -/
def HasGHDirDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x₀ h : E) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (𝓝[>] 0) (𝓝 L)

/-- Value of the right-sided directional `gH`-derivative `F'(x₀)(h)`. -/
noncomputable def ghDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → NonemptyInterval ℝ) (x₀ h : E) : NonemptyInterval ℝ :=
  Filter.limUnder (𝓝[>] 0) (fun t : ℝ ↦ t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀))

theorem hasGHDirDerivAt_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x₀ h : E) :
    HasGHDirDerivAt F L x₀ h ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (𝓝[>] 0) (𝓝 L) := Iff.rfl

theorem HasGHDirDerivAt.unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → NonemptyInterval ℝ} {L₁ L₂ : NonemptyInterval ℝ} {x₀ h : E}
    (h₁ : HasGHDirDerivAt F L₁ x₀ h) (h₂ : HasGHDirDerivAt F L₂ x₀ h) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasGHDirDerivAt.ghDirDeriv_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ} {x₀ h : E}
    (hL : HasGHDirDerivAt F L x₀ h) : ghDirDeriv F x₀ h = L := hL.limUnder_eq

@[simp]
theorem hasGHDirDerivAt_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → NonemptyInterval ℝ) (x₀ : E) : HasGHDirDerivAt F 0 x₀ 0 := by
  rw [hasGHDirDerivAt_def]
  simp only [_root_.smul_zero, add_zero, markovSub_self, tendsto_const_nhds]

@[simp]
theorem ghDirDeriv_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → NonemptyInterval ℝ) (x₀ : E) : ghDirDeriv F x₀ 0 = 0 :=
  (hasGHDirDerivAt_zero_right F x₀).ghDirDeriv_eq

/-- Two-sided directional Markov differentiability `HasMarkovLineDerivAt` implies right-sided
directional `gH`-differentiability `HasGHDirDerivAt` with the same derivative. -/
theorem hasGHDirDerivAt_of_hasMarkovLineDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ} {x₀ h : E}
    (hd : HasMarkovLineDerivAt F L x₀ h) : HasGHDirDerivAt F L x₀ h := by
  rw [hasMarkovLineDerivAt_def, hasMarkovDerivAt_iff_tendsto_add_zero] at hd
  rw [hasGHDirDerivAt_def]
  simpa only [zero_add, _root_.zero_smul, add_zero] using hd.mono_left (nhdsGT_le_nhdsNE 0)

/-- Linear interval-valued function on a real vector space `Y`: homogeneous with respect to real
scalars (`L (c • x) = c • L x`) and satisfying either `L x + L y = L (x + y)` or mutual
incomparability of `L x + L y` and `L (x + y)` under `compLe`. -/
def IsLinearIVF {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (L : Y → NonemptyInterval ℝ) : Prop :=
  (∀ (x : Y) (c : ℝ), L (c • x) = c • L x) ∧
    ∀ x y : Y, L x + L y = L (x + y) ∨
      (¬ compLe (L x + L y) (L (x + y)) ∧ ¬ compLe (L (x + y)) (L x + L y))

theorem isLinearIVF_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (L : Y → NonemptyInterval ℝ) :
    IsLinearIVF L ↔ (∀ (x : Y) (c : ℝ), L (c • x) = c • L x) ∧
      ∀ x y : Y, L x + L y = L (x + y) ∨
        (¬ compLe (L x + L y) (L (x + y)) ∧ ¬ compLe (L (x + y)) (L x + L y)) := Iff.rfl

theorem IsLinearIVF.map_smul {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) (c : ℝ) (x : Y) :
    L (c • x) = c • L x := hL.1 x c

theorem IsLinearIVF.map_zero {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) : L 0 = 0 := by simpa using hL.1 0 0

theorem IsLinearIVF.map_neg {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) (x : Y) :
    L (-x) = (-1 : ℝ) • L x := by have h := hL.1 x (-1); rwa [_root_.neg_one_smul] at h

theorem isLinearIVF_zero (Y : Type*) [AddCommGroup Y] [Module ℝ Y] :
    IsLinearIVF (fun _ : Y ↦ (0 : NonemptyInterval ℝ)) :=
  ⟨fun _ _ ↦ (NonemptyInterval.smul_zero _).symm, fun _ _ ↦ .inl (add_zero 0)⟩

theorem IsLinearIVF.smul {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {L : Y → NonemptyInterval ℝ} (c : ℝ) (hL : IsLinearIVF L) :
    IsLinearIVF (fun x ↦ c • L x) := by
  refine ⟨fun x r ↦ by dsimp only; rw [hL.1 x r, ← mul_smul_real, mul_comm c r, mul_smul_real],
    fun x y ↦ ?_⟩
  dsimp only
  rcases eq_or_ne c 0 with rfl | hc
  · exact .inl (by simp)
  · rcases hL.2 x y with heq | ⟨hn1, hn2⟩
    · exact .inl (by rw [← smul_add, heq])
    · rw [← smul_add]; refine .inr ?_
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · refine ⟨fun h ↦ hn2 ?_, fun h ↦ hn1 ?_⟩ <;>
          (have h' := compLe_smul_of_nonpos (inv_nonpos.mpr hneg.le) h;
           simpa [← mul_smul_real, inv_mul_cancel₀ hc] using h')
      · refine ⟨fun h ↦ hn1 ?_, fun h ↦ hn2 ?_⟩ <;>
          (have h' := compLe_smul_of_nonneg (inv_nonneg.mpr hpos.le) h;
           simpa [← mul_smul_real, inv_mul_cancel₀ hc] using h')

private lemma min_add_max_real (u v : ℝ) : min u v + max u v = u + v := by
  rcases le_total u v with h | h <;> simp [h, add_comm]

private lemma eq_of_compLe_of_sum_eq {U V : NonemptyInterval ℝ}
    (hsum : U.fst + U.snd = V.fst + V.snd) (hle : compLe U V) : U = V := by
  rcases (compLe_def U V).mp hle with ⟨h1, h2⟩; ext <;> linarith

/-- For any `A : Fin n → NonemptyInterval ℝ`, the map `x ↦ intervalDot x A` is a linear
interval-valued function on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLinearIVF_intervalDot {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    IsLinearIVF (fun x : EuclideanSpace ℝ (Fin n) ↦ intervalDot x A) := by
  refine ⟨fun x c ↦ intervalDot_smul_left c x A, fun x y ↦ ?_⟩
  have hsum_mid : ∀ z : EuclideanSpace ℝ (Fin n),
      (intervalDot z A).fst + (intervalDot z A).snd =
        ∑ i : Fin n, z i * ((A i).fst + (A i).snd) := fun z ↦ by
    rw [fst_intervalDot, snd_intervalDot, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [min_add_max_real, mul_add]
  have heq_sum : (intervalDot x A + intervalDot y A).fst +
      (intervalDot x A + intervalDot y A).snd =
      (intervalDot (x + y) A).fst + (intervalDot (x + y) A).snd := by
    change ((intervalDot x A).fst + (intervalDot y A).fst) +
        ((intervalDot x A).snd + (intervalDot y A).snd) = _
    rw [show ((intervalDot x A).fst + (intervalDot y A).fst) +
        ((intervalDot x A).snd + (intervalDot y A).snd) =
        ((intervalDot x A).fst + (intervalDot x A).snd) +
        ((intervalDot y A).fst + (intervalDot y A).snd) by ring,
      hsum_mid x, hsum_mid y, hsum_mid (x + y), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.add_apply, add_mul]
  by_cases h1 : compLe (intervalDot x A + intervalDot y A) (intervalDot (x + y) A)
  · exact .inl (eq_of_compLe_of_sum_eq heq_sum h1)
  · by_cases h2 : compLe (intervalDot (x + y) A) (intervalDot x A + intervalDot y A)
    · exact .inl (eq_of_compLe_of_sum_eq heq_sum.symm h2).symm
    · exact .inr ⟨h1, h2⟩

/-- Continuity (`gH`-continuity) of `x ↦ intervalDot x A` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_intervalDot_left {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ intervalDot x A) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, x i • A i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦
        (0 : NonemptyInterval ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact NonemptyInterval.continuous_add.comp
        ((NonemptyInterval.continuous_smul.comp
          ((EuclideanSpace.proj i).continuous.prodMk continuous_const)).prodMk ih)
  exact hsum Finset.univ

/-- Bounded linear interval-valued operator on a real seminormed space `Y`: `L` is a linear IVF and
there exists `K > 0` such that `‖L x‖ ≤ K * ‖x‖` for all `x : Y`. -/
def IsBoundedLinearIVF {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y → NonemptyInterval ℝ) : Prop :=
  IsLinearIVF L ∧ ∃ K : ℝ, 0 < K ∧ ∀ x : Y, ‖L x‖ ≤ K * ‖x‖

theorem isBoundedLinearIVF_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y → NonemptyInterval ℝ) :
    IsBoundedLinearIVF L ↔ IsLinearIVF L ∧ ∃ K : ℝ, 0 < K ∧ ∀ x : Y, ‖L x‖ ≤ K * ‖x‖ := Iff.rfl

/-- If a linear interval-valued function `L` on a real normed space `Y` is `gH`-continuous at `0`,
then `L` is a bounded linear interval-valued operator. -/
theorem IsLinearIVF.isBoundedLinearIVF_of_continuousAt_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) (hcont : ContinuousAt L 0) :
    IsBoundedLinearIVF L := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨hL, 2 / δ, div_pos two_pos hδ, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hL.map_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let r : ℝ := δ / (2 * ‖x‖)
    have hr_pos : 0 < r := div_pos hδ (mul_pos two_pos hx_pos)
    have hnorm_rx : dist (r • x) 0 < δ := by
      rw [dist_zero_right, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      dsimp [r]
      have hdiv : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
      rw [hdiv]; linarith
    have hlt := hball hnorm_rx
    rw [hL.map_zero, ← norm_eq_dist_zero, hL.map_smul, NonemptyInterval.norm_smul,
      abs_of_pos hr_pos] at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt.le
      (div_nonneg (mul_nonneg zero_le_two hx_pos.le) hδ.le)
    have hcancel : (2 * ‖x‖ / δ) * (δ / (2 * ‖x‖) * ‖L x‖) = ‖L x‖ := by
      field_simp [hδ.ne', hx_pos.ne']
    rw [hcancel, mul_one] at hmul
    exact hmul.trans_eq (by ring)


/-- Formulation of boundedness from `IsGHContinuousAt univ L 0` at the zero vector of `Y`. -/
theorem IsLinearIVF.isBoundedLinearIVF_of_isGHContinuousAt_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) (hcont : IsGHContinuousAt univ L 0) :
    IsBoundedLinearIVF L :=
  hL.isBoundedLinearIVF_of_continuousAt_zero
    ((continuousWithinAt_univ L 0).mp (isGHContinuousAt_iff_continuousWithinAt.mp hcont))

/-- `gH`-continuous linear interval-valued function on `Y` (elements of `\widehat{\mathcal{Y}}`). -/
def IsGHContinuousLinearIVF {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y → NonemptyInterval ℝ) : Prop := IsLinearIVF L ∧ Continuous L

theorem isGHContinuousLinearIVF_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y → NonemptyInterval ℝ) : IsGHContinuousLinearIVF L ↔ IsLinearIVF L ∧ Continuous L :=
  Iff.rfl

theorem isGHContinuousLinearIVF_zero (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsGHContinuousLinearIVF (fun _ : Y ↦ (0 : NonemptyInterval ℝ)) :=
  ⟨isLinearIVF_zero Y, continuous_const⟩

theorem IsGHContinuousLinearIVF.smul {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (c : ℝ) (hL : IsGHContinuousLinearIVF L) :
    IsGHContinuousLinearIVF (fun x ↦ c • L x) :=
  ⟨hL.1.smul c, NonemptyInterval.continuous_smul.comp (continuous_const.prodMk hL.2)⟩

theorem isGHContinuousLinearIVF_intervalDot {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    IsGHContinuousLinearIVF (fun x : EuclideanSpace ℝ (Fin n) ↦ intervalDot x A) :=
  ⟨isLinearIVF_intervalDot A, continuous_intervalDot_left A⟩

theorem IsGHContinuousLinearIVF.isBoundedLinearIVF
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsGHContinuousLinearIVF L) : IsBoundedLinearIVF L :=
  hL.1.isBoundedLinearIVF_of_continuousAt_zero hL.2.continuousAt

/-- Operator norm on `gH`-continuous linear interval-valued functions on `Y`:
`ghOpNorm L = sSup ((fun x ↦ ‖L x‖ / ‖x‖) '' {x : Y | x ≠ 0})`. -/
noncomputable def ghOpNorm {Y : Type*} [SeminormedAddCommGroup Y]
    (L : Y → NonemptyInterval ℝ) : ℝ := sSup ((fun x : Y ↦ ‖L x‖ / ‖x‖) '' {x : Y | x ≠ 0})

theorem ghOpNorm_def {Y : Type*} [SeminormedAddCommGroup Y]
    (L : Y → NonemptyInterval ℝ) :
    ghOpNorm L = sSup ((fun x : Y ↦ ‖L x‖ / ‖x‖) '' {x : Y | x ≠ 0}) := rfl

private lemma bddAbove_quotient_set_of_bound {Y : Type*} [SeminormedAddCommGroup Y]
    {L : Y → NonemptyInterval ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x : Y, ‖L x‖ ≤ K * ‖x‖) :
    BddAbove ((fun x : Y ↦ ‖L x‖ / ‖x‖) '' {x : Y | x ≠ 0}) := by
  refine ⟨K, ?_⟩; rintro _ ⟨x, _, rfl⟩; dsimp only
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0, div_zero]; exact hK
  · exact (div_le_iff₀ hpos).mpr (hb x)

/-- Nonnegativity of `ghOpNorm`. -/
@[simp]
theorem ghOpNorm_nonneg {Y : Type*} [SeminormedAddCommGroup Y]
    (L : Y → NonemptyInterval ℝ) : 0 ≤ ghOpNorm L :=
  Real.sSup_nonneg (by
    rintro _ ⟨x, _, rfl⟩
    exact div_nonneg (NonemptyInterval.norm_nonneg (L x)) (norm_nonneg x))

@[simp]
theorem ghOpNorm_zero (Y : Type*) [SeminormedAddCommGroup Y] :
    ghOpNorm (fun _ : Y ↦ (0 : NonemptyInterval ℝ)) = 0 :=
  le_antisymm (Real.sSup_le (by
    rintro _ ⟨_, _, rfl⟩; dsimp only; rw [NonemptyInterval.norm_zero, zero_div]) le_rfl)
    (ghOpNorm_nonneg _)

/-- Pointwise operator-norm bound `‖L x‖ ≤ ghOpNorm L * ‖x‖` for bounded linear IVFs. -/
theorem norm_apply_le_ghOpNorm_mul_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsBoundedLinearIVF L) (x : Y) :
    ‖L x‖ ≤ ghOpNorm L * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hL.1.map_zero]
  · rcases hL.2 with ⟨K, hK, hb⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp
      (le_csSup (bddAbove_quotient_set_of_bound hK.le hb) ⟨x, hx, rfl⟩)

/-- Least-upper-bound property of `ghOpNorm`. -/
theorem ghOpNorm_le_of_bound {Y : Type*} [NormedAddCommGroup Y]
    {L : Y → NonemptyInterval ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x : Y, ‖L x‖ ≤ C * ‖x‖) :
    ghOpNorm L ≤ C :=
  Real.sSup_le (by
    rintro _ ⟨x, hx : x ≠ 0, rfl⟩; exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (hb x)) hC

/-- Definiteness of `ghOpNorm` on `gH`-continuous linear interval-valued functions:
`ghOpNorm L = 0 ↔ ∀ x, L x = 0`. -/
theorem ghOpNorm_eq_zero_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsGHContinuousLinearIVF L) :
    ghOpNorm L = 0 ↔ ∀ x : Y, L x = 0 := by
  refine ⟨fun h0 x ↦ ?_, fun hzero ↦ by rw [funext hzero, ghOpNorm_zero]⟩
  have hle := norm_apply_le_ghOpNorm_mul_norm hL.isBoundedLinearIVF x
  rw [h0, zero_mul] at hle
  exact NonemptyInterval.norm_eq_zero.mp (le_antisymm hle (NonemptyInterval.norm_nonneg _))

/-- Absolute homogeneity of `ghOpNorm` on `gH`-continuous linear interval-valued functions. -/
theorem ghOpNorm_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (c : ℝ) (hL : IsGHContinuousLinearIVF L) :
    ghOpNorm (fun x ↦ c • L x) = |c| * ghOpNorm L := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [ghOpNorm_zero]
  · refine le_antisymm
      (ghOpNorm_le_of_bound (mul_nonneg (abs_nonneg c) (ghOpNorm_nonneg L)) fun x ↦ by
        rw [NonemptyInterval.norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_ghOpNorm_mul_norm hL.isBoundedLinearIVF x)
          (abs_nonneg c)) ?_
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hinv := ghOpNorm_le_of_bound (L := L) (C := |c|⁻¹ * ghOpNorm (fun x ↦ c • L x))
      (mul_nonneg (inv_nonneg.mpr hpos.le) (ghOpNorm_nonneg _)) fun x ↦ by
        have h1 := norm_apply_le_ghOpNorm_mul_norm (hL.smul c).isBoundedLinearIVF x
        rw [NonemptyInterval.norm_smul] at h1
        calc ‖L x‖ = |c|⁻¹ * (|c| * ‖L x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ |c|⁻¹ * (ghOpNorm (fun y ↦ c • L y) * ‖x‖) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
          _ = (|c|⁻¹ * ghOpNorm (fun y ↦ c • L y)) * ‖x‖ := by ring
    exact (mul_le_mul_of_nonneg_left hinv hpos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

private lemma norm_interval_add_le (a b : NonemptyInterval ℝ) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [norm_eq]
  exact max_le
    ((abs_add_le a.fst b.fst).trans (add_le_add (abs_fst_le_norm a) (abs_fst_le_norm b)))
    ((abs_add_le a.snd b.snd).trans (add_le_add (abs_snd_le_norm a) (abs_snd_le_norm b)))

/-- Subadditivity (triangle inequality) of `ghOpNorm` for `gH`-continuous linear interval-valued
functions. -/
theorem ghOpNorm_add_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L₁ L₂ : Y → NonemptyInterval ℝ}
    (hL₁ : IsGHContinuousLinearIVF L₁) (hL₂ : IsGHContinuousLinearIVF L₂) :
    ghOpNorm (fun x ↦ L₁ x + L₂ x) ≤ ghOpNorm L₁ + ghOpNorm L₂ :=
  ghOpNorm_le_of_bound (add_nonneg (ghOpNorm_nonneg L₁) (ghOpNorm_nonneg L₂)) fun x ↦
    (norm_interval_add_le (L₁ x) (L₂ x)).trans
      ((add_le_add (norm_apply_le_ghOpNorm_mul_norm hL₁.isBoundedLinearIVF x)
        (norm_apply_le_ghOpNorm_mul_norm hL₂.isBoundedLinearIVF x)).trans_eq
        (add_mul _ _ _).symm)

/-- Dominance-to-norm bound for linear interval-valued functions: if `L` is a linear
interval-valued function on `Y` satisfying `L x ≼ ‖x‖ • C` for all `x : Y`, then
`‖L x‖ ≤ ‖C‖ * ‖x‖` for all `x : Y`. -/
theorem norm_le_of_compLe_smul {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) {C : NonemptyInterval ℝ}
    (hdom : ∀ x : Y, compLe (L x) (‖x‖ • C)) (x : Y) : ‖L x‖ ≤ ‖C‖ * ‖x‖ := by
  have h1 := hdom x
  have h2 := hdom (-x)
  rw [_root_.norm_neg, hL.map_neg] at h2
  have h2' : compLe ((-1 : ℝ) • (‖x‖ • C)) (L x) := by
    simpa [← mul_smul_real] using compLe_smul_of_nonpos (c := -1) (by norm_num) h2
  rw [smul_of_nonneg (norm_nonneg x)] at h1 h2'
  rw [smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at h2'
  rcases (compLe_def _ _).mp h1 with ⟨hub1, hub2⟩
  rcases (compLe_def _ _).mp h2' with ⟨hlb1, hlb2⟩
  change (L x).fst ≤ ‖x‖ * C.fst at hub1
  change (L x).snd ≤ ‖x‖ * C.snd at hub2
  change (-1 : ℝ) * (‖x‖ * C.snd) ≤ (L x).fst at hlb1
  change (-1 : ℝ) * (‖x‖ * C.fst) ≤ (L x).snd at hlb2
  have hc1 := (le_abs_self _).trans (abs_fst_le_norm C)
  have hc2 := (le_abs_self _).trans (abs_snd_le_norm C)
  have hnc1 := neg_le_of_abs_le (abs_fst_le_norm C)
  have hnc2 := neg_le_of_abs_le (abs_snd_le_norm C)
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  rw [norm_eq]
  exact max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

/-- Operator-norm corollary of `norm_le_of_compLe_smul`. -/
theorem ghOpNorm_le_norm_of_compLe_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → NonemptyInterval ℝ} (hL : IsLinearIVF L) {C : NonemptyInterval ℝ}
    (hdom : ∀ x : Y, compLe (L x) (‖x‖ • C)) : ghOpNorm L ≤ ‖C‖ :=
  ghOpNorm_le_of_bound (NonemptyInterval.norm_nonneg C) (norm_le_of_compLe_smul hL hdom)


end Papers.arxiv_2104_07497
