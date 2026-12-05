module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2103.04790`

This module formalizes concrete counterexamples on canonical carriers, under standard Lean
axioms, establishing that three compiled statements in Yining Gu and Yanjun Wang,
*Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric*
(`arXiv:2103.04790`), require strengthened hypotheses or corrected bounds:

1. `Papers.«arxiv-2103.04790».lemma3_nonconvex_counterexample`:
   Counterexample to Lemma 3 (`\label{66}`, `Manuscript.tex` lines 230–234), which quotes the
   stochastic min-max theorem of Shapiro–Kleywegt for a "not necessarily convex" weakly compact
   set `𝒜` of probability measures without taking `conv(𝒜)` on the right-hand side. On
   `Ξ = [0, 1]`, `T = [-1, 1]`, `V = ℝ`, `φ(t, ξ) = t (1 - 2 ξ)`, and `𝒜 = {δ₀, δ₁}`, every
   stated hypothesis holds, yet `inf_{t ∈ T} sup_{P ∈ 𝒜} E_P[φ(t, ξ)] = 0` while
   `sup_{P ∈ 𝒜} inf_{t ∈ T} E_P[φ(t, ξ)] = -1`.

2. `Papers.«arxiv-2103.04790».corollary2_counterexample`:
   Counterexample to Corollary 2 (`\label{6}`, `Manuscript.tex` lines 361–363), which asserts
   that compactness of `S` together with `[T] = T(x)` for all `x ∈ Z_{C_2}` yields a uniform
   upper bound `M ∈ ℝ_{++}^T` on `α_t`. On `n = m = T = N = 1`, `S = Ξ = [0, 1]`, `ζ = 0`,
   `δ = 1/4`, `ε = 1/2`, and `f(x, ξ) = x (1 - 2 ξ)`, all standing assumptions `(A1)`–`(A3)`
   and the local hypotheses hold (`Z_{C_2} = (0, ∞)` and `activeIdx Ξ f x = Set.univ` on
   `Z_{C_2}`), yet every feasible `α` satisfies `α 0 ≥ 1 / (2 * x 0)` on `S ∩ Z_{C_2} = (0, 1]`,
   refuting even the existential upper-bound claim.

3. `Papers.«arxiv-2103.04790».example1_and_example2_counterexample`:
   Counterexample to the upper-bound formula `M_t = ε / (δ * γ)` of Example 1
   (`Manuscript.tex` lines 603–606) and its specialization `M_t = ε / δ` in the binary DRMKP
   MISOCP reformulation of Example 2 (`Manuscript.tex` lines 700–720). On a concrete two-knapsack
   binary DRMKP instance (`n = 1`, `T = 2`, `m = 2`, `N = 1`, Euclidean `L²` norm, `Ξ = ℝ²`,
   `ζ = (1, 1)`, `δ = 1`, `ε = 1/20`, `b = (1, 1)`), the formula gives `γ = 1` and
   `M_stated = 1/20`, which excludes `0 ∈ S ∩ Z_{C_2}` from `S ∩ Ẑ_{C_2}` because `A^t 0 = 0`
   leaves `α_t` unconstrained by (29c). Using the repaired bound
   `M_rep t = max (ε / (δ * γ t)) (1 / b t) = 1` restores `S ∩ Ẑ_{C_2} = S ∩ Z_{C_2} = {0}`.

## Main declarations

- `Papers.«arxiv-2103.04790».lemma3_nonconvex_counterexample`
- `Papers.«arxiv-2103.04790».corollary2_counterexample`
- `Papers.«arxiv-2103.04790».example1_and_example2_counterexample`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 3, Lemma 3 (`\label{66}`, lines 230–234): `lemma3_nonconvex_counterexample`.
- Section 3, Corollary 2 (`\label{6}`, lines 361–363): `corollary2_counterexample`.
- Section 3, Example 1 (lines 603–606) and Section 4.2, Example 2 (lines 700–720):
  `example1_and_example2_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open MeasureTheory Set
open scoped Matrix

/-! ### Section 1: Nonconvex ambiguity set counterexample (Lemma 3) -/

section Lemma3Counterexample

private def l3Dirac0 : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (0 : ℝ), inferInstance⟩

private def l3Dirac1 : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (1 : ℝ), inferInstance⟩

private def l3Ambiguity : Set (ProbabilityMeasure ℝ) :=
  {l3Dirac0, l3Dirac1}

private def l3Phi (t ξ : ℝ) : ℝ :=
  t * (1 - 2 * ξ)

private lemma l3Integral_dirac0 (t : ℝ) :
    ∫ ξ, l3Phi t ξ ∂(l3Dirac0 : Measure ℝ) = t := by
  change ∫ ξ, t * (1 - 2 * ξ) ∂Measure.dirac (0 : ℝ) = t
  rw [integral_dirac]
  ring

private lemma l3Integral_dirac1 (t : ℝ) :
    ∫ ξ, l3Phi t ξ ∂(l3Dirac1 : Measure ℝ) = -t := by
  change ∫ ξ, t * (1 - 2 * ξ) ∂Measure.dirac (1 : ℝ) = -t
  rw [integral_dirac]
  ring

private lemma l3Sup_eq_abs (t : ℝ) :
    sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' l3Ambiguity) =
      |t| := by
  have himg :
      (fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' l3Ambiguity =
        {t, -t} := by
    simp only [l3Ambiguity, Set.image_insert_eq, Set.image_singleton,
      l3Integral_dirac0, l3Integral_dirac1]
  rw [himg, csSup_pair, abs_eq_max_neg]

private lemma l3Inf_dirac0 :
    sInf ((fun t ↦ ∫ ξ, l3Phi t ξ ∂(l3Dirac0 : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1) = -1 := by
  have himg :
      (fun t ↦ ∫ ξ, l3Phi t ξ ∂(l3Dirac0 : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1 =
        Set.Icc (-1 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, l3Integral_dirac0, exists_eq_right]
  rw [himg, csInf_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma l3Inf_dirac1 :
    sInf ((fun t ↦ ∫ ξ, l3Phi t ξ ∂(l3Dirac1 : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1) = -1 := by
  have himg :
      (fun t ↦ ∫ ξ, l3Phi t ξ ∂(l3Dirac1 : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1 =
        Set.Icc (-1 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, l3Integral_dirac1, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg, csInf_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Counterexample showing that the stochastic min-max equality fails without convexity of the
ambiguity set of probability measures (or replacing the ambiguity set by its convex hull on the
right-hand side). All topological, convexity, integrability, boundedness, semicontinuity, and
minimizer attainment hypotheses are satisfied by `Ξ = [0, 1]`, `T = [-1, 1]`, `V = ℝ`,
`𝒜 = {δ₀, δ₁}`, `φ(t, ξ) = t (1 - 2 ξ)`, and `tBar = 0`, yet the minimax value is `0` while
the maximin value is `-1`. -/
theorem lemma3_nonconvex_counterexample :
    ∃ (Ξ T V : Set ℝ) (A : Set (ProbabilityMeasure ℝ)) (φ : ℝ → ℝ → ℝ) (tBar : ℝ),
      Ξ.Nonempty ∧ IsClosed Ξ ∧ Convex ℝ Ξ ∧
      A.Nonempty ∧ IsCompact A ∧ (∀ P ∈ A, (P : Measure ℝ) Ξᶜ = 0) ∧
      IsClosed T ∧ Convex ℝ T ∧
      Convex ℝ V ∧ V ∈ nhdsSet T ∧
      (∀ t ∈ V, Measurable (φ t) ∧
        (∀ P ∈ A, Integrable (φ t) (P : Measure ℝ)) ∧
        BddAbove ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' A)) ∧
      (∀ ξ ∈ Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ)) ∧
      tBar ∈ T ∧
      (∀ t ∈ T,
        sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure ℝ)) '' A) ≤
          sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' A)) ∧
      (∀ t ∈ V, Bornology.IsBounded (φ t '' Ξ) ∧ UpperSemicontinuousOn (φ t) Ξ) ∧
      Bornology.IsBounded (φ tBar '' Ξ) ∧ ContinuousOn (φ tBar) Ξ ∧
      sInf ((fun t ↦
        sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' A)) '' T) = 0 ∧
      sSup ((fun P : ProbabilityMeasure ℝ ↦
        sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' T)) '' A) = -1 ∧
      sInf ((fun t ↦
        sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' A)) '' T) ≠
      sSup ((fun P : ProbabilityMeasure ℝ ↦
        sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure ℝ)) '' T)) '' A) := by
  refine ⟨Set.Icc (0 : ℝ) 1, Set.Icc (-1 : ℝ) 1, Set.univ, l3Ambiguity, l3Phi, 0, ?_⟩
  have hΞ_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hΞ_cl : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
  have hΞ_cvx : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hA_ne : l3Ambiguity.Nonempty := ⟨l3Dirac0, by simp [l3Ambiguity]⟩
  have hA_fin : l3Ambiguity.Finite :=
    (Set.finite_singleton l3Dirac1).insert l3Dirac0
  have hA_cpt : IsCompact l3Ambiguity := hA_fin.isCompact
  have hA_supp : ∀ P ∈ l3Ambiguity, (P : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro P hP
    rcases hP with rfl | rfl
    · change Measure.dirac (0 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' _ isClosed_Icc.isOpen_compl.measurableSet]
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      simp [h0]
    · change Measure.dirac (1 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' _ isClosed_Icc.isOpen_compl.measurableSet]
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      simp [h1]
  have hT_cl : IsClosed (Set.Icc (-1 : ℝ) 1) := isClosed_Icc
  have hT_cvx : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hV_cvx : Convex ℝ (Set.univ : Set ℝ) := convex_univ
  have hV_nhds : (Set.univ : Set ℝ) ∈ nhdsSet (Set.Icc (-1 : ℝ) 1) := Filter.univ_mem
  have hphi_cont : ∀ t : ℝ, Continuous (l3Phi t) := fun t ↦
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
  have hV_prop : ∀ t ∈ (Set.univ : Set ℝ), Measurable (l3Phi t) ∧
      (∀ P ∈ l3Ambiguity, Integrable (l3Phi t) (P : Measure ℝ)) ∧
      BddAbove ((fun P : ProbabilityMeasure ℝ ↦
        ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' l3Ambiguity) := by
    intro t _
    refine ⟨(hphi_cont t).measurable, ?_, ?_⟩
    · intro P hP
      rcases hP with rfl | rfl
      · exact integrable_dirac (by simp)
      · exact integrable_dirac (by simp)
    · exact (hA_fin.image _).bddAbove
  have hcvx_t : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (fun t ↦ l3Phi t ξ) := by
    intro ξ _
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [l3Phi, smul_eq_mul]
    linarith
  have htBar_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have htBar_min : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      sSup ((fun P : ProbabilityMeasure ℝ ↦
        ∫ ξ, l3Phi 0 ξ ∂(P : Measure ℝ)) '' l3Ambiguity) ≤
      sSup ((fun P : ProbabilityMeasure ℝ ↦
        ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' l3Ambiguity) := by
    intro t _
    rw [l3Sup_eq_abs, l3Sup_eq_abs, abs_zero]
    exact abs_nonneg t
  have hbdd_usc : ∀ t ∈ (Set.univ : Set ℝ),
      Bornology.IsBounded (l3Phi t '' Set.Icc (0 : ℝ) 1) ∧
      UpperSemicontinuousOn (l3Phi t) (Set.Icc (0 : ℝ) 1) := by
    intro t _
    refine ⟨(isCompact_Icc.image (hphi_cont t)).isBounded,
      (hphi_cont t).continuousOn.upperSemicontinuousOn⟩
  have hLHS :
      sInf ((fun t ↦
        sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' l3Ambiguity)) '' Set.Icc (-1 : ℝ) 1) = 0 := by
    apply le_antisymm
    · refine csInf_le ?_ ⟨0, htBar_mem, by dsimp only; rw [l3Sup_eq_abs, abs_zero]⟩
      refine ⟨0, ?_⟩
      rintro y ⟨t, _, rfl⟩
      dsimp only
      rw [l3Sup_eq_abs]
      exact abs_nonneg t
    · refine le_csInf ⟨0, 0, htBar_mem, by dsimp only; rw [l3Sup_eq_abs, abs_zero]⟩ ?_
      rintro y ⟨t, _, rfl⟩
      dsimp only
      rw [l3Sup_eq_abs]
      exact abs_nonneg t
  have hRHS :
      sSup ((fun P : ProbabilityMeasure ℝ ↦
        sInf ((fun t ↦ ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1)) ''
          l3Ambiguity) = -1 := by
    have himg :
        (fun P : ProbabilityMeasure ℝ ↦
          sInf ((fun t ↦ ∫ ξ, l3Phi t ξ ∂(P : Measure ℝ)) '' Set.Icc (-1 : ℝ) 1)) ''
            l3Ambiguity = {-1} := by
      simp only [l3Ambiguity, Set.image_insert_eq, Set.image_singleton,
        l3Inf_dirac0, l3Inf_dirac1, Set.pair_eq_singleton]
    rw [himg, csSup_singleton]
  refine ⟨hΞ_ne, hΞ_cl, hΞ_cvx, hA_ne, hA_cpt, hA_supp, hT_cl, hT_cvx, hV_cvx, hV_nhds,
    hV_prop, hcvx_t, htBar_mem, htBar_min, hbdd_usc,
    (isCompact_Icc.image (hphi_cont 0)).isBounded, (hphi_cont 0).continuousOn,
    hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end Lemma3Counterexample

/-! ### Section 2: Unbounded scaling counterexample (Corollary 2) -/

section Corollary2Counterexample

private abbrev c2Equiv : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) :=
  (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

private def c2Set : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

private def c2Constraint : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  fun _ x ξ ↦ x 0 * (1 - 2 * ξ 0)

private lemma c2DualNorm_eq (z : Fin 1 → ℝ) : dualNorm c2Equiv z = |z 0| := by
  apply le_antisymm
  · rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg (z 0)) fun v ↦ ?_
    rw [Optimization.coordDotFunctional_apply]
    have hdot : z ⬝ᵥ c2Equiv v = z 0 * v := by
      simp [dotProduct, c2Equiv]
    rw [hdot, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  · have h := abs_dotProduct_le_dualNorm_mul c2Equiv z (1 : ℝ)
    have hdot : z ⬝ᵥ c2Equiv (1 : ℝ) = z 0 := by
      simp [dotProduct, c2Equiv]
    rw [hdot, norm_one, mul_one] at h
    exact h

private lemma c2_mem_Z_C2_iff (x : Fin 1 → ℝ) :
    x ∈ Z_C2 c2Equiv c2Set (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) (1 / 4)
      c2Constraint (1 / 2) ↔ 0 < x 0 := by
  rw [mem_Z_C2_iff]
  constructor
  · rintro ⟨lam, s, z, α, hfeas⟩
    rw [isZC2Feasible_iff] at hfeas
    rcases hfeas with ⟨h14a, h14b, _, hlam, hα, _⟩
    have h0b := (G_f_add_coe_le_zero_iff.mp (h14b 0 0)) 0 (by simp [c2Set])
    have hdot0 : z 0 0 ⬝ᵥ (0 : Fin 1 → ℝ) = 0 := by simp [dotProduct]
    have hdot0' : z 0 0 ⬝ᵥ (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by simp [dotProduct]
    simp only [hdot0, hdot0', c2Constraint, Pi.zero_apply, mul_zero, sub_zero, mul_one] at h0b
    have hs1 : 1 - α 0 * x 0 ≤ s 0 := by linarith
    have h14a' : lam * (1 / 4) + s 0 ≤ 1 / 2 := by
      simpa [Fin.sum_univ_one] using h14a
    by_contra hxle
    push Not at hxle
    have hprod : α 0 * x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hα 0) hxle
    linarith
  · intro hx
    refine ⟨2, fun _ ↦ 0, fun _ _ _ ↦ -2, fun _ ↦ 1 / x 0, ?_⟩
    rw [isZC2Feasible_iff]
    refine ⟨?_, ?_, ?_, by norm_num, ?_, fun _ ↦ le_refl 0⟩
    · simp
      norm_num
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      have hxne : x 0 ≠ 0 := hx.ne'
      simp only [dotProduct, Fin.sum_univ_one, c2Constraint, mul_zero, sub_zero]
      have hmul : 1 / x 0 * (x 0 * (1 - 2 * ξ 0)) = 1 - 2 * ξ 0 := by
        field_simp [hxne]
      linarith
    · intro i t
      rw [c2DualNorm_eq]
      norm_num
    · intro t
      exact div_nonneg zero_le_one hx.le

private lemma c2_alpha_lower_bound {x : Fin 1 → ℝ} {lam : ℝ} {s : Fin 1 → ℝ}
    {z : Fin 1 → Fin 1 → Fin 1 → ℝ} {α : Fin 1 → ℝ}
    (hx : 0 < x 0)
    (hfeas : IsZC2Feasible c2Equiv c2Set (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) (1 / 4)
      c2Constraint (1 / 2) x lam s z α) :
    1 / (2 * x 0) ≤ α 0 := by
  rw [isZC2Feasible_iff] at hfeas
  rcases hfeas with ⟨h14a, h14b, _, hlam, _, _⟩
  have h0b := (G_f_add_coe_le_zero_iff.mp (h14b 0 0)) 0 (by simp [c2Set])
  have hdot0 : z 0 0 ⬝ᵥ (0 : Fin 1 → ℝ) = 0 := by simp [dotProduct]
  have hdot0' : z 0 0 ⬝ᵥ (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by simp [dotProduct]
  simp only [hdot0, hdot0', c2Constraint, Pi.zero_apply, mul_zero, sub_zero, mul_one] at h0b
  have h14a' : lam * (1 / 4) + s 0 ≤ 1 / 2 := by
    simpa [Fin.sum_univ_one] using h14a
  have hprod : 1 / 2 ≤ α 0 * x 0 := by linarith
  have h2x : 0 < 2 * x 0 := by linarith
  rw [div_le_iff₀ h2x]
  linarith

/-- Counterexample showing that compactness of `S` together with full activity of all uncertain
constraints on `Z_{C_2}` does not guarantee a uniform upper bound `M` on the scaling variables `α`
over `S ∩ Z_{C_2}`. All standing convexity, continuity, support, and parameter hypotheses hold,
yet `Z_{C_2} = {x | 0 < x 0}` and every feasible `α` satisfies `α 0 ≥ 1 / (2 * x 0)`, which is
unbounded as `x 0 → 0⁺` in `S ∩ Z_{C_2}`. Both the existential and universal upper-bound forms
fail. -/
theorem corollary2_counterexample :
    let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    ∃ (S Ξ : Set (Fin 1 → ℝ)) (ζ : Fin 1 → (Fin 1 → ℝ)) (δ ε : ℝ)
      (f : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ),
      IsCompact S ∧ S.Nonempty ∧
      Ξ.Nonempty ∧ IsClosed Ξ ∧ Convex ℝ Ξ ∧
      (∀ i, ζ i ∈ Ξ) ∧ 0 < δ ∧ 0 < ε ∧ ε < 1 ∧
      (∀ t x, ConvexOn ℝ Ξ (f t x) ∧ Continuous (f t x)) ∧
      (∀ t ξ, ConcaveOn ℝ Set.univ (fun x ↦ f t x ξ) ∧ Continuous (fun x ↦ f t x ξ)) ∧
      Z_C2 e Ξ ζ δ f ε = {x : Fin 1 → ℝ | 0 < x 0} ∧
      (S ∩ Z_C2 e Ξ ζ δ f ε).Nonempty ∧
      (∀ x ∈ Z_C2 e Ξ ζ δ f ε, activeIdx Ξ f x = Set.univ) ∧
      (¬ ∃ M : Fin 1 → ℝ, ∀ x ∈ S ∩ Z_C2 e Ξ ζ δ f ε,
        ∃ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α ∧ ∀ t, α t ≤ M t) ∧
      (¬ ∃ M : Fin 1 → ℝ, (∀ t, 0 < M t) ∧ ∀ x ∈ S ∩ Z_C2 e Ξ ζ δ f ε,
        ∀ lam s z α, IsZC2Feasible e Ξ ζ δ f ε x lam s z α → ∀ t, α t ≤ M t) := by
  dsimp only
  refine ⟨c2Set, c2Set, fun _ _ ↦ 0, 1 / 4, 1 / 2, c2Constraint, ?_⟩
  have hS_eq : c2Set = (fun r : ℝ ↦ (fun _ : Fin 1 ↦ r)) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [c2Set, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      ext k
      fin_cases k
      rfl
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hS_cpt : IsCompact c2Set := by
    rw [hS_eq]
    exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)
  have hS_ne : c2Set.Nonempty := ⟨0, by simp [c2Set]⟩
  have hΞ_cl : IsClosed c2Set := isClosed_Icc.preimage (continuous_apply 0)
  have hΞ_cvx : Convex ℝ c2Set := by
    intro x hx y hy a b ha hb hab
    simp only [c2Set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hζ_mem : ∀ i : Fin 1, (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ c2Set := by
    intro _
    simp [c2Set]
  have hA1_xi : ∀ t x, ConvexOn ℝ c2Set (c2Constraint t x) ∧ Continuous (c2Constraint t x) := by
    intro t x
    refine ⟨⟨hΞ_cvx, fun ξ₁ _ ξ₂ _ a b _ _ hab ↦ ?_⟩, ?_⟩
    · simp only [c2Constraint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : x 0 * (1 - 2 * (a * ξ₁ 0 + b * ξ₂ 0)) =
          a * (x 0 * (1 - 2 * ξ₁ 0)) + b * (x 0 * (1 - 2 * ξ₂ 0)) := by
        have h1 : (1 : ℝ) = a + b := hab.symm
        calc
          x 0 * (1 - 2 * (a * ξ₁ 0 + b * ξ₂ 0))
              = x 0 * ((a + b) - 2 * (a * ξ₁ 0 + b * ξ₂ 0)) := by rw [← h1]
          _ = a * (x 0 * (1 - 2 * ξ₁ 0)) + b * (x 0 * (1 - 2 * ξ₂ 0)) := by ring
      exact hlin.le
    · exact continuous_const.mul
        (continuous_const.sub (continuous_const.mul (continuous_apply 0)))
  have hA1_x : ∀ t ξ, ConcaveOn ℝ Set.univ (fun x ↦ c2Constraint t x ξ) ∧
      Continuous (fun x ↦ c2Constraint t x ξ) := by
    intro t ξ
    refine ⟨⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩, ?_⟩
    · simp only [c2Constraint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · exact (continuous_apply 0).mul continuous_const
  let ζ0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hZC2_eq :
      Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2) =
        {x : Fin 1 → ℝ | 0 < x 0} := by
    ext x
    exact c2_mem_Z_C2_iff x
  have hInter_ne :
      (c2Set ∩ Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2)).Nonempty := by
    refine ⟨fun _ ↦ 1, by simp [c2Set], ?_⟩
    rw [hZC2_eq]
    simp
  have hActive :
      ∀ x ∈ Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2),
        activeIdx c2Set c2Constraint x = Set.univ := by
    intro x hx
    rw [hZC2_eq] at hx
    ext t
    simp only [mem_activeIdx_iff, Set.mem_univ, iff_true]
    refine ⟨fun _ ↦ 1, by simp [c2Set], ?_⟩
    simp only [c2Constraint]
    linarith [show (0 : ℝ) < x 0 from hx]
  have hRefuteExist :
      ¬ ∃ M : Fin 1 → ℝ,
        ∀ x ∈ c2Set ∩ Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2),
          ∃ lam s z α,
            IsZC2Feasible c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2)
              x lam s z α ∧ ∀ t, α t ≤ M t := by
    rintro ⟨M, hM⟩
    set K : ℝ := max (M 0) 0 + 1
    have hK_ge1 : 1 ≤ K := by
      have : 0 ≤ max (M 0) 0 := le_max_right _ _
      linarith
    have hK_pos : 0 < K := by linarith
    have hK_gt : M 0 < K := by
      have : M 0 ≤ max (M 0) 0 := le_max_left _ _
      linarith
    let x : Fin 1 → ℝ := fun _ ↦ 1 / (2 * K)
    have hx_pos : 0 < x 0 := by
      dsimp only [x]
      positivity
    have hx_le1 : x 0 ≤ 1 := by
      dsimp only [x]
      rw [div_le_one (by linarith)]
      linarith
    have hx_mem : x ∈ c2Set ∩ Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2) := by
      refine ⟨⟨hx_pos.le, hx_le1⟩, ?_⟩
      rw [hZC2_eq]
      exact hx_pos
    rcases hM x hx_mem with ⟨lam, s, z, α, hfeas, hα_le⟩
    have hlb : 1 / (2 * x 0) ≤ α 0 := c2_alpha_lower_bound hx_pos hfeas
    have hinv : 1 / (2 * x 0) = K := by
      dsimp only [x]
      field_simp [hK_pos.ne']
    rw [hinv] at hlb
    linarith [hα_le 0]
  have hRefuteUniv :
      ¬ ∃ M : Fin 1 → ℝ, (∀ t, 0 < M t) ∧
        ∀ x ∈ c2Set ∩ Z_C2 c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2),
          ∀ lam s z α,
            IsZC2Feasible c2Equiv c2Set ζ0 (1 / 4) c2Constraint (1 / 2)
              x lam s z α → ∀ t, α t ≤ M t := by
    rintro ⟨M, _, hM⟩
    apply hRefuteExist
    refine ⟨M, fun x hx ↦ ?_⟩
    rcases mem_Z_C2_iff.mp hx.2 with ⟨lam, s, z, α, hfeas⟩
    exact ⟨lam, s, z, α, hfeas, hM x hx lam s z α hfeas⟩
  exact ⟨hS_cpt, hS_ne, hS_ne, hΞ_cl, hΞ_cvx, hζ_mem, by norm_num, by norm_num, by norm_num,
    hA1_xi, hA1_x, hZC2_eq, hInter_ne, hActive, hRefuteExist, hRefuteUniv⟩

end Corollary2Counterexample

/-! ### Section 3: Zero-coefficient bound counterexample (Examples 1 and 2) -/

section Examples1And2Counterexample

private abbrev drmkpEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)

private def drmkpA : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => Matrix.of ![![-1], ![0]]
  | 1 => Matrix.of ![![0], ![-1]]

private def drmkpS : Set (Fin 1 → ℝ) :=
  {x | ∀ r, x r = 0 ∨ x r = 1}

private def drmkpZeta : Fin 1 → (Fin 2 → ℝ) :=
  fun _ _ ↦ 1

private def drmkpB : Fin 2 → ℝ :=
  fun _ ↦ 1

private lemma drmkpConstraint_apply (t : Fin 2) (x : Fin 1 → ℝ) (ξ : Fin 2 → ℝ) :
    affineConstraint drmkpA 0 0 drmkpB t x ξ = drmkpB t - ξ t * x 0 := by
  fin_cases t
  · simp [affineConstraint_apply, drmkpA, drmkpB, dotProduct, Fin.sum_univ_two]
    ring
  · simp [affineConstraint_apply, drmkpA, drmkpB, dotProduct, Fin.sum_univ_two]
    ring

private lemma drmkpDualNorm_A_one (t : Fin 2) :
    dualNorm drmkpEquiv (drmkpA t *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) + (0 : Fin 2 → ℝ)) = 1 := by
  set v : Fin 2 → ℝ := drmkpA t *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) + (0 : Fin 2 → ℝ)
  have hv_coord : ∀ k : Fin 2, v k = if k = t then -1 else 0 := by
    intro k
    fin_cases t <;> fin_cases k <;> simp [v, drmkpA, dotProduct]
  have hv_dot : ∀ w : EuclideanSpace ℝ (Fin 2), v ⬝ᵥ drmkpEquiv w = -w t := by
    intro w
    fin_cases t <;>
      simp [dotProduct, hv_coord, drmkpEquiv]
  apply le_antisymm
  · rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [Optimization.coordDotFunctional_apply, hv_dot, Real.norm_eq_abs, abs_neg, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w t
  · have h := abs_dotProduct_le_dualNorm_mul drmkpEquiv v (drmkpEquiv.symm v)
    have hnorm : ‖drmkpEquiv.symm v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      fin_cases t <;>
        simp [hv_coord, drmkpEquiv]
    have hself : v ⬝ᵥ drmkpEquiv (drmkpEquiv.symm v) = 1 := by
      rw [LinearEquiv.apply_symm_apply]
      fin_cases t <;>
        simp [dotProduct, hv_coord]
    rw [hself, hnorm, abs_one, mul_one] at h
    exact h

private lemma drmkpGamma_isLeast (t : Fin 2) :
    IsLeast
      {r : ℝ | ∃ x ∈ drmkpS,
        drmkpA t *ᵥ x + (0 : Fin 2 → ℝ) ≠ 0 ∧
        r = dualNorm drmkpEquiv (drmkpA t *ᵥ x + (0 : Fin 2 → ℝ))}
      1 := by
  constructor
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, ?_, (drmkpDualNorm_A_one t).symm⟩
    intro hzero
    have h1 := drmkpDualNorm_A_one t
    rw [hzero, dualNorm_zero] at h1
    norm_num at h1
  · rintro r ⟨x, hxS, hne, rfl⟩
    rcases hxS 0 with hx0 | hx1
    · exfalso
      apply hne
      have hx_eq : x = 0 := by
        ext k
        fin_cases k
        exact hx0
      simp [hx_eq]
    · have hx_eq : x = fun _ ↦ 1 := by
        ext k
        fin_cases k
        exact hx1
      rw [hx_eq, drmkpDualNorm_A_one t]

private lemma drmkp_zero_mem_Z_C2 :
    (0 : Fin 1 → ℝ) ∈
      Z_C2 drmkpEquiv Set.univ drmkpZeta 1 (affineConstraint drmkpA 0 0 drmkpB) (1 / 20) := by
  rw [mem_Z_C2_iff]
  refine ⟨0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, ?_⟩
  rw [isZC2Feasible_iff]
  refine ⟨?_, ?_, ?_, le_refl 0, fun _ ↦ zero_le_one, fun _ ↦ le_refl 0⟩
  · norm_num
  · intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ _
    rw [drmkpConstraint_apply]
    simp [dotProduct, drmkpB]
  · intro i t
    simp

private lemma drmkp_one_notMem_Z_C2 :
    (fun _ : Fin 1 ↦ (1 : ℝ)) ∉
      Z_C2 drmkpEquiv Set.univ drmkpZeta 1 (affineConstraint drmkpA 0 0 drmkpB) (1 / 20) := by
  rw [mem_Z_C2_iff]
  rintro ⟨lam, s, z, α, hfeas⟩
  rw [isZC2Feasible_iff] at hfeas
  rcases hfeas with ⟨h14a, h14b, _, hlam, _, _⟩
  have hb := (G_f_add_coe_le_zero_iff.mp (h14b 0 0)) (drmkpZeta 0) (Set.mem_univ _)
  rw [drmkpConstraint_apply] at hb
  simp only [drmkpB, drmkpZeta, mul_one, sub_self, mul_zero, sub_zero] at hb
  have h14a' : lam * 1 + s 0 ≤ 1 / 20 := by
    simpa [Fin.sum_univ_one] using h14a
  linarith

private lemma drmkp_zero_notMem_Z_C2_hat_stated :
    (0 : Fin 1 → ℝ) ∉
      Z_C2_hat drmkpEquiv Set.univ drmkpZeta 1 drmkpA 0 0 drmkpB (fun _ ↦ 1 / 20) (1 / 20) := by
  rw [mem_Z_C2_hat_iff]
  rintro ⟨lam, s, z, α, y, hfeas⟩
  rw [isZC2HatFeasible_iff] at hfeas
  rcases hfeas with ⟨h28a, h28b, h28c, _, hlam, _, _⟩
  rcases h28c 0 0 with ⟨hy_nonneg, hy_le0, hα_sub, _⟩
  simp only [Pi.zero_apply, mul_zero, sub_zero, mul_one] at hy_le0 hα_sub
  have hy0 : y 0 = 0 := by
    ext r
    fin_cases r
    exact le_antisymm hy_le0 hy_nonneg
  have hα_le : α 0 ≤ 1 / 20 := by
    have : y 0 0 = 0 := congrFun hy0 0
    linarith
  have hb := (G_f_hat_add_coe_le_zero_iff.mp (h28b 0 0)) (drmkpZeta 0) (Set.mem_univ _)
  rw [f_hat_apply, hy0] at hb
  simp only [Matrix.mulVec_zero, Pi.zero_apply, smul_zero, add_zero, zero_dotProduct,
    drmkpB, one_mul] at hb
  have h28a' : lam * 1 + s 0 ≤ 1 / 20 := by
    simpa [Fin.sum_univ_one] using h28a
  linarith

private lemma drmkp_zero_mem_Z_C2_hat_repaired :
    (0 : Fin 1 → ℝ) ∈
      Z_C2_hat drmkpEquiv Set.univ drmkpZeta 1 drmkpA 0 0 drmkpB (fun _ ↦ 1) (1 / 20) := by
  rw [mem_Z_C2_hat_iff]
  refine ⟨0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, ?_⟩
  rw [isZC2HatFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, le_refl 0, fun _ ↦ zero_le_one, fun _ ↦ le_refl 0⟩
  · norm_num
  · intro i t
    rw [G_f_hat_add_coe_le_zero_iff]
    intro ξ _
    rw [f_hat_apply]
    simp [dotProduct, drmkpB]
  · intro r t
    norm_num
  · intro i t
    simp

private lemma drmkp_one_notMem_Z_C2_hat (M : Fin 2 → ℝ) :
    (fun _ : Fin 1 ↦ (1 : ℝ)) ∉
      Z_C2_hat drmkpEquiv Set.univ drmkpZeta 1 drmkpA 0 0 drmkpB M (1 / 20) := by
  rw [mem_Z_C2_hat_iff]
  rintro ⟨lam, s, z, α, y, hfeas⟩
  rw [isZC2HatFeasible_iff] at hfeas
  rcases hfeas with ⟨h28a, h28b, h28c, _, hlam, _, _⟩
  rcases h28c 0 0 with ⟨_, _, hα_le_y, hy_le_α⟩
  simp only [sub_self, mul_zero, sub_zero] at hα_le_y
  have hy_eq : y 0 0 = α 0 := le_antisymm hy_le_α hα_le_y
  have hb := (G_f_hat_add_coe_le_zero_iff.mp (h28b 0 0)) (drmkpZeta 0) (Set.mem_univ _)
  rw [f_hat_apply] at hb
  have hfhat : f_hat drmkpA 0 0 drmkpB 0 (α 0) (y 0) (drmkpZeta 0) = 0 := by
    rw [f_hat_apply]
    simp [drmkpA, drmkpB, drmkpZeta, dotProduct, Fin.sum_univ_two, hy_eq]
  rw [← f_hat_apply, hfhat] at hb
  have h28a' : lam * 1 + s 0 ≤ 1 / 20 := by
    simpa [Fin.sum_univ_one] using h28a
  linarith

/-- Counterexample showing that the upper-bound formula `M_t = ε / (δ * γ)` (specialized to
`M_t = ε / δ` for binary multidimensional knapsack instances) is insufficient when `A^t x + a^t`
vanishes at a feasible binary decision `x ∈ S`. On a concrete two-knapsack Euclidean binary
instance with `Ξ = ℝ²`, `δ = 1`, `ε = 1 / 20`, and `b_t = 1`, the minimum nonzero dual norm is
`γ = 1` so `M_stated = 1 / 20`, yet `0 ∈ S ∩ Z_{C_2}` while `0 ∉ Z_{C_2_hat}` under `M_stated`
(rendering `S ∩ Z_{C_2_hat} = ∅ ≠ {0} = S ∩ Z_{C_2}`). Enlarging the bound to
`M_rep t = max (ε / (δ * γ t)) (1 / b t) = 1` restores exactness `S ∩ Z_{C_2_hat} = S ∩ Z_{C_2}`.
-/
theorem example1_and_example2_counterexample :
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
    ∃ (S : Set (Fin 1 → ℝ)) (Ξ : Set (Fin 2 → ℝ)) (ζ : Fin 1 → (Fin 2 → ℝ))
      (δ ε : ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (a : Fin 2 → Fin 2 → ℝ)
      (bVec : Fin 2 → Fin 1 → ℝ) (b γ M_stated M_rep : Fin 2 → ℝ),
      Ξ = Set.univ ∧ (∀ i, ζ i ∈ Ξ) ∧ 0 < δ ∧ 0 < ε ∧ ε < 1 ∧ (∀ t, 0 < b t) ∧
      S = {x : Fin 1 → ℝ | ∀ r, x r = 0 ∨ x r = 1} ∧
      (∀ t x ξ, affineConstraint A a bVec b t x ξ = b t - ξ t * x 0) ∧
      (∀ t x, ConvexOn ℝ Ξ (affineConstraint A a bVec b t x) ∧
        Continuous (affineConstraint A a bVec b t x)) ∧
      (∀ t ξ, ConcaveOn ℝ Set.univ (fun x ↦ affineConstraint A a bVec b t x ξ) ∧
        Continuous (fun x ↦ affineConstraint A a bVec b t x ξ)) ∧
      (∀ t, IsLeast
        {r : ℝ | ∃ x ∈ S, A t *ᵥ x + a t ≠ 0 ∧ r = dualNorm e (A t *ᵥ x + a t)} (γ t)) ∧
      (∀ t, M_stated t = ε / (δ * γ t) ∧ M_stated t = ε / δ) ∧
      (∀ t, M_rep t = max (ε / (δ * γ t)) (1 / b t)) ∧
      (0 : Fin 1 → ℝ) ∈ S ∧
      (0 : Fin 1 → ℝ) ∈ Z_C2 e Ξ ζ δ (affineConstraint A a bVec b) ε ∧
      (0 : Fin 1 → ℝ) ∉ Z_C2_hat e Ξ ζ δ A a bVec b M_stated ε ∧
      S ∩ Z_C2_hat e Ξ ζ δ A a bVec b M_stated ε ≠
        S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a bVec b) ε ∧
      (0 : Fin 1 → ℝ) ∈ S ∩ Z_C2_hat e Ξ ζ δ A a bVec b M_rep ε ∧
      S ∩ Z_C2_hat e Ξ ζ δ A a bVec b M_rep ε =
        S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a bVec b) ε := by
  dsimp only
  refine ⟨drmkpS, Set.univ, drmkpZeta, 1, 1 / 20, drmkpA, 0, 0, drmkpB,
    fun _ ↦ 1, fun _ ↦ 1 / 20, fun _ ↦ 1, ?_⟩
  have hA1_xi : ∀ t x, ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ))
      (affineConstraint drmkpA 0 0 drmkpB t x) ∧
      Continuous (affineConstraint drmkpA 0 0 drmkpB t x) := by
    intro t x
    refine ⟨⟨convex_univ, fun ξ₁ _ ξ₂ _ u v _ _ huv ↦ ?_⟩, ?_⟩
    · simp only [drmkpConstraint_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (1 : ℝ) = u + v := huv.symm
      have hlin : drmkpB t - (u * ξ₁ t + v * ξ₂ t) * x 0 =
          u * (drmkpB t - ξ₁ t * x 0) + v * (drmkpB t - ξ₂ t * x 0) := by
        calc
          drmkpB t - (u * ξ₁ t + v * ξ₂ t) * x 0
              = (u + v) * drmkpB t - (u * ξ₁ t + v * ξ₂ t) * x 0 := by rw [← h1, one_mul]
          _ = u * (drmkpB t - ξ₁ t * x 0) + v * (drmkpB t - ξ₂ t * x 0) := by ring
      exact hlin.le
    · have hfun : affineConstraint drmkpA 0 0 drmkpB t x = fun ξ ↦ drmkpB t - ξ t * x 0 := by
        ext ξ
        exact drmkpConstraint_apply t x ξ
      rw [hfun]
      exact continuous_const.sub ((continuous_apply t).mul continuous_const)
  have hA1_x : ∀ t ξ, ConcaveOn ℝ Set.univ
      (fun x ↦ affineConstraint drmkpA 0 0 drmkpB t x ξ) ∧
      Continuous (fun x ↦ affineConstraint drmkpA 0 0 drmkpB t x ξ) := by
    intro t ξ
    refine ⟨⟨convex_univ, fun x₁ _ x₂ _ u v _ _ huv ↦ ?_⟩, ?_⟩
    · simp only [drmkpConstraint_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (1 : ℝ) = u + v := huv.symm
      have hlin : drmkpB t - ξ t * (u * x₁ 0 + v * x₂ 0) =
          u * (drmkpB t - ξ t * x₁ 0) + v * (drmkpB t - ξ t * x₂ 0) := by
        calc
          drmkpB t - ξ t * (u * x₁ 0 + v * x₂ 0)
              = (u + v) * drmkpB t - ξ t * (u * x₁ 0 + v * x₂ 0) := by rw [← h1, one_mul]
          _ = u * (drmkpB t - ξ t * x₁ 0) + v * (drmkpB t - ξ t * x₂ 0) := by ring
      exact hlin.ge
    · have hfun : (fun x ↦ affineConstraint drmkpA 0 0 drmkpB t x ξ) =
          fun x ↦ drmkpB t - ξ t * x 0 := by
        ext x
        exact drmkpConstraint_apply t x ξ
      rw [hfun]
      exact continuous_const.sub (continuous_const.mul (continuous_apply 0))
  have h0_mem_S : (0 : Fin 1 → ℝ) ∈ drmkpS := fun _ ↦ Or.inl rfl
  have hNe :
      drmkpS ∩ Z_C2_hat drmkpEquiv Set.univ drmkpZeta 1 drmkpA 0 0 drmkpB
        (fun _ ↦ 1 / 20) (1 / 20) ≠
      drmkpS ∩ Z_C2 drmkpEquiv Set.univ drmkpZeta 1
        (affineConstraint drmkpA 0 0 drmkpB) (1 / 20) := by
    intro heq
    have h0_in : (0 : Fin 1 → ℝ) ∈
        drmkpS ∩ Z_C2 drmkpEquiv Set.univ drmkpZeta 1
          (affineConstraint drmkpA 0 0 drmkpB) (1 / 20) :=
      ⟨h0_mem_S, drmkp_zero_mem_Z_C2⟩
    rw [← heq] at h0_in
    exact drmkp_zero_notMem_Z_C2_hat_stated h0_in.2
  have hRep_eq :
      drmkpS ∩ Z_C2_hat drmkpEquiv Set.univ drmkpZeta 1 drmkpA 0 0 drmkpB
        (fun _ ↦ 1) (1 / 20) =
      drmkpS ∩ Z_C2 drmkpEquiv Set.univ drmkpZeta 1
        (affineConstraint drmkpA 0 0 drmkpB) (1 / 20) := by
    ext x
    constructor
    · rintro ⟨hxS, hxHat⟩
      rcases hxS 0 with hx0 | hx1
      · have hx_eq : x = 0 := by
          ext k
          fin_cases k
          exact hx0
        subst hx_eq
        exact ⟨h0_mem_S, drmkp_zero_mem_Z_C2⟩
      · exfalso
        have hx_eq : x = fun _ ↦ 1 := by
          ext k
          fin_cases k
          exact hx1
        subst hx_eq
        exact drmkp_one_notMem_Z_C2_hat (fun _ ↦ 1) hxHat
    · rintro ⟨hxS, hxC2⟩
      rcases hxS 0 with hx0 | hx1
      · have hx_eq : x = 0 := by
          ext k
          fin_cases k
          exact hx0
        subst hx_eq
        exact ⟨h0_mem_S, drmkp_zero_mem_Z_C2_hat_repaired⟩
      · exfalso
        have hx_eq : x = fun _ ↦ 1 := by
          ext k
          fin_cases k
          exact hx1
        subst hx_eq
        exact drmkp_one_notMem_Z_C2 hxC2
  refine ⟨rfl, fun _ ↦ Set.mem_univ _, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num [drmkpB], rfl, drmkpConstraint_apply, hA1_xi, hA1_x,
    drmkpGamma_isLeast, fun _ ↦ by norm_num, fun _ ↦ by norm_num [drmkpB],
    h0_mem_S, drmkp_zero_mem_Z_C2, drmkp_zero_notMem_Z_C2_hat_stated, hNe,
    ⟨h0_mem_S, drmkp_zero_mem_Z_C2_hat_repaired⟩, hRep_eq⟩

end Examples1And2Counterexample

end Papers.arxiv_2103_04790
