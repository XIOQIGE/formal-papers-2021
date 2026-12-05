module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.Defs

/-!
# Conditional Gradient Subproblem Solver (`CondG`, Algorithm 1) and Linear Oracle Complexity

Formalizes the quadratic subproblem objective `h` (`\eqref{condg_problem}`), the `CGS` template
(`\eqref{cgs}`, `\eqref{cgsH}`), the `CondG` inner subroutine (`Algorithm 1`, ``), its
exact `[0, 1]` quadratic line search (`\eqref{alpha}`), duality-gap certificate (`\eqref{condg}`),
and finite termination with `O((1 + γ * τ) * D ^ 2 / η)` linear-oracle complexity on compact convex
sets of bounded diameter `D` under standard Lean axioms (`arXiv:2109.08858v1`).

## Main declarations

* `Papers.arxiv_2109_08858.condGObj`, `Papers.arxiv_2109_08858.condGGrad`:
  quadratic `CondG` subproblem objective `h(x)` (`\eqref{condg_problem}`) and its gradient `∇h(x)`.
* `Papers.arxiv_2109_08858.condGObj_eq_add_inner_add_norm_sq`,
  `Papers.arxiv_2109_08858.hasLipschitzGrad_condGObj`,
  `Papers.arxiv_2109_08858.strongConvexOn_condGObj`:
  exact second-order Taylor identity and `(1 + γ * τ)`-smoothness / strong convexity of `h`.
* `Papers.arxiv_2109_08858.cgsObj`, `Papers.arxiv_2109_08858.condGObj_zero_tau_eq_cgsObj`,
  `Papers.arxiv_2109_08858.IsCgsEpochStep`:
  standard `CGS` objective `h'_s` (`\eqref{cgsH}`) and epoch template (`\eqref{cgs}`).
* `Papers.arxiv_2109_08858.condGGap`, `Papers.arxiv_2109_08858.condGBeta`,
  `Papers.arxiv_2109_08858.isMinOn_condGBeta`:
  duality gap `V_{g,u,y,γ,τ}` (`\eqref{condg}`) and exact `[0, 1]` line-search step `β_t`
  (`\eqref{alpha}`).
* `Papers.arxiv_2109_08858.IsCondGOutput`, `Papers.arxiv_2109_08858.condGIter`,
  `Papers.arxiv_2109_08858.condGStepsBound`, `Papers.arxiv_2109_08858.condGIter_isCondGOutput`,
  `Papers.arxiv_2109_08858.condGSolve`:
  `CondG` output certificate, executable `CondG` loop, `O((1 + γ * τ) * D ^ 2 / η)` linear-oracle
  termination guarantee, and canonical `CondG` operator.

## Source correspondence

* `main.tex:261-288` (`\eqref{cgs}`, `\eqref{condg_problem}`, `\eqref{cgsH}`):
  `condGObj`, `condGGrad`, `cgsObj`, `condGObj_zero_tau_eq_cgsObj`, `IsCgsEpochStep`,
  `isMinOn_condGBeta`, `IsCondGOutput.obj_sub_le`.
* `main.tex:290-309` (`Algorithm 1`, ``, `\eqref{condg}`, `\eqref{alpha}`):
  `condGGap`, `condGBeta`, `condGIter`, `condGStepsBound`, `condGIter_isCondGOutput`,
  `condGSolve`, `condGSolve_isCondGOutput`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open Optimization Set TauCeti
open scoped RealInnerProductSpace

section CondGSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic `CondG` subproblem objective
`condGObj g u y γ τ x = γ * (⟪g, x⟫ + τ / 2 * ‖x - y‖ ^ 2) + 1 / 2 * ‖x - u‖ ^ 2`. -/
def condGObj (g u y : E) (γ τ : ℝ) (x : E) : ℝ :=
  γ * (⟪g, x⟫ + τ / 2 * ‖x - y‖ ^ 2) + 1 / 2 * ‖x - u‖ ^ 2

lemma condGObj_def (g u y : E) (γ τ : ℝ) :
    condGObj g u y γ τ = fun x ↦ γ * (⟪g, x⟫ + τ / 2 * ‖x - y‖ ^ 2) + 1 / 2 * ‖x - u‖ ^ 2 := by
  rfl

@[simp]
lemma condGObj_apply (g u y : E) (γ τ : ℝ) (x : E) :
    condGObj g u y γ τ x = γ * (⟪g, x⟫ + τ / 2 * ‖x - y‖ ^ 2) + 1 / 2 * ‖x - u‖ ^ 2 := by rfl

/-- Gradient `condGGrad g u y γ τ x = γ • g + (γ * τ) • (x - y) + (x - u)` of `condGObj`. -/
def condGGrad (g u y : E) (γ τ : ℝ) (x : E) : E :=
  γ • g + (γ * τ) • (x - y) + (x - u)

lemma condGGrad_def (g u y : E) (γ τ : ℝ) :
    condGGrad g u y γ τ = fun x ↦ γ • g + (γ * τ) • (x - y) + (x - u) := by rfl

@[simp]
lemma condGGrad_apply (g u y : E) (γ τ : ℝ) (x : E) :
    condGGrad g u y γ τ x = γ • g + (γ * τ) • (x - y) + (x - u) := by rfl

/-- Exact isotropic quadratic Taylor identity for `condGObj`: for all `z, x : E`,
`condGObj g u y γ τ x = condGObj g u y γ τ z + ⟪condGGrad g u y γ τ z, x - z⟫ +
(1 + γ * τ) / 2 * ‖x - z‖ ^ 2`. -/
theorem condGObj_eq_add_inner_add_norm_sq (g u y : E) (γ τ : ℝ) (z x : E) :
    condGObj g u y γ τ x =
      condGObj g u y γ τ z + ⟪condGGrad g u y γ τ z, x - z⟫ +
        (1 + γ * τ) / 2 * ‖x - z‖ ^ 2 := by
  have hxy : ‖x - y‖ ^ 2 = ‖z - y‖ ^ 2 + 2 * ⟪z - y, x - z⟫ + ‖x - z‖ ^ 2 := by
    have hsplit : x - y = (z - y) + (x - z) := by abel
    rw [hsplit, norm_add_sq_real]
  have hxu : ‖x - u‖ ^ 2 = ‖z - u‖ ^ 2 + 2 * ⟪z - u, x - z⟫ + ‖x - z‖ ^ 2 := by
    have hsplit : x - u = (z - u) + (x - z) := by abel
    rw [hsplit, norm_add_sq_real]
  have hgx : ⟪g, x⟫ = ⟪g, z⟫ + ⟪g, x - z⟫ := by
    have hsplit : x = z + (x - z) := by abel
    conv_lhs => rw [hsplit]
    rw [inner_add_right]
  simp only [condGObj_apply, condGGrad_apply, hxy, hxu, hgx, inner_add_left, real_inner_smul_left]
  ring

/-- Fréchet derivative of `condGObj` at every `z : E` is `innerSL ℝ (condGGrad g u y γ τ z)`. -/
theorem hasFDerivAt_condGObj (g u y : E) (γ τ : ℝ) (z : E) :
    HasFDerivAt (condGObj g u y γ τ) (innerSL ℝ (condGGrad g u y γ τ z)) z := by
  have hlin : HasFDerivAt (fun x : E ↦ ⟪g, x⟫) (innerSL ℝ g) z :=
    (innerSL ℝ g).hasFDerivAt
  have hsq_y : HasFDerivAt (fun x : E ↦ ‖x - y‖ ^ 2 / 2) (innerSL ℝ (z - y)) z := by
    simpa [Function.comp_def] using
      (hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
  have hsq_u : HasFDerivAt (fun x : E ↦ ‖x - u‖ ^ 2 / 2) (innerSL ℝ (z - u)) z := by
    simpa [Function.comp_def] using
      (hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - u)).comp z ((hasFDerivAt_id z).sub_const u)
  have hfun : condGObj g u y γ τ =
      fun x : E ↦ γ * (⟪g, x⟫ + τ * (‖x - y‖ ^ 2 / 2)) + (‖x - u‖ ^ 2 / 2) := by
    ext x; simp only [condGObj_apply]; ring
  rw [hfun]
  refine (((hlin.add (hsq_y.const_mul τ)).const_mul γ).add hsq_u).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, condGGrad_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- When `0 ≤ 1 + γ * τ`, `condGObj g u y γ τ` has `(1 + γ * τ)`-Lipschitz gradient `condGGrad`. -/
theorem hasLipschitzGrad_condGObj (g u y : E) {γ τ : ℝ} (hM : 0 ≤ 1 + γ * τ) :
    HasLipschitzGrad (1 + γ * τ) (condGObj g u y γ τ) (condGGrad g u y γ τ) := by
  refine ⟨hM, hasFDerivAt_condGObj g u y γ τ, fun x₁ x₂ ↦ ?_⟩
  have hdiff : condGGrad g u y γ τ x₁ - condGGrad g u y γ τ x₂ =
      (1 + γ * τ) • (x₁ - x₂) := by
    simp only [condGGrad_apply]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg hM]

/-- `condGObj g u y γ τ` is `(1 + γ * τ)`-strongly convex on `univ`. -/
theorem strongConvexOn_condGObj (g u y : E) (γ τ : ℝ) :
    StrongConvexOn univ (1 + γ * τ) (condGObj g u y γ τ) := by
  rw [strongConvexOn_univ_iff_tangent_le (hasFDerivAt_condGObj g u y γ τ)]
  intro x z
  exact (condGObj_eq_add_inner_add_norm_sq g u y γ τ x z).symm.le

/-- Standard conditional-gradient-sliding subproblem objective
`cgsObj g u γ x = γ * ⟪g, x⟫ + 1 / 2 * ‖x - u‖ ^ 2`. -/
def cgsObj (g u : E) (γ : ℝ) (x : E) : ℝ :=
  γ * ⟪g, x⟫ + 1 / 2 * ‖x - u‖ ^ 2

lemma cgsObj_def (g u : E) (γ : ℝ) :
    cgsObj g u γ = fun x ↦ γ * ⟪g, x⟫ + 1 / 2 * ‖x - u‖ ^ 2 := by rfl

@[simp]
lemma cgsObj_apply (g u : E) (γ : ℝ) (x : E) :
    cgsObj g u γ x = γ * ⟪g, x⟫ + 1 / 2 * ‖x - u‖ ^ 2 := by rfl

/-- When `τ = 0`, `condGObj g u y γ 0 x` reduces identically to `cgsObj g u γ x`. -/
theorem condGObj_zero_tau_eq_cgsObj (g u y : E) (γ : ℝ) (x : E) :
    condGObj g u y γ 0 x = cgsObj g u γ x := by
  simp

end CondGSubproblem

/-! ### Algorithm 1 (``): Duality gap, exact quadratic line search, and termination -/

section CondGAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Frank–Wolfe duality gap `condGGap C g u y γ τ z =
sSup ((fun x ↦ ⟪condGGrad g u y γ τ z, z - x⟫) '' C)` of `condGObj` at `z` over `C`. -/
def condGGap (C : Set E) (g u y : E) (γ τ : ℝ) (z : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪condGGrad g u y γ τ z, z - x⟫) '' C)

lemma condGGap_def (C : Set E) (g u y : E) (γ τ : ℝ) (z : E) :
    condGGap C g u y γ τ z = sSup ((fun x : E ↦ ⟪condGGrad g u y γ τ z, z - x⟫) '' C) := by rfl

/-- On a compact feasible set `C`, the linearization image defining `condGGap` is bounded above. -/
theorem bddAbove_condGGap_image {C : Set E} (hcomp : IsCompact C) (g u y : E) (γ τ : ℝ) (z : E) :
    BddAbove ((fun x : E ↦ ⟪condGGrad g u y γ τ z, z - x⟫) '' C) := by
  have hcont : Continuous (fun x : E ↦ ⟪condGGrad g u y γ τ z, z - x⟫) :=
    continuous_const.inner (continuous_const.sub continuous_id)
  exact (hcomp.image hcont).bddAbove

/-- When `v` is a linear minimization oracle output for `condGGrad g u y γ τ z` on `C`, the
duality gap `condGGap C g u y γ τ z` equals `⟪condGGrad g u y γ τ z, z - v⟫`. -/
theorem condGGap_eq_of_isLinearMinOracle {C : Set E} (g u y : E) (γ τ : ℝ) (z : E) {v : E}
    (hv : IsLinearMinOracle C (condGGrad g u y γ τ z) v) :
    condGGap C g u y γ τ z = ⟪condGGrad g u y γ τ z, z - v⟫ := by
  rw [condGGap_def]
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨⟪condGGrad g u y γ τ z, z - v⟫, ⟨v, hv.mem, rfl⟩⟩
  · rintro _ ⟨x, hxC, rfl⟩
    dsimp only
    have hle := hv.inner_le hxC
    rw [inner_sub_right, inner_sub_right]
    linarith
  · intro w hw
    exact ⟨⟪condGGrad g u y γ τ z, z - v⟫, ⟨v, hv.mem, rfl⟩, hw⟩

/-- For `z ∈ C` and `IsLinearMinOracle C (condGGrad g u y γ τ z) v`, the duality gap
`condGGap C g u y γ τ z` is nonnegative. -/
theorem condGGap_nonneg_of_mem {C : Set E} {z v : E} (hz : z ∈ C) (g u y : E) (γ τ : ℝ)
    (hv : IsLinearMinOracle C (condGGrad g u y γ τ z) v) :
    0 ≤ condGGap C g u y γ τ z := by
  rw [condGGap_eq_of_isLinearMinOracle g u y γ τ z hv]
  exact hv.inner_sub_nonneg hz

/-- Clipped quadratic line-search step size
`condGBeta g u y γ τ z v = max 0 (min 1 (⟪condGGrad g u y γ τ z, z - v⟫ /
((γ * τ + 1) * ‖z - v‖ ^ 2)))`. -/
def condGBeta (g u y : E) (γ τ : ℝ) (z v : E) : ℝ :=
  max 0 (min 1 (⟪condGGrad g u y γ τ z, z - v⟫ / ((γ * τ + 1) * ‖z - v‖ ^ 2)))

lemma condGBeta_def (g u y : E) (γ τ : ℝ) (z v : E) :
    condGBeta g u y γ τ z v =
      max 0 (min 1 (⟪condGGrad g u y γ τ z, z - v⟫ / ((γ * τ + 1) * ‖z - v‖ ^ 2))) := by rfl

/-- `condGBeta` always lies in `Icc 0 1`. -/
theorem condGBeta_mem_Icc (g u y : E) (γ τ : ℝ) (z v : E) :
    condGBeta g u y γ τ z v ∈ Icc (0 : ℝ) 1 := by
  rw [condGBeta_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Exact quadratic expansion of `condGObj` along a convex combination `(1 - β) • z + β • v`. -/
theorem condGObj_line_eq (g u y : E) (γ τ : ℝ) (z v : E) (β : ℝ) :
    condGObj g u y γ τ ((1 - β) • z + β • v) =
      condGObj g u y γ τ z - β * ⟪condGGrad g u y γ τ z, z - v⟫ +
        (1 + γ * τ) / 2 * β ^ 2 * ‖z - v‖ ^ 2 := by
  have hdiff : (1 - β) • z + β • v - z = -(β • (z - v)) := by module
  have hexp := condGObj_eq_add_inner_add_norm_sq g u y γ τ z ((1 - β) • z + β • v)
  rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hexp
  linarith

/-- When `0 < 1 + γ * τ` and `0 ≤ ⟪condGGrad g u y γ τ z, z - v⟫`, `condGBeta g u y γ τ z v`
minimizes `β ↦ condGObj g u y γ τ ((1 - β) • z + β • v)` over `β ∈ Icc 0 1`. -/
theorem isMinOn_condGBeta (g u y : E) {γ τ : ℝ} (hM : 0 < 1 + γ * τ) (z v : E)
    (hV : 0 ≤ ⟪condGGrad g u y γ τ z, z - v⟫) :
    IsMinOn (fun β : ℝ ↦ condGObj g u y γ τ ((1 - β) • z + β • v)) (Icc 0 1)
      (condGBeta g u y γ τ z v) := by
  intro β hβ
  change condGObj g u y γ τ ((1 - condGBeta g u y γ τ z v) • z + condGBeta g u y γ τ z v • v) ≤
    condGObj g u y γ τ ((1 - β) • z + β • v)
  rw [condGObj_line_eq, condGObj_line_eq]
  set V : ℝ := ⟪condGGrad g u y γ τ z, z - v⟫
  set M : ℝ := 1 + γ * τ
  set A : ℝ := M * ‖z - v‖ ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg hM.le (sq_nonneg _)
  have hM_comm : γ * τ + 1 = M := by simp only [M]; ring
  have hβ_eq : condGBeta g u y γ τ z v = min 1 (V / A) := by
    rw [condGBeta_def, hM_comm]
    have hdiv_nn : 0 ≤ V / A := div_nonneg hV hA_nn
    exact max_eq_right (le_min zero_le_one hdiv_nn)
  rw [hβ_eq]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hzv : z = v := by
      have hsq0 : ‖z - v‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < M * ‖z - v‖ ^ 2 :=
          mul_pos hM (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    subst hzv
    have hV0 : V = 0 := by simp [V]
    simp [hV0]
  · by_cases hle : V / A ≤ 1
    · rw [min_eq_right hle]
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hquad : 0 ≤ A / 2 * (β - V / A) ^ 2 := by positivity
      have hexp : (-β * V + M / 2 * β ^ 2 * ‖z - v‖ ^ 2) -
          (-(V / A) * V + M / 2 * (V / A) ^ 2 * ‖z - v‖ ^ 2) =
          A / 2 * (β - V / A) ^ 2 := by
        have hMA : M * ‖z - v‖ ^ 2 = A := rfl
        calc (-β * V + M / 2 * β ^ 2 * ‖z - v‖ ^ 2) -
              (-(V / A) * V + M / 2 * (V / A) ^ 2 * ‖z - v‖ ^ 2)
            = (-β * V + (M * ‖z - v‖ ^ 2) / 2 * β ^ 2) -
                (-(V / A) * V + (M * ‖z - v‖ ^ 2) / 2 * (V / A) ^ 2) := by ring
          _ = (-β * V + A / 2 * β ^ 2) - (-(V / A) * V + A / 2 * (V / A) ^ 2) := by rw [hMA]
          _ = A / 2 * (β - V / A) ^ 2 := by field_simp; ring
      linarith
    · push Not at hle
      rw [min_eq_left hle.le]
      have hVA : A < V := by simpa using (lt_div_iff₀ hA_pos).1 hle
      have h1mβ : 0 ≤ 1 - β := sub_nonneg.2 hβ.2
      have hfactor : (-β * V + M / 2 * β ^ 2 * ‖z - v‖ ^ 2) -
          (-1 * V + M / 2 * 1 ^ 2 * ‖z - v‖ ^ 2) =
          (1 - β) * (V - (1 + β) / 2 * A) := by
        simp only [A]; ring
      have h1pβ : (1 + β) / 2 ≤ 1 := by linarith [hβ.2]
      have hVA' : (1 + β) / 2 * A ≤ V := by
        have h1 : (1 + β) / 2 * A ≤ 1 * A := mul_le_mul_of_nonneg_right h1pβ hA_nn
        linarith
      have hprod : 0 ≤ (1 - β) * (V - (1 + β) / 2 * A) :=
        mul_nonneg h1mβ (sub_nonneg.2 hVA')
      linarith

/-- Duality-gap output certificate for `CondG`: `uPlus ∈ C` and
`∀ x ∈ C, ⟪condGGrad g u y γ τ uPlus, uPlus - x⟫ ≤ η`. -/
structure IsCondGOutput (C : Set E) (g u y : E) (γ τ η : ℝ) (uPlus : E) : Prop where
  /-- Feasibility of the returned point `uPlus ∈ C`. -/
  mem : uPlus ∈ C
  /-- Stopping duality-gap inequality `⟪∇h(u^+), u^+ - x⟫ ≤ η` for all `x ∈ C`. -/
  inner_le : ∀ ⦃x : E⦄, x ∈ C → ⟪condGGrad g u y γ τ uPlus, uPlus - x⟫ ≤ η

/-- When `0 ≤ 1 + γ * τ`, any `CondG` output `uPlus` satisfies
`condGObj g u y γ τ uPlus - condGObj g u y γ τ x ≤ η` for all `x ∈ C`. -/
theorem IsCondGOutput.obj_sub_le {C : Set E} {g u y : E} {γ τ η : ℝ} {uPlus : E}
    (hout : IsCondGOutput C g u y γ τ η uPlus) (hM : 0 ≤ 1 + γ * τ) {x : E} (hx : x ∈ C) :
    condGObj g u y γ τ uPlus - condGObj g u y γ τ x ≤ η := by
  have hquad := condGObj_eq_add_inner_add_norm_sq g u y γ τ uPlus x
  have hneg : ⟪condGGrad g u y γ τ uPlus, x - uPlus⟫ =
      -⟪condGGrad g u y γ τ uPlus, uPlus - x⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hnn : 0 ≤ (1 + γ * τ) / 2 * ‖x - uPlus‖ ^ 2 := by positivity
  have hgap := hout.inner_le hx
  linarith

/-- Strong-convexity descent inequality for any `CondG` output `uPlus`:
`condGObj g u y γ τ uPlus - condGObj g u y γ τ x + (1 + τ * γ) / 2 * ‖x - uPlus‖ ^ 2 ≤ η` for all
`x ∈ C`. -/
theorem IsCondGOutput.strong_obj_sub_le {C : Set E} {g u y : E} {γ τ η : ℝ} {uPlus : E}
    (hout : IsCondGOutput C g u y γ τ η uPlus) {x : E} (hx : x ∈ C) :
    condGObj g u y γ τ uPlus - condGObj g u y γ τ x +
      (1 + τ * γ) / 2 * ‖x - uPlus‖ ^ 2 ≤ η := by
  have hquad := condGObj_eq_add_inner_add_norm_sq g u y γ τ uPlus x
  have hneg : ⟪condGGrad g u y γ τ uPlus, x - uPlus⟫ =
      -⟪condGGrad g u y γ τ uPlus, uPlus - x⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hgap := hout.inner_le hx
  have hcomm : (1 + γ * τ) / 2 * ‖x - uPlus‖ ^ 2 = (1 + τ * γ) / 2 * ‖x - uPlus‖ ^ 2 := by ring
  linarith

/-- Deterministic conditional-gradient-sliding epoch step: given `(xPrev, yPrev)`, computes
`z = (1 - α) • yPrev + α • xPrev`, obtains `xNext` satisfying
`IsCondGOutput C (gGrad z) xPrev 0 γ 0 η xNext`, and sets `yNext = (1 - α) • yPrev + α • xNext`. -/
structure IsCgsEpochStep (C : Set E) (gGrad : E → E) (α γ η : ℝ)
    (xPrev yPrev z xNext yNext : E) : Prop where
  /-- Extrapolated query point `z = (1 - α) • yPrev + α • xPrev`. -/
  z_eq : z = (1 - α) • yPrev + α • xPrev
  /-- `CondG` output certificate with `y = 0` and `τ = 0`. -/
  condG_out : IsCondGOutput C (gGrad z) xPrev 0 γ 0 η xNext
  /-- Averaged iterate `yNext = (1 - α) • yPrev + α • xNext`. -/
  y_eq : yNext = (1 - α) • yPrev + α • xNext

/-- Executable trajectory of `CondG` driven by a linear minimization oracle selector `lo : E → E`:
starts at `u_0 = u` and halts at `u_k` as soon as `⟪∇h(u_k), u_k - lo(∇h(u_k))⟫ ≤ η`. -/
def condGIter (lo : E → E) (g u y : E) (γ τ η : ℝ) : ℕ → E
  | 0 => u
  | k + 1 =>
    let uk := condGIter lo g u y γ τ η k
    let vk := lo (condGGrad g u y γ τ uk)
    @ite _ (⟪condGGrad g u y γ τ uk, uk - vk⟫ ≤ η) (Classical.propDecidable _) uk
      (let βk := condGBeta g u y γ τ uk vk
       (1 - βk) • uk + βk • vk)

@[simp]
lemma condGIter_zero (lo : E → E) (g u y : E) (γ τ η : ℝ) :
    condGIter lo g u y γ τ η 0 = u := by rfl

lemma condGIter_succ (lo : E → E) (g u y : E) (γ τ η : ℝ) (k : ℕ) :
    condGIter lo g u y γ τ η (k + 1) =
      let uk := condGIter lo g u y γ τ η k
      let vk := lo (condGGrad g u y γ τ uk)
      @ite _ (⟪condGGrad g u y γ τ uk, uk - vk⟫ ≤ η) (Classical.propDecidable _) uk
        (let βk := condGBeta g u y γ τ uk vk
         (1 - βk) • uk + βk • vk) := by rfl

/-- Feasibility invariant: every iterate of `condGIter` remains in the convex set `C`. -/
theorem condGIter_mem {C : Set E} (hC : Convex ℝ C) {lo : E → E}
    (hlo : ∀ w : E, IsLinearMinOracle C w (lo w)) (g : E) {u : E} (hu : u ∈ C) (y : E)
    (γ τ η : ℝ) (k : ℕ) :
    condGIter lo g u y γ τ η k ∈ C := by
  classical
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [condGIter_succ]
    dsimp only
    split_ifs with hstop
    · exact ih
    · have hv : lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k)) ∈ C :=
        (hlo _).mem
      have hβ := condGBeta_mem_Icc g u y γ τ (condGIter lo g u y γ τ η k)
        (lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k)))
      exact hC ih hv (sub_nonneg.2 hβ.2) hβ.1 (by ring)

/-- Once `condGIter` satisfies the stopping criterion at index `k`, all subsequent indices `j ≥ k`
equal `condGIter ... k`. -/
theorem condGIter_eq_of_stopped {lo : E → E} {g u y : E} {γ τ η : ℝ} {k : ℕ}
    (hstop : ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η k),
      condGIter lo g u y γ τ η k - lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k))⟫ ≤ η)
    {j : ℕ} (hkj : k ≤ j) :
    condGIter lo g u y γ τ η j = condGIter lo g u y γ τ η k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Nat.add_succ, condGIter_succ]
    dsimp only
    rw [ihm, ite_eq_left_iff.2 fun h ↦ (h hstop).elim]

/-- Explicit upper bound `⌈6 * (1 + γ * τ) * D ^ 2 / η⌉₊ + 2` on the number of `CondG` iterations
required to achieve duality-gap accuracy `η > 0`. -/
def condGStepsBound (γ τ D η : ℝ) : ℕ :=
  Nat.ceil (6 * (1 + γ * τ) * D ^ 2 / η) + 2

lemma condGStepsBound_def (γ τ D η : ℝ) :
    condGStepsBound γ τ D η = Nat.ceil (6 * (1 + γ * τ) * D ^ 2 / η) + 2 := by rfl

private lemma condGIter_step_le_any_beta {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {lo : E → E} (hlo : ∀ w : E, IsLinearMinOracle C w (lo w)) (g : E) {u : E} (hu : u ∈ C)
    (y : E) {γ τ η : ℝ} (hM : 0 < 1 + γ * τ) {k : ℕ}
    (hactive : η < ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η k),
      condGIter lo g u y γ τ η k - lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k))⟫)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    condGObj g u y γ τ (condGIter lo g u y γ τ η (k + 1)) ≤
      condGObj g u y γ τ (condGIter lo g u y γ τ η k) -
        β * ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η k),
          condGIter lo g u y γ τ η k - lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k))⟫ +
        (1 + γ * τ) * D ^ 2 / 2 * β ^ 2 := by
  set uk := condGIter lo g u y γ τ η k
  set vk := lo (condGGrad g u y γ τ uk)
  have huk : uk ∈ C := condGIter_mem hC.convex hlo g hu y γ τ η k
  have hvk_lo := hlo (condGGrad g u y γ τ uk)
  have hV_nn : 0 ≤ ⟪condGGrad g u y γ τ uk, uk - vk⟫ := hvk_lo.inner_sub_nonneg huk
  have hnext : condGIter lo g u y γ τ η (k + 1) =
      (1 - condGBeta g u y γ τ uk vk) • uk + condGBeta g u y γ τ uk vk • vk := by
    rw [condGIter_succ]
    dsimp only
    exact ite_eq_right_iff.2 fun h ↦ (not_le.2 hactive h).elim
  rw [hnext]
  have hmin :
      condGObj g u y γ τ ((1 - condGBeta g u y γ τ uk vk) • uk +
        condGBeta g u y γ τ uk vk • vk) ≤
      condGObj g u y γ τ ((1 - β) • uk + β • vk) :=
    isMinOn_condGBeta g u y hM uk vk hV_nn hβ
  have hline := condGObj_line_eq g u y γ τ uk vk β
  have hdist : ‖uk - vk‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC.norm_sub_le huk hvk_lo.mem) 2
  have hquad_le : (1 + γ * τ) / 2 * β ^ 2 * ‖uk - vk‖ ^ 2 ≤
      (1 + γ * τ) * D ^ 2 / 2 * β ^ 2 := by
    have hcoeff : 0 ≤ (1 + γ * τ) / 2 * β ^ 2 := by positivity
    calc (1 + γ * τ) / 2 * β ^ 2 * ‖uk - vk‖ ^ 2
        ≤ (1 + γ * τ) / 2 * β ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hdist hcoeff
      _ = (1 + γ * τ) * D ^ 2 / 2 * β ^ 2 := by ring
  linarith

/-- Finite termination and `O((1 + γ * τ) * D ^ 2 / η)` linear-oracle complexity of `CondG`: for
any compact nonempty convex set `C` of diameter `D`, `u ∈ C`, `0 < 1 + γ * τ`, `0 < η`, and linear
minimization oracle `lo`, `condGIter lo g u y γ τ η (condGStepsBound γ τ D η)` satisfies
`IsCondGOutput C g u y γ τ η`. -/
theorem condGIter_isCondGOutput {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {lo : E → E} (hlo : ∀ w : E, IsLinearMinOracle C w (lo w)) (g : E) {u : E} (hu : u ∈ C)
    (y : E) {γ τ η : ℝ} (hM : 0 < 1 + γ * τ) (hη : 0 < η) :
    IsCondGOutput C g u y γ τ η (condGIter lo g u y γ τ η (condGStepsBound γ τ D η)) := by
  set N := condGStepsBound γ τ D η
  have hmemN : condGIter lo g u y γ τ η N ∈ C :=
    condGIter_mem hC.convex hlo g hu y γ τ η N
  suffices hexists : ∃ k ≤ N,
      ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η k),
        condGIter lo g u y γ τ η k - lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k))⟫ ≤
          η by
    obtain ⟨k, hkN, hstop⟩ := hexists
    have heq := condGIter_eq_of_stopped hstop hkN
    refine ⟨hmemN, fun x hx ↦ ?_⟩
    rw [heq]
    set uk := condGIter lo g u y γ τ η k
    have hle := (hlo (condGGrad g u y γ τ uk)).inner_le hx
    have hsub : ⟪condGGrad g u y γ τ uk, uk - x⟫ ≤
        ⟪condGGrad g u y γ τ uk, uk - lo (condGGrad g u y γ τ uk)⟫ := by
      rw [inner_sub_right, inner_sub_right]
      linarith
    exact hsub.trans hstop
  by_contra hall
  push Not at hall
  set M := 1 + γ * τ
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hC.exists_isMinOn (hasLipschitzGrad_condGObj g u y hM.le).continuous
  set e : ℕ → ℝ := fun k ↦ condGObj g u y γ τ (condGIter lo g u y γ τ η k) -
    condGObj g u y γ τ uStar
  have he_nn : ∀ k : ℕ, 0 ≤ e k := fun k ↦
    sub_nonneg.2 (huStar_min (condGIter_mem hC.convex hlo g hu y γ τ η k))
  have he_le_V : ∀ k : ℕ,
      e k ≤ ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η k),
        condGIter lo g u y γ τ η k - lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η k))⟫ := by
    intro k
    set uk := condGIter lo g u y γ τ η k
    have hquad := condGObj_eq_add_inner_add_norm_sq g u y γ τ uk uStar
    have hneg : ⟪condGGrad g u y γ τ uk, uStar - uk⟫ =
        -⟪condGGrad g u y γ τ uk, uk - uStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hnn : 0 ≤ (1 + γ * τ) / 2 * ‖uStar - uk‖ ^ 2 := by positivity
    have hle_lo := (hlo (condGGrad g u y γ τ uk)).inner_le huStar_mem
    have h1 : e k ≤ ⟪condGGrad g u y γ τ uk, uk - uStar⟫ := by
      dsimp only [e]; linarith
    rw [inner_sub_right] at h1
    have h2 : ⟪condGGrad g u y γ τ uk, uk - lo (condGGrad g u y γ τ uk)⟫ =
        ⟪condGGrad g u y γ τ uk, uk⟫ -
          ⟪condGGrad g u y γ τ uk, lo (condGGrad g u y γ τ uk)⟫ := inner_sub_right _ _ _
    linarith
  rcases eq_or_lt_of_le hC.diam_nonneg with hD0 | hD_pos
  · have hu0_eq : ∀ x ∈ C, x = u := by
      intro x hx
      have hdist := hC.norm_sub_le hx hu
      rw [← hD0] at hdist
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hdist)
    have hv0 := hu0_eq _ (hlo (condGGrad g u y γ τ u)).mem
    have h0_act := hall 0 (Nat.zero_le N)
    simp only [condGIter_zero, hv0, sub_self, inner_zero_right] at h0_act
    linarith
  · by_cases hcase : M * D ^ 2 < η
    · have h0_act := hall 0 (Nat.zero_le N)
      have h1_act := hall 1 (by simp [N, condGStepsBound_def])
      have hs0 := condGIter_step_le_any_beta hC hlo g hu y hM h0_act
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      have he1 : e 1 ≤ M * D ^ 2 / 2 := by
        have hv0 := he_le_V 0
        dsimp only [e, M] at hs0 hv0 ⊢
        linarith
      have hs1 := condGIter_step_le_any_beta hC hlo g hu y hM h1_act
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      have he2 : e 2 < 0 := by
        dsimp only [e, M] at hs1 he1 h1_act ⊢
        linarith
      linarith [he_nn 2]
    · push Not at hcase
      have hMD_pos : 0 < M * D ^ 2 := mul_pos hM (sq_pos_of_pos hD_pos)
      have hfw_rate : ∀ k ≤ N, k ≥ 1 → e k ≤ 2 * M * D ^ 2 / ((k : ℝ) + 1) := by
        intro k hkN hk1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        induction m with
        | zero =>
          have h0_act := hall 0 (Nat.zero_le N)
          have hs0 := condGIter_step_le_any_beta hC hlo g hu y hM h0_act
            (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
          have hv0 := he_le_V 0
          have hdiv2 : 2 * M * D ^ 2 / (((0 + 1 : ℕ) : ℝ) + 1) = M * D ^ 2 := by
            push_cast; ring
          rw [hdiv2]
          dsimp only [e, M] at hs0 hv0 ⊢
          linarith
        | succ m ihm =>
          have hm_le : m + 1 ≤ N := Nat.le_of_succ_le hkN
          have hprev := ihm hm_le (Nat.succ_le_succ (Nat.zero_le m))
          have hm_act := hall (m + 1) hm_le
          set d : ℝ := ((m + 1 : ℕ) : ℝ) + 1
          have hd_ge2 : (2 : ℝ) ≤ d := by
            simp only [d]; push_cast; linarith
          have hd_pos : 0 < d := by linarith
          have hβ_mem : (2 / (d + 1)) ∈ Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one (by positivity : 0 < d + 1)]
            linarith
          have hs := condGIter_step_le_any_beta hC hlo g hu y hM hm_act hβ_mem
          have hv := he_le_V (m + 1)
          have hstep_e : e (m + 1 + 1) ≤
              (1 - 2 / (d + 1)) * e (m + 1) + M * D ^ 2 / 2 * (2 / (d + 1)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hv hβ_mem.1
            dsimp only [e, M] at hs ⊢
            linarith
          have h1m : 0 ≤ 1 - 2 / (d + 1) := sub_nonneg.2 hβ_mem.2
          have hprev_mul := mul_le_mul_of_nonneg_left hprev h1m
          have hcomb : e (m + 1 + 1) ≤ 2 * M * D ^ 2 * (d ^ 2 + d - 1) / (d * (d + 1) ^ 2) := by
            have halg : (1 - 2 / (d + 1)) * (2 * M * D ^ 2 / d) +
                M * D ^ 2 / 2 * (2 / (d + 1)) ^ 2 =
                2 * M * D ^ 2 * (d ^ 2 + d - 1) / (d * (d + 1) ^ 2) := by
              field_simp; ring
            linarith
          refine hcomb.trans ?_
          have hd_succ : ((m + 1 + 1 : ℕ) : ℝ) + 1 = d + 1 := by
            simp only [d]; push_cast; ring
          rw [hd_succ, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      set x : ℝ := M * D ^ 2 / η
      have hx_ge1 : 1 ≤ x := (one_le_div hη).2 hcase
      set K₁ : ℕ := Nat.ceil (4 * x)
      set K₂ : ℕ := Nat.ceil x + 1
      have hK1_ge1 : 1 ≤ K₁ := Nat.ceil_pos.2 (by positivity)
      have hK12_le_N : K₁ + K₂ ≤ N := by
        have hc1 : (K₁ : ℝ) < 4 * x + 1 := Nat.ceil_lt_add_one (by positivity)
        have hc2 : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
        have h6 : 6 * x ≤ (Nat.ceil (6 * x) : ℝ) := Nat.le_ceil (6 * x)
        have hlt_real : ((K₁ + K₂ : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
          have h6' : 6 * (1 + γ * τ) * D ^ 2 / η = 6 * x := by
            simp only [x, M]; ring
          have hN : ((N + 1 : ℕ) : ℝ) = (Nat.ceil (6 * x) : ℝ) + 3 := by
            simp only [N, condGStepsBound_def, h6']; push_cast; ring
          have hK : ((K₁ + K₂ : ℕ) : ℝ) = (K₁ : ℝ) + (Nat.ceil x : ℝ) + 1 := by
            simp only [K₂]; push_cast; ring
          linarith
        exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 hlt_real)
      have he_K1 : e K₁ ≤ η / 2 := by
        have hrate := hfw_rate K₁ (Nat.le_trans (Nat.le_add_right K₁ K₂) hK12_le_N) hK1_ge1
        have h4x : 4 * x ≤ (K₁ : ℝ) := Nat.le_ceil (4 * x)
        have h4x' : 4 * M * D ^ 2 / η = 4 * x := by simp only [x]; ring
        have hden : 4 * M * D ^ 2 / η ≤ (K₁ : ℝ) + 1 := by linarith
        have hdiv : 2 * M * D ^ 2 / ((K₁ : ℝ) + 1) ≤ η / 2 := by
          rw [div_le_div_iff₀ (by positivity : 0 < (K₁ : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
          have hmul := (div_le_iff₀ hη).1 hden
          linarith
        exact hrate.trans hdiv
      have hβ_const : (η / (M * D ^ 2)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hMD_pos).2 hcase⟩
      have hdecr : ∀ j : ℕ, j < K₂ →
          e (K₁ + j + 1) ≤ e (K₁ + j) - η ^ 2 / (2 * M * D ^ 2) := by
        intro j hj
        have hj_le : K₁ + j ≤ N := by omega
        have hact := hall (K₁ + j) hj_le
        have hs := condGIter_step_le_any_beta hC hlo g hu y hM hact hβ_const
        have hmul_act : η * (η / (M * D ^ 2)) ≤
            (η / (M * D ^ 2)) *
              ⟪condGGrad g u y γ τ (condGIter lo g u y γ τ η (K₁ + j)),
                condGIter lo g u y γ τ η (K₁ + j) -
                  lo (condGGrad g u y γ τ (condGIter lo g u y γ τ η (K₁ + j)))⟫ := by
          have h := mul_le_mul_of_nonneg_left hact.le hβ_const.1
          linarith
        have halg : (η / (M * D ^ 2)) * η - M * D ^ 2 / 2 * (η / (M * D ^ 2)) ^ 2 =
            η ^ 2 / (2 * M * D ^ 2) := by
          have hne : M * D ^ 2 ≠ 0 := hMD_pos.ne'
          field_simp; ring
        dsimp only [e, M] at hs ⊢
        linarith
      have hsum_decr : ∀ m : ℕ, m ≤ K₂ →
          e (K₁ + m) ≤ e K₁ - (m : ℝ) * (η ^ 2 / (2 * M * D ^ 2)) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          have hprev := ihm (Nat.le_of_succ_le hm)
          have hstep := hdecr m (Nat.lt_of_succ_le hm)
          rw [Nat.add_succ]
          push_cast
          linarith
      have hend := hsum_decr K₂ le_rfl
      have hK2_gt : x + 1 ≤ (K₂ : ℝ) := by
        simp only [K₂]
        push_cast
        linarith [Nat.le_ceil x]
      have hdrop : η / 2 < (K₂ : ℝ) * (η ^ 2 / (2 * M * D ^ 2)) := by
        have h1 : (x + 1) * (η ^ 2 / (2 * M * D ^ 2)) ≤
            (K₂ : ℝ) * (η ^ 2 / (2 * M * D ^ 2)) :=
          mul_le_mul_of_nonneg_right hK2_gt (by positivity)
        have h2 : x * (η ^ 2 / (2 * M * D ^ 2)) = η / 2 := by
          simp only [x]
          have hne : M * D ^ 2 ≠ 0 := hMD_pos.ne'
          field_simp
        have h3 : 0 < η ^ 2 / (2 * M * D ^ 2) := by positivity
        linarith
      linarith [he_nn (K₁ + K₂)]

/-- Canonical linear minimization oracle selector on a compact nonempty set `C` (defaulting to `0`
outside compact/nonempty hypotheses). -/
def canonicalLinearOracle (C : Set E) (w : E) : E :=
  @dite _ (IsCompact C ∧ C.Nonempty) (Classical.propDecidable _)
    (fun h ↦ (exists_isLinearMinOracle_of_isCompact h.1 h.2 w).choose)
    (fun _ ↦ 0)

/-- Under `HasBoundedDiam C D`, `canonicalLinearOracle C` satisfies `IsLinearMinOracle` at every
direction `w : E`. -/
theorem isLinearMinOracle_canonicalLinearOracle {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    (w : E) :
    IsLinearMinOracle C w (canonicalLinearOracle C w) := by
  classical
  have h : IsCompact C ∧ C.Nonempty := ⟨hC.compact, hC.nonempty⟩
  simpa [canonicalLinearOracle, h] using
    (exists_isLinearMinOracle_of_isCompact h.1 h.2 w).choose_spec

/-- Canonical `CondG` solver executing `condGIter` with `canonicalLinearOracle C` for
`condGStepsBound γ τ D η` steps when `0 < η`, and returning a constrained minimizer of `condGObj`
on `C` in the degenerate `η ≤ 0` boundary case (such as `D_0 = 0` when initialized at `x^*`). -/
def condGSolve (C : Set E) (D : ℝ) (g u y : E) (γ τ η : ℝ) : E :=
  @ite _ (0 < η) (Classical.propDecidable _)
    (condGIter (canonicalLinearOracle C) g u y γ τ η (condGStepsBound γ τ D η))
    (@dite _ (IsCompact C ∧ C.Nonempty ∧ 0 ≤ 1 + γ * τ) (Classical.propDecidable _)
      (fun h ↦ (h.1.exists_isMinOn h.2.1
        (hasLipschitzGrad_condGObj g u y h.2.2).continuous.continuousOn).choose)
      (fun _ ↦ u))

/-- Whenever `0 < η`, `condGSolve` coincides identically with `condGIter` run for
`condGStepsBound γ τ D η` linear-oracle steps. -/
theorem condGSolve_eq_condGIter {C : Set E} (D : ℝ) (g u y : E) (γ τ : ℝ) {η : ℝ} (hη : 0 < η) :
    condGSolve C D g u y γ τ η =
      condGIter (canonicalLinearOracle C) g u y γ τ η (condGStepsBound γ τ D η) := by
  rw [condGSolve, ite_eq_left_iff.2 fun h ↦ (h hη).elim]

/-- Feasibility of `condGSolve` for any `C` with `HasBoundedDiam C D` and `u ∈ C`. -/
theorem condGSolve_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (g : E) {u : E} (hu : u ∈ C)
    (y : E) (γ τ η : ℝ) :
    condGSolve C D g u y γ τ η ∈ C := by
  classical
  rw [condGSolve]
  split_ifs with hη hdeg
  · exact condGIter_mem hC.convex (isLinearMinOracle_canonicalLinearOracle hC) g hu y γ τ η _
  · exact (hdeg.1.exists_isMinOn hdeg.2.1
      (hasLipschitzGrad_condGObj g u y hdeg.2.2).continuous.continuousOn).choose_spec.1
  · exact hu

/-- For any compact nonempty convex set `C` of diameter `D`, `u ∈ C`, `0 < 1 + γ * τ`, and
`0 ≤ η`, `condGSolve C D g u y γ τ η` satisfies `IsCondGOutput C g u y γ τ η` (using at most
`condGStepsBound γ τ D η` linear-oracle steps whenever `0 < η`). -/
theorem condGSolve_isCondGOutput {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (g : E) {u : E}
    (hu : u ∈ C) (y : E) {γ τ η : ℝ} (hM : 0 < 1 + γ * τ) (hη : 0 ≤ η) :
    IsCondGOutput C g u y γ τ η (condGSolve C D g u y γ τ η) := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · classical
    have hdeg : IsCompact C ∧ C.Nonempty ∧ 0 ≤ 1 + γ * τ := ⟨hC.compact, hC.nonempty, hM.le⟩
    have heq : condGSolve C D g u y γ τ 0 =
        (hdeg.1.exists_isMinOn hdeg.2.1
          (hasLipschitzGrad_condGObj g u y hdeg.2.2).continuous.continuousOn).choose := by
      simp [condGSolve, hdeg]
    rw [heq]
    set uStar := (hdeg.1.exists_isMinOn hdeg.2.1
      (hasLipschitzGrad_condGObj g u y hdeg.2.2).continuous.continuousOn).choose
    have hspec : uStar ∈ C ∧ IsMinOn (condGObj g u y γ τ) C uStar :=
      (hdeg.1.exists_isMinOn hdeg.2.1
        (hasLipschitzGrad_condGObj g u y hdeg.2.2).continuous.continuousOn).choose_spec
    refine ⟨hspec.1, fun x hx ↦ ?_⟩
    have hopt := inner_grad_sub_nonneg_of_isMinOn hC.convex
      (hasFDerivAt_condGObj g u y γ τ) hspec.1 hspec.2 hx
    have hneg : ⟪condGGrad g u y γ τ uStar, uStar - x⟫ =
        -⟪condGGrad g u y γ τ uStar, x - uStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  · rw [condGSolve_eq_condGIter D g u y γ τ hη_pos]
    exact condGIter_isCondGOutput hC (isLinearMinOracle_canonicalLinearOracle hC) g hu y hM hη_pos

end CondGAlgorithm

end Papers.arxiv_2109_08858
