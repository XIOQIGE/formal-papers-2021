module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "A convergence condition
   for Newton-Raphson method", arXiv:2112.04898 (v1), https://arxiv.org/abs/2112.04898. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04898.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2: Global Newton--Raphson Convergence Theorems and Examples

Formalization of Section 2 of Hassan Khandani, *"A convergence condition for Newton-Raphson
method"*, `arXiv:2112.04898v1`:

1. **Theorem 2.1 (`theorem2_1`)**: Global convergence of
   `newtonSeq f a c x₀` to the unique root `c` in `[a, c]` for all `x₀ ∈ [a, c]` under
   `f(x) f''(x) ≥ 0` on `(a, c)`, `f(x) f'(x) < 0` on `[a, c)`, and `f'(c-) ≠ 0` (generalizing the
   source by deriving `f'(x) ≠ 0` on `(a, c)` and `f'(a+) ≠ 0` automatically from
   `f(x) f'(x) < 0`).
2. **Theorem 2.2 (`theorem2_2`)**: Dual global convergence on `[c, b]` for
   all `x₀ ∈ [c, b]` under `f(x) f''(x) ≥ 0` on `(c, b)`, `f(x) f'(x) > 0` on `(c, b]`, and
   `f'(c+) ≠ 0`.
3. **Remark 2.3 (`remark2_3_left`, `remark2_3_right`)**: Continuous nonvanishing interval derivative
   on the full closed interval and monotone (resp. antitone) trajectory of the Newton--Raphson
   iterates.
4. **Example 2.4 & Formalization Note**: Piecewise vs smooth quadratic
   counterexamples `example24F` and `example24G` showing that replacing `f f'' ≥ 0` by
   `f f'' < 0` makes convergence depend on the extension outside `[a, c]`: `example24F` oscillates
   between `-1/3` and `1/3` while `example24G` converges to `0` via Theorem 2.2 on `[0, 1/2]`.
   Also formalizes the endpoint discrepancy at `a = -1/2` (`example24_left_endpoint_deriv_zero`,
   where `f'((-1/2)+) = 0`) and its sharp repair for every `a ∈ (-1/2, 0)` (in particular
   `a = -1/3`); see `README.md#formalization-notes`.
5. **Example 2.5**: Cubic `example25F x = x^3 - 2x + 2` with unique real root `example25Root`
   enclosed in `(-1.769292354238632, -1.769292354238631) ⊆ [-2, 0]`, critical points `±√(2/3)`,
   strict local minimum at `√(2/3)` with positive value, troubled interval `(c, 0)` where
   `f f'' < 0`, a non-convergent cycle in `(0, ∞)` at `x₀ = 1`, and guaranteed monotone
   convergence on `[a, c]` for every `a ≤ -2` and `x₀ ≤ -2` (including `x₀ = -400`).

## Main declarations

- `Papers.arxiv_2112_04898.theorem2_1`,
  `Papers.arxiv_2112_04898.theorem2_1_deriv_ne_zero`
- `Papers.arxiv_2112_04898.theorem2_2`,
  `Papers.arxiv_2112_04898.theorem2_2_deriv_ne_zero`
- `Papers.arxiv_2112_04898.remark2_3_left`,
  `Papers.arxiv_2112_04898.remark2_3_right`
- `Papers.arxiv_2112_04898.example24G`,
  `Papers.arxiv_2112_04898.example24F`,
  `Papers.arxiv_2112_04898.example24_left_endpoint_deriv_zero`,
  `Papers.arxiv_2112_04898.example24_repaired_hypotheses`,
  `Papers.arxiv_2112_04898.example24F_newtonSeq_not_convergent`,
  `Papers.arxiv_2112_04898.example24G_newtonSeq_tendsto_zero`,
  `Papers.arxiv_2112_04898.example24_dual_right_interval`
- `Papers.arxiv_2112_04898.example25F`,
  `Papers.arxiv_2112_04898.example25_existsUnique_root`,
  `Papers.arxiv_2112_04898.example25Root`,
  `Papers.arxiv_2112_04898.example25Root_mem_Ioo`,
  `Papers.arxiv_2112_04898.example25Root_enclosure`,
  `Papers.arxiv_2112_04898.example25_deriv_eq_zero_iff`,
  `Papers.arxiv_2112_04898.example25_localMin`,
  `Papers.arxiv_2112_04898.example25_troubled_interval`,
  `Papers.arxiv_2112_04898.example25_nonconvergent_positive_seed`,
  `Papers.arxiv_2112_04898.example25_satisfies_theorem2_1`,
  `Papers.arxiv_2112_04898.example25_tendsto_of_le_neg_two`,
  `Papers.arxiv_2112_04898.example25_far_seed_neg400`

## Source correspondence

- `2111.tex` (`arXiv:2112.04898v1`, Section 2:
  Theorem 2.1, Theorem 2.2, Remark 2.3, Example 2.4, and Example 2.5).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2112_04898

/-! ### Theorems 2.1, 2.2, and Remark 2.3 -/

section MainTheorems

/-- Under `f(x) f'_{[a,c]}(x) < 0` on `[a, c)` with `a < c`, both the interior derivative
`deriv f x` on `(a, c)` and the right derivative `derivWithin f (Set.Ici a) a` at `a` are
nonvanishing. -/
theorem theorem2_1_deriv_ne_zero {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0) :
    (∀ x ∈ Set.Ioo a c, deriv f x ≠ 0) ∧ derivWithin f (Set.Ici a) a ≠ 0 := by
  refine ⟨fun x hx hzero ↦ ?_, fun hzero ↦ ?_⟩
  · have hp := h_prod1 x (Ioo_subset_Ico_self hx)
    rw [derivWithin_of_mem_nhds
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self), hzero, mul_zero] at hp
    exact lt_irrefl 0 hp
  · have hev : Set.Icc a c =ᶠ[𝓝 a] Set.Ici a := by
      filter_upwards [Iic_mem_nhds hac] with y (hy : y ≤ c)
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
    have hp := h_prod1 a (left_mem_Ico.mpr hac)
    rw [derivWithin_congr_set hev, hzero, mul_zero] at hp
    exact lt_irrefl 0 hp

/-- Global convergence of the Newton--Raphson sequence to the unique root `c` of `f` on `[a, c]`
for every initial point `x₀ ∈ [a, c]` (Theorem 2.1). -/
theorem theorem2_1 {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ} (hac : a < c)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 ↔ x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    Tendsto (newtonSeq f a c x₀) atTop (𝓝 c) := by
  have hc_root : f c = 0 := (hc_unique c ⟨le_of_lt hac, le_rfl⟩).mpr rfl
  have hc_unq : ∀ x ∈ Set.Icc a c, f x = 0 → x = c := fun x hx hfx ↦ (hc_unique x hx).mp hfx
  have heq : newtonSeq f a c x₀ =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f (Set.Icc a c) x₀ :=
    funext (newtonSeq_eq_scalarNewtonIter f a c x₀)
  rw [heq]
  exact
    NumericalAnalysis.NonlinearEquations.tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_left
      a c hac hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left hx₀

/-- Under `f(x) f'_{[c,b]}(x) > 0` on `(c, b]` with `c < b`, both the interior derivative
`deriv f x` on `(c, b)` and the left derivative `derivWithin f (Set.Iic b) b` at `b` are
nonvanishing. -/
theorem theorem2_2_deriv_ne_zero {f : ℝ → ℝ} {c b : ℝ} (hcb : c < b)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x) :
    (∀ x ∈ Set.Ioo c b, deriv f x ≠ 0) ∧ derivWithin f (Set.Iic b) b ≠ 0 := by
  refine ⟨fun x hx hzero ↦ ?_, fun hzero ↦ ?_⟩
  · have hp := h_prod1 x (Ioo_subset_Ioc_self hx)
    rw [derivWithin_of_mem_nhds
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self), hzero, mul_zero] at hp
    exact lt_irrefl 0 hp
  · have hev : Set.Icc c b =ᶠ[𝓝 b] Set.Iic b := by
      filter_upwards [Ici_mem_nhds hcb] with y (hy : c ≤ y)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
    have hp := h_prod1 b (right_mem_Ioc.mpr hcb)
    rw [derivWithin_congr_set hev, hzero, mul_zero] at hp
    exact lt_irrefl 0 hp

/-- Global convergence of the Newton--Raphson sequence to the unique root `c` of `f` on `[c, b]`
for every initial point `x₀ ∈ [c, b]` (Theorem 2.2). -/
theorem theorem2_2 {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ} (hcb : c < b)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 ↔ x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    Tendsto (newtonSeq f c b x₀) atTop (𝓝 c) := by
  have hc_root : f c = 0 := (hc_unique c ⟨le_rfl, le_of_lt hcb⟩).mpr rfl
  have hc_unq : ∀ x ∈ Set.Icc c b, f x = 0 → x = c := fun x hx hfx ↦ (hc_unique x hx).mp hfx
  have heq : newtonSeq f c b x₀ =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f (Set.Icc c b) x₀ :=
    funext (newtonSeq_eq_scalarNewtonIter f c b x₀)
  rw [heq]
  exact
    NumericalAnalysis.NonlinearEquations.tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_right
      c b hcb hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right hx₀

/-- Under the left-interval convergence hypotheses on `[a, c]`, the closed-interval derivative
`derivWithin f (Set.Icc a c)` is continuous and nonvanishing on `[a, c]`, and the
Newton--Raphson sequence stays in `[a, c]` and is monotone non-decreasing. -/
theorem remark2_3_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ} (hac : a < c)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 ↔ x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) ∧
      (∀ x ∈ Set.Icc a c, derivWithin f (Set.Icc a c) x ≠ 0) ∧
      (∀ n : ℕ, newtonSeq f a c x₀ n ∈ Set.Icc a c) ∧
      Monotone (newtonSeq f a c x₀) := by
  have hc_root : f c = 0 := (hc_unique c ⟨le_of_lt hac, le_rfl⟩).mpr rfl
  have hc_unq : ∀ x ∈ Set.Icc a c, f x = 0 → x = c := fun x hx hfx ↦ (hc_unique x hx).mp hfx
  obtain ⟨hcont, hne⟩ :=
    NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_and_ne_zero_left
      a c hac hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left
  have heq : newtonSeq f a c x₀ =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f (Set.Icc a c) x₀ :=
    funext (newtonSeq_eq_scalarNewtonIter f a c x₀)
  refine ⟨hcont, hne, fun n ↦ ?_, ?_⟩
  · rw [newtonSeq_eq_scalarNewtonIter]
    exact NumericalAnalysis.NonlinearEquations.scalarNewtonIter_mem_Icc_left
      a c hac hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left hx₀ n
  · rw [heq]
    exact NumericalAnalysis.NonlinearEquations.monotone_scalarNewtonIter_left
      a c hac hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left hx₀

/-- Under the right-interval convergence hypotheses on `[c, b]`, the closed-interval derivative
`derivWithin f (Set.Icc c b)` is continuous and nonvanishing on `[c, b]`, and the
Newton--Raphson sequence stays in `[c, b]` and is antitone. -/
theorem remark2_3_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ} (hcb : c < b)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 ↔ x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    ContinuousOn (derivWithin f (Set.Icc c b)) (Set.Icc c b) ∧
      (∀ x ∈ Set.Icc c b, derivWithin f (Set.Icc c b) x ≠ 0) ∧
      (∀ n : ℕ, newtonSeq f c b x₀ n ∈ Set.Icc c b) ∧
      Antitone (newtonSeq f c b x₀) := by
  have hc_root : f c = 0 := (hc_unique c ⟨le_rfl, le_of_lt hcb⟩).mpr rfl
  have hc_unq : ∀ x ∈ Set.Icc c b, f x = 0 → x = c := fun x hx hfx ↦ (hc_unique x hx).mp hfx
  obtain ⟨hcont, hne⟩ :=
    NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_and_ne_zero_right
      c b hcb hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right
  have heq : newtonSeq f c b x₀ =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f (Set.Icc c b) x₀ :=
    funext (newtonSeq_eq_scalarNewtonIter f c b x₀)
  refine ⟨hcont, hne, fun n ↦ ?_, ?_⟩
  · rw [newtonSeq_eq_scalarNewtonIter]
    exact NumericalAnalysis.NonlinearEquations.scalarNewtonIter_mem_Icc_right
      c b hcb hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right hx₀ n
  · rw [heq]
    exact NumericalAnalysis.NonlinearEquations.antitone_scalarNewtonIter_right
      c b hcb hc_root hc_unq hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right hx₀

end MainTheorems

/-! ### Example 2.4: Sensitivity to Exterior Extensions When `f f'' < 0` and Erratum Repair -/

section Example24

/-- Smooth quadratic `g(x) = x^2 + x` (Example 2.4). -/
def example24G (x : ℝ) : ℝ := x ^ 2 + x

@[simp]
lemma example24G_apply (x : ℝ) : example24G x = x ^ 2 + x := rfl

/-- Piecewise quadratic `f(x)` equal to `x^2 - x` for `x ≥ 0` and `x^2 + x` for `x < 0`
(Example 2.4). -/
noncomputable def example24F (x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 - x else x ^ 2 + x

@[simp]
lemma example24F_apply_nonneg {x : ℝ} (hx : 0 ≤ x) : example24F x = x ^ 2 - x := by
  simp [example24F, hx]

@[simp]
lemma example24F_apply_neg {x : ℝ} (hx : x < 0) : example24F x = x ^ 2 + x := by
  simp [example24F, not_le.mpr hx]

/-- `example24F` agrees with `example24G` on `Set.Iic 0` (in particular on `[-1/2, 0]`). -/
theorem example24_eq_on_Iic : ∀ x ∈ Set.Iic (0 : ℝ), example24F x = example24G x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp
  · simp [hx_neg]

private lemma example24G_hasDerivAt (x : ℝ) : HasDerivAt example24G (2 * x + 1) x :=
  ((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).congr_deriv (by ring)

private lemma example24G_deriv_eq : deriv example24G = fun x : ℝ ↦ 2 * x + 1 := by
  ext x
  exact (example24G_hasDerivAt x).deriv

private lemma example24G_second_deriv (x : ℝ) : deriv (deriv example24G) x = 2 := by
  rw [example24G_deriv_eq]
  exact ((((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by ring)).deriv

private lemma example24F_eventuallyEq_Iio {x : ℝ} (hx : x < 0) :
    example24F =ᶠ[𝓝 x] example24G := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact example24_eq_on_Iic y (le_of_lt hy)

private lemma example24F_deriv_neg {x : ℝ} (hx : x < 0) :
    deriv example24F x = 2 * x + 1 := by
  rw [(example24F_eventuallyEq_Iio hx).deriv_eq, example24G_deriv_eq]

private lemma example24F_second_deriv_neg {x : ℝ} (hx : x < 0) :
    deriv (deriv example24F) x = 2 := by
  have hev : deriv example24F =ᶠ[𝓝 x] deriv example24G := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (example24F_eventuallyEq_Iio hy).deriv_eq
  rw [hev.deriv_eq, example24G_second_deriv]

private lemma example24F_hasDerivAt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt example24F (2 * x - 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x :=
    ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).congr_deriv (by ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact example24F_apply_nonneg (le_of_lt hy)

/-- Left-endpoint derivative-vanishing witness (Example 2.4): at `a = -1/2`, both
`example24G` and `example24F` have vanishing right derivative `f'((-1/2)+) = 0`, so
`f'(a+) ≠ 0` and `f(a) f'(a+) < 0` fail at `a = -1/2`. -/
theorem example24_left_endpoint_deriv_zero :
    derivWithin example24G (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0 ∧
      derivWithin example24F (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0 := by
  have hG : derivWithin example24G (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0 := by
    rw [(example24G_hasDerivAt (-1 / 2)).differentiableAt.derivWithin (uniqueDiffWithinAt_Ici _),
      example24G_deriv_eq]
    norm_num
  have hF : derivWithin example24F (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0 := by
    have hdiff : DifferentiableAt ℝ example24F (-1 / 2) :=
      ((example24F_eventuallyEq_Iio (by norm_num)).differentiableAt_iff).mpr
        (example24G_hasDerivAt (-1 / 2)).differentiableAt
    rw [hdiff.derivWithin (uniqueDiffWithinAt_Ici _), example24F_deriv_neg (by norm_num)]
    norm_num
  exact ⟨hG, hF⟩

/-- Sharp repaired left-interval hypothesis bundle (Example 2.4): for every
`a ∈ (-1/2, 0)` (in particular `a = -1/3`), both `example24F` and `example24G` have unique
root `c = 0` on `[a, 0]`, are twice differentiable on `(a, 0)` with nonvanishing left
derivative at `0` and `f(x) f'_{[a,0]}(x) < 0` on `[a, 0)`, while satisfying
`f(x) f''(x) < 0` and `g(x) g''(x) < 0` on `(a, 0)`. -/
theorem example24_repaired_hypotheses {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    a < 0 ∧
      (∀ x ∈ Set.Icc a 0, example24F x = 0 ↔ x = 0) ∧
      (∀ x ∈ Set.Icc a 0, example24G x = 0 ↔ x = 0) ∧
      DifferentiableOn ℝ example24F (Set.Ioo a 0) ∧
      DifferentiableOn ℝ (deriv example24F) (Set.Ioo a 0) ∧
      DifferentiableOn ℝ example24G (Set.Ioo a 0) ∧
      DifferentiableOn ℝ (deriv example24G) (Set.Ioo a 0) ∧
      (∀ x ∈ Set.Ico a 0, example24F x * derivWithin example24F (Set.Icc a 0) x < 0) ∧
      (∀ x ∈ Set.Ico a 0, example24G x * derivWithin example24G (Set.Icc a 0) x < 0) ∧
      derivWithin example24F (Set.Iic 0) 0 ≠ 0 ∧
      derivWithin example24G (Set.Iic 0) 0 ≠ 0 ∧
      (∀ x ∈ Set.Ioo a 0,
        example24F x * deriv (deriv example24F) x < 0 ∧
        example24G x * deriv (deriv example24G) x < 0) := by
  have ha0 : a < 0 := ha.2
  have hG_root : ∀ x ∈ Set.Icc a 0, example24G x = 0 ↔ x = 0 := by
    intro x hx
    constructor
    · intro hfx
      have hmul : x * (x + 1) = 0 := by
        calc x * (x + 1) = x ^ 2 + x := by ring
          _ = 0 := hfx
      rcases mul_eq_zero.mp hmul with rfl | hx1
      · rfl
      · exfalso
        linarith [ha.1, hx.1]
    · rintro rfl
      simp
  have hF_root : ∀ x ∈ Set.Icc a 0, example24F x = 0 ↔ x = 0 := by
    intro x hx
    rw [example24_eq_on_Iic x hx.2]
    exact hG_root x hx
  have hG_diff : DifferentiableOn ℝ example24G (Set.Ioo a 0) :=
    fun x _ ↦ (example24G_hasDerivAt x).differentiableAt.differentiableWithinAt
  have hG_diff2 : DifferentiableOn ℝ (deriv example24G) (Set.Ioo a 0) := by
    rw [example24G_deriv_eq]
    intro x _
    exact (((hasDerivAt_id x).const_mul 2).add_const 1).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℝ example24F (Set.Ioo a 0) := by
    intro x hx
    exact (((example24F_eventuallyEq_Iio hx.2).differentiableAt_iff).mpr
      (example24G_hasDerivAt x).differentiableAt).differentiableWithinAt
  have hF_diff2 : DifferentiableOn ℝ (deriv example24F) (Set.Ioo a 0) := by
    intro x hx
    have hev : deriv example24F =ᶠ[𝓝 x] fun t : ℝ ↦ 2 * t + 1 := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      exact example24F_deriv_neg hy
    have hhas : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x :=
      (((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by ring)
    exact (hhas.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  have hG_prod1 : ∀ x ∈ Set.Ico a 0,
      example24G x * derivWithin example24G (Set.Icc a 0) x < 0 := by
    intro x hx
    rw [(example24G_hasDerivAt x).differentiableAt.derivWithin
      (uniqueDiffOn_Icc ha0 x (Ico_subset_Icc_self hx)), example24G_deriv_eq]
    have hx1 : 0 < x + 1 := by linarith [ha.1, hx.1]
    have hx2 : 0 < 2 * x + 1 := by linarith [ha.1, hx.1]
    have hmul : 0 < (x + 1) * (2 * x + 1) := mul_pos hx1 hx2
    have heq : example24G x * (2 * x + 1) = x * ((x + 1) * (2 * x + 1)) := by
      simp [example24G]
      ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hx.2 hmul
  have hF_prod1 : ∀ x ∈ Set.Ico a 0,
      example24F x * derivWithin example24F (Set.Icc a 0) x < 0 := by
    intro x hx
    have hdiff : DifferentiableAt ℝ example24F x :=
      ((example24F_eventuallyEq_Iio hx.2).differentiableAt_iff).mpr
        (example24G_hasDerivAt x).differentiableAt
    rw [hdiff.derivWithin (uniqueDiffOn_Icc ha0 x (Ico_subset_Icc_self hx)),
      example24_eq_on_Iic x (le_of_lt hx.2), example24F_deriv_neg hx.2]
    have hx1 : 0 < x + 1 := by linarith [ha.1, hx.1]
    have hx2 : 0 < 2 * x + 1 := by linarith [ha.1, hx.1]
    have hmul : 0 < (x + 1) * (2 * x + 1) := mul_pos hx1 hx2
    have heq : example24G x * (2 * x + 1) = x * ((x + 1) * (2 * x + 1)) := by
      simp [example24G]
      ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hx.2 hmul
  have hG_left : derivWithin example24G (Set.Iic 0) 0 ≠ 0 := by
    rw [(example24G_hasDerivAt 0).differentiableAt.derivWithin (uniqueDiffWithinAt_Iic 0),
      example24G_deriv_eq]
    norm_num
  have hF_left : derivWithin example24F (Set.Iic 0) 0 ≠ 0 := by
    have hhas : HasDerivWithinAt example24F (2 * 0 + 1) (Set.Iic 0) 0 :=
      (example24G_hasDerivAt 0).hasDerivWithinAt.congr
        (fun y hy ↦ example24_eq_on_Iic y hy) (example24_eq_on_Iic 0 le_rfl)
    rw [hhas.derivWithin (uniqueDiffWithinAt_Iic 0)]
    norm_num
  have h_prod2 : ∀ x ∈ Set.Ioo a 0,
      example24F x * deriv (deriv example24F) x < 0 ∧
      example24G x * deriv (deriv example24G) x < 0 := by
    intro x hx
    have hx1 : 0 < x + 1 := by linarith [ha.1, hx.1]
    have hG_val : example24G x * deriv (deriv example24G) x = 2 * (x * (x + 1)) := by
      rw [example24G_second_deriv]
      simp [example24G]
      ring
    have hneg : 2 * (x * (x + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hx.2 hx1)
    rw [example24_eq_on_Iic x (le_of_lt hx.2), example24F_second_deriv_neg hx.2,
      ← example24G_second_deriv x, hG_val]
    exact ⟨hneg, hneg⟩
  exact ⟨ha0, hF_root, hG_root, hF_diff, hF_diff2, hG_diff, hG_diff2,
    hF_prod1, hG_prod1, hF_left, hG_left, h_prod2⟩

/-- For `example24F` starting at `x₀ = -1/3` on `[-1/2, 1/2]`, the even-indexed Newton--Raphson
iterates equal `-1/3` and the odd-indexed iterates equal `1/3` (Example 2.4). -/
theorem example24F_newtonSeq_even_odd (k : ℕ) :
    newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k) = -1 / 3 ∧
      newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k + 1) = 1 / 3 := by
  have hstep_neg :
      newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) 0 = -1 / 3 →
        -1 / 3 - example24F (-1 / 3) / deriv example24F (-1 / 3) = (1 / 3 : ℝ) := by
    intro _
    rw [example24F_apply_neg (by norm_num), example24F_deriv_neg (by norm_num)]
    norm_num
  have hstep_pos :
      (1 / 3 : ℝ) - example24F (1 / 3) / deriv example24F (1 / 3) = -1 / 3 := by
    rw [example24F_apply_nonneg (by norm_num), (example24F_hasDerivAt_pos (by norm_num)).deriv]
    norm_num
  induction k with
  | zero =>
    have h0 : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) 0 = -1 / 3 := rfl
    have hmem0 : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      by rw [h0]; constructor <;> norm_num
    have h1 : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) 1 = 1 / 3 := by
      rw [newtonSeq_succ_of_mem_Ioo hmem0, h0]
      exact hstep_neg h0
    exact ⟨h0, h1⟩
  | succ k ih =>
    have hev_idx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    have hmem1 : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k + 1) ∈
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rw [ih.2]
      constructor <;> norm_num
    have hev : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * (k + 1)) = -1 / 3 := by
      rw [hev_idx, newtonSeq_succ_of_mem_Ioo hmem1, ih.2]
      exact hstep_pos
    have hmem2 : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * (k + 1)) ∈
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rw [hev]
      constructor <;> norm_num
    have hodd : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * (k + 1) + 1) = 1 / 3 := by
      rw [newtonSeq_succ_of_mem_Ioo hmem2, hev]
      exact hstep_neg rfl
    exact ⟨hev, hodd⟩

/-- The Newton--Raphson sequence of `example24F` starting at `x₀ = -1/3` does not converge
(Example 2.4). -/
theorem example24F_newtonSeq_not_convergent :
    ¬ ∃ L : ℝ, Tendsto (newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3)) atTop (𝓝 L) := by
  rintro ⟨L, hlim⟩
  have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h_even : Tendsto (fun k : ℕ ↦ newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k))
      atTop (𝓝 L) := hlim.comp h2
  have h_odd : Tendsto (fun k : ℕ ↦ newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k + 1))
      atTop (𝓝 L) := hlim.comp h21
  have h_eq_even :
      (fun k : ℕ ↦ newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k)) = fun _ ↦ -1 / 3 := by
    ext k
    exact (example24F_newtonSeq_even_odd k).1
  have h_eq_odd :
      (fun k : ℕ ↦ newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) (2 * k + 1)) = fun _ ↦ 1 / 3 := by
    ext k
    exact (example24F_newtonSeq_even_odd k).2
  rw [h_eq_even] at h_even
  rw [h_eq_odd] at h_odd
  have hL1 : L = -1 / 3 := tendsto_nhds_unique h_even tendsto_const_nhds
  have hL2 : L = 1 / 3 := tendsto_nhds_unique h_odd tendsto_const_nhds
  linarith

/-- On `[0, 1/2]`, `example24G` satisfies all right-interval convergence hypotheses with root
`c = 0`, so the Newton--Raphson sequence of `example24G` starting at `y₀ = -1/3` (which lands
at `y₁ = 1/3 ∈ (0, 1/2)`) converges to `0` (Example 2.4). -/
theorem example24G_newtonSeq_tendsto_zero :
    Tendsto (newtonSeq example24G (-1 / 2) (1 / 2) (-1 / 3)) atTop (𝓝 0) := by
  have hcb : (0 : ℝ) < 1 / 2 := by norm_num
  have hc_unique : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), example24G x = 0 ↔ x = 0 := by
    intro x hx
    constructor
    · intro hfx
      have hmul : x * (x + 1) = 0 := by
        calc x * (x + 1) = x ^ 2 + x := by ring
          _ = 0 := hfx
      rcases mul_eq_zero.mp hmul with rfl | hx1
      · rfl
      · exfalso
        linarith [hx.1]
    · rintro rfl
      simp
  have hf_diff : DifferentiableOn ℝ example24G (Set.Ioo (0 : ℝ) (1 / 2)) :=
    fun x _ ↦ (example24G_hasDerivAt x).differentiableAt.differentiableWithinAt
  have hf_diff2 : DifferentiableOn ℝ (deriv example24G) (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [example24G_deriv_eq]
    intro x _
    exact (((hasDerivAt_id x).const_mul 2).add_const 1).differentiableAt.differentiableWithinAt
  have h_prod2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 ≤ example24G x * deriv (deriv example24G) x := by
    intro x hx
    rw [example24G_second_deriv]
    simp only [example24G]
    nlinarith [hx.1]
  have h_prod1 : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
      0 < example24G x * derivWithin example24G (Set.Icc 0 (1 / 2)) x := by
    intro x hx
    rw [(example24G_hasDerivAt x).differentiableAt.derivWithin
      (uniqueDiffOn_Icc hcb x (Ioc_subset_Icc_self hx)), example24G_deriv_eq]
    simp only [example24G]
    nlinarith [hx.1]
  have h_deriv_right : derivWithin example24G (Set.Ici 0) 0 ≠ 0 := by
    rw [(example24G_hasDerivAt 0).differentiableAt.derivWithin (uniqueDiffWithinAt_Ici 0),
      example24G_deriv_eq]
    norm_num
  have hx1_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hlim_sub : Tendsto (newtonSeq example24G 0 (1 / 2) (1 / 3)) atTop (𝓝 0) :=
    theorem2_2 0 (1 / 2) hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right hx1_mem
  have hmem_sub :
      ∀ n : ℕ, newtonSeq example24G 0 (1 / 2) (1 / 3) n ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    (remark2_3_right 0 (1 / 2) hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1
      h_deriv_right hx1_mem).2.2.1
  have hy1 : newtonSeq example24G (-1 / 2) (1 / 2) (-1 / 3) 1 = 1 / 3 := by
    have hmem0 :
        newtonSeq example24G (-1 / 2) (1 / 2) (-1 / 3) 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rw [newtonSeq_zero]
      constructor <;> norm_num
    rw [newtonSeq_succ_of_mem_Ioo hmem0, newtonSeq_zero, example24G_deriv_eq, example24G_apply]
    norm_num
  have hshift : ∀ n : ℕ,
      newtonSeq example24G (-1 / 2) (1 / 2) (-1 / 3) (n + 1) =
        newtonSeq example24G 0 (1 / 2) (1 / 3) n := by
    intro n
    induction n with
    | zero => exact hy1
    | succ n ih =>
      rw [newtonSeq_succ, ih, newtonSeq_succ]
      have hmem := hmem_sub n
      have hmem_big : newtonSeq example24G 0 (1 / 2) (1 / 3) n ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [hmem.1], hmem.2⟩
      have hd1 : derivWithin example24G (Set.Icc (-1 / 2) (1 / 2))
          (newtonSeq example24G 0 (1 / 2) (1 / 3) n) =
          deriv example24G (newtonSeq example24G 0 (1 / 2) (1 / 3) n) :=
        (example24G_hasDerivAt _).differentiableAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num) _ hmem_big)
      have hd2 : derivWithin example24G (Set.Icc 0 (1 / 2))
          (newtonSeq example24G 0 (1 / 2) (1 / 3) n) =
          deriv example24G (newtonSeq example24G 0 (1 / 2) (1 / 3) n) :=
        (example24G_hasDerivAt _).differentiableAt.derivWithin (uniqueDiffOn_Icc hcb _ hmem)
      rw [hd1, hd2]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [hshift] using hlim_sub

/-- Reflected counterexample pair (Example 2.4): under `t ↦ -f(-t)` on `[-1/2, 1/2]`
starting at `x₀ = 1/3`, the reflected piecewise quadratic `t ↦ -example24F (-t)` has a
non-convergent Newton--Raphson sequence whereas the reflected smooth quadratic
`t ↦ -example24G (-t)` converges to `0`. -/
theorem example24_dual_right_interval :
    (¬ ∃ L : ℝ,
      Tendsto (newtonSeq (fun t ↦ -example24F (-t)) (-1 / 2) (1 / 2) (1 / 3)) atTop (𝓝 L)) ∧
    Tendsto (newtonSeq (fun t ↦ -example24G (-t)) (-1 / 2) (1 / 2) (1 / 3)) atTop (𝓝 0) := by
  have hconj : ∀ (h : ℝ → ℝ) (n : ℕ),
      newtonSeq (fun t ↦ -h (-t)) (-1 / 2) (1 / 2) (1 / 3) n =
        -newtonSeq h (-1 / 2) (1 / 2) (-1 / 3) n := by
    intro h n
    induction n with
    | zero =>
      simp only [newtonSeq_zero]
      ring
    | succ n ih =>
      rw [newtonSeq_succ, ih, newtonSeq_succ]
      have hderiv : derivWithin (fun t ↦ -h (-t)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))
          (-newtonSeq h (-1 / 2) (1 / 2) (-1 / 3) n) =
          derivWithin h (Set.Icc (-1 / 2 : ℝ) (1 / 2))
            (newtonSeq h (-1 / 2) (1 / 2) (-1 / 3) n) := by
        set u := newtonSeq h (-1 / 2) (1 / 2) (-1 / 3) n
        by_cases hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · have hnu : -u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          by_cases hdiff : DifferentiableWithinAt ℝ h (Set.Icc (-1 / 2 : ℝ) (1 / 2)) u
          · have h1 : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1 : ℝ)
                (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (-u) :=
              (hasDerivAt_neg (-u)).hasDerivWithinAt
            have h2 : HasDerivWithinAt h (derivWithin h (Set.Icc (-1 / 2 : ℝ) (1 / 2)) u)
                (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (-(-u)) := by
              simpa using hdiff.hasDerivWithinAt
            have h3 : HasDerivWithinAt (fun t ↦ -h (-t))
                (-(derivWithin h (Set.Icc (-1 / 2 : ℝ) (1 / 2)) u * (-1)))
                (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (-u) :=
              (h2.comp (-u) h1 fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg
            rw [h3.derivWithin (uniqueDiffOn_Icc (by norm_num) (-u) hnu)]
            ring
          · have hndiff : ¬ DifferentiableWithinAt ℝ (fun t ↦ -h (-t))
                (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (-u) := by
              intro hcomp
              apply hdiff
              have h1 : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1 : ℝ)
                  (Set.Icc (-1 / 2 : ℝ) (1 / 2)) u :=
                (hasDerivAt_neg u).hasDerivWithinAt
              have h2 := (hcomp.hasDerivWithinAt.comp u h1
                fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg
              have h3 : HasDerivWithinAt h
                  (-(derivWithin (fun t ↦ -h (-t))
                    (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (-u) * (-1)))
                  (Set.Icc (-1 / 2 : ℝ) (1 / 2)) u :=
                h2.congr (fun x _ ↦ by simp) (by simp)
              exact h3.differentiableWithinAt
            rw [derivWithin_zero_of_not_differentiableWithinAt hndiff,
              derivWithin_zero_of_not_differentiableWithinAt hdiff]
        · have hnu : -u ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            fun hmem ↦ hu ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          rw [derivWithin_zero_of_notMem_closure (by simpa [closure_Icc] using hnu),
            derivWithin_zero_of_notMem_closure (by simpa [closure_Icc] using hu)]
      rw [hderiv]
      simp only [neg_neg]
      ring
  constructor
  · rintro ⟨L, hlim⟩
    apply example24F_newtonSeq_not_convergent
    refine ⟨-L, ?_⟩
    have heq : newtonSeq example24F (-1 / 2) (1 / 2) (-1 / 3) =
        fun n ↦ -newtonSeq (fun t ↦ -example24F (-t)) (-1 / 2) (1 / 2) (1 / 3) n := by
      ext n
      rw [hconj example24F n, neg_neg]
    rw [heq]
    exact hlim.neg
  · have heq : newtonSeq (fun t ↦ -example24G (-t)) (-1 / 2) (1 / 2) (1 / 3) =
        fun n ↦ -newtonSeq example24G (-1 / 2) (1 / 2) (-1 / 3) n := by
      ext n
      exact hconj example24G n
    rw [heq]
    simpa using example24G_newtonSeq_tendsto_zero.neg

end Example24

/-! ### Example 2.5: Global Convergence and Troubled Interval for `x^3 - 2x + 2` -/

section Example25

/-- Cubic function `f(x) = x^3 - 2x + 2`. -/
def example25F (x : ℝ) : ℝ := x ^ 3 - 2 * x + 2

@[simp]
lemma example25F_apply (x : ℝ) : example25F x = x ^ 3 - 2 * x + 2 := rfl

private lemma example25F_hasDerivAt (x : ℝ) : HasDerivAt example25F (3 * x ^ 2 - 2) x :=
  (((hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 2)).add_const 2).congr_deriv (by ring)

private lemma example25F_deriv_eq : deriv example25F = fun x : ℝ ↦ 3 * x ^ 2 - 2 := by
  ext x
  exact (example25F_hasDerivAt x).deriv

private lemma example25F_second_deriv (x : ℝ) : deriv (deriv example25F) x = 6 * x := by
  rw [example25F_deriv_eq]
  exact ((((hasDerivAt_pow 2 x).const_mul 3).sub_const 2).congr_deriv (by ring)).deriv

/-- Critical points of `example25F` are `±√(2/3)`. -/
theorem example25_deriv_eq_zero_iff (x : ℝ) :
    deriv example25F x = 0 ↔ x = Real.sqrt (2 / 3) ∨ x = -Real.sqrt (2 / 3) := by
  rw [example25F_deriv_eq]
  have hsq : x ^ 2 = (Real.sqrt (2 / 3)) ^ 2 ↔ 3 * x ^ 2 - 2 = 0 := by
    rw [Real.sq_sqrt (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]

private lemma example25F_strictMonoOn_left :
    StrictMonoOn example25F (Set.Iic (-Real.sqrt (2 / 3))) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x _ ↦ (example25F_hasDerivAt x).continuousAt.continuousWithinAt) ?_
  rw [interior_Iic]
  intro x hx
  rw [example25F_deriv_eq]
  set r := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hx_lt : x < -r := hx
  nlinarith

private lemma example25F_strictAntiOn_mid :
    StrictAntiOn example25F (Set.Icc (-Real.sqrt (2 / 3)) (Real.sqrt (2 / 3))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ ↦ (example25F_hasDerivAt x).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro x hx
  rw [example25F_deriv_eq]
  set r := Real.sqrt (2 / 3)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hx.1, hx.2]

private lemma example25F_strictMonoOn_right :
    StrictMonoOn example25F (Set.Ici (Real.sqrt (2 / 3))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ ↦ (example25F_hasDerivAt x).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx
  rw [example25F_deriv_eq]
  set r := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hx_gt : r < x := hx
  nlinarith

private lemma example25F_pos_at_sqrt : 0 < example25F (Real.sqrt (2 / 3)) := by
  set r := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hval : example25F r = 2 - (4 / 3) * r := by
    calc example25F r = r ^ 3 - 2 * r + 2 := rfl
      _ = r * r ^ 2 - 2 * r + 2 := by ring
      _ = r * (2 / 3) - 2 * r + 2 := by rw [hr_sq]
      _ = 2 - (4 / 3) * r := by ring
  have hsq_lt : ((4 / 3) * r) ^ 2 < 2 ^ 2 := by
    calc ((4 / 3) * r) ^ 2 = (16 / 9) * r ^ 2 := by ring
      _ = (16 / 9) * (2 / 3) := by rw [hr_sq]
      _ = 32 / 27 := by norm_num
      _ < 2 ^ 2 := by norm_num
  have hlt : (4 / 3) * r < 2 := by nlinarith
  linarith

private lemma example25F_isMinOn_Ici :
    IsMinOn example25F (Set.Ici (-Real.sqrt (2 / 3))) (Real.sqrt (2 / 3)) := by
  intro x hx
  rcases le_total x (Real.sqrt (2 / 3)) with hxr | hrx
  · exact example25F_strictAntiOn_mid.antitoneOn ⟨hx, hxr⟩
      ⟨by linarith [Real.sqrt_nonneg (2 / 3)], le_rfl⟩ hxr
  · exact example25F_strictMonoOn_right.monotoneOn le_rfl hrx hrx

/-- `√(2/3)` is a local minimum of `example25F` with `f(√(2/3)) > 0`. -/
theorem example25_localMin :
    IsLocalMin example25F (Real.sqrt (2 / 3)) ∧ 0 < example25F (Real.sqrt (2 / 3)) := by
  refine ⟨?_, example25F_pos_at_sqrt⟩
  have hmem : Set.Ici (-Real.sqrt (2 / 3)) ∈ 𝓝 (Real.sqrt (2 / 3)) :=
    Ici_mem_nhds (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3)])
  exact example25F_isMinOn_Ici.isLocalMin hmem

/-- Existence and uniqueness of the real root of `example25F(x) = x^3 - 2x + 2`. -/
theorem example25_existsUnique_root : ∃! c : ℝ, example25F c = 0 := by
  set r := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr_lt_two : r < 2 := by nlinarith
  have hneg2 : example25F (-2) = -2 := by norm_num
  have hnegr : 0 < example25F (-r) := by
    have hval : example25F (-r) = (4 / 3) * r + 2 := by
      calc example25F (-r) = (-r) ^ 3 - 2 * (-r) + 2 := rfl
        _ = -r * r ^ 2 + 2 * r + 2 := by ring
        _ = -r * (2 / 3) + 2 * r + 2 := by rw [hr_sq]
        _ = (4 / 3) * r + 2 := by ring
    linarith
  have hcont : ContinuousOn example25F (Set.Icc (-2) (-r)) :=
    fun x _ ↦ (example25F_hasDerivAt x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (example25F (-2)) (example25F (-r)) :=
    ⟨by linarith, le_of_lt hnegr⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (by linarith : (-2 : ℝ) ≤ -r) hcont h0_mem
  refine ⟨c, hc_eq, fun y hy ↦ ?_⟩
  rcases le_total y (-r) with hyr | hry
  · exact example25F_strictMonoOn_left.injOn hyr hc_mem.2 (by rw [hy, hc_eq])
  · exfalso
    have hmin : example25F (Real.sqrt (2 / 3)) ≤ example25F y := example25F_isMinOn_Ici hry
    linarith [example25F_pos_at_sqrt, show example25F y = 0 from hy]

/-- The unique real root `c` of `example25F(x) = x^3 - 2x + 2`. -/
noncomputable def example25Root : ℝ := Classical.choose example25_existsUnique_root.exists

/-- Defining root equation `example25F example25Root = 0`. -/
lemma example25Root_spec : example25F example25Root = 0 :=
  Classical.choose_spec example25_existsUnique_root.exists

/-- Uniqueness of `example25Root`: any real root `x` of `example25F` equals `example25Root`. -/
theorem example25Root_unique {x : ℝ} (hx : example25F x = 0) : x = example25Root :=
  example25_existsUnique_root.unique hx example25Root_spec

/-- The unique root `example25Root` lies in `(-2, -√(2/3)) ⊆ [-2, 0]`. -/
theorem example25Root_mem_Ioo :
    example25Root ∈ Set.Ioo (-2 : ℝ) (-Real.sqrt (2 / 3)) := by
  set r := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hle : example25Root ≤ -r := by
    by_contra hlt
    push Not at hlt
    have hmin : example25F (Real.sqrt (2 / 3)) ≤ example25F example25Root :=
      example25F_isMinOn_Ici (le_of_lt hlt)
    linarith [example25Root_spec, example25F_pos_at_sqrt]
  have hne_r : example25Root ≠ -r := by
    rintro heq
    have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have hval : example25F (-r) = (4 / 3) * r + 2 := by
      calc example25F (-r) = (-r) ^ 3 - 2 * (-r) + 2 := rfl
        _ = -r * r ^ 2 + 2 * r + 2 := by ring
        _ = -r * (2 / 3) + 2 * r + 2 := by rw [hr_sq]
        _ = (4 / 3) * r + 2 := by ring
    have h0 := example25Root_spec
    rw [heq, hval] at h0
    linarith
  have hgt_neg2 : -2 < example25Root := by
    by_contra hle2
    push Not at hle2
    have hlt2 : -2 < -r := by
      have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hle_r : example25Root ≤ -r := le_trans hle2 (le_of_lt hlt2)
    have hmono := example25F_strictMonoOn_left.monotoneOn hle_r (le_of_lt hlt2) hle2
    have hneg2 : example25F (-2) = -2 := by norm_num
    linarith [example25Root_spec]
  exact ⟨hgt_neg2, lt_of_le_of_ne hle hne_r⟩

/-- High-precision 15-digit enclosure `(-1.769292354238632, -1.769292354238631)` for
`example25Root`. -/
theorem example25Root_enclosure :
    example25Root ∈ Set.Ioo (-1.769292354238632 : ℝ) (-1.769292354238631 : ℝ) := by
  set a₀ : ℝ := -1.769292354238632
  set b₀ : ℝ := -1.769292354238631
  have ha₀ : example25F a₀ < 0 := by norm_num [a₀, example25F]
  have hb₀ : 0 < example25F b₀ := by norm_num [b₀, example25F]
  have hcont : ContinuousOn example25F (Set.Icc a₀ b₀) :=
    fun x _ ↦ (example25F_hasDerivAt x).continuousAt.continuousWithinAt
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num [a₀, b₀] : a₀ ≤ b₀) hcont ⟨le_of_lt ha₀, le_of_lt hb₀⟩
  have hrc : r = example25Root := example25Root_unique hr_eq
  rw [← hrc]
  refine ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- Global strict positivity of `example25F` on `(example25Root, +∞)`. -/
theorem example25_pos_of_gt {x : ℝ} (hx : example25Root < x) : 0 < example25F x := by
  have hc_lt : example25Root < -Real.sqrt (2 / 3) := example25Root_mem_Ioo.2
  rcases le_total x (-Real.sqrt (2 / 3)) with hxr | hrx
  · have hlt := example25F_strictMonoOn_left (le_of_lt hc_lt) hxr hx
    rwa [example25Root_spec] at hlt
  · exact lt_of_lt_of_le example25F_pos_at_sqrt (example25F_isMinOn_Ici hrx)

/-- Global strict negativity of `example25F` on `(-∞, example25Root)`. -/
theorem example25_neg_of_lt {x : ℝ} (hx : x < example25Root) : example25F x < 0 := by
  have hc_lt : example25Root < -Real.sqrt (2 / 3) := example25Root_mem_Ioo.2
  have hxr : x ≤ -Real.sqrt (2 / 3) := le_of_lt (lt_trans hx hc_lt)
  have hlt := example25F_strictMonoOn_left hxr (le_of_lt hc_lt) hx
  rwa [example25Root_spec] at hlt

/-- On the troubled interval `(example25Root, 0)`, `example25F(x) f''(x) < 0`. -/
theorem example25_troubled_interval :
    ∀ x ∈ Set.Ioo example25Root 0, example25F x * deriv (deriv example25F) x < 0 := by
  intro x hx
  have hfx : 0 < example25F x := example25_pos_of_gt hx.1
  rw [example25F_second_deriv]
  nlinarith [hx.2]

/-- Explicit non-convergent Newton--Raphson orbit in `(0, +∞)` starting at `x₀ = 1`
(`1, 0, 1, 0, ...`), illustrating why `[0, +∞)` can fail to converge to `example25Root`. -/
theorem example25_nonconvergent_positive_seed :
    ¬ ∃ L : ℝ, Tendsto (newtonSeq example25F (-2) 2 1) atTop (𝓝 L) := by
  have hstep1 : (1 : ℝ) - example25F 1 / deriv example25F 1 = 0 := by
    rw [example25F_deriv_eq, example25F_apply]
    norm_num
  have hstep0 : (0 : ℝ) - example25F 0 / deriv example25F 0 = 1 := by
    rw [example25F_deriv_eq, example25F_apply]
    norm_num
  have hev_odd : ∀ k : ℕ,
      newtonSeq example25F (-2) 2 1 (2 * k) = 1 ∧
        newtonSeq example25F (-2) 2 1 (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : newtonSeq example25F (-2) 2 1 0 = 1 := rfl
      have hmem0 : newtonSeq example25F (-2) 2 1 0 ∈ Set.Ioo (-2 : ℝ) 2 := by
        rw [h0]
        constructor <;> norm_num
      have h1 : newtonSeq example25F (-2) 2 1 1 = 0 := by
        rw [newtonSeq_succ_of_mem_Ioo hmem0, h0]
        exact hstep1
      exact ⟨h0, h1⟩
    | succ k ih =>
      have hev_idx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have hmem1 : newtonSeq example25F (-2) 2 1 (2 * k + 1) ∈ Set.Ioo (-2 : ℝ) 2 := by
        rw [ih.2]
        constructor <;> norm_num
      have hev : newtonSeq example25F (-2) 2 1 (2 * (k + 1)) = 1 := by
        rw [hev_idx, newtonSeq_succ_of_mem_Ioo hmem1, ih.2]
        exact hstep0
      have hmem2 : newtonSeq example25F (-2) 2 1 (2 * (k + 1)) ∈ Set.Ioo (-2 : ℝ) 2 := by
        rw [hev]
        constructor <;> norm_num
      have hodd : newtonSeq example25F (-2) 2 1 (2 * (k + 1) + 1) = 0 := by
        rw [newtonSeq_succ_of_mem_Ioo hmem2, hev]
        exact hstep1
      exact ⟨hev, hodd⟩
  rintro ⟨L, hlim⟩
  have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h_even : Tendsto (fun k : ℕ ↦ newtonSeq example25F (-2) 2 1 (2 * k)) atTop (𝓝 L) :=
    hlim.comp h2
  have h_odd : Tendsto (fun k : ℕ ↦ newtonSeq example25F (-2) 2 1 (2 * k + 1)) atTop (𝓝 L) :=
    hlim.comp h21
  have h_eq1 : (fun k : ℕ ↦ newtonSeq example25F (-2) 2 1 (2 * k)) = fun _ ↦ 1 := by
    ext k
    exact (hev_odd k).1
  have h_eq0 : (fun k : ℕ ↦ newtonSeq example25F (-2) 2 1 (2 * k + 1)) = fun _ ↦ 0 := by
    ext k
    exact (hev_odd k).2
  rw [h_eq1] at h_even
  rw [h_eq0] at h_odd
  have hL1 : L = 1 := tendsto_nhds_unique h_even tendsto_const_nhds
  have hL0 : L = 0 := tendsto_nhds_unique h_odd tendsto_const_nhds
  linarith

/-- For every `a ≤ -2`, `example25F` satisfies all left-interval convergence hypotheses on
`[a, example25Root]` with unique root `example25Root`. -/
theorem example25_satisfies_theorem2_1 {a : ℝ} (ha : a ≤ -2) :
    a < example25Root ∧
      (∀ x ∈ Set.Icc a example25Root, example25F x = 0 ↔ x = example25Root) ∧
      DifferentiableOn ℝ example25F (Set.Ioo a example25Root) ∧
      DifferentiableOn ℝ (deriv example25F) (Set.Ioo a example25Root) ∧
      (∀ x ∈ Set.Ioo a example25Root, 0 ≤ example25F x * deriv (deriv example25F) x) ∧
      (∀ x ∈ Set.Ico a example25Root,
        example25F x * derivWithin example25F (Set.Icc a example25Root) x < 0) ∧
      derivWithin example25F (Set.Iic example25Root) example25Root ≠ 0 := by
  have hc_lt_r : example25Root < -Real.sqrt (2 / 3) := example25Root_mem_Ioo.2
  have ha_lt : a < example25Root := lt_of_le_of_lt ha example25Root_mem_Ioo.1
  have hc_unique : ∀ x ∈ Set.Icc a example25Root, example25F x = 0 ↔ x = example25Root :=
    fun x _ ↦ ⟨example25Root_unique, fun h ↦ h ▸ example25Root_spec⟩
  have hf_diff : DifferentiableOn ℝ example25F (Set.Ioo a example25Root) :=
    fun x _ ↦ (example25F_hasDerivAt x).differentiableAt.differentiableWithinAt
  have hf_diff2 : DifferentiableOn ℝ (deriv example25F) (Set.Ioo a example25Root) := by
    rw [example25F_deriv_eq]
    intro x _
    exact (((hasDerivAt_pow 2 x).const_mul 3).sub_const 2).differentiableAt.differentiableWithinAt
  have hr_sq : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have h_prod2 : ∀ x ∈ Set.Ioo a example25Root,
      0 ≤ example25F x * deriv (deriv example25F) x := by
    intro x hx
    have hfx : example25F x < 0 := example25_neg_of_lt hx.2
    have hx_neg : x < 0 := by linarith [hx.2, hc_lt_r]
    rw [example25F_second_deriv]
    nlinarith
  have h_prod1 : ∀ x ∈ Set.Ico a example25Root,
      example25F x * derivWithin example25F (Set.Icc a example25Root) x < 0 := by
    intro x hx
    have hfx : example25F x < 0 := example25_neg_of_lt hx.2
    rw [(example25F_hasDerivAt x).differentiableAt.derivWithin
      (uniqueDiffOn_Icc ha_lt x (Ico_subset_Icc_self hx)), example25F_deriv_eq]
    have hx_lt_r : x < -Real.sqrt (2 / 3) := lt_trans hx.2 hc_lt_r
    have hd_pos : 0 < 3 * x ^ 2 - 2 := by nlinarith
    exact mul_neg_of_neg_of_pos hfx hd_pos
  have h_deriv_left : derivWithin example25F (Set.Iic example25Root) example25Root ≠ 0 := by
    rw [(example25F_hasDerivAt example25Root).differentiableAt.derivWithin
      (uniqueDiffWithinAt_Iic example25Root), example25F_deriv_eq]
    have hd_pos : 0 < 3 * example25Root ^ 2 - 2 := by nlinarith
    exact hd_pos.ne'
  exact ⟨ha_lt, hc_unique, hf_diff, hf_diff2, h_prod2, h_prod1, h_deriv_left⟩

/-- Global monotone convergence of Newton--Raphson to `example25Root` on `[a, example25Root]` for
every `a ≤ -2` and every `x₀ ∈ [a, example25Root]`. -/
theorem example25_tendsto_of_le_neg_two {a x₀ : ℝ} (ha : a ≤ -2)
    (hx₀ : x₀ ∈ Set.Icc a example25Root) :
    Tendsto (newtonSeq example25F a example25Root x₀) atTop (𝓝 example25Root) ∧
      Monotone (newtonSeq example25F a example25Root x₀) := by
  obtain ⟨ha_lt, hc_unique, hf_diff, hf_diff2, h_prod2, h_prod1, h_deriv_left⟩ :=
    example25_satisfies_theorem2_1 ha
  refine ⟨theorem2_1 a example25Root ha_lt hc_unique hf_diff hf_diff2 h_prod2 h_prod1
    h_deriv_left hx₀, ?_⟩
  exact (remark2_3_left a example25Root ha_lt hc_unique hf_diff hf_diff2 h_prod2 h_prod1
    h_deriv_left hx₀).2.2.2

/-- Far-seed convergence from `x₀ = -400` for `example25F`, together with the exact rational first
iterate `x₁ = -64000001 / 239999 = -266.6677819490915...`. -/
theorem example25_far_seed_neg400 :
    Tendsto (newtonSeq example25F (-400) example25Root (-400)) atTop (𝓝 example25Root) ∧
      newtonSeq example25F (-400) example25Root (-400) 0 = -400 ∧
      newtonSeq example25F (-400) example25Root (-400) 1 = -64000001 / 239999 := by
  have ha : (-400 : ℝ) ≤ -2 := by norm_num
  have ha_lt : (-400 : ℝ) < example25Root := by linarith [example25Root_mem_Ioo.1]
  have hx₀ : (-400 : ℝ) ∈ Set.Icc (-400 : ℝ) example25Root := left_mem_Icc.mpr (le_of_lt ha_lt)
  refine ⟨(example25_tendsto_of_le_neg_two ha hx₀).1, rfl, ?_⟩
  rw [newtonSeq_succ, newtonSeq_zero,
    (example25F_hasDerivAt (-400)).differentiableAt.derivWithin (uniqueDiffOn_Icc ha_lt (-400) hx₀),
    example25F_deriv_eq, example25F_apply]
  norm_num

end Example25

end Papers.arxiv_2112_04898
