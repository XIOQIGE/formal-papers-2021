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

public import PaperLib.NumericalAnalysis.NonlinearEquations.GlobalScalarNewton

/-!
# Section 1: Preliminaries and Averaged Fixed-Point Lemmas

Formalization of Section 1 of Hassan Khandani, *"A convergence condition for Newton-Raphson
method"*, `arXiv:2112.04898v1`:

1. The recursive Newton--Raphson sequence `newtonSeq` on a closed interval `[a, b]`:
   $x_{n+1} = x_n - f(x_n) / f'_{[a,b]}(x_n)$ (Eq. (1.1)).
2. The midpoint-averaged fixed-point iteration `averagedSeq`:
   $x_{n+1} = \frac{1}{2}(x_n + f(x_n))$ (Eq. (1.2)).
3. Monotone convergence of `averagedSeq` on `[a, c]` when $f'(x) \ge -1$ on $(a, c)$ and
   $f(x) > x$ on $[a, c)$ (`lemma1_1`, Lemma 1.1), and on `[c, b]` when $f'(x) \ge -1$ on
   $(c, b)$ and $f(x) < x$ on $(c, b]$ (`lemma1_2`, Lemma 1.2).

## Main declarations

- `Papers.arxiv_2112_04898.newtonSeq`,
  `Papers.arxiv_2112_04898.newtonSeq_def`,
  `Papers.arxiv_2112_04898.newtonSeq_zero`,
  `Papers.arxiv_2112_04898.newtonSeq_succ`,
  `Papers.arxiv_2112_04898.newtonSeq_eq_scalarNewtonIter`,
  `Papers.arxiv_2112_04898.newtonSeq_succ_of_mem_Ioo`
- `Papers.arxiv_2112_04898.averagedSeq`,
  `Papers.arxiv_2112_04898.averagedSeq_def`,
  `Papers.arxiv_2112_04898.averagedSeq_zero`,
  `Papers.arxiv_2112_04898.averagedSeq_succ`,
  `Papers.arxiv_2112_04898.averagedSeq_eq_averagedIter`
- `Papers.arxiv_2112_04898.lemma1_1`
- `Papers.arxiv_2112_04898.lemma1_2`

## Source correspondence

- `2111.tex` (`arXiv:2112.04898v1`, Section 1:
  Eq. (1.1), Eqs. (1.2)–(1.3), Lemma 1.1, Lemma 1.2).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2112_04898

/-- Newton--Raphson sequence `x_{n+1} = x_n - f(x_n) / f'_{[a,b]}(x_n)` on `[a, b]` starting at
`x₀` (Eq. (1.1)). -/
noncomputable def newtonSeq (f : ℝ → ℝ) (a b x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => newtonSeq f a b x₀ n -
      f (newtonSeq f a b x₀ n) / derivWithin f (Set.Icc a b) (newtonSeq f a b x₀ n)

lemma newtonSeq_def (f : ℝ → ℝ) (a b x₀ : ℝ) :
    newtonSeq f a b x₀ = fun n ↦ match n with
      | 0 => x₀
      | k + 1 => newtonSeq f a b x₀ k -
          f (newtonSeq f a b x₀ k) / derivWithin f (Set.Icc a b) (newtonSeq f a b x₀ k) := by
  ext n
  cases n <;> rfl

@[simp, grind =]
lemma newtonSeq_zero (f : ℝ → ℝ) (a b x₀ : ℝ) :
    newtonSeq f a b x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma newtonSeq_succ (f : ℝ → ℝ) (a b x₀ : ℝ) (n : ℕ) :
    newtonSeq f a b x₀ (n + 1) =
      newtonSeq f a b x₀ n -
        f (newtonSeq f a b x₀ n) / derivWithin f (Set.Icc a b) (newtonSeq f a b x₀ n) := rfl

/-- Agreement of `newtonSeq` with `NumericalAnalysis.NonlinearEquations.scalarNewtonIter`. -/
theorem newtonSeq_eq_scalarNewtonIter (f : ℝ → ℝ) (a b x₀ : ℝ) (n : ℕ) :
    newtonSeq f a b x₀ n =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f (Set.Icc a b) x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [newtonSeq_succ, ih, NumericalAnalysis.NonlinearEquations.scalarNewtonIter_succ]

/-- At an interior point `x_n ∈ (a, b)`, the Newton--Raphson step uses the ordinary derivative
`deriv f (x_n)`. -/
theorem newtonSeq_succ_of_mem_Ioo {f : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ}
    (hn : newtonSeq f a b x₀ n ∈ Set.Ioo a b) :
    newtonSeq f a b x₀ (n + 1) =
      newtonSeq f a b x₀ n - f (newtonSeq f a b x₀ n) / deriv f (newtonSeq f a b x₀ n) := by
  rw [newtonSeq_succ, derivWithin_of_mem_nhds
    (mem_of_superset (Ioo_mem_nhds hn.1 hn.2) Ioo_subset_Icc_self)]

/-- Midpoint-averaged fixed-point sequence `x_{n+1} = (x_n + f(x_n)) / 2` starting at `x₀`
(Eq. (1.2)). -/
noncomputable def averagedSeq (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (averagedSeq f x₀ n + f (averagedSeq f x₀ n)) / 2

lemma averagedSeq_def (f : ℝ → ℝ) (x₀ : ℝ) :
    averagedSeq f x₀ = fun n ↦ match n with
      | 0 => x₀
      | k + 1 => (averagedSeq f x₀ k + f (averagedSeq f x₀ k)) / 2 := by
  ext n
  cases n <;> rfl

@[simp, grind =]
lemma averagedSeq_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    averagedSeq f x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma averagedSeq_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    averagedSeq f x₀ (n + 1) = (averagedSeq f x₀ n + f (averagedSeq f x₀ n)) / 2 := rfl

/-- Agreement of `averagedSeq` with `NumericalAnalysis.NonlinearEquations.averagedIter`. -/
theorem averagedSeq_eq_averagedIter (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    averagedSeq f x₀ n = NumericalAnalysis.NonlinearEquations.averagedIter f x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [averagedSeq_succ, ih, NumericalAnalysis.NonlinearEquations.averagedIter_succ]

/-- Convergence of the midpoint-averaged iteration `x_{n+1} = (x_n + f(x_n)) / 2` to the unique
fixed point `c` on `[a, c]` when `f` is continuous on `[a, c]`, differentiable on `(a, c)` with
`f'(x) ≥ -1`, `f(x) > x` on `[a, c)`, and `x₀ ∈ [a, c)` (Lemma 1.1). -/
theorem lemma1_1 {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_deriv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv f x)
    (hf_gt : ∀ x ∈ Set.Ico a c, x < f x)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = x ↔ x = c)
    (hx₀ : x₀ ∈ Set.Ico a c) :
    Tendsto (averagedSeq f x₀) atTop (𝓝 c) := by
  have hac : a < c := lt_of_le_of_lt hx₀.1 hx₀.2
  have hc_fix : f c = c := (hc_unique c ⟨le_of_lt hac, le_rfl⟩).mpr rfl
  have heq : averagedSeq f x₀ = NumericalAnalysis.NonlinearEquations.averagedIter f x₀ :=
    funext (averagedSeq_eq_averagedIter f x₀)
  rw [heq]
  exact NumericalAnalysis.NonlinearEquations.tendsto_averagedIter_of_deriv_ge_neg_one_left
    a c hf_cont hf_diff hf_deriv hf_gt hc_fix (Ico_subset_Icc_self hx₀)

/-- Convergence of the midpoint-averaged iteration `x_{n+1} = (x_n + f(x_n)) / 2` to the unique
fixed point `c` on `[c, b]` when `f` is continuous on `[c, b]`, differentiable on `(c, b)` with
`f'(x) ≥ -1`, `f(x) < x` on `(c, b]`, and `x₀ ∈ (c, b]` (Lemma 1.2). -/
theorem lemma1_2 {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc c b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_deriv : ∀ x ∈ Set.Ioo c b, -1 ≤ deriv f x)
    (hf_lt : ∀ x ∈ Set.Ioc c b, f x < x)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = x ↔ x = c)
    (hx₀ : x₀ ∈ Set.Ioc c b) :
    Tendsto (averagedSeq f x₀) atTop (𝓝 c) := by
  have hcb : c < b := lt_of_lt_of_le hx₀.1 hx₀.2
  have hc_fix : f c = c := (hc_unique c ⟨le_rfl, le_of_lt hcb⟩).mpr rfl
  have heq : averagedSeq f x₀ = NumericalAnalysis.NonlinearEquations.averagedIter f x₀ :=
    funext (averagedSeq_eq_averagedIter f x₀)
  rw [heq]
  exact NumericalAnalysis.NonlinearEquations.tendsto_averagedIter_of_deriv_ge_neg_one_right
    c b hf_cont hf_diff hf_deriv hf_lt hc_fix (Ioc_subset_Icc_self hx₀)

end Papers.arxiv_2112_04898
