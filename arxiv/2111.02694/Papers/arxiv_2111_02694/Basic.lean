module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hiroki Takahasi, "Hausdorff dimension of sets with restricted, slowly growing partial quotients",
arXiv:2111.02694v1, https://arxiv.org/abs/2111.02694v1, Proc. Amer. Math. Soc. (2023),
DOI: https://doi.org/10.1090/proc/15579. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.GaussMap.HirstDimension

/-!
# Restricted, Slowly Growing Partial-Quotient Sets and Hirst Upper Bounds

Formalizes the target set $G(B, f)$ of irrational numbers in $(0, 1)$ whose partial quotients lie
in $B \subseteq \mathbb{N}_+$, obey the upper growth bound $a_n(x) \le f(n)$ for all $n \ge 1$,
and diverge to $+\infty$ as $n \to \infty$, together with its basic inclusion properties and the
universal Hausdorff dimension upper bound $\dim_{\mathrm{H}} G(B, f) \le \tau(B) / 2$.

## Main declarations

- `slowlyGrowingPartialQuotientSet`, `slowlyGrowingPartialQuotientSet_def`,
  `mem_slowlyGrowingPartialQuotientSet_iff`:
  definition and membership characterization of $G(B, f)$.
- `slowlyGrowingPartialQuotientSet_subset_divergentPartialQuotientSet`,
  `slowlyGrowingPartialQuotientSet_subset_irrationalUnitInterval`,
  `slowlyGrowingPartialQuotientSet_mono_set`, `slowlyGrowingPartialQuotientSet_mono_bound`:
  set inclusions and monotonicity in $B$ and $f$.
- `dimH_slowlyGrowingPartialQuotientSet_le`,
  `dimH_slowlyGrowingPartialQuotientSet_eq_zero_of_exponent_eq_zero`:
  Hirst's upper bound $\dim_{\mathrm{H}} G(B, f) \le \tau(B)/2$ and the zero-exponent case
  $\tau(B) = 0 \implies \dim_{\mathrm{H}} G(B, f) = 0$.

## Source correspondence

In `main.tex` (`arXiv:2111.02694v1`):
- Section 1 (*Introduction*, display for $G(B, f)$ and Theorem 1):
  `slowlyGrowingPartialQuotientSet`, `mem_slowlyGrowingPartialQuotientSet_iff`.
- Section 4 (*Proof of Theorem 1*, Eq. (4.1) and reduction to $\tau(B) > 0$):
  `dimH_slowlyGrowingPartialQuotientSet_le`,
  `dimH_slowlyGrowingPartialQuotientSet_eq_zero_of_exponent_eq_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2111_02694

open GenContFract PaperLib.GenContFract

/-- The set $G(B, f)$ of irrational numbers $x \in \mathbb{I} = (0, 1) \setminus \mathbb{Q}$ whose
partial quotients $a_n(x) = \mathrm{cfDigit}\,x\,n$ ($n \ge 1$) satisfy $a_n(x) \in B$,
$a_n(x) \le f(n)$, and $\lim_{n \to \infty} a_n(x) = \infty$. -/
def slowlyGrowingPartialQuotientSet (B : Set ℕ) (f : ℕ → ℝ) : Set ℝ :=
  {x ∈ divergentPartialQuotientSet B | ∀ n : ℕ, 1 ≤ n → (cfDigit x n : ℝ) ≤ f n}

/-- Definitional unfolding of `slowlyGrowingPartialQuotientSet`. -/
theorem slowlyGrowingPartialQuotientSet_def (B : Set ℕ) (f : ℕ → ℝ) :
    slowlyGrowingPartialQuotientSet B f =
      {x ∈ divergentPartialQuotientSet B | ∀ n : ℕ, 1 ≤ n → (cfDigit x n : ℝ) ≤ f n} := by
  rfl

/-- Membership characterization of `slowlyGrowingPartialQuotientSet`. -/
@[simp, grind =]
theorem mem_slowlyGrowingPartialQuotientSet_iff {B : Set ℕ} {f : ℕ → ℝ} {x : ℝ} :
    x ∈ slowlyGrowingPartialQuotientSet B f ↔
      x ∈ irrationalUnitInterval ∧ (∀ n : ℕ, 1 ≤ n → cfDigit x n ∈ B) ∧
        (∀ n : ℕ, 1 ≤ n → (cfDigit x n : ℝ) ≤ f n) ∧
        Tendsto (fun n ↦ cfDigit x n) atTop atTop := by
  simp only [slowlyGrowingPartialQuotientSet_def, mem_ofPred_eq,
    mem_divergentPartialQuotientSet_iff]
  tauto

/-- Inclusion $G(B, f) \subseteq E(B)$. -/
theorem slowlyGrowingPartialQuotientSet_subset_divergentPartialQuotientSet
    (B : Set ℕ) (f : ℕ → ℝ) :
    slowlyGrowingPartialQuotientSet B f ⊆ divergentPartialQuotientSet B :=
  fun _ hx ↦ hx.1

/-- Inclusion $G(B, f) \subseteq \mathbb{I}$. -/
theorem slowlyGrowingPartialQuotientSet_subset_irrationalUnitInterval
    (B : Set ℕ) (f : ℕ → ℝ) :
    slowlyGrowingPartialQuotientSet B f ⊆ irrationalUnitInterval :=
  (slowlyGrowingPartialQuotientSet_subset_divergentPartialQuotientSet B f).trans
    (divergentPartialQuotientSet_subset_irrationalUnitInterval B)

/-- Monotonicity of $G(B, f)$ in the allowed digit set $B$. -/
theorem slowlyGrowingPartialQuotientSet_mono_set {B₁ B₂ : Set ℕ} (hB : B₁ ⊆ B₂) (f : ℕ → ℝ) :
    slowlyGrowingPartialQuotientSet B₁ f ⊆ slowlyGrowingPartialQuotientSet B₂ f :=
  fun _ hx ↦ ⟨divergentPartialQuotientSet_mono hB hx.1, hx.2⟩

/-- Monotonicity of $G(B, f)$ in the upper growth bound $f$. -/
theorem slowlyGrowingPartialQuotientSet_mono_bound (B : Set ℕ) {f₁ f₂ : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → f₁ n ≤ f₂ n) :
    slowlyGrowingPartialQuotientSet B f₁ ⊆ slowlyGrowingPartialQuotientSet B f₂ :=
  fun _ hx ↦ ⟨hx.1, fun n hn ↦ (hx.2 n hn).trans (hf n hn)⟩

/-- Hirst's upper bound specialized to $G(B, f)$:
$\dim_{\mathrm{H}} G(B, f) \le \tau(B) / 2$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_le (B : Set ℕ) (f : ℕ → ℝ) :
    dimH (slowlyGrowingPartialQuotientSet B f) ≤ ENNReal.ofReal (exponentOfConvergence B / 2) :=
  (dimH_mono (slowlyGrowingPartialQuotientSet_subset_divergentPartialQuotientSet B f)).trans
    (dimH_divergentPartialQuotientSet_le B)

/-- When $\tau(B) = 0$, the Hausdorff dimension of $G(B, f)$ vanishes:
$\dim_{\mathrm{H}} G(B, f) = 0$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_eq_zero_of_exponent_eq_zero
    (B : Set ℕ) (f : ℕ → ℝ) (hτ : exponentOfConvergence B = 0) :
    dimH (slowlyGrowingPartialQuotientSet B f) = 0 := by
  have h := dimH_slowlyGrowingPartialQuotientSet_le B f
  rw [hτ, zero_div, ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.mp h

end Papers.arxiv_2111_02694
