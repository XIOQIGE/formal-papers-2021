module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hiroki Takahasi, "Hausdorff dimension of sets with restricted, slowly growing partial quotients",
arXiv:2111.02694v1, https://arxiv.org/abs/2111.02694v1, Proc. Amer. Math. Soc. (2023),
DOI: https://doi.org/10.1090/proc/15579. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2111_02694.Basic
public import Papers.arxiv_2111_02694.FrostmanBound

/-!
# Main Theorem and Wang–Wu Corollary for Restricted, Slowly Growing Partial Quotients

Formalizes the headline theorem (Theorem 1) and its immediate corollary solving Hirst's
conjecture (originally proved by Wang and Wu) from Hiroki Takahasi, *"Hausdorff dimension of sets
with restricted, slowly growing partial quotients"* (`arXiv:2111.02694v1`):

1. **Main Theorem (`dimH_slowlyGrowingPartialQuotientSet`,
   `dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici`)**: for any $B \subseteq \mathbb{N}$ and any
   function $f \colon \mathbb{N} \to [\min(B \cap \mathbb{N}_+), \infty)$ with
   $\lim_{n \to \infty} f(n) = \infty$,
   $$
     \dim_{\mathrm{H}} G(B, f) = \frac{\tau(B)}{2}.
   $$
2. **Wang–Wu Corollary (`dimH_divergentPartialQuotientSet`)**: combining the Main Theorem with
   $G(B, f) \subseteq E(B)$ and Hirst's upper bound $\dim_{\mathrm{H}} E(B) \le \tau(B)/2$ yields
   $$
     \dim_{\mathrm{H}} E(B) = \frac{\tau(B)}{2}.
   $$
3. **Specializations & Non-Vacuity / Sharpness Witnesses**: concrete evaluations for
   $B = \mathbb{N}_+$ ($\dim_{\mathrm{H}} G(\mathbb{N}_+, f) = 1/2$), power sets
   $B = \{k^b : k \ge 1\}$ ($\dim_{\mathrm{H}} = 1/(2b)$), squares $B = \{k^2 : k \ge 1\}$
   ($\dim_{\mathrm{H}} = 1/4$), logarithmic slow growth $f(n) = \log(n + 3)$, and sharpness of
   $\lim_{n \to \infty} f(n) = \infty$.

## Main declarations

- `dimH_slowlyGrowingPartialQuotientSet`, `dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici`:
  Theorem 1 (Main Theorem) of Takahasi (`arXiv:2111.02694v1`).
- `dimH_divergentPartialQuotientSet`:
  Wang–Wu identity $\dim_{\mathrm{H}} E(B) = \tau(B) / 2$ deduced from Theorem 1.
- `dimH_slowlyGrowingPartialQuotientSet_Ici_one`, `dimH_slowlyGrowingPartialQuotientSet_pow`,
  `dimH_slowlyGrowingPartialQuotientSet_sq`, `slowlyGrowingPartialQuotientSet_log_witness`,
  `slowlyGrowingPartialQuotientSet_bounded_f_counterexample`:
  specializations and domain-authentic non-vacuity / sharpness checks.

## Source correspondence

In `main.tex` (`arXiv:2111.02694v1`):
- Section 1 (*Introduction*, Theorem 1): `dimH_slowlyGrowingPartialQuotientSet`,
  `dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici`.
- Section 1 (*Introduction*, paragraph immediately following Theorem 1):
  `dimH_divergentPartialQuotientSet`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2111_02694

open GenContFract PaperLib.GenContFract

/-- **Theorem 1 (Main Theorem)**: for any $B \subseteq \mathbb{N}$ and any function
$f \colon \mathbb{N} \to \mathbb{R}$ satisfying $\min(B \cap \mathbb{N}_+) \le f(n)$ for all
$n \ge 1$ and $\lim_{n \to \infty} f(n) = \infty$, the set $G(B, f)$ has Hausdorff dimension
$\tau(B) / 2$. -/
theorem dimH_slowlyGrowingPartialQuotientSet {B : Set ℕ} {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) ≤ f n)
    (hf_tendsto : Tendsto f atTop atTop) :
    dimH (slowlyGrowingPartialQuotientSet B f) = ENNReal.ofReal (exponentOfConvergence B / 2) :=
  le_antisymm (dimH_slowlyGrowingPartialQuotientSet_le B f)
    (dimH_slowlyGrowingPartialQuotientSet_ge hf_ge hf_tendsto)

/-- **Theorem 1 (Main Theorem, positive-integer form)**: when $B \subseteq \mathbb{N}_+$
(`B ⊆ Set.Ici 1`) and $f \colon \mathbb{N} \to [\min B, \infty)$ satisfies
$\lim_{n \to \infty} f(n) = \infty$, $\dim_{\mathrm{H}} G(B, f) = \tau(B) / 2$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici {B : Set ℕ} (hB : B ⊆ Set.Ici 1)
    {f : ℕ → ℝ} (hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf B : ℕ) : ℝ) ≤ f n)
    (hf_tendsto : Tendsto f atTop atTop) :
    dimH (slowlyGrowingPartialQuotientSet B f) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  refine dimH_slowlyGrowingPartialQuotientSet (fun n hn ↦ ?_) hf_tendsto
  rw [Set.inter_eq_left.mpr hB]
  exact hf_ge n hn

/-- **Corollary (Wang–Wu Theorem / Hirst's First Conjecture)**: for any $B \subseteq \mathbb{N}$,
$\dim_{\mathrm{H}} E(B) = \tau(B) / 2$, deduced from $G(B, f) \subseteq E(B)$ with
$f(n) = \min(B \cap \mathbb{N}_+) + n$ and Hirst's upper bound. -/
theorem dimH_divergentPartialQuotientSet (B : Set ℕ) :
    dimH (divergentPartialQuotientSet B) = ENNReal.ofReal (exponentOfConvergence B / 2) := by
  let f : ℕ → ℝ := fun n ↦ ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) + (n : ℝ)
  have hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) ≤ f n := fun n _ ↦ by
    dsimp only [f]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_tendsto : Tendsto f atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hlo : ENNReal.ofReal (exponentOfConvergence B / 2) ≤
      dimH (divergentPartialQuotientSet B) := by
    rw [← dimH_slowlyGrowingPartialQuotientSet hf_ge hf_tendsto]
    exact dimH_mono (slowlyGrowingPartialQuotientSet_subset_divergentPartialQuotientSet B f)
  exact le_antisymm (dimH_divergentPartialQuotientSet_le B) hlo

/-- Specialization to all positive integers $B = \mathbb{N}_+$: for any slow-growth function
$f \colon \mathbb{N} \to [1, \infty)$ with $\lim_{n \to \infty} f(n) = \infty$,
$\dim_{\mathrm{H}} G(\mathbb{N}_+, f) = 1 / 2$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_Ici_one {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n) (hf_tendsto : Tendsto f atTop atTop) :
    dimH (slowlyGrowingPartialQuotientSet (Set.Ici 1) f) = 1 / 2 := by
  have hsInf : sInf (Set.Ici (1 : ℕ)) = 1 := csInf_Ici
  have h := dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici Subset.rfl
    (fun n hn ↦ by rw [hsInf, Nat.cast_one]; exact hf_ge n hn) hf_tendsto
  rw [exponentOfConvergence_Ici_one] at h
  simpa [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two] using h

/-- Specialization to $b$-th powers $B = \{k^b : k \ge 1\}$ ($b \ge 1$):
$\dim_{\mathrm{H}} G(\{k^b : k \ge 1\}, f) = 1 / (2b)$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_pow {b : ℕ} (hb : 1 ≤ b) {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n) (hf_tendsto : Tendsto f atTop atTop) :
    dimH (slowlyGrowingPartialQuotientSet ((fun k : ℕ ↦ k ^ b) '' Set.Ici 1) f) =
      ENNReal.ofReal (1 / (2 * (b : ℝ))) := by
  let B : Set ℕ := (fun k : ℕ ↦ k ^ b) '' Set.Ici 1
  have hB_sub : B ⊆ Set.Ici 1 := by
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.one_le_pow b k hk
  have hsInf : sInf B = 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ⟨1, Set.mem_Ici.mpr le_rfl, one_pow b⟩
    · exact le_csInf ⟨1, 1, Set.mem_Ici.mpr le_rfl, one_pow b⟩ fun _ hm ↦ hB_sub hm
  have h := dimH_slowlyGrowingPartialQuotientSet_of_subset_Ici hB_sub
    (fun n hn ↦ by rw [hsInf, Nat.cast_one]; exact hf_ge n hn) hf_tendsto
  rw [exponentOfConvergence_pow hb] at h
  rwa [show (1 / (b : ℝ)) / 2 = 1 / (2 * (b : ℝ)) by ring] at h

/-- Specialization to squares $B = \{k^2 : k \ge 1\}$:
$\dim_{\mathrm{H}} G(\{k^2 : k \ge 1\}, f) = 1 / 4$. -/
theorem dimH_slowlyGrowingPartialQuotientSet_sq {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n) (hf_tendsto : Tendsto f atTop atTop) :
    dimH (slowlyGrowingPartialQuotientSet ((fun k : ℕ ↦ k ^ 2) '' Set.Ici 1) f) = 1 / 4 := by
  have h := dimH_slowlyGrowingPartialQuotientSet_pow (b := 2) (by omega) hf_ge hf_tendsto
  refine h.trans ?_
  norm_num [ENNReal.ofReal_div_of_pos]

/-- Domain-authentic joint non-vacuity witness: for the slowly growing function
$f(n) = \log(n + 3)$, $G(\mathbb{N}_+, f)$ is nonempty of Hausdorff dimension $1/2$ and
$G(\{k^2 : k \ge 1\}, f)$ has Hausdorff dimension $1/4$. -/
theorem slowlyGrowingPartialQuotientSet_log_witness :
    let f : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 3)
    dimH (slowlyGrowingPartialQuotientSet (Set.Ici 1) f) = 1 / 2 ∧
      dimH (slowlyGrowingPartialQuotientSet ((fun k : ℕ ↦ k ^ 2) '' Set.Ici 1) f) = 1 / 4 ∧
      (slowlyGrowingPartialQuotientSet (Set.Ici 1) f).Nonempty := by
  dsimp only
  let f : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 3)
  have hf_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n := fun n hn ↦ by
    dsimp only [f]
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (by omega : 4 ≤ n + 3)
    have hlog4 : 1 ≤ Real.log 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [one_div] at hhalf ⊢
        exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp hhalf
      have hexp4 : Real.exp 1 ≤ 4 := by
        have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos 1) hexp4
      rwa [Real.log_exp] at h
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hf_tendsto : Tendsto f atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdim1 := dimH_slowlyGrowingPartialQuotientSet_Ici_one hf_ge hf_tendsto
  have hdim2 := dimH_slowlyGrowingPartialQuotientSet_sq hf_ge hf_tendsto
  have hne : (slowlyGrowingPartialQuotientSet (Set.Ici 1) f).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, dimH_empty] at hdim1
    exact (ENNReal.div_pos (by simp) (by simp)).ne hdim1
  exact ⟨hdim1, hdim2, hne⟩

/-- Sharpness of $\lim_{n \to \infty} f(n) = \infty$: if $f(n) = 2$ is bounded, then
$G(\mathbb{N}_+, f) = \emptyset$ and $\dim_{\mathrm{H}} G(\mathbb{N}_+, f) = 0 \ne 1/2$. -/
theorem slowlyGrowingPartialQuotientSet_bounded_f_counterexample :
    slowlyGrowingPartialQuotientSet (Set.Ici 1) (fun _ ↦ 2) = ∅ ∧
      dimH (slowlyGrowingPartialQuotientSet (Set.Ici 1) (fun _ ↦ 2)) = 0 := by
  have hemp : slowlyGrowingPartialQuotientSet (Set.Ici 1) (fun _ ↦ 2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_, _, hle, htend⟩ := mem_slowlyGrowingPartialQuotientSet_iff.mp hx
    obtain ⟨n, hn3, hn1⟩ := ((htend.eventually_ge_atTop 3).and (eventually_ge_atTop 1)).exists
    have h2 : (cfDigit x n : ℝ) ≤ 2 := hle n hn1
    have h3 : (3 : ℝ) ≤ (cfDigit x n : ℝ) := by exact_mod_cast hn3
    linarith
  exact ⟨hemp, by rw [hemp, dimH_empty]⟩

end Papers.arxiv_2111_02694
