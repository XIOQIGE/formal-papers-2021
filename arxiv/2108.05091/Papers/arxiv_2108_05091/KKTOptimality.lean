module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2108_05091.TotalVariation

import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Outer Region-of-Interest Boxes, Exact Lagrangian Partials, and KKT Necessity

Formalization of Section III.A (rectangular region-of-interest box `afdBox`, box-constrained
Lagrangian `\eqref{langrangian}`, `NonlinearProgram.IsKKTPoint` bridge, first-order KKT
optimality conditions `\eqref{comp}`, and unconditional KKT necessity) of Ioannis Tzortzis and
Marios M. Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain Systems: A
Distributionally Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `afdBox`, `afdBox_def`, `mem_afdBox_iff`, `isCompact_afdBox`, `convex_afdBox`,
  `afdBox_nonempty_iff`, `momentOverlapBound_le_choose_two`: outer rectangular region-of-interest
  box `∏ j, [α j, β j] × [γ j, δ j]`, its topological and convex properties, and the universal
  `(n_f + 1).choose 2` upper bound on `momentOverlapBound`.
- `afdLagrangian`, `afdLagrangian_def`, `afdNonlinearProgram`, `afdNonlinearProgram_def`,
  `afdNonlinearProgram_isFeasible_iff`, `neg_afdNonlinearProgram_lagrangian`: box-constrained
  Lagrangian and its `NonlinearProgram` equivalence.
- `afdPartialMu`, `afdPartialMu_def`, `afdPartialSigma`, `afdPartialSigma_def`,
  `hasDerivAt_momentOverlapBound_mu`, `hasDerivAt_afdLagrangian_mu`, `deriv_afdLagrangian_mu`,
  `hasDerivAt_momentOverlapBound_sigma`, `hasDerivAt_afdLagrangian_sigma`,
  `deriv_afdLagrangian_sigma`: closed-form partial derivatives with respect to $\tilde{\mu}_j$ and
  $\tilde{\sigma}_j$.
- `IsAFDKKTPoint`, `isAFDKKTPoint_def`, `isAFDKKTPoint_iff`, `isAFDKKTPoint_iff_partials`,
  `afdNonlinearProgram_isKKTPoint_iff`: first-order KKT conditions for maximizing
  `momentOverlapBound` over `afdBox`, equivalence with the explicit rational partial-derivative
  equations, and equivalence with `Optimization.NonlinearProgram.IsKKTPoint`.
- `exists_isMaxOn_momentOverlapBound_afdBox`, `momentOverlapBound_mono_sigma`,
  `isMaxOn_afdBox_with_upper_sigma`, `sigma_eq_delta_of_isLocalMaxOn_afdBox`,
  `exists_multipliers_isAFDKKTPoint_of_isLocalMaxOn`, `exists_isMaxOn_and_isAFDKKTPoint_afdBox`,
  `IsAFDKKTPoint.mu_boundary_or_interior`, `IsAFDKKTPoint.sigma_boundary_or_interior`:
  global maximizer existence, monotonicity in $\sigma$, upper-sigma reduction, unconditional KKT
  necessity, and complementary-slackness trichotomies.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`, Section III.A):
- `` (lines 249–252): `afdBox`, `isCompact_afdBox`, `convex_afdBox`,
  `afdBox_nonempty_iff`, `momentOverlapBound_le_choose_two`.
- `` (lines 265–268): `afdLagrangian`, `afdNonlinearProgram`,
  `afdNonlinearProgram_isFeasible_iff`, `neg_afdNonlinearProgram_lagrangian`.
- `` (``, ``, ``, ``,
  ``, ``, lines 282–302): `afdPartialMu`, `afdPartialSigma`,
  `deriv_afdLagrangian_mu`, `deriv_afdLagrangian_sigma`, `IsAFDKKTPoint`,
  `isAFDKKTPoint_iff_partials`, `afdNonlinearProgram_isKKTPoint_iff`,
  `exists_isMaxOn_momentOverlapBound_afdBox`, `momentOverlapBound_mono_sigma`,
  `isMaxOn_afdBox_with_upper_sigma`, `sigma_eq_delta_of_isLocalMaxOn_afdBox`,
  `exists_multipliers_isAFDKKTPoint_of_isLocalMaxOn`, `exists_isMaxOn_and_isAFDKKTPoint_afdBox`,
  `IsAFDKKTPoint.mu_boundary_or_interior`, `IsAFDKKTPoint.sigma_boundary_or_interior`.

## Formalization Notes

See `Papers/arxiv_2108_05091/KKTCounterexamples.lean` and `README.md#formalization-notes` for
counterexamples and repaired optimality theorems concerning the upper-bound argmax discrepancy
(Section III.A, lines 258–261) and non-concavity / KKT non-sufficiency (Section III.A, lines 262,
282, 303).
-/

public section

open Filter MeasureTheory Optimization ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2108_05091

/-! ### 1. Outer Region-of-Interest Box -/

section BoxAndArgmaxComparison

/-- Outer rectangular region-of-interest box
$\prod_{j=0}^{n_f} [\alpha_j, \beta_j] \times [\gamma_j, \delta_j]$ in
$(\mathbb{R}^{n_f + 1}) \times (\mathbb{R}^{n_f + 1})$. -/
def afdBox {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    Set ((Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ)) :=
  {p | ∀ j, p.1 j ∈ Set.Icc (α j) (β j) ∧ p.2 j ∈ Set.Icc (γ j) (δ j)}

/-- Definitional unfolding of `afdBox`. -/
theorem afdBox_def {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    afdBox α β γ δ =
      {p | ∀ j, p.1 j ∈ Set.Icc (α j) (β j) ∧ p.2 j ∈ Set.Icc (γ j) (δ j)} := by rfl

@[simp, grind =]
theorem mem_afdBox_iff {n_f : ℕ} {α β γ δ : Fin (n_f + 1) → ℝ}
    {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ)} :
    p ∈ afdBox α β γ δ ↔ ∀ j, p.1 j ∈ Set.Icc (α j) (β j) ∧ p.2 j ∈ Set.Icc (γ j) (δ j) :=
  Iff.rfl

private lemma afdBox_eq_pi_prod {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    afdBox α β γ δ =
      (Set.univ.pi fun j ↦ Set.Icc (α j) (β j)) ×ˢ
        (Set.univ.pi fun j ↦ Set.Icc (γ j) (δ j)) := by
  ext p
  simp only [mem_afdBox_iff, Set.mem_prod, Set.mem_univ_pi]
  exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩

/-- Compactness of `afdBox α β γ δ`. -/
theorem isCompact_afdBox {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    IsCompact (afdBox α β γ δ) := by
  rw [afdBox_eq_pi_prod]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Convexity of `afdBox α β γ δ`. -/
theorem convex_afdBox {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    Convex ℝ (afdBox α β γ δ) := by
  rw [afdBox_eq_pi_prod]
  exact (convex_pi fun _ _ ↦ convex_Icc _ _).prod (convex_pi fun _ _ ↦ convex_Icc _ _)

/-- `afdBox α β γ δ` is nonempty if and only if $\alpha_j \le \beta_j$ and
$\gamma_j \le \delta_j$ for every $j$. -/
theorem afdBox_nonempty_iff {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    (afdBox α β γ δ).Nonempty ↔ (∀ j, α j ≤ β j) ∧ (∀ j, γ j ≤ δ j) :=
  ⟨fun ⟨_, hp⟩ ↦ ⟨fun j ↦ (hp j).1.1.trans (hp j).1.2, fun j ↦ (hp j).2.1.trans (hp j).2.2⟩,
    fun ⟨hαβ, hγδ⟩ ↦ ⟨(α, γ), fun j ↦ ⟨⟨le_rfl, hαβ j⟩, ⟨le_rfl, hγδ j⟩⟩⟩⟩

private lemma sum_Ioi_one_eq_choose_two (n_f : ℕ) :
    (∑ i : Fin (n_f + 1), ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = ((n_f + 1).choose 2 : ℝ) := by
  have hch : pairwiseCommonArea (fun _ : Fin (n_f + 1) ↦ gaussianStdMeasure 0 1) =
      ((n_f + 1).choose 2 : ℝ) := by
    rw [pairwiseCommonArea_eq_choose_two_iff]
    intro _ _; rfl
  rw [← hch, pairwiseCommonArea_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [probTvDist_self, sub_zero]

/-- Universal upper bound `momentOverlapBound μ σ ≤ (n_f + 1).choose 2` for all real parameter
vectors `μ` and `σ`. -/
theorem momentOverlapBound_le_choose_two {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) :
    momentOverlapBound μ σ ≤ ((n_f + 1).choose 2 : ℝ) := by
  rw [momentOverlapBound_def, ← sum_Ioi_one_eq_choose_two n_f]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ momentOverlapPair_le_one _ _ _ _

end BoxAndArgmaxComparison

/-! ### 2. Lagrangian, NonlinearProgram Equivalence, Exact Partials, and KKT Conditions -/

section LagrangianAndPartials

/-- Box-constrained Lagrangian
$\mathbb{L}(\tilde{\mu}, \tilde{\sigma}, \lambda^{\tilde{\mu}}, s^{\tilde{\mu}},
\lambda^{\tilde{\sigma}}, s^{\tilde{\sigma}}) = \mathrm{momentOverlapBound}\,\tilde{\mu}\,
\tilde{\sigma} + \sum_j (\lambda^{\tilde{\mu}}_j (\beta_j - \tilde{\mu}_j) +
s^{\tilde{\mu}}_j (-\alpha_j + \tilde{\mu}_j)) + \sum_j (\lambda^{\tilde{\sigma}}_j
(\delta_j - \tilde{\sigma}_j) + s^{\tilde{\sigma}}_j (-\gamma_j + \tilde{\sigma}_j))$. -/
noncomputable def afdLagrangian {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) : ℝ :=
  momentOverlapBound μ σ +
    ∑ j : Fin (n_f + 1), (lamMu j * (β j - μ j) + sMu j * (-α j + μ j)) +
    ∑ j : Fin (n_f + 1), (lamSigma j * (δ j - σ j) + sSigma j * (-γ j + σ j))

/-- Definitional unfolding of `afdLagrangian`. -/
theorem afdLagrangian_def {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) :
    afdLagrangian α β γ δ μ σ lamMu sMu lamSigma sSigma =
      momentOverlapBound μ σ +
        ∑ j : Fin (n_f + 1), (lamMu j * (β j - μ j) + sMu j * (-α j + μ j)) +
        ∑ j : Fin (n_f + 1), (lamSigma j * (δ j - σ j) + sSigma j * (-γ j + σ j)) := by rfl

/-- Canonical `NonlinearProgram` minimizing `-momentOverlapBound p.1 p.2` subject to the
$4(n_f + 1)$ box inequality constraints $\beta_j - \mu_j \ge 0$, $\mu_j - \alpha_j \ge 0$,
$\delta_j - \sigma_j \ge 0$, $\sigma_j - \gamma_j \ge 0$. -/
noncomputable def afdNonlinearProgram {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    NonlinearProgram ((Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ)) Empty (Fin 4 × Fin (n_f + 1)) where
  obj p := -momentOverlapBound p.1 p.2
  eqCon := isEmptyElim
  ineqCon k p :=
    match k.1 with
    | 0 => β k.2 - p.1 k.2
    | 1 => p.1 k.2 - α k.2
    | 2 => δ k.2 - p.2 k.2
    | 3 => p.2 k.2 - γ k.2

/-- Definitional unfolding of `afdNonlinearProgram`. -/
theorem afdNonlinearProgram_def {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ) :
    afdNonlinearProgram α β γ δ =
      { obj := fun p ↦ -momentOverlapBound p.1 p.2
        eqCon := isEmptyElim
        ineqCon := fun k p ↦
          match k.1 with
          | 0 => β k.2 - p.1 k.2
          | 1 => p.1 k.2 - α k.2
          | 2 => δ k.2 - p.2 k.2
          | 3 => p.2 k.2 - γ k.2 } := by rfl

/-- Feasibility for `afdNonlinearProgram α β γ δ` is equivalent to membership in `afdBox α β γ δ`.
-/
@[grind =]
theorem afdNonlinearProgram_isFeasible_iff {n_f : ℕ} (α β γ δ : Fin (n_f + 1) → ℝ)
    (p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ)) :
    (afdNonlinearProgram α β γ δ).IsFeasible p ↔ p ∈ afdBox α β γ δ := by
  rw [NonlinearProgram.isFeasible_iff, mem_afdBox_iff]
  refine ⟨fun ⟨_, hineq⟩ j ↦ ?_, fun hp ↦ ⟨isEmptyElim, fun ⟨i, j⟩ ↦ ?_⟩⟩
  · exact ⟨⟨sub_nonneg.mp (hineq (1, j)), sub_nonneg.mp (hineq (0, j))⟩,
      ⟨sub_nonneg.mp (hineq (3, j)), sub_nonneg.mp (hineq (2, j))⟩⟩
  · fin_cases i <;> simp only [afdNonlinearProgram]
    · exact sub_nonneg.mpr (hp j).1.2
    · exact sub_nonneg.mpr (hp j).1.1
    · exact sub_nonneg.mpr (hp j).2.2
    · exact sub_nonneg.mpr (hp j).2.1

/-- Negating the `NonlinearProgram` Lagrangian of `afdNonlinearProgram` recovers `afdLagrangian`
exactly. -/
theorem neg_afdNonlinearProgram_lagrangian {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) :
    -((afdNonlinearProgram α β γ δ).lagrangian (μ, σ) isEmptyElim (fun k ↦
      match k.1 with
      | 0 => lamMu k.2 | 1 => sMu k.2 | 2 => lamSigma k.2 | 3 => sSigma k.2)) =
      afdLagrangian α β γ δ μ σ lamMu sMu lamSigma sSigma := by
  let lam : Fin 4 × Fin (n_f + 1) → ℝ := fun k ↦
    match k.1 with | 0 => lamMu k.2 | 1 => sMu k.2 | 2 => lamSigma k.2 | 3 => sSigma k.2
  rw [NonlinearProgram.lagrangian_apply, afdLagrangian_def]
  have heq : (∑ i : Empty, isEmptyElim i * (afdNonlinearProgram α β γ δ).eqCon i (μ, σ)) = 0 :=
    Fintype.sum_empty _
  have hineq : (∑ k : Fin 4 × Fin (n_f + 1),
      lam k * (afdNonlinearProgram α β γ δ).ineqCon k (μ, σ)) =
      ∑ j : Fin (n_f + 1), (lamMu j * (β j - μ j) + sMu j * (-α j + μ j)) +
      ∑ j : Fin (n_f + 1), (lamSigma j * (δ j - σ j) + sSigma j * (-γ j + σ j)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [afdNonlinearProgram, lam]; simp_rw [add_assoc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change -(-(momentOverlapBound μ σ) -
    (∑ i : Empty, isEmptyElim i * (afdNonlinearProgram α β γ δ).eqCon i (μ, σ)) -
    (∑ k : Fin 4 × Fin (n_f + 1),
      lam k * (afdNonlinearProgram α β γ δ).ineqCon k (μ, σ))) = _
  rw [heq, hineq]; ring

/-- Closed-form partial derivative of `momentOverlapBound` with respect to $\tilde{\mu}_j$:
$\sum_{i \neq j} \frac{(\tilde{\mu}_i - \tilde{\mu}_j)(\tilde{\mu}_i^2 + \tilde{\mu}_i
\tilde{\mu}_j + \tilde{\sigma}_i^2 + \tilde{\sigma}_j^2)}{(\tilde{\mu}_j^2 + \tilde{\mu}_i^2 +
\tilde{\sigma}_i^2 + \tilde{\sigma}_j^2)^2}$. -/
noncomputable def afdPartialMu {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ)
    (j : Fin (n_f + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.erase j,
    ((μ i - μ j) * (μ i ^ 2 + μ i * μ j + σ i ^ 2 + σ j ^ 2)) /
      (μ j ^ 2 + μ i ^ 2 + σ i ^ 2 + σ j ^ 2) ^ 2

/-- Definitional unfolding of `afdPartialMu`. -/
theorem afdPartialMu_def {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) (j : Fin (n_f + 1)) :
    afdPartialMu μ σ j =
      ∑ i ∈ Finset.univ.erase j,
        ((μ i - μ j) * (μ i ^ 2 + μ i * μ j + σ i ^ 2 + σ j ^ 2)) /
          (μ j ^ 2 + μ i ^ 2 + σ i ^ 2 + σ j ^ 2) ^ 2 := by rfl

/-- Closed-form partial derivative of `momentOverlapBound` with respect to $\tilde{\sigma}_j$:
$\sum_{i \neq j} \frac{\tilde{\sigma}_j (\tilde{\mu}_j - \tilde{\mu}_i)^2}
{(\tilde{\mu}_j^2 + \tilde{\mu}_i^2 + \tilde{\sigma}_j^2 + \tilde{\sigma}_i^2)^2}$. -/
noncomputable def afdPartialSigma {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ)
    (j : Fin (n_f + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.erase j,
    (σ j * (μ j - μ i) ^ 2) / (μ j ^ 2 + μ i ^ 2 + σ j ^ 2 + σ i ^ 2) ^ 2

/-- Definitional unfolding of `afdPartialSigma`. -/
theorem afdPartialSigma_def {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) (j : Fin (n_f + 1)) :
    afdPartialSigma μ σ j =
      ∑ i ∈ Finset.univ.erase j,
        (σ j * (μ j - μ i) ^ 2) / (μ j ^ 2 + μ i ^ 2 + σ j ^ 2 + σ i ^ 2) ^ 2 := by rfl

private lemma momentOverlapBound_eq_half_sum_erase {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ) :
    momentOverlapBound μ σ =
      (1 / 2 : ℝ) * ∑ i : Fin (n_f + 1), ∑ k ∈ Finset.univ.erase i,
        momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
  classical
  rw [momentOverlapBound_def]
  have hsplit : ∀ i : Fin (n_f + 1),
      (∑ k ∈ Finset.univ.erase i, momentOverlapPair (μ i) (σ i) (μ k) (σ k)) =
        (∑ k ∈ Finset.Iio i, momentOverlapPair (μ i) (σ i) (μ k) (σ k)) +
          (∑ k ∈ Finset.Ioi i, momentOverlapPair (μ i) (σ i) (μ k) (σ k)) := fun i ↦ by
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact lt_asymm (Finset.mem_Iio.mp hk1) (Finset.mem_Ioi.mp hk2)
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext k; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
    rw [← hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin (n_f + 1), ∑ k ∈ Finset.Iio i,
      momentOverlapPair (μ i) (σ i) (μ k) (σ k)) =
      ∑ k : Fin (n_f + 1), ∑ i ∈ Finset.Ioi k,
        momentOverlapPair (μ k) (σ k) (μ i) (σ i) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢; exact hp)
      (fun _ _ _ _ hpq ↦ Sigma.ext (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)
        (heq_of_eq (Sigma.mk.inj_iff.mp hpq).1))
      (fun p hp ↦ ⟨⟨p.2, p.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢; exact hp, rfl⟩)
      (fun _ _ ↦ momentOverlapPair_comm _ _ _ _)
  rw [hswap]; ring

private lemma momentOverlapBound_update_pair_eq_add {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ)
    (j : Fin (n_f + 1)) (m_t s_t : ℝ) :
    momentOverlapBound (Function.update μ j m_t) (Function.update σ j s_t) =
      (∑ i ∈ Finset.univ.erase j, momentOverlapPair m_t s_t (μ i) (σ i)) +
        ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
          (1 / 2 : ℝ) * momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
  classical
  rw [momentOverlapBound_eq_half_sum_erase]
  have hsplit_outer :
      (∑ i : Fin (n_f + 1), ∑ k ∈ Finset.univ.erase i,
        momentOverlapPair (Function.update μ j m_t i) (Function.update σ j s_t i)
          (Function.update μ j m_t k) (Function.update σ j s_t k)) =
      (∑ k ∈ Finset.univ.erase j, momentOverlapPair m_t s_t (μ k) (σ k)) +
      ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i,
        momentOverlapPair (Function.update μ j m_t i) (Function.update σ j s_t i)
          (Function.update μ j m_t k) (Function.update σ j s_t k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsecond : (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i,
      momentOverlapPair (Function.update μ j m_t i) (Function.update σ j s_t i)
        (Function.update μ j m_t k) (Function.update σ j s_t k)) =
      (∑ i ∈ Finset.univ.erase j, momentOverlapPair m_t s_t (μ i) (σ i)) +
      ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
        momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
    have hinner : ∀ i ∈ Finset.univ.erase j,
        (∑ k ∈ Finset.univ.erase i,
          momentOverlapPair (Function.update μ j m_t i) (Function.update σ j s_t i)
            (Function.update μ j m_t k) (Function.update σ j s_t k)) =
        momentOverlapPair m_t s_t (μ i) (σ i) +
        ∑ k ∈ (Finset.univ.erase i).erase j, momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem, Function.update_of_ne hij,
        Function.update_of_ne hij, Function.update_self, Function.update_self,
        momentOverlapPair_comm (μ i) (σ i) m_t s_t]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  rw [hsplit_outer, hsecond]
  set A : ℝ := ∑ i ∈ Finset.univ.erase j, momentOverlapPair m_t s_t (μ i) (σ i)
  set B : ℝ := ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
    momentOverlapPair (μ i) (σ i) (μ k) (σ k)
  have hhalf : (1 / 2 : ℝ) * B = ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
      (1 / 2 : ℝ) * momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
    dsimp [B]; simp_rw [Finset.mul_sum]
  rw [← hhalf]; ring

private lemma hasDerivAt_momentOverlapPair_mu (m₁ s₁ m₂ s₂ : ℝ)
    (hden : m₁ ^ 2 + m₂ ^ 2 + s₁ ^ 2 + s₂ ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ momentOverlapPair t s₁ m₂ s₂)
      (((m₂ - m₁) * (m₂ ^ 2 + m₂ * m₁ + s₂ ^ 2 + s₁ ^ 2)) /
        (m₁ ^ 2 + m₂ ^ 2 + s₂ ^ 2 + s₁ ^ 2) ^ 2) m₁ := by
  have hfun : (fun t ↦ momentOverlapPair t s₁ m₂ s₂) =
      fun t ↦ 1 / 2 + (2 * t * m₂ + s₁ ^ 2 + s₂ ^ 2) /
        (2 * (t ^ 2 + m₂ ^ 2 + s₁ ^ 2 + s₂ ^ 2)) := by
    ext t; exact momentOverlapPair_def t s₁ m₂ s₂
  rw [hfun]
  have hnum : HasDerivAt (fun t ↦ 2 * t * m₂ + s₁ ^ 2 + s₂ ^ 2) (2 * m₂) m₁ := by
    simpa using ((((hasDerivAt_id m₁).const_mul (2 : ℝ)).mul_const m₂).add_const
      (s₁ ^ 2)).add_const (s₂ ^ 2)
  have hden_d : HasDerivAt (fun t ↦ 2 * (t ^ 2 + m₂ ^ 2 + s₁ ^ 2 + s₂ ^ 2))
      (2 * (2 * m₁)) m₁ := by
    have hsq : HasDerivAt (fun t ↦ t ^ 2) (2 * m₁) m₁ := by simpa using hasDerivAt_pow 2 m₁
    exact ((((hsq.add_const (m₂ ^ 2)).add_const (s₁ ^ 2)).add_const (s₂ ^ 2)).const_mul (2 : ℝ))
  convert (hnum.div hden_d (mul_ne_zero two_ne_zero hden)).const_add (1 / 2 : ℝ) using 1
  have hden2 : m₁ ^ 2 + m₂ ^ 2 + s₂ ^ 2 + s₁ ^ 2 ≠ 0 := fun h0 ↦ hden (by linarith)
  field_simp [hden, hden2]; ring

private lemma hasDerivAt_momentOverlapPair_sigma (m₁ s₁ m₂ s₂ : ℝ)
    (hden : m₁ ^ 2 + m₂ ^ 2 + s₁ ^ 2 + s₂ ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ momentOverlapPair m₁ t m₂ s₂)
      ((s₁ * (m₁ - m₂) ^ 2) / (m₁ ^ 2 + m₂ ^ 2 + s₁ ^ 2 + s₂ ^ 2) ^ 2) s₁ := by
  have hfun : (fun t ↦ momentOverlapPair m₁ t m₂ s₂) =
      fun t ↦ 1 / 2 + (2 * m₁ * m₂ + t ^ 2 + s₂ ^ 2) /
        (2 * (m₁ ^ 2 + m₂ ^ 2 + t ^ 2 + s₂ ^ 2)) := by
    ext t; exact momentOverlapPair_def m₁ t m₂ s₂
  rw [hfun]
  have hsq : HasDerivAt (fun t ↦ t ^ 2) (2 * s₁) s₁ := by simpa using hasDerivAt_pow 2 s₁
  have hnum : HasDerivAt (fun t ↦ 2 * m₁ * m₂ + t ^ 2 + s₂ ^ 2) (2 * s₁) s₁ := by
    simpa using (hsq.const_add (2 * m₁ * m₂)).add_const (s₂ ^ 2)
  have hden_d : HasDerivAt (fun t ↦ 2 * (m₁ ^ 2 + m₂ ^ 2 + t ^ 2 + s₂ ^ 2)) (2 * (2 * s₁)) s₁ := by
    simpa using ((hsq.const_add (m₁ ^ 2 + m₂ ^ 2)).add_const (s₂ ^ 2)).const_mul (2 : ℝ)
  convert (hnum.div hden_d (mul_ne_zero two_ne_zero hden)).const_add (1 / 2 : ℝ) using 1
  field_simp [hden]; ring

/-- Exact derivative of `momentOverlapBound` along coordinate $\tilde{\mu}_j$ when all
$\sigma_i > 0$. -/
theorem hasDerivAt_momentOverlapBound_mu {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    HasDerivAt (fun t ↦ momentOverlapBound (Function.update μ j t) σ)
      (afdPartialMu μ σ j) (μ j) := by
  have hfun : (fun t ↦ momentOverlapBound (Function.update μ j t) σ) =
      fun t ↦ (∑ i ∈ Finset.univ.erase j, momentOverlapPair t (σ j) (μ i) (σ i)) +
        ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
          (1 / 2 : ℝ) * momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
    ext t; simpa using momentOverlapBound_update_pair_eq_add μ σ j t (σ j)
  rw [hfun, afdPartialMu_def]
  refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add_const _
  have hden : μ j ^ 2 + μ i ^ 2 + σ j ^ 2 + σ i ^ 2 ≠ 0 := by have := hσ j; positivity
  convert hasDerivAt_momentOverlapPair_mu (μ j) (σ j) (μ i) (σ i) hden using 2

private lemma hasDerivAt_linear_box_sum {n_f : ℕ} (a b l s x : Fin (n_f + 1) → ℝ)
    (j : Fin (n_f + 1)) :
    HasDerivAt (fun t ↦ ∑ k : Fin (n_f + 1),
      (l k * (b k - Function.update x j t k) + s k * (-a k + Function.update x j t k)))
      (s j - l j) (x j) := by
  have hsum_eq : (fun t ↦ ∑ k : Fin (n_f + 1),
      (l k * (b k - Function.update x j t k) + s k * (-a k + Function.update x j t k))) =
      fun t ↦ (l j * (b j - t) + s j * (-a j + t)) +
        ∑ k ∈ Finset.univ.erase j, (l k * (b k - x k) + s k * (-a k + x k)) := by
    ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum_eq]
  have h1 : HasDerivAt (fun t ↦ l j * (b j - t)) (-l j) (x j) := by
    simpa using ((hasDerivAt_id (x j)).const_sub (b j)).const_mul (l j)
  have h2 : HasDerivAt (fun t ↦ s j * (-a j + t)) (s j) (x j) := by
    simpa using ((hasDerivAt_id (x j)).const_add (-a j)).const_mul (s j)
  convert (h1.add h2).add_const _ using 1; ring

/-- Exact derivative of `afdLagrangian` along $\tilde{\mu}_j$ when all $\sigma_i > 0$. -/
theorem hasDerivAt_afdLagrangian_mu {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    HasDerivAt (fun t ↦ afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma)
      (afdPartialMu μ σ j + sMu j - lamMu j) (μ j) := by
  have hlag : (fun t ↦ afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma) =
      fun t ↦ momentOverlapBound (Function.update μ j t) σ +
        (∑ k : Fin (n_f + 1), (lamMu k * (β k - Function.update μ j t k) +
          sMu k * (-α k + Function.update μ j t k))) +
        ∑ k : Fin (n_f + 1), (lamSigma k * (δ k - σ k) + sSigma k * (-γ k + σ k)) := by
    ext t; exact afdLagrangian_def _ _ _ _ _ _ _ _ _ _
  rw [hlag]
  convert ((hasDerivAt_momentOverlapBound_mu μ σ hσ j).add
    (hasDerivAt_linear_box_sum α β lamMu sMu μ j)).add_const _ using 1; ring

/-- Partial derivative formula for `afdLagrangian` with respect to $\tilde{\mu}_j$ when all
$\sigma_i > 0$. -/
theorem deriv_afdLagrangian_mu {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    deriv (fun t ↦ afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma)
        (μ j) =
      afdPartialMu μ σ j + sMu j - lamMu j :=
  (hasDerivAt_afdLagrangian_mu α β γ δ μ σ lamMu sMu lamSigma sSigma hσ j).deriv

/-- Exact derivative of `momentOverlapBound` along coordinate $\tilde{\sigma}_j$ when all
$\sigma_i > 0$. -/
theorem hasDerivAt_momentOverlapBound_sigma {n_f : ℕ} (μ σ : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    HasDerivAt (fun t ↦ momentOverlapBound μ (Function.update σ j t))
      (afdPartialSigma μ σ j) (σ j) := by
  have hfun : (fun t ↦ momentOverlapBound μ (Function.update σ j t)) =
      fun t ↦ (∑ i ∈ Finset.univ.erase j, momentOverlapPair (μ j) t (μ i) (σ i)) +
        ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase i).erase j,
          (1 / 2 : ℝ) * momentOverlapPair (μ i) (σ i) (μ k) (σ k) := by
    ext t; simpa using momentOverlapBound_update_pair_eq_add μ σ j (μ j) t
  rw [hfun, afdPartialSigma_def]
  refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add_const _
  have hden : μ j ^ 2 + μ i ^ 2 + σ j ^ 2 + σ i ^ 2 ≠ 0 := by have := hσ j; positivity
  exact hasDerivAt_momentOverlapPair_sigma (μ j) (σ j) (μ i) (σ i) hden

/-- Exact derivative of `afdLagrangian` along $\tilde{\sigma}_j$ when all $\sigma_i > 0$. -/
theorem hasDerivAt_afdLagrangian_sigma {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    HasDerivAt (fun t ↦ afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma)
      (afdPartialSigma μ σ j + sSigma j - lamSigma j) (σ j) := by
  have hlag : (fun t ↦ afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma) =
      fun t ↦ (momentOverlapBound μ (Function.update σ j t) +
        ∑ k : Fin (n_f + 1), (lamMu k * (β k - μ k) + sMu k * (-α k + μ k))) +
        ∑ k : Fin (n_f + 1), (lamSigma k * (δ k - Function.update σ j t k) +
          sSigma k * (-γ k + Function.update σ j t k)) := by
    ext t; exact afdLagrangian_def _ _ _ _ _ _ _ _ _ _
  rw [hlag]
  convert ((hasDerivAt_momentOverlapBound_sigma μ σ hσ j).add_const _).add
    (hasDerivAt_linear_box_sum γ δ lamSigma sSigma σ j) using 1; ring

/-- Partial derivative formula for `afdLagrangian` with respect to $\tilde{\sigma}_j$ when all
$\sigma_i > 0$. -/
theorem deriv_afdLagrangian_sigma {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin (n_f + 1)) :
    deriv (fun t ↦ afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma)
        (σ j) =
      afdPartialSigma μ σ j + sSigma j - lamSigma j :=
  (hasDerivAt_afdLagrangian_sigma α β γ δ μ σ lamMu sMu lamSigma sSigma hσ j).deriv

/-- First-order Karush–Kuhn–Tucker stationarity, primal feasibility, dual nonnegativity, and
complementary-slackness conditions for `afdLagrangian` on `afdBox α β γ δ`. -/
def IsAFDKKTPoint {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) : Prop :=
  (∀ j, deriv (fun t ↦
      afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma) (μ j) = 0) ∧
  (∀ j, deriv (fun t ↦
      afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma) (σ j) = 0) ∧
  (∀ j, μ j - β j ≤ 0 ∧ lamMu j * (μ j - β j) = 0 ∧ 0 ≤ lamMu j) ∧
  (∀ j, μ j - α j ≥ 0 ∧ sMu j * (-μ j + α j) = 0 ∧ 0 ≤ sMu j) ∧
  (∀ j, σ j - δ j ≤ 0 ∧ lamSigma j * (σ j - δ j) = 0 ∧ 0 ≤ lamSigma j) ∧
  (∀ j, σ j - γ j ≥ 0 ∧ sSigma j * (-σ j + γ j) = 0 ∧ 0 ≤ sSigma j)

/-- Definitional unfolding of `IsAFDKKTPoint`. -/
theorem isAFDKKTPoint_def {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) :
    IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma =
      ((∀ j, deriv (fun t ↦
          afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma) (μ j) = 0) ∧
      (∀ j, deriv (fun t ↦
          afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma) (σ j) = 0) ∧
      (∀ j, μ j - β j ≤ 0 ∧ lamMu j * (μ j - β j) = 0 ∧ 0 ≤ lamMu j) ∧
      (∀ j, μ j - α j ≥ 0 ∧ sMu j * (-μ j + α j) = 0 ∧ 0 ≤ sMu j) ∧
      (∀ j, σ j - δ j ≤ 0 ∧ lamSigma j * (σ j - δ j) = 0 ∧ 0 ≤ lamSigma j) ∧
      (∀ j, σ j - γ j ≥ 0 ∧ sSigma j * (-σ j + γ j) = 0 ∧ 0 ≤ sSigma j)) := by rfl

@[simp, grind =]
theorem isAFDKKTPoint_iff {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ) :
    IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma ↔
      (∀ j, deriv (fun t ↦
          afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma) (μ j) = 0) ∧
      (∀ j, deriv (fun t ↦
          afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma) (σ j) = 0) ∧
      (∀ j, μ j - β j ≤ 0 ∧ lamMu j * (μ j - β j) = 0 ∧ 0 ≤ lamMu j) ∧
      (∀ j, μ j - α j ≥ 0 ∧ sMu j * (-μ j + α j) = 0 ∧ 0 ≤ sMu j) ∧
      (∀ j, σ j - δ j ≤ 0 ∧ lamSigma j * (σ j - δ j) = 0 ∧ 0 ≤ lamSigma j) ∧
      (∀ j, σ j - γ j ≥ 0 ∧ sSigma j * (-σ j + γ j) = 0 ∧ 0 ≤ sSigma j) := by rfl

/-- Equivalence between `IsAFDKKTPoint` and the explicit rational partial-derivative equations
`afdPartialMu μ σ j + sMu j - lamMu j = 0` and
`afdPartialSigma μ σ j + sSigma j - lamSigma j = 0` when all $\sigma_i > 0$. -/
theorem isAFDKKTPoint_iff_partials {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) :
    IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma ↔
      (∀ j, afdPartialMu μ σ j + sMu j - lamMu j = 0) ∧
      (∀ j, afdPartialSigma μ σ j + sSigma j - lamSigma j = 0) ∧
      (∀ j, μ j - β j ≤ 0 ∧ lamMu j * (μ j - β j) = 0 ∧ 0 ≤ lamMu j) ∧
      (∀ j, μ j - α j ≥ 0 ∧ sMu j * (-μ j + α j) = 0 ∧ 0 ≤ sMu j) ∧
      (∀ j, σ j - δ j ≤ 0 ∧ lamSigma j * (σ j - δ j) = 0 ∧ 0 ≤ lamSigma j) ∧
      (∀ j, σ j - γ j ≥ 0 ∧ sSigma j * (-σ j + γ j) = 0 ∧ 0 ≤ sSigma j) := by
  rw [isAFDKKTPoint_iff]
  simp_rw [deriv_afdLagrangian_mu α β γ δ μ σ lamMu sMu lamSigma sSigma hσ,
    deriv_afdLagrangian_sigma α β γ δ μ σ lamMu sMu lamSigma sSigma hσ]

private lemma differentiableAt_momentOverlapBound {n_f : ℕ}
    {μ σ : Fin (n_f + 1) → ℝ} (hσ : ∀ i, 0 < σ i) :
    DifferentiableAt ℝ
      (fun p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦ momentOverlapBound p.1 p.2)
      (μ, σ) := by
  have hpair : ∀ i j : Fin (n_f + 1),
      DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) (μ, σ) := fun i j ↦ by
    have hfun : (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) =
        fun q ↦ 1 / 2 + (2 * q.1 i * q.1 j + q.2 i ^ 2 + q.2 j ^ 2) /
          (2 * (q.1 i ^ 2 + q.1 j ^ 2 + q.2 i ^ 2 + q.2 j ^ 2)) := by
      ext q; exact momentOverlapPair_def _ _ _ _
    rw [hfun]
    have hnum : DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        2 * q.1 i * q.1 j + q.2 i ^ 2 + q.2 j ^ 2) (μ, σ) := by fun_prop
    have hden : DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        2 * (q.1 i ^ 2 + q.1 j ^ 2 + q.2 i ^ 2 + q.2 j ^ 2)) (μ, σ) := by fun_prop
    have hden_ne : 2 * (μ i ^ 2 + μ j ^ 2 + σ i ^ 2 + σ j ^ 2) ≠ 0 := by
      have hpos := hσ i; positivity
    fun_prop (disch := exact hden_ne)
  have hsum : DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
      ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i,
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) (μ, σ) :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hpair i j
  have hfun_mb :
      (fun p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦ momentOverlapBound p.1 p.2) =
      fun q ↦ ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i,
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j) := by
    ext q; exact momentOverlapBound_def q.1 q.2
  rwa [hfun_mb]

/-- Exact equivalence between `NonlinearProgram.IsKKTPoint` for `afdNonlinearProgram` and
`IsAFDKKTPoint` when all $\sigma_i > 0$. -/
theorem afdNonlinearProgram_isKKTPoint_iff {n_f : ℕ}
    (α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) :
    (afdNonlinearProgram α β γ δ).IsKKTPoint (μ, σ) isEmptyElim
        (fun k ↦ match k.1 with
          | 0 => lamMu k.2 | 1 => sMu k.2 | 2 => lamSigma k.2 | 3 => sSigma k.2) ↔
      IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma := by
  let P := afdNonlinearProgram α β γ δ
  let lam : Fin 4 × Fin (n_f + 1) → ℝ := fun k ↦
    match k.1 with
    | 0 => lamMu k.2 | 1 => sMu k.2 | 2 => lamSigma k.2 | 3 => sSigma k.2
  let L : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) → ℝ :=
    fun p ↦ afdLagrangian α β γ δ p.1 p.2 lamMu sMu lamSigma sSigma
  have hobj : DifferentiableAt ℝ P.obj (μ, σ) :=
    (differentiableAt_momentOverlapBound hσ).neg
  have heq : ∀ i : Empty, DifferentiableAt ℝ (P.eqCon i) (μ, σ) := fun i ↦ i.elim
  have hineq : ∀ k : Fin 4 × Fin (n_f + 1), DifferentiableAt ℝ (P.ineqCon k) (μ, σ) :=
    fun ⟨i, j⟩ ↦ by
      have hd1j : DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
          q.1 j) (μ, σ) := by fun_prop
      have hd2j : DifferentiableAt ℝ (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
          q.2 j) (μ, σ) := by fun_prop
      fin_cases i <;> dsimp only [P, afdNonlinearProgram]
      · exact (differentiableAt_const _).sub hd1j
      · exact hd1j.sub (differentiableAt_const _)
      · exact (differentiableAt_const _).sub hd2j
      · exact hd2j.sub (differentiableAt_const _)
  have hPL_eq : (fun y ↦ P.lagrangian y isEmptyElim lam) = -L := by
    ext ⟨y₁, y₂⟩
    simp only [Pi.neg_apply, L, P, lam]
    exact neg_eq_iff_eq_neg.mp (neg_afdNonlinearProgram_lagrangian α β γ δ y₁ y₂
      lamMu sMu lamSigma sSigma)
  have hPL_diff : DifferentiableAt ℝ (fun y ↦ P.lagrangian y isEmptyElim lam) (μ, σ) :=
    (P.hasFDerivAt_lagrangian hobj.hasFDerivAt (fun i ↦ (heq i).hasFDerivAt)
      (fun k ↦ (hineq k).hasFDerivAt)).differentiableAt
  have hL_diff : DifferentiableAt ℝ L (μ, σ) := by
    have hneg : DifferentiableAt ℝ (fun y ↦ -P.lagrangian y isEmptyElim lam) (μ, σ) :=
      hPL_diff.neg
    have hL_eq : L = fun y ↦ -P.lagrangian y isEmptyElim lam := by
      ext ⟨y₁, y₂⟩
      exact (neg_afdNonlinearProgram_lagrangian α β γ δ y₁ y₂ lamMu sMu lamSigma sSigma).symm
    rwa [hL_eq]
  have hderiv_mu : ∀ j : Fin (n_f + 1),
      deriv (fun t ↦ afdLagrangian α β γ δ (Function.update μ j t) σ lamMu sMu lamSigma sSigma)
        (μ j) = (fderiv ℝ L (μ, σ)) (Pi.single j (1 : ℝ), (0 : Fin (n_f + 1) → ℝ)) := by
    intro j
    have hline : HasDerivAt (fun t : ℝ ↦ (Function.update μ j t, σ))
        (Pi.single j (1 : ℝ), (0 : Fin (n_f + 1) → ℝ)) (μ j) :=
      (hasDerivAt_update μ j (μ j)).prodMk (hasDerivAt_const (μ j) σ)
    have hcomp : HasFDerivAt L (fderiv ℝ L (μ, σ)) (Function.update μ j (μ j), σ) := by
      simpa [Function.update_eq_self] using hL_diff.hasFDerivAt
    exact (hcomp.comp_hasDerivAt (μ j) hline).deriv
  have hderiv_sigma : ∀ j : Fin (n_f + 1),
      deriv (fun t ↦ afdLagrangian α β γ δ μ (Function.update σ j t) lamMu sMu lamSigma sSigma)
        (σ j) = (fderiv ℝ L (μ, σ)) ((0 : Fin (n_f + 1) → ℝ), Pi.single j (1 : ℝ)) := by
    intro j
    have hline : HasDerivAt (fun t : ℝ ↦ (μ, Function.update σ j t))
        ((0 : Fin (n_f + 1) → ℝ), Pi.single j (1 : ℝ)) (σ j) :=
      (hasDerivAt_const (σ j) μ).prodMk (hasDerivAt_update σ j (σ j))
    have hcomp : HasFDerivAt L (fderiv ℝ L (μ, σ)) (μ, Function.update σ j (σ j)) := by
      simpa [Function.update_eq_self] using hL_diff.hasFDerivAt
    exact (hcomp.comp_hasDerivAt (σ j) hline).deriv
  have hstat_iff : fderiv ℝ (fun y ↦ P.lagrangian y isEmptyElim lam) (μ, σ) = 0 ↔
      (∀ j, deriv (fun t ↦ afdLagrangian α β γ δ (Function.update μ j t) σ
          lamMu sMu lamSigma sSigma) (μ j) = 0) ∧
      (∀ j, deriv (fun t ↦ afdLagrangian α β γ δ μ (Function.update σ j t)
          lamMu sMu lamSigma sSigma) (σ j) = 0) := by
    rw [hPL_eq, fderiv_neg, neg_eq_zero]
    simp_rw [hderiv_mu, hderiv_sigma]
    refine ⟨fun h0 ↦ ⟨fun j ↦ by simp [h0], fun j ↦ by simp [h0]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v =
        (∑ j : Fin (n_f + 1), v.1 j • (Pi.single j (1 : ℝ), (0 : Fin (n_f + 1) → ℝ))) +
        ∑ j : Fin (n_f + 1), v.2 j • ((0 : Fin (n_f + 1) → ℝ), Pi.single j (1 : ℝ)) := by
      apply Prod.ext <;> funext k <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_add, map_sum, map_sum]
    simp only [map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero, zero_apply]
  change P.IsKKTPoint (μ, σ) isEmptyElim lam ↔ _
  rw [P.isKKTPoint_iff_fderiv_lagrangian isEmptyElim lam hobj heq hineq,
    afdNonlinearProgram_isFeasible_iff, mem_afdBox_iff, hstat_iff, isAFDKKTPoint_iff]
  constructor
  · rintro ⟨hfeas, hnn, hcs, hstat1, hstat2⟩
    refine ⟨hstat1, hstat2, ?_, ?_, ?_, ?_⟩
    · intro j
      have h0 := hcs (0, j)
      dsimp only [P, afdNonlinearProgram, lam] at h0
      exact ⟨sub_nonpos.mpr (hfeas j).1.2, by linarith, hnn (0, j)⟩
    · intro j
      have h1 := hcs (1, j)
      dsimp only [P, afdNonlinearProgram, lam] at h1
      exact ⟨sub_nonneg.mpr (hfeas j).1.1, by linarith, hnn (1, j)⟩
    · intro j
      have h2 := hcs (2, j)
      dsimp only [P, afdNonlinearProgram, lam] at h2
      exact ⟨sub_nonpos.mpr (hfeas j).2.2, by linarith, hnn (2, j)⟩
    · intro j
      have h3 := hcs (3, j)
      dsimp only [P, afdNonlinearProgram, lam] at h3
      exact ⟨sub_nonneg.mpr (hfeas j).2.1, by linarith, hnn (3, j)⟩
  · rintro ⟨hstat1, hstat2, hmuHi, hmuLo, hsigHi, hsigLo⟩
    refine ⟨fun j ↦ ⟨⟨sub_nonneg.mp (hmuLo j).1, sub_nonpos.mp (hmuHi j).1⟩,
        ⟨sub_nonneg.mp (hsigLo j).1, sub_nonpos.mp (hsigHi j).1⟩⟩,
      fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j⟩ ↦ ?_, hstat1, hstat2⟩
    · fin_cases i
      · exact (hmuHi j).2.2
      · exact (hmuLo j).2.2
      · exact (hsigHi j).2.2
      · exact (hsigLo j).2.2
    · fin_cases i <;> dsimp only [P, afdNonlinearProgram, lam]
      · linarith [(hmuHi j).2.1]
      · linarith [(hmuLo j).2.1]
      · linarith [(hsigHi j).2.1]
      · linarith [(hsigLo j).2.1]

end LagrangianAndPartials

/-! ### 3. Existence, Monotonicity in $\sigma$, Upper-Sigma Reduction, and KKT Necessity -/

section ExistenceAndKKTNecessity

/-- Continuity of `momentOverlapBound` on `afdBox α β γ δ` when $\gamma_i > 0$. -/
private lemma continuousOn_momentOverlapBound_afdBox {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ) (hγ : ∀ j, 0 < γ j) :
    ContinuousOn (fun p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦ momentOverlapBound p.1 p.2)
      (afdBox α β γ δ) := fun p hp ↦ ContinuousAt.continuousWithinAt <| by
  have hpair : ∀ i j : Fin (n_f + 1),
      ContinuousAt (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) p := fun i j ↦ by
    have hfun : (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) =
        fun q ↦ 1 / 2 + (2 * q.1 i * q.1 j + q.2 i ^ 2 + q.2 j ^ 2) /
          (2 * (q.1 i ^ 2 + q.1 j ^ 2 + q.2 i ^ 2 + q.2 j ^ 2)) := by
      ext q; exact momentOverlapPair_def _ _ _ _
    rw [hfun]
    have hc1i := (continuous_apply i).continuousAt.comp continuous_fst.continuousAt (x := p)
    have hc1j := (continuous_apply j).continuousAt.comp continuous_fst.continuousAt (x := p)
    have hc2i := (continuous_apply i).continuousAt.comp continuous_snd.continuousAt (x := p)
    have hc2j := (continuous_apply j).continuousAt.comp continuous_snd.continuousAt (x := p)
    have hden_ne : 2 * (p.1 i ^ 2 + p.1 j ^ 2 + p.2 i ^ 2 + p.2 j ^ 2) ≠ 0 := by
      have hpos : 0 < p.2 i := lt_of_lt_of_le (hγ i) (hp i).2.1
      positivity
    exact continuousAt_const.add
      (((((continuousAt_const.mul hc1i).mul hc1j).add (hc2i.pow 2)).add (hc2j.pow 2)).div
        (continuousAt_const.mul ((((hc1i.pow 2).add (hc1j.pow 2)).add (hc2i.pow 2)).add
          (hc2j.pow 2))) hden_ne)
  have hsum : ContinuousAt (fun q : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) ↦
      ∑ i : Fin (n_f + 1), ∑ j ∈ Finset.Ioi i,
        momentOverlapPair (q.1 i) (q.2 i) (q.1 j) (q.2 j)) p := by
    change Tendsto _ (𝓝 p) (𝓝 _)
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum (Finset.Ioi i) fun j _ ↦ hpair i j
  simpa [momentOverlapBound_def] using hsum

/-- **Global maximizer existence**: when $\alpha_j \le \beta_j$ and $0 < \gamma_j \le \delta_j$
for all $j$, `momentOverlapBound` attains a global maximum on `afdBox α β γ δ`. -/
theorem exists_isMaxOn_momentOverlapBound_afdBox {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ)
    (hαβ : ∀ j, α j ≤ β j) (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j) :
    ∃ p ∈ afdBox α β γ δ, IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) p :=
  (isCompact_afdBox α β γ δ).exists_isMaxOn
    ((afdBox_nonempty_iff α β γ δ).mpr ⟨hαβ, hγδ⟩)
    (continuousOn_momentOverlapBound_afdBox α β γ δ hγ)

private lemma momentOverlapPair_mono_sigma {μ₁ μ₂ σ₁ σ₁' σ₂ σ₂' : ℝ}
    (hσ₁ : 0 ≤ σ₁) (h₁ : σ₁ ≤ σ₁') (hσ₂ : 0 ≤ σ₂) (h₂ : σ₂ ≤ σ₂')
    (hpos : 0 < μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) :
    momentOverlapPair μ₁ σ₁ μ₂ σ₂ ≤ momentOverlapPair μ₁ σ₁' μ₂ σ₂' := by
  have hsq₁ : σ₁ ^ 2 ≤ σ₁' ^ 2 := sq_le_sq' (by linarith) h₁
  have hsq₂ : σ₂ ^ 2 ≤ σ₂' ^ 2 := sq_le_sq' (by linarith) h₂
  have hden : 0 < μ₁ ^ 2 + μ₂ ^ 2 + σ₁' ^ 2 + σ₂' ^ 2 := by linarith
  rw [momentOverlapPair_eq_one_sub hpos.ne', momentOverlapPair_eq_one_sub hden.ne']
  have hnum : 0 ≤ (μ₁ - μ₂) ^ 2 := sq_nonneg _
  have hdiv : (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁' ^ 2 + σ₂' ^ 2)) ≤
      (μ₁ - μ₂) ^ 2 / (2 * (μ₁ ^ 2 + μ₂ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2)) :=
    div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
  linarith

/-- **Monotonicity of `momentOverlapBound` in $\sigma > 0$**: increasing positive standard
deviations coordinatewise cannot decrease `momentOverlapBound`. -/
theorem momentOverlapBound_mono_sigma {n_f : ℕ} (μ σ σ' : Fin (n_f + 1) → ℝ)
    (hσ : ∀ i, 0 < σ i) (hσ_le : ∀ i, σ i ≤ σ' i) :
    momentOverlapBound μ σ ≤ momentOverlapBound μ σ' := by
  rw [momentOverlapBound_def, momentOverlapBound_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    momentOverlapPair_mono_sigma (hσ i).le (hσ_le i) (hσ j).le (hσ_le j)
      (by have := hσ i; positivity)

/-- **Upper-sigma reduction**: every nonempty positive box admits a global maximizer of
`momentOverlapBound` with $\tilde{\sigma}^* = \delta$. -/
theorem isMaxOn_afdBox_with_upper_sigma {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ)
    (hαβ : ∀ j, α j ≤ β j) (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j) :
    ∃ μ_star : Fin (n_f + 1) → ℝ,
      (μ_star, δ) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, δ) := by
  obtain ⟨⟨μ_star, σ_star⟩, hmem, hmax⟩ :=
    exists_isMaxOn_momentOverlapBound_afdBox α β γ δ hαβ hγ hγδ
  have hδ_mem : (μ_star, δ) ∈ afdBox α β γ δ := fun j ↦ ⟨(hmem j).1, ⟨hγδ j, le_rfl⟩⟩
  refine ⟨μ_star, hδ_mem, fun q hq ↦ ?_⟩
  have hσ_pos : ∀ j, 0 < σ_star j := fun j ↦ lt_of_lt_of_le (hγ j) (hmem j).2.1
  have hmono : momentOverlapBound μ_star σ_star ≤ momentOverlapBound μ_star δ :=
    momentOverlapBound_mono_sigma μ_star σ_star δ hσ_pos fun j ↦ (hmem j).2.2
  exact (hmax hq).trans hmono

private lemma tendsto_update_fst_afdBox {n_f : ℕ} {α β γ δ μ σ : Fin (n_f + 1) → ℝ}
    (hmem : (μ, σ) ∈ afdBox α β γ δ) (j : Fin (n_f + 1)) :
    Tendsto (fun t : ℝ ↦ (Function.update μ j t, σ))
      (𝓝[Set.Icc (α j) (β j)] (μ j)) (𝓝[afdBox α β γ δ] (μ, σ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ (Function.update μ j t, σ)) :=
      ((continuous_const (y := μ)).update j continuous_id).prodMk continuous_const
    simpa [show (Function.update μ j (μ j), σ) = (μ, σ) by simp] using
      (hc.tendsto (μ j)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    refine ⟨?_, (hmem k).2⟩
    by_cases hk : k = j
    · subst hk; simpa using ht
    · simpa [Function.update_of_ne hk] using (hmem k).1

private lemma tendsto_update_snd_afdBox {n_f : ℕ} {α β γ δ μ σ : Fin (n_f + 1) → ℝ}
    (hmem : (μ, σ) ∈ afdBox α β γ δ) (j : Fin (n_f + 1)) {a b : ℝ} (ha : γ j ≤ a)
    (hb : b ≤ δ j) :
    Tendsto (fun t : ℝ ↦ (μ, Function.update σ j t))
      (𝓝[Set.Icc a b] (σ j)) (𝓝[afdBox α β γ δ] (μ, σ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ (μ, Function.update σ j t)) :=
      continuous_const.prodMk ((continuous_const (y := σ)).update j continuous_id)
    simpa [show (μ, Function.update σ j (σ j)) = (μ, σ) by simp] using
      (hc.tendsto (σ j)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    refine ⟨(hmem k).1, ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using ⟨ha.trans ht.1, ht.2.trans hb⟩
    · simpa [Function.update_of_ne hk] using (hmem k).2

/-- At any local maximizer $(\mu^*, \sigma^*)$ on a positive box `afdBox α β γ δ` ($\gamma_k > 0$),
if $\mu^*_i \ne \mu^*_j$ for some $i \ne j$, then necessarily $\sigma^*_j = \delta_j$. -/
theorem sigma_eq_delta_of_isLocalMaxOn_afdBox {n_f : ℕ}
    (α β γ δ μ σ : Fin (n_f + 1) → ℝ)
    (hγ : ∀ k, 0 < γ k)
    (hmem : (μ, σ) ∈ afdBox α β γ δ)
    (hloc : IsLocalMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ, σ))
    {j : Fin (n_f + 1)} (hsep : ∃ i ≠ j, μ i ≠ μ j) :
    σ j = δ j := by
  by_contra hne
  have hlt : σ j < δ j := lt_of_le_of_ne (hmem j).2.2 hne
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ lt_of_lt_of_le (hγ k) (hmem k).2.1
  let g : ℝ → ℝ := fun t ↦ momentOverlapBound μ (Function.update σ j t)
  have hg_pos : 0 < afdPartialSigma μ σ j := by
    rw [afdPartialSigma_def]
    obtain ⟨i₀, hi₀_ne, hi₀_sep⟩ := hsep
    have hi₀_mem : i₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩
    have hterm_pos : 0 < (σ j * (μ j - μ i₀) ^ 2) /
        (μ j ^ 2 + μ i₀ ^ 2 + σ j ^ 2 + σ i₀ ^ 2) ^ 2 := by
      have h1 : 0 < σ j := hσ_pos j
      have h2 : 0 < (μ j - μ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀_sep.symm)
      positivity
    have hterm_nn : ∀ i ∈ Finset.univ.erase j,
        0 ≤ (σ j * (μ j - μ i) ^ 2) / (μ j ^ 2 + μ i ^ 2 + σ j ^ 2 + σ i ^ 2) ^ 2 := fun i _ ↦ by
      have := hσ_pos j; positivity
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn hi₀_mem)
  have htend := tendsto_update_snd_afdBox hmem j (hmem j).2.1 le_rfl
  have hloc_g : IsLocalMaxOn g (Set.Icc (σ j) (δ j)) (σ j) := by
    change ∀ᶠ x in 𝓝[Set.Icc (σ j) (δ j)] (σ j), g x ≤ g (σ j)
    simpa [g] using htend.eventually hloc
  have hpos_slope : ∀ᶠ t in 𝓝[>] (σ j), g (σ j) < g t := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_momentOverlapBound_sigma μ σ hσ_pos j)
    have hpos_ev : ∀ᶠ t in 𝓝[≠] (σ j), 0 < (g t - g (σ j)) / (t - σ j) :=
      (hslope.eventually (Ioi_mem_nhds hg_pos)).mono fun t ht ↦ by
        simpa [g, slope_def_field] using ht
    filter_upwards [hpos_ev.filter_mono (nhdsWithin_mono (σ j) fun _ ht ↦ ne_of_gt ht),
      self_mem_nhdsWithin (s := Ioi (σ j))] with t hdiv ht
    have hsub_pos : 0 < t - σ j := sub_pos.mpr ht
    have hmul : 0 < ((g t - g (σ j)) / (t - σ j)) * (t - σ j) := mul_pos hdiv hsub_pos
    rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul; linarith
  have hmem_Ioi : ∀ᶠ t in 𝓝[>] (σ j), t ∈ Set.Icc (σ j) (δ j) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (σ j)),
      nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht1 ht2
    exact ⟨ht1.le, ht2.le⟩
  obtain ⟨t, ht_lt, ht_le⟩ := (hpos_slope.and ((nhdsWithin_le_of_mem hmem_Ioi) hloc_g)).exists
  linarith

private lemma deriv_bounds_of_isLocalMaxOn_Icc {g : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) (hmax : IsLocalMaxOn g (Set.Icc a b) x)
    {g' : ℝ} (hg : HasDerivAt g g' x) :
    (a < x → 0 ≤ g') ∧ (x < b → g' ≤ 0) := by
  have hderiv_le : ∀ v : ℝ, v ∈ posTangentConeAt (Set.Icc a b) x → v * g' ≤ 0 := fun v hv ↦ by
    simpa [smul_eq_mul] using hmax.hasFDerivWithinAt_nonpos hg.hasFDerivAt.hasFDerivWithinAt hv
  refine ⟨fun hax ↦ ?_, fun hxb ↦ ?_⟩
  · have hseg : segment ℝ x (x + (a - x)) ⊆ Set.Icc a b := by
      rw [add_sub_cancel, segment_eq_Icc']
      exact Icc_subset_Icc (le_min hx.1 le_rfl) (max_le hx.2 (hax.le.trans hx.2))
    nlinarith [hderiv_le (a - x) (mem_posTangentConeAt_of_segment_subset hseg), sub_neg.mpr hax]
  · have hseg : segment ℝ x (x + (b - x)) ⊆ Set.Icc a b := by
      rw [add_sub_cancel, segment_eq_Icc']
      exact Icc_subset_Icc (le_min hx.1 (hx.1.trans hxb.le)) (max_le hx.2 le_rfl)
    nlinarith [hderiv_le (b - x) (mem_posTangentConeAt_of_segment_subset hseg), sub_pos.mpr hxb]

private lemma exists_box_multipliers_of_deriv_bounds {a b x d : ℝ}
    (hx : x ∈ Set.Icc a b) (hleft : a < x → 0 ≤ d) (hright : x < b → d ≤ 0) :
    ∃ lam s : ℝ,
      d + s - lam = 0 ∧
      (x - b ≤ 0 ∧ lam * (x - b) = 0 ∧ 0 ≤ lam) ∧
      (x - a ≥ 0 ∧ s * (-x + a) = 0 ∧ 0 ≤ s) := by
  by_cases hxb : x = b
  · by_cases hxa : x = a
    · refine ⟨max d 0, max (-d) 0, ?_, ?_, ?_⟩
      · by_cases hd : 0 ≤ d
        · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)]; ring
        · push Not at hd; rw [max_eq_right hd.le, max_eq_left (neg_nonneg.mpr hd.le)]; ring
      · exact ⟨by linarith [hx.2], by rw [hxb, sub_self, mul_zero], le_max_right _ _⟩
      · exact ⟨by linarith [hx.1], by rw [hxa]; ring, le_max_right _ _⟩
    · exact ⟨d, 0, by ring,
        ⟨by linarith [hx.2], by rw [hxb, sub_self, mul_zero],
          hleft (lt_of_le_of_ne hx.1 (Ne.symm hxa))⟩,
        ⟨by linarith [hx.1], by ring, le_rfl⟩⟩
  · have hd_np : d ≤ 0 := hright (lt_of_le_of_ne hx.2 hxb)
    by_cases hxa : x = a
    · exact ⟨0, -d, by ring, ⟨by linarith [hx.2], by ring, le_rfl⟩,
        ⟨by linarith [hx.1], by rw [hxa]; ring, neg_nonneg.mpr hd_np⟩⟩
    · have hd0 : d = 0 := le_antisymm hd_np (hleft (lt_of_le_of_ne hx.1 (Ne.symm hxa)))
      exact ⟨0, 0, by linarith, ⟨by linarith [hx.2], by ring, le_rfl⟩,
        ⟨by linarith [hx.1], by ring, le_rfl⟩⟩

/-- **Unconditional KKT necessity**: every local maximizer `(μ, σ) ∈ afdBox α β γ δ` of
`momentOverlapBound` on a positive box ($\gamma_j > 0$ for all $j$) admits multipliers
`(lamMu, sMu, lamSigma, sSigma)` satisfying `IsAFDKKTPoint`. -/
theorem exists_multipliers_isAFDKKTPoint_of_isLocalMaxOn {n_f : ℕ}
    (α β γ δ μ σ : Fin (n_f + 1) → ℝ)
    (hγ : ∀ j, 0 < γ j)
    (hmem : (μ, σ) ∈ afdBox α β γ δ)
    (hloc : IsLocalMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ, σ)) :
    ∃ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ,
      IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma := by
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ lt_of_lt_of_le (hγ j) (hmem j).2.1
  have hmu_ex : ∀ j, ∃ lam s : ℝ,
      afdPartialMu μ σ j + s - lam = 0 ∧
      (μ j - β j ≤ 0 ∧ lam * (μ j - β j) = 0 ∧ 0 ≤ lam) ∧
      (μ j - α j ≥ 0 ∧ s * (-μ j + α j) = 0 ∧ 0 ≤ s) := fun j ↦ by
    have hloc_g : IsLocalMaxOn (fun t ↦ momentOverlapBound (Function.update μ j t) σ)
        (Set.Icc (α j) (β j)) (μ j) := by
      change ∀ᶠ x in 𝓝[Set.Icc (α j) (β j)] (μ j),
        momentOverlapBound (Function.update μ j x) σ ≤
          momentOverlapBound (Function.update μ j (μ j)) σ
      simpa using (tendsto_update_fst_afdBox hmem j).eventually hloc
    have hb := deriv_bounds_of_isLocalMaxOn_Icc (hmem j).1 hloc_g
      (hasDerivAt_momentOverlapBound_mu μ σ hσ_pos j)
    exact exists_box_multipliers_of_deriv_bounds (hmem j).1 hb.1 hb.2
  have hsigma_ex : ∀ j, ∃ lam s : ℝ,
      afdPartialSigma μ σ j + s - lam = 0 ∧
      (σ j - δ j ≤ 0 ∧ lam * (σ j - δ j) = 0 ∧ 0 ≤ lam) ∧
      (σ j - γ j ≥ 0 ∧ s * (-σ j + γ j) = 0 ∧ 0 ≤ s) := fun j ↦ by
    have hloc_g : IsLocalMaxOn (fun t ↦ momentOverlapBound μ (Function.update σ j t))
        (Set.Icc (γ j) (δ j)) (σ j) := by
      change ∀ᶠ x in 𝓝[Set.Icc (γ j) (δ j)] (σ j),
        momentOverlapBound μ (Function.update σ j x) ≤
          momentOverlapBound μ (Function.update σ j (σ j))
      simpa using (tendsto_update_snd_afdBox hmem j le_rfl le_rfl).eventually hloc
    have hb := deriv_bounds_of_isLocalMaxOn_Icc (hmem j).2 hloc_g
      (hasDerivAt_momentOverlapBound_sigma μ σ hσ_pos j)
    exact exists_box_multipliers_of_deriv_bounds (hmem j).2 hb.1 hb.2
  choose lamMu sMu hmu using hmu_ex
  choose lamSigma sSigma hsigma using hsigma_ex
  refine ⟨lamMu, sMu, lamSigma, sSigma, ?_⟩
  rw [isAFDKKTPoint_iff_partials α β γ δ μ σ lamMu sMu lamSigma sSigma hσ_pos]
  exact ⟨fun j ↦ (hmu j).1, fun j ↦ (hsigma j).1, fun j ↦ (hmu j).2.1, fun j ↦ (hmu j).2.2,
    fun j ↦ (hsigma j).2.1, fun j ↦ (hsigma j).2.2⟩

/-- **Existence of a global maximizer satisfying `IsAFDKKTPoint`**: on every nonempty positive box
`afdBox α β γ δ`, there exists `(μ_star, σ_star) ∈ afdBox α β γ δ` that both maximizes
`momentOverlapBound` globally on `afdBox α β γ δ` and satisfies `IsAFDKKTPoint`. -/
theorem exists_isMaxOn_and_isAFDKKTPoint_afdBox {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ)
    (hαβ : ∀ j, α j ≤ β j) (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j) :
    ∃ (μ_star σ_star lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ),
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma := by
  obtain ⟨⟨μ_star, σ_star⟩, hmem, hmax⟩ :=
    exists_isMaxOn_momentOverlapBound_afdBox α β γ δ hαβ hγ hγδ
  obtain ⟨lamMu, sMu, lamSigma, sSigma, hkkt⟩ :=
    exists_multipliers_isAFDKKTPoint_of_isLocalMaxOn α β γ δ μ_star σ_star hγ hmem hmax.isLocalMaxOn
  exact ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt⟩

private lemma box_cs_trichotomy {a b x lam s : ℝ}
    (hhi : x - b ≤ 0 ∧ lam * (x - b) = 0 ∧ 0 ≤ lam)
    (hlo : x - a ≥ 0 ∧ s * (-x + a) = 0 ∧ 0 ≤ s) :
    x - b = 0 ∨ -x + a = 0 ∨ (x ∈ Set.Ioo a b ∧ lam = 0 ∧ s = 0) := by
  by_cases hb : x - b = 0
  · exact Or.inl hb
  · by_cases ha : -x + a = 0
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ⟨⟨lt_of_le_of_ne (by linarith [hlo.1]) (fun h ↦ ha (by linarith)),
        lt_of_le_of_ne (by linarith [hhi.1]) (fun h ↦ hb (by linarith))⟩,
        (mul_eq_zero.mp hhi.2.1).resolve_right hb, (mul_eq_zero.mp hlo.2.1).resolve_right ha⟩)

/-- **Complementary-slackness trichotomy for $\tilde{\mu}^*_j$**: at any `IsAFDKKTPoint`, either
$\mu_j = \beta_j$, $\mu_j = \alpha_j$, or $\mu_j \in (\alpha_j, \beta_j)$ with vanishing
multipliers $\lambda^{\tilde{\mu}}_j = s^{\tilde{\mu}}_j = 0$. -/
theorem IsAFDKKTPoint.mu_boundary_or_interior {n_f : ℕ}
    {α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ}
    (hkkt : IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma) (j : Fin (n_f + 1)) :
    μ j - β j = 0 ∨ -μ j + α j = 0 ∨
      (μ j ∈ Set.Ioo (α j) (β j) ∧ lamMu j = 0 ∧ sMu j = 0) :=
  box_cs_trichotomy (hkkt.2.2.1 j) (hkkt.2.2.2.1 j)

/-- **Complementary-slackness trichotomy for $\tilde{\sigma}^*_j$**: at any `IsAFDKKTPoint`,
either $\sigma_j = \delta_j$, $\sigma_j = \gamma_j$, or $\sigma_j \in (\gamma_j, \delta_j)$ with
vanishing multipliers $\lambda^{\tilde{\sigma}}_j = s^{\tilde{\sigma}}_j = 0$. -/
theorem IsAFDKKTPoint.sigma_boundary_or_interior {n_f : ℕ}
    {α β γ δ μ σ lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ}
    (hkkt : IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma) (j : Fin (n_f + 1)) :
    σ j - δ j = 0 ∨ -σ j + γ j = 0 ∨
      (σ j ∈ Set.Ioo (γ j) (δ j) ∧ lamSigma j = 0 ∧ sSigma j = 0) :=
  box_cs_trichotomy (hkkt.2.2.2.2.1 j) (hkkt.2.2.2.2.2 j)

end ExistenceAndKKTNecessity

end Papers.arxiv_2108_05091
