module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v1),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08139.CapmNonTradable

/-!
# CAPM Intended-Domain Non-Vacuity Witnesses and Compiled-Paper Counterexamples

This module provides concrete intended-domain non-vacuity witnesses for both continuous-time CAPM
portfolio optimization theorems (`optimalCapmPortfolio_is_optimal` and
`optimalCapmNoBenchPortfolio_is_optimal`) as well as compiling counterexamples to the two
compiled-paper formulas in Equations `(187)` and `(224)` of `arXiv:2105.08139v1` (Andrey Sarantsev,
"Optimal Portfolio with Power Utility of Absolute and Relative Wealth") under every standing
assumption, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.exists_capmOptimization_witness`: joint intended-domain non-vacuity
  witness for repaired Theorem 2 with tradable benchmark $S_0$.
* `Papers.arxiv_2105_08139.exists_capmNoBenchOptimization_witness`: joint intended-domain
  non-vacuity witness for repaired Theorem 3 without direct benchmark
  investment.
* `Papers.arxiv_2105_08139.thm_capm_counterexample`: compiling counterexample to Equation
  `(187)` under all standing assumptions (`r < μ`, `σ > 0`, `β₀ > 0`,
  `γ ∈ (0, 1)`, positive benchmark weight `γ₁ > 0`, positive-definite `C`, `T > 0`).
* `Papers.arxiv_2105_08139.thm_capm_new_counterexample`: compiling counterexample to Equation
  `(224)` under all standing assumptions.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v1`):
  Section 2.3 (Equations `(187)` and `(224)`) and Sections 3.2–3.3.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical derivations of both compiled-paper
formula discrepancies.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

section WitnessesAndCounterexamples

private lemma posDef_fin_one {a : ℝ} (ha : 0 < a) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (funext fun i ↦ funext fun j ↦ ?_) fun x hx ↦ ?_
  · fin_cases i; fin_cases j; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i
    have hx0 : x 0 ≠ 0 := hi
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, star_trivial]
    nlinarith [sq_pos_of_ne_zero hx0]

private lemma inv_fin_one (a : ℝ) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![a⁻¹]] := by
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.inv_def]
  simp

private lemma posDef_diag_fin_two {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

private lemma inv_diag_fin_two {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![a⁻¹, d⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hd]

/-- Joint intended-domain non-vacuity witness for repaired Theorem 2:
constructs a non-degenerate CAPM market (`N = 1`, tradable benchmark $S_0$ plus one risky asset,
$r = 1/20, \mu = 3/20, \sigma = 1/2, \mathbf{b} = [1/2], \mathbf{C} = [[1/4]], \gamma = 1/2,
\gamma_1 = 1, \beta_0 = 1, \rho_1 = (1/4, 3/4), T = 1$), verifying every hypothesis simultaneously
and showing strict utility improvement over the pure-benchmark allocation $\beta_0 \mathbf{e}_0$. -/
theorem exists_capmOptimization_witness :
    ∃ (r μ σ : ℝ) (hσ : σ ≠ 0) (β₀ : ℝ) (b : Fin 1 → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (hC : C.PosDef) (γ : ℝ)
      (γBench : Fin 1 → ℝ) (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0),
      r < μ ∧ 0 < σ ∧ 0 < β₀ ∧ 0 < γ ∧ γ < 1 ∧ 0 < T ∧
      (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
      IsDeterministicBoundedPortfolio 2 (optimalCapmPortfolio γ σ β₀ b C γBench ρ) ∧
      (∀ s : ℝ≥0, HasPortfolioBeta b β₀ (optimalCapmPortfolio γ σ β₀ b C γBench ρ s)) ∧
      optimalCapmPortfolio γ σ β₀ b C γBench ρ 0 ≠ Pi.single (0 : Fin 2) β₀ ∧
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun _ _ ↦ Pi.single (0 : Fin 2) β₀) <
        expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun s _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s) := by
  let r : ℝ := 1 / 20
  let μ : ℝ := 3 / 20
  let σ : ℝ := 1 / 2
  have hσ : σ ≠ 0 := by norm_num
  let β₀ : ℝ := 1
  let b : Fin 1 → ℝ := ![1 / 2]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]
  have hC : C.PosDef := posDef_fin_one (by norm_num)
  let γ : ℝ := 1 / 2
  let γBench : Fin 1 → ℝ := ![1]
  let ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ := fun _ _ ↦ ![1 / 4, 3 / 4]
  let T : ℝ≥0 := 1
  have hγ0 : 0 < γ := by norm_num
  have hγ1 : γ < 1 := by norm_num
  have hT : 0 < T := zero_lt_one
  have hρ : ∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j) := fun j ↦
    ⟨fun i ↦ measurable_const, ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [ρ]⟩⟩
  have hMain := optimalCapmPortfolio_is_optimal r μ hσ β₀ b hC hγ0 hγ1 γBench hρ T
  have hbeta0 : HasPortfolioBeta b β₀ (Pi.single (0 : Fin 2) β₀) := by
    simp [hasPortfolioBeta_iff, dotProduct]
  have hne : Pi.single (0 : Fin 2) β₀ ≠ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0 := by
    intro heq
    have h1 := congrFun heq (Fin.succ 0)
    have hCinv : C⁻¹ = Matrix.of ![![4]] := by
      simpa [C] using inv_fin_one (1 / 4 : ℝ)
    rw [optimalCapmPortfolio_succ, hCinv] at h1
    simp only [Pi.single_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, capmBenchCovTail_apply, capmBenchCovHead_def, Fin.sum_univ_succ,
      capmCovMatrix_zero_zero, capmCovMatrix_zero_succ, capmCovMatrix_succ_zero,
      capmCovMatrix_succ_succ, b, C, σ, γBench, ρ, γ] at h1
    norm_num at h1
  have hlt := expectedTerminalUtility_capm_const_lt_optimal r μ hσ β₀ b hC hγ0 hγ1 γBench ρ
    (fun _ _ ↦ rfl) hT hbeta0 hne
  exact ⟨r, μ, σ, hσ, β₀, b, C, hC, γ, γBench, ρ, T, by norm_num, by norm_num, by norm_num,
    hγ0, hγ1, hT, hρ, hMain.1, hMain.2.1, hne.symm, hlt⟩

/-- Joint intended-domain non-vacuity witness for repaired Theorem 3:
constructs a non-degenerate CAPM market without direct benchmark investment (`N = 2`, $r = 1/20,
\mu = 3/20, \sigma = 1/2, \mathbf{b} = (1/2, 1/4), \mathbf{C} = \mathrm{diag}(1/4, 1/4),
\gamma = 1/2, \gamma_1 = 1, \beta_0 = 1, \rho_1 = (0, 1), T = 1$), verifying every hypothesis
simultaneously and showing strict utility improvement over the benchmark-independent formula
`(224)`. -/
theorem exists_capmNoBenchOptimization_witness :
    ∃ (r μ σ β₀ : ℝ) (b : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosDef) (γ : ℝ)
      (γBench : Fin 1 → ℝ) (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0),
      b ≠ 0 ∧ r < μ ∧ 0 < σ ∧ 0 < β₀ ∧ 0 < γ ∧ γ < 1 ∧ 0 < T ∧
      (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
      IsDeterministicBoundedPortfolio 2 (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ) ∧
      (∀ s : ℝ≥0, b ⬝ᵥ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s = β₀) ∧
      optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0 ≠
        (fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)) ∧
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun _ _ i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)) <
        expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun s _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) := by
  let r : ℝ := 1 / 20
  let μ : ℝ := 3 / 20
  let σ : ℝ := 1 / 2
  let β₀ : ℝ := 1
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have hb : b ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [b] at h
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
  have hC : C.PosDef := posDef_diag_fin_two (by norm_num) (by norm_num)
  let γ : ℝ := 1 / 2
  let γBench : Fin 1 → ℝ := ![1]
  let ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ := fun _ _ ↦ ![0, 1]
  let T : ℝ≥0 := 1
  have hγ0 : 0 < γ := by norm_num
  have hγ1 : γ < 1 := by norm_num
  have hT : 0 < T := zero_lt_one
  have hρ : ∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j) := fun j ↦
    ⟨fun i ↦ measurable_const, ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [ρ]⟩⟩
  have hMain := optimalCapmNoBenchPortfolio_is_optimal r μ σ β₀ hb hC hγ0 hγ1 γBench hρ T
  let pClaimed : Fin 2 → ℝ := fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)
  have hCinv : C⁻¹ = Matrix.diagonal ![4, 4] := by
    simpa [C] using
      inv_diag_fin_two (a := (1 / 4 : ℝ)) (d := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hpClaimed_eq : pClaimed = ![8 / 5, 4 / 5] := by
    ext i
    simp only [pClaimed, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hCinv, b, β₀]
    fin_cases i <;> norm_num
  have hpClaimed_beta : b ⬝ᵥ pClaimed = β₀ := by
    rw [hpClaimed_eq]
    norm_num [dotProduct, Fin.sum_univ_two, b, β₀]
  have hne : pClaimed ≠ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0 := by
    intro heq
    have h0 := congrFun heq 0
    have h0' : pClaimed 0 = optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0 0 := h0
    rw [hpClaimed_eq, optimalCapmNoBenchPortfolio_apply, hCinv] at h0'
    simp only [weightedBenchPortfolio_apply, Fin.sum_univ_one, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, b, β₀, γ, γBench, ρ] at h0'
    norm_num at h0'
  have hlt := expectedTerminalUtility_capmNoBench_const_lt_optimal r μ σ β₀ hb hC hγ0 hγ1 γBench ρ
    (fun _ _ ↦ rfl) hT hpClaimed_beta hne
  exact ⟨r, μ, σ, β₀, b, C, hC, γ, γBench, ρ, T, hb, by norm_num, by norm_num, by norm_num,
    hγ0, hγ1, hT, hρ, hMain.1, hMain.2.1, hne.symm, hlt⟩

/-- **Compiling counterexample to published Equation `(187)` in
`arXiv:2105.08139v1`**: with $N = 1, k = 1, r = 0, \mu = 1, \sigma = 1, \mathbf{b} = [0],
\mathbf{C} = [[1]], \gamma = 1/2, \gamma_1 = 1, \beta_0 = 1, \rho_1 = (0, 1), T = 1$, every
standing assumption holds, both the published formula $\mathbf{q}_{\text{paper}} =
\sigma^2 \mathbf{C}^{-1}(\mathbf{v} - v_0\mathbf{b})$ (giving portfolio $(1, 1)$) and the repaired
optimum $\mathbf{q}^* = -\frac{1}{\gamma}\mathbf{C}^{-1}(\mathbf{v} - v_0\mathbf{b})$ (giving
portfolio $(1, -2)$) satisfy the exposure constraint $\beta = \beta_0 = 1$, and
$$\mathbb{E}[\mathcal{U}(\pi_{\text{paper}})] = e^{3/4} < e^{15/8} =
\mathbb{E}[\mathcal{U}(\pi^*)].$$ -/
theorem thm_capm_counterexample :
    ∃ (r μ σ : ℝ) (hσ : σ ≠ 0) (β₀ : ℝ) (b : Fin 1 → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (hC : C.PosDef) (γ : ℝ)
      (γBench : Fin 1 → ℝ) (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0)
      (pClaimed : Fin 2 → ℝ),
      r < μ ∧ 0 < σ ∧ 0 < β₀ ∧ 0 < γ ∧ γ < 1 ∧ 0 < T ∧
      (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
      (∀ i : Fin 1, pClaimed i.succ =
        σ ^ 2 * (C⁻¹.mulVec (fun l ↦
          capmBenchCovTail σ b C γBench ρ 0 l -
            capmBenchCovHead σ b C γBench ρ 0 * b l)) i) ∧
      HasPortfolioBeta b β₀ pClaimed ∧
      HasPortfolioBeta b β₀ (optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) ∧
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) =
        Real.exp (3 / 4) ∧
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) =
        Real.exp (15 / 8) ∧
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) <
        expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) := by
  let r : ℝ := 0
  let μ : ℝ := 1
  let σ : ℝ := 1
  have hσ : σ ≠ 0 := one_ne_zero
  let β₀ : ℝ := 1
  let b : Fin 1 → ℝ := ![0]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  have hC : C.PosDef := posDef_fin_one zero_lt_one
  let γ : ℝ := 1 / 2
  let γBench : Fin 1 → ℝ := ![1]
  let ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ := fun _ _ ↦ ![0, 1]
  let T : ℝ≥0 := 1
  let pClaimed : Fin 2 → ℝ := ![1, 1]
  have hCinv : C⁻¹ = Matrix.of ![![1]] := by
    simpa [C] using inv_fin_one (1 : ℝ)
  have hpClaimed_formula : ∀ i : Fin 1, pClaimed i.succ =
      σ ^ 2 * (C⁻¹.mulVec (fun l ↦
        capmBenchCovTail σ b C γBench ρ 0 l -
          capmBenchCovHead σ b C γBench ρ 0 * b l)) i := by
    intro i; fin_cases i
    rw [hCinv]
    simp [pClaimed, Matrix.mulVec, dotProduct, capmBenchCovTail_apply, capmBenchCovHead_def,
      Fin.sum_univ_succ, b, C, σ, γBench, ρ]
  have hpClaimed_beta : HasPortfolioBeta b β₀ pClaimed := by
    simp [hasPortfolioBeta_iff, dotProduct, pClaimed, b, β₀]
  have hpOpt_eq : optimalCapmPortfolio γ σ β₀ b C γBench ρ 0 = ![1, -2] := by
    ext m
    induction m using Fin.cases with
    | zero =>
      simp [optimalCapmPortfolio_zero, dotProduct, b, β₀]
    | succ i =>
      fin_cases i
      rw [optimalCapmPortfolio_succ, hCinv]
      simp [Matrix.mulVec, dotProduct, capmBenchCovTail_apply, capmBenchCovHead_def,
        Fin.sum_univ_succ, b, C, σ, γBench, ρ, γ]
  have hExpClaimed :
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) =
        Real.exp (3 / 4) := by
    rw [expectedTerminalUtility_const_eq_exp (capmMarket r μ σ hσ b C hC) γ γBench ρ
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) T pClaimed]
    congr 1
    simp only [terminalHamiltonian_apply, quadHamiltonianSlice_def, quadDriftSlice_def,
      quadDiffSlice_def, quadDiffVecSlice_apply, capmMarket_cov, capmMarket_drift, capmMarket_rate,
      dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_succ, capmCovMatrix_zero_zero,
      capmCovMatrix_zero_succ, capmCovMatrix_succ_zero, capmCovMatrix_succ_succ, capmDrift_zero,
      capmDrift_succ, pClaimed, ρ, γBench, b, C, r, μ, σ, γ]
    norm_num
  have hExpOpt :
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) =
        Real.exp (15 / 8) := by
    rw [hpOpt_eq, expectedTerminalUtility_const_eq_exp (capmMarket r μ σ hσ b C hC) γ γBench ρ
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) T ![1, -2]]
    congr 1
    simp only [terminalHamiltonian_apply, quadHamiltonianSlice_def, quadDriftSlice_def,
      quadDiffSlice_def, quadDiffVecSlice_apply, capmMarket_cov, capmMarket_drift, capmMarket_rate,
      dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_succ, capmCovMatrix_zero_zero,
      capmCovMatrix_zero_succ, capmCovMatrix_succ_zero, capmCovMatrix_succ_succ, capmDrift_zero,
      capmDrift_succ, ρ, γBench, b, C, r, μ, σ, γ]
    norm_num
  have hLt :
      expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) <
        expectedTerminalUtility (capmMarket r μ σ hσ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) := by
    rw [hExpClaimed, hExpOpt]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact ⟨r, μ, σ, hσ, β₀, b, C, hC, γ, γBench, ρ, T, pClaimed, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, zero_lt_one,
    fun j ↦ ⟨fun i ↦ measurable_const, ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [ρ]⟩⟩,
    hpClaimed_formula, hpClaimed_beta,
    hasPortfolioBeta_optimalCapmPortfolio γ σ β₀ b C γBench ρ 0,
    hExpClaimed, hExpOpt, hLt⟩

/-- **Compiling counterexample to published Equation `(224)` in
`arXiv:2105.08139v1`**: with $N = 2, k = 1, r = 0, \mu = 1, \sigma = 1, \mathbf{b} = (1, 0),
\mathbf{C} = I_2, \gamma = 1/2, \gamma_1 = 1, \beta_0 = 1, \rho_1 = (0, 1), T = 1$, every standing
assumption holds, both the published benchmark-independent formula
$\pi_{\text{paper}} =
\frac{\beta_0 \mathbf{C}^{-1}\mathbf{b}}{\mathbf{b}^\top \mathbf{C}^{-1}\mathbf{b}}
= (1, 0)$ and the repaired optimum $\pi^* = (1, -2)$ satisfy $\mathbf{b} \cdot \pi = \beta_0 = 1$,
and
$$\mathbb{E}[\mathcal{U}(\pi_{\text{paper}})] = e^{5/4} < e^{7/4} =
\mathbb{E}[\mathcal{U}(\pi^*)].$$ -/
theorem thm_capm_new_counterexample :
    ∃ (r μ σ β₀ : ℝ) (b : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosDef) (γ : ℝ)
      (γBench : Fin 1 → ℝ) (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0)
      (pClaimed : Fin 2 → ℝ),
      b ≠ 0 ∧ r < μ ∧ 0 < σ ∧ 0 < β₀ ∧ 0 < γ ∧ γ < 1 ∧ 0 < T ∧
      (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
      pClaimed = (fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)) ∧
      b ⬝ᵥ pClaimed = β₀ ∧
      b ⬝ᵥ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0 = β₀ ∧
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) =
        Real.exp (5 / 4) ∧
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) =
        Real.exp (7 / 4) ∧
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) <
        expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) := by
  let r : ℝ := 0
  let μ : ℝ := 1
  let σ : ℝ := 1
  let β₀ : ℝ := 1
  let b : Fin 2 → ℝ := ![1, 0]
  have hb : b ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [b] at h
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  have hC : C.PosDef := posDef_diag_fin_two zero_lt_one zero_lt_one
  let γ : ℝ := 1 / 2
  let γBench : Fin 1 → ℝ := ![1]
  let ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ := fun _ _ ↦ ![0, 1]
  let T : ℝ≥0 := 1
  let pClaimed : Fin 2 → ℝ := fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)
  have hCinv : C⁻¹ = Matrix.diagonal ![1, 1] := by
    simpa [C] using inv_diag_fin_two (a := (1 : ℝ)) (d := (1 : ℝ)) one_ne_zero one_ne_zero
  have hpClaimed_eq : pClaimed = ![1, 0] := by
    ext i
    simp only [pClaimed, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hCinv, b, β₀]
    fin_cases i <;> norm_num
  have hpClaimed_beta : b ⬝ᵥ pClaimed = β₀ := by
    rw [hpClaimed_eq]
    norm_num [dotProduct, Fin.sum_univ_two, b, β₀]
  have hpOpt_eq : optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0 = ![1, -2] := by
    ext i
    rw [optimalCapmNoBenchPortfolio_apply, hCinv]
    simp only [weightedBenchPortfolio_apply, Fin.sum_univ_one, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, b, β₀, γ, γBench, ρ]
    fin_cases i <;> norm_num
  have hExpClaimed :
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) =
        Real.exp (5 / 4) := by
    rw [hpClaimed_eq, expectedTerminalUtility_const_eq_exp (capmNoBenchMarket r μ σ b C hC) γ
      γBench ρ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) T ![1, 0]]
    congr 1
    simp only [terminalHamiltonian_apply, quadHamiltonianSlice_def, quadDriftSlice_def,
      quadDiffSlice_def, quadDiffVecSlice_apply, capmNoBenchMarket_cov, capmNoBenchMarket_drift,
      capmNoBenchMarket_rate, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, capmNoBenchCovMatrix_apply,
      capmNoBenchDrift_apply, ρ, γBench, b, C, r, μ, σ, γ]
    norm_num
  have hExpOpt :
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) =
        Real.exp (7 / 4) := by
    rw [hpOpt_eq, expectedTerminalUtility_const_eq_exp (capmNoBenchMarket r μ σ b C hC) γ
      γBench ρ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) T ![1, -2]]
    congr 1
    simp only [terminalHamiltonian_apply, quadHamiltonianSlice_def, quadDriftSlice_def,
      quadDiffSlice_def, quadDiffVecSlice_apply, capmNoBenchMarket_cov, capmNoBenchMarket_drift,
      capmNoBenchMarket_rate, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, capmNoBenchCovMatrix_apply,
      capmNoBenchDrift_apply, ρ, γBench, b, C, r, μ, σ, γ]
    norm_num
  have hLt :
      expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T (fun _ _ ↦ pClaimed) <
        expectedTerminalUtility (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
          (fun _ _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) := by
    rw [hExpClaimed, hExpOpt]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact ⟨r, μ, σ, β₀, b, C, hC, γ, γBench, ρ, T, pClaimed, hb, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, zero_lt_one,
    fun j ↦ ⟨fun i ↦ measurable_const, ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [ρ]⟩⟩,
    rfl, hpClaimed_beta,
    dotProduct_optimalCapmNoBenchPortfolio γ β₀ hb hC γBench ρ 0,
    hExpClaimed, hExpOpt, hLt⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2105_08139

end
