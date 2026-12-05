module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.JetExpansion
public import Papers.arxiv_2103_06650.Property1
public import Papers.arxiv_2103_06650.QuadraticReduction
public import Papers.arxiv_2103_06650.QuantifierElimination
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Tactic

/-!
# Main Concavity Theorems for Generalized Rényi Entropy Power

Main results of Guo–Yuan–Gao (`arXiv:2103.06650v1`), synthesizing the analytic evolution
inequalities (`EntropyDerivatives.lean`, `JetExpansion.lean`), automatic fourth-order jet decay
for Schwartz densities when `2 ≤ p` (`Property1.lean`), the fourth-order integration-by-parts
reduction and SOS decomposition (`QuadraticReduction.lean`), and the quantifier-free
characterization `\Phi(n, p, \mu)` (`QuantifierElimination.lean`):
- `lemma_pr1` (`Lemma \ref{lm-pr1}`, Sections 2.1 and 2.4): reduction of
  `\frac{\mathrm{d}^2}{\mathrm{d}t^2} N_p(u(t)) \le 0` to
  `0 \le \int u^{3p-6} E_{2,n}` under `0 \le \mu` and `p \ge 1 - \mu / n`.
- `theorem_m1` (`Theorem \ref{th-m1}`, Section 2.1), `theorem_main1`, and
  `theorem_main1_concaveOn` (`Theorem \ref{th-main1}`, Section 3): second-derivative nonpositivity
  and `ConcaveOn ℝ (Ioi 0)` concavity of `genRenyiEntropyPower μ p (u t)` along regular solutions
  of `\partial_t u = \Delta(u^p)` satisfying `HasFourthOrderJetDecay` whenever `0 \le \mu` and
  `phiFormula n p μ`, together with the Schwartz specializations `theorem_main1_of_schwartz` and
  `theorem_main1_concaveOn_of_schwartz` for `2 ≤ p` (`Property \ref{lemma4}`, `main.tex` line 499).
- `barenblattMu_ge_one_of_phi1`, `barenblattMu_ge_one_iff_phi1`, `problemIII_barenblattMu_of_phi1`,
  `table_col4_of_savare_toscani`, `savare_toscani_concavity`, and `savare_toscani_concaveOn`
  (Section 3.4): equivalence `p \ge 1 - \mu / n \leftrightarrow p \ge 1 - 1 / n` at the
  Savaré–Toscani exponent `\mu = \mathrm{barenblattMu}(n, p) = 2 + n(p - 1)`, embedding of
  `\varphi_1 \wedge \varphi_2` into column 4 of Table 1 across rows `1..8`, and concavity of
  `InformationTheory.renyiEntropyPower p (u t)`.
- `example_n2_p11_5_mu2` (Section 3.4): explicit verification for
  `(n, p, \mu, c_1) = (2, 11/5, 2, -5/9)` in `tableEntry 1 2`, including
  `11/5 \ge 1 - 2/2`, `0 \le 2`, and both the literal `\sqrt{2}` and rationalized SOS
  completions of the reduced binary quadratic form.

## Main declarations

- `Papers.arxiv_2103_06650.lemma_pr1`
- `Papers.arxiv_2103_06650.theorem_m1`
- `Papers.arxiv_2103_06650.theorem_main1`
- `Papers.arxiv_2103_06650.theorem_main1_concaveOn`
- `Papers.arxiv_2103_06650.theorem_main1_of_schwartz`
- `Papers.arxiv_2103_06650.theorem_main1_concaveOn_of_schwartz`
- `Papers.arxiv_2103_06650.barenblattMu_ge_one_of_phi1`
- `Papers.arxiv_2103_06650.barenblattMu_ge_one_iff_phi1`
- `Papers.arxiv_2103_06650.problemIII_barenblattMu_of_phi1`
- `Papers.arxiv_2103_06650.table_col4_of_savare_toscani`
- `Papers.arxiv_2103_06650.savare_toscani_concavity`
- `Papers.arxiv_2103_06650.savare_toscani_concaveOn`
- `Papers.arxiv_2103_06650.example_n2_p11_5_mu2`

## Source correspondence

- `arXiv:2103.06650v1`, Sections 2.1 & 2.4, `Lemma \ref{lm-pr1}`: `lemma_pr1`.
- `arXiv:2103.06650v1`, Section 2.1, `Theorem \ref{th-m1}`: `theorem_m1`.
- `arXiv:2103.06650v1`, Sections 2.2 (`Property \ref{lemma4}`, line 499) & 3
  (`Theorem \ref{th-main1}`): `theorem_main1`, `theorem_main1_concaveOn`,
  `theorem_main1_of_schwartz`, `theorem_main1_concaveOn_of_schwartz`.
- `arXiv:2103.06650v1`, Section 3.4: `barenblattMu_ge_one_of_phi1`, `barenblattMu_ge_one_iff_phi1`,
  `problemIII_barenblattMu_of_phi1`, `table_col4_of_savare_toscani`, `savare_toscani_concavity`,
  `savare_toscani_concaveOn`, `example_n2_p11_5_mu2`.

## Formalization notes

- Lemma `lm-pr1`, Theorem `th-m1`, and Theorem `th-main1` require `0 \le \mu` in addition to
  `p \ge 1 - \mu / n` (see `Papers/arxiv_2103_06650/README.md` and `Counterexamples.lean`).
- In Section 3.4 (line 1110 of `main.tex`), the parameter tuple `(n, p, \mu) = (2, 11/5, 2)` is
  referred to as `\mathbb{T}(1,1)` instead of `\mathbb{T}(1,2)`.
-/

@[expose] public section

noncomputable section

open InformationTheory InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff

namespace Papers.arxiv_2103_06650

open scoped SchwartzMap

section MainResults

/-- **Lemma 1** (`Lemma \ref{lm-pr1}`, repaired with `0 ≤ μ`): along a regular solution `u` of
`∂_t u = Δ(u^p)` on `(0, ∞) × ℝⁿ`, if `0 ≤ μ` and `p ≥ 1 - μ / n`, then nonnegativity of
`∫ u(t, x)^{3p - 6} E_{2,n}(u(t))(x) dx` implies `d²/dt² N_p(u(t)) ≤ 0`. -/
theorem lemma_pr1 {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp : p ≠ 1) (hμ : 0 ≤ μ)
    (hpmu : p ≥ 1 - μ / (n : ℝ))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (he2n_nonneg : 0 ≤ ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x) :
    deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t ≤ 0 := by
  have hle := second_deriv_genRenyiEntropyPower_le_e2n_integral hn hp hμ hpmu hu ht
  have hpref : 0 ≤ (p ^ 2 * μ / (n : ℝ) ^ 2) *
      Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
      (∫ x, (u t x) ^ p)⁻¹ := by
    refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) ?_
    · exact div_nonneg (mul_nonneg (sq_nonneg p) hμ) (sq_nonneg _)
    · exact inv_nonneg.mpr (integral_nonneg fun x ↦ Real.rpow_nonneg (hu.pos t ht x).le p)
  have hrhs : -(p ^ 2 * μ / (n : ℝ) ^ 2) *
      Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
      (∫ x, (u t x) ^ p)⁻¹ *
      ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x ≤ 0 := by
    have hprod := mul_nonneg hpref he2n_nonneg
    linarith
  exact hle.trans hrhs

/-- **Theorem 1** (`Theorem \ref{th-m1}`, repaired with `0 ≤ μ`): if `1 ≤ n`, `0 < p`, `p ≠ 1`,
`0 ≤ μ`, and `phiFormula n p μ` holds, then at every `t > 0` where `u t` satisfies fourth-order
jet decay (`HasFourthOrderJetDecay p (u t)`), the generalized Rényi entropy power has nonpositive
second time derivative `d²/dt² N_p(u(t)) ≤ 0`. -/
theorem theorem_m1 {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hμ : 0 ≤ μ)
    (hphi : phiFormula n p μ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (hdecay : HasFourthOrderJetDecay p (u t)) :
    deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t ≤ 0 := by
  obtain ⟨c1, hc1, hquad, hpmu⟩ := problemIII_of_phiFormula hn hp0 hp1 μ hphi
  have he2n_nonneg : 0 ≤ ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x :=
    e2n_integral_nonneg_of_quadForm hn hp1 hc1 hquad
      (slice_contDiff_of_regular hu ht) (hu.pos t ht) hdecay
  exact lemma_pr1 hn hp1 hμ hpmu hu ht he2n_nonneg

/-- **Theorem 2** (`Theorem \ref{th-main1}`, second-derivative form along `(0, ∞)`, repaired with
`0 ≤ μ`): along any regular solution `u` of `∂_t u = Δ(u^p)` satisfying `HasFourthOrderJetDecay`
for all `t > 0`, if `0 ≤ μ` and `phiFormula n p μ` holds, then `d²/dt² N_p(u(t)) ≤ 0` for every
`t > 0`. -/
theorem theorem_main1 {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hμ : 0 ≤ μ)
    (hphi : phiFormula n p μ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u)
    (hdecay : ∀ t > 0, HasFourthOrderJetDecay p (u t)) :
    ∀ t > 0, deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t ≤ 0 :=
  fun t ht ↦ theorem_m1 hn hp0 hp1 hμ hphi hu ht (hdecay t ht)

/-- **Theorem 2** (`Theorem \ref{th-main1}`, concavity on `(0, ∞)`, repaired with `0 ≤ μ`):
under the hypotheses of `theorem_main1`, `t ↦ genRenyiEntropyPower μ p (u t)` is concave on
`(0, ∞)`. -/
theorem theorem_main1_concaveOn {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hμ : 0 ≤ μ) (hphi : phiFormula n p μ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u)
    (hdecay : ∀ t > 0, HasFourthOrderJetDecay p (u t)) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t ↦ genRenyiEntropyPower μ p (u t)) := by
  refine concaveOn_of_deriv2_nonpos (convex_Ioi (0 : ℝ))
    (continuousOn_genRenyiEntropyPower hp1 μ hu) ?_ ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact differentiableOn_genRenyiEntropyPower hp1 μ hu
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht ↦
      (hasDerivAt_deriv_genRenyiEntropyPower hn hp1 μ hu ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    simpa [Function.iterate_succ, Function.iterate_zero] using
      theorem_main1 hn hp0 hp1 hμ hphi hu hdecay t ht

/-- **Theorem 2** (`Theorem \ref{th-main1}`, Schwartz specialization for `2 ≤ p`, second-derivative
form on `(0, ∞)`): when `2 ≤ p`, positive Schwartz slices automatically satisfy
`HasFourthOrderJetDecay` (`Property \ref{lemma4}`, `main.tex` line 499), so
`d²/dt² N_p(u(t)) ≤ 0` holds for every `t > 0` whenever `0 ≤ μ` and `phiFormula n p μ`. -/
theorem theorem_main1_of_schwartz {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp : 2 ≤ p)
    (hμ : 0 ≤ μ) (hphi : phiFormula n p μ)
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hu : IsRegularNonlinearHeatSolution n p (fun t x ↦ u t x)) :
    ∀ t > 0, deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t ≤ 0 :=
  theorem_main1 hn (by linarith) (by linarith) hμ hphi hu
    (fun t ht ↦ hasFourthOrderJetDecay_of_schwartz hp (u t) (hu.pos t ht))

/-- **Theorem 2** (`Theorem \ref{th-main1}`, Schwartz specialization for `2 ≤ p`, concavity on
`(0, ∞)`): when `2 ≤ p`, `t ↦ genRenyiEntropyPower μ p (u t)` is concave on `(0, ∞)` along any
Schwartz-valued regular solution whenever `0 ≤ μ` and `phiFormula n p μ`. -/
theorem theorem_main1_concaveOn_of_schwartz {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp : 2 ≤ p)
    (hμ : 0 ≤ μ) (hphi : phiFormula n p μ)
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hu : IsRegularNonlinearHeatSolution n p (fun t x ↦ u t x)) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t ↦ genRenyiEntropyPower μ p (u t)) :=
  theorem_main1_concaveOn hn (by linarith) (by linarith) hμ hphi hu
    (fun t ht ↦ hasFourthOrderJetDecay_of_schwartz hp (u t) (hu.pos t ht))

end MainResults

section Specializations

/-- Under `1 ≤ n` and Savaré–Toscani's condition `p ≥ 1 - 1 / n`, the Barenblatt exponent
`barenblattMu n p = 2 + n(p - 1)` satisfies `1 ≤ barenblattMu n p` (hence `0 ≤ barenblattMu n p`)
and `p ≥ 1 - barenblattMu n p / n`. -/
theorem barenblattMu_ge_one_of_phi1 {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hphi1 : phi1Cond n p) :
    1 ≤ barenblattMu n p ∧ p ≥ 1 - barenblattMu n p / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [phi1Cond_def] at hphi1
  rw [barenblattMu_def]
  have hmul : (n : ℝ) * (p - 1) ≥ -1 := by
    have h1 : (n : ℝ) * p ≥ (n : ℝ) * (1 - 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hphi1 hn_pos.le
    have h2 : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by
      field_simp [hn_pos.ne']
    linarith
  refine ⟨by linarith, ?_⟩
  have hdiv : 1 - (2 + (n : ℝ) * (p - 1)) / (n : ℝ) = 2 * (1 - 1 / (n : ℝ)) - p := by
    field_simp [hn_pos.ne']
    ring
  rw [ge_iff_le, hdiv]
  linarith

/-- At the Barenblatt exponent `μ = barenblattMu n p = 2 + n(p - 1)` with `1 ≤ n`, the reduction
condition `p ≥ 1 - μ / n` (`main.tex` line 1102) is equivalent to Savaré–Toscani's condition
`phi1Cond n p` (`p ≥ 1 - 1 / n`). -/
theorem barenblattMu_ge_one_iff_phi1 {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    p ≥ 1 - barenblattMu n p / (n : ℝ) ↔ phi1Cond n p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [phi1Cond_def, barenblattMu_def]
  have hdiv : 1 - (2 + (n : ℝ) * (p - 1)) / (n : ℝ) = 2 * (1 - 1 / (n : ℝ)) - p := by
    field_simp [hn_pos.ne']
    ring
  rw [ge_iff_le, ge_iff_le, hdiv]
  constructor <;> intro h <;> linarith

private lemma eq_one_of_le_four_ninths_of_phi1 {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ≤ 4 / 9) (hphi1 : phi1Cond n p) : n = 1 := by
  by_contra hn1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [phi1Cond_def, ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn_pos]
    at hphi1
  nlinarith

/-- Savaré–Toscani's condition `phi1Cond n p ∧ phi2Cond n p μ` (`main.tex` line 1097) lies in
column 4 of Table 1 (`tableEntry i 4 n p μ` for some row `i ∈ Finset.Icc 1 8`) across all
eight regimes of `p > 0`, `p ≠ 1`. -/
theorem table_col4_of_savare_toscani {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) (hphi1 : phi1Cond n p) (hphi2 : phi2Cond n p μ) :
    ∃ i ∈ Finset.Icc 1 8, tableEntry i 4 n p μ := by
  rcases lt_trichotomy p (4 / 9 : ℝ) with hp4 | rfl | hp4
  · have hn1 : n = 1 := eq_one_of_le_four_ninths_of_phi1 hn hp4.le hphi1
    subst hn1
    rw [phi2Cond_def, Nat.cast_one, one_mul] at hphi2
    refine ⟨8, by decide, ?_, ?_⟩
    · rw [tableRowCond_def]
      exact ⟨hp0, hp4⟩
    · rw [tableColCond_def]
      refine ⟨rfl, by linarith, by linarith⟩
  · have hn1 : n = 1 := eq_one_of_le_four_ninths_of_phi1 hn le_rfl hphi1
    subst hn1
    rw [phi2Cond_def, Nat.cast_one, one_mul] at hphi2
    refine ⟨7, by decide, ?_, ?_⟩
    · rw [tableRowCond_def]; rfl
    · rw [tableColCond_def]
      refine ⟨rfl, by linarith, by linarith⟩
  · rcases lt_trichotomy p n1Param with hp_n1 | rfl | hp_n1
    · refine ⟨6, by decide, ?_, ?_⟩
      · rw [tableRowCond_def]
        exact ⟨hp4, hp_n1⟩
      · rw [tableColCond_def]
        exact ⟨hphi1, hphi2⟩
    · refine ⟨5, by decide, ?_, ?_⟩
      · rw [tableRowCond_def]; rfl
      · rw [tableColCond_def]
        exact ⟨hphi1, hphi2⟩
    · rcases le_or_gt p (13 / 9 : ℝ) with hp13 | hp13
      · refine ⟨4, by decide, ?_, ?_⟩
        · rw [tableRowCond_def]
          exact ⟨hp_n1, hp13, hp1⟩
        · rw [tableColCond_def]
          exact ⟨hphi1, hphi2⟩
      · rcases lt_trichotomy p n2Param with hp_n2 | rfl | hp_n2
        · refine ⟨3, by decide, ?_, ?_⟩
          · rw [tableRowCond_def]
            exact ⟨hp13, hp_n2⟩
          · rw [tableColCond_def]
            exact ⟨hphi1, hphi2⟩
        · refine ⟨2, by decide, ?_, ?_⟩
          · rw [tableRowCond_def]; rfl
          · rw [tableColCond_def]
            exact ⟨hphi1, hphi2⟩
        · refine ⟨1, by decide, ?_, ?_⟩
          · rw [tableRowCond_def]
            exact hp_n2
          · rw [tableColCond_def]
            exact ⟨hphi1, hphi2⟩

/-- Direct verification of Savaré–Toscani's exponent `μ = barenblattMu n p = 2 + n(p - 1)`
under `p ≥ 1 - 1 / n` (Section 3.4, lines 1095–1103): `c_1 = θ_1 ≤ 0` annihilates
`\widehat{L}_{a,b}` (`lHatJetPoly_at_barenblattMu_theta1`), establishing
`problemIII n p (barenblattMu n p)` directly without table case-splitting. -/
theorem problemIII_barenblattMu_of_phi1 {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp1 : p ≠ 1) (hphi1 : phi1Cond n p) :
    problemIII n p (barenblattMu n p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1_sq : 0 < (p - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp1)
  refine ⟨theta1 n p, ?_, ?_, (barenblattMu_ge_one_of_phi1 hn hphi1).2⟩
  · rw [theta1_def]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp1_sq.le
  · intro m2 m5
    have hs1 : s1Param n p (barenblattMu n p) (theta1 n p) = 0 := by
      rw [s1_at_theta1 n hp1, barenblattMu_def]
      ring
    have hs2 : s2Param n p (barenblattMu n p) (theta1 n p) = 0 := by
      rw [s2_at_theta1 n hp1, barenblattMu_def]
      ring
    have hs3 : s3Param n p (barenblattMu n p) (theta1 n p) = 0 := by
      rw [s3_at_theta1 n hp1, barenblattMu_def]
      ring
    have hA1 : quadCoeffA1 n p (barenblattMu n p) (theta1 n p) = 0 := by
      rw [quadCoeffA1_eq (by omega), hs1, mul_zero]
    have hA3 : quadCoeffA3 n p (barenblattMu n p) (theta1 n p) = 0 := by
      rw [quadCoeffA3_eq (by omega), hs2, mul_zero]
    have hd := quadDiscriminant_eq (by omega : n ≠ 0) p (barenblattMu n p) (theta1 n p)
    rw [hA1, hA3, hs3, zero_mul, zero_sub, mul_zero] at hd
    have hA2 : quadCoeffA2 n p (barenblattMu n p) (theta1 n p) = 0 := by
      have hsq : quadCoeffA2 n p (barenblattMu n p) (theta1 n p) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    simp [hA1, hA2, hA3]

/-- Specialization of `theorem_main1` to the canonical Rényi entropy power
`InformationTheory.renyiEntropyPower p (u t)` (`μ = barenblattMu n p`) under Savaré–Toscani's
condition `p ≥ 1 - 1 / n` (Section 3.4). -/
theorem savare_toscani_concavity {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hphi1 : phi1Cond n p)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u)
    (hdecay : ∀ t > 0, HasFourthOrderJetDecay p (u t)) :
    ∀ t > 0, deriv (fun s ↦ deriv (fun r ↦ renyiEntropyPower p (u r)) s) t ≤ 0 := by
  have hμ : 0 ≤ barenblattMu n p := by
    linarith [(barenblattMu_ge_one_of_phi1 hn hphi1).1]
  have hphi : phiFormula n p (barenblattMu n p) :=
    phiFormula_of_problemIII hn hp0 hp1 (barenblattMu n p)
      (problemIII_barenblattMu_of_phi1 hn hp1 hphi1)
  have hgen := theorem_main1 hn hp0 hp1 hμ hphi hu hdecay
  have hfun : (fun r ↦ renyiEntropyPower p (u r)) =
      fun r ↦ genRenyiEntropyPower (barenblattMu n p) p (u r) :=
    funext fun r ↦ (genRenyiEntropyPower_barenblattMu p (u r)).symm
  rw [hfun]
  exact hgen

/-- Specialization of `theorem_main1_concaveOn` to the canonical Rényi entropy power
`InformationTheory.renyiEntropyPower p (u t)` (`μ = barenblattMu n p`): under `p ≥ 1 - 1 / n`,
`t ↦ renyiEntropyPower p (u t)` is concave on `(0, ∞)` (Section 3.4). -/
theorem savare_toscani_concaveOn {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hphi1 : phi1Cond n p)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u)
    (hdecay : ∀ t > 0, HasFourthOrderJetDecay p (u t)) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t ↦ renyiEntropyPower p (u t)) := by
  have hμ : 0 ≤ barenblattMu n p := by
    linarith [(barenblattMu_ge_one_of_phi1 hn hphi1).1]
  have hphi : phiFormula n p (barenblattMu n p) :=
    phiFormula_of_problemIII hn hp0 hp1 (barenblattMu n p)
      (problemIII_barenblattMu_of_phi1 hn hp1 hphi1)
  have hfun : (fun t ↦ renyiEntropyPower p (u t)) =
      fun t ↦ genRenyiEntropyPower (barenblattMu n p) p (u t) :=
    funext fun t ↦ (genRenyiEntropyPower_barenblattMu p (u t)).symm
  rw [hfun]
  exact theorem_main1_concaveOn hn hp0 hp1 hμ hphi hu hdecay

/-- Explicit verification of the Section 3.4 parameter tuple
`(n, p, μ, c_1) = (2, 11 / 5, 2, -5 / 9)` (`main.tex` lines 1106–1111):
1. `(2, 11/5, 2)` belongs to cell `𝕋(1, 2)` of Table 1 (`phiFormula 2 (11/5) 2`), strictly
   extends Savaré–Toscani (`¬ phi2Cond 2 (11/5) 2`), and satisfies `11/5 ≥ 1 - 2/2` and `0 ≤ 2`.
2. `p_7 = 172 / 25`, `A_1 = 8`, `A_2 = 344 / 25`, `A_3 = 744 / 125`, and the reduced quadratic
   form equals both the literal `(2 √2 m_2 + (344 / (100 √2)) m_5)^2 + (22/625) m_5^2`
   (`main.tex` line 1107) and `8 (m_2 + (43/50) m_5)^2 + (22/625) m_5^2`. -/
theorem example_n2_p11_5_mu2 :
    tableEntry 1 2 2 (11 / 5) 2 ∧
      phiFormula 2 (11 / 5) 2 ∧
      ¬ phi2Cond 2 (11 / 5) 2 ∧
      (11 / 5 : ℝ) ≥ 1 - (2 : ℝ) / (2 : ℕ) ∧
      0 ≤ (2 : ℝ) ∧
      p7Coeff 2 (11 / 5) 2 (-5 / 9) = 172 / 25 ∧
      (∀ m2 m5 : ℝ,
        quadCoeffA1 2 (11 / 5) 2 (-5 / 9) * m2 ^ 2 +
          quadCoeffA2 2 (11 / 5) 2 (-5 / 9) * m2 * m5 +
          quadCoeffA3 2 (11 / 5) 2 (-5 / 9) * m5 ^ 2 =
        (2 * Real.sqrt 2 * m2 + (344 / (100 * Real.sqrt 2)) * m5) ^ 2 +
          (22 / 625 : ℝ) * m5 ^ 2) ∧
      (∀ m2 m5 : ℝ,
        quadCoeffA1 2 (11 / 5) 2 (-5 / 9) * m2 ^ 2 +
          quadCoeffA2 2 (11 / 5) 2 (-5 / 9) * m2 * m5 +
          quadCoeffA3 2 (11 / 5) 2 (-5 / 9) * m5 ^ 2 =
        8 * (m2 + (43 / 50 : ℝ) * m5) ^ 2 + (22 / 625 : ℝ) * m5 ^ 2) := by
  have hsqrt17 : Real.sqrt 17 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrow1 : tableRowCond 1 (11 / 5) := by
    rw [tableRowCond_def, n2Param_def]
    norm_num at hsqrt17 ⊢
    linarith
  have hcol12 : tableColCond 1 2 2 (11 / 5) 2 := by
    rw [tableColCond_def, theta1_def, theta4_def, theta5_def]
    norm_num
  have ht12 : tableEntry 1 2 2 (11 / 5) 2 := ⟨hrow1, hcol12⟩
  refine ⟨ht12, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (phiFormula_iff_disjunction 2 (11 / 5) 2).mpr (Or.inl ht12)
  · rw [phi2Cond_def]
    norm_num
  · rw [p7Coeff_def]
    norm_num
  · intro m2 m5
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_pow4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsqrt2_sq]; norm_num
    rw [quadCoeffA1_def, quadCoeffA2_def, quadCoeffA3_def]
    field_simp [hsqrt2_ne]
    ring_nf
    rw [hsqrt2_sq, hsqrt2_pow4]
    ring
  · intro m2 m5
    rw [quadCoeffA1_def, quadCoeffA2_def, quadCoeffA3_def]
    norm_num
    ring

end Specializations

end Papers.arxiv_2103_06650
