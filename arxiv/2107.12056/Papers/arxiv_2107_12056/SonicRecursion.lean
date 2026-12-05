module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.BranchBounds
public import Papers.arxiv_2107_12056.FormalSeries

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Higher-Order Sonic Recursion, Erratum Counterexample, and LPH Sequences

This module formalizes the $N \ge 2$ linear recursive coefficient system
$\mathcal{A}_N (\rho_N, \omega_N)^T = (\mathcal{F}_N, \mathcal{G}_N)^T$ around a sonic point $y_*$
for the self-similar polytropic Euler-Poisson system (`arxiv-2107.12056`), proves a compiling
counterexample refuting the printed sign slip in $\mathcal{F}_N^I$, and constructs the
Larson-Penston-Hunter (LPH) formal Taylor sequences together with their uniqueness, satisfaction of
all formal coefficient equations, and continuity in $y_* \in [y_f(\gamma), y_F(\gamma)]$.

## Main declarations

- `sonicRecFI`, `sonicRecFII`, `sonicRecF`,
  `sonicRecGI`, `sonicRecGTildeII`, `sonicRecGII`,
  `sonicRecG`: repaired $N \ge 2$ lower-order recursive source terms.
- `sonicRecGTildeII_triple_eq_of_sonic`, `sonicRecF_congr`,
  `sonicRecG_congr`: triple-sum sonic equivalence and strict lower-order congruence.
- `epCoeffLHS1_sub_epCoeffRHS1_of_two_le`,
  `epCoeffLHS2_sub_epCoeffRHS2_of_two_le`,
  `epCoeffEq_iff_sonicMatrixA_mulVec`: exact equivalence between the $N$-th formal
  power-series equations and $\mathcal{A}_N (\rho_N, \omega_N)^T = (\mathcal{F}_N, \mathcal{G}_N)^T$
  for $N \ge 2$.
- `lphCoeffStage`, `lphCoeffPair`, `lphRhoCoeff`,
  `lphOmegaCoeff`, `IsLPHSeq`, `isLPHSeq_iff_eq_lphCoeff`,
  `epCoeffEq_lphCoeff`, `continuousOn_lphRhoCoeff`,
  `continuousOn_lphOmegaCoeff`: LPH formal Taylor sequences, uniqueness, formal-ODE
  satisfaction for all $N \in \mathbb{N}$, and continuity across $[y_f(\gamma), y_F(\gamma)]$.
- `sonicRecFIPrinted`, `lemN_printed_sign_counterexample`,
  `witness_isLPHSeq`: compiling erratum counterexample and concrete positive/negative
  witnesses for `IsLPHSeq`.

## Source correspondence

Corresponds to `arXiv:2107.12056v1`:
- Section 2.2 (`\label{Lem:N}`, `\label{E:RECURSIVE}`, `\label{E:FNDEF}`, `\label{E:GNDEF}`,
  `\label{E:RHONOMNDEF}`, lines 800–1125).
- Section 2.4 (`\label{def:LPH}`, `\label{E:FORMAL2}`, `\label{E:RWCOND}`, lines 1193–1227).
- Appendix B (`\label{lem:FGbound}`, `\label{eq:FN1}`–`\label{eq:FN5}`, `\label{eq:GN2tilde}`,
  lines 3035–3120).

## Formalization notes

- **`\label{Lem:N}` and `\label{lem:FGbound}` (`arXiv:2107.12056v1` lines 811, 817, 856, 862, 3039,
  3100)**: When factoring $-\rho_1$ (respectively $-\omega_1$) out of
  $-\rho_1 \cdot 2y_* (\omega^2)_{N-1} - \rho_1 (\omega^2)_{N-2}$ from `\label{eq:coefficients1}`
  (line 633), the paper misprints $-\rho_1 \bigl(2y_* (\omega^2)_{N-1} - (\omega^2)_{N-2}\bigr)$
  inside $\mathcal{F}_N^I$ (and analogously inside $\mathcal{G}_N^I$) instead of
  $-\rho_1 \bigl(2y_* (\omega^2)_{N-1} + (\omega^2)_{N-2}\bigr)$. This sign slip shifts
  $\mathcal{F}_N^{II} - \mathcal{F}_N^I$ by $-2 \rho_1 (\omega^2)_{N-2}$, which at $N = 2$ equals
  $-2 \rho_1 \omega_0^2 \ne 0$ on the LPH branch (`lemN_printed_sign_counterexample`).
  `sonicRecFI` and `sonicRecGI` incorporate the repaired $+$ sign.
- **`\label{Lem:N}` (`arXiv:2107.12056v1` line 878 vs Appendix B line 3113)**: Line 878 filters the
  triple sum in $\widetilde{\mathcal{G}}_N^{II}$ by $j \ne N$, which retains the $(l, k, j) =
  (N, 0, 0)$ term $\omega_N G(y_*, \rho_0, \omega_0)$ containing $\omega_N$; Appendix B line 3113
  filters by $l, j \ne N$. `sonicRecGTildeII` uses $l \ne N \land j \ne N$ so
  $\mathcal{G}_N$ is syntactically independent of $\omega_N$, and
  `sonicRecGTildeII_triple_eq_of_sonic` proves equality of the two sums whenever
  $G(y_*, \rho_0, \omega_0) = 0$.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology Matrix

namespace Papers.arxiv_2107_12056

/-! ### 1. Higher-Order Recursive System $N \ge 2$ (`\label{Lem:N}`) -/

section HigherOrderRecursion

/-- Repaired lower-order left-hand side source term $\mathcal{F}_N^I$ (`\label{Lem:N}` line 817,
Appendix B `\label{eq:FN1}`–`\label{eq:FN3}`, with repaired $+(\omega^2)_{N-2}$). -/
def sonicRecFI (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  -ρ 1 * y_star ^ 2 *
      (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) -
    ρ 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N + shiftCoeff (cauchyProd2 ω ω) 2 N) +
    (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * ρ (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
    γ * ρ 1 * faaDiBrunoPTail γ ρ N

theorem sonicRecFI_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecFI γ y_star ρ ω N =
      -ρ 1 * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) -
        ρ 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N + shiftCoeff (cauchyProd2 ω ω) 2 N) +
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
          ((kj.1 : ℝ) + 1) * ρ (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
        γ * ρ 1 * faaDiBrunoPTail γ ρ N := rfl

/-- Lower-order right-hand side source term $\mathcal{F}_N^{II}$ (`\label{Lem:N}` lines 836–837,
Appendix B `\label{eq:FN4}`–`\label{eq:FN5}`). -/
def sonicRecFII (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  (γ - 1) * (2 - γ) * shiftCoeff ρ 1 N +
    (γ - 1) * (y_star *
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), ρ kj.1 * ω kj.2) +
      shiftCoeff (cauchyProd2 ρ ω) 1 N) -
    4 * π / (4 - 3 * γ) * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            ρ k * ρ jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) +
    2 * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            ρ k * ω jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 ρ ω ω) 1 N)

theorem sonicRecFII_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecFII γ y_star ρ ω N =
      (γ - 1) * (2 - γ) * shiftCoeff ρ 1 N +
        (γ - 1) * (y_star *
            (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N),
              ρ kj.1 * ω kj.2) +
          shiftCoeff (cauchyProd2 ρ ω) 1 N) -
        4 * π / (4 - 3 * γ) * (y_star *
            (∑ k ∈ Finset.range (N + 1),
              ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
                ρ k * ρ jl.1 * ω jl.2) +
          shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) +
        2 * (y_star *
            (∑ k ∈ Finset.range (N + 1),
              ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
                ρ k * ω jl.1 * ω jl.2) +
          shiftCoeff (cauchyProd3 ρ ω ω) 1 N) := rfl

/-- Total density recursive source term $\mathcal{F}_N = \mathcal{F}_N^{II} - \mathcal{F}_N^I$
(`\label{E:FNDEF}`). -/
def sonicRecF (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  sonicRecFII γ y_star ρ ω N - sonicRecFI γ y_star ρ ω N

theorem sonicRecF_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecF γ y_star ρ ω N = sonicRecFII γ y_star ρ ω N - sonicRecFI γ y_star ρ ω N := rfl

/-- Repaired lower-order left-hand side velocity source term $\mathcal{G}_N^I$ (`\label{Lem:N}`
lines 862–864, Appendix B line 3100, with repaired $+(\omega^2)_{N-2}$). -/
def sonicRecGI (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  -ω 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N + shiftCoeff (cauchyProd2 ω ω) 2 N) -
    ω 1 * y_star ^ 2 *
      (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) +
    (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * ω (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
    γ * ω 1 * faaDiBrunoPTail γ ρ N

theorem sonicRecGI_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecGI γ y_star ρ ω N =
      -ω 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N + shiftCoeff (cauchyProd2 ω ω) 2 N) -
        ω 1 * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) +
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
          ((kj.1 : ℝ) + 1) * ω (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
        γ * ω 1 * faaDiBrunoPTail γ ρ N := rfl

/-- Auxiliary lower-order velocity source term $\widetilde{\mathcal{G}}_N^{II}$ (`\label{Lem:N}`
lines 876–880 and Appendix B `\label{eq:GN2tilde}` line 3113, filtering by $l \ne N \land j \ne N$).
-/
def sonicRecGTildeII (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  (4 - 3 * γ - 3 * ω 0) / y_star *
      (-2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N) +
    (4 - 3 * γ) / y_star *
      (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
        ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
    3 / y_star *
      (∑ l ∈ Finset.range (N + 1),
        ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
          ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
    (γ - 1) * (2 - γ) * shiftCoeff ω 1 N -
    (γ - 1) * (y_star *
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), ω kj.1 * ω kj.2) +
      shiftCoeff (cauchyProd2 ω ω) 1 N) +
    4 * π / (4 - 3 * γ) * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            ρ k * ω jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 ρ ω ω) 1 N) -
    2 * (y_star *
        (∑ k ∈ Finset.range (N + 1),
          ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
            ω k * ω jl.1 * ω jl.2) +
      shiftCoeff (cauchyProd3 ω ω ω) 1 N)

theorem sonicRecGTildeII_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecGTildeII γ y_star ρ ω N =
      (4 - 3 * γ - 3 * ω 0) / y_star *
          (-2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N) +
        (4 - 3 * γ) / y_star *
          (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
            ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
        3 / y_star *
          (∑ l ∈ Finset.range (N + 1),
            ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
              ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) -
        (γ - 1) * (2 - γ) * shiftCoeff ω 1 N -
        (γ - 1) * (y_star *
            (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N),
              ω kj.1 * ω kj.2) +
          shiftCoeff (cauchyProd2 ω ω) 1 N) +
        4 * π / (4 - 3 * γ) * (y_star *
            (∑ k ∈ Finset.range (N + 1),
              ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
                ρ k * ω jl.1 * ω jl.2) +
          shiftCoeff (cauchyProd3 ρ ω ω) 1 N) -
        2 * (y_star *
            (∑ k ∈ Finset.range (N + 1),
              ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
                ω k * ω jl.1 * ω jl.2) +
          shiftCoeff (cauchyProd3 ω ω ω) 1 N) := rfl

/-- When $G(y_*, \rho_0, \omega_0) = 0$, the $(l \ne N \land j \ne N)$-filtered triple sum of
Appendix B line 3113 agrees with the $(j \ne N)$-filtered triple sum of line 878. -/
theorem sonicRecGTildeII_triple_eq_of_sonic {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ}
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) :
    (∑ l ∈ Finset.range (N + 1),
      ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
        ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2) =
      ∑ l ∈ Finset.range (N + 1),
        ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ kj.2 ≠ N),
          ω l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ ω kj.2 := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlN : l = N
  · subst hlN
    have hfilt : (Finset.antidiagonal (l - l)).filter (fun kj ↦ l ≠ l ∧ kj.2 ≠ l) = ∅ := by simp
    rw [hfilt, Finset.sum_empty, Nat.sub_self]; symm
    refine Finset.sum_eq_zero fun kj hkj ↦ ?_
    have hsum0 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkj).1
    have h0 : kj = (0, 0) := Prod.ext (by omega) (by omega)
    rw [h0, sonicGCoeff_zero, hG, mul_zero]
  · exact Finset.sum_congr (by ext kj; simp [hlN]) fun _ _ ↦ rfl

/-- Lower-order right-hand side velocity source term $\mathcal{G}_N^{II}$ (`\label{Lem:N}` lines
890–891, Appendix B lines 3106–3107). -/
def sonicRecGII (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  sonicRecGTildeII γ y_star ρ ω N -
    (4 - 3 * γ - 3 * ω 0) / y_star * y_star ^ 2 *
      (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) +
    (4 - 3 * γ - 3 * ω 0) / y_star * γ * faaDiBrunoPTail γ ρ N

theorem sonicRecGII_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecGII γ y_star ρ ω N =
      sonicRecGTildeII γ y_star ρ ω N -
        (4 - 3 * γ - 3 * ω 0) / y_star * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) +
        (4 - 3 * γ - 3 * ω 0) / y_star * γ * faaDiBrunoPTail γ ρ N := rfl

/-- Total velocity recursive source term $\mathcal{G}_N = \mathcal{G}_N^{II} - \mathcal{G}_N^I$
(`\label{E:GNDEF}`). -/
def sonicRecG (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  sonicRecGII γ y_star ρ ω N - sonicRecGI γ y_star ρ ω N

theorem sonicRecG_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecG γ y_star ρ ω N = sonicRecGII γ y_star ρ ω N - sonicRecGI γ y_star ρ ω N := rfl

private lemma cauchyProd3_congr {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ → ℝ} {m : ℕ}
    (ha : ∀ k ≤ m, a₁ k = a₂ k) (hb : ∀ k ≤ m, b₁ k = b₂ k) (hc : ∀ k ≤ m, c₁ k = c₂ k) :
    cauchyProd3 a₁ b₁ c₁ m = cauchyProd3 a₂ b₂ c₂ m := by
  rw [cauchyProd3_def, cauchyProd3_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k hk_le, cauchyProd2_congr (fun j _ ↦ hb j (by omega)) (fun j _ ↦ hc j (by omega))]

private lemma shiftCoeff_congr_of_pos {a₁ a₂ : ℕ → ℝ} {s N : ℕ} (hs : 1 ≤ s)
    (ha : ∀ k < N, a₁ k = a₂ k) : shiftCoeff a₁ s N = shiftCoeff a₂ s N := by
  rw [shiftCoeff_def, shiftCoeff_def]
  split_ifs with hle
  · exact ha (N - s) (by omega)
  · rfl

private lemma sum_antidiag_filter_congr {N : ℕ} {P : ℕ × ℕ → Prop} [DecidablePred P]
    {f₁ f₂ : ℕ × ℕ → ℝ} (h : ∀ kj, kj.1 + kj.2 = N → P kj → f₁ kj = f₂ kj) :
    ∑ kj ∈ (Finset.antidiagonal N).filter P, f₁ kj =
      ∑ kj ∈ (Finset.antidiagonal N).filter P, f₂ kj :=
  Finset.sum_congr rfl fun kj hkj ↦
    h kj (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkj).1) (Finset.mem_filter.mp hkj).2

private lemma sum_triple_filter_congr {N : ℕ} {P : ℕ → ℕ × ℕ → Prop} [∀ k, DecidablePred (P k)]
    {f₁ f₂ : ℕ → ℕ × ℕ → ℝ}
    (h : ∀ k jl, k ≤ N → jl.1 + jl.2 = N - k → P k jl → f₁ k jl = f₂ k jl) :
    (∑ k ∈ Finset.range (N + 1), ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (P k), f₁ k jl) =
      ∑ k ∈ Finset.range (N + 1), ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (P k), f₂ k jl :=
  Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun jl hjl ↦
    h k jl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hjl).1) (Finset.mem_filter.mp hjl).2

private lemma sum_triple_prod_congr {N : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ → ℝ}
    (ha : ∀ k < N, a₁ k = a₂ k) (hb : ∀ k < N, b₁ k = b₂ k) (hc : ∀ k < N, c₁ k = c₂ k) :
    (∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        a₁ k * b₁ jl.1 * c₁ jl.2) =
    ∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        a₂ k * b₂ jl.1 * c₂ jl.2 :=
  sum_triple_filter_congr fun k jl _ _ hp ↦ by
    rw [ha k (by omega), hb jl.1 (by omega), hc jl.2 (by omega)]

private lemma sum_anti_ne0_congr {N : ℕ} {a₁ a₂ b₁ b₂ : ℕ → ℝ}
    (ha : ∀ k < N, a₁ k = a₂ k) (hb : ∀ k < N, b₁ k = b₂ k) :
    (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), a₁ kj.1 * b₁ kj.2) =
    ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), a₂ kj.1 * b₂ kj.2 :=
  sum_antidiag_filter_congr fun kj _ hp ↦ by rw [ha kj.1 (by omega), hb kj.2 (by omega)]

private lemma sum_anti_neN_congr {N : ℕ} {a₁ a₂ b₁ b₂ : ℕ → ℝ}
    (ha : ∀ k < N, a₁ k = a₂ k) (hb : ∀ k < N, b₁ k = b₂ k) :
    (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), a₁ jk.1 * b₁ jk.2) =
    ∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), a₂ jk.1 * b₂ jk.2 :=
  sum_antidiag_filter_congr fun jk _ hp ↦ by rw [ha jk.1 (by omega), hb jk.2 (by omega)]

/-- For $N \ge 2$, `sonicRecF γ y_star ρ ω N` depends only on $(\rho_k, \omega_k)$ for $k < N$. -/
theorem sonicRecF_congr (γ y_star : ℝ) {ρ₁ ρ₂ ω₁ ω₂ : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ k < N, ρ₁ k = ρ₂ k ∧ ω₁ k = ω₂ k) :
    sonicRecF γ y_star ρ₁ ω₁ N = sonicRecF γ y_star ρ₂ ω₂ N := by
  have hρ : ∀ k < N, ρ₁ k = ρ₂ k := fun k hk ↦ (h k hk).1
  have hω : ∀ k < N, ω₁ k = ω₂ k := fun k hk ↦ (h k hk).2
  have hc2_ω : ∀ m < N, cauchyProd2 ω₁ ω₁ m = cauchyProd2 ω₂ ω₂ m := fun m hm ↦
    cauchyProd2_congr (fun k _ ↦ hω k (by omega)) (fun k _ ↦ hω k (by omega))
  have hc2_ρω : ∀ m < N, cauchyProd2 ρ₁ ω₁ m = cauchyProd2 ρ₂ ω₂ m := fun m hm ↦
    cauchyProd2_congr (fun k _ ↦ hρ k (by omega)) (fun k _ ↦ hω k (by omega))
  have hc3_ρρω : ∀ m < N, cauchyProd3 ρ₁ ρ₁ ω₁ m = cauchyProd3 ρ₂ ρ₂ ω₂ m := fun m hm ↦
    cauchyProd3_congr (fun k _ ↦ hρ k (by omega)) (fun k _ ↦ hρ k (by omega))
      (fun k _ ↦ hω k (by omega))
  have hc3_ρωω : ∀ m < N, cauchyProd3 ρ₁ ω₁ ω₁ m = cauchyProd3 ρ₂ ω₂ ω₂ m := fun m hm ↦
    cauchyProd3_congr (fun k _ ↦ hρ k (by omega)) (fun k _ ↦ hω k (by omega))
      (fun k _ ↦ hω k (by omega))
  have hs_ρG : (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        ((kj.1 : ℝ) + 1) * ρ₁ (kj.1 + 1) * sonicGCoeff γ y_star ρ₁ ω₁ kj.2) =
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        ((kj.1 : ℝ) + 1) * ρ₂ (kj.1 + 1) * sonicGCoeff γ y_star ρ₂ ω₂ kj.2 :=
    sum_antidiag_filter_congr fun kj _ hp ↦ by
      rw [hρ (kj.1 + 1) (by omega), sonicGCoeff_congr γ y_star (fun m _ ↦ h m (by omega))]
  rw [sonicRecF_def, sonicRecF_def, sonicRecFI_def, sonicRecFI_def, sonicRecFII_def,
    sonicRecFII_def, hρ 1 (by omega), sum_anti_neN_congr hω hω, hs_ρG, sum_anti_ne0_congr hρ hω,
    sum_triple_prod_congr hρ hρ hω, sum_triple_prod_congr hρ hω hω,
    shiftCoeff_congr_of_pos le_rfl hc2_ω, shiftCoeff_congr_of_pos (by omega) hc2_ω,
    faaDiBrunoPTail_congr γ hN hρ, shiftCoeff_congr_of_pos le_rfl hρ,
    shiftCoeff_congr_of_pos le_rfl hc2_ρω, shiftCoeff_congr_of_pos le_rfl hc3_ρρω,
    shiftCoeff_congr_of_pos le_rfl hc3_ρωω]

/-- For $N \ge 2$, `sonicRecG γ y_star ρ ω N` depends only on $(\rho_k, \omega_k)$ for $k < N$. -/
theorem sonicRecG_congr (γ y_star : ℝ) {ρ₁ ρ₂ ω₁ ω₂ : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ k < N, ρ₁ k = ρ₂ k ∧ ω₁ k = ω₂ k) :
    sonicRecG γ y_star ρ₁ ω₁ N = sonicRecG γ y_star ρ₂ ω₂ N := by
  have hρ : ∀ k < N, ρ₁ k = ρ₂ k := fun k hk ↦ (h k hk).1
  have hω : ∀ k < N, ω₁ k = ω₂ k := fun k hk ↦ (h k hk).2
  have hc2_ω : ∀ m < N, cauchyProd2 ω₁ ω₁ m = cauchyProd2 ω₂ ω₂ m := fun m hm ↦
    cauchyProd2_congr (fun k _ ↦ hω k (by omega)) (fun k _ ↦ hω k (by omega))
  have hc3_ρωω : ∀ m < N, cauchyProd3 ρ₁ ω₁ ω₁ m = cauchyProd3 ρ₂ ω₂ ω₂ m := fun m hm ↦
    cauchyProd3_congr (fun k _ ↦ hρ k (by omega)) (fun k _ ↦ hω k (by omega))
      (fun k _ ↦ hω k (by omega))
  have hc3_ωωω : ∀ m < N, cauchyProd3 ω₁ ω₁ ω₁ m = cauchyProd3 ω₂ ω₂ ω₂ m := fun m hm ↦
    cauchyProd3_congr (fun k _ ↦ hω k (by omega)) (fun k _ ↦ hω k (by omega))
      (fun k _ ↦ hω k (by omega))
  have hs_ωG : (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        ((kj.1 : ℝ) + 1) * ω₁ (kj.1 + 1) * sonicGCoeff γ y_star ρ₁ ω₁ kj.2) =
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        ((kj.1 : ℝ) + 1) * ω₂ (kj.1 + 1) * sonicGCoeff γ y_star ρ₂ ω₂ kj.2 :=
    sum_antidiag_filter_congr fun kj _ hp ↦ by
      rw [hω (kj.1 + 1) (by omega), sonicGCoeff_congr γ y_star (fun m _ ↦ h m (by omega))]
  have hs_iG : (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
        ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ₁ ω₁ kj.2) =
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N),
        ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ₂ ω₂ kj.2 :=
    sum_antidiag_filter_congr fun kj _ hp ↦ by
      rw [sonicGCoeff_congr γ y_star (fun m _ ↦ h m (by omega))]
  have hs_ωiG : (∑ l ∈ Finset.range (N + 1),
        ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
          ω₁ l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ₁ ω₁ kj.2) =
      ∑ l ∈ Finset.range (N + 1),
        ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
          ω₂ l * ((-1 : ℝ) ^ kj.1 / y_star ^ kj.1) * sonicGCoeff γ y_star ρ₂ ω₂ kj.2 :=
    sum_triple_filter_congr fun l kj _ _ hp ↦ by
      rw [hω l (by omega), sonicGCoeff_congr γ y_star (fun m _ ↦ h m (by omega))]
  rw [sonicRecG_def, sonicRecG_def, sonicRecGII_def, sonicRecGII_def, sonicRecGTildeII_def,
    sonicRecGTildeII_def, sonicRecGI_def, sonicRecGI_def, hω 0 (by omega), hω 1 (by omega),
    sum_anti_neN_congr hω hω, hs_ωG, hs_iG, hs_ωiG, sum_anti_ne0_congr hω hω,
    sum_triple_prod_congr hρ hω hω, sum_triple_prod_congr hω hω hω,
    shiftCoeff_congr_of_pos le_rfl hc2_ω, shiftCoeff_congr_of_pos (by omega) hc2_ω,
    shiftCoeff_congr_of_pos le_rfl hω, shiftCoeff_congr_of_pos le_rfl hc3_ρωω,
    shiftCoeff_congr_of_pos le_rfl hc3_ωωω, faaDiBrunoPTail_congr γ hN hρ]

private lemma cauchyProd2_split_ends (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cauchyProd2 a b N = a 0 * b N + a N * b 0 +
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N), a kj.1 * b kj.2 := by
  rw [cauchyProd2_def, ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal N)
    (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N)]
  have hcomp : (Finset.antidiagonal N).filter (fun kj ↦ ¬ (kj.1 ≠ 0 ∧ kj.1 ≠ N)) =
      {(0, N), (N, 0)} := by
    ext ⟨k, j⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hcomp, Finset.sum_pair (by intro h; injection h with h1; omega)]; ring

private lemma filter_antidiagonal_ne_right_eq {N : ℕ} :
    (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) =
      (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ 0 ∧ jk.1 ≠ N) := by
  ext ⟨j, k⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega

private lemma cauchyProd2_split_three_right (a b : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    cauchyProd2 a b N = a N * b 0 + a (N - 1) * b 1 + a 0 * b N +
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
        a kj.1 * b kj.2 := by
  rw [cauchyProd2_def, ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal N)
    (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N)]
  have hcomp : (Finset.antidiagonal N).filter (fun kj ↦ ¬ (kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N)) =
      {(N, 0), (N - 1, 1), (0, N)} := by
    ext ⟨k, j⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hcomp, Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by intro h; injection h with _ h2; omega)]; ring

private lemma cauchyProd2_split_one_right (a b : ℕ → ℝ) (N : ℕ) :
    cauchyProd2 a b N = a 0 * b N +
      ∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ N), a kj.1 * b kj.2 := by
  rw [cauchyProd2_def, ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal N)
    (fun kj ↦ kj.2 ≠ N)]
  have hcomp : (Finset.antidiagonal N).filter (fun kj ↦ ¬ kj.2 ≠ N) = {(0, N)} := by
    ext ⟨k, j⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
      Prod.mk.injEq]; omega
  rw [hcomp, Finset.sum_singleton, add_comm]

private lemma cauchyProd3_split_two_top (a b c : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cauchyProd3 a b c N = a N * b 0 * c 0 + a 0 * b 0 * c N +
      ∑ l ∈ Finset.range (N + 1),
        ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
          a l * b kj.1 * c kj.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  rw [cauchyProd3_def, Finset.sum_range_succ, Nat.sub_self, cauchyProd2_zero,
    Finset.sum_range_succ _ (m + 1),
    show (Finset.antidiagonal (m + 1 - (m + 1))).filter (fun kj ↦ m + 1 ≠ m + 1 ∧ kj.2 ≠ m + 1) =
      ∅ by simp,
    Finset.sum_empty, add_zero, Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m,
    Nat.sub_zero, cauchyProd2_split_one_right b c (m + 1)]
  have h0_filt : (Finset.antidiagonal (m + 1)).filter (fun kj ↦ 0 ≠ m + 1 ∧ kj.2 ≠ m + 1) =
      (Finset.antidiagonal (m + 1)).filter (fun kj ↦ kj.2 ≠ m + 1) := by ext ⟨k, j⟩; simp
  rw [h0_filt, mul_add, Finset.mul_sum]
  have hmid : ∑ x ∈ Finset.range m, a (x + 1) * cauchyProd2 b c (m + 1 - (x + 1)) =
      ∑ x ∈ Finset.range m,
        ∑ kj ∈ (Finset.antidiagonal (m + 1 - (x + 1))).filter
          (fun kj ↦ x + 1 ≠ m + 1 ∧ kj.2 ≠ m + 1), a (x + 1) * b kj.1 * c kj.2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_lt := Finset.mem_range.mp hx
    rw [cauchyProd2_def, Finset.mul_sum, Finset.filter_true_of_mem fun ⟨k, j⟩ hkj ↦ by
      have := Finset.mem_antidiagonal.mp hkj; omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmid, show (∑ x ∈ (Finset.antidiagonal (m + 1)).filter (fun kj ↦ kj.2 ≠ m + 1),
      a 0 * (b x.1 * c x.2)) =
    ∑ x ∈ (Finset.antidiagonal (m + 1)).filter (fun kj ↦ kj.2 ≠ m + 1),
      a 0 * b x.1 * c x.2 from Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma cauchyProd3_split_top (a b c : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cauchyProd3 a b c N = a N * b 0 * c 0 + a 0 * b N * c 0 + a 0 * b 0 * c N +
      ∑ k ∈ Finset.range (N + 1),
        ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
          a k * b jl.1 * c jl.2 := by
  rw [cauchyProd3_split_two_top a b c hN]
  have hsplit : ∀ k ∈ Finset.range (N + 1),
      (∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.2 ≠ N),
        a k * b jl.1 * c jl.2) =
      (if k = 0 then a 0 * b N * c 0 else 0) +
        ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
          a k * b jl.1 * c jl.2 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, Nat.sub_zero]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.antidiagonal N).filter (fun jl ↦ 0 ≠ N ∧ jl.2 ≠ N)) (fun jl ↦ jl.1 ≠ N)]
      have h1 : ((Finset.antidiagonal N).filter (fun jl ↦ 0 ≠ N ∧ jl.2 ≠ N)).filter
          (fun jl ↦ jl.1 ≠ N) =
        (Finset.antidiagonal N).filter (fun jl ↦ 0 ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N) := by
        ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; tauto
      have h2 : ((Finset.antidiagonal N).filter (fun jl ↦ 0 ≠ N ∧ jl.2 ≠ N)).filter
          (fun jl ↦ ¬ jl.1 ≠ N) = {(N, 0)} := by
        ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
          Prod.mk.injEq]; omega
      rw [h1, h2, Finset.sum_singleton, add_comm]
    · simp only [hk0, ↓reduceIte, zero_add]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (Nat.succ_pos N), ↓reduceIte]; ring

private lemma sonicGCoeff_of_two_le_sonic {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hρ0 : 0 < ρ 0) (hG : epG γ y_star (ρ 0) (ω 0) = 0) :
    sonicGCoeff γ y_star ρ ω N =
      (γ - 1) * (y_star ^ 2 * (ω 0) ^ 2 / ρ 0) * ρ N - 2 * y_star ^ 2 * ω 0 * ω N -
        y_star ^ 2 * (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N),
          ω jk.1 * ω jk.2) -
        2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N -
        shiftCoeff (cauchyProd2 ω ω) 2 N + γ * faaDiBrunoPTail γ ρ N := by
  rw [sonicGCoeff_def, faaDiBrunoP_eq_top_add_tail γ hN hρ0,
    cauchyProd2_split_ends ω ω (by omega), ← filter_antidiagonal_ne_right_eq,
    show γ * ((γ - 1) * (ρ 0) ^ (γ - 2) * ρ N + faaDiBrunoPTail γ ρ N) =
      (γ - 1) * (γ * (ρ 0) ^ (γ - 2)) * ρ N + γ * faaDiBrunoPTail γ ρ N by ring,
    gamma_mul_rpow_sub_two_of_sonic hρ0 hG]; ring

/-- Exact first-component residual identity for $N \ge 2$: under the sonic constraints,
$\mathrm{epCoeffLHS1}_N - \mathrm{epCoeffRHS1}_N = (\mathcal{A}_N (\rho_N, \omega_N)^T)_0 -
\mathcal{F}_N$. -/
theorem epCoeffLHS1_sub_epCoeffRHS1_of_two_le {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hγ : 4 - 3 * γ ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffLHS1 γ y_star ρ ω N - epCoeffRHS1 γ y_star ρ ω N =
      (sonicMatrixA γ y_star (ρ 0) (ω 0) (ρ 1) (ω 1) N *ᵥ ![ρ N, ω N]) 0 -
        sonicRecF γ y_star ρ ω N := by
  have h1N : 1 ≤ N := by omega
  have hLHS : epCoeffLHS1 γ y_star ρ ω N =
      ((N : ℝ) * (y_star * sonicDetCN γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1)) +
          (γ - 1) * (y_star ^ 2 * (ω 0) ^ 2 / ρ 0) * ρ 1) * ρ N -
        2 * y_star ^ 2 * ρ 1 * ω 0 * ω N + sonicRecFI γ y_star ρ ω N := by
    rw [epCoeffLHS1_def,
      cauchyProd2_split_three_right (fun k ↦ ((k : ℝ) + 1) * ρ (k + 1))
        (sonicGCoeff γ y_star ρ ω) hN,
      sonicGCoeff_zero, hG, mul_zero, zero_add, Nat.sub_add_cancel h1N, Nat.cast_sub h1N,
      Nat.cast_one, sub_add_cancel, Nat.cast_zero, zero_add, one_mul,
      sonicGCoeff_one_eq_sonicDetCN hρ0 hG, sonicGCoeff_of_two_le_sonic hN hρ0 hG, sonicRecFI_def]
    ring
  have hRHS : epCoeffRHS1 γ y_star ρ ω N =
      -(2 * (ω 0) ^ 2 + (γ - 1) * ω 0 + (γ - 1) * (2 - γ)) * y_star * ρ N +
        y_star * ρ 0 * (2 * ω 0 - (γ - 1) * (2 - γ) / ω 0) * ω N +
        sonicRecFII γ y_star ρ ω N := by
    rw [epCoeffRHS1_def, cauchyProd2_split_ends ρ ω h1N,
      cauchyProd3_split_top ρ ρ ω h1N, cauchyProd3_split_top ρ ω ω h1N, sonicRecFII_def]
    set S_ρρω := ∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        ρ k * ρ jl.1 * ω jl.2
    rw [show 4 * π / (4 - 3 * γ) *
          (y_star * (ρ N * ρ 0 * ω 0 + ρ 0 * ρ N * ω 0 + ρ 0 * ρ 0 * ω N + S_ρρω) +
            shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) =
        (4 * π / (4 - 3 * γ) * ρ 0) * y_star * (2 * ω 0 * ρ N + ρ 0 * ω N) +
          4 * π / (4 - 3 * γ) * (y_star * S_ρρω + shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) by ring,
      four_pi_div_mul_rho0_of_epH hγ hω0 hH]
    field_simp [hω0]; ring
  rw [hLHS, hRHS, sonicRecF_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sonicMatrixA_zero_zero, sonicMatrixA_zero_one, sonicDetCN_def]
  field_simp [hρ0.ne', hω0]; ring

/-- Exact second-component residual identity for $N \ge 2$: under the sonic constraints,
$\mathrm{epCoeffLHS2}_N - \mathrm{epCoeffRHS2}_N = (\mathcal{A}_N (\rho_N, \omega_N)^T)_1 -
\mathcal{G}_N$. -/
theorem epCoeffLHS2_sub_epCoeffRHS2_of_two_le {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffLHS2 γ y_star ρ ω N - epCoeffRHS2 γ y_star ρ ω N =
      (sonicMatrixA γ y_star (ρ 0) (ω 0) (ρ 1) (ω 1) N *ᵥ ![ρ N, ω N]) 1 -
        sonicRecG γ y_star ρ ω N := by
  have h1N : 1 ≤ N := by omega
  have hLHS : epCoeffLHS2 γ y_star ρ ω N =
      (γ - 1) * (y_star ^ 2 * (ω 0) ^ 2 / ρ 0) * ω 1 * ρ N +
        ((N : ℝ) * (y_star * sonicDetCN γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1)) -
          2 * y_star ^ 2 * ω 1 * ω 0) * ω N + sonicRecGI γ y_star ρ ω N := by
    rw [epCoeffLHS2_def,
      cauchyProd2_split_three_right (fun k ↦ ((k : ℝ) + 1) * ω (k + 1))
        (sonicGCoeff γ y_star ρ ω) hN,
      sonicGCoeff_zero, hG, mul_zero, zero_add, Nat.sub_add_cancel h1N, Nat.cast_sub h1N,
      Nat.cast_one, sub_add_cancel, Nat.cast_zero, zero_add, one_mul,
      sonicGCoeff_one_eq_sonicDetCN hρ0 hG, sonicGCoeff_of_two_le_sonic hN hρ0 hG, sonicRecGI_def]
    ring
  have hRHS : epCoeffRHS2 γ y_star ρ ω N =
      ((4 - 3 * γ - 3 * ω 0) / y_star * ((γ - 1) * (y_star ^ 2 * (ω 0) ^ 2 / ρ 0)) +
          y_star * (ω 0 / ρ 0) * (2 * (ω 0) ^ 2 + (γ - 1) * ω 0 + (γ - 1) * (2 - γ))) * ρ N +
        (-(4 - 3 * γ - 3 * ω 0) / y_star * (2 * y_star ^ 2 * ω 0) +
          (γ - 1) * (2 - γ) * y_star - 2 * y_star * (ω 0) ^ 2) * ω N +
        sonicRecGII γ y_star ρ ω N := by
    rw [epCoeffRHS2_def,
      cauchyProd2_split_one_right (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k)
        (sonicGCoeff γ y_star ρ ω) N,
      cauchyProd3_split_two_top ω (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k)
        (sonicGCoeff γ y_star ρ ω) h1N,
      sonicGCoeff_zero, hG, mul_zero, zero_add,
      cauchyProd2_split_ends ω ω h1N,
      cauchyProd3_split_top ρ ω ω h1N, cauchyProd3_split_top ω ω ω h1N,
      sonicGCoeff_of_two_le_sonic hN hρ0 hG, sonicRecGII_def, sonicRecGTildeII_def]
    simp only [pow_zero, div_one, one_mul, mul_one]
    set S_ρωω := ∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        ρ k * ω jl.1 * ω jl.2
    have h4pi_top : 4 * π / (4 - 3 * γ) *
        (y_star * (ρ N * ω 0 * ω 0 + ρ 0 * ω N * ω 0 + ρ 0 * ω 0 * ω N + S_ρωω) +
          shiftCoeff (cauchyProd3 ρ ω ω) 1 N) =
      (4 * π / (4 - 3 * γ) * ρ 0) * y_star * ((ω 0) ^ 2 / ρ 0 * ρ N + 2 * ω 0 * ω N) +
        4 * π / (4 - 3 * γ) * (y_star * S_ρωω + shiftCoeff (cauchyProd3 ρ ω ω) 1 N) := by
      field_simp [hρ0.ne']; ring
    rw [h4pi_top, four_pi_div_mul_rho0_of_epH hγ hω0 hH]
    field_simp [hy, hρ0.ne', hω0]; ring
  rw [hLHS, hRHS, sonicRecG_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sonicMatrixA_one_zero, sonicMatrixA_one_one, sonicDetCN_def]
  field_simp [hy, hρ0.ne', hω0]; ring

/-- **Higher-order recursive system** (`\label{Lem:N}`, `\label{E:RECURSIVE}`): for $N \ge 2$ at a
sonic pair $(y_*, \rho_0, \omega_0)$ with $4 - 3\gamma \ne 0$, $y_* \ne 0$, $\rho_0 > 0$, and
$\omega_0 \ne 0$, the $N$-th formal power-series equations `epCoeffEq1` and `epCoeffEq2` hold if
and only if $\mathcal{A}_N (\rho_N, \omega_N)^T = (\mathcal{F}_N, \mathcal{G}_N)^T$. -/
theorem epCoeffEq_iff_sonicMatrixA_mulVec {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    (epCoeffEq1 γ y_star ρ ω N ∧ epCoeffEq2 γ y_star ρ ω N) ↔
      sonicMatrixA γ y_star (ρ 0) (ω 0) (ρ 1) (ω 1) N *ᵥ ![ρ N, ω N] =
        ![sonicRecF γ y_star ρ ω N, sonicRecG γ y_star ρ ω N] := by
  rw [epCoeffEq1_iff, epCoeffEq2_iff, ← sub_eq_zero,
    ← sub_eq_zero (a := epCoeffLHS2 γ y_star ρ ω N),
    epCoeffLHS1_sub_epCoeffRHS1_of_two_le hN hγ hρ0 hω0 hG hH,
    epCoeffLHS2_sub_epCoeffRHS2_of_two_le hN hγ hy hρ0 hω0 hG hH, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩; ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  · exact fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩

end HigherOrderRecursion

/-! ### 2. LPH Formal Series Sequence, Uniqueness, and Continuity (`\label{def:LPH}`) -/

section LPHSequence

/-- Primitive-recursive finite-stage table of LPH Taylor coefficient pairs up to order $M$. -/
def lphCoeffStage (γ y_star : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ ↦ (sonicRho0 γ y_star, sonicOmega0 γ y_star)
  | 1 => fun k ↦
    if k = 0 then (sonicRho0 γ y_star, sonicOmega0 γ y_star)
    else (lphRho1 γ y_star, lphOmega1 γ y_star)
  | n + 2 =>
    let prev := lphCoeffStage γ y_star (n + 1)
    let v :=
      (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
        (lphRho1 γ y_star) (lphOmega1 γ y_star) (n + 2))⁻¹ *ᵥ
        ![sonicRecF γ y_star (fun m ↦ (prev m).1) (fun m ↦ (prev m).2) (n + 2),
          sonicRecG γ y_star (fun m ↦ (prev m).1) (fun m ↦ (prev m).2) (n + 2)]
    fun k ↦ if k < n + 2 then prev k else (v 0, v 1)

theorem lphCoeffStage_def (γ y_star : ℝ) (M : ℕ) :
    lphCoeffStage γ y_star M =
      match M with
      | 0 => fun _ ↦ (sonicRho0 γ y_star, sonicOmega0 γ y_star)
      | 1 => fun k ↦
        if k = 0 then (sonicRho0 γ y_star, sonicOmega0 γ y_star)
        else (lphRho1 γ y_star, lphOmega1 γ y_star)
      | n + 2 =>
        let prev := lphCoeffStage γ y_star (n + 1)
        let v :=
          (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
            (lphRho1 γ y_star) (lphOmega1 γ y_star) (n + 2))⁻¹ *ᵥ
            ![sonicRecF γ y_star (fun m ↦ (prev m).1) (fun m ↦ (prev m).2) (n + 2),
              sonicRecG γ y_star (fun m ↦ (prev m).1) (fun m ↦ (prev m).2) (n + 2)]
        fun k ↦ if k < n + 2 then prev k else (v 0, v 1) := by
  cases M with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Recursive construction of the Larson-Penston-Hunter (LPH) Taylor coefficient pairs
$(\rho_N, \omega_N)$ (`\label{def:LPH}`, `\label{E:RHONOMNDEF}`). -/
def lphCoeffPair (γ y_star : ℝ) (N : ℕ) : ℝ × ℝ := lphCoeffStage γ y_star N N

theorem lphCoeffPair_def (γ y_star : ℝ) (N : ℕ) :
    lphCoeffPair γ y_star N = lphCoeffStage γ y_star N N := rfl

/-- The $N$-th LPH density Taylor coefficient $\rho_N(\gamma, y_*)$. -/
def lphRhoCoeff (γ y_star : ℝ) (N : ℕ) : ℝ := (lphCoeffPair γ y_star N).1

theorem lphRhoCoeff_def (γ y_star : ℝ) (N : ℕ) :
    lphRhoCoeff γ y_star N = (lphCoeffPair γ y_star N).1 := rfl

/-- The $N$-th LPH relative-velocity Taylor coefficient $\omega_N(\gamma, y_*)$. -/
def lphOmegaCoeff (γ y_star : ℝ) (N : ℕ) : ℝ := (lphCoeffPair γ y_star N).2

theorem lphOmegaCoeff_def (γ y_star : ℝ) (N : ℕ) :
    lphOmegaCoeff γ y_star N = (lphCoeffPair γ y_star N).2 := rfl

@[simp, grind =]
theorem lphCoeffPair_zero (γ y_star : ℝ) :
    lphCoeffPair γ y_star 0 = (sonicRho0 γ y_star, sonicOmega0 γ y_star) := rfl

@[simp, grind =]
theorem lphRhoCoeff_zero (γ y_star : ℝ) :
    lphRhoCoeff γ y_star 0 = sonicRho0 γ y_star := rfl

@[simp, grind =]
theorem lphOmegaCoeff_zero (γ y_star : ℝ) :
    lphOmegaCoeff γ y_star 0 = sonicOmega0 γ y_star := rfl

@[simp, grind =]
theorem lphCoeffPair_one (γ y_star : ℝ) :
    lphCoeffPair γ y_star 1 = (lphRho1 γ y_star, lphOmega1 γ y_star) := rfl

@[simp, grind =]
theorem lphRhoCoeff_one (γ y_star : ℝ) :
    lphRhoCoeff γ y_star 1 = lphRho1 γ y_star := rfl

@[simp, grind =]
theorem lphOmegaCoeff_one (γ y_star : ℝ) :
    lphOmegaCoeff γ y_star 1 = lphOmega1 γ y_star := rfl

private lemma lphCoeffStage_eq_pair (γ y_star : ℝ) :
    ∀ {M k : ℕ}, k ≤ M → lphCoeffStage γ y_star M k = lphCoeffPair γ y_star k
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    rfl
  | 1, k, hk => by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
  | n + 2, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · simp only [lphCoeffStage, hlt, ↓reduceIte]
      exact lphCoeffStage_eq_pair γ y_star (Nat.lt_succ_iff.mp hlt)
    · rfl

/-- Vector recursion formula for `(lphRhoCoeff, lphOmegaCoeff)` at order $N \ge 2$
(`\label{E:RHONOMNDEF}`). -/
theorem vec_lphCoeff_of_two_le (γ y_star : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ![lphRhoCoeff γ y_star N, lphOmegaCoeff γ y_star N] =
      (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
        (lphRho1 γ y_star) (lphOmega1 γ y_star) N)⁻¹ *ᵥ
        ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N,
          sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N] := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hprev : ∀ k < m + 2,
      (lphCoeffStage γ y_star (m + 1) k).1 = lphRhoCoeff γ y_star k ∧
      (lphCoeffStage γ y_star (m + 1) k).2 = lphOmegaCoeff γ y_star k := fun k hk ↦ by
    rw [lphCoeffStage_eq_pair γ y_star (Nat.lt_succ_iff.mp hk)]
    exact ⟨rfl, rfl⟩
  have hF := sonicRecF_congr γ y_star hN hprev
  have hG := sonicRecG_congr γ y_star hN hprev
  have hpair : lphCoeffPair γ y_star (m + 2) =
      (((sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) (m + 2))⁻¹ *ᵥ
          ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) (m + 2),
            sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) (m + 2)]) 0,
       ((sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) (m + 2))⁻¹ *ᵥ
          ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) (m + 2),
            sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) (m + 2)]) 1) := by
    simp only [lphCoeffPair_def, lphCoeffStage, lt_irrefl, ↓reduceIte, hF, hG]
  ext i; fin_cases i <;> simp [lphRhoCoeff_def, lphOmegaCoeff_def, hpair]

/-- Recursion formula for `lphCoeffPair` at order $N \ge 2$. -/
theorem lphCoeffPair_of_two_le (γ y_star : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    lphCoeffPair γ y_star N =
      (((sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) N)⁻¹ *ᵥ
          ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N,
            sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N]) 0,
       ((sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) N)⁻¹ *ᵥ
          ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N,
            sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N]) 1) := by
  have hv := vec_lphCoeff_of_two_le γ y_star hN
  exact Prod.ext (by simpa [lphRhoCoeff_def] using congrFun hv 0)
    (by simpa [lphOmegaCoeff_def] using congrFun hv 1)

/-- Linear system satisfied by `(lphRhoCoeff, lphOmegaCoeff)` for $N \ge 2$,
$\gamma \in (1, \frac{4}{3})$, and $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicMatrixA_mulVec_lphCoeff {γ y_star : ℝ} {N : ℕ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hN : 2 ≤ N) :
    sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
        (lphRho1 γ y_star) (lphOmega1 γ y_star) N *ᵥ
        ![lphRhoCoeff γ y_star N, lphOmegaCoeff γ y_star N] =
      ![sonicRecF γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N,
        sonicRecG γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N] :=
  (sonicMatrixA_mulVec_eq_iff hγ1 hγ2 hy hN).mpr (vec_lphCoeff_of_two_le γ y_star hN)

/-- Predicate characterizing a Larson-Penston-Hunter (LPH) formal power-series sequence
$(\rho_N, \omega_N)_{N \in \mathbb{N}}$ around $y_*$ (`\label{def:LPH}`(i)–(iii)). -/
def IsLPHSeq (γ y_star : ℝ) (ρ ω : ℕ → ℝ) : Prop :=
  (0 < ρ 0 ∧ epG γ y_star (ρ 0) (ω 0) = 0 ∧ epH γ (ρ 0) (ω 0) = 0) ∧
    (ρ 1 = ρ 0 * sonicBranchR1 γ (ω 0) / y_star ∧ ω 1 = sonicBranchW1 γ (ω 0) / y_star) ∧
    (∀ N : ℕ, 2 ≤ N →
      ![ρ N, ω N] =
        (sonicMatrixA γ y_star (ρ 0) (ω 0) (ρ 1) (ω 1) N)⁻¹ *ᵥ
          ![sonicRecF γ y_star ρ ω N, sonicRecG γ y_star ρ ω N])

@[simp, grind =]
theorem isLPHSeq_iff {γ y_star : ℝ} {ρ ω : ℕ → ℝ} :
    IsLPHSeq γ y_star ρ ω ↔
      (0 < ρ 0 ∧ epG γ y_star (ρ 0) (ω 0) = 0 ∧ epH γ (ρ 0) (ω 0) = 0) ∧
        (ρ 1 = ρ 0 * sonicBranchR1 γ (ω 0) / y_star ∧ ω 1 = sonicBranchW1 γ (ω 0) / y_star) ∧
        (∀ N : ℕ, 2 ≤ N →
          ![ρ N, ω N] =
            (sonicMatrixA γ y_star (ρ 0) (ω 0) (ρ 1) (ω 1) N)⁻¹ *ᵥ
              ![sonicRecF γ y_star ρ ω N, sonicRecG γ y_star ρ ω N]) := Iff.rfl

/-- Uniqueness and exact characterization of LPH formal sequences (`\label{def:LPH}`): for
$\gamma \in (1, \frac{4}{3})$ and $y_* \in [y_f(\gamma), y_F(\gamma)]$, `IsLPHSeq γ y_star ρ ω`
holds if and only if $\rho = \mathrm{lphRhoCoeff}(\gamma, y_*)$ and
$\omega = \mathrm{lphOmegaCoeff}(\gamma, y_*)$. -/
theorem isLPHSeq_iff_eq_lphCoeff {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsLPHSeq γ y_star ρ ω ↔ ρ = lphRhoCoeff γ y_star ∧ ω = lphOmegaCoeff γ y_star := by
  constructor
  · rintro ⟨⟨hρ0, hG, hH⟩, ⟨hρ1, hω1⟩, hrec⟩
    have hω0_pos : 0 < ω 0 := by
      rw [epH_def] at hH
      have hquad_pos : 0 < 2 * (ω 0) ^ 2 + (γ - 1) * ω 0 + (γ - 1) * (2 - γ) := by
        have hsq : 0 ≤ 2 * (ω 0 + (γ - 1) / 4) ^ 2 := by positivity
        have hrem : 0 < (γ - 1) * (17 - 9 * γ) / 8 :=
          div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
        linarith [show 2 * (ω 0) ^ 2 + (γ - 1) * ω 0 + (γ - 1) * (2 - γ) =
          2 * (ω 0 + (γ - 1) / 4) ^ 2 + (γ - 1) * (17 - 9 * γ) / 8 by ring]
      exact pos_of_mul_pos_right (by linarith : 0 < (4 * π / (4 - 3 * γ) * ρ 0) * ω 0)
        (mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)) hρ0).le
    have hpair0 : (ρ 0, ω 0) = (sonicRho0 γ y_star, sonicOmega0 γ y_star) :=
      (existsUnique_sonicPair hγ1 hγ2 hy).unique
        (y₁ := (ρ 0, ω 0)) (y₂ := (sonicRho0 γ y_star, sonicOmega0 γ y_star))
        ⟨hρ0, hω0_pos, hG, hH⟩
        ⟨sonicRho0_pos hγ1 hγ2 hy, sonicOmega0_pos hγ1 hγ2 hy,
          epG_sonicPair hγ1 hγ2 hy, epH_sonicPair hγ1 hγ2 hy⟩
    have hρ0_eq : ρ 0 = sonicRho0 γ y_star := congrArg Prod.fst hpair0
    have hω0_eq : ω 0 = sonicOmega0 γ y_star := congrArg Prod.snd hpair0
    have hρ1_eq : ρ 1 = lphRho1 γ y_star := by rw [hρ1, hρ0_eq, hω0_eq, lphRho1_def, lphR1_def]
    have hω1_eq : ω 1 = lphOmega1 γ y_star := by rw [hω1, hω0_eq, lphOmega1_def, lphW1_def]
    have hall : ∀ N : ℕ, ρ N = lphRhoCoeff γ y_star N ∧ ω N = lphOmegaCoeff γ y_star N := by
      intro N; refine Nat.strong_induction_on N fun n ih ↦ ?_
      rcases n with _ | _ | m
      · exact ⟨hρ0_eq, hω0_eq⟩
      · exact ⟨hρ1_eq, hω1_eq⟩
      · have hm2 : 2 ≤ m + 2 := by omega
        have hv := hrec (m + 2) hm2
        rw [hρ0_eq, hω0_eq, hρ1_eq, hω1_eq,
          sonicRecF_congr γ y_star hm2 ih, sonicRecG_congr γ y_star hm2 ih,
          ← vec_lphCoeff_of_two_le γ y_star hm2] at hv
        exact ⟨by simpa using congrFun hv 0, by simpa using congrFun hv 1⟩
    exact ⟨funext fun N ↦ (hall N).1, funext fun N ↦ (hall N).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨sonicRho0_pos hγ1 hγ2 hy, epG_sonicPair hγ1 hγ2 hy, epH_sonicPair hγ1 hγ2 hy⟩,
      ⟨by rw [lphRhoCoeff_zero, lphOmegaCoeff_zero, lphRhoCoeff_one, lphRho1_def, lphR1_def],
       by rw [lphOmegaCoeff_zero, lphOmegaCoeff_one, lphOmega1_def, lphW1_def]⟩,
      fun N hN ↦ vec_lphCoeff_of_two_le γ y_star hN⟩

/-- The LPH formal sequence `(lphRhoCoeff γ y_star, lphOmegaCoeff γ y_star)` satisfies both formal
power-series equations `epCoeffEq1` and `epCoeffEq2` at every order $N \in \mathbb{N}$. -/
theorem epCoeffEq_lphCoeff {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (N : ℕ) :
    epCoeffEq1 γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N ∧
    epCoeffEq2 γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) N := by
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have hρ0 : 0 < lphRhoCoeff γ y_star 0 := sonicRho0_pos hγ1 hγ2 hy
  have hω0 : lphOmegaCoeff γ y_star 0 ≠ 0 := (sonicOmega0_pos hγ1 hγ2 hy).ne'
  have hG : epG γ y_star (lphRhoCoeff γ y_star 0) (lphOmegaCoeff γ y_star 0) = 0 :=
    epG_sonicPair hγ1 hγ2 hy
  have hH : epH γ (lphRhoCoeff γ y_star 0) (lphOmegaCoeff γ y_star 0) = 0 :=
    epH_sonicPair hγ1 hγ2 hy
  have hγ43 : 4 - 3 * γ ≠ 0 := by linarith
  rcases N with _ | _ | m
  · exact ⟨epCoeffEq1_zero_of_sonic hG hH, epCoeffEq2_zero_of_sonic hG hH⟩
  · rw [epCoeffEq1_one_iff hγ43 hρ0 hω0 hG hH, epCoeffEq2_one_iff hγ43 hy_pos.ne' hρ0 hω0 hG hH]
    simp only [lphRhoCoeff_zero, lphOmegaCoeff_zero, lphRhoCoeff_one, lphOmegaCoeff_one]
    have hR : y_star * lphRho1 γ y_star / sonicRho0 γ y_star = lphR1 γ y_star := by
      rw [lphRho1_def]; field_simp [hy_pos.ne', (sonicRho0_pos hγ1 hγ2 hy).ne']
    have hW : y_star * lphOmega1 γ y_star = lphW1 γ y_star := by
      rw [lphOmega1_def, mul_div_cancel₀ _ hy_pos.ne']
    rw [hR, hW]
    obtain ⟨hRho, hOm, _⟩ := (sonicFirstOrder_lph_iff hγ1 hγ2 hy).mpr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨hRho, hOm⟩
  · have hm2 : 2 ≤ m + 2 := by omega
    rw [epCoeffEq_iff_sonicMatrixA_mulVec hm2 hγ43 hy_pos.ne' hρ0 hω0 hG hH]
    exact sonicMatrixA_mulVec_lphCoeff hγ1 hγ2 hy hm2

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {K : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) : ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) K)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {K : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) : ContinuousOn (fun y ↦ ∏ i ∈ s, f i y) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_cauchyProd2 {K : Set ℝ} {a b : ℝ → ℕ → ℝ}
    (ha : ∀ k, ContinuousOn (fun y ↦ a y k) K) (hb : ∀ k, ContinuousOn (fun y ↦ b y k) K)
    (m : ℕ) : ContinuousOn (fun y ↦ cauchyProd2 (a y) (b y) m) K := by
  simp only [cauchyProd2_def]
  exact continuousOn_sum_aux _ fun kj _ ↦ (ha kj.1).mul (hb kj.2)

private lemma continuousOn_cauchyProd3 {K : Set ℝ} {a b c : ℝ → ℕ → ℝ}
    (ha : ∀ k, ContinuousOn (fun y ↦ a y k) K) (hb : ∀ k, ContinuousOn (fun y ↦ b y k) K)
    (hc : ∀ k, ContinuousOn (fun y ↦ c y k) K) (m : ℕ) :
    ContinuousOn (fun y ↦ cauchyProd3 (a y) (b y) (c y) m) K := by
  simp only [cauchyProd3_def]
  exact continuousOn_sum_aux _ fun k _ ↦ (ha k).mul (continuousOn_cauchyProd2 hb hc (m - k))

private lemma continuousOn_shiftCoeff {K : Set ℝ} {a : ℝ → ℕ → ℝ}
    (ha : ∀ k, ContinuousOn (fun y ↦ a y k) K) (s m : ℕ) :
    ContinuousOn (fun y ↦ shiftCoeff (a y) s m) K := by
  by_cases hle : s ≤ m
  · simpa [shiftCoeff_def, hle] using ha (m - s)
  · simpa [shiftCoeff_def, hle] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) K)

private lemma continuousOn_faaDiBrunoP (γ : ℝ) {K : Set ℝ} {ρ : ℝ → ℕ → ℝ}
    (hρ : ∀ k, ContinuousOn (fun y ↦ ρ y k) K) (hρ0 : ∀ y ∈ K, 0 < ρ y 0) (m : ℕ) :
    ContinuousOn (fun y ↦ faaDiBrunoP γ (ρ y) m) K := by
  have hrpow : ContinuousOn (fun y ↦ (ρ y 0) ^ (γ - 1)) K :=
    (hρ 0).rpow_const fun y hy ↦ Or.inl (hρ0 y hy).ne'
  by_cases hm : m = 0
  · subst hm; simpa [faaDiBrunoP_def] using hrpow
  · simp only [faaDiBrunoP_def, hm, ↓reduceIte]
    refine hrpow.mul (continuousOn_sum_aux _ fun k _ ↦ ?_)
    exact (continuousOn_const.div ((hρ 0).pow k)
      (fun y hy ↦ pow_ne_zero k (hρ0 y hy).ne')).mul (continuousOn_sum_aux _ fun lam _ ↦
        continuousOn_const.mul (continuousOn_prod_aux _ fun j _ ↦ (hρ ((j : ℕ) + 1)).pow (lam j)))

private lemma continuousOn_faaDiBrunoPTail (γ : ℝ) {K : Set ℝ} {ρ : ℝ → ℕ → ℝ}
    (hρ : ∀ k, ContinuousOn (fun y ↦ ρ y k) K) (hρ0 : ∀ y ∈ K, 0 < ρ y 0) (m : ℕ) :
    ContinuousOn (fun y ↦ faaDiBrunoPTail γ (ρ y) m) K := by
  have hrpow : ContinuousOn (fun y ↦ (ρ y 0) ^ (γ - 1)) K :=
    (hρ 0).rpow_const fun y hy ↦ Or.inl (hρ0 y hy).ne'
  simp only [faaDiBrunoPTail_def]
  refine hrpow.mul (continuousOn_sum_aux _ fun k _ ↦ ?_)
  exact (continuousOn_const.div ((hρ 0).pow k)
    (fun y hy ↦ pow_ne_zero k (hρ0 y hy).ne')).mul (continuousOn_sum_aux _ fun lam _ ↦
      continuousOn_const.mul (continuousOn_prod_aux _ fun j _ ↦ (hρ ((j : ℕ) + 1)).pow (lam j)))

private lemma continuousOn_sonicGCoeff (γ : ℝ) {K : Set ℝ} {ρ ω : ℝ → ℕ → ℝ}
    (hρ : ∀ k, ContinuousOn (fun y ↦ ρ y k) K) (hω : ∀ k, ContinuousOn (fun y ↦ ω y k) K)
    (hρ0 : ∀ y ∈ K, 0 < ρ y 0) (m : ℕ) :
    ContinuousOn (fun y ↦ sonicGCoeff γ y (ρ y) (ω y) m) K := by
  have hc2 := continuousOn_cauchyProd2 hω hω m
  have hs1 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 1 m
  have hs2 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 2 m
  have hfp := continuousOn_faaDiBrunoP γ hρ hρ0 m
  simp only [sonicGCoeff_def]; fun_prop

private lemma continuousOn_anti_prod {K : Set ℝ} {a b : ℝ → ℕ → ℝ} (P : ℕ × ℕ → Prop)
    [DecidablePred P] (ha : ∀ k, ContinuousOn (fun y ↦ a y k) K)
    (hb : ∀ k, ContinuousOn (fun y ↦ b y k) K) (N : ℕ) :
    ContinuousOn (fun y ↦ ∑ kj ∈ (Finset.antidiagonal N).filter P, a y kj.1 * b y kj.2) K :=
  continuousOn_sum_aux _ fun kj _ ↦ (ha kj.1).mul (hb kj.2)

private lemma continuousOn_triple_prod {K : Set ℝ} {a b c : ℝ → ℕ → ℝ}
    (ha : ∀ k, ContinuousOn (fun y ↦ a y k) K) (hb : ∀ k, ContinuousOn (fun y ↦ b y k) K)
    (hc : ∀ k, ContinuousOn (fun y ↦ c y k) K) (N : ℕ) :
    ContinuousOn (fun y ↦ ∑ k ∈ Finset.range (N + 1),
      ∑ jl ∈ (Finset.antidiagonal (N - k)).filter (fun jl ↦ k ≠ N ∧ jl.1 ≠ N ∧ jl.2 ≠ N),
        a y k * b y jl.1 * c y jl.2) K :=
  continuousOn_sum_aux _ fun k _ ↦ continuousOn_sum_aux _ fun jl _ ↦
    ((ha k).mul (hb jl.1)).mul (hc jl.2)

private lemma continuousOn_sonicRecF_of_all (γ : ℝ) {K : Set ℝ} {ρ ω : ℝ → ℕ → ℝ}
    (hρ : ∀ k, ContinuousOn (fun y ↦ ρ y k) K) (hω : ∀ k, ContinuousOn (fun y ↦ ω y k) K)
    (hρ0 : ∀ y ∈ K, 0 < ρ y 0) (N : ℕ) :
    ContinuousOn (fun y ↦ sonicRecF γ y (ρ y) (ω y) N) K := by
  have hsh1 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 1 N
  have hsh2 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 2 N
  have hsh_ρ := continuousOn_shiftCoeff hρ 1 N
  have hsh_ρω := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hρ hω) 1 N
  have hsh_ρρω := continuousOn_shiftCoeff (continuousOn_cauchyProd3 hρ hρ hω) 1 N
  have hsh_ρωω := continuousOn_shiftCoeff (continuousOn_cauchyProd3 hρ hω hω) 1 N
  have htail := continuousOn_faaDiBrunoPTail γ hρ hρ0 N
  have hG := continuousOn_sonicGCoeff γ hρ hω hρ0
  have hsum_ωω := continuousOn_anti_prod (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) hω hω N
  have hsum_ρω := continuousOn_anti_prod (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N) hρ hω N
  have hsum_ρρω := continuousOn_triple_prod hρ hρ hω N
  have hsum_ρωω := continuousOn_triple_prod hρ hω hω N
  have hsum_ρG : ContinuousOn (fun y ↦ ∑ kj ∈ (Finset.antidiagonal N).filter
      (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * ρ y (kj.1 + 1) * sonicGCoeff γ y (ρ y) (ω y) kj.2) K :=
    continuousOn_sum_aux _ fun kj _ ↦ (continuousOn_const.mul (hρ (kj.1 + 1))).mul (hG kj.2)
  simp only [sonicRecF_def, sonicRecFI_def, sonicRecFII_def]; fun_prop

private lemma continuousOn_sonicRecG_of_all (γ : ℝ) {K : Set ℝ} {ρ ω : ℝ → ℕ → ℝ}
    (hρ : ∀ k, ContinuousOn (fun y ↦ ρ y k) K) (hω : ∀ k, ContinuousOn (fun y ↦ ω y k) K)
    (hρ0 : ∀ y ∈ K, 0 < ρ y 0) (hy0 : ∀ y ∈ K, y ≠ 0) (N : ℕ) :
    ContinuousOn (fun y ↦ sonicRecG γ y (ρ y) (ω y) N) K := by
  have hsh1 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 1 N
  have hsh2 := continuousOn_shiftCoeff (continuousOn_cauchyProd2 hω hω) 2 N
  have hsh_ω := continuousOn_shiftCoeff hω 1 N
  have hsh_ρωω := continuousOn_shiftCoeff (continuousOn_cauchyProd3 hρ hω hω) 1 N
  have hsh_ωωω := continuousOn_shiftCoeff (continuousOn_cauchyProd3 hω hω hω) 1 N
  have htail := continuousOn_faaDiBrunoPTail γ hρ hρ0 N
  have hG := continuousOn_sonicGCoeff γ hρ hω hρ0
  have hpre : ContinuousOn (fun y ↦ (4 - 3 * γ - 3 * ω y 0) / y) K :=
    (continuousOn_const.sub (continuousOn_const.mul (hω 0))).div continuousOn_id hy0
  have hinv : ∀ k : ℕ, ContinuousOn (fun y : ℝ ↦ (-1 : ℝ) ^ k / y ^ k) K := fun k ↦
    continuousOn_const.div (continuousOn_id.pow k) fun y hy ↦ pow_ne_zero k (hy0 y hy)
  have hinv1 : ContinuousOn (fun y : ℝ ↦ (4 - 3 * γ) / y) K :=
    continuousOn_const.div continuousOn_id hy0
  have hinv3 : ContinuousOn (fun y : ℝ ↦ (3 : ℝ) / y) K :=
    continuousOn_const.div continuousOn_id hy0
  have hsum_ωω := continuousOn_anti_prod (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N) hω hω N
  have hsum_ωω' := continuousOn_anti_prod (fun kj ↦ kj.1 ≠ 0 ∧ kj.1 ≠ N) hω hω N
  have hsum_ρωω := continuousOn_triple_prod hρ hω hω N
  have hsum_ωωω := continuousOn_triple_prod hω hω hω N
  have hsum_ωG : ContinuousOn (fun y ↦ ∑ kj ∈ (Finset.antidiagonal N).filter
      (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * ω y (kj.1 + 1) * sonicGCoeff γ y (ρ y) (ω y) kj.2) K :=
    continuousOn_sum_aux _ fun kj _ ↦ (continuousOn_const.mul (hω (kj.1 + 1))).mul (hG kj.2)
  have hsum_iG : ContinuousOn (fun y ↦ ∑ kj ∈ (Finset.antidiagonal N).filter
      (fun kj ↦ kj.2 ≠ N), ((-1 : ℝ) ^ kj.1 / y ^ kj.1) * sonicGCoeff γ y (ρ y) (ω y) kj.2) K :=
    continuousOn_sum_aux _ fun kj _ ↦ (hinv kj.1).mul (hG kj.2)
  have hsum_ωiG : ContinuousOn (fun y ↦ ∑ l ∈ Finset.range (N + 1),
      ∑ kj ∈ (Finset.antidiagonal (N - l)).filter (fun kj ↦ l ≠ N ∧ kj.2 ≠ N),
      ω y l * ((-1 : ℝ) ^ kj.1 / y ^ kj.1) * sonicGCoeff γ y (ρ y) (ω y) kj.2) K :=
    continuousOn_sum_aux _ fun l _ ↦ continuousOn_sum_aux _ fun kj _ ↦
      ((hω l).mul (hinv kj.1)).mul (hG kj.2)
  simp only [sonicRecG_def, sonicRecGII_def, sonicRecGTildeII_def, sonicRecGI_def]; fun_prop

private lemma continuousOn_lphCoeff_pair {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (N : ℕ) :
    ContinuousOn (fun y_star ↦ lphRhoCoeff γ y_star N)
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) ∧
    ContinuousOn (fun y_star ↦ lphOmegaCoeff γ y_star N)
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  set K := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  refine Nat.strong_induction_on N fun n ih ↦ ?_
  rcases n with _ | _ | m
  · exact ⟨sonicRho0_continuousOn hγ1 hγ2, sonicOmega0_continuousOn hγ1 hγ2⟩
  · exact ⟨lphRho1_continuousOn hγ1 hγ2, lphOmega1_continuousOn hγ1 hγ2⟩
  · have hm2 : 2 ≤ m + 2 := by omega
    let ρ_tr : ℝ → ℕ → ℝ := fun y k ↦ if k < m + 2 then lphRhoCoeff γ y k else 0
    let ω_tr : ℝ → ℕ → ℝ := fun y k ↦ if k < m + 2 then lphOmegaCoeff γ y k else 0
    have hρ_tr : ∀ k, ContinuousOn (fun y ↦ ρ_tr y k) K := fun k ↦ by
      by_cases hk : k < m + 2
      · simpa [ρ_tr, hk] using (ih k hk).1
      · simpa [ρ_tr, hk] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) K)
    have hω_tr : ∀ k, ContinuousOn (fun y ↦ ω_tr y k) K := fun k ↦ by
      by_cases hk : k < m + 2
      · simpa [ω_tr, hk] using (ih k hk).2
      · simpa [ω_tr, hk] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) K)
    have hρ0_pos : ∀ y ∈ K, 0 < ρ_tr y 0 := fun y hy ↦ by
      simpa [ρ_tr] using sonicRho0_pos hγ1 hγ2 hy
    have hy0_ne : ∀ y ∈ K, y ≠ 0 := fun y hy ↦
      (lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1).ne'
    have hFc : ContinuousOn (fun y ↦
        sonicRecF γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2)) K :=
      (continuousOn_sonicRecF_of_all γ hρ_tr hω_tr hρ0_pos (m + 2)).congr fun y _ ↦
        sonicRecF_congr γ y hm2 fun k hk ↦ by simp [ρ_tr, ω_tr, hk]
    have hGc : ContinuousOn (fun y ↦
        sonicRecG γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2)) K :=
      (continuousOn_sonicRecG_of_all γ hρ_tr hω_tr hρ0_pos hy0_ne (m + 2)).congr fun y _ ↦
        sonicRecG_congr γ y hm2 fun k hk ↦ by simp [ρ_tr, ω_tr, hk]
    set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
      sonicMatrixA γ y (sonicRho0 γ y) (sonicOmega0 γ y) (lphRho1 γ y) (lphOmega1 γ y) (m + 2)
    have hρc := sonicRho0_continuousOn hγ1 hγ2
    have hωc := sonicOmega0_continuousOn hγ1 hγ2
    have hρ1c := lphRho1_continuousOn hγ1 hγ2
    have hω1c := lphOmega1_continuousOn hγ1 hγ2
    have hρ_ne : ∀ y ∈ K, sonicRho0 γ y ≠ 0 := fun y hy ↦ (sonicRho0_pos hγ1 hγ2 hy).ne'
    have hω_ne : ∀ y ∈ K, sonicOmega0 γ y ≠ 0 := fun y hy ↦ (sonicOmega0_pos hγ1 hγ2 hy).ne'
    have hq_ρ : ContinuousOn (fun y ↦ y * lphRho1 γ y / sonicRho0 γ y) K :=
      (continuousOn_id.mul hρ1c).div hρc hρ_ne
    have hq_ω : ContinuousOn (fun y ↦ (γ - 1) * (2 - γ) / sonicOmega0 γ y) K :=
      continuousOn_const.div hωc hω_ne
    have hq_invρ : ContinuousOn (fun y ↦ y / sonicRho0 γ y) K := continuousOn_id.div hρc hρ_ne
    have hA00 : ContinuousOn (fun y ↦ A y 0 0) K := by
      simp only [A, sonicMatrixA_zero_zero]; fun_prop
    have hA01 : ContinuousOn (fun y ↦ A y 0 1) K := by
      simp only [A, sonicMatrixA_zero_one]; fun_prop
    have hA10 : ContinuousOn (fun y ↦ A y 1 0) K := by
      simp only [A, sonicMatrixA_one_zero]; fun_prop
    have hA11 : ContinuousOn (fun y ↦ A y 1 1) K := by
      simp only [A, sonicMatrixA_one_one]; fun_prop
    have hdet_c : ContinuousOn (fun y ↦ (A y).det) K := by simp only [Matrix.det_fin_two]; fun_prop
    have hdet_ne : ∀ y ∈ K, (A y).det ≠ 0 := fun y hy ↦
      (det_sonicMatrixA_lph_pos hγ1 hγ2 hy hm2).ne'
    have hcramer : ∀ y ∈ K,
        lphRhoCoeff γ y (m + 2) =
          (A y 1 1 * sonicRecF γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2) -
            A y 0 1 * sonicRecG γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2)) / (A y).det ∧
        lphOmegaCoeff γ y (m + 2) =
          (A y 0 0 * sonicRecG γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2) -
            A y 1 0 * sonicRecF γ y (lphRhoCoeff γ y) (lphOmegaCoeff γ y) (m + 2)) / (A y).det :=
      fun y hy ↦ sonicMatrixA_cramer (hdet_ne y hy) (sonicMatrixA_mulVec_lphCoeff hγ1 hγ2 hy hm2)
    exact ⟨(((hA11.mul hFc).sub (hA01.mul hGc)).div hdet_c hdet_ne).congr
        fun y hy ↦ (hcramer y hy).1,
      (((hA00.mul hGc).sub (hA10.mul hFc)).div hdet_c hdet_ne).congr
        fun y hy ↦ (hcramer y hy).2⟩

/-- Continuity of `y_star ↦ lphRhoCoeff γ y_star N` across $[y_f(\gamma), y_F(\gamma)]$ for every
$\gamma \in (1, \frac{4}{3})$ and $N \in \mathbb{N}$. -/
theorem continuousOn_lphRhoCoeff {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (N : ℕ) :
    ContinuousOn (fun y_star ↦ lphRhoCoeff γ y_star N)
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :=
  (continuousOn_lphCoeff_pair hγ1 hγ2 N).1

/-- Continuity of `y_star ↦ lphOmegaCoeff γ y_star N` across $[y_f(\gamma), y_F(\gamma)]$ for every
$\gamma \in (1, \frac{4}{3})$ and $N \in \mathbb{N}$. -/
theorem continuousOn_lphOmegaCoeff {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (N : ℕ) :
    ContinuousOn (fun y_star ↦ lphOmegaCoeff γ y_star N)
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :=
  (continuousOn_lphCoeff_pair hγ1 hγ2 N).2

end LPHSequence

/-! ### 3. Erratum Counterexample and Non-Vacuity Witnesses -/

section ErratumAndWitnesses

/-- As-printed version of $\mathcal{F}_N^I$ from `arXiv:2107.12056v1` line 817 (and line 3039),
containing the misprinted $-(\omega^2)_{N-2}$ inside $-\rho_1 \bigl(2y_* (\omega^2)_{N-1} -
(\omega^2)_{N-2}\bigr)$. -/
def sonicRecFIPrinted (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  -ρ 1 * y_star ^ 2 *
      (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) -
    ρ 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N) +
    (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
      ((kj.1 : ℝ) + 1) * ρ (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
    γ * ρ 1 * faaDiBrunoPTail γ ρ N

theorem sonicRecFIPrinted_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecFIPrinted γ y_star ρ ω N =
      -ρ 1 * y_star ^ 2 *
          (∑ jk ∈ (Finset.antidiagonal N).filter (fun jk ↦ jk.1 ≠ N ∧ jk.2 ≠ N), ω jk.1 * ω jk.2) -
        ρ 1 * (2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 N - shiftCoeff (cauchyProd2 ω ω) 2 N) +
        (∑ kj ∈ (Finset.antidiagonal N).filter (fun kj ↦ kj.2 ≠ 0 ∧ kj.2 ≠ 1 ∧ kj.2 ≠ N),
          ((kj.1 : ℝ) + 1) * ρ (kj.1 + 1) * sonicGCoeff γ y_star ρ ω kj.2) +
        γ * ρ 1 * faaDiBrunoPTail γ ρ N := rfl

/-- Exact discrepancy between `sonicRecFIPrinted` and `sonicRecFI`:
$\mathcal{F}_{N,\mathrm{printed}}^I - \mathcal{F}_N^I = 2 \rho_1 (\omega^2)_{N-2}$. -/
theorem sonicRecFIPrinted_sub_sonicRecFI (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    sonicRecFIPrinted γ y_star ρ ω N - sonicRecFI γ y_star ρ ω N =
      2 * ρ 1 * shiftCoeff (cauchyProd2 ω ω) 2 N := by
  rw [sonicRecFIPrinted_def, sonicRecFI_def]; ring

/-- **Compiling erratum counterexample** for `arXiv:2107.12056v1` lines 817 & 862: at $N = 2$ for
$\gamma = 7/6$ and $y_* = y_F(7/6)$ with $(\rho_0, \omega_0) = (\rho_0(y_*), \omega_0(y_*))$ and
$(\rho_1, \omega_1) = (\mathrm{lphRho1}(7/6, y_*), \mathrm{lphOmega1}(7/6, y_*))$:
1. Setting $\rho_2 = 0$ and $\omega_2 = 0$, the residual of the printed linear equation minus the
   residual of `epCoeffEq1` equals $2 \rho_1 \omega_0^2 \ne 0$.
2. On the genuine LPH sequence `(lphRhoCoeff, lphOmegaCoeff)`, `epCoeffEq1 (7 / 6) y_* ρ ω 2` holds
   whereas the printed equation $(\mathcal{A}_2 (\rho_2, \omega_2)^T)_0 = \mathcal{F}_2^{II} -
   \mathcal{F}_{2,\mathrm{printed}}^I$ fails, refuting their equivalence. -/
theorem lemN_printed_sign_counterexample :
    let y_star := friedmanSonicPoint (7 / 6)
    let ρ₀ : ℕ → ℝ := fun n ↦
      if n = 0 then sonicRho0 (7 / 6) y_star
      else if n = 1 then lphRho1 (7 / 6) y_star else 0
    let ω₀ : ℕ → ℝ := fun n ↦
      if n = 0 then sonicOmega0 (7 / 6) y_star
      else if n = 1 then lphOmega1 (7 / 6) y_star else 0
    let ρ := lphRhoCoeff (7 / 6) y_star
    let ω := lphOmegaCoeff (7 / 6) y_star
    (((sonicMatrixA (7 / 6) y_star (ρ₀ 0) (ω₀ 0) (ρ₀ 1) (ω₀ 1) 2 *ᵥ ![ρ₀ 2, ω₀ 2]) 0 -
        (sonicRecFII (7 / 6) y_star ρ₀ ω₀ 2 - sonicRecFIPrinted (7 / 6) y_star ρ₀ ω₀ 2)) -
      (epCoeffLHS1 (7 / 6) y_star ρ₀ ω₀ 2 - epCoeffRHS1 (7 / 6) y_star ρ₀ ω₀ 2) =
        2 * ρ₀ 1 * (ω₀ 0) ^ 2) ∧
    2 * ρ₀ 1 * (ω₀ 0) ^ 2 ≠ 0 ∧
    ¬ (((sonicMatrixA (7 / 6) y_star (ρ 0) (ω 0) (ρ 1) (ω 1) 2 *ᵥ ![ρ 2, ω 2]) 0 =
        sonicRecFII (7 / 6) y_star ρ ω 2 - sonicRecFIPrinted (7 / 6) y_star ρ ω 2) ↔
      epCoeffEq1 (7 / 6) y_star ρ ω 2) := by
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hγ43 : 4 - 3 * (7 / 6 : ℝ) ≠ 0 := by norm_num
  set y_star := friedmanSonicPoint (7 / 6)
  have hy : y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  have hρ0_pos : 0 < sonicRho0 (7 / 6) y_star := sonicRho0_pos hγ1 hγ2 hy
  have hω0_pos : 0 < sonicOmega0 (7 / 6) y_star := sonicOmega0_pos hγ1 hγ2 hy
  have h_err_ne : 2 * lphRho1 (7 / 6) y_star * (sonicOmega0 (7 / 6) y_star) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (lphRho1_neg hγ1 hγ2 hy).ne) (sq_pos_of_pos hω0_pos).ne'
  let ρ₀ : ℕ → ℝ := fun n ↦
    if n = 0 then sonicRho0 (7 / 6) y_star
    else if n = 1 then lphRho1 (7 / 6) y_star else 0
  let ω₀ : ℕ → ℝ := fun n ↦
    if n = 0 then sonicOmega0 (7 / 6) y_star
    else if n = 1 then lphOmega1 (7 / 6) y_star else 0
  have h_diff0 : ((sonicMatrixA (7 / 6) y_star (ρ₀ 0) (ω₀ 0) (ρ₀ 1) (ω₀ 1) 2 *ᵥ ![ρ₀ 2, ω₀ 2]) 0 -
        (sonicRecFII (7 / 6) y_star ρ₀ ω₀ 2 - sonicRecFIPrinted (7 / 6) y_star ρ₀ ω₀ 2)) -
      (epCoeffLHS1 (7 / 6) y_star ρ₀ ω₀ 2 - epCoeffRHS1 (7 / 6) y_star ρ₀ ω₀ 2) =
      2 * ρ₀ 1 * (ω₀ 0) ^ 2 := by
    rw [epCoeffLHS1_sub_epCoeffRHS1_of_two_le (le_refl 2) hγ43 (by simpa [ρ₀] using hρ0_pos)
      (by simpa [ω₀] using hω0_pos.ne') (by simpa [ρ₀, ω₀] using epG_sonicPair hγ1 hγ2 hy)
      (by simpa [ρ₀, ω₀] using epH_sonicPair hγ1 hγ2 hy), sonicRecF_def]
    have hsub := sonicRecFIPrinted_sub_sonicRecFI (7 / 6) y_star ρ₀ ω₀ 2
    rw [shiftCoeff_of_le _ (le_refl 2), Nat.sub_self, cauchyProd2_zero, ← sq] at hsub
    linarith
  refine ⟨h_diff0, by simpa [ρ₀, ω₀] using h_err_ne, fun hiff ↦ ?_⟩
  set ρ := lphRhoCoeff (7 / 6) y_star
  set ω := lphOmegaCoeff (7 / 6) y_star
  have hpr := hiff.mpr (epCoeffEq_lphCoeff hγ1 hγ2 hy 2).1
  have hv := sonicMatrixA_mulVec_lphCoeff hγ1 hγ2 hy (N := 2) (le_refl 2)
  have htrue : (sonicMatrixA (7 / 6) y_star (ρ 0) (ω 0) (ρ 1) (ω 1) 2 *ᵥ ![ρ 2, ω 2]) 0 =
      sonicRecFII (7 / 6) y_star ρ ω 2 - sonicRecFI (7 / 6) y_star ρ ω 2 := by
    simpa [ρ, ω, sonicRecF_def] using congrFun hv 0
  have hsub := sonicRecFIPrinted_sub_sonicRecFI (7 / 6) y_star ρ ω 2
  rw [shiftCoeff_of_le _ (le_refl 2), Nat.sub_self, cauchyProd2_zero, ← sq] at hsub
  exact h_err_ne (by simpa [ρ, ω] using (by linarith : 2 * ρ 1 * (ω 0) ^ 2 = 0))

/-- Concrete positive and negative witnesses for `IsLPHSeq` at $\gamma = 7/6$ and
$y_* = y_F(7/6)$: `(lphRhoCoeff, lphOmegaCoeff)` satisfies `IsLPHSeq`, whereas the constant
Friedman Taylor sequence satisfies all formal coefficient equations (Branch 2) yet refutes
`IsLPHSeq`. -/
theorem witness_isLPHSeq :
    let y_star := friedmanSonicPoint (7 / 6)
    let ρF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanRho else 0
    let ωF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanOmega (7 / 6) else 0
    IsLPHSeq (7 / 6) y_star (lphRhoCoeff (7 / 6) y_star) (lphOmegaCoeff (7 / 6) y_star) ∧
    ¬ IsLPHSeq (7 / 6) y_star ρF ωF := by
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  set y_star := friedmanSonicPoint (7 / 6)
  have hy : y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  let ρF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanRho else 0
  let ωF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanOmega (7 / 6) else 0
  refine ⟨(isLPHSeq_iff_eq_lphCoeff hγ1 hγ2 hy).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [isLPHSeq_iff_eq_lphCoeff hγ1 hγ2 hy]
  rintro ⟨hρ_eq, _⟩
  have h1 := congrFun hρ_eq 1
  simp only [one_ne_zero, ↓reduceIte, lphRhoCoeff_one] at h1
  exact (lphRho1_neg hγ1 hγ2 hy).ne h1.symm

end ErratumAndWitnesses

end Papers.arxiv_2107_12056

end
