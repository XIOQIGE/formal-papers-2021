module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2112_05627.ConstrainedMatrix

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Permanent First Moment and Second-Moment Parameters

This module formalizes the permutation product expansion `(\ref{per_def})`, the nominal permanent
mean $\mu_n$, the second-moment parameters $(\alpha_{\mathrm{up}}, \beta_{\mathrm{up}})$ and
$(\alpha_{\mathrm{low}}, \beta_{\mathrm{low}})$ from `(\ref{alp_def})` and `(\ref{alp_def2})`,
and the exact first-moment identity $\mathbb{E}[T_n] = \mu_n$ from Sections 1 and 2 of
`arXiv:2112.05627`.

## Main declarations

* `Papers.arxiv_2112_05627.permTerm`, `Papers.arxiv_2112_05627.permanent_eq_sum_permTerm`:
  rowwise permutation product $R_\sigma(M) = \prod_i M_{i,\sigma(i)}$ and expansion
  $\mathrm{per}(M) = \sum_\sigma R_\sigma(M)$.
* `Papers.arxiv_2112_05627.rowCountMin`, `Papers.arxiv_2112_05627.rowCountMax`: minimum and
  maximum row one-counts $r_{\mathrm{low}}$ and $r_{\mathrm{up}}$.
* `Papers.arxiv_2112_05627.constrainedMean`, `Papers.arxiv_2112_05627.alphaUp`,
  `Papers.arxiv_2112_05627.betaUp`, `Papers.arxiv_2112_05627.alphaLow`,
  `Papers.arxiv_2112_05627.betaLow`: nominal mean $\mu_n$ and second-moment parameters.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_perm_eq_constrainedMean`: exact
  first-moment identity $\mathbb{E}[T_n] = \mu_n$.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 (`\label{per_def}`, Theorem `\ref{main_thm}` first part, lines 376--386):
    `permTerm`, `permanent_eq_sum_permTerm`, `constrainedMean`,
    `IsConstrainedRandomMatrix.integral_perm_eq_constrainedMean`.
  - Section 2 (`\label{alp_def}`, lines 421--429, 454--455):
    `alphaUp`, `betaUp`, `alphaLow`, `betaLow`,
    `IsConstrainedRandomMatrix.permTerm_hadamard_eq_ae_mul`,
    `IsConstrainedRandomMatrix.integral_permTerm`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

section PermTerm

/-- Permutation product term $R_\sigma(M) := \prod_{i=1}^n M_{i,\sigma(i)}$ entering
`(\ref{per_def})`. -/
def permTerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, M i (σ i)

/-- Definitional unfolding of `permTerm`. -/
theorem permTerm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    permTerm M σ = ∏ i : Fin n, M i (σ i) :=
  rfl

/-- Expansion of the matrix permanent as $\sum_\sigma R_\sigma(M)$. -/
theorem permanent_eq_sum_permTerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), permTerm M σ := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- Multiplicativity of `permTerm` under the Hadamard (entrywise) matrix product. -/
@[simp, grind =]
theorem permTerm_hadamard {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    permTerm (A ⊙ B) σ = permTerm A σ * permTerm B σ := by
  simp [permTerm, Finset.prod_mul_distrib]

end PermTerm

section Parameters

/-- Minimum row one-count $r_{\mathrm{low}} := \min_{1 \le i \le n} r_i$. -/
def rowCountMin {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r

/-- Definitional unfolding of `rowCountMin`. -/
theorem rowCountMin_def {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    rowCountMin hn r = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r :=
  rfl

/-- `rowCountMin hn r` is at most every entry `r i`. -/
theorem rowCountMin_le {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) (i : Fin n) :
    rowCountMin hn r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

/-- There exists an index attaining `rowCountMin hn r`. -/
theorem exists_eq_rowCountMin {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    ∃ i : Fin n, r i = rowCountMin hn r := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
  exact ⟨i, hi.symm⟩

/-- `rowCountMin` of a constant row-count vector equals that constant. -/
@[simp]
theorem rowCountMin_const {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    rowCountMin hn (fun _ : Fin n ↦ c) = c := by
  obtain ⟨i, hi⟩ := exists_eq_rowCountMin hn (fun _ : Fin n ↦ c)
  exact hi.symm

/-- `1 ≤ rowCountMin hn r` whenever every row count satisfies `1 ≤ r i`. -/
theorem rowCountMin_pos {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, 1 ≤ r i) :
    1 ≤ rowCountMin hn r := by
  obtain ⟨i, hi⟩ := exists_eq_rowCountMin hn r
  rw [← hi]
  exact hr i

/-- Maximum row one-count $r_{\mathrm{up}} := \max_{1 \le i \le n} r_i$. -/
def rowCountMax {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) : ℕ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r

/-- Definitional unfolding of `rowCountMax`. -/
theorem rowCountMax_def {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    rowCountMax hn r = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r :=
  rfl

/-- Every entry `r i` is at most `rowCountMax hn r`. -/
theorem le_rowCountMax {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) (i : Fin n) :
    r i ≤ rowCountMax hn r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- There exists an index attaining `rowCountMax hn r`. -/
theorem exists_eq_rowCountMax {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    ∃ i : Fin n, r i = rowCountMax hn r := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
  exact ⟨i, hi.symm⟩

/-- `rowCountMax` of a constant row-count vector equals that constant. -/
@[simp]
theorem rowCountMax_const {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    rowCountMax hn (fun _ : Fin n ↦ c) = c := by
  obtain ⟨i, hi⟩ := exists_eq_rowCountMax hn (fun _ : Fin n ↦ c)
  exact hi.symm

/-- `rowCountMax hn r ≤ n` whenever every row count satisfies `r i ≤ n`. -/
theorem rowCountMax_le {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n) :
    rowCountMax hn r ≤ n := by
  obtain ⟨i, hi⟩ := exists_eq_rowCountMax hn r
  rw [← hi]
  exact hr i

/-- Ordering between `rowCountMin` and `rowCountMax`. -/
theorem rowCountMin_le_rowCountMax {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    rowCountMin hn r ≤ rowCountMax hn r :=
  le_trans (rowCountMin_le hn r ⟨0, hn⟩) (le_rowCountMax hn r ⟨0, hn⟩)

/-- Nominal permanent value $\mu_n := \bigl(\prod_{i=1}^n r_i\bigr) \cdot \frac{\nu^n n!}{n^n}$
(`Theorem \ref{main_thm}`). -/
noncomputable def constrainedMean {n : ℕ} (r : Fin n → ℕ) (ν : ℝ) : ℝ :=
  (∏ i : Fin n, (r i : ℝ)) * (ν ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n)

/-- Definitional unfolding of `constrainedMean`. -/
theorem constrainedMean_def {n : ℕ} (r : Fin n → ℕ) (ν : ℝ) :
    constrainedMean r ν =
      (∏ i : Fin n, (r i : ℝ)) * (ν ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n) :=
  rfl

/-- Strict positivity of $\mu_n$ when `1 ≤ n`, all `1 ≤ r i`, and `0 < ν`. -/
theorem constrainedMean_pos {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, 1 ≤ r i)
    {ν : ℝ} (hν : 0 < ν) : 0 < constrainedMean r ν := by
  rw [constrainedMean_def]
  have hprod : 0 < ∏ i : Fin n, (r i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hr i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Homogeneous specialization of `constrainedMean` when `r i = c` for all `i` and `ν = 1`. -/
theorem constrainedMean_const_one {n c : ℕ} :
    constrainedMean (fun _ : Fin n ↦ c) 1 = (c : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
  rw [constrainedMean_def]
  simp

/-- Upper prefactor
$\alpha_{\mathrm{up}} := \left(\frac{n(r_{\mathrm{up}}-1)}{r_{\mathrm{up}}(n-1)}\right)^n$
from `(\ref{alp_def})`. -/
noncomputable def alphaUp (n rUp : ℕ) : ℝ :=
  ((n : ℝ) * ((rUp : ℝ) - 1) / ((rUp : ℝ) * ((n : ℝ) - 1))) ^ n

/-- Definitional unfolding of `alphaUp`. -/
theorem alphaUp_def (n rUp : ℕ) :
    alphaUp n rUp = ((n : ℝ) * ((rUp : ℝ) - 1) / ((rUp : ℝ) * ((n : ℝ) - 1))) ^ n :=
  rfl

/-- Strict positivity of `alphaUp n rUp` when `2 ≤ n` and `2 ≤ rUp`. -/
theorem alphaUp_pos {n rUp : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ rUp) : 0 < alphaUp n rUp := by
  rw [alphaUp_def]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hr1 : (0 : ℝ) < (rUp : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast hr
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr0 : (0 : ℝ) < (rUp : ℝ) := by exact_mod_cast (by omega : 0 < rUp)
  positivity

/-- Upper exponential parameter
$\beta_{\mathrm{up}} :=
\frac{\delta r_{\mathrm{up}}(n-1)}{\nu^2 r_{\mathrm{low}}(r_{\mathrm{up}}-1)}$
from `(\ref{alp_def})`. -/
noncomputable def betaUp (n rLow rUp : ℕ) (ν δ : ℝ) : ℝ :=
  δ * (rUp : ℝ) * ((n : ℝ) - 1) / (ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1))

/-- Definitional unfolding of `betaUp`. -/
theorem betaUp_def (n rLow rUp : ℕ) (ν δ : ℝ) :
    betaUp n rLow rUp ν δ =
      δ * (rUp : ℝ) * ((n : ℝ) - 1) / (ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1)) :=
  rfl

/-- Lower prefactor
$\alpha_{\mathrm{low}} := \left(\frac{n(r_{\mathrm{low}}-1)}{r_{\mathrm{low}}(n-1)}\right)^n$
from `(\ref{alp_def2})`. -/
noncomputable def alphaLow (n rLow : ℕ) : ℝ :=
  ((n : ℝ) * ((rLow : ℝ) - 1) / ((rLow : ℝ) * ((n : ℝ) - 1))) ^ n

/-- Definitional unfolding of `alphaLow`. -/
theorem alphaLow_def (n rLow : ℕ) :
    alphaLow n rLow = ((n : ℝ) * ((rLow : ℝ) - 1) / ((rLow : ℝ) * ((n : ℝ) - 1))) ^ n :=
  rfl

/-- Strict positivity of `alphaLow n rLow` when `2 ≤ n` and `2 ≤ rLow`. -/
theorem alphaLow_pos {n rLow : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ rLow) : 0 < alphaLow n rLow :=
  alphaUp_pos hn hr

/-- Lower exponential parameter
$\beta_{\mathrm{low}} :=
\frac{\delta r_{\mathrm{low}}(n-1)}{\nu^2 r_{\mathrm{up}}(r_{\mathrm{low}}-1)}$
from `(\ref{alp_def2})`. -/
noncomputable def betaLow (n rLow rUp : ℕ) (ν δ : ℝ) : ℝ :=
  δ * (rLow : ℝ) * ((n : ℝ) - 1) / (ν ^ 2 * (rUp : ℝ) * ((rLow : ℝ) - 1))

/-- Definitional unfolding of `betaLow`. -/
theorem betaLow_def (n rLow rUp : ℕ) (ν δ : ℝ) :
    betaLow n rLow rUp ν δ =
      δ * (rLow : ℝ) * ((n : ℝ) - 1) / (ν ^ 2 * (rUp : ℝ) * ((rLow : ℝ) - 1)) :=
  rfl

/-- Lower bound `1/2 ≤ betaUp` when `2 ≤ n`, `2 ≤ rLow ≤ rUp ≤ n`, `0 < ν`, and `ν^2 ≤ δ`. -/
theorem half_le_betaUp {n rLow rUp : ℕ} {ν δ : ℝ} (hn : 2 ≤ n) (hrLow2 : 2 ≤ rLow)
    (hle : rLow ≤ rUp) (hrUp_le : rUp ≤ n) (hν : 0 < ν) (hδ : ν ^ 2 ≤ δ) :
    (1 / 2 : ℝ) ≤ betaUp n rLow rUp ν δ := by
  rw [betaUp_def]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := by exact_mod_cast (by omega : 0 < rLow)
  have hrUp_pos : (0 : ℝ) < (rUp : ℝ) := by exact_mod_cast (by omega : 0 < rUp)
  have hrUp1_pos : (0 : ℝ) < (rUp : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast (by omega : 2 ≤ rUp)
    linarith
  have hden_pos : 0 < ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hn_half : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
  have hrLow_n : (rLow : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hle.trans hrUp_le)
  have hrUp_ge : (rUp : ℝ) - 1 ≤ (rUp : ℝ) := by linarith
  have hδ_nn : 0 ≤ δ := le_trans (sq_nonneg ν) hδ
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  calc (1 / 2 : ℝ) * (ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1))
      = ν ^ 2 * ((rLow : ℝ) / 2) * ((rUp : ℝ) - 1) := by ring
    _ ≤ δ * ((n : ℝ) - 1) * (rUp : ℝ) := by
        have h1 : (rLow : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
        exact mul_le_mul (mul_le_mul hδ h1 (by positivity) hδ_nn)
          hrUp_ge hrUp1_pos.le (mul_nonneg hδ_nn hn1_nn)
    _ = δ * (rUp : ℝ) * ((n : ℝ) - 1) := by ring

/-- Upper bound `betaUp ≤ n / 3` under `rLow ≥ 6 * δ / ν^2` and `rLow ≤ rUp`. -/
theorem betaUp_le_div_three {n rLow rUp : ℕ} {ν δ : ℝ} (hn : 2 ≤ n) (hle : rLow ≤ rUp)
    (hν : 0 < ν) (hδ : ν ^ 2 ≤ δ) (h6 : 6 * δ / ν ^ 2 ≤ (rLow : ℝ)) :
    betaUp n rLow rUp ν δ ≤ (n : ℝ) / 3 := by
  rw [betaUp_def]
  have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hrLow6 : (6 : ℝ) ≤ (rLow : ℝ) := by
    have h1 : (1 : ℝ) ≤ δ / ν ^ 2 := (one_le_div hν2_pos).mpr hδ
    have h2 : (6 : ℝ) ≤ 6 * δ / ν ^ 2 := by
      calc (6 : ℝ) = 6 * 1 := by ring
        _ ≤ 6 * (δ / ν ^ 2) := by gcongr
        _ = 6 * δ / ν ^ 2 := by ring
    exact h2.trans h6
  have hrUp6 : (6 : ℝ) ≤ (rUp : ℝ) :=
    hrLow6.trans (by exact_mod_cast hle)
  have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := by linarith
  have hrUp1_pos : (0 : ℝ) < (rUp : ℝ) - 1 := by linarith
  have hden_pos : 0 < ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hn1_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
  have h6δ : 6 * δ ≤ ν ^ 2 * (rLow : ℝ) := by
    have h := (div_le_iff₀ hν2_pos).mp h6
    linarith
  have hrUp_le2 : (rUp : ℝ) ≤ 2 * ((rUp : ℝ) - 1) := by linarith
  have hδ_nonneg : 0 ≤ δ := le_trans hν2_pos.le hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain : 6 * δ * (rUp : ℝ) * ((n : ℝ) - 1) ≤
      2 * (ν ^ 2 * (rLow : ℝ)) * ((rUp : ℝ) - 1) * (n : ℝ) := by
    calc 6 * δ * (rUp : ℝ) * ((n : ℝ) - 1)
        ≤ (ν ^ 2 * (rLow : ℝ)) * (2 * ((rUp : ℝ) - 1)) * (n : ℝ) := by
          refine mul_le_mul (mul_le_mul h6δ hrUp_le2 (by positivity) (by positivity))
            hn1_le (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]) (by positivity)
      _ = 2 * (ν ^ 2 * (rLow : ℝ)) * ((rUp : ℝ) - 1) * (n : ℝ) := by ring
  linarith

/-- Lower bound `1/2 ≤ betaLow` when `2 ≤ n`, `2 ≤ rLow ≤ rUp ≤ n`, `0 < ν`, and `ν^2 ≤ δ`. -/
theorem half_le_betaLow {n rLow rUp : ℕ} {ν δ : ℝ} (hn : 2 ≤ n) (hrLow2 : 2 ≤ rLow)
    (hle : rLow ≤ rUp) (hrUp_le : rUp ≤ n) (hν : 0 < ν) (hδ : ν ^ 2 ≤ δ) :
    (1 / 2 : ℝ) ≤ betaLow n rLow rUp ν δ := by
  rw [betaLow_def]
  have hrUp_pos : (0 : ℝ) < (rUp : ℝ) := by exact_mod_cast (by omega : 0 < rUp)
  have hrLow1_pos : (0 : ℝ) < (rLow : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hrLow2
    linarith
  have hden_pos : 0 < ν ^ 2 * (rUp : ℝ) * ((rLow : ℝ) - 1) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hn_half : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrUp_n : (rUp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrUp_le
  have hrLow_ge : (rLow : ℝ) - 1 ≤ (rLow : ℝ) := by linarith
  have hδ_nn : 0 ≤ δ := le_trans (sq_nonneg ν) hδ
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  calc (1 / 2 : ℝ) * (ν ^ 2 * (rUp : ℝ) * ((rLow : ℝ) - 1))
      = ν ^ 2 * ((rUp : ℝ) / 2) * ((rLow : ℝ) - 1) := by ring
    _ ≤ δ * ((n : ℝ) - 1) * (rLow : ℝ) := by
        have h1 : (rUp : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
        exact mul_le_mul (mul_le_mul hδ h1 (by positivity) hδ_nn)
          hrLow_ge hrLow1_pos.le (mul_nonneg hδ_nn hn1_nn)
    _ = δ * (rLow : ℝ) * ((n : ℝ) - 1) := by ring

/-- Upper bound `betaLow ≤ n / 3` under `rLow ≥ 6 * δ / ν^2` and `rLow ≤ rUp`. -/
theorem betaLow_le_div_three {n rLow rUp : ℕ} {ν δ : ℝ} (hn : 2 ≤ n) (hle : rLow ≤ rUp)
    (hν : 0 < ν) (hδ : ν ^ 2 ≤ δ) (h6 : 6 * δ / ν ^ 2 ≤ (rLow : ℝ)) :
    betaLow n rLow rUp ν δ ≤ (n : ℝ) / 3 := by
  rw [betaLow_def]
  have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hrLow6 : (6 : ℝ) ≤ (rLow : ℝ) := by
    have h1 : (1 : ℝ) ≤ δ / ν ^ 2 := (one_le_div hν2_pos).mpr hδ
    have h2 : (6 : ℝ) ≤ 6 * δ / ν ^ 2 := by
      calc (6 : ℝ) = 6 * 1 := by ring
        _ ≤ 6 * (δ / ν ^ 2) := by gcongr
        _ = 6 * δ / ν ^ 2 := by ring
    exact h2.trans h6
  have hrUp6 : (6 : ℝ) ≤ (rUp : ℝ) :=
    hrLow6.trans (by exact_mod_cast hle)
  have hrUp_pos : (0 : ℝ) < (rUp : ℝ) := by linarith
  have hrLow1_pos : (0 : ℝ) < (rLow : ℝ) - 1 := by linarith
  have hden_pos : 0 < ν ^ 2 * (rUp : ℝ) * ((rLow : ℝ) - 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hn1_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
  have h6δ : 6 * δ ≤ ν ^ 2 * (rUp : ℝ) := by
    have h := (div_le_iff₀ hν2_pos).mp h6
    have hr_cast : (rLow : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast hle
    have hmul : ν ^ 2 * (rLow : ℝ) ≤ ν ^ 2 * (rUp : ℝ) := by gcongr
    linarith
  have hrLow_le2 : (rLow : ℝ) ≤ 2 * ((rLow : ℝ) - 1) := by linarith
  have hδ_nonneg : 0 ≤ δ := le_trans hν2_pos.le hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain : 6 * δ * (rLow : ℝ) * ((n : ℝ) - 1) ≤
      2 * (ν ^ 2 * (rUp : ℝ)) * ((rLow : ℝ) - 1) * (n : ℝ) := by
    calc 6 * δ * (rLow : ℝ) * ((n : ℝ) - 1)
        ≤ (ν ^ 2 * (rUp : ℝ)) * (2 * ((rLow : ℝ) - 1)) * (n : ℝ) := by
          refine mul_le_mul (mul_le_mul h6δ hrLow_le2 (by positivity) (by positivity))
            hn1_le (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]) (by positivity)
      _ = 2 * (ν ^ 2 * (rUp : ℝ)) * ((rLow : ℝ) - 1) * (n : ℝ) := by ring
  linarith

end Parameters

section FirstMomentProof

namespace IsConstrainedRandomMatrix

/-- Integrability of finite products of independent integrable random variables. -/
theorem integrable_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ι → Ω → ℝ}
    (hf_indep : iIndepFun f P) (hf_meas : ∀ i, Measurable (f i))
    (hf_int : ∀ i, Integrable (f i) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hprod_eq : (∏ j ∈ s, f j) = fun ω ↦ ∏ j ∈ s, f j ω := by
      ext ω
      simp
    have hpair : (f i) ⟂ᵢ[P] (fun ω ↦ ∏ j ∈ s, f j ω) := by
      rw [← hprod_eq]
      exact (hf_indep.indepFun_finsetProd_of_notMem hf_meas hi).symm
    have hmul := hpair.integrable_mul (hf_int i) ih
    refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Finset.prod_insert hi]

private lemma integrable_Z_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (Z ω) σ) P := by
  have : IsProbabilityMeasure P := h.1
  have hinj : Function.Injective (fun i : Fin n ↦ (i, σ i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
  have hind := h.2.2.2.2.1.precomp hinj
  have hmeas : ∀ i : Fin n, Measurable (fun ω ↦ Z ω i (σ i)) :=
    fun i ↦ h.2.2.2.2.2.1 i (σ i)
  have hint : ∀ i : Fin n, Integrable (fun ω ↦ Z ω i (σ i)) P :=
    fun i ↦ h.integrable_Z_entry i (σ i)
  simpa [permTerm] using integrable_finset_prod_of_iIndepFun hind hmeas hint Finset.univ

private lemma integrable_X_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (X ω) σ) P := by
  have : IsProbabilityMeasure P := h.1
  have hmeas : AEStronglyMeasurable (fun ω ↦ permTerm (X ω) σ) P := by
    have hm : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ) :=
      Finset.measurable_prod _ fun i _ ↦ Matrix.measurable_apply
    exact (hm.aemeasurable.comp_aemeasurable h.2.2.1.aemeasurable).aestronglyMeasurable
  refine (MemLp.of_bound hmeas 1 ?_).integrable one_le_two
  filter_upwards [h.ae_entry_X_zero_or_one] with ω hω
  rw [Real.norm_eq_abs, permTerm_def, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rcases hω i (σ i) with hval | hval <;> simp [hval]

/-- Almost-sure equivalence $R_\sigma = \prod_i X_{i,\sigma(i)} Y_{i,\sigma(i)} =
\prod_i Y_{i,\sigma(i)}$ (Section 2, line 454). -/
theorem permTerm_hadamard_eq_ae_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ : Equiv.Perm (Fin n)) :
    (fun ω ↦ permTerm (X ω ⊙ (X ω ⊙ Z ω)) σ) =ᵐ[P]
      fun ω ↦ permTerm (X ω ⊙ Z ω) σ := by
  filter_upwards [h.ae_entry_X_zero_or_one] with ω hω
  simp only [permTerm_def, Matrix.hadamard_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases hω i (σ i) with hval | hval <;> simp [hval]

/-- Every permutation term $R_\sigma = \prod_i (X \odot Z)_{i,\sigma(i)}$ is integrable under
`P`. -/
theorem integrable_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun ω ↦ permTerm (X ω ⊙ Z ω) σ) P := by
  have hmX : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ) :=
    Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply
  have hind : (fun ω ↦ permTerm (X ω) σ) ⟂ᵢ[P] (fun ω ↦ permTerm (Z ω) σ) :=
    h.2.2.2.1.comp hmX hmX
  have hmul := hind.integrable_mul (integrable_X_permTerm h σ) (integrable_Z_permTerm h σ)
  refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp

/-- The permanent $T_n = \mathrm{per}(X \odot Z)$ is integrable under `P`. -/
theorem integrable_perm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    Integrable (fun ω ↦ (X ω ⊙ Z ω).permanent) P := by
  have hsum : Integrable (fun ω ↦ ∑ σ : Equiv.Perm (Fin n), permTerm (X ω ⊙ Z ω) σ) P :=
    integrable_finsetSum Finset.univ fun σ _ ↦ integrable_permTerm h σ
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (permanent_eq_sum_permTerm (X ω ⊙ Z ω)).symm

/-- Single permutation term expectation:
$\mathbb{E}[R_\sigma] = \frac{\nu^n \prod_{i=1}^n r_i}{n^n}$ (Section 2, line 455). -/
theorem integral_permTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) (σ : Equiv.Perm (Fin n)) :
    ∫ ω, permTerm (X ω ⊙ Z ω) σ ∂P =
      (∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P) ^ n * (∏ i : Fin n, (r i : ℝ)) / (n : ℝ) ^ n := by
  have hr : ∀ i : Fin n, r i ≤ n := fun i ↦ (h.2.1 i).2
  have hm_perm : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ permTerm M σ) :=
    Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply
  have hindXZ : (fun ω ↦ permTerm (X ω) σ) ⟂ᵢ[P] (fun ω ↦ permTerm (Z ω) σ) :=
    h.2.2.2.1.comp hm_perm hm_perm
  have hX_meas : AEStronglyMeasurable (fun ω ↦ permTerm (X ω) σ) P :=
    (integrable_X_permTerm h σ).aestronglyMeasurable
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ permTerm (Z ω) σ) P :=
    (integrable_Z_permTerm h σ).aestronglyMeasurable
  have hsplit : ∫ ω, permTerm (X ω ⊙ Z ω) σ ∂P =
      (∫ ω, permTerm (X ω) σ ∂P) * (∫ ω, permTerm (Z ω) σ ∂P) := by
    simp_rw [permTerm_hadamard]
    exact hindXZ.integral_fun_mul_eq_mul_integral hX_meas hZ_meas
  have hX_rows := iIndepFun_rows_constrainedBinaryMatrices hr h.2.2.1
  have hX_row_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ X ω i (σ i)) P :=
    hX_rows.comp (fun i v ↦ v (σ i)) fun i ↦ measurable_pi_apply (σ i)
  have hX_entry_meas : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ X ω i (σ i)) P :=
    fun i ↦ ((Matrix.measurable_apply (i := i) (j := σ i)).aemeasurable.comp_aemeasurable
      h.2.2.1.aemeasurable).aestronglyMeasurable
  have hEX : ∫ ω, permTerm (X ω) σ ∂P = (∏ i : Fin n, (r i : ℝ)) / (n : ℝ) ^ n := by
    rw [show (fun ω ↦ permTerm (X ω) σ) = (fun ω ↦ ∏ i : Fin n, X ω i (σ i)) from rfl,
      hX_row_indep.integral_fun_prod_eq_prod_integral hX_entry_meas]
    simp_rw [integral_entry_constrainedBinaryMatrices hn hr h.2.2.1]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective (fun i : Fin n ↦ (i, σ i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
  have hZ_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ Z ω i (σ i)) P :=
    h.2.2.2.2.1.precomp hinj
  have hZ_entry_meas : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ Z ω i (σ i)) P :=
    fun i ↦ (h.2.2.2.2.2.1 i (σ i)).aestronglyMeasurable
  have hEZ : ∫ ω, permTerm (Z ω) σ ∂P = (∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P) ^ n := by
    rw [show (fun ω ↦ permTerm (Z ω) σ) = (fun ω ↦ ∏ i : Fin n, Z ω i (σ i)) from rfl,
      hZ_indep.integral_fun_prod_eq_prod_integral hZ_entry_meas]
    simp_rw [h.integral_Z_entry_eq]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, hEX, hEZ]
  ring

/-- **First moment of the permanent (`Theorem \ref{main_thm}` / `Proposition \ref{t_n_sec_lem}`):**
$\mathbb{E}[T_n] = \mu_n$. -/
theorem integral_perm_eq_constrainedMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    ∫ ω, (X ω ⊙ Z ω).permanent ∂P =
      constrainedMean r (∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P) := by
  simp_rw [permanent_eq_sum_permTerm]
  rw [integral_finsetSum Finset.univ fun σ _ ↦ integrable_permTerm h σ]
  simp_rw [integral_permTerm h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    constrainedMean_def]
  ring

end IsConstrainedRandomMatrix

end FirstMomentProof

end Papers.arxiv_2112_05627
