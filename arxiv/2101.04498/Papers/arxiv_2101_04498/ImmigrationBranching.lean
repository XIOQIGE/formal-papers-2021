module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Binomial

/-!
# Immortal Branching With Input (Stem-Cell Immigration)

This module formalizes the single-type immortal branching process with immigration (Section 4,
`main.tex:428-466`) of P. L. Krapivsky and S. Redner, *Immortal Branching
Processes* (`arXiv:2101.04498`), under standard Lean axioms.

An immortal stem cell $S$ produces mortal progenitor cells $P$ at constant rate $\beta > 0$
($S \to S + P$), while mortal cells undergo critical binary branching ($P \to P + P$ and
$P \to \emptyset$ at unit rate). Starting with a single stem cell ($m = 1$ total cells), the
probability $P_m(t)$ of having $m \ge 1$ cells obeys
$$\frac{dP_1}{dt} = -\beta P_1 + P_2, \qquad
  \frac{dP_m}{dt} = m P_{m + 1} - [2(m - 1) + \beta] P_m + (m - 2 + \beta) P_{m - 1}
  \quad (m \ge 2)$$
and is given by Kendall's negative-binomial Gamma distribution
$$P_m(t) = \frac{\Gamma(m - 1 + \beta)}{\Gamma(m)\,\Gamma(\beta)}
  \frac{t^{m - 1}}{(1 + t)^{m - 1 + \beta}}.$$

## Main declarations

- `Papers.arxiv_2101_04498.IsImmigrationBranchingSol`: master equation system `\eqref{stem:ME}`
  (`\eqref{single:stem}` and `\eqref{master:stem}`).
- `Papers.arxiv_2101_04498.immigrationBranchingProb`: exact Kendall solution `\eqref{Pm:stem}`,
  verification that it solves `\eqref{stem:ME}`
  (`isImmigrationBranchingSol_immigrationBranchingProb`), generating series, total probability
  normalization, and `immigrationBranchingMeasure`.
- `Papers.arxiv_2101_04498.tendsto_mul_immigrationBranchingProb_of_tendsto_div_pos`: Gamma
  scaling limit $t P_{m(t)}(t) \to \frac{\mu^{\beta - 1}}{\Gamma(\beta)} e^{-\mu}$
  (`\eqref{Pmt:stem}`).
- `Papers.arxiv_2101_04498.immigrationBranchingMoment`,
  `Papers.arxiv_2101_04498.immigrationBranchingMoment_one`,
  `Papers.arxiv_2101_04498.tsum_sub_one_mul_immigrationBranchingProb`, and
  `Papers.arxiv_2101_04498.tendsto_immigrationBranchingMoment_div_pow_atTop`: integer moments
  $\langle m^k \rangle(t)$, exact mean total and mortal progenitor cell counts ($1 + \beta t$ and
  $\beta t$, `main.tex:214-215`), and asymptotic growth $\langle m^k \rangle(t) / t^k \to
  \Gamma(\beta + k) / \Gamma(\beta)$ (`\eqref{m-av-k:stem}`).

## Source correspondence

- `\label{modeldefi}` (`main.tex:200-215`): average number of mortal progenitor cells $\beta t$
  (`tsum_sub_one_mul_immigrationBranchingProb`) and mean total population $1 + \beta t$
  (`immigrationBranchingMoment_one`).
- `\label{sec:stem}` (`main.tex:428-466`):
  - `\eqref{stem:ME}`, `\eqref{single:stem}`, `\eqref{master:stem}` (`main.tex:437-448`):
    `IsImmigrationBranchingSol`, `hasDerivAt_immigrationBranchingProb_one`,
    `hasDerivAt_immigrationBranchingProb_of_two_le`,
    `isImmigrationBranchingSol_immigrationBranchingProb`.
  - `\eqref{Pm:stem}` (`main.tex:452-454`): `immigrationBranchingProb`,
    `hasSum_immigrationBranchingProb_mul_pow`, `hasSum_immigrationBranchingProb`,
    `immigrationBranchingMeasure`.
  - `\eqref{Pmt:stem}` (`main.tex:457-460`):
    `tendsto_mul_immigrationBranchingProb_of_tendsto_div_pos`.
  - `\eqref{m-av-k:stem}` (`main.tex:462-465`): `immigrationBranchingMoment`,
    `immigrationBranchingMoment_one`, `tsum_sub_one_mul_immigrationBranchingProb`,
    `tendsto_immigrationBranchingMoment_div_pow_atTop`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Master equation and Kendall's exact distribution -/

/-- A family $P : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ solves the critical branching master
equation with stem-cell immigration rate $\beta$ on $[0, \infty)$ if `\eqref{single:stem}` holds at
$m = 1$ and `\eqref{master:stem}` holds for all $m \ge 2$. -/
def IsImmigrationBranchingSol (β : ℝ) (P : ℕ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P 1) (-β * P 1 t + P 2 t) (Set.Ici 0) t) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P m)
      ((m : ℝ) * P (m + 1) t - (2 * ((m : ℝ) - 1) + β) * P m t +
        (((m : ℝ) - 2) + β) * P (m - 1) t)
      (Set.Ici 0) t)

/-- Explicit unfolding formula for `IsImmigrationBranchingSol`. -/
theorem isImmigrationBranchingSol_def (β : ℝ) (P : ℕ → ℝ → ℝ) :
    IsImmigrationBranchingSol β P ↔
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P 1) (-β * P 1 t + P 2 t) (Set.Ici 0) t) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P m)
          ((m : ℝ) * P (m + 1) t - (2 * ((m : ℝ) - 1) + β) * P m t +
            (((m : ℝ) - 2) + β) * P (m - 1) t)
          (Set.Ici 0) t) := by
  rfl

/-- Exact Kendall population-size probability $P_m(t)$ (`\eqref{Pm:stem}`, `main.tex:453`) for
critical branching with stem-cell birth rate $\beta > 0$, started with a single stem cell ($m = 1$)
at $t = 0$: $P_0(t) = 0$ and
$$P_m(t) = \frac{\Gamma(m - 1 + \beta)}{\Gamma(m)\,\Gamma(\beta)}
  \frac{t^{m - 1}}{(1 + t)^{m - 1 + \beta}} \quad (m \ge 1).$$ -/
noncomputable def immigrationBranchingProb (β : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then 0
  else (Real.Gamma (((m - 1 : ℕ) : ℝ) + β) / (Real.Gamma (m : ℝ) * Real.Gamma β)) *
    (t ^ (m - 1) / (1 + t) ^ (((m - 1 : ℕ) : ℝ) + β))

/-- Explicit piecewise definition of `immigrationBranchingProb`. -/
theorem immigrationBranchingProb_def (β : ℝ) (m : ℕ) (t : ℝ) :
    immigrationBranchingProb β m t =
      if m = 0 then 0
      else (Real.Gamma (((m - 1 : ℕ) : ℝ) + β) / (Real.Gamma (m : ℝ) * Real.Gamma β)) *
        (t ^ (m - 1) / (1 + t) ^ (((m - 1 : ℕ) : ℝ) + β)) := by
  rfl

@[simp]
theorem immigrationBranchingProb_zero_left (β t : ℝ) :
    immigrationBranchingProb β 0 t = 0 := by
  rfl

@[simp]
theorem immigrationBranchingProb_succ (β : ℝ) (n : ℕ) (t : ℝ) :
    immigrationBranchingProb β (n + 1) t =
      (Real.Gamma ((n : ℝ) + β) / (Real.Gamma ((n + 1 : ℕ) : ℝ) * Real.Gamma β)) *
        (t ^ n / (1 + t) ^ ((n : ℝ) + β)) := by
  simp [immigrationBranchingProb]

/-- Single-cell (stem cell only) probability $P_1(t) = (1 + t)^{-\beta}$ for $\beta > 0$. -/
theorem immigrationBranchingProb_one {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    immigrationBranchingProb β 1 t = 1 / (1 + t) ^ β := by
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  simp [immigrationBranchingProb, Real.Gamma_one, hΓ]

/-- Two-cell probability $P_2(t) = \beta t (1 + t)^{-(1 + \beta)}$ for $\beta > 0$. -/
theorem immigrationBranchingProb_two {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    immigrationBranchingProb β 2 t = β * (t / (1 + t) ^ ((1 : ℝ) + β)) := by
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓ1 : Real.Gamma ((1 : ℝ) + β) = β * Real.Gamma β := by
    rw [add_comm, Real.Gamma_add_one hβ.ne']
  have hΓ2 : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
    rw [show ((2 : ℕ) : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  simp only [immigrationBranchingProb_succ, Nat.cast_one, pow_one, hΓ1, hΓ2, one_mul]
  field_simp

/-- Initial distribution $P_m(0) = \delta_{m, 1}$ at $t = 0$ for $\beta > 0$. -/
@[simp]
theorem immigrationBranchingProb_zero_right {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    immigrationBranchingProb β m 0 = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | n
  · simp
  · have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    simp [immigrationBranchingProb, Real.Gamma_one, hΓ]
  · simp [immigrationBranchingProb_succ]

/-- Nonnegativity of $P_m(t)$ for $\beta > 0$ and $t \ge 0$. -/
theorem immigrationBranchingProb_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ immigrationBranchingProb β m t := by
  rcases m with _ | n
  · simp
  · simp only [immigrationBranchingProb_succ]
    have hΓ1 : 0 < Real.Gamma ((n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ2 : 0 < Real.Gamma ((n + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ3 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    positivity

/-- Strict positivity of $P_m(t)$ for $\beta > 0$, $m \ge 1$, and $t > 0$. -/
theorem immigrationBranchingProb_pos {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) :
    0 < immigrationBranchingProb β m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  simp only [immigrationBranchingProb_succ]
  have hΓ1 : 0 < Real.Gamma ((n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma ((n + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ3 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  positivity

private lemma gammaCoeff_succ {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.Gamma (((n + 1 : ℕ) : ℝ) + β) / (Real.Gamma ((n + 2 : ℕ) : ℝ) * Real.Gamma β) =
      (((n : ℝ) + β) / ((n : ℝ) + 1)) *
        (Real.Gamma ((n : ℝ) + β) / (Real.Gamma ((n + 1 : ℕ) : ℝ) * Real.Gamma β)) := by
  have h1 : (((n + 1 : ℕ) : ℝ) + β) = ((n : ℝ) + β) + 1 := by push_cast; ring
  have h2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hne1 : (n : ℝ) + β ≠ 0 := by positivity
  have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [h1, h2, Real.Gamma_add_one hne1, Real.Gamma_add_one hne2]
  push_cast; field_simp

/-! ### 2. Verification of the master equation `\eqref{stem:ME}` -/

/-- Rate equation `\eqref{single:stem}` (`main.tex:441`): $\frac{dP_1}{dt} = -\beta P_1(t) + P_2(t)$
for $\beta > 0$ and $t > -1$. -/
theorem hasDerivAt_immigrationBranchingProb_one {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (immigrationBranchingProb β 1)
      (-β * immigrationBranchingProb β 1 t + immigrationBranchingProb β 2 t) t := by
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_ne : 1 + t ≠ 0 := h1t_pos.ne'
  have hwithin : HasDerivWithinAt (fun s : ℝ ↦ (1 + s) ^ (-β))
      (-β * (1 + t) ^ (-β - 1)) (Set.Ioi (-1)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-β)) (-β * (1 + t) ^ (-β - 1)) t := by
      simpa using (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1t_ne)).congr_deriv
        (by ring)
    exact hd.hasDerivWithinAt
  have hcongr : HasDerivWithinAt (immigrationBranchingProb β 1)
      (-β * (1 + t) ^ (-β - 1)) (Set.Ioi (-1)) t :=
    hwithin.congr (fun s (hs : -1 < s) ↦ by
      rw [immigrationBranchingProb_one hβ, one_div, Real.rpow_neg (by linarith)])
      (by rw [immigrationBranchingProb_one hβ, one_div, Real.rpow_neg h1t_pos.le])
  refine (hcongr.hasDerivAt (Ioi_mem_nhds ht)).congr_deriv ?_
  rw [immigrationBranchingProb_one hβ, immigrationBranchingProb_two hβ,
    show -β - 1 = -((1 : ℝ) + β) by ring, Real.rpow_neg h1t_pos.le,
    show (1 + t) ^ ((1 : ℝ) + β) = (1 + t) ^ (1 : ℝ) * (1 + t) ^ β by
      rw [← Real.rpow_add h1t_pos], Real.rpow_one]
  have h1tb_ne : (1 + t) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1t_pos β).ne'
  field_simp [h1t_ne, h1tb_ne]
  ring

/-- Master equation `\eqref{master:stem}` (`main.tex:446`):
$\frac{dP_m}{dt} = m P_{m + 1}(t) - [2(m - 1) + \beta] P_m(t) + (m - 2 + \beta) P_{m - 1}(t)$
for all $m \ge 2$, $\beta > 0$, and $t > -1$. -/
theorem hasDerivAt_immigrationBranchingProb_of_two_le {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ} (ht : -1 < t) :
    HasDerivAt (immigrationBranchingProb β m)
      ((m : ℝ) * immigrationBranchingProb β (m + 1) t -
        (2 * ((m : ℝ) - 1) + β) * immigrationBranchingProb β m t +
        (((m : ℝ) - 2) + β) * immigrationBranchingProb β (m - 1) t) t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_ne : 1 + t ≠ 0 := h1t_pos.ne'
  let c : ℕ → ℝ := fun k ↦
    Real.Gamma ((k : ℝ) + β) / (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma β)
  let α : ℝ := ((n + 1 : ℕ) : ℝ) + β
  have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
    simpa using (hasDerivAt_id' t).fun_pow (n + 1)
  have hp2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-α)) (-α * (1 + t) ^ (-α - 1)) t := by
    simpa using (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1t_ne)).congr_deriv (by ring)
  have hwithin : HasDerivWithinAt (immigrationBranchingProb β (n + 2))
      (c (n + 1) * (((n + 1 : ℕ) : ℝ) * t ^ n * (1 + t) ^ (-α) +
        t ^ (n + 1) * (-α * (1 + t) ^ (-α - 1)))) (Set.Ioi (-1)) t :=
    ((hp1.fun_mul hp2).const_mul (c (n + 1))).hasDerivWithinAt.congr
      (fun s (hs : -1 < s) ↦ by
        simp only [immigrationBranchingProb_succ, c, α, div_eq_mul_inv,
          Real.rpow_neg (by linarith : 0 ≤ 1 + s)])
      (by simp only [immigrationBranchingProb_succ, c, α, div_eq_mul_inv,
        Real.rpow_neg h1t_pos.le])
  refine (hwithin.hasDerivAt (Ioi_mem_nhds ht)).congr_deriv ?_
  have hc_succ : c (n + 2) = (((n + 1 : ℕ) : ℝ) + β) / (((n + 1 : ℕ) : ℝ) + 1) * c (n + 1) :=
    gammaCoeff_succ hβ (n + 1)
  have hc_prev : c (n + 1) = ((n : ℝ) + β) / ((n : ℝ) + 1) * c n :=
    gammaCoeff_succ hβ n
  have hp3_eq : immigrationBranchingProb β (n + 2 + 1) t =
      c (n + 2) * (t ^ (n + 2) / (1 + t) ^ (α + 1)) := by
    simp only [immigrationBranchingProb_succ, c, α]; push_cast; ring_nf
  have hp2_eq : immigrationBranchingProb β (n + 2) t =
      c (n + 1) * (t ^ (n + 1) / (1 + t) ^ α) := by
    simp only [immigrationBranchingProb_succ, c, α]
  have hp1_eq : immigrationBranchingProb β (n + 2 - 1) t =
      c n * (t ^ n / (1 + t) ^ (α - 1)) := by
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    simp only [immigrationBranchingProb_succ, c, α]; push_cast; ring_nf
  have hrpow1 : (1 + t) ^ (-α - 1) = 1 / ((1 + t) * (1 + t) ^ α) := by
    rw [show -α - 1 = -(1 + α) by ring, Real.rpow_neg h1t_pos.le,
      Real.rpow_add h1t_pos, Real.rpow_one, one_div]
  have hrpow2 : (1 + t) ^ (-α) = 1 / (1 + t) ^ α := by
    rw [Real.rpow_neg h1t_pos.le, one_div]
  have hrpow3 : (1 + t) ^ (α + 1) = (1 + t) * (1 + t) ^ α := by
    rw [Real.rpow_add h1t_pos, Real.rpow_one, mul_comm]
  have hrpow4 : (1 + t) ^ (α - 1) = (1 + t) ^ α / (1 + t) := by
    rw [Real.rpow_sub h1t_pos, Real.rpow_one]
  rw [hp3_eq, hp2_eq, hp1_eq, hrpow1, hrpow2, hrpow3, hrpow4, hc_succ, hc_prev]
  have hΓ_ne : c n ≠ 0 := by
    dsimp [c]
    have hΓ1 : 0 < Real.Gamma ((n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ2 : 0 < Real.Gamma ((n + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ3 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    positivity
  have hrp_ne : (1 + t) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1t_pos α).ne'
  dsimp only [α]
  push_cast
  field_simp [h1t_ne, hrp_ne, hΓ_ne]
  ring

/-- Kendall's distribution `immigrationBranchingProb β` solves `\eqref{stem:ME}` on $[0, \infty)$
for every $\beta > 0$. -/
theorem isImmigrationBranchingSol_immigrationBranchingProb {β : ℝ} (hβ : 0 < β) :
    IsImmigrationBranchingSol β (immigrationBranchingProb β) :=
  ⟨fun _ ht ↦ (hasDerivAt_immigrationBranchingProb_one hβ (by linarith)).hasDerivWithinAt,
   fun _ hm _ ht ↦
     (hasDerivAt_immigrationBranchingProb_of_two_le hβ hm (by linarith)).hasDerivWithinAt⟩

/-! ### 3. Generating function, total probability normalization, and measure -/

private lemma ringChoose_add_one (a : ℝ) (j : ℕ) :
    Ring.choose (a + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) =
      ((a + (j : ℝ)) / ((j : ℝ) + 1)) * Ring.choose (a + (j : ℝ) - 1) j := by
  have h1 := @BinomialRing.factorial_nsmul_multichoose ℝ _ inferInstance _ a (j + 1)
  have h0 := @BinomialRing.factorial_nsmul_multichoose ℝ _ inferInstance _ a j
  have hm1 : Ring.choose (a + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) = Ring.multichoose a (j + 1) := by
    rw [Ring.choose]; congr 1; push_cast; ring
  have hm0 : Ring.choose (a + (j : ℝ) - 1) j = Ring.multichoose a j := by
    rw [Ring.choose]; congr 1; ring
  rw [hm1, hm0]
  have hasc : (ascPochhammer ℕ (j + 1)).smeval a =
      (ascPochhammer ℕ j).smeval a * (a + (j : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h1
  rw [nsmul_eq_mul] at h0
  change ((j : ℝ) + 1) * (j.factorial : ℝ) * Ring.multichoose a (j + 1) =
    (ascPochhammer ℕ (j + 1)).smeval a at h1
  change (j.factorial : ℝ) * Ring.multichoose a j = (ascPochhammer ℕ j).smeval a at h0
  rw [hasc, ← h0] at h1
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  calc Ring.multichoose a (j + 1)
      = (((j : ℝ) + 1) * (j.factorial : ℝ)) * Ring.multichoose a (j + 1) /
          (((j : ℝ) + 1) * (j.factorial : ℝ)) := by field_simp
    _ = ((j.factorial : ℝ) * Ring.multichoose a j * (a + (j : ℝ))) /
          (((j : ℝ) + 1) * (j.factorial : ℝ)) := by rw [h1]
    _ = ((a + (j : ℝ)) / ((j : ℝ) + 1)) * Ring.multichoose a j := by
        field_simp

private lemma gammaCoeff_eq_ringChoose {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.Gamma ((n : ℝ) + β) / (Real.Gamma ((n + 1 : ℕ) : ℝ) * Real.Gamma β) =
      Ring.choose (β + (n : ℝ) - 1) n := by
  induction n with
  | zero =>
    have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    simp [Real.Gamma_one, hΓ]
  | succ k ih =>
    rw [gammaCoeff_succ hβ k, ih, ringChoose_add_one β k]
    ring

/-- Exact probability generating series
$\sum_{m \ge 1} P_m(t)\,z^m = z (1 + t - t z)^{-\beta}$ for $\beta > 0$, $t \ge 0$, and
$|t z| < 1 + t$. -/
theorem hasSum_immigrationBranchingProb_mul_pow {β t z : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hz : |t * z| < 1 + t) :
    HasSum (fun n : ℕ ↦ immigrationBranchingProb β (n + 1) t * z ^ (n + 1))
      (z / (1 + t - t * z) ^ β) := by
  have h1t : 0 < 1 + t := by linarith
  let r : ℝ := t * z / (1 + t)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t, div_lt_one h1t]
    exact hz
  have hfps_raw := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum
    (y := r) (by simpa [edist_dist] using hr)
  have hfps : HasSum (fun n : ℕ ↦ Ring.choose (β + (n : ℝ) - 1) n * r ^ n) ((1 - r) ^ β)⁻¹ := by
    simpa [FormalMultilinearSeries.ofScalars] using hfps_raw
  have hmul := hfps.mul_left (z / (1 + t) ^ β)
  have hfun : (fun n : ℕ ↦ z / (1 + t) ^ β * (Ring.choose (β + (n : ℝ) - 1) n * r ^ n)) =
      fun n : ℕ ↦ immigrationBranchingProb β (n + 1) t * z ^ (n + 1) := by
    ext n
    simp only [immigrationBranchingProb_succ, gammaCoeff_eq_ringChoose hβ n, r, div_pow, mul_pow,
      pow_succ]
    have hpow : (1 + t) ^ ((n : ℝ) + β) = (1 + t) ^ n * (1 + t) ^ β := by
      rw [add_comm ((n : ℝ)) β, Real.rpow_add h1t, Real.rpow_natCast, mul_comm]
    rw [hpow]; ring
  rw [hfun] at hmul
  convert hmul using 1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr ((Real.norm_eq_abs r ▸ hr).trans_le' (le_abs_self r))
  have hden : (1 + t) ^ β * (1 - r) ^ β = (1 + t - t * z) ^ β := by
    rw [← Real.mul_rpow h1t.le h1r_pos.le]
    congr 1
    dsimp [r]; field_simp [h1t.ne']
  rw [← one_div, div_mul_div_comm, mul_one, hden]

/-- Total probability normalization $\sum_{m = 1}^\infty P_m(t) = 1$ for $\beta > 0$ and
$t \ge 0$. -/
theorem hasSum_immigrationBranchingProb_succ {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ immigrationBranchingProb β (n + 1) t) 1 := by
  have hz : |t * 1| < 1 + t := by rw [mul_one, abs_of_nonneg ht]; linarith
  convert hasSum_immigrationBranchingProb_mul_pow hβ ht hz using 1
  · ext n; simp
  · simp

/-- Summability of $(P_{n + 1}(t))_{n \ge 0}$ for $\beta > 0$ and $t \ge 0$. -/
theorem summable_immigrationBranchingProb_succ {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ immigrationBranchingProb β (n + 1) t) :=
  (hasSum_immigrationBranchingProb_succ hβ ht).summable

/-- Total probability normalization $\sum_{m = 0}^\infty P_m(t) = 1$ for $\beta > 0$ and
$t \ge 0$. -/
theorem hasSum_immigrationBranchingProb {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    HasSum (fun m : ℕ ↦ immigrationBranchingProb β m t) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using hasSum_immigrationBranchingProb_succ hβ ht

/-- Summability of $(P_m(t))_{m \ge 0}$ for $\beta > 0$ and $t \ge 0$. -/
theorem summable_immigrationBranchingProb {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    Summable (fun m : ℕ ↦ immigrationBranchingProb β m t) :=
  (hasSum_immigrationBranchingProb hβ ht).summable

/-- Total probability `tsum` identity $\sum_{m = 0}^\infty P_m(t) = 1$ for $\beta > 0$ and
$t \ge 0$. -/
theorem tsum_immigrationBranchingProb {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (∑' m : ℕ, immigrationBranchingProb β m t) = 1 :=
  (hasSum_immigrationBranchingProb hβ ht).tsum_eq

/-- Population-size probability measure on $\mathbb{N}$ at time $t$ for critical branching with
stem-cell immigration rate $\beta$: for $\beta > 0$ and $t \ge 0$, the weighted Dirac sum
$\sum_{m = 0}^\infty P_m(t)\,\delta_m$; otherwise the initial single-stem-cell mass $\delta_1$. -/
noncomputable def immigrationBranchingMeasure (β t : ℝ) : MeasureTheory.Measure ℕ :=
  if 0 < β ∧ 0 ≤ t then
    MeasureTheory.Measure.sum fun m : ℕ ↦
      ENNReal.ofReal (immigrationBranchingProb β m t) • MeasureTheory.Measure.dirac m
  else
    MeasureTheory.Measure.dirac 1

/-- Explicit piecewise definition of `immigrationBranchingMeasure`. -/
theorem immigrationBranchingMeasure_def (β t : ℝ) :
    immigrationBranchingMeasure β t =
      if 0 < β ∧ 0 ≤ t then
        MeasureTheory.Measure.sum fun m : ℕ ↦
          ENNReal.ofReal (immigrationBranchingProb β m t) • MeasureTheory.Measure.dirac m
      else
        MeasureTheory.Measure.dirac 1 := by
  rfl

/-- `immigrationBranchingMeasure β t` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureImmigrationBranchingMeasure (β t : ℝ) :
    MeasureTheory.IsProbabilityMeasure (immigrationBranchingMeasure β t) := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  by_cases h : 0 < β ∧ 0 ≤ t
  · simp only [immigrationBranchingMeasure, h, and_self, ↓reduceIte,
      MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ immigrationBranchingProb_nonneg h.1 m h.2)
      (summable_immigrationBranchingProb h.1 h.2), tsum_immigrationBranchingProb h.1 h.2,
      ENNReal.ofReal_one]
  · simp only [immigrationBranchingMeasure, h, ↓reduceIte]
    exact MeasureTheory.IsProbabilityMeasure.measure_univ

/-! ### 4. Gamma scaling limit `\eqref{Pmt:stem}` -/

private lemma prod_add_eq_gamma_div_gamma {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (β + (j : ℝ))) =
      Real.Gamma (((n + 1 : ℕ) : ℝ) + β) / Real.Gamma β := by
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  induction n with
  | zero =>
    simp [add_comm, Real.Gamma_add_one hβ.ne', mul_div_cancel_right₀ _ hΓβ]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hstep : (((k + 1 + 1 : ℕ) : ℝ) + β) = (((k + 1 : ℕ) : ℝ) + β) + 1 := by push_cast; ring
    have hne : (((k + 1 : ℕ) : ℝ) + β) ≠ 0 := by positivity
    rw [hstep, Real.Gamma_add_one hne]
    push_cast; field_simp [hΓβ]; ring

/-- Asymptotic Gamma ratio $\frac{\Gamma(n + \beta)}{\Gamma(n + 1)}\,n^{1 - \beta} \to 1$ as
$n \to \infty$ for every $\beta > 0$, deduced from Euler's limit formula `Real.GammaSeq`. -/
theorem tendsto_gamma_add_div_gamma_succ_mul_rpow {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Real.Gamma ((n : ℝ) + β) / Real.Gamma ((n + 1 : ℕ) : ℝ)) *
        (n : ℝ) ^ (1 - β))
      Filter.atTop (nhds 1) := by
  have hΓβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hseq := (Real.GammaSeq_tendsto_Gamma β).inv₀ hΓβ.ne'
  have hmul : Filter.Tendsto (fun n : ℕ ↦ Real.Gamma β * (Real.GammaSeq β n)⁻¹)
      Filter.atTop (nhds 1) := by
    simpa [mul_inv_cancel₀ hΓβ.ne'] using hseq.const_mul (Real.Gamma β)
  have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hmul
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ β)
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    simpa [Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)
  have hprod_lim : Filter.Tendsto
      (fun n : ℕ ↦ (Real.Gamma β * (Real.GammaSeq β (n + 1))⁻¹) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ β)
      Filter.atTop (nhds 1) := by
    simpa using hshift.mul hratio
  have hquad : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) / (((n : ℝ) + β) * (((n + 1 : ℕ) : ℝ) + β)))
      Filter.atTop (nhds 1) := by
    have hq1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + β))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - β / ((n : ℝ) + β)) Filter.atTop (nhds 1) := by
        have hden_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + β) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop β tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := β)).div_atTop hden_atTop)
      refine h1.congr fun n ↦ ?_
      have hne : (n : ℝ) + β ≠ 0 := by positivity
      field_simp; ring
    have hq2 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + β))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - β / (((n + 1 : ℕ) : ℝ) + β))
          Filter.atTop (nhds 1) := by
        have hden_atTop : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) + β)
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop β
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := β)).div_atTop hden_atTop)
      refine h1.congr fun n ↦ ?_
      have hne : ((n + 1 : ℕ) : ℝ) + β ≠ 0 := by positivity
      field_simp; ring
    have hq12 : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + β)) *
          (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + β)))
        Filter.atTop (nhds 1) := by
      simpa using hq1.mul hq2
    refine hq12.congr fun n ↦ ?_
    rw [div_mul_div_comm]
  have hall_lim : Filter.Tendsto
      (fun n : ℕ ↦ (Real.Gamma β * (Real.GammaSeq β (n + 1))⁻¹) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ β *
        (((n : ℝ) * ((n + 1 : ℕ) : ℝ)) / (((n : ℝ) + β) * (((n + 1 : ℕ) : ℝ) + β))))
      Filter.atTop (nhds 1) := by
    simpa using hprod_lim.mul hquad
  refine hall_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hΓn2 : Real.Gamma ((n + 2 : ℕ) : ℝ) = ((n + 1).factorial : ℝ) := by
    rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (n + 1)
  have hstep1 : Real.Gamma (((n + 1 + 1 : ℕ) : ℝ) + β) =
      (((n + 1 : ℕ) : ℝ) + β) * Real.Gamma (((n + 1 : ℕ) : ℝ) + β) := by
    rw [show (((n + 1 + 1 : ℕ) : ℝ) + β) = (((n + 1 : ℕ) : ℝ) + β) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hstep0 : Real.Gamma (((n + 1 : ℕ) : ℝ) + β) =
      ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β) := by
    rw [show (((n + 1 : ℕ) : ℝ) + β) = ((n : ℝ) + β) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hstep2 : Real.Gamma ((n + 2 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 : ℕ) : ℝ) := by
    rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_add_one hn1_pos.ne']
  dsimp only [Real.GammaSeq]
  rw [prod_add_eq_gamma_div_gamma hβ (n + 1), ← hΓn2, hstep1, hstep0, hstep2,
    Real.div_rpow hn1_pos.le hn_pos.le,
    show (n : ℝ) ^ (1 - β) = (n : ℝ) / (n : ℝ) ^ β by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]]
  have hΓn_ne : Real.Gamma ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn1_pos).ne'
  have hΓnb_ne : Real.Gamma ((n : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrp1 : ((n + 1 : ℕ) : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn1_pos β).ne'
  have hrp0 : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn_pos β).ne'
  have hnb0 : (n : ℝ) + β ≠ 0 := by positivity
  have hnb1 : (((n + 1 : ℕ) : ℝ) + β) ≠ 0 := by positivity
  field_simp [hΓβ.ne', hΓn_ne, hΓnb_ne, hrp1, hrp0, hn1_pos.ne', hn_pos.ne', hnb0, hnb1]

private lemma tendsto_div_one_add_rpow_exp {g : ℝ → ℕ} {μ : ℝ}
    (hg : ∀ᶠ t in Filter.atTop, 1 ≤ g t)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (g t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ (t / (1 + t)) ^ (g t)) Filter.atTop (nhds (Real.exp (-μ))) := by
  have hinv_zero : Filter.Tendsto (fun t : ℝ ↦ 1 / t) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hupper : Filter.Tendsto (fun t : ℝ ↦ (g t : ℝ) / t) Filter.atTop (nhds μ) := hlim
  have h1t : Filter.Tendsto (fun t : ℝ ↦ t / (1 + t)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have : 1 + t ≠ 0 := by linarith
    field_simp; ring
  have hlower : Filter.Tendsto (fun t : ℝ ↦ ((g t : ℝ) / t) * (t / (1 + t)))
      Filter.atTop (nhds μ) := by
    simpa using hupper.mul h1t
  have hlog_lim : Filter.Tendsto (fun t : ℝ ↦ (g t : ℝ) * Real.log (1 + 1 / t))
      Filter.atTop (nhds μ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 : 0 < 1 + 1 / t := by positivity
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      rw [Real.log_inv] at hlog_inv
      have hlow_log : 1 / (1 + t) ≤ Real.log (1 + 1 / t) := by
        have : (1 + 1 / t)⁻¹ - 1 = -(1 / (1 + t)) := by field_simp; ring
        linarith
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hlow_log (Nat.cast_nonneg (g t)))
      field_simp
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hup_log : Real.log (1 + 1 / t) ≤ 1 / t := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / t)]
      refine (mul_le_mul_of_nonneg_left hup_log (Nat.cast_nonneg (g t))).trans_eq ?_
      ring
  have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-((g t : ℝ) * Real.log (1 + 1 / t))))
      Filter.atTop (nhds (Real.exp (-μ))) :=
    (Real.continuous_exp.tendsto (-μ)).comp hlog_lim.neg
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hg] with t ht _
  have h1t_pos : 0 < 1 + t := by linarith
  have hlog_eq : Real.log (t / (1 + t)) = -Real.log (1 + 1 / t) := by
    rw [show t / (1 + t) = (1 + 1 / t)⁻¹ by field_simp; ring, Real.log_inv]
  rw [show -((g t : ℝ) * Real.log (1 + 1 / t)) = (g t : ℝ) * Real.log (t / (1 + t)) by
    rw [hlog_eq]; ring, Real.exp_nat_mul, Real.exp_log (div_pos ht h1t_pos)]

/-- Gamma scaling limit `\eqref{Pmt:stem}` (`main.tex:459`): if $\beta > 0$ and
$m(t) / t \to \mu > 0$ as $t \to \infty$, then
$$t P_{m(t)}(t) \longrightarrow \Phi(\mu) = \frac{\mu^{\beta - 1}}{\Gamma(\beta)} e^{-\mu}.$$ -/
theorem tendsto_mul_immigrationBranchingProb_of_tendsto_div_pos {β : ℝ} (hβ : 0 < β)
    {m : ℝ → ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ t * immigrationBranchingProb β (m t) t)
      Filter.atTop (nhds ((μ ^ (β - 1) / Real.Gamma β) * Real.exp (-μ))) := by
  have hm : ∀ᶠ t in Filter.atTop, 2 ≤ m t := by
    filter_upwards [(tendsto_order.mp hlim).1 (μ / 2) (half_lt_self hμ),
      Filter.eventually_gt_atTop (4 / μ)] with t hdiv ht
    have ht_pos : 0 < t := lt_trans (div_pos (by norm_num) hμ) ht
    have h1 : (μ / 2) * t < (m t : ℝ) := (lt_div_iff₀ ht_pos).mp hdiv
    have h2 : 4 < t * μ := (div_lt_iff₀ hμ).mp ht
    have hgt : ((1 : ℕ) : ℝ) < (m t : ℝ) := by push_cast; linarith
    exact Nat.lt_of_lt_of_le (Nat.cast_lt.mp hgt) (le_refl _)
  have hm_tendsto : Filter.Tendsto (fun t : ℝ ↦ m t - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    filter_upwards [(tendsto_order.mp hlim).1 (μ / 2) (half_lt_self hμ),
      Filter.eventually_gt_atTop ((2 * ((N + 1 : ℕ) : ℝ)) / μ)] with t hdiv ht
    have ht_pos : 0 < t := lt_trans (div_pos (by positivity) hμ) ht
    have h1 : (μ / 2) * t < (m t : ℝ) := (lt_div_iff₀ ht_pos).mp hdiv
    have h2 : 2 * ((N + 1 : ℕ) : ℝ) < t * μ := (div_lt_iff₀ hμ).mp ht
    have h3 : ((N + 1 : ℕ) : ℝ) < (m t : ℝ) := by linarith
    have h4 : N + 1 ≤ m t := Nat.le_of_lt (Nat.cast_lt.mp h3)
    omega
  have hsub_lim : Filter.Tendsto (fun t : ℝ ↦ ((m t - 1 : ℕ) : ℝ) / t) Filter.atTop (nhds μ) := by
    have hinv : Filter.Tendsto (fun t : ℝ ↦ 1 / t) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    simpa using (hlim.sub hinv).congr' <| by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hm] with t ht hmt
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div]
  have hf1 : Filter.Tendsto
      (fun t : ℝ ↦ (Real.Gamma (((m t - 1 : ℕ) : ℝ) + β) /
        Real.Gamma (((m t - 1 + 1 : ℕ) : ℝ))) * ((m t - 1 : ℕ) : ℝ) ^ (1 - β))
      Filter.atTop (nhds 1) :=
    (tendsto_gamma_add_div_gamma_succ_mul_rpow hβ).comp hm_tendsto
  have hf2 : Filter.Tendsto (fun t : ℝ ↦ (((m t - 1 : ℕ) : ℝ) / t) ^ (β - 1))
      Filter.atTop (nhds (μ ^ (β - 1))) :=
    hsub_lim.rpow_const (Or.inl hμ.ne')
  have hf3 : Filter.Tendsto (fun t : ℝ ↦ (t / (1 + t)) ^ (m t - 1))
      Filter.atTop (nhds (Real.exp (-μ))) :=
    tendsto_div_one_add_rpow_exp
      (by filter_upwards [hm] with t hmt; omega) hsub_lim
  have hf4 : Filter.Tendsto (fun t : ℝ ↦ (t / (1 + t)) ^ β) Filter.atTop (nhds 1) := by
    have h1t : Filter.Tendsto (fun t : ℝ ↦ t / (1 + t)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id))
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have : 1 + t ≠ 0 := by linarith
      field_simp; ring
    simpa [Real.one_rpow] using h1t.rpow_const (Or.inl one_ne_zero)
  have hcomb := (((hf1.mul hf2).mul hf3).mul hf4).div_const (Real.Gamma β)
  convert hcomb.congr' ?_ using 1
  · ring
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hm] with t ht hmt
  have h1t_pos : 0 < 1 + t := by linarith
  have hn_pos : (0 : ℝ) < ((m t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : m t = m t - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hm_eq, immigrationBranchingProb_succ]
  have hp1 : ((m t - 1 : ℕ) : ℝ) ^ (1 - β) * (((m t - 1 : ℕ) : ℝ) / t) ^ (β - 1) =
      t ^ (1 - β) := by
    rw [Real.div_rpow hn_pos.le ht.le, show β - 1 = -(1 - β) by ring,
      Real.rpow_neg hn_pos.le, Real.rpow_neg ht.le]
    have hne1 : ((m t - 1 : ℕ) : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hne2 : t ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [hne1, hne2]
  have hp2 : (1 + t) ^ (((m t - 1 : ℕ) : ℝ) + β) =
      (1 + t) ^ (m t - 1) * (1 + t) ^ β := by
    rw [add_comm (((m t - 1 : ℕ) : ℝ)) β, Real.rpow_add h1t_pos, Real.rpow_natCast, mul_comm]
  have hp3 : t ^ (1 - β) * t ^ β = t := by
    calc t ^ (1 - β) * t ^ β = t ^ ((1 - β) + β) := (Real.rpow_add ht (1 - β) β).symm
      _ = t ^ (1 : ℝ) := by congr 1; ring
      _ = t := Real.rpow_one t
  rw [div_pow, Real.div_rpow ht.le h1t_pos.le, hp2]
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h1tb : (1 + t) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1t_pos β).ne'
  have h1tn : (1 + t) ^ (m t - 1) ≠ 0 := pow_ne_zero _ h1t_pos.ne'
  calc (((Real.Gamma (((m t - 1 : ℕ) : ℝ) + β) / Real.Gamma ((m t - 1 + 1 : ℕ) : ℝ)) *
          ((m t - 1 : ℕ) : ℝ) ^ (1 - β)) * (((m t - 1 : ℕ) : ℝ) / t) ^ (β - 1) *
          (t ^ (m t - 1) / (1 + t) ^ (m t - 1)) * (t ^ β / (1 + t) ^ β)) / Real.Gamma β
    _ = (Real.Gamma (((m t - 1 : ℕ) : ℝ) + β) /
          (Real.Gamma ((m t - 1 + 1 : ℕ) : ℝ) * Real.Gamma β)) *
          ((((m t - 1 : ℕ) : ℝ) ^ (1 - β) * (((m t - 1 : ℕ) : ℝ) / t) ^ (β - 1)) * t ^ β) *
          (t ^ (m t - 1) / ((1 + t) ^ (m t - 1) * (1 + t) ^ β)) := by
        field_simp [hΓβ, h1tb, h1tn]
    _ = t * ((Real.Gamma (((m t - 1 : ℕ) : ℝ) + β) /
          (Real.Gamma ((m t - 1 + 1 : ℕ) : ℝ) * Real.Gamma β)) *
          (t ^ (m t - 1) / ((1 + t) ^ (m t - 1) * (1 + t) ^ β))) := by
        rw [hp1, hp3]; ring

/-! ### 5. Integer moments and asymptotic growth `\eqref{m-av-k:stem}` -/

/-- Integer moment $\langle m^k \rangle(t) = \sum_{m \ge 1} m^k P_m(t)$ of critical branching with
stem-cell immigration rate $\beta$. -/
noncomputable def immigrationBranchingMoment (β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * immigrationBranchingProb β (n + 1) t

/-- Explicit series definition of `immigrationBranchingMoment`. -/
theorem immigrationBranchingMoment_def (β : ℝ) (k : ℕ) (t : ℝ) :
    immigrationBranchingMoment β k t =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * immigrationBranchingProb β (n + 1) t := by
  rfl

private def fallingFactorial (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))

private lemma fallingFactorial_zero (x : ℝ) : fallingFactorial x 0 = 1 := by
  simp [fallingFactorial]

private lemma fallingFactorial_succ (x : ℝ) (k : ℕ) :
    fallingFactorial x (k + 1) = fallingFactorial x k * (x - (k : ℝ)) := by
  simp [fallingFactorial, Finset.prod_range_succ]

private lemma fallingFactorial_natCast_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    fallingFactorial (n : ℝ) k = 0 := by
  dsimp [fallingFactorial]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

private lemma fallingFactorial_add_mul_gamma (j k : ℕ) :
    fallingFactorial ((j + k : ℕ) : ℝ) k * Real.Gamma ((j + 1 : ℕ) : ℝ) =
      Real.Gamma ((j + k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp [fallingFactorial_zero]
  | succ r ih =>
    have hff : fallingFactorial ((j + (r + 1) : ℕ) : ℝ) (r + 1) =
        ((j + r + 1 : ℕ) : ℝ) * fallingFactorial ((j + r : ℕ) : ℝ) r := by
      dsimp [fallingFactorial]
      rw [Finset.prod_range_succ' (f := fun i : ℕ ↦ ((j + (r + 1) : ℕ) : ℝ) - (i : ℝ)) (n := r)]
      have h0 : ((j + (r + 1) : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = ((j + r + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have hprod : (∏ i ∈ Finset.range r, (((j + (r + 1) : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ))) =
          ∏ i ∈ Finset.range r, (((j + r : ℕ) : ℝ) - (i : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [h0, hprod, mul_comm]
    have hΓr : Real.Gamma ((j + (r + 1) + 1 : ℕ) : ℝ) =
        ((j + r + 1 : ℕ) : ℝ) * Real.Gamma ((j + r + 1 : ℕ) : ℝ) := by
      rw [show ((j + (r + 1) + 1 : ℕ) : ℝ) = ((j + r + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hff, mul_assoc, ih, hΓr]

private lemma hasSum_fallingFactorial_mul_immigrationBranchingProb {β t : ℝ} (hβ : 0 < β)
    (ht : 0 ≤ t) (k : ℕ) :
    HasSum (fun n : ℕ ↦ fallingFactorial (n : ℝ) k * immigrationBranchingProb β (n + 1) t)
      (t ^ k * (Real.Gamma (β + (k : ℝ)) / Real.Gamma β)) := by
  have h1t : 0 < 1 + t := by linarith
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓβk : Real.Gamma (β + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [← hasSum_nat_add_iff' k]
  rw [Finset.sum_eq_zero (fun i hi ↦ by
    rw [fallingFactorial_natCast_eq_zero_of_lt (Finset.mem_range.mp hi), zero_mul]), sub_zero]
  have hbase :=
    (hasSum_immigrationBranchingProb_succ (β := β + (k : ℝ)) (by positivity) ht).mul_left
      (t ^ k * (Real.Gamma (β + (k : ℝ)) / Real.Gamma β))
  rw [mul_one] at hbase
  refine hbase.congr_fun fun j ↦ ?_
  simp only [immigrationBranchingProb_succ]
  have hΓj1 : Real.Gamma ((j + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓjk1 : Real.Gamma ((j + k + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h1tp : (1 + t) ^ (((j + k : ℕ) : ℝ) + β) ≠ 0 := (Real.rpow_pos_of_pos h1t _).ne'
  have h1tp' : (1 + t) ^ ((j : ℝ) + (β + (k : ℝ))) = (1 + t) ^ (((j + k : ℕ) : ℝ) + β) := by
    congr 1; push_cast; ring
  have hΓ_arg : Real.Gamma ((j : ℝ) + (β + (k : ℝ))) = Real.Gamma (((j + k : ℕ) : ℝ) + β) := by
    congr 1; push_cast; ring
  rw [h1tp', hΓ_arg, pow_add]
  have hff_eq : fallingFactorial ((j + k : ℕ) : ℝ) k =
      Real.Gamma ((j + k + 1 : ℕ) : ℝ) / Real.Gamma ((j + 1 : ℕ) : ℝ) :=
    eq_div_of_mul_eq hΓj1 (fallingFactorial_add_mul_gamma j k)
  rw [hff_eq]
  field_simp [hΓβ, hΓβk, hΓj1, hΓjk1, h1tp]

private lemma exists_coeff_succ_pow_eq_fallingFactorial (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      (x + 1) ^ k = fallingFactorial x k + ∑ r ∈ Finset.range k, c r * fallingFactorial x r := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun x ↦ ?_⟩
    simp [fallingFactorial_zero]
  | succ m ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    let c : ℕ → ℝ := fun j ↦
      (if j = m then (m + 1 : ℝ) + (if 0 < m then c₀ (m - 1) else 0) else 0) +
        (if j < m then c₀ j * ((j + 1 : ℝ)) else 0) +
        (if 1 ≤ j ∧ j < m then c₀ (j - 1) else 0)
    refine ⟨c, fun x ↦ ?_⟩
    have hmul_ff : ∀ r : ℕ,
        (x + 1) * fallingFactorial x r =
          fallingFactorial x (r + 1) + ((r : ℝ) + 1) * fallingFactorial x r := fun r ↦ by
      rw [fallingFactorial_succ]; ring
    have hstep : (x + 1) ^ (m + 1) =
        fallingFactorial x (m + 1) + ((m : ℝ) + 1) * fallingFactorial x m +
          ∑ r ∈ Finset.range m,
            c₀ r * (fallingFactorial x (r + 1) + ((r : ℝ) + 1) * fallingFactorial x r) := by
      rw [pow_succ, hc₀ x, add_mul, Finset.sum_mul, fallingFactorial_succ]
      have hsum : (∑ r ∈ Finset.range m, c₀ r * fallingFactorial x r * (x + 1)) =
          ∑ r ∈ Finset.range m,
            c₀ r * (fallingFactorial x (r + 1) + ((r : ℝ) + 1) * fallingFactorial x r) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [mul_assoc, mul_comm (fallingFactorial x r) (x + 1), hmul_ff]
      rw [hsum]; ring
    rw [hstep]
    rcases m with _ | d
    · simp [c]
    · have hleft :
          ∑ r ∈ Finset.range (d + 1),
            c₀ r * (fallingFactorial x (r + 1) + ((r : ℝ) + 1) * fallingFactorial x r) =
          (∑ j ∈ Finset.range d, c₀ j * fallingFactorial x (j + 1)) +
            c₀ d * fallingFactorial x (d + 1) +
            (c₀ 0 * ((0 : ℝ) + 1) * fallingFactorial x 0 +
              ∑ j ∈ Finset.range d, c₀ (j + 1) * (((j + 1 : ℕ) : ℝ) + 1) *
                fallingFactorial x (j + 1)) := by
        calc ∑ r ∈ Finset.range (d + 1),
              c₀ r * (fallingFactorial x (r + 1) + ((r : ℝ) + 1) * fallingFactorial x r)
          _ = (∑ r ∈ Finset.range (d + 1), c₀ r * fallingFactorial x (r + 1)) +
                ∑ r ∈ Finset.range (d + 1), c₀ r * (((r : ℝ) + 1) * fallingFactorial x r) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ((∑ j ∈ Finset.range d, c₀ j * fallingFactorial x (j + 1)) +
                c₀ d * fallingFactorial x (d + 1)) +
                (c₀ 0 * ((0 : ℝ) + 1) * fallingFactorial x 0 +
                  ∑ j ∈ Finset.range d, c₀ (j + 1) * (((j + 1 : ℕ) : ℝ) + 1) *
                    fallingFactorial x (j + 1)) := by
              rw [Finset.sum_range_succ (fun r ↦ c₀ r * fallingFactorial x (r + 1)) d,
                Finset.sum_range_succ'
                  (f := fun r : ℕ ↦ c₀ r * (((r : ℝ) + 1) * fallingFactorial x r)) (n := d)]
              simp only [Nat.cast_zero, zero_add, mul_assoc]
              ring
      have hright :
          ∑ r ∈ Finset.range (d + 2), c r * fallingFactorial x r =
            c 0 * fallingFactorial x 0 +
              (∑ j ∈ Finset.range d, c (j + 1) * fallingFactorial x (j + 1)) +
              c (d + 1) * fallingFactorial x (d + 1) := by
        rw [Finset.sum_range_succ (fun r ↦ c r * fallingFactorial x r) (d + 1),
          Finset.sum_range_succ' (f := fun r : ℕ ↦ c r * fallingFactorial x r) (n := d)]
        ring
      have htail :
          (∑ j ∈ Finset.range d, c (j + 1) * fallingFactorial x (j + 1)) =
            (∑ j ∈ Finset.range d, c₀ j * fallingFactorial x (j + 1)) +
              ∑ j ∈ Finset.range d, c₀ (j + 1) * (((j + 1 : ℕ) : ℝ) + 1) *
                fallingFactorial x (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have h1 : j + 1 ≠ d + 1 := by omega
        have h2 : j + 1 < d + 1 := by omega
        have h3 : 1 ≤ j + 1 ∧ j + 1 < d + 1 := ⟨by omega, by omega⟩
        dsimp only [c]
        simp only [h1, ↓reduceIte, h2, h3, and_self, Nat.add_sub_cancel, zero_add]
        ring
      rw [hleft, hright, htail]
      have hc0 : c 0 = c₀ 0 * ((0 : ℝ) + 1) := by
        dsimp only [c]
        simp
      have hcd1 : c (d + 1) = ((d + 1 : ℕ) : ℝ) + 1 + c₀ d := by
        dsimp only [c]
        simp only [↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel, lt_self_iff_false,
          and_false, add_zero]
      rw [hc0, hcd1]
      push_cast; ring

/-- Summability of the $k$-th moment series $\sum_{n \ge 0} (n + 1)^k P_{n + 1}(t)$ for all
$\beta > 0$, $t \ge 0$, and $k \in \mathbb{N}$. -/
theorem summable_pow_mul_immigrationBranchingProb_succ {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * immigrationBranchingProb β (n + 1) t) := by
  obtain ⟨c, hc⟩ := exists_coeff_succ_pow_eq_fallingFactorial k
  have h1 := (hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht k).summable
  have h2 : Summable (fun n : ℕ ↦
      (∑ r ∈ Finset.range k, c r * fallingFactorial (n : ℝ) r) *
        immigrationBranchingProb β (n + 1) t) := by
    have hrewrite : (fun n : ℕ ↦
        (∑ r ∈ Finset.range k, c r * fallingFactorial (n : ℝ) r) *
          immigrationBranchingProb β (n + 1) t) =
        fun n : ℕ ↦ ∑ r ∈ Finset.range k,
          c r * (fallingFactorial (n : ℝ) r * immigrationBranchingProb β (n + 1) t) := by
      ext n; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrewrite]
    exact summable_sum fun r _ ↦
      ((hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht r).summable).mul_left (c r)
  refine (h1.add h2).congr fun n ↦ ?_
  have hcast : ((n + 1 : ℕ) : ℝ) ^ k = ((n : ℝ) + 1) ^ k := by push_cast; ring
  rw [hcast, hc (n : ℝ), add_mul]

/-- Exact first moment (mean total population) $\langle m^1 \rangle(t) = 1 + \beta t$ for
$\beta > 0$ and $t \ge 0$ (`main.tex:215`). -/
theorem immigrationBranchingMoment_one {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    immigrationBranchingMoment β 1 t = 1 + β * t := by
  have hff1 : (∑' n : ℕ, fallingFactorial (n : ℝ) 1 * immigrationBranchingProb β (n + 1) t) =
      β * t := by
    rw [(hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht 1).tsum_eq]
    have hΓ : Real.Gamma (β + (1 : ℝ)) / Real.Gamma β = β := by
      rw [Real.Gamma_add_one hβ.ne']
      exact mul_div_cancel_right₀ β (Real.Gamma_pos_of_pos hβ).ne'
    simp [hΓ, mul_comm]
  have h0 : (∑' n : ℕ, immigrationBranchingProb β (n + 1) t) = 1 :=
    (hasSum_immigrationBranchingProb_succ hβ ht).tsum_eq
  have hdecomp : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 1 * immigrationBranchingProb β (n + 1) t) =
      fun n : ℕ ↦ fallingFactorial (n : ℝ) 1 * immigrationBranchingProb β (n + 1) t +
        immigrationBranchingProb β (n + 1) t := by
    ext n; simp [fallingFactorial]; ring
  rw [immigrationBranchingMoment_def, hdecomp,
    ((hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht 1).summable).tsum_add
      (summable_immigrationBranchingProb_succ hβ ht),
    hff1, h0]
  ring

/-- Average number of mortal progenitor cells $\sum_{n \ge 0} n P_{n + 1}(t) = \beta t$ for
$\beta > 0$ and $t \ge 0$ (`main.tex:214-215`). -/
theorem tsum_sub_one_mul_immigrationBranchingProb {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (∑' n : ℕ, (n : ℝ) * immigrationBranchingProb β (n + 1) t) = β * t := by
  have hff1 := (hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht 1).tsum_eq
  have hΓ : Real.Gamma (β + (1 : ℝ)) / Real.Gamma β = β := by
    rw [Real.Gamma_add_one hβ.ne']
    exact mul_div_cancel_right₀ β (Real.Gamma_pos_of_pos hβ).ne'
  have hfun : (fun n : ℕ ↦ (n : ℝ) * immigrationBranchingProb β (n + 1) t) =
      fun n : ℕ ↦ fallingFactorial (n : ℝ) 1 * immigrationBranchingProb β (n + 1) t := by
    ext n; simp [fallingFactorial]
  rw [hfun, hff1]
  simp [hΓ, mul_comm]

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t : ℝ ↦ ∑ a ∈ s, f a t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Asymptotic growth of the $k$-th integer moment `\eqref{m-av-k:stem}` (`main.tex:464`): for every
$\beta > 0$ and $k \in \mathbb{N}$,
$$\frac{\langle m^k \rangle(t)}{t^k} \longrightarrow \frac{\Gamma(\beta + k)}{\Gamma(\beta)}
  \quad \text{as } t \to \infty.$$ -/
theorem tendsto_immigrationBranchingMoment_div_pow_atTop {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ immigrationBranchingMoment β k t / t ^ k)
      Filter.atTop (nhds (Real.Gamma (β + (k : ℝ)) / Real.Gamma β)) := by
  obtain ⟨c, hc⟩ := exists_coeff_succ_pow_eq_fallingFactorial k
  have hrem : Filter.Tendsto
      (fun t : ℝ ↦ (∑ r ∈ Finset.range k,
        c r * (t ^ r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β))) / t ^ k)
      Filter.atTop (nhds 0) := by
    have hsum_fn : (fun t : ℝ ↦ (∑ r ∈ Finset.range k,
          c r * (t ^ r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β))) / t ^ k) =
        fun t : ℝ ↦ ∑ r ∈ Finset.range k,
          (c r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β)) * (t ^ r / t ^ k) := by
      ext t; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_fn]
    refine tendsto_finset_sum_zero (Finset.range k) _ fun r hr ↦ ?_
    have hrk : r < k := Finset.mem_range.mp hr
    have hpow_zero : Filter.Tendsto (fun t : ℝ ↦ t ^ r / t ^ k) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (k - r)) Filter.atTop (nhds 0) := by
        simpa [zero_pow (by omega : k - r ≠ 0)] using
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (k - r)
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hsplit : k = r + (k - r) := (Nat.add_sub_of_le hrk.le).symm
      rw [hsplit, pow_add, inv_pow, div_eq_mul_inv, mul_inv]
      have htr : t ^ r ≠ 0 := pow_ne_zero r ht.ne'
      field_simp [htr]
      congr 1
      exact (Nat.add_sub_cancel_left r (k - r)).symm
    have hmul0 : Filter.Tendsto
        (fun t : ℝ ↦ (c r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β)) * (t ^ r / t ^ k))
        Filter.atTop
        (nhds ((c r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β)) * 0)) :=
      Filter.Tendsto.const_mul (c r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β)) hpow_zero
    rwa [mul_zero] at hmul0
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ Real.Gamma (β + (k : ℝ)) / Real.Gamma β +
        (∑ r ∈ Finset.range k,
          c r * (t ^ r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β))) / t ^ k)
      Filter.atTop (nhds (Real.Gamma (β + (k : ℝ)) / Real.Gamma β)) := by
    simpa using tendsto_const_nhds.add hrem
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
  have hsum_eq : immigrationBranchingMoment β k t =
      t ^ k * (Real.Gamma (β + (k : ℝ)) / Real.Gamma β) +
        ∑ r ∈ Finset.range k,
          c r * (t ^ r * (Real.Gamma (β + (r : ℝ)) / Real.Gamma β)) := by
    have h1 := (hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht.le k).summable
    have h2 : Summable (fun n : ℕ ↦
        ∑ r ∈ Finset.range k,
          c r * (fallingFactorial (n : ℝ) r * immigrationBranchingProb β (n + 1) t)) :=
      summable_sum fun r _ ↦
        ((hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht.le r).summable).mul_left (c r)
    have hdecomp : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * immigrationBranchingProb β (n + 1) t) =
        fun n : ℕ ↦ fallingFactorial (n : ℝ) k * immigrationBranchingProb β (n + 1) t +
          ∑ r ∈ Finset.range k,
            c r * (fallingFactorial (n : ℝ) r * immigrationBranchingProb β (n + 1) t) := by
      ext n
      have hcast : ((n + 1 : ℕ) : ℝ) ^ k = ((n : ℝ) + 1) ^ k := by push_cast; ring
      rw [hcast, hc (n : ℝ), add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [immigrationBranchingMoment_def, hdecomp, h1.tsum_add h2,
      (hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht.le k).tsum_eq,
      Summable.tsum_finsetSum fun r _ ↦
        ((hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht.le r).summable).mul_left (c r)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsum_mul_left,
      (hasSum_fallingFactorial_mul_immigrationBranchingProb hβ ht.le r).tsum_eq]
  rw [hsum_eq, add_div, mul_div_cancel_left₀ _ htk]

end Papers.arxiv_2101_04498

end
