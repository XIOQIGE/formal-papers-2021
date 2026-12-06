module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.DefiniteAsymptotics
public import Papers.arxiv_2107_14536.IndefiniteAsymptotics
public import Papers.arxiv_2107_14536.MinorArcCounterexample
public import Papers.arxiv_2107_14536.RestrictionEstimate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Theorems and Joint Non-Vacuity (`arXiv:2107.14536v1`)

Unified entry module re-exporting all five main theorems (**Theorems 1.1–1.5**) and supporting
section theorems/lemmas (**Theorem 3.1**, **Theorem 3.4**, **Corollary 3.5**, **Lemmas 2.1, 3.2,
3.3, 4.1–4.3, 5.1, 6.1, 8.1**, and the two source-errata refutations) for Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, under
standard Lean axioms:

- **Theorem 1.1** (`\label{thm2.1.1}`): `diophantineBoxCount_asymptotic`, `exists_fracPoly_abs_lt`,
  `infinite_fracPoly_abs_lt` (`IndefiniteAsymptotics.lean`).
- **Theorem 1.2** (`\label{thm2.1.2}`): `inhomogBoxCount_asymptotic`,
  `exists_inhomog_fracPoly_abs_lt`, `infinite_inhomog_fracPoly_abs_lt`
  (`IndefiniteAsymptotics.lean`).
- **Theorem 1.3** (`\label{thm2.1.3}`): `definiteRepCount_asymptotic`,
  `tendsto_definiteRepCount_div_rpow`, `exists_definite_fracPoly_abs_lt`
  (`DefiniteAsymptotics.lean`).
- **Theorem 1.4** (`\label{thm2.1.4}`), **Theorem 3.1** (`\label{thm2.3.1}`), **Theorem 3.4**
  (`\label{thm2.3.4}`), and **Corollary 3.5** (`\label{cor2.3.5}`):
  `vinogradovCount_critical_or_supercritical_le`, `vinogradovCount_supercritical_le`,
  `fracExpSum_meanValue_le`, `fracExpSum_intervalIntegral_meanValue_le`,
  `fracExpSum_meanValue_le_zero_eps`, `fracExpSum_intervalIntegral_meanValue_le_zero_eps`,
  `fracExpSum_meanValue_dichotomy`, `scaled_fracExpSum_intervalIntegral_meanValue_le`,
  `scaled_fracExpSum_intervalIntegral_meanValue_le_zero_eps` (`MeanValueBounds.lean`,
  `SupercriticalVinogradov.lean`, and this module).
- **Theorem 1.5** (`\label{thm2.1.5}`): `weightedFracExpSum_restriction_le` and
  `exists_inhomogBoxCount_one_le` (`RestrictionEstimate.lean`).
- **Joint non-vacuity**: `joint_nonvacuity_witness_five_halves` simultaneously verifies every
  hypothesis of Theorems 1.1–1.5, Theorem 3.1, Theorem 3.4, Corollary 3.5, and both concrete
  erratum refutations at $\theta = 5/2$, $\tau = 1/2$, $s = 43$, $s' = 86$, $k = 6$,
  $t \in \{21, 22\}$, $L = 1$, together with explicit positive-integer witnesses.

## Main declarations

- `Papers.arxiv_2107_14536.dyadicFracExpSum_intervalIntegral_meanValue_le`
- `Papers.arxiv_2107_14536.fracExpSum_intervalIntegral_meanValue_le`
- `Papers.arxiv_2107_14536.scaled_fracExpSum_intervalIntegral_meanValue_le`
- `Papers.arxiv_2107_14536.fracExpSum_meanValue_dichotomy`
- `Papers.arxiv_2107_14536.joint_nonvacuity_witness_five_halves`

## Source correspondence

- `main.tex` (`\label{thm2.1.1}`–`\label{thm2.1.5}`,
  `\label{thm2.3.1}`, `\label{thm2.3.4}`, `\label{cor2.3.5}`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Filter Set
open scoped BigOperators Topology

/-! ### Interval-integral forms of Theorems 1.4, 3.4, and Corollary 3.5 (`ε > 0`) -/

/-- Interval-integral form of `dyadicFracExpSum_meanValue_le` (**Theorem 3.4** for $g$,
$\varepsilon > 0$ case). -/
theorem dyadicFracExpSum_intervalIntegral_meanValue_le {θ : ℝ} {t : ℕ} {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in (-κ)..κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  obtain ⟨C, hC, hbd⟩ := dyadicFracExpSum_meanValue_le hθ hθ_nint ht hε
  refine ⟨C, hC, fun {P κ} hP hκ ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκ

/-- Interval-integral form of `fracExpSum_meanValue_le` (**Theorem 1.4**, `\label{thm2.1.4}`,
$\varepsilon > 0$ case): for non-integral $\theta > 2$,
$2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, and $\varepsilon > 0$,
$\int_{-\kappa}^\kappa |f(\alpha; P)|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \varepsilon}$
uniformly for $P \ge 1$ and $\kappa \ge 1$. -/
theorem fracExpSum_intervalIntegral_meanValue_le {θ : ℝ} {t : ℕ} {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  obtain ⟨C, hC, hbd⟩ := fracExpSum_meanValue_le hθ hθ_nint ht hε
  refine ⟨C, hC, fun {P κ} hP hκ ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκ

/-- Interval-integral form of `scaled_fracExpSum_meanValue_le` (**Corollary 3.5**,
`\label{cor2.3.5}`): for any fixed real $\lambda$, non-integral $\theta > 2$,
$2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, and $\varepsilon > 0$,
$\int_{-\kappa}^\kappa |f(\lambda\alpha; P)|^{2t}\,d\alpha \le C \kappa
P^{2t - \theta + \varepsilon}$ uniformly for $P \ge 1$ and $\kappa |\lambda| \ge 1$. -/
theorem scaled_fracExpSum_intervalIntegral_meanValue_le {θ : ℝ} {t : ℕ} (lam : ℝ) {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |lam| →
      ∫ α in (-κ)..κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  obtain ⟨C, hC, hbd⟩ := scaled_fracExpSum_meanValue_le lam hθ hθ_nint ht hε
  refine ⟨C, hC, fun {P κ} hP hκlam ↦ ?_⟩
  have hκ_pos : 0 < κ := by
    by_contra! hle
    have hle0 : κ * |lam| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (abs_nonneg lam)
    linarith
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hbd hP hκlam

/-- Complete **Theorem 1.4** (`\label{thm2.1.4}`), pairing both the critical-or-supercritical
$\varepsilon > 0$ bound for $2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$
and the $\varepsilon = 0$ bound when $2t > (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor
+ 2)$. -/
theorem fracExpSum_meanValue_dichotomy {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (t : ℕ) :
    ((⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t → ∀ {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
          C * κ * P ^ ((2 * t : ℝ) - θ + ε)) ∧
    ((⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * t →
      ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
          C * κ * P ^ ((2 * t : ℝ) - θ)) :=
  ⟨fun ht {_ε} hε ↦ fracExpSum_intervalIntegral_meanValue_le hθ hθ_nint ht hε,
   fun ht ↦ fracExpSum_intervalIntegral_meanValue_le_zero_eps hθ hθ_nint ht⟩

/-! ### Joint non-vacuity and concrete domain witnesses -/

private lemma five_halves_ne_int (n : ℤ) : (5 / 2 : ℝ) ≠ (n : ℝ) := by
  intro heq
  have hr : (5 : ℝ) = 2 * (n : ℝ) := by linarith
  have hz : (5 : ℤ) = 2 * n := by exact_mod_cast hr
  omega

private lemma rpow_sq_five_halves (m : ℕ) :
    ((m ^ 2 : ℕ) : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) ^ (5 : ℕ) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num [Real.rpow_natCast]

private lemma fracPoly_five_halves_hom_witness :
    let lamIndef : Fin 43 → ℝ := fun i ↦ if i.val < 22 then 1 else -1
    let xHom : Fin 43 → ℕ := fun i ↦
      if i.val = 0 then 16
      else if i.val < 7 then 4
      else if i.val < 22 then 1
      else if i.val < 27 then 9
      else 1
    (∀ i, 1 ≤ xHom i) ∧ (∀ i, xHom i ≤ 16) ∧
      fracPoly (5 / 2) lamIndef xHom = 0 := by
  intro lamIndef xHom
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp [xHom]; split_ifs <;> omega
  · dsimp [xHom]; split_ifs <;> omega
  · let wZ : Fin 43 → ℤ := fun i ↦
      if i.val = 0 then 1024
      else if i.val < 7 then 32
      else if i.val < 22 then 1
      else if i.val < 27 then -243
      else -1
    have hsumZ : (∑ i : Fin 43, wZ i) = 0 := by decide
    have hsumR : (∑ i : Fin 43, (wZ i : ℝ)) = 0 := by exact_mod_cast hsumZ
    rw [fracPoly_def, ← hsumR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [lamIndef, xHom, wZ]
    have h16 : (16 : ℝ) ^ (5 / 2 : ℝ) = 1024 := by
      simpa using (rpow_sq_five_halves 4).trans (by norm_num)
    have h9 : (9 : ℝ) ^ (5 / 2 : ℝ) = 243 := by
      simpa using (rpow_sq_five_halves 3).trans (by norm_num)
    have h4 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
      simpa using (rpow_sq_five_halves 2).trans (by norm_num)
    have h1 : (1 : ℝ) ^ (5 / 2 : ℝ) = 1 := Real.one_rpow _
    split_ifs <;> first | omega | simp_all

private lemma fracPoly_five_halves_inhom_witness :
    let lamIndef : Fin 43 → ℝ := fun i ↦ if i.val < 22 then 1 else -1
    fracPoly (5 / 2) lamIndef (fun _ ↦ 1) = 1 := by
  intro lamIndef
  let wZ : Fin 43 → ℤ := fun i ↦ if i.val < 22 then 1 else -1
  have hsumZ : (∑ i : Fin 43, wZ i) = 1 := by decide
  have hsumR : (∑ i : Fin 43, (wZ i : ℝ)) = 1 := by exact_mod_cast hsumZ
  rw [fracPoly_def, ← hsumR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [lamIndef, wZ]
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  split_ifs <;> norm_num

private lemma fracPoly_five_halves_def_witness :
    fracPoly (5 / 2) (fun _ : Fin 43 ↦ (1 : ℝ)) (fun _ ↦ 1) = 43 := by
  rw [fracPoly_def]
  simp

/-- Joint non-vacuity and concrete domain instantiation for **Theorems 1.1–1.5**, **Theorem 3.1**,
**Theorem 3.4**, **Corollary 3.5**, and both concrete source-erratum refutations at
$\theta = 5/2$, $\tau = 1/2$, $s = 43$, $s' = 86$, $k = 6$, $t_{\mathrm{crit}} = 21$,
$t_{\mathrm{sup}} = 22$, and $L = 1$.

Exhibits genuine non-degenerate indefinite (`lamIndef`, mixed $\pm 1$) and positive-definite
(`lamDef`, all $1$) forms satisfying all theorem hypotheses simultaneously, together with explicit
nontrivial positive-integer solution counts (`1 ≤ diophantineBoxCount`, `1 ≤ inhomogBoxCount`,
`1 ≤ definiteRepCount`), positive leading constants, and a nontrivial nonzero restriction weight. -/
theorem joint_nonvacuity_witness_five_halves :
    let θ : ℝ := 5 / 2
    let τ : ℝ := 1 / 2
    let lamIndef : Fin 43 → ℝ := fun i ↦ if i.val < 22 then 1 else -1
    let lamDef : Fin 43 → ℝ := fun _ ↦ 1
    let aSeq : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    -- Theorem 1.1 (homogeneous indefinite box count + explicit nontrivial witness)
    (0 < singularIntegralFactor θ lamIndef ∧
      Tendsto (fun P : ℝ ↦ (diophantineBoxCount θ lamIndef τ P : ℝ) / P ^ ((43 : ℝ) - θ))
        atTop (𝓝 (2 * τ * singularIntegralFactor θ lamIndef)) ∧
      1 ≤ diophantineBoxCount θ lamIndef τ 16) ∧
    -- Theorem 1.2 (inhomogeneous indefinite box count at L = 1 + explicit witness)
    (Tendsto (fun P : ℝ ↦ (inhomogBoxCount θ lamIndef 1 τ P : ℝ) / P ^ ((43 : ℝ) - θ))
        atTop (𝓝 (2 * τ * singularIntegralFactor θ lamIndef)) ∧
      1 ≤ inhomogBoxCount θ lamIndef 1 τ 1) ∧
    -- Theorem 1.3 (positive-definite representation count + explicit witness at ν = 43)
    (0 < 2 * (∏ i : Fin 43, lamDef i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ 43 / Real.Gamma ((43 : ℝ) / θ)) * τ ∧
      Tendsto (fun ν : ℝ ↦ (definiteRepCount θ lamDef τ ν : ℝ) / ν ^ ((43 : ℝ) / θ - 1))
        atTop (𝓝 (2 * (∏ i : Fin 43, lamDef i) ^ (-(1 / θ)) *
          (Real.Gamma (1 + 1 / θ) ^ 43 / Real.Gamma ((43 : ℝ) / θ)) * τ)) ∧
      1 ≤ definiteRepCount θ lamDef τ 43) ∧
    -- Theorem 3.1, Theorem 1.4 / 3.4, Corollary 3.5 (t = 21 critical, ε = 1/10)
    ((∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
        (MeasureTheory.vinogradovCount 21 6 ⌊P⌋₊ : ℝ) ≤
          C * (P ^ ((21 : ℝ) + 1 / 10) + P ^ (2 * (21 : ℝ) - ((6 * 7 : ℕ) : ℝ) / 2))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * 21) ≤
          C * κ * P ^ ((2 * 21 : ℝ) - θ + 1 / 10)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |(1 : ℝ)| →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P (1 * α)‖ ^ (2 * 21) ≤
          C * κ * P ^ ((2 * 21 : ℝ) - θ + 1 / 10))) ∧
    -- Strictly supercritical ε = 0 bounds (t = 22)
    ((∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P α‖ ^ (2 * 22) ≤ C * κ * P ^ ((2 * 22 : ℝ) - θ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |(1 : ℝ)| →
        ∫ α in (-κ)..κ, ‖fracExpSum θ P (1 * α)‖ ^ (2 * 22) ≤
          C * κ * P ^ ((2 * 22 : ℝ) - θ))) ∧
    -- Theorem 1.5 (s' = 86 restriction estimate + nontrivial nonzero L^2 weight)
    ((∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) {P : ℝ}, 1 ≤ P →
        ∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * 86) * fejerSincKernel α ≤
          C * P ^ ((86 : ℝ) - θ) * (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ ^ 2) ^ 86) ∧
      (∑ x ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, ‖aSeq x‖ ^ 2) = 1) ∧
    -- Concrete refutations of literal (4.3) and (6.9)
    ((¬ ∃ C : ℝ, ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcsPos θ P,
        ‖fracExpSum θ P (1 * α)‖ ≤ C * P ^ (1 - arcDelta0 θ + 1 / 160)) ∧
      (¬ ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ βtilde : ℝ, |βtilde| < P ^ (-θ) →
        |truncatedSingularSlice θ (fun i : Fin 6 ↦ if i = 0 then 1 else -1) βtilde -
          truncatedSingularSlice θ (fun i : Fin 6 ↦ if i = 0 then 1 else -1) 0| ≤
          C * P ^ (-θ))) := by
  intro θ τ lamIndef lamDef aSeq
  have hθ : 2 < θ := by norm_num [θ]
  have hθ1 : 1 ≤ θ := by norm_num [θ]
  have hfl : ⌊2 * θ⌋₊ = 5 := by
    rw [show (2 : ℝ) * θ = ((5 : ℕ) : ℝ) by norm_num [θ], Nat.floor_natCast]
  have hs43 : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ 43 := by rw [hfl]
  have hs86 : 2 * ((⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2)) + 2 ≤ 86 := by rw [hfl]
  have hcrit : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * 21 := by rw [hfl]
  have hsup : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) < 2 * 22 := by rw [hfl]; decide
  have hlamIndef : ∀ i : Fin 43, lamIndef i ≠ 0 := fun i ↦ by
    dsimp [lamIndef]; split_ifs <;> norm_num
  have hsig : ∃ i j : Fin 43, 0 < lamIndef i ∧ lamIndef j < 0 :=
    ⟨⟨0, by decide⟩, ⟨22, by decide⟩, by norm_num [lamIndef], by norm_num [lamIndef]⟩
  have hlamDef : ∀ i : Fin 43, 0 < lamDef i := fun _ ↦ one_pos
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hτ_mem : τ ∈ Set.Ioc 0 1 := ⟨by norm_num [τ], by norm_num [τ]⟩
  obtain ⟨hΩ, htend_hom⟩ :=
    diophantineBoxCount_asymptotic hθ five_halves_ne_int hs43 hlamIndef hsig hτ_pos
  obtain ⟨_, htend_inhom⟩ :=
    inhomogBoxCount_asymptotic hθ five_halves_ne_int hs43 hlamIndef hsig hτ_pos 1
  obtain ⟨hK_pos, htend_def⟩ :=
    definiteRepCount_asymptotic hθ five_halves_ne_int hs43 hlamDef hτ_mem
  have hhom_cnt : 1 ≤ diophantineBoxCount θ lamIndef τ 16 := by
    let xHom : Fin 43 → ℕ := fun i ↦
      if i.val = 0 then 16
      else if i.val < 7 then 4
      else if i.val < 22 then 1
      else if i.val < 27 then 9
      else 1
    obtain ⟨hx1, hx16, hzero⟩ := fracPoly_five_halves_hom_witness
    suffices h : 0 < diophantineBoxCount θ lamIndef τ 16 from h
    rw [diophantineBoxCount_def, Finset.card_pos]
    refine ⟨xHom, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩⟩
    · rw [Finset.mem_Icc, show ⌊(16 : ℝ)⌋₊ = 16 by norm_num]
      exact ⟨hx1 i, hx16 i⟩
    · simp only [θ, τ] at hzero ⊢; rw [hzero, abs_zero]; norm_num
  have hinhom_cnt : 1 ≤ inhomogBoxCount θ lamIndef 1 τ 1 := by
    have hone := fracPoly_five_halves_inhom_witness
    suffices h : 0 < inhomogBoxCount θ lamIndef 1 τ 1 from h
    rw [inhomogBoxCount_def, Finset.card_pos]
    refine ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ ?_, ?_⟩⟩
    · rw [mem_Icc_one_floor_iff]; norm_num
    · simp only [θ, τ] at hone ⊢; rw [hone, sub_self, abs_zero]; norm_num
  have hdef_cnt : 1 ≤ definiteRepCount θ lamDef τ 43 := by
    suffices h : 0 < definiteRepCount θ lamDef τ 43 from h
    rw [definiteRepCount_eq_inhomogBoxCount hθ1 hlamDef hτ_pos (by norm_num [τ]),
      inhomogBoxCount_def, Finset.card_pos]
    refine ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ ?_, ?_⟩⟩
    · rw [mem_Icc_one_floor_iff]
      refine ⟨by norm_num, ?_⟩
      rw [definiteCutoffP_def]
      have hsum_nn : 0 ≤ ∑ i : Fin 43, (lamDef i) ^ (-(1 / θ)) :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlamDef i).le _
      have hrpow_ge1 : 1 ≤ (43 : ℝ) ^ (1 / θ) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
    · have h43 : fracPoly θ lamDef (fun _ ↦ 1) = 43 := fracPoly_five_halves_def_witness
      rw [h43, sub_self, abs_zero]; exact hτ_pos
  have haSeq_sum : (∑ x ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, ‖aSeq x‖ ^ 2) = 1 := by
    have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hfl1, Finset.Icc_self, Finset.sum_singleton]
    simp [aSeq]
  refine ⟨⟨hΩ, htend_hom, hhom_cnt⟩, ⟨htend_inhom, hinhom_cnt⟩,
    ⟨hK_pos, htend_def, hdef_cnt⟩,
    ⟨vinogradovCount_critical_or_supercritical_le (k := 6) (t := 21)
        (by decide) (by decide) (ε := 1 / 10) (by norm_num),
      fracExpSum_intervalIntegral_meanValue_le hθ five_halves_ne_int hcrit (by norm_num),
      scaled_fracExpSum_intervalIntegral_meanValue_le 1 hθ five_halves_ne_int hcrit (by norm_num)⟩,
    ⟨fracExpSum_intervalIntegral_meanValue_le_zero_eps hθ five_halves_ne_int hsup,
      scaled_fracExpSum_intervalIntegral_meanValue_le_zero_eps 1 hθ five_halves_ne_int hsup⟩,
    ⟨weightedFracExpSum_restriction_le hθ five_halves_ne_int hs86, haSeq_sum⟩,
    ⟨not_fracExpSum_minorArcs_delta0_bound_five_halves,
      truncatedSingularSlice_counterexample_concrete.2⟩⟩

end Papers.arxiv_2107_14536
