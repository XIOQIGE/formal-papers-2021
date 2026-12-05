/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hyunseok Lee,
   Seong Ho Park, Jongkyum Kwon, "A study on properties of degenerate and zero-truncated
   degenerate Poisson random variables", arXiv:2106.13481, https://arxiv.org/abs/2106.13481.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Zero.Truncation
public import Papers.arxiv_2106_13481.DegeneratePoissonMoments

/-!
# Zero-Truncated Degenerate Poisson Random Variables and Their Moments (Section 3)

This module formalizes the zero-truncated degenerate Poisson distribution
$\mathrm{Poi}_\lambda^*(\alpha)$ (equation `(28)`), its characterization as the conditional
law `(degeneratePoissonMeasure lam α h)[|{0}ᶜ]`, and **Corollary 8**, **Theorem 9**,
**Theorem 10**, and **Theorem 11** from Section 3 of `arXiv:2106.13481`:

- `zeroTruncDegeneratePoissonPMF` and `zeroTruncDegeneratePoissonMeasure`: the probability
  mass function $p(k) = \frac{1}{e_\lambda(\alpha) - 1} \frac{\alpha^k}{k!} (1)_{k,\lambda}$
  (`k ≥ 1`, `p(0) = 0`) and its induced probability measure on `ℕ`.
- `zeroTruncDegeneratePoissonMeasure_eq_cond`: exact identification with the zero-truncated
  conditional law `(degeneratePoissonMeasure lam α h)[|{0}ᶜ]`.
- `expectation_ascFactorial_eq_zeroTruncDegLahBellPoly` &
  `expectation_choose_add_sub_one_eq_zeroTruncDegLahBellPoly` (**Corollary 8**):
  $\mathbb{E}[\langle X \rangle_n] = B_{n,\lambda}^{(L,0)}(\alpha)$ and
  $\mathbb{E}\!\left[\binom{X+n-1}{n}\right] = \frac{1}{n!} B_{n,\lambda}^{(L,0)}(\alpha)$.
- `expectation_descFactorial_eq_zeroTrunc` (**Theorem 9**):
  for $n \ge 1$,
  $\mathbb{E}[(X)_n] = \frac{\alpha^n (1)_{n,\lambda}}{1 - e_\lambda^{-1}(\alpha)}
  \frac{1}{(1 + \lambda\alpha)^n}$.
- `expectation_degDescFactorial_eq_zeroTrunc` (**Theorem 10**):
  for $n \ge 1$,
  $\mathbb{E}[(X)_{n,\lambda}] = \frac{1}{1 - e_\lambda^{-1}(\alpha)}
  \mathrm{Bel}_{n,\lambda}(\alpha)$.
- `expectation_descFactorial_eq_sum_zeroTrunc` (**Theorem 11**):
  for $n \ge 1$,
  $\mathbb{E}[(X)_n] = \frac{1}{1 - e_\lambda^{-1}(\alpha)}
  \sum_{k=1}^n \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(n, k)$.
-/

public section

open MeasureTheory ProbabilityTheory ENNReal NNReal
open scoped Nat

namespace Papers.arxiv_2106_13481

/-! ### The zero-truncated degenerate Poisson distribution `Poi_λ*(α)` -/

/-- The probability mass function
$p(k) = \frac{1}{e_\lambda(\alpha) - 1} \frac{\alpha^k}{k!} (1)_{k,\lambda}$ (`k ≥ 1`, `p(0) = 0`)
of the zero-truncated degenerate Poisson distribution $\mathrm{Poi}_\lambda^*(\alpha)$ from
equation `(28)` of `arXiv:2106.13481`. -/
noncomputable def zeroTruncDegeneratePoissonPMF (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) : PMF ℕ := by
  refine ⟨fun k : ℕ =>
      if k = 0 then 0 else
        ENNReal.ofReal ((degExpOne lam α - 1)⁻¹ *
          (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))), ?_⟩
  have hsub_pos : 0 < degExpOne lam α - 1 := sub_pos.mpr h.one_lt_degExpOne
  have hnonneg : ∀ k : ℕ,
      0 ≤ (if k = 0 then (0 : ℝ) else
        (degExpOne lam α - 1)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) := by
    intro k
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hsub_pos)) (h.term_nonneg k)
  have hhasSum_tail : HasSum
      (fun k : ℕ => (degExpOne lam α - 1)⁻¹ *
        (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ))) 1 := by
    have htail_sum : HasSum
        (fun k : ℕ => degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ))
        (degExpOne lam α - 1) := by
      have hfull := h.summable.hasSum
      rw [h.tsum_eq, ← hasSum_nat_add_iff' 1] at hfull
      simpa using hfull
    have h1 : (degExpOne lam α - 1)⁻¹ * (degExpOne lam α - 1) = 1 :=
      inv_mul_cancel₀ (ne_of_gt hsub_pos)
    have hsum_tail := htail_sum.mul_left (degExpOne lam α - 1)⁻¹
    rwa [h1] at hsum_tail
  have hhasSum_real : HasSum
      (fun k : ℕ => if k = 0 then (0 : ℝ) else
        (degExpOne lam α - 1)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa using hhasSum_tail
  have heq_ennreal : (fun k : ℕ =>
      if k = 0 then (0 : ℝ≥0∞) else
        ENNReal.ofReal ((degExpOne lam α - 1)⁻¹ *
          (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)))) =
      fun k : ℕ => ENNReal.ofReal (if k = 0 then (0 : ℝ) else
        (degExpOne lam α - 1)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) := by
    ext k
    split_ifs <;> simp
  rw [heq_ennreal]
  convert (CompleteLattice.summable (f := fun k : ℕ =>
      ENNReal.ofReal (if k = 0 then (0 : ℝ) else
        (degExpOne lam α - 1)⁻¹ *
          (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))))).hasSum using 1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhasSum_real.summable,
    hhasSum_real.tsum_eq, ENNReal.ofReal_one]

@[simp]
theorem zeroTruncDegeneratePoissonPMF_zero (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) :
    zeroTruncDegeneratePoissonPMF lam α h 0 = 0 := by
  change (if (0 : ℕ) = 0 then (0 : ℝ≥0∞) else 0) = 0
  simp

@[simp]
theorem zeroTruncDegeneratePoissonPMF_apply_of_ne_zero (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) {k : ℕ} (hk : k ≠ 0) :
    (zeroTruncDegeneratePoissonPMF lam α h k).toReal =
      (degExpOne lam α - 1)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) := by
  have hsub_pos : 0 < degExpOne lam α - 1 := sub_pos.mpr h.one_lt_degExpOne
  have happ : zeroTruncDegeneratePoissonPMF lam α h k =
      ENNReal.ofReal ((degExpOne lam α - 1)⁻¹ *
        (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) := by
    change (if k = 0 then 0 else _) = _
    simp [hk]
  rw [happ]
  exact ENNReal.toReal_ofReal
    (mul_nonneg (inv_nonneg.mpr (le_of_lt hsub_pos)) (h.term_nonneg k))

/-- The zero-truncated degenerate Poisson probability law $\mathrm{Poi}_\lambda^*(\alpha)$ as a
probability measure on `ℕ`. -/
noncomputable def zeroTruncDegeneratePoissonMeasure (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) : Measure ℕ :=
  (zeroTruncDegeneratePoissonPMF lam α h).toMeasure

instance instIsProbabilityMeasureZeroTruncDegeneratePoisson (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) :
    IsProbabilityMeasure (zeroTruncDegeneratePoissonMeasure lam α h) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- The zero-truncated degenerate Poisson law $\mathrm{Poi}_\lambda^*(\alpha)$ coincides
identically with the degenerate Poisson law $\mathrm{Poi}_\lambda(\alpha)$ conditioned on
`{0}ᶜ`. -/
theorem zeroTruncDegeneratePoissonMeasure_eq_cond (lam α : ℝ)
    (h : IsDegeneratePoissonParam lam α) :
    zeroTruncDegeneratePoissonMeasure lam α h =
      (degeneratePoissonMeasure lam α h)[|{0}ᶜ] := by
  set ν := degeneratePoissonMeasure lam α h
  have hν0_ne_top : ν {0} ≠ ⊤ := measure_ne_top ν {0}
  have hν0_real : (ν {0}).toReal = (degExpOne lam α)⁻¹ := by
    simp [ν]
  have h0_lt_one : ν {0} < 1 := by
    rw [← ENNReal.ofReal_toReal hν0_ne_top, hν0_real, ENNReal.ofReal_lt_one]
    exact inv_lt_one_of_one_lt₀ h.one_lt_degExpOne
  have h0_ne_one : ν {0} ≠ 1 := ne_of_lt h0_lt_one
  have : IsProbabilityMeasure (ν[|{0}ᶜ]) :=
    isProbabilityMeasure_cond_compl_singleton h0_ne_one
  rw [← (ν[|{0}ᶜ]).toPMF_toMeasure, zeroTruncDegeneratePoissonMeasure, PMF.toMeasure_inj]
  ext k
  by_cases hk : k = 0
  · subst hk
    simp [Measure.toPMF_apply]
  · rw [Measure.toPMF_apply, cond_compl_singleton_apply_singleton hk]
    have hν0 : ν {0} = ENNReal.ofReal (degExpOne lam α)⁻¹ := by
      rw [← hν0_real, ENNReal.ofReal_toReal hν0_ne_top]
    have hνk_ne_top : ν {k} ≠ ⊤ := measure_ne_top ν {k}
    have hνk : ν {k} = ENNReal.ofReal
        ((degExpOne lam α)⁻¹ * (degDescFactorial 1 lam k * α ^ k / (k ! : ℝ))) := by
      rw [← ENNReal.ofReal_toReal hνk_ne_top]
      simp [ν]
    have hsub_pos : 0 < 1 - (degExpOne lam α)⁻¹ := by
      rw [sub_pos]
      exact inv_lt_one_of_one_lt₀ h.one_lt_degExpOne
    have h1_sub : 1 - ν {0} = ENNReal.ofReal (1 - (degExpOne lam α)⁻¹) := by
      rw [hν0, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (inv_nonneg.mpr (le_of_lt h.degExpOne_pos))]
    rw [h1_sub, hνk, ← ENNReal.ofReal_inv_of_pos hsub_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hsub_pos)),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ k),
      zeroTruncDegeneratePoissonPMF_apply_of_ne_zero lam α h hk]
    congr 1
    have he_ne : degExpOne lam α ≠ 0 := h.degExpOne_ne_zero
    have he1_ne : degExpOne lam α - 1 ≠ 0 := ne_of_gt (sub_pos.mpr h.one_lt_degExpOne)
    field_simp

/-- Zero-truncation expectation rescaling for functions vanishing at `0`:
if $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $f(0) = 0$, then
$\mathbb{E}[f(X)] =
\frac{1}{1 - e_\lambda^{-1}(\alpha)} \mathbb{E}_{\mathrm{Poi}_\lambda(\alpha)}[f]$. -/
theorem expectation_zeroTruncDegeneratePoisson_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∫ ω, f (X ω) ∂P =
      (1 - (degExpOne lam α)⁻¹)⁻¹ *
        ∫ k : ℕ, f k ∂(degeneratePoissonMeasure lam α h) := by
  change ∫ ω, (f ∘ X) ω ∂P = _
  rw [hX.integral_comp (measurable_of_countable f).aestronglyMeasurable,
    zeroTruncDegeneratePoissonMeasure_eq_cond,
    integral_cond_compl_singleton_of_eq_zero hf0, smul_eq_mul,
    degeneratePoissonMeasure_real_singleton]
  simp

/-! ### Moments of zero-truncated degenerate Poisson random variables (Section 3) -/

/-- **Corollary 8** (rising factorial form) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $n \ge 0$,
$\mathbb{E}[\langle X \rangle_n] = B_{n,\lambda}^{(L,0)}(\alpha)$. -/
theorem expectation_ascFactorial_eq_zeroTruncDegLahBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, ((X ω).ascFactorial n : ℝ) ∂P = zeroTruncDegLahBellPoly n lam α := by
  cases n with
  | zero =>
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    simp [zeroTruncDegLahBellPoly_zero h]
  | succ n =>
    have hf0 : (((0 : ℕ).ascFactorial (n + 1) : ℕ) : ℝ) = 0 := by simp [Nat.zero_ascFactorial]
    have hlaw : HasLaw (id : ℕ → ℕ) (degeneratePoissonMeasure lam α h)
        (degeneratePoissonMeasure lam α h) := HasLaw.id
    have hexp := expectation_ascFactorial_eq_degLahBellPoly hlaw (n + 1)
    simp only [id_eq] at hexp
    rw [expectation_zeroTruncDegeneratePoisson_of_zero
        (f := fun k : ℕ => (k.ascFactorial (n + 1) : ℝ)) hX hf0,
      hexp, zeroTruncDegLahBellPoly_eq_of_pos h (Nat.succ_pos n)]

/-- **Corollary 8** (binomial coefficient form) of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $n \ge 0$,
$\mathbb{E}\!\left[\binom{X+n-1}{n}\right] = \frac{1}{n!} B_{n,\lambda}^{(L,0)}(\alpha)$. -/
theorem expectation_choose_add_sub_one_eq_zeroTruncDegLahBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P) (n : ℕ) :
    ∫ ω, (((X ω + n - 1).choose n : ℕ) : ℝ) ∂P =
      ((n ! : ℝ))⁻¹ * zeroTruncDegLahBellPoly n lam α := by
  have hpoint : (fun ω : Ω => (((X ω + n - 1).choose n : ℕ) : ℝ)) =
      fun ω : Ω => ((n ! : ℝ))⁻¹ * ((X ω).ascFactorial n : ℝ) := by
    ext ω
    have hbin_real : (((X ω + n - 1).choose n : ℕ) : ℝ) * (n ! : ℝ) =
        ((X ω).ascFactorial n : ℝ) := by
      exact_mod_cast choose_add_mul_factorial_eq_ascFactorial (X ω) n
    have hfact_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← hbin_real]
    field_simp
  rw [hpoint, integral_const_mul, expectation_ascFactorial_eq_zeroTruncDegLahBellPoly hX n]

/-- **Theorem 9** (`n = 0` boundary value): $\mathbb{E}[(X)_0] = 1$. -/
theorem expectation_descFactorial_zero_zeroTrunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P) :
    ∫ ω, ((X ω).descFactorial 0 : ℝ) ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  simp

/-- **Theorem 9** of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $n \ge 1$ (written $n \in \mathbb{N}$ in the
paper's positive-integer convention),
$\mathbb{E}[(X)_n] = \frac{\alpha^n (1)_{n,\lambda}}{1 - e_\lambda^{-1}(\alpha)}
\frac{1}{(1 + \lambda\alpha)^n}$. -/
theorem expectation_descFactorial_eq_zeroTrunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, ((X ω).descFactorial n : ℝ) ∂P =
      (α ^ n * degDescFactorial 1 lam n / (1 - (degExpOne lam α)⁻¹)) *
        (1 / (1 + lam * α) ^ n) := by
  have hf0 : (((0 : ℕ).descFactorial n : ℕ) : ℝ) = 0 := by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hn)]
  have hlaw : HasLaw (id : ℕ → ℕ) (degeneratePoissonMeasure lam α h)
      (degeneratePoissonMeasure lam α h) := HasLaw.id
  have hexp := expectation_descFactorial_eq hlaw n
  simp only [id_eq] at hexp
  rw [expectation_zeroTruncDegeneratePoisson_of_zero
      (f := fun k : ℕ => (k.descFactorial n : ℝ)) hX hf0, hexp]
  ring

/-- **Theorem 10** (`n = 0` boundary value): $\mathbb{E}[(X)_{0,\lambda}] = 1$. -/
theorem expectation_degDescFactorial_zero_zeroTrunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P) :
    ∫ ω, degDescFactorial (X ω : ℝ) lam 0 ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  simp

/-- **Theorem 10** of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $n \ge 1$,
$\mathbb{E}[(X)_{n,\lambda}] = \frac{1}{1 - e_\lambda^{-1}(\alpha)}
\mathrm{Bel}_{n,\lambda}(\alpha)$. -/
theorem expectation_degDescFactorial_eq_zeroTrunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, degDescFactorial (X ω : ℝ) lam n ∂P =
      (1 - (degExpOne lam α)⁻¹)⁻¹ * degBellPoly n lam α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hf0 : degDescFactorial ((0 : ℕ) : ℝ) lam (m + 1) = 0 := by
    rw [Nat.cast_zero, degDescFactorial_succ_left, zero_mul]
  have hlaw : HasLaw (id : ℕ → ℕ) (degeneratePoissonMeasure lam α h)
      (degeneratePoissonMeasure lam α h) := HasLaw.id
  have hexp := expectation_degDescFactorial_eq_degBellPoly hlaw (m + 1)
  simp only [id_eq] at hexp
  rw [expectation_zeroTruncDegeneratePoisson_of_zero
      (f := fun k : ℕ => degDescFactorial (k : ℝ) lam (m + 1)) hX hf0, hexp]

/-- **Theorem 11** of `arXiv:2106.13481`:
for $X \sim \mathrm{Poi}_\lambda^*(\alpha)$ and $n \ge 1$,
$\mathbb{E}[(X)_n] = \frac{1}{1 - e_\lambda^{-1}(\alpha)}
\sum_{k=1}^n \mathrm{Bel}_{k,\lambda}(\alpha) S_{1,\lambda}(n, k)$. -/
theorem expectation_descFactorial_eq_sum_zeroTrunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {h : IsDegeneratePoissonParam lam α}
    (hX : HasLaw X (zeroTruncDegeneratePoissonMeasure lam α h) P)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, ((X ω).descFactorial n : ℝ) ∂P =
      (1 - (degExpOne lam α)⁻¹)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, degBellPoly k lam α * degStirlingFirst lam n k := by
  have hf0 : (((0 : ℕ).descFactorial n : ℕ) : ℝ) = 0 := by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hn)]
  have hlaw : HasLaw (id : ℕ → ℕ) (degeneratePoissonMeasure lam α h)
      (degeneratePoissonMeasure lam α h) := HasLaw.id
  have hexp := expectation_descFactorial_eq_sum_degBellPoly hlaw n
  simp only [id_eq] at hexp
  rw [expectation_zeroTruncDegeneratePoisson_of_zero
      (f := fun k : ℕ => (k.descFactorial n : ℝ)) hX hf0, hexp]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Finset.sum_range_succ']
  have hzero_term : degBellPoly 0 lam α * degStirlingFirst lam (m + 1) 0 = 0 := by
    simp
  rw [hzero_term, add_zero]
  have hrange : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkm⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]

/-! ### Non-vacuity witness on a genuine zero-truncated degenerate Poisson law -/

/-- Explicit evaluation $\mathrm{Bel}_{1,1/2}(1) = \frac{2}{3}$ and
$\mathbb{E}[(X)_1] = \frac{2}{3}$ for $X \sim \mathrm{Poi}_{1/2}(1)$ (with
$\mathbb{E}_{\mathrm{Poi}_{1/2}^*(1)}[(X)_1] = \frac{2}{3(1 - e_{1/2}(1)^{-1})}$),
confirming joint consistency of all hypotheses on a genuine non-degenerate
zero-truncated degenerate Poisson random variable. -/
theorem nondegenerate_zeroTrunc_witness_first_moment :
    ∫ k : ℕ, (k.descFactorial 1 : ℝ)
      ∂(zeroTruncDegeneratePoissonMeasure ((1 : ℝ) / 2) 1 nondegenerate_param_witness) =
      (2 / 3) / (1 - (degExpOne ((1 : ℝ) / 2) 1)⁻¹) := by
  have h := nondegenerate_param_witness
  have hlaw : HasLaw (id : ℕ → ℕ)
      (zeroTruncDegeneratePoissonMeasure ((1 : ℝ) / 2) 1 h)
      (zeroTruncDegeneratePoissonMeasure ((1 : ℝ) / 2) 1 h) := HasLaw.id
  have hm := expectation_descFactorial_eq_zeroTrunc hlaw one_ne_zero
  simp only [id_eq, pow_one, degDescFactorial_one] at hm
  rw [hm]
  ring

end Papers.arxiv_2106_13481
