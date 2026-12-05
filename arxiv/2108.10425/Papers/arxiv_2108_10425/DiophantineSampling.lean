module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10425.Defs
public import Papers.arxiv_2108_10425.CoprimeTriplets
public import PaperLib.NumberTheory.Diophantine.LinearSystem

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Diophantine Equation Based Sampling

Formalization of Section 2 (`Coprime.tex:149-379`), simulation rates (`Coprime.tex:829`), and the
summary-table sampling-time check (`Coprime.tex:120-122`) of `arXiv:2108.10425v1` (*On the
Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array Configuration* by Hanshen
Xiao, Beining Zhou, and Guoqiang Xiao), under standard Lean axioms.

## Main declarations

- `linearDiophantine_solvable_iff`, `tupleGcd_fin3`, `fin3_linearDiophantine_solvable_iff`:
  Bézout solvability (`Coprime.tex:241-256`, ``).
- `not_coprime_sampling_window`, `not_coprime_sampling_window_at_neg_prod`,
  `coprime_sampling_window`, `coprime_sampling_window_signed`, `coprime_sampling_window_symmetric`:
  disproofs and sharp repairs for the co-prime Bézout window (`Coprime.tex:170-174`).
- `coprimeSecondOrderProduct_eq`, `coprimeSecondOrderProductAvg_eq`:
  exact second-order co-prime sample product and `R`-window average (`Coprime.tex:190-197`,
  ``).
- `exists_nontrivial_dio_ab_of_tupleGcd_eq_one`, `exists_dio_ab_of_tupleGcd_eq_one`,
  `dio_ab_not_same_sign_of_one_lt`, `exists_dio_ab_mixed_sign`, `thirdOrderCorrelationSum_eq`,
  `tendsto_avg_exp_zero`, `tendsto_thirdOrderCorrelationSum`,
  `thirdOrderCorrelationSum_ne_autocorrelation_witness`, `not_tendsto_avg_exp_of_two_pi_mul`,
  `not_tendsto_thirdOrderCorrelationSum_at_two_pi`: 3-sampler Diophantine generators, correlation
  decomposition and convergence (`Δ ∉ 2πℤ`), and discrepancy witnesses (``).
- `threeSamplerRates`, `threeSamplerA`, `threeSamplerB`, `threeSampler_sampling_thm`,
  `fre_sampling_thm_constants`, `threeSampler_tendsto_correlation`, `threeSampler_sim_example`:
  `{2 + Γ, 3 + Γ, 5 + Γ}` scheme (``, `Coprime.tex:299-321, 829`).
- `multiSampler_virtual_snapshots_ge`, `multiSampler_triplet_scheme`, `fre_mul_est_thm`,
  `multiSampler_tendsto_correlation`, `table1_row2_missing_M_counterexample`: `N`-sampler scheme
  (``, `Coprime.tex:364-371`) and `Coprime.tex:122` check.
-/

public section

namespace Papers.arxiv_2108_10425

/-! ### Linear Diophantine solvability (``) -/

/-- Necessary and sufficient condition for solvability of `∑ i, m i * M i = k` over `ℤ`
(`Coprime.tex:241-244`): a solution exists if and only if `(Int.tupleGcd M : ℤ)` divides `k`. -/
theorem linearDiophantine_solvable_iff {t : ℕ} (M : Fin t → ℤ) (k : ℤ) :
    (∃ m : Fin t → ℤ, ∑ i, m i * M i = k) ↔ (Int.tupleGcd M : ℤ) ∣ k := by
  have hrow : (∃ m : Fin t → ℤ, ∑ i, m i * M i = k) ↔ Matrix.IsRowLinearSolvable M k := by
    rw [Matrix.isRowLinearSolvable_iff]
    constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨m, by simpa only [dotProduct, mul_comm] using hm⟩
  exact hrow.trans (Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd M k)

/-- Explicit gcd formula for `Int.tupleGcd ![M₁, M₂, M₃]`. -/
theorem tupleGcd_fin3 (M₁ M₂ M₃ : ℤ) :
    Int.tupleGcd ![M₁, M₂, M₃] = Nat.gcd M₁.natAbs (Nat.gcd M₂.natAbs M₃.natAbs) := by
  set M : Fin 3 → ℤ := ![M₁, M₂, M₃]
  set g : ℕ := Nat.gcd M₁.natAbs (Nat.gcd M₂.natAbs M₃.natAbs)
  have hg_dvd : g ∣ Int.tupleGcd M := by
    rw [← Int.ofNat_dvd, Int.dvd_tupleGcd_iff]
    intro j
    fin_cases j
    · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left M₁.natAbs _)
    · exact Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right M₁.natAbs _).trans (Nat.gcd_dvd_left M₂.natAbs M₃.natAbs))
    · exact Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right M₁.natAbs _).trans (Nat.gcd_dvd_right M₂.natAbs M₃.natAbs))
  have hgcd_dvd : Int.tupleGcd M ∣ g := by
    refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.tupleGcd_dvd M 0)) (Nat.dvd_gcd ?_ ?_)
    · exact Int.ofNat_dvd_left.mp (Int.tupleGcd_dvd M 1)
    · exact Int.ofNat_dvd_left.mp (Int.tupleGcd_dvd M 2)
  exact Nat.dvd_antisymm hgcd_dvd hg_dvd

/-- Three-term specialization of linear Diophantine solvability (`Coprime.tex:256`). -/
theorem fin3_linearDiophantine_solvable_iff (M₁ M₂ M₃ k : ℤ) :
    (∃ m₁ m₂ m₃ : ℤ, m₁ * M₁ + m₂ * M₂ + m₃ * M₃ = k) ↔
      (Nat.gcd M₁.natAbs (Nat.gcd M₂.natAbs M₃.natAbs) : ℤ) ∣ k := by
  have heq : (∃ m₁ m₂ m₃ : ℤ, m₁ * M₁ + m₂ * M₂ + m₃ * M₃ = k) ↔
      ∃ m : Fin 3 → ℤ, ∑ i, m i * ![M₁, M₂, M₃] i = k := by
    constructor
    · rintro ⟨m₁, m₂, m₃, h⟩; exact ⟨![m₁, m₂, m₃], by simpa [Fin.sum_univ_three] using h⟩
    · rintro ⟨m, h⟩; exact ⟨m 0, m 1, m 2, by simpa [Fin.sum_univ_three] using h⟩
  rw [heq, linearDiophantine_solvable_iff, tupleGcd_fin3]

/-! ### Co-prime sampling Bézout window (`Coprime.tex:170-174`) -/

/-- Counterexample refuting the literal two-sided lag range `-(M₁ * M₂) ≤ k ≤ M₁ * M₂` of the
co-prime Bézout window claim (`Coprime.tex:170-174`) at `M₁ = 2, M₂ = 3, r = 0, k = -2`. -/
theorem not_coprime_sampling_window :
    ¬ (∀ {M₁ M₂ : ℕ}, 0 < M₁ → 0 < M₂ → Nat.Coprime M₁ M₂ → ∀ (r k : ℤ),
      -(M₁ * M₂ : ℤ) ≤ k → k ≤ (M₁ * M₂ : ℤ) →
      ∃ m₁ m₂ : ℤ,
        r * M₂ ≤ m₁ ∧ m₁ ≤ (r + 2) * M₂ - 1 ∧
        r * M₁ ≤ m₂ ∧ m₂ ≤ (r + 1) * M₁ - 1 ∧ m₁ * M₁ - m₂ * M₂ = k) := by
  intro h
  obtain ⟨m₁, m₂, hm₁0, hm₁5, hm₂0, hm₂1, heq⟩ :=
    h (by decide : 0 < 2) (by decide : 0 < 3) (by decide : Nat.Coprime 2 3) 0 (-2)
      (by norm_num) (by norm_num)
  omega

/-- For positive `M₁, M₂` and integer `r`, the extreme negative lag `k = -(M₁ * M₂)` never lies
in `{m₁ * M₁ - m₂ * M₂ | r * M₂ ≤ m₁ ≤ (r + 2) * M₂ - 1, r * M₁ ≤ m₂ ≤ (r + 1) * M₁ - 1}`. -/
theorem not_coprime_sampling_window_at_neg_prod {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (r : ℤ) :
    ¬ ∃ m₁ m₂ : ℤ,
      r * M₂ ≤ m₁ ∧ m₁ ≤ (r + 2) * M₂ - 1 ∧
      r * M₁ ≤ m₂ ∧ m₂ ≤ (r + 1) * M₁ - 1 ∧ m₁ * M₁ - m₂ * M₂ = -(M₁ * M₂ : ℤ) := by
  rintro ⟨m₁, m₂, hm₁, _, _, hm₂, heq⟩
  have h1 : r * (M₂ : ℤ) * (M₁ : ℤ) ≤ m₁ * (M₁ : ℤ) :=
    mul_le_mul_of_nonneg_right hm₁ (by positivity)
  have h2 : m₂ * (M₂ : ℤ) ≤ ((r + 1) * (M₁ : ℤ) - 1) * (M₂ : ℤ) :=
    mul_le_mul_of_nonneg_right hm₂ (by positivity)
  have hM₂Z : (1 : ℤ) ≤ (M₂ : ℤ) := by exact_mod_cast hM₂
  linarith

/-- Sharp nonnegative-lag repair of the co-prime Bézout window lemma (`Coprime.tex:170-174`) for
`0 ≤ k ≤ M₁ * M₂`. -/
theorem coprime_sampling_window {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (r k : ℤ) (hk1 : 0 ≤ k) (hk2 : k ≤ (M₁ * M₂ : ℤ)) :
    ∃ m₁ m₂ : ℤ,
      r * M₂ ≤ m₁ ∧ m₁ ≤ (r + 2) * M₂ - 1 ∧
      r * M₁ ≤ m₂ ∧ m₂ ≤ (r + 1) * M₁ - 1 ∧ m₁ * M₁ - m₂ * M₂ = k := by
  have hM₁Z : (0 : ℤ) < (M₁ : ℤ) := Nat.cast_pos.mpr hM₁
  have hM₂Z : (0 : ℤ) < (M₂ : ℤ) := Nat.cast_pos.mpr hM₂
  have hbez : (M₁ : ℤ) * Nat.gcdA M₁ M₂ + (M₂ : ℤ) * Nat.gcdB M₁ M₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab M₁ M₂; rw [hcop] at h; exact h.symm
  let n₂ : ℤ := (-k * Nat.gcdB M₁ M₂) % (M₁ : ℤ)
  have hn₂_ge : 0 ≤ n₂ := Int.emod_nonneg _ hM₁Z.ne'
  have hn₂_le : n₂ ≤ (M₁ : ℤ) - 1 := by
    have := Int.emod_lt_of_pos (-k * Nat.gcdB M₁ M₂) hM₁Z; omega
  have hdvd : (M₁ : ℤ) ∣ k + n₂ * (M₂ : ℤ) := by
    refine ⟨k * Nat.gcdA M₁ M₂ - ((-k * Nat.gcdB M₁ M₂) / (M₁ : ℤ)) * (M₂ : ℤ), ?_⟩
    have h1 : 1 - (M₂ : ℤ) * Nat.gcdB M₁ M₂ = (M₁ : ℤ) * Nat.gcdA M₁ M₂ := by linarith
    change k + ((-k * Nat.gcdB M₁ M₂) % (M₁ : ℤ)) * (M₂ : ℤ) = _
    rw [Int.emod_def (-k * Nat.gcdB M₁ M₂) (M₁ : ℤ)]; linear_combination k * h1
  let n₁ : ℤ := (k + n₂ * (M₂ : ℤ)) / (M₁ : ℤ)
  have hn₁_mul : n₁ * (M₁ : ℤ) = k + n₂ * (M₂ : ℤ) := Int.ediv_mul_cancel hdvd
  have hn₁_ge : 0 ≤ n₁ := nonneg_of_mul_nonneg_left (by rw [hn₁_mul]; positivity) hM₁Z
  have hn₁_le : n₁ ≤ 2 * (M₂ : ℤ) - 1 := by
    have hmul : n₁ * (M₁ : ℤ) < (2 * (M₂ : ℤ)) * (M₁ : ℤ) := by
      rw [hn₁_mul]
      have hprod : n₂ * (M₂ : ℤ) ≤ ((M₁ : ℤ) - 1) * (M₂ : ℤ) :=
        mul_le_mul_of_nonneg_right hn₂_le hM₂Z.le
      nlinarith
    have := lt_of_mul_lt_mul_right hmul hM₁Z.le; omega
  refine ⟨r * (M₂ : ℤ) + n₁, r * (M₁ : ℤ) + n₂, by linarith, by linarith, by linarith,
    by linarith, ?_⟩
  linear_combination hn₁_mul

/-- Signed two-sided repair of the co-prime Bézout window lemma (`Coprime.tex:170-174`) on
`[-(M₁ * M₂), M₁ * M₂]`. -/
theorem coprime_sampling_window_signed {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (r k : ℤ)
    (hk1 : -(M₁ * M₂ : ℤ) ≤ k) (hk2 : k ≤ (M₁ * M₂ : ℤ)) :
    ∃ m₁ m₂ : ℤ, ∃ ε : Bool,
      r * M₂ ≤ m₁ ∧ m₁ ≤ (r + 2) * M₂ - 1 ∧
      r * M₁ ≤ m₂ ∧ m₂ ≤ (r + 1) * M₁ - 1 ∧
      (if ε then (1 : ℤ) else -1) * (m₁ * M₁ - m₂ * M₂) = k := by
  by_cases hk0 : 0 ≤ k
  · obtain ⟨m₁, m₂, h1, h2, h3, h4, h5⟩ := coprime_sampling_window hM₁ hM₂ hcop r k hk0 hk2
    exact ⟨m₁, m₂, true, h1, h2, h3, h4, by simp [h5]⟩
  · obtain ⟨m₁, m₂, h1, h2, h3, h4, h5⟩ :=
      coprime_sampling_window hM₁ hM₂ hcop r (-k) (by omega) (by omega)
    exact ⟨m₁, m₂, false, h1, h2, h3, h4, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩

/-- Symmetric-window repair of the co-prime Bézout window lemma (`Coprime.tex:170-174`) on
`[-(M₁ * M₂), M₁ * M₂]` with `m₂ ≤ (r + 2) * M₁ - 1`. -/
theorem coprime_sampling_window_symmetric {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (r k : ℤ)
    (hk1 : -(M₁ * M₂ : ℤ) ≤ k) (hk2 : k ≤ (M₁ * M₂ : ℤ)) :
    ∃ m₁ m₂ : ℤ,
      r * M₂ ≤ m₁ ∧ m₁ ≤ (r + 2) * M₂ - 1 ∧
      r * M₁ ≤ m₂ ∧ m₂ ≤ (r + 2) * M₁ - 1 ∧ m₁ * M₁ - m₂ * M₂ = k := by
  by_cases hk0 : 0 ≤ k
  · obtain ⟨m₁, m₂, h1, h2, h3, h4, h5⟩ := coprime_sampling_window hM₁ hM₂ hcop r k hk0 hk2
    exact ⟨m₁, m₂, h1, h2, h3, by linarith, h5⟩
  · obtain ⟨m₂, m₁, h1, h2, h3, h4, h5⟩ :=
      coprime_sampling_window hM₂ hM₁ hcop.symm r (-k) (by omega) (by nlinarith)
    exact ⟨m₁, m₂, h3, by linarith, h1, h2, by linarith⟩

private lemma star_complexSignal {D : ℕ} (A ω φ : Fin D → ℝ) (t : ℝ) :
    star (complexSignal A ω φ t) =
      ∑ u : Fin D, (A u : ℂ) * Complex.exp (Complex.I * ((-(ω u * t + φ u) : ℝ) : ℂ)) := by
  rw [complexSignal_def]
  change starRingEnd ℂ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Exact second-order co-prime sample product decomposition (`Coprime.tex:190-197`,
Eq. ``): whenever `m₁ * M₁ - m₂ * M₂ = k`, `x(m₁ M₁) * star x(m₂ M₂)` splits into
`autocorrelation A ω k` plus off-diagonal source cross-terms. -/
theorem coprimeSecondOrderProduct_eq {D : ℕ} (A ω φ : Fin D → ℝ)
    {M₁ M₂ m₁ m₂ k : ℤ} (hk : m₁ * M₁ - m₂ * M₂ = k) :
    complexSignal A ω φ ((m₁ : ℝ) * (M₁ : ℝ)) *
        star (complexSignal A ω φ ((m₂ : ℝ) * (M₂ : ℝ))) =
      autocorrelation A ω k +
        ∑ i : Fin D, ∑ l : Fin D,
          if i = l then 0
          else ((A i * A l : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) +
              (m₁ : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ)) := by
  let off : Fin D → Fin D → ℂ := fun i l ↦
    ((A i * A l : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) +
        (m₁ : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ))
  let diag : Fin D → ℂ := fun i ↦
    ((A i ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))
  have hm2 : (m₂ : ℝ) * (M₂ : ℝ) = (m₁ : ℝ) * (M₁ : ℝ) - (k : ℝ) := by
    have hr := congrArg (Int.cast : ℤ → ℝ) (by linarith : m₂ * M₂ = m₁ * M₁ - k)
    push_cast at hr; exact hr
  have hprod :
      complexSignal A ω φ ((m₁ : ℝ) * (M₁ : ℝ)) *
        star (complexSignal A ω φ ((m₂ : ℝ) * (M₂ : ℝ))) =
      ∑ i : Fin D, ∑ l : Fin D, off i l := by
    rw [complexSignal_def, star_complexSignal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hphase :
        (ω i * ((m₁ : ℝ) * (M₁ : ℝ)) + φ i) + -(ω l * ((m₂ : ℝ) * (M₂ : ℝ)) + φ l) =
          φ i - φ l + ω l * (k : ℝ) + (m₁ : ℝ) * (M₁ : ℝ) * (ω i - ω l) := by
      rw [hm2]; ring
    dsimp [off]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
    congr 2
    have hphaseC := congrArg (Complex.ofReal : ℝ → ℂ) hphase
    push_cast at hphaseC ⊢
    linear_combination Complex.I * hphaseC
  have hdiag : ∀ i : Fin D, off i i = diag i := fun i ↦ by
    dsimp [off, diag]
    congr 1
    · congr 1; ring
    · congr 3; ring
  have hsplit : ∑ i : Fin D, ∑ l : Fin D, off i l =
      ∑ i : Fin D, ∑ l : Fin D,
        ((if i = l then diag i else 0) + (if i = l then 0 else off i l)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : i = l
    · subst h; simp [hdiag i]
    · simp [h]
  rw [hprod, hsplit, autocorrelation_def]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ diag i)]
  simp only [Finset.mem_univ, ↓reduceIte, diag]

/-- Empirical `R`-window average of `x(m₁(r) M₁) * star x(m₂(r) M₂)` when
`m₁(r) * M₁ - m₂(r) * M₂ = k` for all `r ∈ {1, ..., R}` (`1 ≤ R`, `Coprime.tex:190-197`). -/
theorem coprimeSecondOrderProductAvg_eq {D : ℕ} (A ω φ : Fin D → ℝ)
    (M₁ M₂ : ℤ) (m₁ m₂ : ℕ → ℤ) (k : ℤ) {R : ℕ} (hR : 1 ≤ R)
    (hk : ∀ r ∈ Finset.Icc 1 R, m₁ r * M₁ - m₂ r * M₂ = k) :
    (1 / (R : ℂ)) * ∑ r ∈ Finset.Icc 1 R,
        complexSignal A ω φ ((m₁ r : ℝ) * (M₁ : ℝ)) *
          star (complexSignal A ω φ ((m₂ r : ℝ) * (M₂ : ℝ))) =
      autocorrelation A ω k +
        ∑ i : Fin D, ∑ l : Fin D,
          if i = l then 0
          else ((A i * A l : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) : ℝ) : ℂ)) *
            ((1 / (R : ℂ)) * ∑ r ∈ Finset.Icc 1 R,
              Complex.exp (Complex.I * (((m₁ r : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ))) := by
  have hR_ne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (Finset.Icc 1 R).card = R := by rw [Nat.card_Icc]; omega
  have hsum :
      ∑ r ∈ Finset.Icc 1 R,
        complexSignal A ω φ ((m₁ r : ℝ) * (M₁ : ℝ)) *
          star (complexSignal A ω φ ((m₂ r : ℝ) * (M₂ : ℝ))) =
      (R : ℂ) * autocorrelation A ω k +
        ∑ i : Fin D, ∑ l : Fin D,
          if i = l then 0
          else ((A i * A l : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) : ℝ) : ℂ)) *
            ∑ r ∈ Finset.Icc 1 R,
              Complex.exp (Complex.I * (((m₁ r : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ)) := by
    calc ∑ r ∈ Finset.Icc 1 R,
            complexSignal A ω φ ((m₁ r : ℝ) * (M₁ : ℝ)) *
              star (complexSignal A ω φ ((m₂ r : ℝ) * (M₂ : ℝ)))
        = ∑ r ∈ Finset.Icc 1 R,
            (autocorrelation A ω k +
              ∑ i : Fin D, ∑ l : Fin D,
                if i = l then 0
                else ((A i * A l : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) +
                    (m₁ r : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ))) := by
          refine Finset.sum_congr rfl fun r hr ↦ coprimeSecondOrderProduct_eq A ω φ (hk r hr)
      _ = (R : ℂ) * autocorrelation A ω k +
            ∑ r ∈ Finset.Icc 1 R, ∑ i : Fin D, ∑ l : Fin D,
              if i = l then 0
              else ((A i * A l : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((φ i - φ l + ω l * (k : ℝ) +
                  (m₁ r : ℝ) * (M₁ : ℝ) * (ω i - ω l) : ℝ) : ℂ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hil : i = l
          · simp [hil]
          · simp only [hil, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_assoc ((A i * A l : ℝ) : ℂ), ← Complex.exp_add]
            congr 2
            push_cast
            ring
  rw [hsum, mul_add, ← mul_assoc, one_div_mul_cancel hR_ne, one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hil : i = l
  · simp [hil]
  · simp only [hil, ↓reduceIte]
    ring

/-! ### Generic 3-sampler Diophantine system and correlation identity (`Coprime.tex:259-291`) -/

/-- Whenever `Int.tupleGcd M = 1` on `M : Fin 3 → ℤ`, there exist `a, b : Fin 3 → ℤ` with `a ≠ 0`,
`∑ i, a i * M i = 0`, and `∑ i, b i * M i = 1`, yielding `∑ i, (k * b i + l * a i) * M i = k`
(`Coprime.tex:259-273`). -/
theorem exists_nontrivial_dio_ab_of_tupleGcd_eq_one {M : Fin 3 → ℤ} (hM : Int.tupleGcd M = 1) :
    ∃ a b : Fin 3 → ℤ,
      a ≠ 0 ∧ (∑ i, a i * M i = 0) ∧ (∑ i, b i * M i = 1) ∧
      ∀ k l : ℤ, ∑ i, (k * b i + l * a i) * M i = k := by
  obtain ⟨b, hb⟩ := (linearDiophantine_solvable_iff M 1).mpr (by rw [hM]; simp)
  have ha_ex : ∃ a : Fin 3 → ℤ, a ≠ 0 ∧ ∑ i, a i * M i = 0 := by
    by_cases h0 : M 0 ≠ 0
    · refine ⟨![M 1, -M 0, 0], fun h ↦ h0 ?_, by simp [Fin.sum_univ_three]; ring⟩
      simpa using congrFun h 1
    · by_cases h1 : M 1 ≠ 0
      · refine ⟨![0, M 2, -M 1], fun h ↦ h1 ?_, by simp [Fin.sum_univ_three]; ring⟩
        simpa using congrFun h 2
      · refine ⟨![1, 0, 0], fun h ↦ ?_, by simp [Fin.sum_univ_three, not_not.mp h0, not_not.mp h1]⟩
        simpa using congrFun h 0
  obtain ⟨a, ha_ne, ha⟩ := ha_ex
  refine ⟨a, b, ha_ne, ha, hb, fun k l ↦ ?_⟩
  calc ∑ i, (k * b i + l * a i) * M i
      = k * (∑ i, b i * M i) + l * (∑ i, a i * M i) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    _ = k := by rw [hb, ha]; ring

/-- Generic existence of 3-sampler Diophantine generators `a, b : Fin 3 → ℤ` when
`Int.tupleGcd M = 1` (`Coprime.tex:259-273`). -/
theorem exists_dio_ab_of_tupleGcd_eq_one {M : Fin 3 → ℤ} (hM : Int.tupleGcd M = 1) :
    ∃ a b : Fin 3 → ℤ,
      (∑ i, a i * M i = 0) ∧ (∑ i, b i * M i = 1) ∧
      ∀ k l : ℤ, ∑ i, (k * b i + l * a i) * M i = k := by
  obtain ⟨a, b, _, ha, hb, hkl⟩ := exists_nontrivial_dio_ab_of_tupleGcd_eq_one hM
  exact ⟨a, b, ha, hb, hkl⟩

/-- Non-same-sign property (`Coprime.tex:269`): when `∀ i, 1 < M i`, neither a nonzero solution `a`
to `∑ i, a i * M i = 0` nor a solution `b` to `∑ i, b i * M i = 1` can have uniform sign. -/
theorem dio_ab_not_same_sign_of_one_lt {M a b : Fin 3 → ℤ} (hM : ∀ i, 1 < M i)
    (ha_ne : a ≠ 0) (ha : ∑ i, a i * M i = 0) (hb : ∑ i, b i * M i = 1) :
    (∃ i, 0 < a i) ∧ (∃ i, a i < 0) ∧ (∃ i, 0 < b i) ∧ (∃ i, b i < 0) := by
  have hom_neg : ∀ c : Fin 3 → ℤ, c ≠ 0 → ∑ i, c i * M i = 0 → ∃ i, c i < 0 := by
    intro c hc0 hcsum
    by_contra h; push Not at h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ c i * M i :=
      fun i _ ↦ mul_nonneg (h i) (by have := hM i; omega)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hcsum
    exact hc0 (funext fun i ↦ (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_right
      (by have := hM i; omega))
  have ha_neg := hom_neg a ha_ne ha
  have ha_pos : ∃ i, 0 < a i := by
    obtain ⟨i, hi⟩ := hom_neg (-a) (by simpa) (by simp [ha])
    exact ⟨i, by simpa using hi⟩
  have hb_pos : ∃ i, 0 < b i := by
    by_contra h; push Not at h
    have hle : ∑ i, b i * M i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (h i) (by have := hM i; omega)
    linarith
  have hb_neg : ∃ i, b i < 0 := by
    by_contra h; push Not at h
    have hex : ∃ i, 0 < b i := by
      by_contra h0; push Not at h0
      have hb0 : ∀ i, b i = 0 := fun i ↦ le_antisymm (h0 i) (h i)
      simp [hb0] at hb
    rcases hex with ⟨i₀, hi₀⟩
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ b i * M i :=
      fun i _ ↦ mul_nonneg (h i) (by have := hM i; omega)
    have hle1 : b i₀ * M i₀ ≤ ∑ i, b i * M i := Finset.single_le_sum hterm (Finset.mem_univ i₀)
    have hge2 : 2 ≤ b i₀ * M i₀ := by nlinarith [hM i₀]
    linarith
  exact ⟨ha_pos, ha_neg, hb_pos, hb_neg⟩

/-- Existence of mixed-sign Diophantine generators `a, b : Fin 3 → ℤ` when `∀ i, 1 < M i` and
`Int.tupleGcd M = 1`. -/
theorem exists_dio_ab_mixed_sign {M : Fin 3 → ℤ} (hM_gt : ∀ i, 1 < M i)
    (hM : Int.tupleGcd M = 1) :
    ∃ a b : Fin 3 → ℤ,
      (∑ i, a i * M i = 0) ∧ (∑ i, b i * M i = 1) ∧
      (∃ i, 0 < a i) ∧ (∃ i, a i < 0) ∧ (∃ i, 0 < b i) ∧ (∃ i, b i < 0) ∧
      ∀ k l : ℤ, ∑ i, (k * b i + l * a i) * M i = k := by
  obtain ⟨a, b, ha_ne, ha, hb, hkl⟩ := exists_nontrivial_dio_ab_of_tupleGcd_eq_one hM
  obtain ⟨hap, han, hbp, hbn⟩ := dio_ab_not_same_sign_of_one_lt hM_gt ha_ne ha hb
  exact ⟨a, b, ha, hb, hap, han, hbp, hbn, hkl⟩

private lemma triple_complexSignal_term_eq {D : ℕ} (A ω φ : Fin D → ℝ)
    {M a b : Fin 3 → ℤ} (ha : ∑ j, a j * M j = 0) (k : ℤ) (l : ℕ) :
    complexSignal A ω φ ((M 0 : ℝ) * ((k * b 0 + (l : ℤ) * a 0 : ℤ) : ℝ)) *
      star (complexSignal A ω φ ((M 1 : ℝ) * ((-(k * b 1 + (l : ℤ) * a 1) : ℤ) : ℝ))) *
      complexSignal A ω φ ((M 2 : ℝ) * ((k * b 2 + (l : ℤ) * a 2 : ℤ) : ℝ)) =
      ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D,
        ((A i * A u * A v : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ i - φ u + φ v +
            (k : ℝ) * ((b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω u +
              (b 2 * M 2 : ℤ) * ω v) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (l : ℂ) *
            (((a 0 * M 0 : ℤ) * (ω i - ω v) +
              (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ)) := by
  rw [complexSignal_def, star_complexSignal, complexSignal_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have ha2 : (a 2 : ℝ) * (M 2 : ℝ) = -((a 0 : ℝ) * (M 0 : ℝ) + (a 1 : ℝ) * (M 1 : ℝ)) := by
    have h3 : a 0 * M 0 + a 1 * M 1 + a 2 * M 2 = 0 := by simpa [Fin.sum_univ_three] using ha
    have hr := congrArg (Int.cast : ℤ → ℝ) (by linarith : a 2 * M 2 = -(a 0 * M 0 + a 1 * M 1))
    push_cast at hr; exact hr
  have hphase :
      (ω i * ((M 0 : ℝ) * ((k * b 0 + (l : ℤ) * a 0 : ℤ) : ℝ)) + φ i) +
      -(ω u * ((M 1 : ℝ) * ((-(k * b 1 + (l : ℤ) * a 1) : ℤ) : ℝ)) + φ u) +
      (ω v * ((M 2 : ℝ) * ((k * b 2 + (l : ℤ) * a 2 : ℤ) : ℝ)) + φ v) =
      (φ i - φ u + φ v + (k : ℝ) * ((b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω u +
        (b 2 * M 2 : ℤ) * ω v)) +
      (l : ℝ) * (((a 0 * M 0 : ℤ) : ℝ) * (ω i - ω v) + ((a 1 * M 1 : ℤ) : ℝ) * (ω u - ω v)) := by
    push_cast; linear_combination (l : ℝ) * ω v * ha2
  have hmul : ∀ c₁ c₂ c₃ : ℂ,
      ((A i : ℂ) * Complex.exp c₁) * ((A u : ℂ) * Complex.exp c₂) *
          ((A v : ℂ) * Complex.exp c₃) =
        ((A i * A u * A v : ℝ) : ℂ) * Complex.exp (c₁ + c₂ + c₃) := fun c₁ c₂ c₃ ↦ by
    calc _ = (A i : ℂ) * (A u : ℂ) * (A v : ℂ) *
            (Complex.exp c₁ * Complex.exp c₂ * Complex.exp c₃) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring
  rw [hmul, mul_assoc ((A i * A u * A v : ℝ) : ℂ), ← Complex.exp_add]
  congr 2
  have hphaseC := congrArg (Complex.ofReal : ℝ → ℂ) hphase
  push_cast at hphaseC ⊢; linear_combination Complex.I * hphaseC

/-- Exact algebraic decomposition of `thirdOrderCorrelationSum` into its diagonal third-moment
signal term and off-diagonal snapshot averages (`Coprime.tex:277, 288-290`). -/
theorem thirdOrderCorrelationSum_eq {D : ℕ} (A ω φ : Fin D → ℝ)
    {M a b : Fin 3 → ℤ} (ha : ∑ i, a i * M i = 0) (hb : ∑ i, b i * M i = 1)
    (k : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    thirdOrderCorrelationSum A ω φ M a b k L =
      (∑ i : Fin D, ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
        Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))) +
      ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D,
        if i = u ∧ u = v then 0 else
          ((A i * A u * A v : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ i - φ u + φ v +
              (k : ℝ) * ((b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω u +
                (b 2 * M 2 : ℤ) * ω v) : ℝ) : ℂ)) *
            ((1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
              Complex.exp (Complex.I * (l : ℂ) *
                (((a 0 * M 0 : ℤ) * (ω i - ω v) +
                  (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ))) := by
  let off : Fin D → Fin D → Fin D → ℂ := fun i u v ↦
    ((A i * A u * A v : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((φ i - φ u + φ v +
        (k : ℝ) * ((b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω u +
          (b 2 * M 2 : ℤ) * ω v) : ℝ) : ℂ)) *
      ((1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
        Complex.exp (Complex.I * (l : ℂ) *
          (((a 0 * M 0 : ℤ) * (ω i - ω v) + (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ)))
  let diag : Fin D → ℂ := fun i ↦
    ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
      Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiag : ∀ i : Fin D, off i i i = diag i := fun i ↦ by
    have hb3 : ((b 0 * M 0 : ℤ) : ℝ) + ((b 1 * M 1 : ℤ) : ℝ) + ((b 2 * M 2 : ℤ) : ℝ) = 1 :=
      mod_cast (by simpa [Fin.sum_univ_three] using hb : b 0 * M 0 + b 1 * M 1 + b 2 * M 2 = 1)
    have hcard : (Finset.Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
    have havg : (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) *
        (((a 0 * M 0 : ℤ) * (ω i - ω i) + (a 1 * M 1 : ℤ) * (ω i - ω i) : ℝ) : ℂ)) = 1 := by
      simp [hcard, hL_ne]
    dsimp [off, diag]
    rw [show (b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω i + (b 2 * M 2 : ℤ) * ω i = ω i by
        linear_combination ω i * hb3, havg, mul_one, mul_assoc _ (Complex.exp _), ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  have hsum : thirdOrderCorrelationSum A ω φ M a b k L =
      ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D, off i u v := by
    rw [thirdOrderCorrelationSum_def]
    simp_rw [triple_complexSignal_term_eq A ω φ ha k]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [off]; rw [← Finset.mul_sum]; ring
  have hsplit : ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D, off i u v =
      ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D,
        ((if i = u ∧ u = v then diag i else 0) +
          (if i = u ∧ u = v then 0 else off i u v)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : i = u ∧ u = v
    · rcases h with ⟨rfl, rfl⟩; simp [hdiag i]
    · simp [h]
  rw [hsum, hsplit]; simp_rw [Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ u : Fin D, ∑ v : Fin D, (if i = u ∧ u = v then diag i else 0)
      = ∑ u : Fin D, (if i = u then diag i else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by by_cases hiu : i = u <;> simp [hiu]
    _ = diag i := by simp

/-- Cesàro averages of `l ↦ exp (I * l * Δ)` vanish as `L → ∞` whenever `Δ ∉ 2πℤ`. -/
theorem tendsto_avg_exp_zero {Δ : ℝ} (hΔ : ∀ m : ℤ, Δ ≠ 2 * Real.pi * m) :
    Filter.Tendsto
      (fun L : ℕ ↦ (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
        Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)))
      Filter.atTop (nhds 0) := by
  let z : ℂ := Complex.exp (Complex.I * (Δ : ℂ))
  have hz_ne : z ≠ 1 := fun h ↦ by
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨m, hm⟩
    have him : Δ = (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congrArg Complex.im hm
    exact hΔ m (by linarith)
  have hz_norm : ‖z‖ = 1 := by simp [z, mul_comm Complex.I (Δ : ℂ)]
  have hsum_eq : ∀ L : ℕ,
      ∑ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)) =
        z * ((z ^ L - 1) / (z - 1)) := fun L ↦ by
    have hpow : ∀ l : ℕ, Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)) = z ^ l := fun l ↦ by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    have hshift : ∑ l ∈ Finset.Icc 1 L, z ^ l = ∑ l ∈ Finset.range L, z ^ (l + 1) := by
      refine Finset.sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
        (fun l hl ↦ ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hl; omega⟩,
          by omega⟩)
        (fun l hl ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1])
    rw [hshift]; simp_rw [pow_succ']; rw [← Finset.mul_sum, geom_sum_eq hz_ne]
  have hbound : ∀ L : ℕ, 1 ≤ L →
      ‖(1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ))‖ ≤
        (2 / ‖z - 1‖) / (L : ℝ) := fun L hL ↦ by
    rw [hsum_eq L, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_mul, hz_norm,
      one_mul, norm_div]
    have hnum : ‖z ^ L - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num)
    have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    calc (1 / (L : ℝ)) * (‖z ^ L - 1‖ / ‖z - 1‖)
        ≤ (1 / (L : ℝ)) * (2 / ‖z - 1‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden_pos.le) (by positivity)
      _ = (2 / ‖z - 1‖) / (L : ℝ) := by ring
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun L ↦ ∑ i ∈ s, f i L) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic convergence of `thirdOrderCorrelationSum` to `∑ i, Aᵢ³ e^{jφᵢ} e^{jωᵢ k}` when all
off-diagonal frequency increments avoid `2πℤ` (`Coprime.tex:279, 288-290`). -/
theorem tendsto_thirdOrderCorrelationSum {D : ℕ} (A ω φ : Fin D → ℝ)
    {M a b : Fin 3 → ℤ} (ha : ∑ i, a i * M i = 0) (hb : ∑ i, b i * M i = 1) (k : ℤ)
    (hnon : ∀ i u v : Fin D, ¬(i = u ∧ u = v) → ∀ m : ℤ,
      ((a 0 * M 0 : ℤ) : ℝ) * (ω i - ω v) + ((a 1 * M 1 : ℤ) : ℝ) * (ω u - ω v) ≠
        2 * Real.pi * m) :
    Filter.Tendsto (fun L : ℕ ↦ thirdOrderCorrelationSum A ω φ M a b k L) Filter.atTop
      (nhds (∑ i : Fin D, ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
        Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ)))) := by
  let diagSum : ℂ := ∑ i : Fin D, ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
    Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))
  let offTerm : Fin D → Fin D → Fin D → ℕ → ℂ := fun i u v L ↦
    if i = u ∧ u = v then 0 else
      ((A i * A u * A v : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((φ i - φ u + φ v +
          (k : ℝ) * ((b 0 * M 0 : ℤ) * ω i + (b 1 * M 1 : ℤ) * ω u +
            (b 2 * M 2 : ℤ) * ω v) : ℝ) : ℂ)) *
        ((1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
          Complex.exp (Complex.I * (l : ℂ) *
            (((a 0 * M 0 : ℤ) * (ω i - ω v) + (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ)))
  have hoff_lim : ∀ i u v : Fin D, Filter.Tendsto (offTerm i u v) Filter.atTop (nhds 0) := by
    intro i u v; by_cases h : i = u ∧ u = v
    · simp only [offTerm, h]; exact tendsto_const_nhds
    · simp only [offTerm, h, ↓reduceIte]
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_avg_exp_zero (hnon i u v h))
  have hsum_lim : Filter.Tendsto
      (fun L : ℕ ↦ diagSum + ∑ i : Fin D, ∑ u : Fin D, ∑ v : Fin D, offTerm i u v L)
      Filter.atTop (nhds (diagSum + 0)) :=
    tendsto_const_nhds.add (tendsto_sum_zero Finset.univ _ fun i _ ↦
      tendsto_sum_zero Finset.univ _ fun u _ ↦
        tendsto_sum_zero Finset.univ _ fun v _ ↦ hoff_lim i u v)
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩)
  exact (thirdOrderCorrelationSum_eq A ω φ ha hb k hL).symm

/-! ### Discrepancy witnesses for the third-order correlation identity (`Coprime.tex:279, 288-290`)
-/

/-- Diagonal mismatch witness: for `D = 1`, `A 0 = 2`, `φ 0 = 0`, `M = ![2, 3, 5]`,
`a = ![2, -3, 1]`, `b = ![1, -2, 1]`, and `L ≥ 1`, `thirdOrderCorrelationSum` equals
`8 * exp (I * ω₀ * k)` while `autocorrelation` equals `4 * exp (I * ω₀ * k)`. -/
theorem thirdOrderCorrelationSum_ne_autocorrelation_witness (ω : Fin 1 → ℝ) (k : ℤ)
    {L : ℕ} (hL : 1 ≤ L) :
    let A : Fin 1 → ℝ := fun _ ↦ 2
    let φ : Fin 1 → ℝ := fun _ ↦ 0
    thirdOrderCorrelationSum A ω φ ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] k L =
        (8 : ℂ) * Complex.exp (Complex.I * ((ω 0 * (k : ℝ) : ℝ) : ℂ)) ∧
      autocorrelation A ω k =
        (4 : ℂ) * Complex.exp (Complex.I * ((ω 0 * (k : ℝ) : ℝ) : ℂ)) ∧
      thirdOrderCorrelationSum A ω φ ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] k L ≠
        autocorrelation A ω k := by
  intro A φ
  have ha : ∑ i : Fin 3, (![2, -3, 1] : Fin 3 → ℤ) i * (![2, 3, 5] : Fin 3 → ℤ) i = 0 := by
    simp [Fin.sum_univ_three]
  have hb : ∑ i : Fin 3, (![1, -2, 1] : Fin 3 → ℤ) i * (![2, 3, 5] : Fin 3 → ℤ) i = 1 := by
    simp [Fin.sum_univ_three]
  have hcorr : thirdOrderCorrelationSum A ω φ ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] k L =
      (8 : ℂ) * Complex.exp (Complex.I * ((ω 0 * (k : ℝ) : ℝ) : ℂ)) := by
    rw [thirdOrderCorrelationSum_eq A ω φ ha hb k hL]
    simp [A, φ]; norm_num
  have hauto : autocorrelation A ω k =
      (4 : ℂ) * Complex.exp (Complex.I * ((ω 0 * (k : ℝ) : ℝ) : ℂ)) := by
    rw [autocorrelation_def]; simp [A]; norm_num
  refine ⟨hcorr, hauto, ?_⟩
  rw [hcorr, hauto]
  intro h
  have h84 := mul_right_cancel₀ (Complex.exp_ne_zero _) h
  norm_num at h84

/-- Non-aliasing vs. non-vanishing witness (`Coprime.tex:279`): at `D = 2`, `ω = ![2 * π, 0]`,
`M = ![2, 3, 5]`, `a = ![2, -3, 1]`, the increment for `(0, 1, 1)` is `8 * π ≠ 0`, yet the average
is identically `1 ↛ 0`. -/
theorem not_tendsto_avg_exp_of_two_pi_mul :
    let ω : Fin 2 → ℝ := ![2 * Real.pi, 0]
    let M : Fin 3 → ℤ := ![2, 3, 5]
    let a : Fin 3 → ℤ := ![2, -3, 1]
    let Δ : ℝ := ((a 0 * M 0 : ℤ) : ℝ) * (ω 0 - ω 1) + ((a 1 * M 1 : ℤ) : ℝ) * (ω 1 - ω 1)
    Δ = 8 * Real.pi ∧ Δ ≠ 0 ∧
      (∀ L : ℕ, 1 ≤ L →
        (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
          Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)) = 1) ∧
      ¬ Filter.Tendsto
          (fun L : ℕ ↦ (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
            Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)))
          Filter.atTop (nhds 0) := by
  intro ω M a Δ
  have hΔ : Δ = 8 * Real.pi := by dsimp [Δ, ω, M, a]; norm_num; ring
  have hΔ_ne : Δ ≠ 0 := by rw [hΔ]; positivity [Real.pi_pos]
  have havg : ∀ L : ℕ, 1 ≤ L →
      (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)) = 1 := by
    intro L hL
    have h1 : ∀ l : ℕ, Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ)) = 1 := fun l ↦ by
      rw [hΔ, Complex.exp_eq_one_iff]; exact ⟨4 * (l : ℤ), by push_cast; ring⟩
    have hcard : (Finset.Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [h1, hcard, hL_ne]
  refine ⟨hΔ, hΔ_ne, havg, fun hlim ↦ ?_⟩
  have hlim1 : Filter.Tendsto
      (fun L : ℕ ↦ (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
        Complex.exp (Complex.I * (l : ℂ) * (Δ : ℂ))) Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ (havg L hL).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

/-- Correlation-sum aliasing witness at `D = 2`, `A = ![1, 1]`, `ω = ![2 * π, 0]`, `φ = ![0, 0]`,
`M = ![2, 3, 5]`, `a = ![2, -3, 1]`, `b = ![1, -2, 1]`, `k = 0`: `thirdOrderCorrelationSum` equals
`8` for all `L ≥ 1`, failing to converge to `2`. -/
theorem not_tendsto_thirdOrderCorrelationSum_at_two_pi :
    (∀ L : ℕ, 1 ≤ L →
      thirdOrderCorrelationSum ![1, 1] ![2 * Real.pi, 0] ![0, 0]
        ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] 0 L = 8) ∧
    ¬ Filter.Tendsto
        (fun L : ℕ ↦ thirdOrderCorrelationSum ![1, 1] ![2 * Real.pi, 0] ![0, 0]
          ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] 0 L)
        Filter.atTop (nhds 2) := by
  have hval : ∀ L : ℕ, 1 ≤ L →
      thirdOrderCorrelationSum ![1, 1] ![2 * Real.pi, 0] ![0, 0]
        ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] 0 L = 8 := by
    intro L hL
    let M : Fin 3 → ℤ := ![2, 3, 5]; let a : Fin 3 → ℤ := ![2, -3, 1]
    let b : Fin 3 → ℤ := ![1, -2, 1]; let ω : Fin 2 → ℝ := ![2 * Real.pi, 0]
    let c : Fin 2 → ℤ := ![1, 0]
    have ha : ∑ i, a i * M i = 0 := by simp [a, M, Fin.sum_univ_three]
    have hb : ∑ i, b i * M i = 1 := by simp [b, M, Fin.sum_univ_three]
    have hω : ∀ x : Fin 2, ω x = (c x : ℝ) * (2 * Real.pi) := fun x ↦ by
      fin_cases x <;> simp [ω, c]
    have havg : ∀ i u v : Fin 2,
        (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) *
          (((a 0 * M 0 : ℤ) * (ω i - ω v) + (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ)) = 1 := by
      intro i u v
      have h1 : ∀ l ∈ Finset.Icc 1 L, Complex.exp (Complex.I * (l : ℂ) *
          (((a 0 * M 0 : ℤ) * (ω i - ω v) + (a 1 * M 1 : ℤ) * (ω u - ω v) : ℝ) : ℂ)) = 1 := by
        intro l _; rw [Complex.exp_eq_one_iff]
        refine ⟨(l : ℤ) * (a 0 * M 0 * (c i - c v) + a 1 * M 1 * (c u - c v)), ?_⟩
        rw [hω i, hω u, hω v]; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc,
        show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one, one_div,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    change thirdOrderCorrelationSum ![1, 1] ω ![0, 0] M a b 0 L = 8
    rw [thirdOrderCorrelationSum_eq ![1, 1] ω ![0, 0] ha hb 0 hL]
    simp_rw [havg]; simp [Fin.sum_univ_two]; norm_num
  refine ⟨hval, fun hlim ↦ ?_⟩
  have hlim8 : Filter.Tendsto
      (fun L : ℕ ↦ thirdOrderCorrelationSum ![1, 1] ![2 * Real.pi, 0] ![0, 0]
        ![2, 3, 5] ![2, -3, 1] ![1, -2, 1] 0 L) Filter.atTop (nhds 8) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ (hval L hL).symm⟩)
  have h82 : (8 : ℂ) = 2 := tendsto_nhds_unique hlim8 hlim
  norm_num at h82

/-! ### Three-sampler Diophantine construction (``, `Coprime.tex:299-321`)
-/

/-- Undersampling rates `{2 + Γ, 3 + Γ, 5 + Γ}` for the three-sampler scheme (`Coprime.tex:318`).
-/
def threeSamplerRates (Γ : ℕ) : Fin 3 → ℤ :=
  ![2 + (Γ : ℤ), 3 + (Γ : ℤ), 5 + (Γ : ℤ)]

/-- Definitional expansion of `threeSamplerRates`. -/
theorem threeSamplerRates_def (Γ : ℕ) :
    threeSamplerRates Γ = ![2 + (Γ : ℤ), 3 + (Γ : ℤ), 5 + (Γ : ℤ)] := by rfl

@[simp] theorem threeSamplerRates_zero (Γ : ℕ) : threeSamplerRates Γ 0 = 2 + (Γ : ℤ) := by rfl
@[simp] theorem threeSamplerRates_one (Γ : ℕ) : threeSamplerRates Γ 1 = 3 + (Γ : ℤ) := by rfl
@[simp] theorem threeSamplerRates_two (Γ : ℕ) : threeSamplerRates Γ 2 = 5 + (Γ : ℤ) := by rfl

/-- Homogeneous coefficient vector `a = ![2, -3, 1]` (`Coprime.tex:316`). -/
def threeSamplerA : Fin 3 → ℤ := ![2, -3, 1]

/-- Definitional expansion of `threeSamplerA`. -/
theorem threeSamplerA_def : threeSamplerA = ![2, -3, 1] := by rfl

@[simp] theorem threeSamplerA_zero : threeSamplerA 0 = 2 := by rfl
@[simp] theorem threeSamplerA_one : threeSamplerA 1 = -3 := by rfl
@[simp] theorem threeSamplerA_two : threeSamplerA 2 = 1 := by rfl

/-- Inhomogeneous coefficient vector `b = ![1, -2, 1]` (`Coprime.tex:316`). -/
def threeSamplerB : Fin 3 → ℤ := ![1, -2, 1]

/-- Definitional expansion of `threeSamplerB`. -/
theorem threeSamplerB_def : threeSamplerB = ![1, -2, 1] := by rfl

@[simp] theorem threeSamplerB_zero : threeSamplerB 0 = 1 := by rfl
@[simp] theorem threeSamplerB_one : threeSamplerB 1 = -2 := by rfl
@[simp] theorem threeSamplerB_two : threeSamplerB 2 = 1 := by rfl

/-- Diophantine identities for `a = ![2, -3, 1]`, `b = ![1, -2, 1]`, and arbitrary `Γ : ℤ`
(`Coprime.tex:305-319`). -/
theorem threeSampler_diophantine_identities (Γ : ℤ) :
    let M : Fin 3 → ℤ := ![2 + Γ, 3 + Γ, 5 + Γ]
    (∑ i, threeSamplerA i = 0) ∧ (∑ i, threeSamplerB i = 0) ∧
    (∑ i, threeSamplerA i * M i = 0) ∧ (∑ i, threeSamplerB i * M i = 1) ∧
    ∀ k l : ℤ, ∑ i, (k * threeSamplerB i + l * threeSamplerA i) * M i = k := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, fun k l ↦ ?_⟩ <;> simp [Fin.sum_univ_three, M] <;> ring

/-- Maximum undersampling rate of `threeSamplerRates Γ` equals `5 + Γ`. -/
theorem threeSampler_max_rate (Γ : ℕ) :
    max (threeSamplerRates Γ 0) (max (threeSamplerRates Γ 1) (threeSamplerRates Γ 2)) =
      5 + (Γ : ℤ) := by
  simp only [threeSamplerRates_zero, threeSamplerRates_one, threeSamplerRates_two]; omega

/-- Three-sampler Diophantine sampling theorem (`Coprime.tex:299-321`): sign pattern `+,-,+`,
exact lag representation, and uniform time-delay bound `(2 * K + 3 * L) * (5 + Γ) * T_s`. -/
theorem threeSampler_sampling_thm (Γ K L : ℕ) {T_s : ℝ} (hT : 0 < T_s) :
    (∑ i, threeSamplerA i = 0) ∧ (∑ i, threeSamplerB i = 0) ∧
    (∑ i, threeSamplerA i * threeSamplerRates Γ i = 0) ∧
    (∑ i, threeSamplerB i * threeSamplerRates Γ i = 1) ∧
    max (threeSamplerRates Γ 0) (max (threeSamplerRates Γ 1) (threeSamplerRates Γ 2)) =
      5 + (Γ : ℤ) ∧
    ∀ k l : ℕ, 1 ≤ k → k ≤ K → 1 ≤ l → l ≤ L →
      0 < (k : ℤ) * threeSamplerB 0 + (l : ℤ) * threeSamplerA 0 ∧
      (k : ℤ) * threeSamplerB 1 + (l : ℤ) * threeSamplerA 1 < 0 ∧
      0 < (k : ℤ) * threeSamplerB 2 + (l : ℤ) * threeSamplerA 2 ∧
      ∑ i, ((k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i) *
        threeSamplerRates Γ i = (k : ℤ) ∧
      ∀ i : Fin 3,
        |(((k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i : ℤ) : ℝ)| *
          (threeSamplerRates Γ i : ℝ) * T_s ≤
          (2 * (K : ℝ) + 3 * (L : ℝ)) * (5 + (Γ : ℝ)) * T_s := by
  have hid := threeSampler_diophantine_identities (Γ : ℤ)
  have hM_eq : ![2 + (Γ : ℤ), 3 + (Γ : ℤ), 5 + (Γ : ℤ)] = threeSamplerRates Γ := by
    ext i; fin_cases i <;> simp
  rw [hM_eq] at hid
  refine ⟨hid.1, hid.2.1, hid.2.2.1, hid.2.2.2.1, threeSampler_max_rate Γ,
    fun k l hk1 hkK hl1 hlL ↦ ?_⟩
  refine ⟨?_, ?_, ?_, hid.2.2.2.2 k l, fun i ↦ ?_⟩
  · simp only [threeSamplerB_zero, threeSamplerA_zero]; omega
  · simp only [threeSamplerB_one, threeSamplerA_one]; omega
  · simp only [threeSamplerB_two, threeSamplerA_two]; omega
  · have hcoeff : |(((k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i : ℤ) : ℝ)| ≤
        2 * (K : ℝ) + 3 * (L : ℝ) := by
      have hc : |(k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i| ≤
          2 * (K : ℤ) + 3 * (L : ℤ) := by
        fin_cases i <;> rw [abs_le] <;> simp <;> constructor <;> omega
      exact_mod_cast hc
    have hrate : 0 ≤ threeSamplerRates Γ i ∧ threeSamplerRates Γ i ≤ 5 + (Γ : ℤ) := by
      fin_cases i <;> simp <;> omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcoeff (by exact_mod_cast hrate.2)
      (by exact_mod_cast hrate.1) (by positivity)) hT.le

/-- Existential-constants formulation showing `c₁ = 2, c₂ = 3` are independent of `Γ, K, L, T_s`
(`Coprime.tex:300-301`). -/
theorem fre_sampling_thm_constants :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (Γ K L : ℕ) {T_s : ℝ}, 0 < T_s → ∀ k l : ℕ, 1 ≤ k → k ≤ K → 1 ≤ l → l ≤ L →
        ∀ i : Fin 3,
          |(((k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i : ℤ) : ℝ)| *
            (threeSamplerRates Γ i : ℝ) * T_s ≤
            (c₁ * (K : ℝ) + c₂ * (L : ℝ)) *
              ((max (threeSamplerRates Γ 0)
                (max (threeSamplerRates Γ 1) (threeSamplerRates Γ 2)) : ℤ) : ℝ) * T_s := by
  refine ⟨2, 3, by norm_num, by norm_num, fun Γ K L T_s hT k l hk1 hkK hl1 hlL i ↦ ?_⟩
  have hmax : ((max (threeSamplerRates Γ 0)
      (max (threeSamplerRates Γ 1) (threeSamplerRates Γ 2)) : ℤ) : ℝ) = 5 + (Γ : ℝ) := by
    rw [threeSampler_max_rate]
    push_cast
    rfl
  rw [hmax]
  exact ((threeSampler_sampling_thm Γ K L hT).2.2.2.2.2 k l hk1 hkK hl1 hlL).2.2.2.2 i

/-- Asymptotic correlation convergence for the `{2 + Γ, 3 + Γ, 5 + Γ}` three-sampler scheme. -/
theorem threeSampler_tendsto_correlation {D : ℕ} (A ω φ : Fin D → ℝ) (Γ : ℕ) (k : ℤ)
    (hnon : ∀ i u v : Fin D, ¬(i = u ∧ u = v) → ∀ m : ℤ,
      2 * (2 + (Γ : ℝ)) * (ω i - ω v) + (-3 * (3 + (Γ : ℝ))) * (ω u - ω v) ≠
        2 * Real.pi * m) :
    Filter.Tendsto
      (fun L : ℕ ↦
        thirdOrderCorrelationSum A ω φ (threeSamplerRates Γ) threeSamplerA threeSamplerB k L)
      Filter.atTop
      (nhds (∑ i : Fin D, ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
        Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ)))) := by
  have ha : ∑ i, threeSamplerA i * threeSamplerRates Γ i = 0 := by
    simp [Fin.sum_univ_three]; ring
  have hb : ∑ i, threeSamplerB i * threeSamplerRates Γ i = 1 := by
    simp [Fin.sum_univ_three]; ring
  refine tendsto_thirdOrderCorrelationSum A ω φ ha hb k fun i u v huv m ↦ ?_
  simpa [threeSamplerA_zero, threeSamplerA_one, threeSamplerRates_zero,
    threeSamplerRates_one] using hnon i u v huv m

/-- Simulation parameter check (`Coprime.tex:829`) at `Γ = 10 ^ 6` and `K = L`. -/
theorem threeSampler_sim_example (L : ℕ) {T_s : ℝ} (hT : 0 < T_s) :
    threeSamplerRates (10 ^ 6) = ![1000002, 1000003, 1000005] ∧
    ∀ k l : ℕ, 1 ≤ k → k ≤ L → 1 ≤ l → l ≤ L → ∀ i : Fin 3,
      |(((k : ℤ) * threeSamplerB i + (l : ℤ) * threeSamplerA i : ℤ) : ℝ)| *
        (threeSamplerRates (10 ^ 6) i : ℝ) * T_s ≤
        5 * (L : ℝ) * 1000005 * T_s := by
  refine ⟨by ext i; fin_cases i <;> simp, fun k l hk1 hkL hl1 hlL i ↦ ?_⟩
  have hbd := ((threeSampler_sampling_thm (10 ^ 6) L L hT).2.2.2.2.2 k l hk1 hkL hl1 hlL).2.2.2.2 i
  have hrhs : (2 * (L : ℝ) + 3 * (L : ℝ)) * (5 + ((10 ^ 6 : ℕ) : ℝ)) * T_s =
      5 * (L : ℝ) * 1000005 * T_s := by push_cast; ring
  linarith

/-! ### Multi-sampler generalization (``, `Coprime.tex:364-371`) -/

/-- Total virtual snapshot count lower bound `L * N * (N - 1) * (N - 2) / π²` (`Coprime.tex:366`).
-/
theorem multiSampler_virtual_snapshots_ge (N L : ℕ) :
    ((coprimeTripletFinset N ×ˢ Finset.Icc 1 L).card : ℝ) =
        (L : ℝ) * ((coprimeTripletFinset N).card : ℝ) ∧
      (L : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / Real.pi ^ 2 ≤
        ((coprimeTripletFinset N ×ˢ Finset.Icc 1 L).card : ℝ) := by
  have hcard : (coprimeTripletFinset N ×ˢ Finset.Icc 1 L).card =
      (coprimeTripletFinset N).card * L := by
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  have hcast : ((coprimeTripletFinset N ×ˢ Finset.Icc 1 L).card : ℝ) =
      (L : ℝ) * ((coprimeTripletFinset N).card : ℝ) := by rw [hcard, Nat.cast_mul, mul_comm]
  refine ⟨hcast, ?_⟩
  rw [hcast]
  have hge := mul_le_mul_of_nonneg_left (card_coprimeTripletFinset_ge_pi_sq N) (Nat.cast_nonneg L)
  have hlhs : (L : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / Real.pi ^ 2) =
      (L : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / Real.pi ^ 2 := by ring
  linarith

/-- Per-triplet Diophantine sampling scheme for `M i = Γ + i` (`Coprime.tex:330-371`), with
sign pattern `+,-,+` and time delay at most `2 * (N - 1) * (K + L) * (Γ + N) * T_s`. -/
theorem multiSampler_triplet_scheme (N Γ K L : ℕ) {T_s : ℝ} (hT : 0 < T_s)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ coprimeTripletFinset N) :
    let M : ℕ → ℤ := fun i ↦ (Γ : ℤ) + (i : ℤ)
    let M_sub : Fin 3 → ℤ := ![M t.1, M t.2.1, M t.2.2]
    ∃ a b : Fin 3 → ℤ,
      (∑ r, a r = 0) ∧ (∑ r, b r = 0) ∧
      (∑ r, a r * M_sub r = 0) ∧ (∑ r, b r * M_sub r = 1) ∧
      (0 < a 0 ∧ a 1 < 0 ∧ 0 < a 2) ∧ (0 < b 0 ∧ b 1 < 0 ∧ 0 < b 2) ∧
      ∀ k l : ℕ, 1 ≤ k → k ≤ K → 1 ≤ l → l ≤ L →
        0 < (k : ℤ) * b 0 + (l : ℤ) * a 0 ∧
        (k : ℤ) * b 1 + (l : ℤ) * a 1 < 0 ∧
        0 < (k : ℤ) * b 2 + (l : ℤ) * a 2 ∧
        ∑ r, ((k : ℤ) * b r + (l : ℤ) * a r) * M_sub r = (k : ℤ) ∧
        ∀ r : Fin 3,
          |(((k : ℤ) * b r + (l : ℤ) * a r : ℤ) : ℝ)| * (M_sub r : ℝ) * T_s ≤
            2 * ((N : ℝ) - 1) * ((K : ℝ) + (L : ℝ)) * ((Γ : ℝ) + (N : ℝ)) * T_s := by
  intro M M_sub
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, haM, ha0, hbM, hb0, ha1p, ha2n, ha3p, hb1p, hb2n, hb3p,
      ha1b, ha2b, ha3b, hb1b, hb2b, hb3b⟩ :=
    exists_diophantine_coeff_of_mem_coprimeTripletFinset ht (Γ : ℤ)
  rcases mem_coprimeTripletFinset_iff.mp ht with ⟨ht3, ht32, ht21, ht1N, _⟩
  refine ⟨![a₁, a₂, a₃], ![b₁, b₂, b₃], by simp [Fin.sum_univ_three, ha0],
    by simp [Fin.sum_univ_three, hb0], by simpa [Fin.sum_univ_three, M_sub, M] using haM,
    by simpa [Fin.sum_univ_three, M_sub, M] using hbM,
    ⟨ha1p, ha2n, ha3p⟩, ⟨hb1p, hb2n, hb3p⟩, fun k l hk1 hkK hl1 hlL ↦ ?_⟩
  have hkl_sum : ∑ r, ((k : ℤ) * (![b₁, b₂, b₃] : Fin 3 → ℤ) r +
      (l : ℤ) * (![a₁, a₂, a₃] : Fin 3 → ℤ) r) * M_sub r = (k : ℤ) := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      M_sub, M]; linear_combination (k : ℤ) * hbM + (l : ℤ) * haM
  refine ⟨by dsimp; nlinarith, by dsimp; nlinarith, by dsimp; nlinarith, hkl_sum, fun r ↦ ?_⟩
  have hbr : |((![b₁, b₂, b₃] : Fin 3 → ℤ) r)| ≤ 2 * ((N : ℤ) - 1) := by
    fin_cases r <;> first | simpa using hb1b | simpa using hb2b | simpa using hb3b
  have har : |((![a₁, a₂, a₃] : Fin 3 → ℤ) r)| ≤ 2 * ((N : ℤ) - 1) := by
    fin_cases r <;> first | simpa using ha1b | simpa using ha2b | simpa using ha3b
  have hN1 : 0 ≤ 2 * ((N : ℤ) - 1) := by omega
  have hcoeff_int : |((k : ℤ) * (![b₁, b₂, b₃] : Fin 3 → ℤ) r +
      (l : ℤ) * (![a₁, a₂, a₃] : Fin 3 → ℤ) r)| ≤ 2 * ((N : ℤ) - 1) * ((K : ℤ) + (L : ℤ)) :=
    calc _ ≤ (k : ℤ) * |((![b₁, b₂, b₃] : Fin 3 → ℤ) r)| +
            (l : ℤ) * |((![a₁, a₂, a₃] : Fin 3 → ℤ) r)| := by
          simpa [abs_mul, abs_of_nonneg (Int.natCast_nonneg k),
            abs_of_nonneg (Int.natCast_nonneg l)] using abs_add_le
              ((k : ℤ) * (![b₁, b₂, b₃] : Fin 3 → ℤ) r) ((l : ℤ) * (![a₁, a₂, a₃] : Fin 3 → ℤ) r)
      _ ≤ (K : ℤ) * (2 * ((N : ℤ) - 1)) + (L : ℤ) * (2 * ((N : ℤ) - 1)) :=
          add_le_add (mul_le_mul (by exact_mod_cast hkK) hbr (abs_nonneg _) (by positivity))
            (mul_le_mul (by exact_mod_cast hlL) har (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hrate : 0 ≤ M_sub r ∧ M_sub r ≤ (Γ : ℤ) + (N : ℤ) := by
    fin_cases r <;> simp [M_sub, M] <;> omega
  have hN1R : 0 ≤ (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hcoeff_int)
    (by exact_mod_cast hrate.2) (by exact_mod_cast hrate.1) (by positivity)) hT.le

/-- Combined `N`-sampler Diophantine sampling theorem (`Coprime.tex:364-371`). -/
theorem fre_mul_est_thm (N Γ K L : ℕ) {T_s : ℝ} (hT : 0 < T_s) :
    (L : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / Real.pi ^ 2 ≤
        ((coprimeTripletFinset N ×ˢ Finset.Icc 1 L).card : ℝ) ∧
      ∀ t ∈ coprimeTripletFinset N,
        let M : ℕ → ℤ := fun i ↦ (Γ : ℤ) + (i : ℤ)
        let M_sub : Fin 3 → ℤ := ![M t.1, M t.2.1, M t.2.2]
        ∃ a b : Fin 3 → ℤ,
          (∑ r, a r = 0) ∧ (∑ r, b r = 0) ∧
          (∑ r, a r * M_sub r = 0) ∧ (∑ r, b r * M_sub r = 1) ∧
          (0 < a 0 ∧ a 1 < 0 ∧ 0 < a 2) ∧ (0 < b 0 ∧ b 1 < 0 ∧ 0 < b 2) ∧
          ∀ k l : ℕ, 1 ≤ k → k ≤ K → 1 ≤ l → l ≤ L →
            0 < (k : ℤ) * b 0 + (l : ℤ) * a 0 ∧
            (k : ℤ) * b 1 + (l : ℤ) * a 1 < 0 ∧
            0 < (k : ℤ) * b 2 + (l : ℤ) * a 2 ∧
            ∑ r, ((k : ℤ) * b r + (l : ℤ) * a r) * M_sub r = (k : ℤ) ∧
            ∀ r : Fin 3,
              |(((k : ℤ) * b r + (l : ℤ) * a r : ℤ) : ℝ)| * (M_sub r : ℝ) * T_s ≤
                2 * ((N : ℝ) - 1) * ((K : ℝ) + (L : ℝ)) * ((Γ : ℝ) + (N : ℝ)) * T_s :=
  ⟨(multiSampler_virtual_snapshots_ge N L).2, fun _ ht ↦
    multiSampler_triplet_scheme N Γ K L hT ht⟩

/-- Asymptotic third-order correlation convergence for any triplet in `coprimeTripletFinset N`. -/
theorem multiSampler_tendsto_correlation {D : ℕ} (A ω φ : Fin D → ℝ) (N Γ : ℕ)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ coprimeTripletFinset N) (k : ℤ) :
    let M : ℕ → ℤ := fun i ↦ (Γ : ℤ) + (i : ℤ)
    let M_sub : Fin 3 → ℤ := ![M t.1, M t.2.1, M t.2.2]
    ∃ a b : Fin 3 → ℤ,
      (∑ r, a r * M_sub r = 0) ∧ (∑ r, b r * M_sub r = 1) ∧
      ((∀ i u v : Fin D, ¬(i = u ∧ u = v) → ∀ m : ℤ,
        ((a 0 * M_sub 0 : ℤ) : ℝ) * (ω i - ω v) + ((a 1 * M_sub 1 : ℤ) : ℝ) * (ω u - ω v) ≠
          2 * Real.pi * m) →
        Filter.Tendsto (fun L : ℕ ↦ thirdOrderCorrelationSum A ω φ M_sub a b k L) Filter.atTop
          (nhds (∑ i : Fin D, ((A i ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) *
            Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))))) := by
  intro M M_sub
  obtain ⟨a, b, _, _, ha, hb, _, _, _⟩ :=
    multiSampler_triplet_scheme N Γ 0 0 (by norm_num : (0 : ℝ) < 1) ht
  exact ⟨a, b, ha, hb, fun hnon ↦ tendsto_thirdOrderCorrelationSum A ω φ ha hb k hnon⟩

/-- Counterexample showing that the summary-table `N`-sampler time formula (`Coprime.tex:122`)
omits the rate factor `M = Γ + N`: at `N = 3, Γ = 100, K = 1, L = 1, T_s = 1`, it evaluates below
`15`, whereas any solution `m` to `∑ r, m r * M_sub r = 1` incurs time delay at least `101`. -/
theorem table1_row2_missing_M_counterexample :
    let N : ℕ := 3
    let Γ : ℕ := 100
    let K : ℕ := 1
    let L : ℕ := 1
    let T_s : ℝ := 1
    let M : ℕ → ℤ := fun i ↦ (Γ : ℤ) + (i : ℤ)
    ∀ t ∈ coprimeTripletFinset N, ∀ m : Fin 3 → ℤ,
      ∑ r : Fin 3, m r * ![M t.1, M t.2.1, M t.2.2] r = 1 →
      ∃ r : Fin 3,
        2 * ((N : ℝ) - 1) * ((K : ℝ) + (L : ℝ) * Real.pi ^ 2 /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) * T_s <
          |(m r : ℝ)| * (![M t.1, M t.2.1, M t.2.2] r : ℝ) * T_s := by
  intro N Γ K L T_s M t ht m hm
  have hm_ne : ∃ r : Fin 3, m r ≠ 0 := by
    by_contra h0; push Not at h0; simp [h0] at hm
  rcases hm_ne with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have htbl : 2 * ((N : ℝ) - 1) * ((K : ℝ) + (L : ℝ) * Real.pi ^ 2 /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) * T_s < 15 := by dsimp [N, K, L, T_s]; linarith
  have hm_ge : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  rcases mem_coprimeTripletFinset_iff.mp ht with ⟨ht3, ht32, ht21, ht1N, _⟩
  have hMr_int : (101 : ℤ) ≤ ![M t.1, M t.2.1, M t.2.2] r := by
    fin_cases r <;> simp [M, Γ] <;> omega
  have hMr : (101 : ℝ) ≤ (![M t.1, M t.2.1, M t.2.2] r : ℝ) := by exact_mod_cast hMr_int
  have hdelay : (101 : ℝ) ≤ |(m r : ℝ)| * (![M t.1, M t.2.1, M t.2.2] r : ℝ) * T_s := by
    dsimp [T_s]; nlinarith
  linarith

end Papers.arxiv_2108_10425
