module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.PhysicalDependence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Medium Range Dependent Non-Stationary Random Sequences and Quadratic Recognition

Formalizes $(m, \alpha, \beta)$-medium range dependence and $(m, \alpha)$-short range dependence
for triangular arrays of non-stationary causal processes on `(ℤ → E, Measure.infinitePi (μ T))`,
their asymptotic linear-combination Burkholder–Davis–Gundy moment bounds, finite-lag conditional
expectation truncation bounds, polynomial autocovariance decay, and recognition of centered
quadratic linear combinations of short-range dependent sequences.

## Main declarations

- `Papers.arxiv_2110_14067.IsMediumRangeDependent`,
  `Papers.arxiv_2110_14067.IsMediumRangeDependent.exists_forall_eLpNorm_le`,
  `Papers.arxiv_2110_14067.IsShortRangeDependent`,
  `Papers.arxiv_2110_14067.IsShortRangeDependentScalar`.
- `Papers.arxiv_2110_14067.mediumRangeDependent_linearComb_bound`,
  `Papers.arxiv_2110_14067.mediumRangeDependent_linearComb_condExp_bound`,
  `Papers.arxiv_2110_14067.mediumRangeDependent_cov_decay`,
  `Papers.arxiv_2110_14067.shortRangeDependent_linearComb_bound`,
  `Papers.arxiv_2110_14067.shortRangeDependent_linearComb_condExp_bound`.
- `Papers.arxiv_2110_14067.quadraticCombFunctional`,
  `Papers.arxiv_2110_14067.supPhysDepCoeff_quadraticComb_tail_le`,
  `Papers.arxiv_2110_14067.isMediumRangeDependent_quadraticLinearComb`,
  `Papers.arxiv_2110_14067.isShortRangeDependent_quadraticLinearComb_of_bdd`.

## Source correspondence

Corresponds to `Arxiv.tex`:
- Definition 1 (`\label{def.medium_range}`, `Arxiv.tex:236-247`): `IsMediumRangeDependent`,
  `IsShortRangeDependent`, `IsShortRangeDependentScalar`.
- Equation `\label{eq.cov}` (`Arxiv.tex:262-265`): `mediumRangeDependent_cov_decay`.
- Lemma 1 (`\label{lemma.linear_comb}`, `\label{eq.truncate}`, `Arxiv.tex:272-295`):
  `mediumRangeDependent_linearComb_bound`, `mediumRangeDependent_linearComb_condExp_bound`,
  `shortRangeDependent_linearComb_bound`, `shortRangeDependent_linearComb_condExp_bound`.
- Lemma 2(i) (`\label{lemma.recog}`, `Arxiv.tex:307-322`, proof `Arxiv.tex:844-917`):
  `quadraticCombFunctional`, `supPhysDepCoeff_quadraticComb_tail_le`,
  `isMediumRangeDependent_quadraticLinearComb`, `isShortRangeDependent_quadraticLinearComb_of_bdd`.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Medium and short range dependence and linear-combination bounds -/

section MediumRangeDependence

variable {E : Type*} [MeasurableSpace E]

/-- **$(m, \alpha, \beta)$-medium range dependence** for a triangular array of non-stationary
causal processes $X_{T, i, j} = g_{T, i, j}(e_i, e_{i - 1}, \dots)$: requires $m \ge 4$,
$\alpha > 1$, $\beta \ge 0$, measurability, $L^m$ integrability, zero mean, and per-$T$ uniform
$L^m$ boundedness at every sample size $T$, together with asymptotic uniform $L^m$ boundedness
and $(1 + k)^\alpha \sum_{l = k}^\infty \delta_m(l) \le C_2 T^\beta$ eventually in $T$. -/
def IsMediumRangeDependent {ι : ℕ → Type*} (μ : ℕ → ℤ → Measure E)
    (g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ) (m α β : ℝ) : Prop :=
  4 ≤ m ∧ 1 < α ∧ 0 ≤ β ∧ (∀ T i j, Measurable (g T i j)) ∧
  (∀ T i j, MemLp (causalProcess (g T i j) i) (ENNReal.ofReal m)
    (Measure.infinitePi (μ T))) ∧
  (∀ T i j, ∫ ω, causalProcess (g T i j) i ω ∂Measure.infinitePi (μ T) = 0) ∧
  (∀ T, ∃ B ≥ 0, ∀ i j,
    (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
      (Measure.infinitePi (μ T))).toReal ≤ B) ∧
  (∃ C₁ ≥ 0, ∀ᶠ T in atTop, ∀ i j,
    (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
      (Measure.infinitePi (μ T))).toReal ≤ C₁) ∧
  (∃ C₂ ≥ 0, ∀ᶠ T in atTop,
    (∀ l : ℕ, BddAbove (Set.range fun p : ℤ × ι T ↦
      physDepCoeff (g T p.1 p.2) (μ T) (ENNReal.ofReal m) p.1 (l : ℤ))) ∧
    (∀ k : ℕ, Summable (fun l : ℕ ↦
        supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ)) ∧
      (1 + (k : ℝ)) ^ α * ∑' l : ℕ,
        supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ) ≤
          C₂ * (T : ℝ) ^ β))

lemma isMediumRangeDependent_def {ι : ℕ → Type*} (μ : ℕ → ℤ → Measure E)
    (g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ) (m α β : ℝ) :
    IsMediumRangeDependent μ g m α β =
      (4 ≤ m ∧ 1 < α ∧ 0 ≤ β ∧ (∀ T i j, Measurable (g T i j)) ∧
      (∀ T i j, MemLp (causalProcess (g T i j) i) (ENNReal.ofReal m)
        (Measure.infinitePi (μ T))) ∧
      (∀ T i j, ∫ ω, causalProcess (g T i j) i ω ∂Measure.infinitePi (μ T) = 0) ∧
      (∀ T, ∃ B ≥ 0, ∀ i j,
        (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
          (Measure.infinitePi (μ T))).toReal ≤ B) ∧
      (∃ C₁ ≥ 0, ∀ᶠ T in atTop, ∀ i j,
        (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
          (Measure.infinitePi (μ T))).toReal ≤ C₁) ∧
      (∃ C₂ ≥ 0, ∀ᶠ T in atTop,
        (∀ l : ℕ, BddAbove (Set.range fun p : ℤ × ι T ↦
          physDepCoeff (g T p.1 p.2) (μ T) (ENNReal.ofReal m) p.1 (l : ℤ))) ∧
        (∀ k : ℕ, Summable (fun l : ℕ ↦
            supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ)) ∧
          (1 + (k : ℝ)) ^ α * ∑' l : ℕ,
            supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ) ≤
              C₂ * (T : ℝ) ^ β))) := by rfl

@[grind =]
lemma isMediumRangeDependent_iff {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β : ℝ} :
    IsMediumRangeDependent μ g m α β ↔
      4 ≤ m ∧ 1 < α ∧ 0 ≤ β ∧ (∀ T i j, Measurable (g T i j)) ∧
      (∀ T i j, MemLp (causalProcess (g T i j) i) (ENNReal.ofReal m)
        (Measure.infinitePi (μ T))) ∧
      (∀ T i j, ∫ ω, causalProcess (g T i j) i ω ∂Measure.infinitePi (μ T) = 0) ∧
      (∀ T, ∃ B ≥ 0, ∀ i j,
        (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
          (Measure.infinitePi (μ T))).toReal ≤ B) ∧
      (∃ C₁ ≥ 0, ∀ᶠ T in atTop, ∀ i j,
        (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
          (Measure.infinitePi (μ T))).toReal ≤ C₁) ∧
      (∃ C₂ ≥ 0, ∀ᶠ T in atTop,
        (∀ l : ℕ, BddAbove (Set.range fun p : ℤ × ι T ↦
          physDepCoeff (g T p.1 p.2) (μ T) (ENNReal.ofReal m) p.1 (l : ℤ))) ∧
        (∀ k : ℕ, Summable (fun l : ℕ ↦
            supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ)) ∧
          (1 + (k : ℝ)) ^ α * ∑' l : ℕ,
            supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) ((k + l : ℕ) : ℤ) ≤
              C₂ * (T : ℝ) ^ β)) := by exact Iff.rfl

/-- Per-$T$ uniform $L^m$ boundedness together with eventual uniform $L^m$ boundedness yields a
single global $L^m$ bound valid across **all** `T : ℕ`, `i : ℤ`, and `j : ι T`. -/
theorem IsMediumRangeDependent.exists_forall_eLpNorm_le {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β : ℝ} (h : IsMediumRangeDependent μ g m α β) :
    ∃ C ≥ 0, ∀ T i j,
      (eLpNorm (causalProcess (g T i j) i) (ENNReal.ofReal m)
        (Measure.infinitePi (μ T))).toReal ≤ C := by
  obtain ⟨_, _, _, _, _, _, hB_all, ⟨C₁, hC₁, hC₁_ev⟩, _⟩ := isMediumRangeDependent_iff.mp h
  choose B hB_nn hB_le using hB_all
  rw [eventually_atTop] at hC₁_ev
  obtain ⟨T₀, hT₀⟩ := hC₁_ev
  refine ⟨C₁ + ∑ r ∈ Finset.range T₀, B r,
    add_nonneg hC₁ (Finset.sum_nonneg fun r _ ↦ hB_nn r), fun T i j ↦ ?_⟩
  by_cases hT : T₀ ≤ T
  · exact (hT₀ T hT i j).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ hB_nn r))
  · exact (hB_le T i j).trans (le_add_of_nonneg_of_le hC₁
      (Finset.single_le_sum (fun r _ ↦ hB_nn r) (Finset.mem_range.mpr (by omega))))

/-- **$(m, \alpha)$-short range dependence**: the $\beta = 0$ case of `IsMediumRangeDependent`. -/
def IsShortRangeDependent {ι : ℕ → Type*} (μ : ℕ → ℤ → Measure E)
    (g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ) (m α : ℝ) : Prop := IsMediumRangeDependent μ g m α 0

lemma isShortRangeDependent_def {ι : ℕ → Type*} (μ : ℕ → ℤ → Measure E)
    (g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ) (m α : ℝ) :
    IsShortRangeDependent μ g m α = IsMediumRangeDependent μ g m α 0 := by rfl

@[grind =] lemma isShortRangeDependent_iff {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α : ℝ} :
    IsShortRangeDependent μ g m α ↔ IsMediumRangeDependent μ g m α 0 := by exact Iff.rfl

/-- Univariate shorthand for `IsShortRangeDependent` with `ι T = Unit`. -/
def IsShortRangeDependentScalar (μ : ℕ → ℤ → Measure E) (g : ℕ → ℤ → (ℕ → E) → ℝ)
    (m α : ℝ) : Prop :=
  IsShortRangeDependent (ι := fun _ ↦ Unit) μ (fun T i _ ↦ g T i) m α

lemma isShortRangeDependentScalar_def (μ : ℕ → ℤ → Measure E) (g : ℕ → ℤ → (ℕ → E) → ℝ)
    (m α : ℝ) :
    IsShortRangeDependentScalar μ g m α =
      IsShortRangeDependent (ι := fun _ ↦ Unit) μ (fun T i _ ↦ g T i) m α := by rfl

@[grind =] lemma isShortRangeDependentScalar_iff {μ : ℕ → ℤ → Measure E}
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α : ℝ} :
    IsShortRangeDependentScalar μ g m α ↔
      IsMediumRangeDependent (ι := fun _ ↦ Unit) μ (fun T i _ ↦ g T i) m α 0 := by exact Iff.rfl

/-- **Uniform $L^m$ moment bound for linear combinations of medium range dependent variables.** -/
theorem mediumRangeDependent_linearComb_bound {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β : ℝ}
    (h : IsMediumRangeDependent μ g m α β) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (j : ι T) (a : ℤ → ℝ),
      (eLpNorm (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          fun ω ↦ a i * causalProcess (g T i j) i ω)
        (ENNReal.ofReal m) (Measure.infinitePi (μ T))).toReal ≤
        C * (T : ℝ) ^ β * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a i) ^ 2) := by
  obtain ⟨hm4, hα, hβ, hg_meas, hmem_all, hmean_all, _, ⟨C₁, hC₁, hC₁_ev⟩, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isMediumRangeDependent_iff.mp h
  refine ⟨(discreteBdgConst m) ^ (1 / m) * (C₁ + C₂),
    mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (add_nonneg hC₁ hC₂), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₁_ev, hdep_ev] with T hT1 hle ⟨hbdd, htail⟩ j a
  let δ : ℕ → ℝ := fun k ↦ supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) (k : ℤ)
  have hbdg := eLpNorm_sum_causalProcess_le (μ T) (g := fun i ↦ g T i j)
    (S := Finset.Icc (1 : ℤ) (T : ℤ)) (fun i _ ↦ hg_meas T i j) (by linarith)
    (fun i _ ↦ hmem_all T i j) (fun i _ ↦ hmean_all T i j) a hC₁ (fun i _ ↦ hle i j)
    (δ := δ) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)
    (by simpa only [δ, add_comm 1] using (htail 1).1)
    (fun i _ k ↦ physDepCoeff_le_supPhysDepCoeff (hbdd (k + 1)) i j)
  have h1leT : (1 : ℝ) ≤ (T : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hT1) hβ
  have hsum_le : ∑' k : ℕ, δ (k + 1) ≤ C₂ * (T : ℝ) ^ β := by
    have hpow1 : (1 : ℝ) ≤ (1 + ((1 : ℕ) : ℝ)) ^ α := Real.one_le_rpow (by norm_num) (by linarith)
    have hnn : 0 ≤ ∑' l : ℕ, δ (1 + l) := tsum_nonneg fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _
    rw [show (∑' k : ℕ, δ (k + 1)) = ∑' l : ℕ, δ (1 + l) from tsum_congr fun k ↦ by simp [add_comm]]
    exact (le_mul_of_one_le_left hnn hpow1).trans (htail 1).2
  exact hbdg.trans ((mul_le_mul_of_nonneg_left (by nlinarith : C₁ + ∑' k : ℕ, δ (k + 1) ≤
      (C₁ + C₂) * (T : ℝ) ^ β)
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (Real.sqrt_nonneg _))).trans_eq
    (by ring))

/-- **Uniform $L^m$ finite-lag truncation bound for linear combinations of medium range dependent
variables.** -/
theorem mediumRangeDependent_linearComb_condExp_bound {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β : ℝ}
    (h : IsMediumRangeDependent μ g m α β) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (j : ι T) (a : ℤ → ℝ) (s : ℕ),
      (1 + (s : ℝ)) ^ α *
        (eLpNorm (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            fun ω ↦ a i * (causalProcess (g T i j) i ω -
              (Measure.infinitePi (μ T))[causalProcess (g T i j) i |
                finiteLagSigma E i s] ω))
          (ENNReal.ofReal m) (Measure.infinitePi (μ T))).toReal ≤
        C * (T : ℝ) ^ β * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a i) ^ 2) := by
  obtain ⟨hm4, hα, _, hg_meas, hmem_all, _, _, _, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isMediumRangeDependent_iff.mp h
  refine ⟨(discreteBdgConst m) ^ (1 / m) * C₂,
    mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) hC₂, ?_⟩
  filter_upwards [hdep_ev] with T ⟨hbdd, htail⟩ j a s
  let δ : ℕ → ℝ := fun k ↦ supPhysDepCoeff (g T) (μ T) (ENNReal.ofReal m) (k : ℤ)
  have hbdg := eLpNorm_sum_causalProcess_sub_condExp_le (μ T) (g := fun i ↦ g T i j)
    (S := Finset.Icc (1 : ℤ) (T : ℤ)) (fun i _ ↦ hg_meas T i j) (by linarith)
    (fun i _ ↦ hmem_all T i j) a s (δ := δ) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)
    (htail (s + 1)).1 (fun i _ k ↦ physDepCoeff_le_supPhysDepCoeff (hbdd (s + 1 + k)) i j)
  have htail_le : (1 + (s : ℝ)) ^ α * ∑' k : ℕ, δ (s + 1 + k) ≤ C₂ * (T : ℝ) ^ β :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
      (tsum_nonneg fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)).trans (htail (s + 1)).2
  have hmul := mul_le_mul_of_nonneg_left hbdg
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (s : ℝ)) α)
  have hstep := mul_le_mul_of_nonneg_left htail_le
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le (1 / m))
      (Real.sqrt_nonneg (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a i) ^ 2)))
  linarith

/-- **Asymptotic polynomial autocovariance decay for medium range dependent sequences.** -/
theorem mediumRangeDependent_cov_decay {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β : ℝ}
    (h : IsMediumRangeDependent μ g m α β) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (i₁ i₂ : ℤ) (j₁ j₂ : ι T), i₁ < i₂ →
      (1 + ((i₂ - i₁ : ℤ) : ℝ)) ^ α *
        |∫ ω, causalProcess (g T i₁ j₁) i₁ ω * causalProcess (g T i₂ j₂) i₂ ω
          ∂Measure.infinitePi (μ T)| ≤ C * (T : ℝ) ^ β := by
  obtain ⟨hm4, _, _, hg_meas, hmem_all, hmean_all, _, ⟨C₁, hC₁, hC₁_ev⟩, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isMediumRangeDependent_iff.mp h
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hC₁_ev, hdep_ev] with T hle ⟨hbdd, htail⟩ i₁ i₂ j₁ j₂ h12
  have hcov := abs_integral_mul_causalProcess_le (μ T) (hg_meas T i₁ j₁) (hg_meas T i₂ j₂)
    (by linarith : 2 ≤ m) h12 (hmem_all T i₁ j₁) (hmem_all T i₂ j₂) (hmean_all T i₁ j₁)
    (hle i₁ j₁) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) (htail (i₂ - i₁).toNat).1
    (fun k ↦ physDepCoeff_le_supPhysDepCoeff (hbdd ((i₂ - i₁).toNat + k)) i₂ j₂)
  rw [show ((i₂ - i₁ : ℤ) : ℝ) = (((i₂ - i₁).toNat : ℕ) : ℝ) by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ i₂ - i₁)).symm]
  have hmul := mul_le_mul_of_nonneg_left hcov
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (((i₂ - i₁).toNat : ℕ) : ℝ)) α)
  have hstep := mul_le_mul_of_nonneg_left (htail (i₂ - i₁).toNat).2 hC₁
  linarith

/-- **Uniform $L^m$ moment bound for linear combinations of short range dependent variables.** -/
theorem shortRangeDependent_linearComb_bound {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α : ℝ}
    (h : IsShortRangeDependent μ g m α) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (j : ι T) (a : ℤ → ℝ),
      (eLpNorm (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          fun ω ↦ a i * causalProcess (g T i j) i ω)
        (ENNReal.ofReal m) (Measure.infinitePi (μ T))).toReal ≤
        C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a i) ^ 2) := by
  obtain ⟨C, hC, hev⟩ := mediumRangeDependent_linearComb_bound (isShortRangeDependent_iff.mp h)
  exact ⟨C, hC, hev.mono fun T hT j a ↦ by simpa only [Real.rpow_zero, mul_one] using hT j a⟩

/-- **Uniform $L^m$ finite-lag truncation bound for linear combinations of short range dependent
variables.** -/
theorem shortRangeDependent_linearComb_condExp_bound {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α : ℝ}
    (h : IsShortRangeDependent μ g m α) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (j : ι T) (a : ℤ → ℝ) (s : ℕ),
      (1 + (s : ℝ)) ^ α *
        (eLpNorm (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            fun ω ↦ a i * (causalProcess (g T i j) i ω -
              (Measure.infinitePi (μ T))[causalProcess (g T i j) i |
                finiteLagSigma E i s] ω))
          (ENNReal.ofReal m) (Measure.infinitePi (μ T))).toReal ≤
        C * Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (a i) ^ 2) := by
  obtain ⟨C, hC, hev⟩ :=
    mediumRangeDependent_linearComb_condExp_bound (isShortRangeDependent_iff.mp h)
  exact ⟨C, hC, hev.mono fun T hT j a s ↦ by simpa only [Real.rpow_zero, mul_one] using hT j a s⟩

end MediumRangeDependence

/-! ### Recognition of centered quadratic linear combinations -/

section QuadraticRecognition

variable {E : Type*} [MeasurableSpace E]

/-- Causal functional producing the centered quadratic linear combination
$Z_i = \sum_{j = 0}^d a_j (X_i X_{i - j} - \mathbb{E}[X_i X_{i - j}])$. -/
noncomputable def quadraticCombFunctional (g : ℤ → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℤ) (u : ℕ → E) : ℝ :=
  ∑ j : Fin (d + 1), a j * (g i u * g (i - (j.1 : ℤ)) (fun r ↦ u (r + j.1)) -
    ∫ ω, causalProcess (g i) i ω * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω
      ∂Measure.infinitePi μ)

lemma quadraticCombFunctional_def (g : ℤ → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℤ) : quadraticCombFunctional g μ d a i = fun u ↦
    ∑ j : Fin (d + 1), a j * (g i u * g (i - (j.1 : ℤ)) (fun r ↦ u (r + j.1)) -
      ∫ ω, causalProcess (g i) i ω * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω
        ∂Measure.infinitePi μ) := by rfl

@[simp, grind =] lemma quadraticCombFunctional_apply (g : ℤ → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℤ) (u : ℕ → E) : quadraticCombFunctional g μ d a i u =
    ∑ j : Fin (d + 1), a j * (g i u * g (i - (j.1 : ℤ)) (fun r ↦ u (r + j.1)) -
      ∫ ω, causalProcess (g i) i ω * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω
        ∂Measure.infinitePi μ) := by rfl

/-- Evaluating `causalProcess` on `quadraticCombFunctional` produces the centered quadratic
linear combination $\sum_{j = 0}^d a_j (X_i X_{i - j} - \mathbb{E}[X_i X_{i - j}])$. -/
theorem causalProcess_quadraticCombFunctional (g : ℤ → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d a i) i ω = ∑ j : Fin (d + 1), a j *
      (causalProcess (g i) i ω * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω -
        ∫ ω', causalProcess (g i) i ω' * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω'
          ∂Measure.infinitePi μ) := by
  simp only [causalProcess_apply, quadraticCombFunctional_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun r : ℕ ↦ ω (i - ((r + j.1 : ℕ) : ℤ))) = fun r : ℕ ↦ ω (i - (j.1 : ℤ) - (r : ℤ))
    from funext fun r ↦ congrArg ω (by push_cast; ring)]

/-- Measurability of the component functionals `g i` implies measurability of
`quadraticCombFunctional g μ d a i`. -/
theorem measurable_quadraticCombFunctional {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ i, Measurable (g i))
    (μ : ℤ → Measure E) (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℤ) :
    Measurable (quadraticCombFunctional g μ d a i) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
    (((hg i).mul ((hg (i - (j.1 : ℤ))).comp (Measurable.of_eval fun r ↦
      measurable_pi_apply (r + j.1)))).sub measurable_const)

private lemma sum_rpow_neg_shift_le {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ r ∈ Finset.range n, ((k + r : ℕ) : ℝ) ^ (-α) ≤ (α / (α - 1)) * (k : ℝ) ^ (1 - α) := by
  have hstep : ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
      ((m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := fun m hm ↦ by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let f : ℝ → ℝ := fun x ↦ x ^ (1 - α) / (1 - α)
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-α)) (by linarith)
      ((ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc (m : ℝ) ((m : ℝ) + 1)))
        fun x hx ↦ Or.inl (hmpos.trans_le hx.1).ne').div_const _)
      (fun x hx ↦ by
        convert (Real.hasDerivAt_rpow_const (p := 1 - α)
          (Or.inl (hmpos.trans hx.1).ne')).div_const (1 - α) using 1
        rw [show 1 - α - 1 = -α by ring]; field_simp [show (1 : ℝ) - α ≠ 0 by linarith])
    have hcpos : 0 < c := hmpos.trans hc.1
    have hle : ((m : ℝ) + 1) ^ (-α) ≤ c ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hcpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcpos α)
        (Real.rpow_le_rpow hcpos.le hc.2.le (by linarith))
    have hsl' : c ^ (-α) = (((m : ℝ) + 1) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) := by
      have h1 : c ^ (-α) = (((m : ℝ) + 1) ^ (1 - α) / (1 - α) - (m : ℝ) ^ (1 - α) / (1 - α)) /
          (((m : ℝ) + 1) - (m : ℝ)) := hsl
      rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, div_one, ← sub_div] at h1; exact h1
    have heq : c ^ (-α) = ((m : ℝ) ^ (1 - α) - ((m : ℝ) + 1) ^ (1 - α)) / (α - 1) := by
      rw [hsl', div_eq_div_iff (by linarith) (by linarith)]; ring
    simpa only [Nat.cast_add, Nat.cast_one] using hle.trans_eq heq
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  | succ n =>
    have hpart : ∀ N : ℕ, ∑ r ∈ Finset.range N, ((k + (r + 1) : ℕ) : ℝ) ^ (-α) ≤
        ((k : ℝ) ^ (1 - α) - ((k + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, show k + (N + 1) = k + N + 1 by omega]
        exact (add_le_add ih (hstep (k + N) (by omega))).trans_eq (by ring)
    have htel := (hpart n).trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by linarith))
    rw [Finset.sum_range_succ', Nat.add_zero]
    have h0 : (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
    have hEq : (k : ℝ) ^ (1 - α) / (α - 1) + (k : ℝ) ^ (1 - α) =
        (α / (α - 1)) * (k : ℝ) ^ (1 - α) := by
      field_simp [show (α : ℝ) - 1 ≠ 0 by linarith]; ring
    linarith

private lemma sum_max_sub_rpow_neg_le {α : ℝ} (hα : 2 < α) (d s₀ : ℕ) :
    (1 + (s₀ : ℝ)) ^ (α - 1) * ∑ j : Fin (d + 1), (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) ≤
      ((2 * α - 1) / (α - 1)) * (1 + (d : ℝ)) ^ α := by
  have hα1 : 1 < α := by linarith
  by_cases hsd : d ≤ s₀
  · have hbij : ∑ j : Fin (d + 1), (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) =
        ∑ r ∈ Finset.range (d + 1), (((1 + (s₀ - d)) + r : ℕ) : ℝ) ^ (-α) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α))]
      refine Finset.sum_bij (fun j _ ↦ d - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun r hr ↦ ⟨d - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega), by
          rw [Finset.mem_range] at hr; omega⟩)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; congr 1
                       exact_mod_cast (show 1 + (s₀ - j) = 1 + (s₀ - d) + (d - j) by omega))
    rw [hbij]
    have hsum := sum_rpow_neg_shift_le hα1 (k := 1 + (s₀ - d)) (by omega) (d + 1)
    have hpos : (0 : ℝ) < (1 + (s₀ - d : ℕ) : ℝ) := by positivity
    have hratio : (1 + (s₀ : ℝ)) / (1 + ((s₀ - d : ℕ) : ℝ)) ≤ 1 + (d : ℝ) := by
      rw [div_le_iff₀ hpos]
      have hcast : (s₀ : ℝ) = ((s₀ - d : ℕ) : ℝ) + (d : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hsd).symm
      nlinarith [Nat.cast_nonneg (α := ℝ) (s₀ - d), Nat.cast_nonneg (α := ℝ) d]
    have hmul : (1 + (s₀ : ℝ)) ^ (α - 1) * ((1 + (s₀ - d : ℕ) : ℝ)) ^ (1 - α) ≤
        (1 + (d : ℝ)) ^ α := by
      rw [show (1 : ℝ) - α = -(α - 1) by ring, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (by positivity) hpos.le]
      exact (Real.rpow_le_rpow (by positivity) hratio (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith))
    have hc : α / (α - 1) ≤ (2 * α - 1) / (α - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (1 + (s₀ : ℝ)) ^ (α - 1) * _
        ≤ (1 + (s₀ : ℝ)) ^ (α - 1) * ((α / (α - 1)) * ((1 + (s₀ - d : ℕ) : ℝ)) ^ (1 - α)) := by
          gcongr; simpa only [Nat.cast_add, Nat.cast_one] using hsum
      _ = (α / (α - 1)) * ((1 + (s₀ : ℝ)) ^ (α - 1) * ((1 + (s₀ - d : ℕ) : ℝ)) ^ (1 - α)) := by ring
      _ ≤ ((2 * α - 1) / (α - 1)) * (1 + (d : ℝ)) ^ α :=
          mul_le_mul hc hmul (by positivity) (div_nonneg (by linarith) (by linarith))
  · push Not at hsd
    have hsplit : ∑ j : Fin (d + 1), (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) =
        ∑ r ∈ Finset.range (s₀ + 1), ((1 + r : ℕ) : ℝ) ^ (-α) + ((d - s₀ : ℕ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α)),
        ← Finset.sum_range_add_sum_Ico _ (by omega : s₀ + 1 ≤ d + 1)]
      congr 1
      · refine Finset.sum_bij (fun j _ ↦ s₀ - j)
          (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
          (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
          (fun r hr ↦ ⟨s₀ - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega), by
            rw [Finset.mem_range] at hr; omega⟩)
          (fun j _ ↦ by congr 1; push_cast; ring)
      · have hconst : ∀ j ∈ Finset.Ico (s₀ + 1) (d + 1),
            (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α) = 1 := fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, add_zero, Real.one_rpow]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
          show d + 1 - (s₀ + 1) = d - s₀ by omega]
    rw [hsplit]
    have hsum1 := sum_rpow_neg_shift_le hα1 (k := 1) le_rfl (s₀ + 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsum1
    have h1 : (1 + (s₀ : ℝ)) ^ (α - 1) ≤ (1 + (d : ℝ)) ^ (α - 1) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
    have h2 : (1 + (s₀ : ℝ)) ^ (α - 1) * ((d - s₀ : ℕ) : ℝ) ≤ (1 + (d : ℝ)) ^ α := by
      have hd1 : ((d - s₀ : ℕ) : ℝ) ≤ 1 + (d : ℝ) := by
        have hle : ((d - s₀ : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d s₀
        linarith
      calc (1 + (s₀ : ℝ)) ^ (α - 1) * ((d - s₀ : ℕ) : ℝ)
          ≤ (1 + (d : ℝ)) ^ (α - 1) * (1 + (d : ℝ)) :=
            mul_le_mul h1 hd1 (Nat.cast_nonneg _) (by positivity)
        _ = (1 + (d : ℝ)) ^ α := by
            rw [← Real.rpow_add_one (by positivity : (0 : ℝ) < 1 + (d : ℝ)).ne']; congr 1; ring
    have h3 : (1 + (s₀ : ℝ)) ^ (α - 1) ≤ (1 + (d : ℝ)) ^ α :=
      h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
        (by linarith))
    have hstep : (1 + (s₀ : ℝ)) ^ (α - 1) *
        ((∑ r ∈ Finset.range (s₀ + 1), ((1 + r : ℕ) : ℝ) ^ (-α)) + ((d - s₀ : ℕ) : ℝ)) ≤
        (α / (α - 1)) * (1 + (d : ℝ)) ^ α + (1 + (d : ℝ)) ^ α := by
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith)
          (by linarith)))) h2
    refine hstep.trans_eq ?_; field_simp [show (α : ℝ) - 1 ≠ 0 by linarith]; ring

private lemma eLpNorm_lagged_linComb_le (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)]
    {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ i, Measurable (g i)) {m α : ℝ} (hm : 2 ≤ m) (hα : 1 < α)
    {M K A : ℝ} (hM_nn : 0 ≤ M) (hA_nn : 0 ≤ A)
    (hmean : ∀ i, ∫ ω, causalProcess (g i) i ω ∂Measure.infinitePi μ = 0)
    (hmem : ∀ i, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ) ∧
      (eLpNorm (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ M)
    (hdep_bdd : ∀ l : ℕ, BddAbove (Set.range fun p : ℤ × Unit ↦
      physDepCoeff (g p.1) μ (ENNReal.ofReal m) p.1 (l : ℤ)))
    (hdep_tail : Summable (fun l : ℕ ↦
        supPhysDepCoeff (fun i (_ : Unit) ↦ g i) μ (ENNReal.ofReal m) ((1 + l : ℕ) : ℤ)) ∧
      (1 + ((1 : ℕ) : ℝ)) ^ α * ∑' l : ℕ,
        supPhysDepCoeff (fun i (_ : Unit) ↦ g i) μ (ENNReal.ofReal m) ((1 + l : ℕ) : ℤ) ≤ K)
    (d : ℕ) (b : Fin (d + 1) → ℝ) (hb_sq : ∑ j : Fin (d + 1), (b j) ^ 2 ≤ A ^ 2) (i : ℤ) :
    MemLp (fun ω ↦ ∑ j : Fin (d + 1), b j * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω)
      (ENNReal.ofReal m) (Measure.infinitePi μ) ∧
    (eLpNorm (fun ω ↦ ∑ j : Fin (d + 1),
        b j * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω)
      (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * A * (M + K) := by
  let S : Finset ℤ := Finset.Icc (i - (d : ℤ)) i
  let w : ℤ → ℝ := fun t ↦ if h : 0 ≤ i - t ∧ (i - t).toNat < d + 1 then
    b ⟨(i - t).toNat, h.2⟩ else 0
  have hbij : ∀ F : ℤ → ℝ → ℝ, ∑ j : Fin (d + 1), F (i - (j.1 : ℤ)) (b j) =
      ∑ t ∈ S, F t (w t) := fun F ↦
    Finset.sum_bij (fun (j : Fin (d + 1)) _ ↦ i - (j.1 : ℤ))
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (show _ = _ by omega))
      (fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        exact ⟨⟨(i - t).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun j _ ↦ by
        have hc : 0 ≤ i - (i - (j.1 : ℤ)) ∧ (i - (i - (j.1 : ℤ))).toNat < d + 1 := by omega
        simp only [w, dite_eq_left hc]
        congr 2; exact Fin.ext (show _ = _ by dsimp only; omega))
  have hsum_eq : (fun ω ↦ ∑ j : Fin (d + 1),
      b j * causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω) =
      ∑ t ∈ S, fun ω ↦ w t * causalProcess (g t) t ω := by
    ext ω; simp only [Finset.sum_apply]; exact hbij fun t c ↦ c * causalProcess (g t) t ω
  have hw_sq : ∑ t ∈ S, (w t) ^ 2 = ∑ j : Fin (d + 1), (b j) ^ 2 := (hbij fun _ c ↦ c ^ 2).symm
  rw [hsum_eq]; refine ⟨memLp_finsetSum' S fun t _ ↦ (hmem t).1.const_mul (w t), ?_⟩
  let δ : ℕ → ℝ := fun l ↦ supPhysDepCoeff (fun r (_ : Unit) ↦ g r) μ (ENNReal.ofReal m) (l : ℤ)
  have hbdg := eLpNorm_sum_causalProcess_le μ (g := g) (S := S) (fun t _ ↦ hg t) hm
    (fun t _ ↦ (hmem t).1) (fun t _ ↦ hmean t) w hM_nn (fun t _ ↦ (hmem t).2)
    (δ := δ) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)
    (by simpa only [δ, add_comm 1] using hdep_tail.1)
    (fun t _ l ↦ physDepCoeff_le_supPhysDepCoeff (g := fun r (_ : Unit) ↦ g r)
      (hdep_bdd (l + 1)) t ())
  rw [hw_sq] at hbdg
  have hδK : ∑' l : ℕ, δ (l + 1) ≤ K := by
    have h1 : (1 : ℝ) ≤ (1 + ((1 : ℕ) : ℝ)) ^ α := Real.one_le_rpow (by norm_num) (by linarith)
    rw [show (∑' l : ℕ, δ (l + 1)) = ∑' l : ℕ, δ (1 + l) from tsum_congr fun l ↦ by simp [add_comm]]
    exact (le_mul_of_one_le_left (tsum_nonneg fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) h1).trans
      hdep_tail.2
  have hsqrt : Real.sqrt (∑ j : Fin (d + 1), (b j) ^ 2) ≤ A := by
    rw [← Real.sqrt_sq hA_nn]; exact Real.sqrt_le_sqrt hb_sq
  exact hbdg.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt
    (Real.rpow_nonneg (discreteBdgConst_pos m).le _)) (add_le_add_right hδK M)
    (add_nonneg hM_nn (tsum_nonneg fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _))
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) hA_nn))

/-- **Non-asymptotic physical-dependence tail bound for quadratic linear combinations.** -/
theorem supPhysDepCoeff_quadraticComb_tail_le {ι : Type*} (μ : ℤ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ i, Measurable (g i))
    {m α : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (d : ℕ) (a : ι → Fin (d + 1) → ℝ)
    {M K A : ℝ} (hM_nn : 0 ≤ M) (hK_nn : 0 ≤ K) (hA_nn : 0 ≤ A)
    (hmean : ∀ i, ∫ ω, causalProcess (g i) i ω ∂Measure.infinitePi μ = 0)
    (hmem : ∀ i, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ) ∧
      (eLpNorm (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ M)
    (hdep_bdd : ∀ l : ℕ, BddAbove (Set.range fun p : ℤ × Unit ↦
      physDepCoeff (g p.1) μ (ENNReal.ofReal m) p.1 (l : ℤ)))
    (hdep_tail : ∀ k : ℕ,
      Summable (fun l : ℕ ↦
        supPhysDepCoeff (fun i (_ : Unit) ↦ g i) μ (ENNReal.ofReal m) ((k + l : ℕ) : ℤ)) ∧
      (1 + (k : ℝ)) ^ α * ∑' l : ℕ,
        supPhysDepCoeff (fun i (_ : Unit) ↦ g i) μ (ENNReal.ofReal m) ((k + l : ℕ) : ℤ) ≤ K)
    (ha_sq : ∀ k : ι, ∑ j : Fin (d + 1), (a k j) ^ 2 ≤ A ^ 2) :
    let Z : ℤ → ι → (ℕ → E) → ℝ := fun i k ↦ quadraticCombFunctional g μ d (a k) i
    (∀ s : ℕ, BddAbove (Set.range fun p : ℤ × ι ↦
      physDepCoeff (Z p.1 p.2) μ (ENNReal.ofReal (m / 2)) p.1 (s : ℤ))) ∧
    (∀ s₀ : ℕ,
      Summable (fun l : ℕ ↦
        supPhysDepCoeff Z μ (ENNReal.ofReal (m / 2)) ((s₀ + l : ℕ) : ℤ)) ∧
      (1 + (s₀ : ℝ)) ^ (α - 1) *
        ∑' l : ℕ, supPhysDepCoeff Z μ (ENNReal.ofReal (m / 2)) ((s₀ + l : ℕ) : ℤ) ≤
          (((discreteBdgConst m) ^ (1 / m) * (M + K) +
            M * ((2 * α - 1) / (α - 1))) * A * K) * (1 + (d : ℝ)) ^ α) := by
  intro Z; set P : Measure (ℤ → E) := Measure.infinitePi μ; set Q := P.prod P
  have hm0 : 0 < m := by linarith
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  have hm21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 2)
  let δ : ℕ → ℝ := fun l ↦ supPhysDepCoeff (fun i (_ : Unit) ↦ g i) μ (ENNReal.ofReal m) (l : ℤ)
  have hδ_nn : ∀ l, 0 ≤ δ l := fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _
  have ha_abs : ∀ k j, |a k j| ≤ A := fun k j ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hA_nn]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j' _ ↦ sq_nonneg (a k j'))
      (Finset.mem_univ j)).trans (ha_sq k))
  let U : ℕ → ℝ := fun s ↦ ((discreteBdgConst m) ^ (1 / m) * (M + K)) * A * δ s +
    M * A * ∑ j : Fin (d + 1), if j.1 ≤ s then δ (s - j.1) else 0
  have hU_nn : ∀ s, 0 ≤ U s := fun s ↦ add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (add_nonneg hM_nn hK_nn)) hA_nn) (hδ_nn s))
    (mul_nonneg (mul_nonneg hM_nn hA_nn) (Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [hδ_nn _, le_rfl]))
  have hphys_le : ∀ (i : ℤ) (k : ι) (s : ℕ),
      physDepCoeff (Z i k) μ (ENNReal.ofReal (m / 2)) i (s : ℤ) ≤ U s := fun i k s ↦ by
    let X : ℤ → (ℤ → E) × (ℤ → E) → ℝ := fun t w ↦ causalProcess (g t) t w.1
    let Xc : ℤ → ℤ → (ℤ → E) × (ℤ → E) → ℝ := fun t l w ↦ coupledCausalProcess (g t) t l w
    let L1 : (ℤ → E) × (ℤ → E) → ℝ := fun w ↦ ∑ j : Fin (d + 1), a k j * X (i - (j.1 : ℤ)) w
    let L2 : (ℤ → E) × (ℤ → E) → ℝ := fun w ↦ ∑ j : Fin (d + 1),
      a k j * (X (i - (j.1 : ℤ)) w - Xc (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ)) w)
    have hdiff_eq : (fun w : (ℤ → E) × (ℤ → E) ↦
        causalProcess (Z i k) i w.1 - coupledCausalProcess (Z i k) i (s : ℤ) w) =
        (fun w ↦ (X i w - Xc i (s : ℤ) w) * L1 w) + (fun w ↦ Xc i (s : ℤ) w * L2 w) := by
      ext w; simp only [Pi.add_apply, coupledCausalProcess_of_nonneg _ (Int.natCast_nonneg s),
        X, Xc, L1, L2]
      rw [causalProcess_quadraticCombFunctional, causalProcess_quadraticCombFunctional]
      have hterm (j : Fin (d + 1)) : causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ))
          (Function.update w.1 (i - (s : ℤ)) (w.2 (i - (s : ℤ)))) =
          coupledCausalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ)) w := by
        by_cases hjs : (j.1 : ℤ) ≤ (s : ℤ)
        · rw [coupledCausalProcess_of_nonneg _ (by omega),
            show i - (j.1 : ℤ) - ((s : ℤ) - (j.1 : ℤ)) = i - (s : ℤ) by ring]
        · rw [coupledCausalProcess_of_lt _ (by omega)]; simp only [causalProcess_apply]
          congr 1; ext r; exact Function.update_of_ne (by omega) _ _
      simp_rw [hterm]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlin := eLpNorm_lagged_linComb_le μ hg (by linarith) (by linarith) hM_nn hA_nn hmean hmem
      hdep_bdd (hdep_tail 1) d (a k) (ha_sq k) i
    have hX_m (t : ℤ) : MemLp (X t) (ENNReal.ofReal m) Q :=
      (hmem t).1.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
    have hXc_m (t l : ℤ) : MemLp (Xc t l) (ENNReal.ofReal m) Q :=
      memLp_coupledCausalProcess (hg t) (hmem t).1 l
    have hL1_m : MemLp L1 (ENNReal.ofReal m) Q :=
      hlin.1.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
    have hL2_m : MemLp L2 (ENNReal.ofReal m) Q := by
      rw [show L2 = ∑ j : Fin (d + 1), a k j • (X (i - (j.1 : ℤ)) -
        Xc (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ))) by ext w; simp [L2, smul_eq_mul]]
      exact memLp_finsetSum' Finset.univ fun j _ ↦ ((hX_m _).sub (hXc_m _ _)).const_smul _
    have hP1 := eLpNorm_mul_half_le hm0 ((hX_m i).sub (hXc_m i (s : ℤ))) hL1_m
    have hP2 := eLpNorm_mul_half_le hm0 (hXc_m i (s : ℤ)) hL2_m
    have hP1_le : (eLpNorm (fun w ↦ (X i w - Xc i (s : ℤ) w) * L1 w)
        (ENNReal.ofReal (m / 2)) Q).toReal ≤
        ((discreteBdgConst m) ^ (1 / m) * (M + K)) * A * δ s := by
      refine hP1.2.trans ?_
      have h1 : (eLpNorm (fun w ↦ X i w - Xc i (s : ℤ) w) (ENNReal.ofReal m) Q).toReal ≤ δ s := by
        change (eLpNorm (fun w ↦ causalProcess (g i) i w.1 -
          coupledCausalProcess (g i) i (s : ℤ) w) (ENNReal.ofReal m) Q).toReal ≤ δ s
        rw [← physDepCoeff_def]
        exact physDepCoeff_le_supPhysDepCoeff (g := fun r (_ : Unit) ↦ g r) (hdep_bdd s) i ()
      have h2 : (eLpNorm L1 (ENNReal.ofReal m) Q).toReal ≤
          (discreteBdgConst m) ^ (1 / m) * A * (M + K) := by
        rw [show L1 = (fun ω ↦ ∑ j : Fin (d + 1), a k j *
          causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω) ∘ Prod.fst from rfl,
          eLpNorm_comp_measurePreserving hlin.1.aestronglyMeasurable
            (measurePreserving_fst (μ := P) (ν := P))]; exact hlin.2
      exact (mul_le_mul h1 h2 ENNReal.toReal_nonneg (hδ_nn s)).trans_eq (by ring)
    have hP2_le : (eLpNorm (fun w ↦ Xc i (s : ℤ) w * L2 w) (ENNReal.ofReal (m / 2)) Q).toReal ≤
        M * A * ∑ j : Fin (d + 1), if j.1 ≤ s then δ (s - j.1) else 0 := by
      refine hP2.2.trans ?_
      have h1 : (eLpNorm (Xc i (s : ℤ)) (ENNReal.ofReal m) Q).toReal ≤ M := by
        rw [eLpNorm_coupledCausalProcess_eq (hg i) μ (ENNReal.ofReal m) i (s : ℤ)]; exact (hmem i).2
      have h2 : (eLpNorm L2 (ENNReal.ofReal m) Q).toReal ≤
          A * ∑ j : Fin (d + 1), if j.1 ≤ s then δ (s - j.1) else 0 := by
        rw [show L2 = ∑ j : Fin (d + 1), a k j • (X (i - (j.1 : ℤ)) -
          Xc (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ))) by ext w; simp [L2, smul_eq_mul]]
        refine (eLpNorm_toReal_sum_le hm1 fun j _ ↦
          ((hX_m _).sub (hXc_m _ _)).const_smul (a k j)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _)]
        have htl : (eLpNorm (X (i - (j.1 : ℤ)) - Xc (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ)))
            (ENNReal.ofReal m) Q).toReal ≤ if j.1 ≤ s then δ (s - j.1) else 0 := by
          change (eLpNorm (fun w ↦ causalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) w.1 -
            coupledCausalProcess (g (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ((s : ℤ) - (j.1 : ℤ)) w)
            (ENNReal.ofReal m) Q).toReal ≤ _
          rw [← physDepCoeff_def]
          split_ifs with hjs
          · rw [show (s : ℤ) - (j.1 : ℤ) = ((s - j.1 : ℕ) : ℤ) by omega]
            exact physDepCoeff_le_supPhysDepCoeff (g := fun r (_ : Unit) ↦ g r)
              (hdep_bdd (s - j.1)) (i - (j.1 : ℤ)) ()
          · exact le_of_eq (physDepCoeff_of_lt_zero _ _ _ _ (by omega))
        exact mul_le_mul (ha_abs k j) htl ENNReal.toReal_nonneg hA_nn
      exact (mul_le_mul h1 h2 ENNReal.toReal_nonneg hM_nn).trans_eq (by ring)
    rw [physDepCoeff_def, hdiff_eq]
    exact (eLpNorm_toReal_add_le hm21 hP1.1 hP2.1).trans (add_le_add hP1_le hP2_le)
  have hZ_bdd : ∀ s : ℕ, BddAbove (Set.range fun p : ℤ × ι ↦
      physDepCoeff (Z p.1 p.2) μ (ENNReal.ofReal (m / 2)) p.1 (s : ℤ)) := fun s ↦
    ⟨U s, by rintro _ ⟨⟨i, k⟩, rfl⟩; exact hphys_le i k s⟩
  have hsup_le : ∀ s : ℕ, supPhysDepCoeff Z μ (ENNReal.ofReal (m / 2)) (s : ℤ) ≤ U s := fun s ↦ by
    rw [supPhysDepCoeff_def]
    rcases Set.eq_empty_or_nonempty
        (Set.range fun p : ℤ × ι ↦
          physDepCoeff (Z p.1 p.2) μ (ENNReal.ofReal (m / 2)) p.1 (s : ℤ)) with he | hne
    · rw [he, Real.sSup_empty]; exact hU_nn s
    · exact csSup_le hne fun _ ⟨⟨i, k⟩, h⟩ ↦ h ▸ hphys_le i k s
  refine ⟨hZ_bdd, fun s₀ ↦ ?_⟩
  have hsum_j : ∀ j : Fin (d + 1),
      Summable (fun l : ℕ ↦ if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) ∧
      ∑' l : ℕ, (if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) ≤
        K * (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) := fun j ↦ by
    have hsh : Summable (fun l : ℕ ↦ if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) := by
      rw [← summable_nat_add_iff (j.1 - s₀)]
      exact (hdep_tail (s₀ - j.1)).1.congr fun l ↦ by
        rw [ite_eq_left (by omega : j.1 ≤ s₀ + (l + (j.1 - s₀)))]; congr 1; omega
    refine ⟨hsh, ?_⟩
    have htsum_eq : ∑' l : ℕ, (if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) =
        ∑' l : ℕ, δ ((s₀ - j.1) + l) := by
      rw [← hsh.sum_add_tsum_nat_add (j.1 - s₀),
        Finset.sum_eq_zero fun l hl ↦ ite_eq_right (by rw [Finset.mem_range] at hl; omega),
        zero_add]
      exact tsum_congr fun l ↦ by
        rw [ite_eq_left (by omega : j.1 ≤ s₀ + (l + (j.1 - s₀)))]; congr 1; omega
    rw [htsum_eq, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) α), mul_comm]
    exact (hdep_tail (s₀ - j.1)).2
  have hU_sum : Summable (fun l : ℕ ↦ U (s₀ + l)) :=
    ((hdep_tail s₀).1.mul_left _).add
      ((summable_sum (s := Finset.univ) fun j _ ↦ (hsum_j j).1).mul_left _)
  have hZ_sum : Summable (fun l : ℕ ↦
      supPhysDepCoeff Z μ (ENNReal.ofReal (m / 2)) ((s₀ + l : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) (fun l ↦ hsup_le (s₀ + l))
      hU_sum
  refine ⟨hZ_sum, ?_⟩
  have hU_tsum : ∑' l : ℕ, U (s₀ + l) ≤
      ((discreteBdgConst m) ^ (1 / m) * (M + K)) * A * (∑' l : ℕ, δ (s₀ + l)) +
      M * A * K * ∑ j : Fin (d + 1), (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) := by
    have heq : ∑' l : ℕ, U (s₀ + l) =
        ((discreteBdgConst m) ^ (1 / m) * (M + K)) * A * (∑' l : ℕ, δ (s₀ + l)) +
        M * A * ∑ j : Fin (d + 1), ∑' l : ℕ, (if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) := by
      dsimp only [U]
      rw [Summable.tsum_add ((hdep_tail s₀).1.mul_left _)
        ((summable_sum fun j _ ↦ (hsum_j j).1).mul_left _), tsum_mul_left, tsum_mul_left,
        Summable.tsum_finsetSum fun j _ ↦ (hsum_j j).1]
    rw [heq]; refine add_le_add le_rfl ?_
    have hsum_le : ∑ j : Fin (d + 1), ∑' l : ℕ, (if j.1 ≤ s₀ + l then δ (s₀ + l - j.1) else 0) ≤
        K * ∑ j : Fin (d + 1), (1 + ((s₀ - j.1 : ℕ) : ℝ)) ^ (-α) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hsum_j j).2
    exact (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hM_nn hA_nn)).trans_eq (by ring)
  have h1 : (1 + (s₀ : ℝ)) ^ (α - 1) * (∑' l : ℕ, δ (s₀ + l)) ≤ K * (1 + (d : ℝ)) ^ α := by
    calc (1 + (s₀ : ℝ)) ^ (α - 1) * (∑' l : ℕ, δ (s₀ + l))
        ≤ (1 + (s₀ : ℝ)) ^ α * (∑' l : ℕ, δ (s₀ + l)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
            (by linarith [Nat.cast_nonneg (α := ℝ) s₀]) (by linarith)) (tsum_nonneg fun _ ↦ hδ_nn _)
      _ ≤ K := (hdep_tail s₀).2
      _ ≤ K * (1 + (d : ℝ)) ^ α := le_mul_of_one_le_right hK_nn
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith))
  have htot := (hZ_sum.tsum_le_tsum (fun l ↦ hsup_le (s₀ + l)) hU_sum).trans hU_tsum
  have hmul := mul_le_mul_of_nonneg_left htot
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + s₀) (α - 1))
  have hterm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (discreteBdgConst_pos m).le (1 / m)) (add_nonneg hM_nn hK_nn)) hA_nn)
  have hterm2 := mul_le_mul_of_nonneg_left (sum_max_sub_rpow_neg_le hα d s₀)
    (mul_nonneg (mul_nonneg hM_nn hA_nn) hK_nn)
  linarith

/-- **Recognition of centered quadratic linear combinations of short-range dependent sequences.**
If $(X_{T, i})$ is $(m, \alpha)$-short range dependent with $m \ge 8$ and $\alpha > 2$, $d_T =
O(T^{\mathcal{B}})$ for $\mathcal{B} \ge 0$, and $\max_k \sum_{j = 0}^{d_T} a_{T, k, j}^2 = O(1)$,
then $Z_{T, i, k} = \sum_{j = 0}^{d_T} a_{T, k, j}(X_{T, i} X_{T, i - j} -
\mathbb{E}[X_{T, i} X_{T, i - j}])$ is $(m / 2, \alpha - 1, \alpha \mathcal{B})$-medium range
dependent. -/
theorem isMediumRangeDependent_quadraticLinearComb {ι : ℕ → Type*} [∀ T, Finite (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α ℬ : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2) :
    IsMediumRangeDependent μ (fun T i k ↦ quadraticCombFunctional (g T) (μ T) (d T) (a T k) i)
      (m / 2) (α - 1) (α * ℬ) := by
  obtain ⟨_, _, _, hg_meas, hmem_all, hmean_all, hB_all, ⟨C₁, hC₁, hC₁_ev⟩, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isShortRangeDependentScalar_iff.mp hX
  obtain ⟨Cd, hCd, hd_ev⟩ := hd; obtain ⟨Ca, hCa, ha_ev⟩ := ha
  have hm0 : 0 < m := by linarith
  have hm21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 2)
  have hterm_mem : ∀ T (i : ℤ) (j : Fin (d T + 1)),
      MemLp (fun ω ↦ causalProcess (g T i) i ω *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω)
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) := fun T i j ↦
    (eLpNorm_mul_half_le hm0 (hmem_all T i ()) (hmem_all T (i - (j.1 : ℤ)) ())).1
  rw [isMediumRangeDependent_iff]
  refine ⟨by linarith, by linarith, mul_nonneg (by linarith) hℬ,
    fun T i k ↦ measurable_quadraticCombFunctional (fun r ↦ hg_meas T r ()) (μ T) (d T) (a T k) i,
    fun T i k ↦ ?_, fun T i k ↦ ?_, fun T ↦ ?_, ?_, ?_⟩
  · rw [show causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i =
      ∑ j : Fin (d T + 1), fun ω ↦ a T k j * (causalProcess (g T i) i ω *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω -
        ∫ ω', causalProcess (g T i) i ω' *
          causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂Measure.infinitePi (μ T)) from
      funext fun ω ↦ by
        rw [causalProcess_quadraticCombFunctional]; simp only [Finset.sum_apply]]
    exact memLp_finsetSum' Finset.univ fun j _ ↦
      ((hterm_mem T i j).sub (memLp_const _)).const_mul (a T k j)
  · simp_rw [causalProcess_quadraticCombFunctional]
    have hint : ∀ j : Fin (d T + 1), Integrable (fun ω ↦
        causalProcess (g T i) i ω * causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω)
        (Measure.infinitePi (μ T)) := fun j ↦ (hterm_mem T i j).integrable hm21
    have hc_int (j : Fin (d T + 1)) := integrable_const (μ := Measure.infinitePi (μ T))
      (∫ ω', causalProcess (g T i) i ω' *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂Measure.infinitePi (μ T))
    have hsum_int := integral_finsetSum Finset.univ (μ := Measure.infinitePi (μ T))
      fun (j : Fin (d T + 1)) _ ↦ ((hint j).sub (hc_int j)).const_mul (a T k j)
    simpa only [Finset.sum_apply, Pi.sub_apply] using
      hsum_int.trans (Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul]; dsimp only [Pi.sub_apply]
        rw [integral_sub (hint j) (hc_int j), integral_const, probReal_univ, one_smul, sub_self,
          mul_zero])
  · let _ : Fintype (ι T) := Fintype.ofFinite (ι T)
    obtain ⟨BX, hBX_nn, hBX⟩ := hB_all T
    let P : Measure (ℤ → E) := Measure.infinitePi (μ T)
    let Atot : ℝ := ∑ k' : ι T, ∑ j : Fin (d T + 1), |a T k' j|
    have hAtot_nn : 0 ≤ Atot :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨Atot * (2 * BX ^ 2), mul_nonneg hAtot_nn (by positivity), fun i k ↦ ?_⟩
    let F : Fin (d T + 1) → (ℤ → E) → ℝ := fun j ω ↦ causalProcess (g T i) i ω *
      causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω - ∫ ω', causalProcess (g T i) i ω' *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P
    have hF_mem : ∀ j : Fin (d T + 1), MemLp (F j) (ENNReal.ofReal (m / 2)) P ∧
        (eLpNorm (F j) (ENNReal.ofReal (m / 2)) P).toReal ≤ 2 * BX ^ 2 := fun j ↦ by
      have hprod := eLpNorm_mul_half_le hm0 (hmem_all T i ()) (hmem_all T (i - (j.1 : ℤ)) ())
      have hp_le : (eLpNorm (fun ω ↦ causalProcess (g T i) i ω *
          causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω) (ENNReal.ofReal (m / 2))
          P).toReal ≤ BX ^ 2 :=
        hprod.2.trans ((mul_le_mul (hBX i ()) (hBX _ ()) ENNReal.toReal_nonneg hBX_nn).trans_eq
          (sq BX).symm)
      set μj : ℝ := ∫ ω', causalProcess (g T i) i ω' *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P
      have hμj : |μj| ≤ BX ^ 2 := by
        have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos
          (show MemLp _ (ENNReal.ofReal 1) P by
            rw [ENNReal.ofReal_one]; exact hprod.1.mono_exponent hm21)).2
        simp only [Real.rpow_one, ENNReal.ofReal_one] at h1
        have hmono := ENNReal.toReal_mono hprod.1.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le hm21 (f := fun ω ↦ causalProcess (g T i) i ω *
            causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω))
        exact (abs_integral_le_integral_abs.trans_eq h1).trans (hmono.trans hp_le)
      refine ⟨hprod.1.sub (memLp_const μj), ?_⟩
      rw [show F j = (fun ω ↦ causalProcess (g T i) i ω *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω) + fun _ ↦ -μj from
        funext fun ω ↦ sub_eq_add_neg _ _]
      refine (eLpNorm_toReal_add_le hm21 hprod.1 (memLp_const (-μj))).trans
        ((add_le_add hp_le ?_).trans_eq (two_mul (BX ^ 2)).symm)
      rw [eLpNorm_const (-μj) (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
        (IsProbabilityMeasure.ne_zero P)]
      simp [Real.eNorm_eq_ofReal_abs, hμj]
    rw [show causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i =
      ∑ j : Fin (d T + 1), a T k j • F j from funext fun ω ↦ by
        rw [causalProcess_quadraticCombFunctional]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F, P]]
    refine (eLpNorm_toReal_sum_le hm21 fun j _ ↦ (hF_mem j).1.const_smul (a T k j)).trans ?_
    have hsum1 : ∑ j : Fin (d T + 1),
        (eLpNorm (a T k j • F j) (ENNReal.ofReal (m / 2)) P).toReal ≤
        (∑ j : Fin (d T + 1), |a T k j|) * (2 * BX ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hF_mem j).2 (abs_nonneg _)
    exact hsum1.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k' : ι T ↦ ∑ j : Fin (d T + 1), |a T k' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)) (by positivity))
  · let Ccov : ℝ := Real.sqrt (C₁ ^ 4 + C₁ ^ 2 * C₂ ^ 2 * (α / (α - 1)))
    refine ⟨C₁ * ((discreteBdgConst m) ^ (1 / m) * Ca * (C₁ + C₂)) + Ca * Ccov,
      add_nonneg (mul_nonneg hC₁ (mul_nonneg (mul_nonneg (Real.rpow_nonneg
        (discreteBdgConst_pos m).le _) hCa) (add_nonneg hC₁ hC₂)))
        (mul_nonneg hCa (Real.sqrt_nonneg _)), ?_⟩
    filter_upwards [hC₁_ev, hdep_ev, ha_ev] with T hle ⟨hbdd, htail⟩ haT i k
    set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
    let δ : ℕ → ℝ := fun l ↦
      supPhysDepCoeff (fun r (_ : Unit) ↦ g T r) (μ T) (ENNReal.ofReal m) (l : ℤ)
    have hmem : ∀ r : ℤ, MemLp (causalProcess (g T r) r) (ENNReal.ofReal m) P ∧
        (eLpNorm (causalProcess (g T r) r) (ENNReal.ofReal m) P).toReal ≤ C₁ :=
      fun r ↦ ⟨hmem_all T r (), hle r ()⟩
    have hcov_sq : ∑ j : Fin (d T + 1), (∫ ω, causalProcess (g T i) i ω *
        causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω ∂P) ^ 2 ≤ Ccov ^ 2 := by
      have hterm : ∀ j : Fin (d T + 1), (∫ ω, causalProcess (g T i) i ω *
          causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω ∂P) ^ 2 ≤
          if j.1 = 0 then C₁ ^ 4 else C₁ ^ 2 * C₂ ^ 2 * ((1 + j.1 : ℕ) : ℝ) ^ (-α) := fun j ↦ by
        split_ifs with hj0
        · have h0 := eLpNorm_mul_half_le hm0 (hmem i).1 (hmem (i - (j.1 : ℤ))).1
          have hL1 : |∫ ω, causalProcess (g T i) i ω *
              causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω ∂P| ≤ C₁ ^ 2 := by
            have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos
              (show MemLp _ (ENNReal.ofReal 1) P by
                rw [ENNReal.ofReal_one]; exact h0.1.mono_exponent hm21)).2
            simp only [Real.rpow_one, ENNReal.ofReal_one] at h1
            have hmono := ENNReal.toReal_mono h0.1.eLpNorm_ne_top
              (eLpNorm_le_eLpNorm_of_exponent_le hm21 (f := fun ω ↦ causalProcess (g T i) i ω *
                causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω))
            exact (abs_integral_le_integral_abs.trans_eq h1).trans
              ((hmono.trans h0.2).trans ((mul_le_mul (hmem i).2 (hmem _).2
                ENNReal.toReal_nonneg hC₁).trans_eq (sq C₁).symm))
          simpa only [sq_abs, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hL1 2
        · have hlt : i - (j.1 : ℤ) < i := by omega
          have hcov := abs_integral_mul_causalProcess_le (μ T) (hg_meas T (i - (j.1 : ℤ)) ())
            (hg_meas T i ()) (by linarith) hlt (hmem (i - (j.1 : ℤ))).1 (hmem i).1
            (hmean_all T (i - (j.1 : ℤ)) ()) (hmem (i - (j.1 : ℤ))).2 (δ := δ)
            (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) (htail (i - (i - (j.1 : ℤ))).toNat).1
            (fun l ↦ physDepCoeff_le_supPhysDepCoeff (g := fun r (_ : Unit) ↦ g T r)
              (hbdd ((i - (i - (j.1 : ℤ))).toNat + l)) i ())
          rw [show (i - (i - (j.1 : ℤ))).toNat = j.1 by omega] at hcov
          have htail_j : ∑' l : ℕ, δ (j.1 + l) ≤ C₂ * (1 + (j.1 : ℝ)) ^ (-α) := by
            rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
              le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) α), mul_comm]
            simpa only [Real.rpow_zero, mul_one] using (htail j.1).2
          have habs : |∫ ω, causalProcess (g T i) i ω *
              causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω ∂P| ≤
              C₁ * C₂ * (1 + (j.1 : ℝ)) ^ (-α) := by
            rw [show (fun ω ↦ causalProcess (g T i) i ω *
              causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω) =
              fun ω ↦ causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω *
                causalProcess (g T i) i ω by ext ω; ring]
            exact hcov.trans ((mul_le_mul_of_nonneg_left htail_j hC₁).trans_eq (by ring))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (j.1 : ℝ)) ^ (-α)) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at hsq
          have hle1 : (1 + (j.1 : ℝ)) ^ (-α * 2) ≤ ((1 + j.1 : ℕ) : ℝ) ^ (-α) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j.1])
              (by linarith)
          exact hsq.trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
      rw [← Finset.mul_sum, show Ccov ^ 2 = C₁ ^ 4 + C₁ ^ 2 * C₂ ^ 2 * (α / (α - 1)) from
        Real.sq_sqrt (add_nonneg (by positivity) (mul_nonneg (by positivity)
          (div_nonneg (by linarith) (by linarith))))]
      gcongr
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((1 + (r + 1) : ℕ) : ℝ) ^ (-α))]
      have hsum := sum_rpow_neg_shift_le (by linarith : 1 < α) (k := 1) le_rfl (d T)
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsum
      exact (Finset.sum_le_sum fun r _ ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
        (by push_cast; linarith) (by linarith)).trans hsum
    let L : (ℤ → E) → ℝ := fun ω ↦ ∑ j : Fin (d T + 1),
      a T k j * causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω
    let c0 : ℝ := ∑ j : Fin (d T + 1), a T k j * ∫ ω', causalProcess (g T i) i ω' *
      causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P
    have hsplit : causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i =
        (fun ω ↦ causalProcess (g T i) i ω * L ω) + fun _ ↦ -c0 := by
      ext ω; simp only [causalProcess_quadraticCombFunctional, Pi.add_apply, L, c0,
        Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hL := eLpNorm_lagged_linComb_le (μ T) (fun r ↦ hg_meas T r ()) (by linarith : 2 ≤ m)
      (by linarith : 1 < α) hC₁ hCa (fun r ↦ hmean_all T r ()) hmem hbdd
      (by simpa only [Real.rpow_zero, mul_one] using htail 1) (d T) (a T k) (haT k) i
    have hprod := eLpNorm_mul_half_le hm0 (hmem i).1 hL.1
    have hc0_le : |c0| ≤ Ca * Ccov := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin (d T + 1) ↦ |a T k j|)
        (fun j ↦ |∫ ω', causalProcess (g T i) i ω' *
          causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P|)
      simp_rw [sq_abs] at hcs
      have habs : |c0| ≤ ∑ j : Fin (d T + 1), |a T k j| * |∫ ω', causalProcess (g T i) i ω' *
          causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P| := by
        simpa only [c0, abs_mul] using Finset.abs_sum_le_sum_abs
          (fun j : Fin (d T + 1) ↦ a T k j * ∫ ω', causalProcess (g T i) i ω' *
            causalProcess (g T (i - (j.1 : ℤ))) (i - (j.1 : ℤ)) ω' ∂P) Finset.univ
      exact (habs.trans hcs).trans (mul_le_mul ((Real.sqrt_le_sqrt (haT k)).trans_eq
        (Real.sqrt_sq hCa)) ((Real.sqrt_le_sqrt hcov_sq).trans_eq
        (Real.sqrt_sq (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) hCa)
    rw [hsplit]
    refine (eLpNorm_toReal_add_le hm21 hprod.1 (memLp_const (-c0))).trans (add_le_add
      (hprod.2.trans (mul_le_mul (hmem i).2 hL.2 ENNReal.toReal_nonneg hC₁)) ?_)
    rw [eLpNorm_const (-c0) (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
      (IsProbabilityMeasure.ne_zero P)]
    simp [Real.eNorm_eq_ofReal_abs, hc0_le]
  · set K0 : ℝ := ((discreteBdgConst m) ^ (1 / m) * (C₁ + C₂) +
      C₁ * ((2 * α - 1) / (α - 1))) * Ca * C₂
    have hK0_nn : 0 ≤ K0 := mul_nonneg (mul_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (add_nonneg hC₁ hC₂))
      (mul_nonneg hC₁ (div_nonneg (by linarith) (by linarith)))) hCa) hC₂
    refine ⟨K0 * (1 + Cd) ^ α, mul_nonneg hK0_nn (Real.rpow_nonneg (by linarith) _), ?_⟩
    filter_upwards [eventually_ge_atTop 1, hC₁_ev, hdep_ev, hd_ev, ha_ev] with
      T hT1 hle ⟨hbdd, htail⟩ hdT haT
    have hZ := supPhysDepCoeff_quadraticComb_tail_le (μ T) (fun r ↦ hg_meas T r ()) hm hα (d T)
      (a T) hC₁ hC₂ hCa (fun r ↦ hmean_all T r ()) (fun r ↦ ⟨hmem_all T r (), hle r ()⟩) hbdd
      (fun k ↦ by simpa only [Real.rpow_zero, mul_one] using htail k) haT
    refine ⟨hZ.1, fun s₀ ↦ ⟨(hZ.2 s₀).1, (hZ.2 s₀).2.trans ?_⟩⟩
    have h1leT : (1 : ℝ) ≤ (T : ℝ) ^ ℬ := Real.one_le_rpow (by exact_mod_cast hT1) hℬ
    have hd_le : 1 + (d T : ℝ) ≤ (1 + Cd) * (T : ℝ) ^ ℬ := by nlinarith
    have hd_pow : (1 + (d T : ℝ)) ^ α ≤ (1 + Cd) ^ α * (T : ℝ) ^ (α * ℬ) :=
      (Real.rpow_le_rpow (by positivity) hd_le (by linarith)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg T),
          mul_comm ℬ α])
    exact (mul_le_mul_of_nonneg_left hd_pow hK0_nn).trans_eq (by ring)

/-- **Short-range dependence of bounded-lag centered quadratic linear combinations.** When
$d_T = O(1)$ ($\mathcal{B} = 0$), the centered quadratic linear combinations $Z_{T, i, k}$ are
$(m / 2, \alpha - 1)$-short range dependent. -/
theorem isShortRangeDependent_quadraticLinearComb_of_bdd {ι : ℕ → Type*} [∀ T, Finite (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2) :
    IsShortRangeDependent μ (fun T i k ↦ quadraticCombFunctional (g T) (μ T) (d T) (a T k) i)
      (m / 2) (α - 1) := by
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  rw [isShortRangeDependent_iff]
  simpa only [mul_zero] using isMediumRangeDependent_quadraticLinearComb hm hα le_rfl hX d
    ⟨Cd, hCd, hd_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩ a ha

end QuadraticRecognition

end Papers.arxiv_2110_14067
