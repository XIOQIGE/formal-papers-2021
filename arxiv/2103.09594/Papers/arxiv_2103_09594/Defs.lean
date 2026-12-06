module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shared Definitions for arXiv:2103.09594

Core definitions and API lemmas for Safari Mukeru,
*Some applications of the Menshov–Rademacher theorem* (`arXiv:2103.09594`).

## Main declarations

- `Papers.«arxiv-2103.09594».partialSum`: one-indexed partial sum `∑_{n=1}^N a_n X_n(ω)`.
- `Papers.«arxiv-2103.09594».gramEntry`: second-moment Gram entry `𝔼[X_n \overline{X_m}]`.
- `Papers.«arxiv-2103.09594».menshovWeight`: weighted summand
  `|a_n| |a_m| |𝔼[X_n \overline{X_m}]| log₂(n + 1) log₂(m + 1)`.
- `Papers.«arxiv-2103.09594».trigPartialSum`: symmetric trigonometric partial sum
  `∑_{n=-N}^N a_n exp(2π i n t)` on `AddCircle (1 : ℝ)`.
- `Papers.«arxiv-2103.09594».circleMeasureFourier`: Fourier coefficient `∫ e^{2π i n t} dμ(t)`
  of a Borel measure `μ` on `AddCircle (1 : ℝ)`.
- `Papers.«arxiv-2103.09594».circleFourierDim`: Fourier dimension of a subset of `AddCircle (1 : ℝ)`
  as defined in Section 5 (`main.tex:297-298`).
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators
open MeasureTheory Filter Asymptotics

/-- One-indexed partial sum `∑_{n=1}^N a_n X_n(ω)` of a random series. -/
@[nolint defsWithUnderscore]
noncomputable def partialSum {Ω 𝕜 : Type*} [Ring 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜)
    (N : ℕ) (ω : Ω) : 𝕜 :=
  ∑ n ∈ Finset.Icc 1 N, a n * X n ω

/-- Definitional unfolding lemma for `partialSum`. -/
theorem partialSum_def {Ω 𝕜 : Type*} [Ring 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜)
    (N : ℕ) (ω : Ω) :
    partialSum a X N ω = ∑ n ∈ Finset.Icc 1 N, a n * X n ω := by
  rfl

/-- `partialSum` at `0` is `0`. -/
@[simp]
theorem partialSum_zero {Ω 𝕜 : Type*} [Ring 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (ω : Ω) :
    partialSum a X 0 ω = 0 := by
  simp [partialSum]

/-- Successor recurrence for `partialSum`. -/
theorem partialSum_succ {Ω 𝕜 : Type*} [Ring 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (N : ℕ) (ω : Ω) :
    partialSum a X (N + 1) ω = partialSum a X N ω + a (N + 1) * X (N + 1) ω := by
  rw [partialSum_def, partialSum_def]
  have h1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h1, Finset.sum_insert (by simp), add_comm]

/-- Difference of two partial sums `partialSum a X M - partialSum a X N` for `N ≤ M`. -/
theorem partialSum_sub_partialSum {Ω 𝕜 : Type*} [Ring 𝕜] (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜)
    {N M : ℕ} (hNM : N ≤ M) (ω : Ω) :
    partialSum a X M ω - partialSum a X N ω = ∑ n ∈ Finset.Icc (N + 1) M, a n * X n ω := by
  rw [partialSum_def, partialSum_def, sub_eq_iff_eq_add']
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) M = Finset.Icc 1 M := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- The `L²` Gram / covariance matrix entry `𝔼[X_n \overline{X_m}]` (`main.tex:104`). -/
@[nolint defsWithUnderscore]
noncomputable def gramEntry {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (X : ℕ → Ω → 𝕜) (n m : ℕ) : 𝕜 :=
  ∫ ω, X n ω * starRingEnd 𝕜 (X m ω) ∂P

/-- Definitional unfolding lemma for `gramEntry`. -/
theorem gramEntry_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (X : ℕ → Ω → 𝕜) (n m : ℕ) :
    gramEntry P X n m = ∫ ω, X n ω * starRingEnd 𝕜 (X m ω) ∂P := by
  rfl

/-- Conjugate symmetry of `gramEntry`: `gramEntry P X m n = conj (gramEntry P X n m)`. -/
theorem gramEntry_conj_symm {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (X : ℕ → Ω → 𝕜) (n m : ℕ) :
    gramEntry P X m n = starRingEnd 𝕜 (gramEntry P X n m) := by
  rw [gramEntry_def, gramEntry_def, ← integral_conj]
  congr 1
  ext ω
  simp [mul_comm]

/-- Symmetry of the modulus `‖gramEntry P X n m‖`. -/
theorem norm_gramEntry_comm {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (X : ℕ → Ω → 𝕜) (n m : ℕ) :
    ‖gramEntry P X n m‖ = ‖gramEntry P X m n‖ := by
  rw [gramEntry_conj_symm P X n m, RCLike.norm_conj]

/-- Weighted summand `|a_n| |a_m| |𝔼[X_n \overline{X_m}]| log₂(n + 1) log₂(m + 1)`
appearing in Theorem 1 (`main.tex:108`). -/
@[nolint defsWithUnderscore]
noncomputable def menshovWeight {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (p : ℕ+ × ℕ+) : ℝ :=
  ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖ *
    Real.logb 2 ((p.1 : ℝ) + 1) * Real.logb 2 ((p.2 : ℝ) + 1)

/-- Definitional unfolding lemma for `menshovWeight`. -/
theorem menshovWeight_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (p : ℕ+ × ℕ+) :
    menshovWeight P a X p =
      ‖a p.1‖ * ‖a p.2‖ * ‖gramEntry P X p.1 p.2‖ *
        Real.logb 2 ((p.1 : ℝ) + 1) * Real.logb 2 ((p.2 : ℝ) + 1) := by
  rfl

/-- For `n : ℕ+`, `1 ≤ Real.logb 2 ((n : ℝ) + 1)`. -/
theorem one_le_logb_two_pnat_add_one (n : ℕ+) : 1 ≤ Real.logb 2 ((n : ℝ) + 1) := by
  have hn : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt n.pos)
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
  simpa using hn

/-- `menshovWeight` is everywhere nonnegative. -/
theorem menshovWeight_nonneg {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) (a : ℕ → 𝕜) (X : ℕ → Ω → 𝕜) (p : ℕ+ × ℕ+) :
    0 ≤ menshovWeight P a X p := by
  rw [menshovWeight_def]
  have h1 : 0 ≤ Real.logb 2 ((p.1 : ℝ) + 1) :=
    le_trans zero_le_one (one_le_logb_two_pnat_add_one p.1)
  have h2 : 0 ≤ Real.logb 2 ((p.2 : ℝ) + 1) :=
    le_trans zero_le_one (one_le_logb_two_pnat_add_one p.2)
  positivity

/-- Symmetric partial sum `∑_{n = -N}^N a_n exp(2π i n t)` of a trigonometric series on
`𝕋 = AddCircle (1 : ℝ)` (`main.tex:284, 291`). -/
@[nolint defsWithUnderscore]
noncomputable def trigPartialSum (a : ℤ → ℂ) (N : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * fourier n t

/-- Definitional unfolding lemma for `trigPartialSum`. -/
theorem trigPartialSum_def (a : ℤ → ℂ) (N : ℕ) (t : AddCircle (1 : ℝ)) :
    trigPartialSum a N t = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * fourier n t := by
  rfl

/-- Splitting `trigPartialSum` into the constant term and the positive and negative one-sided
partial sums. -/
theorem trigPartialSum_eq_add_oneSided (a : ℤ → ℂ) (N : ℕ) (t : AddCircle (1 : ℝ)) :
    trigPartialSum a N t =
      a 0 + partialSum (fun n ↦ a (n : ℤ)) (fun n x ↦ fourier (n : ℤ) x) N t +
        partialSum (fun n ↦ a (-(n : ℤ))) (fun n x ↦ fourier (-(n : ℤ)) x) N t := by
  rw [trigPartialSum_def, partialSum_def, partialSum_def]
  have h0 : fourier (T := (1 : ℝ)) (0 : ℤ) t = 1 := by simp
  have hpos : ∑ n ∈ Finset.Icc 1 N, a (n : ℤ) * fourier (n : ℤ) t =
      ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), a k * fourier k t := by
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      exact Int.ofNat.inj h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨k.toNat, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    · intro _ _; rfl
  have hneg : ∑ n ∈ Finset.Icc 1 N, a (-(n : ℤ)) * fourier (-(n : ℤ)) t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ), a k * fourier k t := by
    refine Finset.sum_nbij (fun n : ℕ ↦ -(n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      dsimp only at h
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(-k).toNat, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    · intro _ _; rfl
  rw [hpos, hneg]
  have hpart : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert (0 : ℤ) (Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1 : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1 : ℤ) := by
    simp
  rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj, h0, mul_one, add_assoc]

/-- Fourier coefficient `\hat{μ}(n) = ∫_𝕋 e^{2π i n t} dμ(t)` of a Borel measure `μ` on
`AddCircle (1 : ℝ)` (`main.tex:280`). -/
@[nolint defsWithUnderscore]
noncomputable def circleMeasureFourier (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) : ℂ :=
  ∫ t : AddCircle (1 : ℝ), fourier n t ∂μ

/-- Definitional unfolding lemma for `circleMeasureFourier`. -/
theorem circleMeasureFourier_def (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) :
    circleMeasureFourier μ n = ∫ t : AddCircle (1 : ℝ), fourier n t ∂μ := by
  rfl

/-- For a probability measure `μ`, `circleMeasureFourier μ 0 = 1`. -/
@[simp]
theorem circleMeasureFourier_zero (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
    circleMeasureFourier μ 0 = 1 := by
  simp [circleMeasureFourier]

/-- Conjugate symmetry of `circleMeasureFourier`:
`circleMeasureFourier μ (-n) = conj (circleMeasureFourier μ n)`. -/
theorem circleMeasureFourier_neg (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) :
    circleMeasureFourier μ (-n) = starRingEnd ℂ (circleMeasureFourier μ n) := by
  rw [circleMeasureFourier_def, circleMeasureFourier_def, ← integral_conj]
  congr 1
  ext t
  simp

/-- `‖circleMeasureFourier μ (-n)‖ = ‖circleMeasureFourier μ n‖`. -/
theorem norm_circleMeasureFourier_neg (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) :
    ‖circleMeasureFourier μ (-n)‖ = ‖circleMeasureFourier μ n‖ := by
  rw [circleMeasureFourier_neg, RCLike.norm_conj]

/-- For a probability measure `μ`, `‖circleMeasureFourier μ n‖ ≤ 1`. -/
theorem norm_circleMeasureFourier_le_one (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] (n : ℤ) :
    ‖circleMeasureFourier μ n‖ ≤ 1 := by
  rw [circleMeasureFourier_def]
  calc ‖∫ t : AddCircle (1 : ℝ), fourier n t ∂μ‖
      ≤ ∫ t : AddCircle (1 : ℝ), ‖(fourier n t : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂μ := by
        congr 1; ext t; exact Circle.norm_coe _
    _ = 1 := by simp

/-- Inner product of Fourier characters in `L²(𝕋, μ)` equals `circleMeasureFourier μ (n - m)`
(`main.tex:280`). -/
theorem gramEntry_fourier (μ : Measure (AddCircle (1 : ℝ))) (n m : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (fourier (T := (1 : ℝ)) n t : ℂ) *
        starRingEnd ℂ (fourier (T := (1 : ℝ)) m t : ℂ) ∂μ =
      circleMeasureFourier μ (n - m) := by
  rw [circleMeasureFourier_def]
  congr 1
  ext t
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

/-- Fourier dimension of a subset `E ⊆ AddCircle (1 : ℝ)` as defined in `main.tex:297-298`:
the supremum of `α ∈ [0, 1]` for which there exists a Borel probability measure `μ` supported on
`E` (`μ Eᶜ = 0`) satisfying `|μ̂(n)|^2 = o(|n|^{-α})` as `|n| → ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def circleFourierDim (E : Set (AddCircle (1 : ℝ))) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    ∃ (μ : Measure (AddCircle (1 : ℝ))), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      (fun n : ℤ ↦ ‖circleMeasureFourier μ n‖ ^ 2) =o[cofinite]
        (fun n : ℤ ↦ (|(n : ℝ)|) ^ (-α))}

/-- Definitional unfolding lemma for `circleFourierDim`. -/
theorem circleFourierDim_def (E : Set (AddCircle (1 : ℝ))) :
    circleFourierDim E =
      sSup {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ (μ : Measure (AddCircle (1 : ℝ))), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
          (fun n : ℤ ↦ ‖circleMeasureFourier μ n‖ ^ 2) =o[cofinite]
            (fun n : ℤ ↦ (|(n : ℝ)|) ^ (-α))} := by
  rfl

/-- `circleFourierDim E` is nonnegative. -/
theorem circleFourierDim_nonneg (E : Set (AddCircle (1 : ℝ))) : 0 ≤ circleFourierDim E := by
  rw [circleFourierDim_def]
  exact Real.sSup_nonneg fun _ hα ↦ hα.1

/-- `circleFourierDim E` is at most `1`. -/
theorem circleFourierDim_le_one (E : Set (AddCircle (1 : ℝ))) : circleFourierDim E ≤ 1 := by
  rw [circleFourierDim_def]
  exact Real.sSup_le (fun _ hα ↦ hα.2.1) zero_le_one

/-- If `0 ≤ α < circleFourierDim E`, there exists a Borel probability measure `μ` supported on `E`
and a constant `K > 0` with `‖circleMeasureFourier μ n‖^2 ≤ K * |n|^{-β}` for all `n ≠ 0`
for some `β ∈ (α, 1]`. -/
theorem exists_measure_of_lt_circleFourierDim {E : Set (AddCircle (1 : ℝ))} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α < circleFourierDim E) :
    ∃ (β : ℝ) (μ : Measure (AddCircle (1 : ℝ))) (K : ℝ),
      α < β ∧ β ≤ 1 ∧ IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < K ∧
        ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β) := by
  let S : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ γ ≤ 1 ∧
    ∃ (μ : Measure (AddCircle (1 : ℝ))), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      (fun n : ℤ ↦ ‖circleMeasureFourier μ n‖ ^ 2) =o[cofinite]
        (fun n : ℤ ↦ (|(n : ℝ)|) ^ (-γ))}
  have hdim : circleFourierDim E = sSup S := rfl
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : circleFourierDim E = 0 := by rw [hdim, h, Real.sSup_empty]
    linarith
  obtain ⟨β, hβS, hαβ⟩ := exists_lt_of_lt_csSup hS_ne (by rwa [← hdim])
  obtain ⟨_, hβ1, μ, hμ, hsupp, hlittleo⟩ := hβS
  have hev := hlittleo.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_cofinite] at hev
  set F : Finset ℤ := hev.toFinset
  refine ⟨β, μ, 1 + ∑ n ∈ F, |(n : ℝ)| ^ β, hαβ, hβ1, hμ, hsupp, by positivity, ?_⟩
  intro n hn
  by_cases hnF : n ∈ F
  · have hnorm : ‖circleMeasureFourier μ n‖ ^ 2 ≤ 1 := by
      have h1 := norm_circleMeasureFourier_le_one μ n
      nlinarith [norm_nonneg (circleMeasureFourier μ n)]
    have hnpos : (0 : ℝ) < |(n : ℝ)| := by
      have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact abs_pos.mpr this
    have hle : |(n : ℝ)| ^ β ≤ 1 + ∑ m ∈ F, |(m : ℝ)| ^ β := by
      have hsum := Finset.single_le_sum (f := fun m : ℤ ↦ |(m : ℝ)| ^ β)
        (fun m _ ↦ Real.rpow_nonneg (abs_nonneg _) β) hnF
      linarith
    calc ‖circleMeasureFourier μ n‖ ^ 2
        ≤ 1 := hnorm
      _ = |(n : ℝ)| ^ β * |(n : ℝ)| ^ (-β) := by
          rw [← Real.rpow_add hnpos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (1 + ∑ m ∈ F, |(m : ℝ)| ^ β) * |(n : ℝ)| ^ (-β) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg _) _)
  · have hmem : ‖‖circleMeasureFourier μ n‖ ^ 2‖ ≤ 1 * ‖|(n : ℝ)| ^ (-β)‖ := by
      by_contra hcontra
      exact hnF (hev.mem_toFinset.mpr hcontra)
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hmem
    have hK1 : (1 : ℝ) ≤ 1 + ∑ m ∈ F, |(m : ℝ)| ^ β := by
      have : 0 ≤ ∑ m ∈ F, |(m : ℝ)| ^ β :=
        Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (abs_nonneg _) β
      linarith
    calc ‖circleMeasureFourier μ n‖ ^ 2
        ≤ 1 * |(n : ℝ)| ^ (-β) := by linarith
      _ ≤ (1 + ∑ m ∈ F, |(m : ℝ)| ^ β) * |(n : ℝ)| ^ (-β) :=
          mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg (abs_nonneg _) _)

end Papers.arxiv_2103_09594
