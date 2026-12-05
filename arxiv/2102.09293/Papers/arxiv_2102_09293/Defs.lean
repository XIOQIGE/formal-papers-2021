module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal, "Convolution of a symmetric
   log-concave distribution and a symmetric bimodal distribution can have any number of modes",
   arXiv:2102.09293, https://arxiv.org/abs/2102.09293, DOI:
   https://doi.org/10.1016/j.spl.2021.109082. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Probability.RandomWalk.HalfSpacePoisson.Unimodal
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Convolution.Density

/-!
# Definitions and Unimodality of Log-Concave Distributions

This module formalizes the foundational definitions and unimodality remarks for discrete
distributions on `ℤ` and absolutely continuous distributions on `ℝ` from Section 2 of
Charles Arnal's paper *Convolution of a symmetric log-concave distribution and a symmetric
bimodal distribution can have any number of modes* (`arXiv:2102.09293`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Discrete probability mass functions and log-concavity**:
  - `IsDiscretePMF`, `IsDiscretePMF.intConv`, `IsDiscretePMF.toPMF`, `not_isDiscretePMF_zero`.
  - `IsDiscreteLogConcave`, `IsDiscreteLogConcave.support_finite`,
    `isDiscretePMF_uniform_Icc`, `isDiscreteLogConcave_uniform_Icc`,
    `not_isDiscreteLogConcave_two_point`.
- **Discrete modes and `$n$-modality`**:
  - `IsDiscreteMode`, `isDiscreteMode_Icc_iff`, `isDiscreteMode_singleton_iff`, `discreteModes`,
    `IsDiscreteNModal`, `isDiscreteNModal_of_eq_finset`, `isDiscreteNModal_of_singletons`.
  - `IsDiscreteLogConcave.isDiscreteNModal_one`: every discrete log-concave probability mass
    function on `ℤ` has a unique mode (`1`-modal).
- **Continuous log-concavity, modes, strict `$n$-modality`, and convolution**:
  - `isLogConcaveDensity_real_iff_rpow`, `isLogConcaveDensity_real_iff_concaveOn_log`.
  - `IsStrictLocalMax`, `continuousModes`, `IsContinuousNModal`,
    `le_encard_continuousModes_of_finset`, `exists_mem_continuousModes_Ioo_of_lt`.
  - `IsStrictlyNModalIn`, `IsStrictlyNModal`, `IsStrictlyNModalIn.strictMono_modes`,
    `isStrictlyNModal_one_of_strictMonoOn_strictAntiOn`, `isStrictlyNModal_two_of_symm`,
    `IsStrictlyNModalIn.continuousModes_eq`, `IsStrictlyNModalIn.strictLocalMax_eq`,
    `IsStrictlyNModal.isContinuousNModal`.
  - `exists_monotoneOn_Iic_antitoneOn_Ici_of_isLogConcaveDensity`: every continuous log-concave
    probability density on `ℝ` is nondecreasing up to a global maximizer and nonincreasing
    thereafter.
  - `isProbabilityDensity_convolution`, `even_convolution`,
    `conv_withDensity_eq_withDensity_convolution`.

## Source correspondence

- `Definitions.tex` (``,
  `arXiv:2102.09293`):
  - Discrete mass functions and discrete convolution: `IsDiscretePMF`, `IsDiscretePMF.intConv`,
    `IsDiscretePMF.toPMF`.
  - Discrete modes and `$n$-modality`: `IsDiscreteMode`, `discreteModes`, `IsDiscreteNModal`.
  - Discrete log-concavity and unimodality: `IsDiscreteLogConcave`,
    `IsDiscreteLogConcave.isDiscreteNModal_one`.
  - Continuous modes and strict `$n$-modality`: `continuousModes`, `IsContinuousNModal`,
    `IsStrictlyNModalIn`, `IsStrictlyNModal`, `IsStrictlyNModalIn.continuousModes_eq`,
    `IsStrictlyNModal.isContinuousNModal`.
  - Continuous log-concavity, unimodality, and density convolution:
    `isLogConcaveDensity_real_iff_rpow`, `isLogConcaveDensity_real_iff_concaveOn_log`,
    `exists_monotoneOn_Iic_antitoneOn_Ici_of_isLogConcaveDensity`,
    `isProbabilityDensity_convolution`, `even_convolution`,
    `conv_withDensity_eq_withDensity_convolution`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2102_09293

/-! ### 1. Discrete Probability Mass Functions on `ℤ` -/

section DiscretePMF

/-- A real-valued sequence `p : ℤ → ℝ` is a discrete probability mass function on `ℤ` if it is
nonnegative everywhere and sums to `1`. -/
def IsDiscretePMF (p : ℤ → ℝ) : Prop := (∀ m : ℤ, 0 ≤ p m) ∧ HasSum p 1
theorem isDiscretePMF_def (p : ℤ → ℝ) : IsDiscretePMF p = ((∀ m : ℤ, 0 ≤ p m) ∧ HasSum p 1) := (rfl)
@[simp, grind =] theorem isDiscretePMF_iff {p : ℤ → ℝ} :
    IsDiscretePMF p ↔ (∀ m : ℤ, 0 ≤ p m) ∧ HasSum p 1 := Iff.rfl

/-- Every value of a discrete probability mass function is nonnegative. -/
theorem IsDiscretePMF.nonneg {p : ℤ → ℝ} (hp : IsDiscretePMF p) (m : ℤ) : 0 ≤ p m := hp.1 m

/-- A discrete probability mass function has sum `1` over `ℤ`. -/
theorem IsDiscretePMF.hasSum {p : ℤ → ℝ} (hp : IsDiscretePMF p) : HasSum p 1 := hp.2

/-- A discrete probability mass function is summable over `ℤ`. -/
theorem IsDiscretePMF.summable {p : ℤ → ℝ} (hp : IsDiscretePMF p) : Summable p := hp.2.summable

/-- The total mass `∑' m : ℤ, p m` of a discrete probability mass function equals `1`. -/
theorem IsDiscretePMF.tsum_eq_one {p : ℤ → ℝ} (hp : IsDiscretePMF p) : ∑' m : ℤ, p m = 1 :=
  hp.2.tsum_eq

/-- Every point mass of a discrete probability mass function is at most `1`. -/
theorem IsDiscretePMF.le_one {p : ℤ → ℝ} (hp : IsDiscretePMF p) (m : ℤ) : p m ≤ 1 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_ite_eq m (p m)) hp.hasSum
  split_ifs with h
  · subst h; exact le_rfl
  · exact hp.nonneg k

/-- Every discrete probability mass function is nonzero at some integer. -/
theorem IsDiscretePMF.exists_pos {p : ℤ → ℝ} (hp : IsDiscretePMF p) : ∃ m : ℤ, 0 < p m := by
  by_contra h
  push Not at h
  have hzero : p = 0 := funext fun m ↦ le_antisymm (h m) (hp.nonneg m)
  have hsum : ∑' m : ℤ, p m = 0 := by simp [hzero]
  linarith [hp.tsum_eq_one]

/-- Discrete convolution preserves `IsDiscretePMF`. -/
theorem IsDiscretePMF.intConv {p q : ℤ → ℝ} (hp : IsDiscretePMF p) (hq : IsDiscretePMF q) :
    IsDiscretePMF (ProbabilityTheory.intConv p q) := by
  refine ⟨intConv_nonneg hp.nonneg hq.nonneg, ?_⟩
  rw [(summable_intConv hp.summable hq.summable hp.nonneg hq.nonneg).hasSum_iff,
    tsum_intConv hp.summable hq.summable hp.nonneg hq.nonneg,
    hp.tsum_eq_one, hq.tsum_eq_one, mul_one]

/-- Associated `ℝ≥0∞`-valued `PMF ℤ` of a real-valued discrete probability mass function. -/
noncomputable def IsDiscretePMF.toPMF {p : ℤ → ℝ} (hp : IsDiscretePMF p) : PMF ℤ :=
  ⟨fun m ↦ ENNReal.ofReal (p m), by
    have hnn : HasSum (fun m : ℤ ↦ Real.toNNReal (p m)) 1 := by
      rw [← NNReal.hasSum_coe]
      simpa [Real.coe_toNNReal _ (hp.nonneg _)] using hp.hasSum
    simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hnn⟩

@[simp]
theorem IsDiscretePMF.toPMF_apply {p : ℤ → ℝ} (hp : IsDiscretePMF p) (m : ℤ) :
    hp.toPMF m = ENNReal.ofReal (p m) := (rfl)

/-- Evaluating `hp.toPMF` and converting back via `ENNReal.toReal` recovers `p`. -/
theorem IsDiscretePMF.toReal_toPMF_apply {p : ℤ → ℝ} (hp : IsDiscretePMF p) (m : ℤ) :
    (hp.toPMF m).toReal = p m := by
  rw [hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg m)]

/-- Non-vacuity witness: the identically zero sequence is not a discrete probability mass
function. -/
theorem not_isDiscretePMF_zero : ¬ IsDiscretePMF 0 := by
  intro h
  have h1 := h.tsum_eq_one
  simp at h1

end DiscretePMF

/-! ### 2. Discrete Log-Concavity on `ℤ` -/

section DiscreteLogConcave

/-- A sequence `p : ℤ → ℝ` is discrete log-concave (with contiguous support) if
`p(m - 1) * p(m + 1) ≤ p(m)^2` for all `m : ℤ` and its support is a bounded open integer
interval `(m₁, m₂)`. -/
def IsDiscreteLogConcave (p : ℤ → ℝ) : Prop :=
  (∀ m : ℤ, p (m - 1) * p (m + 1) ≤ p m ^ 2) ∧
    ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
      (∀ m : ℤ, m ≤ m₁ → p m = 0) ∧
      (∀ m : ℤ, m₂ ≤ m → p m = 0) ∧
      (∀ m : ℤ, m₁ < m → m < m₂ → 0 < p m)

theorem isDiscreteLogConcave_def (p : ℤ → ℝ) :
    IsDiscreteLogConcave p =
      ((∀ m : ℤ, p (m - 1) * p (m + 1) ≤ p m ^ 2) ∧
        ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
          (∀ m : ℤ, m ≤ m₁ → p m = 0) ∧
          (∀ m : ℤ, m₂ ≤ m → p m = 0) ∧
          (∀ m : ℤ, m₁ < m → m < m₂ → 0 < p m)) := (rfl)

@[simp, grind =]
theorem isDiscreteLogConcave_iff {p : ℤ → ℝ} :
    IsDiscreteLogConcave p ↔
      (∀ m : ℤ, p (m - 1) * p (m + 1) ≤ p m ^ 2) ∧
        ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
          (∀ m : ℤ, m ≤ m₁ → p m = 0) ∧
          (∀ m : ℤ, m₂ ≤ m → p m = 0) ∧
          (∀ m : ℤ, m₁ < m → m < m₂ → 0 < p m) := Iff.rfl

/-- Second-difference inequality `p (m - 1) * p (m + 1) ≤ p m ^ 2` for discrete log-concave
sequences. -/
theorem IsDiscreteLogConcave.mul_le_sq {p : ℤ → ℝ} (hp : IsDiscreteLogConcave p) (m : ℤ) :
    p (m - 1) * p (m + 1) ≤ p m ^ 2 :=
  hp.1 m

/-- Contiguous integer support bounds `(m₁, m₂)` for a discrete log-concave sequence. -/
theorem IsDiscreteLogConcave.exists_support_bounds {p : ℤ → ℝ} (hp : IsDiscreteLogConcave p) :
    ∃ m₁ m₂ : ℤ, m₁ < m₂ ∧
      (∀ m : ℤ, m ≤ m₁ → p m = 0) ∧
      (∀ m : ℤ, m₂ ≤ m → p m = 0) ∧
      (∀ m : ℤ, m₁ < m → m < m₂ → 0 < p m) :=
  hp.2

/-- Every discrete log-concave sequence has finite support. -/
theorem IsDiscreteLogConcave.support_finite {p : ℤ → ℝ} (hp : IsDiscreteLogConcave p) :
    (Function.support p).Finite := by
  obtain ⟨m₁, m₂, _, hle, hge, _⟩ := hp.exists_support_bounds
  refine (Set.finite_Ioo m₁ m₂).subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  exact ⟨lt_of_not_ge fun h ↦ hm (hle m h), lt_of_not_ge fun h ↦ hm (hge m h)⟩

/-- The uniform discrete distribution on a nonempty integer interval `[a, b]` is a discrete
probability mass function. -/
theorem isDiscretePMF_uniform_Icc {a b : ℤ} (hab : a ≤ b) :
    IsDiscretePMF (fun m : ℤ ↦ if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0) := by
  have hlen : (0 : ℝ) < ((b - a + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b - a + 1)
  refine ⟨fun m ↦ by dsimp only; split_ifs <;> positivity, ?_⟩
  have hsum : HasSum (fun m : ℤ ↦ if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0)
      (∑ m ∈ Finset.Icc a b, if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
  have hval : ∑ m ∈ Finset.Icc a b,
      (if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_congr rfl fun m hm ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hm) h),
      Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
      have h2 : ((b + 1 - a).toNat : ℤ) = b - a + 1 := by omega
      exact_mod_cast h2
    rw [hcard, mul_inv_cancel₀ hlen.ne']
  exact hval ▸ hsum

/-- The uniform discrete distribution on a nonempty integer interval `[a, b]` is discrete
log-concave. -/
theorem isDiscreteLogConcave_uniform_Icc {a b : ℤ} (hab : a ≤ b) :
    IsDiscreteLogConcave (fun m : ℤ ↦ if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0) := by
  set c : ℝ := ((b - a + 1 : ℤ) : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by exact_mod_cast (by omega : (0 : ℤ) < b - a + 1))
  refine ⟨fun m ↦ ?_, a - 1, b + 1, by omega,
    fun m hm ↦ by dsimp only; exact ite_eq_right_iff.mpr (by omega),
    fun m hm ↦ by dsimp only; exact ite_eq_right_iff.mpr (by omega),
    fun m hm1 hm2 ↦ by
      dsimp only
      rw [ite_eq_left_iff.mpr (by omega)]
      exact hc_pos⟩
  dsimp only
  by_cases hm : a ≤ m ∧ m ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hle1 : (if a ≤ m - 1 ∧ m - 1 ≤ b then c else 0) ≤ c := by split_ifs <;> linarith
    have hle2 : (if a ≤ m + 1 ∧ m + 1 ≤ b then c else 0) ≤ c := by split_ifs <;> linarith
    nlinarith [mul_le_mul hle1 hle2 (by split_ifs <;> positivity) hc_pos.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    rcases not_and_or.mp hm with hlt | hgt
    · rw [ite_eq_right_iff.mpr (show a ≤ m - 1 ∧ m - 1 ≤ b → c = 0 by omega),
        zero_mul, sq, zero_mul]
    · rw [ite_eq_right_iff.mpr (show a ≤ m + 1 ∧ m + 1 ≤ b → c = 0 by omega),
        mul_zero, sq, zero_mul]

/-- Non-vacuity witness: the symmetric two-point distribution on `{-1, 1}` is not discrete
log-concave. -/
theorem not_isDiscreteLogConcave_two_point :
    ¬ IsDiscreteLogConcave (fun m : ℤ ↦ if m = -1 ∨ m = 1 then (1 / 2 : ℝ) else 0) := by
  intro h
  have h0 := h.mul_le_sq 0
  norm_num at h0

end DiscreteLogConcave

/-! ### 3. Discrete Modes, `$n$-Modality`, and Unimodality of Log-Concave PMFs -/

section DiscreteModes

/-- A set `s : Set ℤ` is a discrete mode of `p : ℤ → ℝ` if `s = {m, m + 1, ..., m + k}` is a
contiguous plateau strictly larger than its two immediate neighbors `p (m - 1)` and
`p (m + k + 1)`. -/
def IsDiscreteMode (p : ℤ → ℝ) (s : Set ℤ) : Prop :=
  ∃ m : ℤ, ∃ k : ℕ,
    s = Set.Icc m (m + k) ∧
    p (m - 1) < p m ∧
    (∀ j ∈ Set.Icc m (m + k), p j = p m) ∧
    p (m + k + 1) < p (m + k)

theorem isDiscreteMode_def (p : ℤ → ℝ) (s : Set ℤ) :
    IsDiscreteMode p s =
      (∃ m : ℤ, ∃ k : ℕ,
        s = Set.Icc m (m + k) ∧
        p (m - 1) < p m ∧
        (∀ j ∈ Set.Icc m (m + k), p j = p m) ∧
        p (m + k + 1) < p (m + k)) := (rfl)

theorem isDiscreteMode_iff {p : ℤ → ℝ} {s : Set ℤ} :
    IsDiscreteMode p s ↔
      ∃ m : ℤ, ∃ k : ℕ,
        s = Set.Icc m (m + k) ∧
        p (m - 1) < p m ∧
        (∀ j ∈ Set.Icc m (m + k), p j = p m) ∧
        p (m + k + 1) < p (m + k) := Iff.rfl

private lemma eq_and_eq_of_Icc_eq {m m' : ℤ} {k k' : ℕ}
    (h : Set.Icc m (m + k) = Set.Icc m' (m' + k')) : m = m' ∧ k = k' := by
  have hm_mem : m ∈ Set.Icc m' (m' + k') := h ▸ Set.left_mem_Icc.mpr (by omega)
  have hm'_mem : m' ∈ Set.Icc m (m + k) := h.symm ▸ Set.left_mem_Icc.mpr (by omega)
  have hmk_mem : m + k ∈ Set.Icc m' (m' + k') := h ▸ Set.right_mem_Icc.mpr (by omega)
  have hm'k'_mem : m' + k' ∈ Set.Icc m (m + k) := h.symm ▸ Set.right_mem_Icc.mpr (by omega)
  rw [Set.mem_Icc] at hm_mem hm'_mem hmk_mem hm'k'_mem
  omega

/-- Characterization of `IsDiscreteMode` on an integer interval `Set.Icc m (m + k)`. -/
theorem isDiscreteMode_Icc_iff {p : ℤ → ℝ} {m : ℤ} {k : ℕ} :
    IsDiscreteMode p (Set.Icc m (m + k)) ↔
      p (m - 1) < p m ∧ (∀ j ∈ Set.Icc m (m + k), p j = p m) ∧ p (m + k + 1) < p (m + k) := by
  refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ ⟨m, k, rfl, h1, h2, h3⟩⟩
  rintro ⟨m', k', heq, h1, h2, h3⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_Icc_eq heq
  exact ⟨h1, h2, h3⟩

/-- A singleton `{m}` is a discrete mode of `p` if and only if `p (m - 1) < p m` and
`p (m + 1) < p m`. -/
@[simp, grind =]
theorem isDiscreteMode_singleton_iff {p : ℤ → ℝ} {m : ℤ} :
    IsDiscreteMode p {m} ↔ p (m - 1) < p m ∧ p (m + 1) < p m := by
  have hsing : ({m} : Set ℤ) = Set.Icc m (m + (0 : ℕ)) := by simp
  rw [hsing, isDiscreteMode_Icc_iff]
  simp

/-- The set of all discrete modes of `p : ℤ → ℝ`. -/
def discreteModes (p : ℤ → ℝ) : Set (Set ℤ) :=
  {s : Set ℤ | IsDiscreteMode p s}

theorem discreteModes_def (p : ℤ → ℝ) :
    discreteModes p = {s : Set ℤ | IsDiscreteMode p s} := (rfl)

@[simp, grind =]
theorem mem_discreteModes_iff {p : ℤ → ℝ} {s : Set ℤ} :
    s ∈ discreteModes p ↔ IsDiscreteMode p s := Iff.rfl

/-- A discrete distribution `p : ℤ → ℝ` is `$n$-modal` if it has exactly `n` discrete modes. -/
def IsDiscreteNModal (n : ℕ) (p : ℤ → ℝ) : Prop :=
  (discreteModes p).encard = n

theorem isDiscreteNModal_def (n : ℕ) (p : ℤ → ℝ) :
    IsDiscreteNModal n p = ((discreteModes p).encard = n) := (rfl)

@[simp, grind =]
theorem isDiscreteNModal_iff {n : ℕ} {p : ℤ → ℝ} :
    IsDiscreteNModal n p ↔ (discreteModes p).encard = n := Iff.rfl

/-- Any `$n$-modal` discrete sequence has finitely many discrete modes. -/
theorem IsDiscreteNModal.finite {n : ℕ} {p : ℤ → ℝ} (h : IsDiscreteNModal n p) :
    (discreteModes p).Finite :=
  Set.encard_lt_top_iff.mp (h ▸ ENat.natCast_lt_top n)

/-- For an `$n$-modal` discrete sequence, `(discreteModes p).ncard = n`. -/
theorem IsDiscreteNModal.ncard_eq {n : ℕ} {p : ℤ → ℝ} (h : IsDiscreteNModal n p) :
    (discreteModes p).ncard = n := by
  rw [Set.ncard_def, h, ENat.toNat_natCast]

/-- Identifying `discreteModes p` with a finite set `S` establishes `IsDiscreteNModal S.card p`. -/
theorem isDiscreteNModal_of_eq_finset {p : ℤ → ℝ} {S : Finset (Set ℤ)}
    (h : discreteModes p = (S : Set (Set ℤ))) : IsDiscreteNModal S.card p := by
  rw [isDiscreteNModal_iff, h, Set.encard_coe_eq_coe_finsetCard]

/-- Identifying `discreteModes p` with singleton sets over `S : Finset ℤ` establishes
`IsDiscreteNModal S.card p`. -/
theorem isDiscreteNModal_of_singletons {p : ℤ → ℝ} {S : Finset ℤ}
    (h : discreteModes p = (fun m : ℤ ↦ ({m} : Set ℤ)) '' (S : Set ℤ)) :
    IsDiscreteNModal S.card p := by
  rw [isDiscreteNModal_iff, h, Set.singleton_injective.encard_image,
    Set.encard_coe_eq_coe_finsetCard]

private lemma discreteLogConcave_lt_succ_of_lt {p : ℤ → ℝ} (hp_nn : ∀ m, 0 ≤ p m)
    (hp_lc : IsDiscreteLogConcave p) {i : ℤ} (hpi : 0 < p i) (hlt : p i < p (i - 1)) :
    p (i + 1) < p i := by
  rcases (hp_nn (i + 1)).eq_or_lt with h0 | hpos
  · exact h0 ▸ hpi
  · have hmul : p i * p (i + 1) < p (i - 1) * p (i + 1) :=
      mul_lt_mul_of_pos_right hlt hpos
    have hsq : p (i - 1) * p (i + 1) ≤ p i * p i := by
      simpa only [sq] using hp_lc.mul_le_sq i
    exact lt_of_mul_lt_mul_left (hmul.trans_le hsq) hpi.le

private lemma discreteLogConcave_pred_lt_of_lt {p : ℤ → ℝ} (hp_nn : ∀ m, 0 ≤ p m)
    (hp_lc : IsDiscreteLogConcave p) {i : ℤ} (hpi : 0 < p i) (hlt : p i < p (i + 1)) :
    p (i - 1) < p i := by
  rcases (hp_nn (i - 1)).eq_or_lt with h0 | hpos
  · exact h0 ▸ hpi
  · have hmul : p (i - 1) * p i < p (i - 1) * p (i + 1) :=
      mul_lt_mul_of_pos_left hlt hpos
    have hsq : p (i - 1) * p (i + 1) ≤ p i * p i := by
      simpa only [sq] using hp_lc.mul_le_sq i
    exact lt_of_mul_lt_mul_right (hmul.trans_le hsq) hpi.le

private lemma discreteLogConcave_strictAnti_steps {p : ℤ → ℝ} (hp_nn : ∀ m, 0 ≤ p m)
    (hp_lc : IsDiscreteLogConcave p) {m₁ m₂ j₀ : ℤ}
    (hpos : ∀ m, m₁ < m → m < m₂ → 0 < p m) (hj₀_gt : m₁ < j₀ - 1)
    (hlt0 : p j₀ < p (j₀ - 1)) :
    ∀ d : ℕ, j₀ + d < m₂ → p (j₀ + d) < p (j₀ + d - 1) ∧ p (j₀ + d) ≤ p j₀
  | 0, _ => ⟨by simpa using hlt0, by simp⟩
  | d + 1, hd => by
    obtain ⟨ih_lt, ih_le⟩ :=
      discreteLogConcave_strictAnti_steps hp_nn hp_lc hpos hj₀_gt hlt0 d (by omega)
    have hstep : p (j₀ + d + 1) < p (j₀ + d) :=
      discreteLogConcave_lt_succ_of_lt hp_nn hp_lc (hpos (j₀ + d) (by omega) (by omega)) ih_lt
    have heq2 : j₀ + ↑(d + 1) - 1 = j₀ + d := by push_cast; ring
    have heq1 : j₀ + ↑(d + 1) = j₀ + d + 1 := by push_cast; ring
    rw [heq2, heq1]
    exact ⟨hstep, hstep.le.trans ih_le⟩

private lemma discreteLogConcave_strictMono_steps {p : ℤ → ℝ} (hp_nn : ∀ m, 0 ≤ p m)
    (hp_lc : IsDiscreteLogConcave p) {m₁ m₂ j₀ : ℤ}
    (hpos : ∀ m, m₁ < m → m < m₂ → 0 < p m) (hj₀_lt : j₀ + 1 < m₂)
    (hlt0 : p j₀ < p (j₀ + 1)) :
    ∀ d : ℕ, m₁ < j₀ - d → p (j₀ - d) < p (j₀ - d + 1) ∧ p (j₀ - d) ≤ p j₀
  | 0, _ => ⟨by simpa using hlt0, by simp⟩
  | d + 1, hd => by
    obtain ⟨ih_lt, ih_le⟩ :=
      discreteLogConcave_strictMono_steps hp_nn hp_lc hpos hj₀_lt hlt0 d (by omega)
    have hstep : p (j₀ - d - 1) < p (j₀ - d) :=
      discreteLogConcave_pred_lt_of_lt hp_nn hp_lc (hpos (j₀ - d) (by omega) (by omega)) ih_lt
    have heq2 : j₀ - ↑(d + 1) + 1 = j₀ - d := by push_cast; ring
    have heq1 : j₀ - ↑(d + 1) = j₀ - d - 1 := by push_cast; ring
    rw [heq2, heq1]
    exact ⟨hstep, hstep.le.trans ih_le⟩

/-- Every discrete log-concave probability mass function on `ℤ` is unimodal (`1`-modal). -/
theorem IsDiscreteLogConcave.isDiscreteNModal_one {p : ℤ → ℝ}
    (hp_pmf : IsDiscretePMF p) (hp_lc : IsDiscreteLogConcave p) :
    IsDiscreteNModal 1 p := by
  obtain ⟨m₁, m₂, _, hle, hge, hpos⟩ := hp_lc.exists_support_bounds
  obtain ⟨m₀, hm₀_pos⟩ := hp_pmf.exists_pos
  have hm₀_mem : m₀ ∈ Finset.Ioo m₁ m₂ := Finset.mem_Ioo.mpr
    ⟨lt_of_not_ge fun h ↦ hm₀_pos.ne' (hle m₀ h), lt_of_not_ge fun h ↦ hm₀_pos.ne' (hge m₀ h)⟩
  let I := Finset.Ioo m₁ m₂
  have hI : I.Nonempty := ⟨m₀, hm₀_mem⟩
  let M := I.sup' hI p
  obtain ⟨j_max, hj_max_I, hj_max_eq⟩ := Finset.exists_mem_eq_sup' hI p
  have hM_pos : 0 < M := by
    rw [show M = p j_max from hj_max_eq]
    exact hpos j_max (Finset.mem_Ioo.mp hj_max_I).1 (Finset.mem_Ioo.mp hj_max_I).2
  have hp_le_M : ∀ j : ℤ, p j ≤ M := fun j ↦ by
    by_cases hj : j ∈ I
    · exact Finset.le_sup' p hj
    · rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hj
      rcases hj with hj | hj
      · exact (hle j hj) ▸ hM_pos.le
      · exact (hge j hj) ▸ hM_pos.le
  let A := I.filter fun j ↦ p j = M
  have hA : A.Nonempty := ⟨j_max, Finset.mem_filter.mpr ⟨hj_max_I, hj_max_eq.symm⟩⟩
  let m := A.min' hA
  let b := A.max' hA
  have hmA : m ∈ A := Finset.min'_mem A hA
  have hbA : b ∈ A := Finset.max'_mem A hA
  have hmb : m ≤ b := Finset.min'_le A b hbA
  obtain ⟨hmI, hpm⟩ := Finset.mem_filter.mp hmA
  obtain ⟨hbI, hpb⟩ := Finset.mem_filter.mp hbA
  obtain ⟨hm_gt, hm_lt⟩ := Finset.mem_Ioo.mp hmI
  obtain ⟨hb_gt, hb_lt⟩ := Finset.mem_Ioo.mp hbI
  let k : ℕ := (b - m).toNat
  have hmk : m + k = b := by omega
  have hconst : ∀ j ∈ Set.Icc m b, p j = M := by
    intro j hj
    by_contra hne
    have hltM : p j < M := lt_of_le_of_ne (hp_le_M j) hne
    let B := (Finset.Icc m b).filter fun i ↦ p i < M
    have hB : B.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj, hltM⟩⟩
    let j₀ := B.min' hB
    obtain ⟨hj₀_Icc, hj₀_ltM⟩ := Finset.mem_filter.mp (Finset.min'_mem B hB)
    obtain ⟨hj₀_ge, hj₀_le⟩ := Finset.mem_Icc.mp hj₀_Icc
    have hj₀_gt_m : m < j₀ := lt_of_le_of_ne hj₀_ge fun heq ↦ by linarith [heq ▸ hpm]
    have hj₀_lt_b : j₀ < b := lt_of_le_of_ne hj₀_le fun heq ↦ by linarith [heq ▸ hpb]
    have hj₀_pred_eq : p (j₀ - 1) = M := by
      by_contra hne'
      have hmemB : j₀ - 1 ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, lt_of_le_of_ne (hp_le_M _) hne'⟩
      linarith [Finset.min'_le B (j₀ - 1) hmemB]
    have hlt0 : p j₀ < p (j₀ - 1) := by linarith
    let d : ℕ := (b - j₀).toNat
    have hstep := (discreteLogConcave_strictAnti_steps hp_pmf.nonneg hp_lc hpos (by omega) hlt0 d
      (by omega)).2
    have hjd : j₀ + d = b := by omega
    linarith [hjd ▸ hstep]
  have hmode_mb : IsDiscreteMode p (Set.Icc m (m + k)) := by
    rw [isDiscreteMode_Icc_iff]
    refine ⟨?_, fun j hj ↦ ?_, ?_⟩
    · rw [hpm]
      by_cases h1 : m - 1 ≤ m₁
      · exact (hle (m - 1) h1) ▸ hM_pos
      · refine lt_of_le_of_ne (hp_le_M (m - 1)) fun heq ↦ ?_
        have hmemA : m - 1 ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, heq⟩
        linarith [Finset.min'_le A (m - 1) hmemA]
    · rw [hmk] at hj
      rw [hconst j hj, hpm]
    · rw [hmk, hpb]
      by_cases h2 : m₂ ≤ b + 1
      · exact (hge (b + 1) h2) ▸ hM_pos
      · refine lt_of_le_of_ne (hp_le_M (b + 1)) fun heq ↦ ?_
        have hmemA : b + 1 ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, heq⟩
        linarith [Finset.le_max' A (b + 1) hmemA]
  have hmodes_eq : discreteModes p = {Set.Icc m (m + k)} := by
    ext s
    rw [mem_discreteModes_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hs ↦ hs ▸ hmode_mb⟩
    rintro ⟨m', k', rfl, hleft, hplat, hright⟩
    have hpm'_pos : 0 < p m' := lt_of_le_of_lt (hp_pmf.nonneg (m' - 1)) hleft
    have hpm'k'_eq : p (m' + k') = p m' := hplat (m' + k') (Set.right_mem_Icc.mpr (by omega))
    have hm'_I : m' ∈ I := Finset.mem_Ioo.mpr
      ⟨lt_of_not_ge fun h ↦ hpm'_pos.ne' (hle m' h), lt_of_not_ge fun h ↦ hpm'_pos.ne' (hge m' h)⟩
    have hm'k'_I : m' + k' ∈ I := Finset.mem_Ioo.mpr
      ⟨lt_of_not_ge fun h ↦ (hpm'k'_eq ▸ hpm'_pos).ne' (hle _ h),
       lt_of_not_ge fun h ↦ (hpm'k'_eq ▸ hpm'_pos).ne' (hge _ h)⟩
    have hpm'_eq_M : p m' = M := by
      refine le_antisymm (hp_le_M m') ?_
      by_contra hltM
      push Not at hltM
      rcases lt_or_ge (m' + k') m with hcase | hcase
      · let d : ℕ := (m - (m' + k' + 1)).toNat
        have hm'k'_gt : m₁ < m' + k' + 1 - 1 := by
          have := (Finset.mem_Ioo.mp hm'k'_I).1
          omega
        have hstep := (discreteLogConcave_strictAnti_steps (j₀ := m' + k' + 1) hp_pmf.nonneg
          hp_lc hpos hm'k'_gt (by simpa [add_sub_cancel_right] using hright) d (by omega)).2
        have hmd : m' + k' + 1 + d = m := by omega
        linarith [hmd ▸ hstep, hpm'k'_eq, hright]
      · have hbm' : b < m' := by
          by_contra hle_b
          push Not at hle_b
          have hj_in1 : max m m' ∈ Set.Icc m b := ⟨le_max_left _ _, max_le hmb hle_b⟩
          have hj_in2 : max m m' ∈ Set.Icc m' (m' + k') :=
            ⟨le_max_right _ _, max_le hcase (by omega)⟩
          linarith [hconst _ hj_in1, hplat _ hj_in2]
        let d : ℕ := (m' - 1 - b).toNat
        have hm'_lt : m' - 1 + 1 < m₂ := by
          have := (Finset.mem_Ioo.mp hm'_I).2
          omega
        have hstep := (discreteLogConcave_strictMono_steps (j₀ := m' - 1) hp_pmf.nonneg
          hp_lc hpos hm'_lt (by simpa [sub_add_cancel] using hleft) d (by omega)).2
        have hbd : m' - 1 - d = b := by omega
        linarith [hbd ▸ hstep, hleft]
    have hm'_A : m' ∈ A := Finset.mem_filter.mpr ⟨hm'_I, hpm'_eq_M⟩
    have hm'k'_A : m' + k' ∈ A := Finset.mem_filter.mpr ⟨hm'k'_I, hpm'k'_eq.trans hpm'_eq_M⟩
    have hm_le : m ≤ m' := Finset.min'_le A m' hm'_A
    have hk_le : m' + k' ≤ b := Finset.le_max' A (m' + k') hm'k'_A
    have hm_eq : m' = m := by
      refine le_antisymm ?_ hm_le
      by_contra hgt
      have hpred : m' - 1 ∈ Set.Icc m b := ⟨by omega, by omega⟩
      linarith [hconst (m' - 1) hpred, hleft]
    have hmk_eq : m' + k' = b := by
      refine le_antisymm hk_le ?_
      by_contra hlt
      have hsucc : m' + k' + 1 ∈ Set.Icc m b := ⟨by omega, by omega⟩
      linarith [hconst (m' + k' + 1) hsucc, hright, hpm'k'_eq]
    rw [hmk_eq, hm_eq, hmk]
  rw [isDiscreteNModal_iff, hmodes_eq, Set.encard_singleton, Nat.cast_one]

end DiscreteModes

/-! ### 4. Continuous Log-Concavity, Modes, Strict `$n$-Modality`, and Convolution -/

section ContinuousLogConcave

/-- On `ℝ`, `MeasureTheory.IsLogConcaveDensity f` is equivalent to `IsProbabilityDensity f`
together with the real power inequality `f(x)^α * f(y)^(1 - α) ≤ f(α * x + (1 - α) * y)` for all
`x, y : ℝ` and `α ∈ [0, 1]`. -/
theorem isLogConcaveDensity_real_iff_rpow {f : ℝ → ℝ} :
    MeasureTheory.IsLogConcaveDensity f ↔
      InformationTheory.IsProbabilityDensity f ∧
        ∀ x y : ℝ, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          f x ^ α * f y ^ (1 - α) ≤ f (α * x + (1 - α) * y) := by
  rw [MeasureTheory.isLogConcaveDensity_def, TauCeti.logConcave_def]
  refine and_congr_right fun hprob ↦ ⟨fun hlc x y α hα ↦ ?_, fun hrpow x y a b ha hb hab ↦ ?_⟩
  · obtain ⟨hα0, hα1⟩ := Set.mem_Icc.mp hα
    have hb0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hineq := hlc (x := x) (y := y) hα0 hb0 (add_sub_cancel α 1)
    rw [ENNReal.ofReal_rpow_of_nonneg (hprob.nonneg x) hα0,
      ENNReal.ofReal_rpow_of_nonneg (hprob.nonneg y) hb0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hprob.nonneg x) α),
      smul_eq_mul, smul_eq_mul, ENNReal.ofReal_le_ofReal_iff (hprob.nonneg _)] at hineq
    exact hineq
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    rw [ENNReal.ofReal_rpow_of_nonneg (hprob.nonneg x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hprob.nonneg y) hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hprob.nonneg x) a),
      smul_eq_mul, smul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (hrpow x y a ha_mem)

/-- For a strictly positive function `f : ℝ → ℝ`, `MeasureTheory.IsLogConcaveDensity f` is
equivalent to `IsProbabilityDensity f` together with concavity of `Real.log ∘ f` on `ℝ`. -/
theorem isLogConcaveDensity_real_iff_concaveOn_log {f : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < f x) :
    MeasureTheory.IsLogConcaveDensity f ↔
      InformationTheory.IsProbabilityDensity f ∧ ConcaveOn ℝ Set.univ (Real.log ∘ f) := by
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp [(hpos x).ne']
  rw [MeasureTheory.isLogConcaveDensity_iff_concaveOn_log, hsupp]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨convex_univ, h⟩⟩

/-- Every continuous log-concave probability density on `ℝ` attains a global maximum `m` such
that `f` is nondecreasing on `(-∞, m]` and nonincreasing on `[m, ∞)`. -/
theorem exists_monotoneOn_Iic_antitoneOn_Ici_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hcont : Continuous f) (hlc : MeasureTheory.IsLogConcaveDensity f) :
    ∃ m : ℝ, MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Ici m) := by
  have hprob := hlc.isProbabilityDensity
  have hex_pos : ∃ x₀ : ℝ, 0 < f x₀ := by
    by_contra h
    push Not at h
    have hf0 : f = 0 := funext fun x ↦ le_antisymm (h x) (hprob.nonneg x)
    have hint0 : ∫ x : ℝ, f x = 0 := by simp [hf0]
    linarith [hprob.integral_eq_one]
  obtain ⟨x₀, hc_pos⟩ := hex_pos
  set c : ℝ := f x₀
  let S : Set ℝ := {x : ℝ | c ≤ f x}
  have hx₀ : x₀ ∈ S := Set.mem_ofPred_eq.mpr le_rfl
  have hS_closed : IsClosed S := isClosed_Ici.preimage hcont
  have hS_eq : S = {x : ℝ | ENNReal.ofReal c ≤ ENNReal.ofReal (f x)} := by
    ext x
    exact (ENNReal.ofReal_le_ofReal_iff (hprob.nonneg x)).symm
  have hS_conv : Convex ℝ S := hS_eq ▸ hlc.logConcave.convex_ge (ENNReal.ofReal c)
  have hvol_le : ENNReal.ofReal c * volume S ≤ 1 := by
    calc ENNReal.ofReal c * volume S
        = ∫⁻ _ in S, ENNReal.ofReal c ∂volume := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (f x) ∂volume :=
            setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal hx
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂volume := MeasureTheory.setLIntegral_le_lintegral S _
      _ = ENNReal.ofReal (∫ x, f x) :=
            (ofReal_integral_eq_lintegral_ofReal hprob.integrable
              (ae_of_all _ hprob.nonneg)).symm
      _ = 1 := by rw [hprob.integral_eq_one, ENNReal.ofReal_one]
  have hS_sub : S ⊆ Metric.closedBall x₀ (1 / c) := by
    intro x hx
    have hseg : Set.uIcc x₀ x ⊆ S := segment_eq_uIcc x₀ x ▸ hS_conv.segment_subset hx₀ hx
    have hvol_seg : volume (Set.uIcc x₀ x) = ENNReal.ofReal |x - x₀| := by
      rw [Set.uIcc, Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
    have hmeas : ENNReal.ofReal (c * |x - x₀|) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul hc_pos.le, ← hvol_seg]
      exact (by gcongr : ENNReal.ofReal c * volume (Set.uIcc x₀ x) ≤
        ENNReal.ofReal c * volume S).trans hvol_le
    have hdist : c * |x - x₀| ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmeas
    rw [Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ hc_pos, mul_comm]
    exact hdist
  have hS_compact : IsCompact S :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hS_closed, Metric.isBounded_closedBall.subset hS_sub⟩
  obtain ⟨m, hmS, hm_max⟩ := hS_compact.exists_isMaxOn ⟨x₀, hx₀⟩ hcont.continuousOn
  have hm_global : ∀ x : ℝ, f x ≤ f m := fun x ↦ by
    by_cases hx : x ∈ S
    · exact hm_max hx
    · have hlt : f x < c := not_le.mp hx
      exact hlt.le.trans (hm_max hx₀)
  refine ⟨m, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hxm
    · exact (le_antisymm (Set.mem_Iic.mp hy) hxy) ▸ le_rfl
    · have hmx : 0 < m - x := sub_pos.mpr hxm
      have ha : 0 ≤ (m - y) / (m - x) := div_nonneg (sub_nonneg.mpr hy) hmx.le
      have hb : 0 ≤ (y - x) / (m - x) := div_nonneg (sub_nonneg.mpr hxy) hmx.le
      have hab : (m - y) / (m - x) + (y - x) / (m - x) = 1 := by field_simp [hmx.ne']; ring
      have hcomb : ((m - y) / (m - x)) • x + ((y - x) / (m - x)) • m = y := by
        simp only [smul_eq_mul]; field_simp [hmx.ne']; ring
      have hge := hlc.logConcave.ge_on_segment' (x := x) (y := m) ha hb hab
      rw [hcomb, min_eq_left (ENNReal.ofReal_le_ofReal (hm_global x)),
        ENNReal.ofReal_le_ofReal_iff (hprob.nonneg y)] at hge
      exact hge
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hmy
    · exact (le_antisymm hxy (Set.mem_Ici.mp hx)) ▸ le_rfl
    · have hym : 0 < y - m := sub_pos.mpr hmy
      have ha : 0 ≤ (y - x) / (y - m) := div_nonneg (sub_nonneg.mpr hxy) hym.le
      have hb : 0 ≤ (x - m) / (y - m) := div_nonneg (sub_nonneg.mpr hx) hym.le
      have hab : (y - x) / (y - m) + (x - m) / (y - m) = 1 := by field_simp [hym.ne']; ring
      have hcomb : ((y - x) / (y - m)) • m + ((x - m) / (y - m)) • y = x := by
        simp only [smul_eq_mul]; field_simp [hym.ne']; ring
      have hge := hlc.logConcave.ge_on_segment' (x := m) (y := y) ha hb hab
      rw [hcomb, min_eq_right (ENNReal.ofReal_le_ofReal (hm_global y)),
        ENNReal.ofReal_le_ofReal_iff (hprob.nonneg x)] at hge
      exact hge

end ContinuousLogConcave

section ContinuousModes

/-- A point `a` is a strict local maximum of `f` if `f x < f a` for all `x ≠ a` in a neighborhood
of `a`. -/
def IsStrictLocalMax {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f x < f a

theorem isStrictLocalMax_def {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) :
    IsStrictLocalMax f a = (∀ᶠ x in 𝓝[≠] a, f x < f a) := (rfl)

@[simp, grind =]
theorem isStrictLocalMax_iff {α β : Type*} [TopologicalSpace α] [LT β] {f : α → β} {a : α} :
    IsStrictLocalMax f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f x < f a := by
  simp [isStrictLocalMax_def, eventually_nhdsWithin_iff]

/-- Every strict local maximum is a local maximum (`IsLocalMax`). -/
theorem IsStrictLocalMax.isLocalMax {α β : Type*} [TopologicalSpace α] [PartialOrder β]
    {f : α → β} {a : α} (h : IsStrictLocalMax f a) : IsLocalMax f a :=
  (isStrictLocalMax_iff.mp h).mono fun _ hx ↦
    (eq_or_ne _ a).elim (fun h' ↦ h' ▸ le_rfl) fun h' ↦ (hx h').le

/-- The set of modes (local maxima) of a real-valued function `f : ℝ → ℝ`. -/
def continuousModes (f : ℝ → ℝ) : Set ℝ := {x : ℝ | IsLocalMax f x}
theorem continuousModes_def (f : ℝ → ℝ) : continuousModes f = {x : ℝ | IsLocalMax f x} := (rfl)
@[simp, grind =] theorem mem_continuousModes_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ continuousModes f ↔ IsLocalMax f x := Iff.rfl

/-- A function `f : ℝ → ℝ` is continuously `$n$-modal` if its set of local maxima has extended
cardinality `n`. -/
def IsContinuousNModal (n : ℕ) (f : ℝ → ℝ) : Prop := (continuousModes f).encard = n
theorem isContinuousNModal_def (n : ℕ) (f : ℝ → ℝ) :
    IsContinuousNModal n f = ((continuousModes f).encard = n) := (rfl)
@[simp, grind =] theorem isContinuousNModal_iff {n : ℕ} {f : ℝ → ℝ} :
    IsContinuousNModal n f ↔ (continuousModes f).encard = n := Iff.rfl

/-- Any continuously `$n$-modal` function has finitely many local maxima. -/
theorem IsContinuousNModal.finite {n : ℕ} {f : ℝ → ℝ} (h : IsContinuousNModal n f) :
    (continuousModes f).Finite :=
  Set.encard_lt_top_iff.mp (h ▸ ENat.natCast_lt_top n)

/-- For a continuously `$n$-modal` function, `(continuousModes f).ncard = n`. -/
theorem IsContinuousNModal.ncard_eq {n : ℕ} {f : ℝ → ℝ} (h : IsContinuousNModal n f) :
    (continuousModes f).ncard = n := by
  rw [Set.ncard_def, h, ENat.toNat_natCast]

/-- Any finite set of modes bounds the extended cardinality of `continuousModes f` from below. -/
theorem le_encard_continuousModes_of_finset {f : ℝ → ℝ} {S : Finset ℝ}
    (hS : ∀ x ∈ S, x ∈ continuousModes f) :
    (S.card : ℕ∞) ≤ (continuousModes f).encard := by
  rw [← Set.encard_coe_eq_coe_finsetCard S]
  exact Set.encard_le_encard fun x hx ↦ hS x (Finset.mem_coe.mp hx)

/-- If `f` is continuous on `[a, b]` and strictly larger at an interior point `c ∈ (a, b)` than
at both endpoints `a` and `b`, then `f` has a local maximum in `(a, b)`. -/
theorem exists_mem_continuousModes_Ioo_of_lt {f : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a < f c) (hb : f b < f c) :
    ∃ x ∈ Set.Ioo a b, x ∈ continuousModes f := by
  have hc_mem : c ∈ Set.Icc a b := ⟨hac.le, hcb.le⟩
  obtain ⟨x, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hc_mem⟩ hf
  have hfc_le : f c ≤ f x := hx_max hc_mem
  have hxa : a < x := lt_of_le_of_ne hx_mem.1 fun h ↦ by linarith [h ▸ hfc_le]
  have hxb : x < b := lt_of_le_of_ne hx_mem.2 fun h ↦ by linarith [h ▸ hfc_le]
  exact ⟨x, ⟨hxa, hxb⟩, hx_max.isLocalMax (Icc_mem_nhds hxa hxb)⟩

/-- A function `f : ℝ → ℝ` is strictly `$n$-modal` in `a : Fin n → ℝ` if `1 ≤ n` and there exist
interlaced valley points `a₀ < b₀ < a₁ < ... < b_{n-2} < a_{n-1}` such that `f` is strictly
increasing on `(-∞, a₀]` and `[b_i, a_{i+1}]` and strictly decreasing on `[a_i, b_i]` and
`[a_{n-1}, ∞)`. -/
def IsStrictlyNModalIn (n : ℕ) (a : Fin n → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (hn : 1 ≤ n) (b : Fin (n - 1) → ℝ),
    StrictMonoOn f (Set.Iic (a ⟨0, by omega⟩)) ∧
    StrictAntiOn f (Set.Ici (a ⟨n - 1, by omega⟩)) ∧
    ∀ i : Fin (n - 1),
      a ⟨i.1, by omega⟩ < b i ∧
      b i < a ⟨i.1 + 1, by omega⟩ ∧
      StrictAntiOn f (Set.Icc (a ⟨i.1, by omega⟩) (b i)) ∧
      StrictMonoOn f (Set.Icc (b i) (a ⟨i.1 + 1, by omega⟩))

theorem isStrictlyNModalIn_def (n : ℕ) (a : Fin n → ℝ) (f : ℝ → ℝ) :
    IsStrictlyNModalIn n a f =
      (∃ (hn : 1 ≤ n) (b : Fin (n - 1) → ℝ),
        StrictMonoOn f (Set.Iic (a ⟨0, by omega⟩)) ∧
        StrictAntiOn f (Set.Ici (a ⟨n - 1, by omega⟩)) ∧
        ∀ i : Fin (n - 1),
          a ⟨i.1, by omega⟩ < b i ∧
          b i < a ⟨i.1 + 1, by omega⟩ ∧
          StrictAntiOn f (Set.Icc (a ⟨i.1, by omega⟩) (b i)) ∧
          StrictMonoOn f (Set.Icc (b i) (a ⟨i.1 + 1, by omega⟩))) := (rfl)

@[simp, grind =]
theorem isStrictlyNModalIn_iff {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ} :
    IsStrictlyNModalIn n a f ↔
      ∃ (hn : 1 ≤ n) (b : Fin (n - 1) → ℝ),
        StrictMonoOn f (Set.Iic (a ⟨0, by omega⟩)) ∧
        StrictAntiOn f (Set.Ici (a ⟨n - 1, by omega⟩)) ∧
        ∀ i : Fin (n - 1),
          a ⟨i.1, by omega⟩ < b i ∧
          b i < a ⟨i.1 + 1, by omega⟩ ∧
          StrictAntiOn f (Set.Icc (a ⟨i.1, by omega⟩) (b i)) ∧
          StrictMonoOn f (Set.Icc (b i) (a ⟨i.1 + 1, by omega⟩)) := Iff.rfl

/-- A function `f : ℝ → ℝ` is strictly `$n$-modal` if it is strictly `$n$-modal` in some tuple
`a : Fin n → ℝ`. -/
def IsStrictlyNModal (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Fin n → ℝ, IsStrictlyNModalIn n a f

theorem isStrictlyNModal_def (n : ℕ) (f : ℝ → ℝ) :
    IsStrictlyNModal n f = (∃ a : Fin n → ℝ, IsStrictlyNModalIn n a f) := (rfl)

@[simp, grind =]
theorem isStrictlyNModal_iff {n : ℕ} {f : ℝ → ℝ} :
    IsStrictlyNModal n f ↔ ∃ a : Fin n → ℝ, IsStrictlyNModalIn n a f := Iff.rfl

/-- The mode locations `a : Fin n → ℝ` in `IsStrictlyNModalIn n a f` are strictly increasing. -/
theorem IsStrictlyNModalIn.strictMono_modes {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsStrictlyNModalIn n a f) : StrictMono a := by
  obtain ⟨hn, b, _, _, hb⟩ := hf
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) → a ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ := fun k hk ↦
    (hb ⟨k, by omega⟩).1.trans (hb ⟨k, by omega⟩).2.1
  have hnat : ∀ i d : ℕ, 0 < d → (hid : i + d < n) → a ⟨i, by omega⟩ < a ⟨i + d, hid⟩ := by
    intro i d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ hid
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact hstep i hid
      · exact (ih hd_pos (by omega)).trans (hstep (i + d) hid)
  intro i j hij
  have hij_val : i.1 < j.1 := hij
  have hd : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij_val
  have heq : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [heq]
  exact hnat i.1 (j.1 - i.1) hd (by omega)

/-- A function strictly increasing on `(-∞, m]` and strictly decreasing on `[m, ∞)` is strictly
`1`-modal. -/
theorem isStrictlyNModal_one_of_strictMonoOn_strictAntiOn {f : ℝ → ℝ} {m : ℝ}
    (hmono : StrictMonoOn f (Set.Iic m)) (hanti : StrictAntiOn f (Set.Ici m)) :
    IsStrictlyNModal 1 f :=
  ⟨fun _ ↦ m, le_rfl, Fin.elim0, hmono, hanti, fun i ↦ i.elim0⟩

/-- Constructor for strictly `2`-modal functions with modes at `-m` and `m` (`0 < m`) and valley
at `0`. -/
theorem isStrictlyNModal_two_of_symm {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (h1 : StrictMonoOn f (Set.Iic (-m))) (h2 : StrictAntiOn f (Set.Icc (-m) 0))
    (h3 : StrictMonoOn f (Set.Icc 0 m)) (h4 : StrictAntiOn f (Set.Ici m)) :
    IsStrictlyNModal 2 f := by
  refine ⟨fun i ↦ if i.1 = 0 then -m else m, by omega, fun _ ↦ 0, h1, h4, fun i ↦ ?_⟩
  simp [hm, neg_lt_zero.mpr hm, h2, h3]

private lemma not_isLocalMax_of_strictMono_right {f : ℝ → ℝ} {x v : ℝ} (hxv : x < v)
    (h : StrictMonoOn f (Set.Icc x v)) : ¬ IsLocalMax f x := by
  intro hmax
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  let y := min (x + ε / 2) v
  have hxy : x < y := lt_min (by linarith) hxv
  have hyv : y ≤ v := min_le_right _ _
  have hdist : dist y x < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    have hy_le : y ≤ x + ε / 2 := min_le_left _ _
    linarith
  linarith [hball hdist, h (Set.left_mem_Icc.mpr hxv.le) ⟨hxy.le, hyv⟩ hxy]

private lemma not_isLocalMax_of_strictAnti_left {f : ℝ → ℝ} {u x : ℝ} (hux : u < x)
    (h : StrictAntiOn f (Set.Icc u x)) : ¬ IsLocalMax f x := by
  intro hmax
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  let y := max (x - ε / 2) u
  have hyx : y < x := max_lt (by linarith) hux
  have huy : u ≤ y := le_max_right _ _
  have hdist : dist y x < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
    have hy_ge : x - ε / 2 ≤ y := le_max_left _ _
    linarith
  linarith [hball hdist, h ⟨huy, hyx.le⟩ (Set.right_mem_Icc.mpr hux.le) hyx]

private lemma isStrictLocalMax_mode_of_isStrictlyNModalIn {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsStrictlyNModalIn n a f) (k : Fin n) : IsStrictLocalMax f (a k) := by
  obtain ⟨hn, b, hleft, hright, hb⟩ := hf
  have hL : ∃ u < a k, ∀ x ∈ Set.Ioo u (a k), f x < f (a k) := by
    by_cases hk0 : k.1 = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      refine ⟨a k - 1, by linarith, fun x hx ↦ ?_⟩
      rw [hkeq] at hx ⊢
      exact hleft hx.2.le le_rfl hx.2
    · let i : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
      have hkeq : k = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      refine ⟨b i, hkeq ▸ (hb i).2.1, fun x hx ↦ ?_⟩
      rw [hkeq] at hx ⊢
      exact (hb i).2.2.2 ⟨hx.1.le, hx.2.le⟩ (Set.right_mem_Icc.mpr (hb i).2.1.le) hx.2
  have hR : ∃ v > a k, ∀ x ∈ Set.Ioo (a k) v, f x < f (a k) := by
    by_cases hkn : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hkn
      refine ⟨a k + 1, by linarith, fun x hx ↦ ?_⟩
      rw [hkeq] at hx ⊢
      exact hright le_rfl hx.1.le hx.1
    · let i : Fin (n - 1) := ⟨k.1, by omega⟩
      have hkeq : k = ⟨i.1, by omega⟩ := Fin.ext rfl
      refine ⟨b i, hkeq ▸ (hb i).1, fun x hx ↦ ?_⟩
      rw [hkeq] at hx ⊢
      exact (hb i).2.2.1 (Set.left_mem_Icc.mpr (hb i).1.le) ⟨hx.1.le, hx.2.le⟩ hx.1
  obtain ⟨u, hu, hLu⟩ := hL
  obtain ⟨v, hv, hRv⟩ := hR
  rw [isStrictLocalMax_iff]
  filter_upwards [Ioo_mem_nhds hu hv] with x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hLu x ⟨hx.1, hlt⟩
  · exact hRv x ⟨hgt, hx.2⟩

private lemma not_isLocalMax_of_notMem_range {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsStrictlyNModalIn n a f) {x : ℝ} (hx : x ∉ Set.range a) : ¬ IsLocalMax f x := by
  obtain ⟨hn, b, hleft, hright, hb⟩ := hf
  have hx_ne : ∀ k : Fin n, x ≠ a k := fun k h ↦ hx ⟨k, h.symm⟩
  rcases lt_or_ge x (a ⟨0, by omega⟩) with hlt0 | hge0
  · exact not_isLocalMax_of_strictMono_right hlt0
      (hleft.mono fun y hy ↦ hy.2)
  · rcases lt_or_ge (a ⟨n - 1, by omega⟩) x with hgtn | hlen
    · exact not_isLocalMax_of_strictAnti_left hgtn
        (hright.mono fun y hy ↦ hy.1)
    · have hgt0 : a ⟨0, by omega⟩ < x := lt_of_le_of_ne hge0 (hx_ne _).symm
      have hltn : x < a ⟨n - 1, by omega⟩ := lt_of_le_of_ne hlen (hx_ne _)
      let S := Finset.univ.filter fun k : Fin n ↦ a k < x
      have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩⟩
      let k := S.max' hS_ne
      have hk_lt : a k < x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hk_ne_last : k.1 < n - 1 := by
        by_contra hge
        have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        linarith [hkeq ▸ hk_lt]
      have hx_le_succ : x ≤ a ⟨k.1 + 1, by omega⟩ := by
        by_contra hlt_succ
        push Not at hlt_succ
        have hmem : (⟨k.1 + 1, by omega⟩ : Fin n) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_succ⟩
        have hle_max : k.1 + 1 ≤ k.1 := Fin.le_def.mp (Finset.le_max' S _ hmem)
        omega
      have hx_lt_succ : x < a ⟨k.1 + 1, by omega⟩ :=
        lt_of_le_of_ne hx_le_succ (hx_ne _)
      let i : Fin (n - 1) := ⟨k.1, hk_ne_last⟩
      have hai_lt : a ⟨i.1, by omega⟩ < x := hk_lt
      rcases le_or_gt x (b i) with hxb | hbx
      · exact not_isLocalMax_of_strictAnti_left hai_lt
          ((hb i).2.2.1.mono fun y hy ↦ ⟨hy.1, hy.2.trans hxb⟩)
      · exact not_isLocalMax_of_strictMono_right hx_lt_succ
          ((hb i).2.2.2.mono fun y hy ↦ ⟨hbx.le.trans hy.1, hy.2⟩)

/-- For a function `f` strictly `$n$-modal` in `a`, its set of modes `continuousModes f` is
precisely `Set.range a`. -/
theorem IsStrictlyNModalIn.continuousModes_eq {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsStrictlyNModalIn n a f) : continuousModes f = Set.range a := by
  ext x
  rw [mem_continuousModes_iff]
  refine ⟨fun hmax ↦ by_contra fun hx ↦ not_isLocalMax_of_notMem_range hf hx hmax, ?_⟩
  rintro ⟨k, rfl⟩
  exact (isStrictLocalMax_mode_of_isStrictlyNModalIn hf k).isLocalMax

/-- For a function `f` strictly `$n$-modal` in `a`, its set of strict local maxima is precisely
`Set.range a`. -/
theorem IsStrictlyNModalIn.strictLocalMax_eq {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsStrictlyNModalIn n a f) : {x : ℝ | IsStrictLocalMax f x} = Set.range a := by
  ext x
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hstrict ↦ ?_, ?_⟩
  · rw [← hf.continuousModes_eq, mem_continuousModes_iff]
    exact hstrict.isLocalMax
  · rintro ⟨k, rfl⟩
    exact isStrictLocalMax_mode_of_isStrictlyNModalIn hf k

/-- Every strictly `$n$-modal` function on `ℝ` has exactly `n` continuous modes. -/
theorem IsStrictlyNModal.isContinuousNModal {n : ℕ} {f : ℝ → ℝ} (hf : IsStrictlyNModal n f) :
    IsContinuousNModal n f := by
  obtain ⟨a, ha⟩ := hf
  rw [isContinuousNModal_iff, ha.continuousModes_eq, ha.strictMono_modes.injective.encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

end ContinuousModes

section ContinuousConvolution

/-- Continuous convolution on `ℝ` preserves Lebesgue probability densities. -/
theorem isProbabilityDensity_convolution {f g : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hg : InformationTheory.IsProbabilityDensity g) :
    InformationTheory.IsProbabilityDensity (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := by
  rw [InformationTheory.isProbabilityDensity_iff]
  refine ⟨fun x ↦ MeasureTheory.integral_nonneg fun t ↦
      mul_nonneg (hf.nonneg t) (hg.nonneg (x - t)),
    hf.integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.integrable, ?_⟩
  rw [MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.integrable hg.integrable,
    ContinuousLinearMap.mul_apply', hf.integral_eq_one, hg.integral_eq_one, mul_one]

/-- The continuous convolution of two even real-valued functions on `ℝ` is even. -/
theorem even_convolution {f g : ℝ → ℝ} (hf : f.Even) (hg : g.Even) :
    Function.Even (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := fun x ↦
  MeasureTheory.convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ) (x := x)
    (.of_forall hf) (.of_forall hg)

/-- The measure convolution of two absolutely continuous probability laws on `ℝ` with measurable
densities `f` and `g` has density `f ⋆ g`. -/
theorem conv_withDensity_eq_withDensity_convolution {f g : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x) :=
  MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution hf_meas hg_meas
    hf.nonneg hg.nonneg
    (hf.integrable.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg.integrable)

end ContinuousConvolution

end Papers.arxiv_2102_09293
