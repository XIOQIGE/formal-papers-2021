module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobey Mathis and Kiko Kawamura,
   "Revolving sequences and Terdragon", arXiv:2106.10549 (v1),
   https://arxiv.org/abs/2106.10549. Original paper copyright (c) 2021 Tobey Mathis and
   Kiko Kawamura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Revolving Alphabets, Consecutive Nonzero Transitions, and Generalized Revolving Sequences

This module develops the foundational alphabet, sequence-manipulation, compactness, and generalized
revolving sequence API for Tobey Mathis and Kiko Kawamura, *Revolving sequences and Terdragon*
(`arXiv:2106.10549v1`, `6-19-Revolving_Terdragon.tex`).

For a real rotation angle $\theta \in \mathbb{R}$, we define the unit-circle rotation factor
$e^{i\theta} = \exp(\theta i) \in \mathbb{C}$ (`rotUnit`) and the revolving alphabet
$\Delta_\theta = \{0\} \cup \{e^{k i \theta} : k \in \mathbb{Z}\}$ (`revolvingAlphabet`).
When $|\theta| = 2\pi q / p$ with $p > 0$, $e^{i\theta}$ satisfies $(e^{i\theta})^p = 1$ and
$\Delta_\theta$ coincides with the finite set $\{0, 1, e^{i\theta}, \dots, e^{(p-1)i\theta}\}$.

We further formalize sequence shift and prepend operations (`seqTail`, `seqCons`),
consecutive nonzero index pairs (`IsAdjacentNonzero`) and their equivalence with
step-by-step transition rules phrased via $j_0(k) = \max\{j \le k : \delta_j \ne 0\}$, first-nonzero
normalization (`IsFirstNonzeroOne`, `HasFirstNonzeroOne`), a compactness and
summability toolkit for power-series evaluations over finite alphabets via Tychonoff's theorem and
the Weierstrass $M$-test, and the Generalized Revolving Condition (`SatisfiesGRC`,
`genRevolvingSet`).

## Main declarations

* `rotUnit`, `revolvingAlphabet`: unit-circle rotation $e^{i\theta}$ and alphabet
  $\Delta_\theta$, together with norm, conjugation, power, rationality, and finiteness properties
  (`rotUnit_pow_eq_one_of_abs_eq`, `revolvingAlphabet_eq_insert_image_Iio`,
  `finite_revolvingAlphabet`, `rotUnit_ne_one_of_abs_eq`).
* `seqTail`, `seqCons`: sequence tail shift and head prepending on
  $\mathbb{N} \to \mathbb{C}$.
* `IsAdjacentNonzero`, `forall_isAdjacentNonzero_iff_findGreatest`: consecutive
  nonzero index pairs and equivalence with transition rules formulated via `Nat.findGreatest`.
* `IsFirstNonzeroOne`, `HasFirstNonzeroOne`: normalization requiring the first
  nonzero term of a sequence (vacuously or existentially) to equal $1$.
* `summable_norm_mul_of_norm_le_one`, `summable_mul_of_norm_le_one`,
  `tsum_seqCons_mul`, `isCompact_image_tsum_of_finite_alphabet`,
  `isClosed_isFirstNonzeroOne_subtype`, `isClosed_adjacentRule_subtype`:
  summability, series head-splitting, cylinder closedness, and compactness of series images over
  finite complex alphabets.
* `SatisfiesGRC`, `genRevolvingSet`: the Generalized Revolving Condition and the
  space $W_\theta$ of generalized revolving sequences, norm bound and subspace closedness
  (`norm_le_one_of_satisfiesGRC`, `isClosed_satisfiesGRC_subtype`), shift/prepend
  closure (`satisfiesGRC_seqTail`, `satisfiesGRC_seqCons_zero_iff`,
  `satisfiesGRC_seqCons_one_rotUnit_iff`), and cyclic rotation decomposition
  (`satisfiesGRC_rotUnit_pow_mul`, `exists_rotUnit_pow_mul_isFirstNonzeroOne`).

## Source correspondence

* `6-19-Revolving_Terdragon.tex`:
  * Introduction (lines 72–75) and Section 1 (lines 134–135), alphabet $\Delta_\theta$ for
    $|\theta| = 2\pi q / p$: `rotUnit`, `revolvingAlphabet`,
    `rotUnit_pow_eq_one_of_abs_eq`, `revolvingAlphabet_eq_insert_image_Iio`,
    `finite_revolvingAlphabet`, `rotUnit_ne_one_of_abs_eq`.
  * Section 1, Definition 1.1 (lines 137–140), Generalized Revolving Condition and $W_\theta$:
    `IsAdjacentNonzero`, `SatisfiesGRC`, `genRevolvingSet`,
    `satisfiesGRC_iff_findGreatest`.
  * Section 1, Proposition 1.2 and Remark 1.3 (lines 183–214), first-nonzero normalization and
    $p$-fold rotational decomposition: `IsFirstNonzeroOne`,
    `HasFirstNonzeroOne`, `satisfiesGRC_seqCons_one_rotUnit_iff`,
    `exists_rotUnit_pow_mul_isFirstNonzeroOne`.
  * Sections 2–3, Definitions 2.1 and 3.1 (lines 235–248, 373–381), step-by-step transition rules
    via $j_0(k) = \max\{j \le k : \delta_j \ne 0\}$ and compact attractor infrastructure:
    `forall_isAdjacentNonzero_iff_findGreatest`,
    `isCompact_image_tsum_of_finite_alphabet`,
    `isClosed_isFirstNonzeroOne_subtype`, `isClosed_adjacentRule_subtype`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_10549

/-! ### Unit-circle rotation factor and revolving alphabet -/

/-- The unit-circle rotation factor $e^{i\theta} = \exp(\theta i) \in \mathbb{C}$ for an angle
$\theta \in \mathbb{R}$. -/
noncomputable def rotUnit (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional unfolding of `rotUnit`. -/
theorem rotUnit_def (θ : ℝ) : rotUnit θ = Complex.exp ((θ : ℂ) * Complex.I) :=
  rfl

/-- `rotUnit θ` has unit complex norm for every real angle `θ`. -/
@[simp]
theorem norm_rotUnit (θ : ℝ) : ‖rotUnit θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- `rotUnit θ` is nonzero for every real angle `θ`. -/
theorem rotUnit_ne_zero (θ : ℝ) : rotUnit θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- At angle `0`, `rotUnit 0 = 1`. -/
@[simp]
theorem rotUnit_zero : rotUnit 0 = 1 := by
  simp [rotUnit_def]

/-- `rotUnit` converts angle addition into complex multiplication. -/
theorem rotUnit_add (θ₁ θ₂ : ℝ) : rotUnit (θ₁ + θ₂) = rotUnit θ₁ * rotUnit θ₂ := by
  rw [rotUnit_def, rotUnit_def, rotUnit_def, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Multiplication of `rotUnit θ` and `rotUnit (-θ)` yields `1`. -/
@[simp]
theorem rotUnit_mul_rotUnit_neg (θ : ℝ) : rotUnit θ * rotUnit (-θ) = 1 := by
  rw [← rotUnit_add, add_neg_cancel, rotUnit_zero]

/-- Multiplication of `rotUnit (-θ)` and `rotUnit θ` yields `1`. -/
@[simp]
theorem rotUnit_neg_mul_rotUnit (θ : ℝ) : rotUnit (-θ) * rotUnit θ = 1 := by
  rw [← rotUnit_add, neg_add_cancel, rotUnit_zero]

/-- Negating the angle inverts `rotUnit θ`. -/
theorem rotUnit_neg (θ : ℝ) : rotUnit (-θ) = (rotUnit θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (rotUnit_neg_mul_rotUnit θ)

/-- Complex conjugation maps `rotUnit θ` to `rotUnit (-θ)`. -/
theorem star_rotUnit (θ : ℝ) : starRingEnd ℂ (rotUnit θ) = rotUnit (-θ) := by
  rw [rotUnit_def, rotUnit_def, ← Complex.exp_conj]
  simp

/-- Integer powers of `rotUnit θ` satisfy `(e^{i\theta})^k = \exp(k \theta i)`. -/
theorem rotUnit_zpow (θ : ℝ) (k : ℤ) :
    rotUnit θ ^ k = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [rotUnit_def, ← Complex.exp_int_mul, mul_assoc]

/-- Natural powers of `rotUnit θ` satisfy `(e^{i\theta})^n = \exp(n \theta i)`. -/
theorem rotUnit_pow (θ : ℝ) (n : ℕ) :
    rotUnit θ ^ n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [rotUnit_def, ← Complex.exp_nat_mul, mul_assoc]

/-- The revolving alphabet $\Delta_\theta = \{0\} \cup \{(e^{i\theta})^k : k \in \mathbb{Z}\}$
associated with a real angle $\theta \in \mathbb{R}$. -/
noncomputable def revolvingAlphabet (θ : ℝ) : Set ℂ :=
  insert 0 (Set.range fun k : ℤ ↦ rotUnit θ ^ k)

/-- Definitional unfolding of `revolvingAlphabet`. -/
theorem revolvingAlphabet_def (θ : ℝ) :
    revolvingAlphabet θ = insert 0 (Set.range fun k : ℤ ↦ rotUnit θ ^ k) :=
  rfl

/-- Membership characterization for `revolvingAlphabet θ`. -/
theorem mem_revolvingAlphabet_iff {θ : ℝ} {z : ℂ} :
    z ∈ revolvingAlphabet θ ↔ z = 0 ∨ ∃ k : ℤ, rotUnit θ ^ k = z := by
  simp [revolvingAlphabet_def]

/-- Zero belongs to `revolvingAlphabet θ` for every real angle `θ`. -/
@[simp]
theorem zero_mem_revolvingAlphabet (θ : ℝ) : (0 : ℂ) ∈ revolvingAlphabet θ :=
  Set.mem_insert 0 _

/-- Every integer power of `rotUnit θ` belongs to `revolvingAlphabet θ`. -/
@[simp]
theorem rotUnit_zpow_mem_revolvingAlphabet (θ : ℝ) (k : ℤ) :
    rotUnit θ ^ k ∈ revolvingAlphabet θ :=
  Set.mem_insert_of_mem 0 ⟨k, rfl⟩

/-- Every natural power of `rotUnit θ` belongs to `revolvingAlphabet θ`. -/
@[simp]
theorem rotUnit_pow_mem_revolvingAlphabet (θ : ℝ) (n : ℕ) :
    rotUnit θ ^ n ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mem_revolvingAlphabet θ (n : ℤ)

/-- `1` belongs to `revolvingAlphabet θ` for every real angle `θ`. -/
@[simp]
theorem one_mem_revolvingAlphabet (θ : ℝ) : (1 : ℂ) ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mem_revolvingAlphabet θ 0

/-- `rotUnit θ` belongs to `revolvingAlphabet θ` for every real angle `θ`. -/
@[simp]
theorem rotUnit_mem_revolvingAlphabet (θ : ℝ) : rotUnit θ ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mem_revolvingAlphabet θ 1

/-- Every element of `revolvingAlphabet θ` has norm at most `1`. -/
theorem norm_le_one_of_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (hz : z ∈ revolvingAlphabet θ) :
    ‖z‖ ≤ 1 := by
  rcases mem_revolvingAlphabet_iff.mp hz with rfl | ⟨k, rfl⟩
  · simp
  · simp

/-- Every nonzero element of `revolvingAlphabet θ` lies on the unit circle. -/
theorem norm_eq_one_of_mem_revolvingAlphabet_ne_zero {θ : ℝ} {z : ℂ}
    (hz : z ∈ revolvingAlphabet θ) (hz0 : z ≠ 0) : ‖z‖ = 1 := by
  rcases mem_revolvingAlphabet_iff.mp hz with rfl | ⟨k, rfl⟩
  · exact absurd rfl hz0
  · simp

/-- `revolvingAlphabet θ` is closed under multiplication by integer powers of `rotUnit θ`. -/
theorem rotUnit_zpow_mul_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (k : ℤ)
    (hz : z ∈ revolvingAlphabet θ) : rotUnit θ ^ k * z ∈ revolvingAlphabet θ := by
  rcases mem_revolvingAlphabet_iff.mp hz with rfl | ⟨m, rfl⟩
  · simp
  · rw [← zpow_add₀ (rotUnit_ne_zero θ)]
    exact rotUnit_zpow_mem_revolvingAlphabet θ (k + m)

/-- `revolvingAlphabet θ` is closed under multiplication by natural powers of `rotUnit θ`. -/
theorem rotUnit_pow_mul_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (n : ℕ)
    (hz : z ∈ revolvingAlphabet θ) : rotUnit θ ^ n * z ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mul_mem_revolvingAlphabet (n : ℤ) hz

/-- `revolvingAlphabet θ` is closed under multiplication by `rotUnit θ`. -/
theorem rotUnit_mul_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (hz : z ∈ revolvingAlphabet θ) :
    rotUnit θ * z ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mul_mem_revolvingAlphabet 1 hz

/-- `revolvingAlphabet θ` is closed under multiplication by `(rotUnit θ)⁻¹`. -/
theorem rotUnit_inv_mul_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (hz : z ∈ revolvingAlphabet θ) :
    (rotUnit θ)⁻¹ * z ∈ revolvingAlphabet θ := by
  simpa using rotUnit_zpow_mul_mem_revolvingAlphabet (-1) hz

/-- `revolvingAlphabet θ` is closed under multiplication by `rotUnit (-θ)`. -/
theorem rotUnit_neg_mul_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (hz : z ∈ revolvingAlphabet θ) :
    rotUnit (-θ) * z ∈ revolvingAlphabet θ := by
  rw [rotUnit_neg]
  exact rotUnit_inv_mul_mem_revolvingAlphabet hz

/-- `revolvingAlphabet θ` is closed under complex conjugation. -/
theorem conj_mem_revolvingAlphabet {θ : ℝ} {z : ℂ} (hz : z ∈ revolvingAlphabet θ) :
    starRingEnd ℂ z ∈ revolvingAlphabet θ := by
  rcases mem_revolvingAlphabet_iff.mp hz with rfl | ⟨k, rfl⟩
  · simp
  · rw [map_zpow₀, star_rotUnit, rotUnit_neg, inv_zpow, ← zpow_neg]
    exact rotUnit_zpow_mem_revolvingAlphabet θ (-k)

/-- Negating the angle leaves `revolvingAlphabet` unchanged. -/
@[simp]
theorem revolvingAlphabet_neg (θ : ℝ) : revolvingAlphabet (-θ) = revolvingAlphabet θ := by
  ext z
  simp only [mem_revolvingAlphabet_iff, rotUnit_neg, inv_zpow, ← zpow_neg]
  exact or_congr_right ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

/-- If $|\theta| = 2\pi q / p$ with $p > 0$, then $(e^{i\theta})^p = 1$. -/
theorem rotUnit_pow_eq_one_of_abs_eq {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) : rotUnit θ ^ p = 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [rotUnit_pow]
  rcases abs_cases θ with ⟨hθ_eq, _⟩ | ⟨hθ_neg, _⟩
  · have hpθ : (p : ℝ) * θ = (q : ℝ) * (2 * Real.pi) := by
      have : θ = 2 * Real.pi * (q : ℝ) / (p : ℝ) := hθ_eq ▸ hθ
      rw [this]
      field_simp [hp_ne]
    have hc : (p : ℂ) * (θ : ℂ) * Complex.I = ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hpθ_c := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hpθ
      push_cast at hpθ_c ⊢
      simpa [mul_assoc] using hpθ_c
    rw [hc]
    exact Complex.exp_int_mul_two_pi_mul_I q
  · have hpθ : (p : ℝ) * θ = -((q : ℝ) * (2 * Real.pi)) := by
      have : θ = -(2 * Real.pi * (q : ℝ) / (p : ℝ)) := by linarith
      rw [this]
      field_simp [hp_ne]
    have hc : (p : ℂ) * (θ : ℂ) * Complex.I = ((-(q : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hpθ_c := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hpθ
      push_cast at hpθ_c ⊢
      linear_combination hpθ_c
    rw [hc]
    simpa using Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, the revolving alphabet $\Delta_\theta$ equals the
explicit finite set $\{0, 1, e^{i\theta}, \dots, e^{(p-1)i\theta}\}$. -/
theorem revolvingAlphabet_eq_insert_image_Iio {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    revolvingAlphabet θ =
      insert 0 ((fun k : ℕ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) '' Set.Iio p) := by
  have hpow1 : rotUnit θ ^ p = 1 := rotUnit_pow_eq_one_of_abs_eq hp hθ
  have hp_int_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  ext z
  simp only [mem_revolvingAlphabet_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    have hmod_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hp_int_pos.ne'
    have hmod_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hp_int_pos
    let r : ℕ := (k % (p : ℤ)).toNat
    have hr_cast : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hr_lt : r < p := by
      exact_mod_cast hr_cast.trans_lt hmod_lt
    refine ⟨r, hr_lt, ?_⟩
    rw [← rotUnit_pow]
    conv_rhs => rw [← Int.mul_ediv_add_emod k (p : ℤ), zpow_add₀ (rotUnit_ne_zero θ), zpow_mul,
      zpow_natCast, hpow1, one_zpow, one_mul, ← hr_cast, zpow_natCast]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, by rw [zpow_natCast, rotUnit_pow]⟩

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, the revolving alphabet $\Delta_\theta$ is finite. -/
theorem finite_revolvingAlphabet {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) : (revolvingAlphabet θ).Finite := by
  rw [revolvingAlphabet_eq_insert_image_Iio hp hθ]
  exact ((Set.finite_Iio p).image _).insert 0

/-- For a nonzero angle $|\theta| = 2\pi q / p \le \pi$ with $p > 0$ and $q > 0$, the rotation
factor $e^{i\theta}$ is not equal to $1$. -/
theorem rotUnit_ne_one_of_abs_eq {θ : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) (hθ_le : |θ| ≤ Real.pi) :
    rotUnit θ ≠ 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hθ_pos : 0 < |θ| := by
    rw [hθ]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  intro h1
  rw [rotUnit_def, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hnI : ((θ : ℂ) - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hn
  have hre : θ = (n : ℝ) * (2 * Real.pi) := by
    rcases mul_eq_zero.mp hnI with hsub | hI
    · have hsub' : ((θ - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
        push_cast
        exact hsub
      linarith [Complex.ofReal_eq_zero.mp hsub']
    · exact absurd hI Complex.I_ne_zero
  have hn_ne : n ≠ 0 := by
    rintro rfl
    simp [hre] at hθ_pos
  have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
    exact_mod_cast this
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have habs_ge : 2 * Real.pi ≤ |θ| := by
    rw [hre, abs_mul, abs_of_pos h2pi_pos]
    nlinarith
  linarith

/-! ### Sequence shift, prepending, consecutive nonzero pairs, and first-nonzero normalization -/

/-- Shifts a complex sequence left by one index: `seqTail δ n = δ (n + 1)`. -/
def seqTail (δ : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ δ (n + 1)

/-- Definitional unfolding of `seqTail`. -/
theorem seqTail_def (δ : ℕ → ℂ) : seqTail δ = fun n ↦ δ (n + 1) :=
  rfl

/-- Evaluating `seqTail δ` at `n` returns `δ (n + 1)`. -/
@[simp, grind =]
theorem seqTail_apply (δ : ℕ → ℂ) (n : ℕ) : seqTail δ n = δ (n + 1) :=
  rfl

/-- Prepends a head element `c` to a complex sequence `δ` at index `0`. -/
def seqCons (c : ℂ) (δ : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ Nat.casesOn n c δ

/-- Definitional unfolding of `seqCons`. -/
theorem seqCons_def (c : ℂ) (δ : ℕ → ℂ) : seqCons c δ = fun n ↦ Nat.casesOn n c δ :=
  rfl

/-- Evaluating `seqCons c δ` at `0` returns `c`. -/
@[simp, grind =]
theorem seqCons_zero (c : ℂ) (δ : ℕ → ℂ) : seqCons c δ 0 = c :=
  rfl

/-- Evaluating `seqCons c δ` at `n + 1` returns `δ n`. -/
@[simp, grind =]
theorem seqCons_succ (c : ℂ) (δ : ℕ → ℂ) (n : ℕ) : seqCons c δ (n + 1) = δ n :=
  rfl

/-- Taking the tail of `seqCons c δ` recovers `δ`. -/
@[simp]
theorem seqTail_seqCons (c : ℂ) (δ : ℕ → ℂ) : seqTail (seqCons c δ) = δ := by
  ext n
  rfl

/-- Reconstructing any sequence from its head `δ 0` and tail `seqTail δ`. -/
theorem seqCons_seqTail (δ : ℕ → ℂ) : seqCons (δ 0) (seqTail δ) = δ := by
  ext (_ | n) <;> rfl

/-- If `δ 0 = 0`, prepending `0` to `seqTail δ` recovers `δ`. -/
theorem seqCons_zero_seqTail {δ : ℕ → ℂ} (h0 : δ 0 = 0) : seqCons 0 (seqTail δ) = δ := by
  rw [← h0]
  exact seqCons_seqTail δ

/-- Two indices `n < m` form consecutive nonzero positions of `δ` if `δ n ≠ 0`, `δ m ≠ 0`, and
every intermediate entry `δ k` (`n < k < m`) vanishes. -/
def IsAdjacentNonzero (δ : ℕ → ℂ) (n m : ℕ) : Prop :=
  n < m ∧ δ n ≠ 0 ∧ δ m ≠ 0 ∧ ∀ k, n < k → k < m → δ k = 0

/-- Definitional unfolding of `IsAdjacentNonzero`. -/
theorem isAdjacentNonzero_def (δ : ℕ → ℂ) (n m : ℕ) :
    IsAdjacentNonzero δ n m = (n < m ∧ δ n ≠ 0 ∧ δ m ≠ 0 ∧ ∀ k, n < k → k < m → δ k = 0) :=
  rfl

/-- Logical characterization of `IsAdjacentNonzero δ n m`. -/
@[simp, grind =]
theorem isAdjacentNonzero_iff {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero δ n m ↔ n < m ∧ δ n ≠ 0 ∧ δ m ≠ 0 ∧ ∀ k, n < k → k < m → δ k = 0 :=
  Iff.rfl

/-- The successor of a nonzero position in `IsAdjacentNonzero` is uniquely determined. -/
theorem IsAdjacentNonzero.eq_of_left {δ : ℕ → ℂ} {n m₁ m₂ : ℕ}
    (h₁ : IsAdjacentNonzero δ n m₁) (h₂ : IsAdjacentNonzero δ n m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (h₂.2.2.2 m₁ h₁.1 hlt) h₁.2.2.1
  · rfl
  · exact absurd (h₁.2.2.2 m₂ h₂.1 hgt) h₂.2.2.1

/-- The predecessor of a nonzero position in `IsAdjacentNonzero` is uniquely determined. -/
theorem IsAdjacentNonzero.eq_of_right {δ : ℕ → ℂ} {n₁ n₂ m : ℕ}
    (h₁ : IsAdjacentNonzero δ n₁ m) (h₂ : IsAdjacentNonzero δ n₂ m) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd (h₁.2.2.2 n₂ hlt h₂.1) h₂.2.1
  · rfl
  · exact absurd (h₂.2.2.2 n₁ hgt h₁.1) h₁.2.1

/-- Consecutive nonzero indices in `seqTail δ` correspond to shifted indices `(n + 1, m + 1)` in
`δ`. -/
theorem isAdjacentNonzero_seqTail_iff {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (seqTail δ) n m ↔ IsAdjacentNonzero δ (n + 1) (m + 1) := by
  simp only [isAdjacentNonzero_iff, seqTail_apply, Nat.add_lt_add_iff_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hk k hnk hkm
    cases k with
    | zero => omega
    | succ k' => exact hk k' (by omega) (by omega)
  · intro hk k hnk hkm
    exact hk (k + 1) (by omega) (by omega)

/-- For any head `c`, consecutive nonzero pairs `(n + 1, m + 1)` in `seqCons c δ` match `(n, m)` in
`δ`. -/
theorem isAdjacentNonzero_seqCons_succ_succ_iff (c : ℂ) {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (seqCons c δ) (n + 1) (m + 1) ↔ IsAdjacentNonzero δ n m := by
  rw [← isAdjacentNonzero_seqTail_iff, seqTail_seqCons]

/-- Consecutive nonzero pairs in `seqCons 0 δ` occur purely at positive shifted indices. -/
theorem isAdjacentNonzero_seqCons_zero_iff {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (seqCons 0 δ) n m ↔
      ∃ n' m', n = n' + 1 ∧ m = m' + 1 ∧ IsAdjacentNonzero δ n' m' := by
  constructor
  · intro h
    cases n with
    | zero => exact absurd rfl h.2.1
    | succ n' =>
      cases m with
      | zero => exact absurd h.1 (Nat.not_lt_zero _)
      | succ m' =>
        exact ⟨n', m', rfl, rfl, (isAdjacentNonzero_seqCons_succ_succ_iff 0).mp h⟩
  · rintro ⟨n', m', rfl, rfl, h⟩
    exact (isAdjacentNonzero_seqCons_succ_succ_iff 0).mpr h

/-- For `c ≠ 0`, `(0, m + 1)` is a consecutive nonzero pair of `seqCons c δ` if and only if `m` is
the first nonzero index of `δ`. -/
theorem isAdjacentNonzero_seqCons_zero_succ_iff {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℂ} {m : ℕ} :
    IsAdjacentNonzero (seqCons c δ) 0 (m + 1) ↔ δ m ≠ 0 ∧ ∀ k < m, δ k = 0 := by
  constructor
  · rintro ⟨_, _, hm, hk⟩
    exact ⟨hm, fun k hkm ↦ hk (k + 1) (Nat.zero_lt_succ k) (Nat.succ_lt_succ hkm)⟩
  · rintro ⟨hm, hk⟩
    refine ⟨Nat.zero_lt_succ m, hc, hm, fun k hk0 hkm ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k' => exact hk k' (Nat.lt_of_succ_lt_succ hkm)

/-- Full characterization of consecutive nonzero pairs in `seqCons c δ` when `c ≠ 0`. -/
theorem isAdjacentNonzero_seqCons_of_ne_zero_iff {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (seqCons c δ) n m ↔
      (n = 0 ∧ ∃ m', m = m' + 1 ∧ δ m' ≠ 0 ∧ ∀ k < m', δ k = 0) ∨
        ∃ n' m', n = n' + 1 ∧ m = m' + 1 ∧ IsAdjacentNonzero δ n' m' := by
  constructor
  · intro h
    cases n with
    | zero =>
      cases m with
      | zero => exact absurd h.1 (lt_irrefl 0)
      | succ m' =>
        exact Or.inl ⟨rfl, m', rfl, (isAdjacentNonzero_seqCons_zero_succ_iff hc).mp h⟩
    | succ n' =>
      cases m with
      | zero => exact absurd h.1 (Nat.not_lt_zero _)
      | succ m' =>
        exact Or.inr ⟨n', m', rfl, rfl, (isAdjacentNonzero_seqCons_succ_succ_iff c).mp h⟩
  · rintro (⟨rfl, m', rfl, hm⟩ | ⟨n', m', rfl, rfl, h⟩)
    · exact (isAdjacentNonzero_seqCons_zero_succ_iff hc).mpr hm
    · exact (isAdjacentNonzero_seqCons_succ_succ_iff c).mpr h

/-- Scaling a sequence by a nonzero complex constant preserves `IsAdjacentNonzero`. -/
theorem isAdjacentNonzero_const_mul_iff {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (fun i ↦ c * δ i) n m ↔ IsAdjacentNonzero δ n m := by
  simp [isAdjacentNonzero_iff, hc]

/-- Pointwise complex conjugation preserves `IsAdjacentNonzero`. -/
theorem isAdjacentNonzero_conj_iff {δ : ℕ → ℂ} {n m : ℕ} :
    IsAdjacentNonzero (fun i ↦ starRingEnd ℂ (δ i)) n m ↔ IsAdjacentNonzero δ n m := by
  simp [isAdjacentNonzero_iff]

/-- If `δ` has a nonzero entry at or before `k` and `δ (k + 1) ≠ 0`, then
`j₀ = Nat.findGreatest (fun j ↦ δ j ≠ 0) k` and `k + 1` form consecutive nonzero positions. -/
theorem isAdjacentNonzero_findGreatest_succ {δ : ℕ → ℂ} {k : ℕ}
    (hex : ∃ j ≤ k, δ j ≠ 0) (hk1 : δ (k + 1) ≠ 0) :
    IsAdjacentNonzero δ (Nat.findGreatest (fun j ↦ δ j ≠ 0) k) (k + 1) := by
  rcases hex with ⟨j, hjk, hj0⟩
  refine ⟨Nat.lt_succ_of_le (Nat.findGreatest_le k),
    Nat.findGreatest_spec (P := fun i ↦ δ i ≠ 0) hjk hj0, hk1, fun i hi₁ hi₂ ↦ ?_⟩
  by_contra hi0
  exact Nat.findGreatest_is_greatest (P := fun r ↦ δ r ≠ 0) hi₁ (Nat.lt_succ_iff.mp hi₂) hi0

/-- Whenever `IsAdjacentNonzero δ n (k + 1)` holds, `n` equals the greatest nonzero index of `δ`
less than or equal to `k`. -/
theorem eq_findGreatest_of_isAdjacentNonzero {δ : ℕ → ℂ} {n k : ℕ}
    (h : IsAdjacentNonzero δ n (k + 1)) :
    Nat.findGreatest (fun j ↦ δ j ≠ 0) k = n := by
  have hnk : n ≤ k := Nat.lt_succ_iff.mp h.1
  have hle : n ≤ Nat.findGreatest (fun j ↦ δ j ≠ 0) k :=
    Nat.le_findGreatest (P := fun j ↦ δ j ≠ 0) hnk h.2.1
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · have hspec : δ (Nat.findGreatest (fun j ↦ δ j ≠ 0) k) ≠ 0 :=
      Nat.findGreatest_spec (P := fun j ↦ δ j ≠ 0) hnk h.2.1
    have hlt_succ : Nat.findGreatest (fun j ↦ δ j ≠ 0) k < k + 1 :=
      Nat.lt_succ_of_le (Nat.findGreatest_le k)
    exact absurd (h.2.2.2 _ hlt hlt_succ) hspec

/-- A binary transition rule `R` holds across all consecutive nonzero pairs `(n, m)` of `δ` if and
only if at every step `k + 1` following at least one nonzero entry of `δ` on `{0, ..., k}`, either
`δ (k + 1) = 0` or `R j₀ (δ j₀) (δ (k + 1))` holds for
`j₀ = max {j ≤ k : δ j ≠ 0}`. -/
theorem forall_isAdjacentNonzero_iff_findGreatest {δ : ℕ → ℂ} {R : ℕ → ℂ → ℂ → Prop} :
    (∀ n m, IsAdjacentNonzero δ n m → R n (δ n) (δ m)) ↔
      ∀ k : ℕ, (∃ j ≤ k, δ j ≠ 0) →
        let j₀ := Nat.findGreatest (fun j ↦ δ j ≠ 0) k
        δ (k + 1) = 0 ∨ R j₀ (δ j₀) (δ (k + 1)) := by
  constructor
  · intro hR k hex
    by_cases hk1 : δ (k + 1) = 0
    · exact Or.inl hk1
    · exact Or.inr (hR _ (k + 1) (isAdjacentNonzero_findGreatest_succ hex hk1))
  · intro hstep n m hadj
    cases m with
    | zero => exact absurd hadj.1 (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n ≤ k := Nat.lt_succ_iff.mp hadj.1
      have hj₀ : Nat.findGreatest (fun j ↦ δ j ≠ 0) k = n :=
        eq_findGreatest_of_isAdjacentNonzero hadj
      rcases hstep k ⟨n, hnk, hadj.2.1⟩ with hk0 | hRk
      · exact absurd hk0 hadj.2.2.1
      · rwa [hj₀] at hRk

/-- First-nonzero normalization predicate: if `δ` has a first nonzero entry, its value is `1`
(satisfied vacuously by the identically zero sequence). -/
def IsFirstNonzeroOne (δ : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (∀ k < n, δ k = 0) → δ n ≠ 0 → δ n = 1

/-- Definitional unfolding of `IsFirstNonzeroOne`. -/
theorem isFirstNonzeroOne_def (δ : ℕ → ℂ) :
    IsFirstNonzeroOne δ = (∀ n : ℕ, (∀ k < n, δ k = 0) → δ n ≠ 0 → δ n = 1) :=
  rfl

/-- Logical characterization of `IsFirstNonzeroOne δ`. -/
@[simp, grind =]
theorem isFirstNonzeroOne_iff {δ : ℕ → ℂ} :
    IsFirstNonzeroOne δ ↔ ∀ n : ℕ, (∀ k < n, δ k = 0) → δ n ≠ 0 → δ n = 1 :=
  Iff.rfl

/-- The identically zero sequence vacuously satisfies `IsFirstNonzeroOne`. -/
theorem isFirstNonzeroOne_zero : IsFirstNonzeroOne 0 := by
  intro n _ hn
  exact absurd rfl hn

/-- When `δ` has at least one nonzero entry, `IsFirstNonzeroOne δ` holds if and only if
`δ (Nat.find h) = 1`. -/
theorem isFirstNonzeroOne_iff_find {δ : ℕ → ℂ} (h : ∃ n, δ n ≠ 0) :
    IsFirstNonzeroOne δ ↔ δ (Nat.find h) = 1 := by
  constructor
  · intro h1
    exact h1 (Nat.find h) (fun k hk ↦ not_not.mp (Nat.find_min h hk)) (Nat.find_spec h)
  · intro hfind n hk hn
    have hle : Nat.find h ≤ n := Nat.find_min' h hn
    rcases hle.eq_or_lt with heq | hlt
    · rwa [← heq]
    · exact absurd (hk (Nat.find h) hlt) (Nat.find_spec h)

/-- Under `IsFirstNonzeroOne δ`, the initial entry `δ 0` is either `0` or `1`. -/
theorem apply_zero_eq_zero_or_one_of_isFirstNonzeroOne {δ : ℕ → ℂ} (h : IsFirstNonzeroOne δ) :
    δ 0 = 0 ∨ δ 0 = 1 := by
  by_cases h0 : δ 0 = 0
  · exact Or.inl h0
  · exact Or.inr (h 0 (by simp) h0)

/-- If `IsFirstNonzeroOne δ` and `δ 0 = 0`, then `seqTail δ` also satisfies `IsFirstNonzeroOne`. -/
theorem isFirstNonzeroOne_seqTail_of_zero {δ : ℕ → ℂ} (h : IsFirstNonzeroOne δ) (h0 : δ 0 = 0) :
    IsFirstNonzeroOne (seqTail δ) := by
  intro n hk hn
  refine h (n + 1) (fun j hj ↦ ?_) hn
  cases j with
  | zero => exact h0
  | succ k => exact hk k (Nat.lt_of_succ_lt_succ hj)

/-- Prepending `0` preserves `IsFirstNonzeroOne` in both directions. -/
theorem isFirstNonzeroOne_seqCons_zero_iff {δ : ℕ → ℂ} :
    IsFirstNonzeroOne (seqCons 0 δ) ↔ IsFirstNonzeroOne δ := by
  constructor
  · intro h
    simpa using isFirstNonzeroOne_seqTail_of_zero h rfl
  · intro h n hk hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      exact h m (fun k hkm ↦ hk (k + 1) (Nat.succ_lt_succ hkm)) hn

/-- Any sequence starting with `1` satisfies `IsFirstNonzeroOne`. -/
theorem isFirstNonzeroOne_seqCons_one (δ : ℕ → ℂ) : IsFirstNonzeroOne (seqCons 1 δ) := by
  intro n hk _
  cases n with
  | zero => rfl
  | succ m => exact absurd (hk 0 (Nat.zero_lt_succ m)) one_ne_zero

/-- Strict first-nonzero normalization predicate requiring `δ` to possess at least one nonzero
entry and its first nonzero entry to equal `1`. -/
def HasFirstNonzeroOne (δ : ℕ → ℂ) : Prop :=
  (∃ n : ℕ, δ n ≠ 0) ∧ IsFirstNonzeroOne δ

/-- Definitional unfolding of `HasFirstNonzeroOne`. -/
theorem hasFirstNonzeroOne_def (δ : ℕ → ℂ) :
    HasFirstNonzeroOne δ = ((∃ n : ℕ, δ n ≠ 0) ∧ IsFirstNonzeroOne δ) :=
  rfl

/-- Logical characterization of `HasFirstNonzeroOne δ`. -/
@[simp, grind =]
theorem hasFirstNonzeroOne_iff {δ : ℕ → ℂ} :
    HasFirstNonzeroOne δ ↔ (∃ n : ℕ, δ n ≠ 0) ∧ IsFirstNonzeroOne δ :=
  Iff.rfl

/-- Characterization of `HasFirstNonzeroOne δ` via `Nat.find`. -/
theorem hasFirstNonzeroOne_iff_find {δ : ℕ → ℂ} :
    HasFirstNonzeroOne δ ↔ ∃ h : ∃ n : ℕ, δ n ≠ 0, δ (Nat.find h) = 1 :=
  ⟨fun ⟨h, h1⟩ ↦ ⟨h, (isFirstNonzeroOne_iff_find h).mp h1⟩,
    fun ⟨h, hfind⟩ ↦ ⟨h, (isFirstNonzeroOne_iff_find h).mpr hfind⟩⟩

/-! ### Compactness and summability toolkit for bounded revolving series -/

/-- Norm-summability of `δ n * w n` when `‖δ n‖ ≤ 1` for all `n` and `‖w n‖` is summable. -/
theorem summable_norm_mul_of_norm_le_one {δ w : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1)
    (hw : Summable fun n ↦ ‖w n‖) :
    Summable fun n ↦ ‖δ n * w n‖ :=
  Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (δ n * w n))
    (fun n ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg (w n)) (hδ n))
    hw

/-- Summability of `δ n * w n` in `ℂ` when `‖δ n‖ ≤ 1` for all `n` and `‖w n‖` is summable. -/
theorem summable_mul_of_norm_le_one {δ w : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1)
    (hw : Summable fun n ↦ ‖w n‖) :
    Summable fun n ↦ δ n * w n :=
  (summable_norm_mul_of_norm_le_one hδ hw).of_norm

/-- Splitting off the `n = 0` term of `∑' n, seqCons c δ n * w n`. -/
theorem tsum_seqCons_mul {c : ℂ} {δ w : ℕ → ℂ}
    (h : Summable fun n ↦ seqCons c δ n * w n) :
    (∑' n, seqCons c δ n * w n) = c * w 0 + ∑' n, δ n * w (n + 1) := by
  simpa using h.tsum_eq_zero_add

/-- Summability of `seqCons c δ n * w n` when `‖δ n‖ ≤ 1` and `‖w n‖` is summable. -/
theorem summable_seqCons_mul_of_norm_le_one (c : ℂ) {δ w : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1)
    (hw : Summable fun n ↦ ‖w n‖) :
    Summable fun n ↦ seqCons c δ n * w n := by
  rw [← summable_nat_add_iff 1]
  exact summable_mul_of_norm_le_one hδ ((summable_nat_add_iff 1).mpr hw)

/-- Splitting off the `n = 0` term of `∑' n, seqCons c δ n * w n` under `‖δ n‖ ≤ 1` and summable
weights `‖w n‖`. -/
theorem tsum_seqCons_mul_of_norm_le_one (c : ℂ) {δ w : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1)
    (hw : Summable fun n ↦ ‖w n‖) :
    (∑' n, seqCons c δ n * w n) = c * w 0 + ∑' n, δ n * w (n + 1) :=
  tsum_seqCons_mul (summable_seqCons_mul_of_norm_le_one c hδ hw)

/-- If `S ⊆ A^ℕ` is closed in the product topology over a finite complex alphabet `A` and
`∑ ‖w n‖ < ∞`, then the power-series image `{∑' n, δ n * w n : δ ∈ S}` is compact in `ℂ`. -/
theorem isCompact_image_tsum_of_finite_alphabet {A : Set ℂ} (hA : A.Finite)
    {S : Set (ℕ → ℂ)} (hSA : ∀ δ ∈ S, ∀ n, δ n ∈ A)
    (hclosed : IsClosed {x : ℕ → A | (fun n ↦ (x n : ℂ)) ∈ S})
    {w : ℕ → ℂ} (hw : Summable fun n ↦ ‖w n‖) :
    IsCompact ((fun δ : ℕ → ℂ ↦ ∑' n : ℕ, δ n * w n) '' S) := by
  have hA_fin : Finite A := hA.to_subtype
  have hA_comp : CompactSpace A := ⟨(Set.toFinite (Set.univ : Set A)).isCompact⟩
  obtain ⟨M₀, hM₀⟩ := (hA.image norm).bddAbove
  let M : ℝ := max M₀ 0
  have hM : ∀ a : A, ‖(a : ℂ)‖ ≤ M := fun a ↦
    (hM₀ (Set.mem_image_of_mem norm a.2)).trans (le_max_left M₀ 0)
  let evalSeries : (ℕ → A) → ℂ := fun x ↦ ∑' n : ℕ, (x n : ℂ) * w n
  have heval_cont : Continuous evalSeries :=
    continuous_tsum
      (fun n ↦ (continuous_subtype_val.comp (continuous_apply n)).mul continuous_const)
      (hw.mul_left M)
      (fun n x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM (x n)) (norm_nonneg (w n)))
  have himg_eq :
      ((fun δ : ℕ → ℂ ↦ ∑' n : ℕ, δ n * w n) '' S) =
        evalSeries '' {x : ℕ → A | (fun n ↦ (x n : ℂ)) ∈ S} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, evalSeries]
    constructor
    · rintro ⟨δ, hδS, rfl⟩
      exact ⟨fun n ↦ ⟨δ n, hSA δ hδS n⟩, hδS, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨fun n ↦ (x n : ℂ), hxS, rfl⟩
  rw [himg_eq]
  exact hclosed.isCompact.image heval_cont

/-- Over a finite complex alphabet `A`, the set of sequences in `ℕ → A` satisfying
`IsFirstNonzeroOne` is closed in the product topology. -/
theorem isClosed_isFirstNonzeroOne_subtype {A : Set ℂ} (hA : A.Finite) :
    IsClosed {x : ℕ → A | IsFirstNonzeroOne (fun i ↦ (x i : ℂ))} := by
  have hA_fin : Finite A := hA.to_subtype
  have hA_disc : DiscreteTopology A := Finite.instDiscreteTopology
  let res (n : ℕ) : (ℕ → A) → (Fin (n + 1) → A) := fun x i ↦ x (i : ℕ)
  have hres_cont (n : ℕ) : Continuous (res n) :=
    continuous_pi fun i ↦ continuous_apply (i : ℕ)
  have heq :
      {x : ℕ → A | IsFirstNonzeroOne (fun i ↦ (x i : ℂ))} =
        ⋂ n : ℕ,
          res n ⁻¹'
            {y : Fin (n + 1) → A |
              (∀ k : Fin (n + 1), (k : ℕ) < n → (y k : ℂ) = 0) →
                (y ⟨n, Nat.lt_succ_self n⟩ : ℂ) ≠ 0 →
                  (y ⟨n, Nat.lt_succ_self n⟩ : ℂ) = 1} := by
    ext x
    simp only [isFirstNonzeroOne_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, res]
    refine forall_congr' fun n ↦ ⟨fun hn hk ↦ hn fun k hkn ↦ hk ⟨k, Nat.lt_succ_of_lt hkn⟩ hkn,
      fun hn hk ↦ hn fun k hkn ↦ hk k hkn⟩
  rw [heq]
  exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage (hres_cont n)

/-- Over a finite complex alphabet `A`, for any transition predicate `R : ℕ → ℂ → ℂ → Prop`, the
set of sequences in `ℕ → A` satisfying `R n (x n) (x m)` across all consecutive nonzero pairs
`(n, m)` is closed in the product topology. -/
theorem isClosed_adjacentRule_subtype {A : Set ℂ} (hA : A.Finite) (R : ℕ → ℂ → ℂ → Prop) :
    IsClosed {x : ℕ → A |
      ∀ n m, IsAdjacentNonzero (fun i ↦ (x i : ℂ)) n m → R n (x n : ℂ) (x m : ℂ)} := by
  have hA_fin : Finite A := hA.to_subtype
  have hA_disc : DiscreteTopology A := Finite.instDiscreteTopology
  let res (m : ℕ) : (ℕ → A) → (Fin (m + 1) → A) := fun x i ↦ x (i : ℕ)
  have hres_cont (m : ℕ) : Continuous (res m) :=
    continuous_pi fun i ↦ continuous_apply (i : ℕ)
  have heq :
      {x : ℕ → A |
        ∀ n m, IsAdjacentNonzero (fun i ↦ (x i : ℂ)) n m → R n (x n : ℂ) (x m : ℂ)} =
        ⋂ n : ℕ, ⋂ m : ℕ,
          if hnm : n < m then
            res m ⁻¹'
              {y : Fin (m + 1) → A |
                ((y ⟨n, Nat.lt_succ_of_lt hnm⟩ : ℂ) ≠ 0 ∧
                  (y ⟨m, Nat.lt_succ_self m⟩ : ℂ) ≠ 0 ∧
                  ∀ k : Fin (m + 1), n < (k : ℕ) → (k : ℕ) < m → (y k : ℂ) = 0) →
                  R n (y ⟨n, Nat.lt_succ_of_lt hnm⟩ : ℂ) (y ⟨m, Nat.lt_succ_self m⟩ : ℂ)}
          else Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isAdjacentNonzero_iff]
    refine forall_congr' fun n ↦ forall_congr' fun m ↦ ?_
    split_ifs with hnm
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, res]
      refine ⟨fun h ⟨hxn, hxm, hmid⟩ ↦
        h ⟨hnm, hxn, hxm, fun k hnk hkm ↦ hmid ⟨k, Nat.lt_succ_of_lt hkm⟩ hnk hkm⟩,
        fun h ⟨_, hxn, hxm, hmid⟩ ↦
          h ⟨hxn, hxm, fun k hnk hkm ↦ hmid k hnk hkm⟩⟩
    · simp [hnm]
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun m ↦ ?_
  split_ifs with hnm
  · exact (isClosed_discrete _).preimage (hres_cont m)
  · exact isClosed_univ

/-! ### Generalized Revolving Condition (`GRC`) and the sequence space $W_\theta$ -/

/-- A sequence `δ : ℕ → ℂ` satisfies the Generalized Revolving Condition (`GRC`) with angle `θ` if
all entries lie in `revolvingAlphabet θ` and every pair of consecutive nonzero entries advances by
the rotation factor `rotUnit θ`. -/
def SatisfiesGRC (θ : ℝ) (δ : ℕ → ℂ) : Prop :=
  (∀ n, δ n ∈ revolvingAlphabet θ) ∧ ∀ n m, IsAdjacentNonzero δ n m → δ m = rotUnit θ * δ n

/-- Definitional unfolding of `SatisfiesGRC`. -/
theorem satisfiesGRC_def (θ : ℝ) (δ : ℕ → ℂ) :
    SatisfiesGRC θ δ =
      ((∀ n, δ n ∈ revolvingAlphabet θ) ∧ ∀ n m, IsAdjacentNonzero δ n m → δ m = rotUnit θ * δ n) :=
  rfl

/-- Logical characterization of `SatisfiesGRC θ δ`. -/
@[simp, grind =]
theorem satisfiesGRC_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesGRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧ ∀ n m, IsAdjacentNonzero δ n m → δ m = rotUnit θ * δ n :=
  Iff.rfl

/-- The set $W_\theta$ of all sequences in $\mathbb{N} \to \mathbb{C}$ satisfying the Generalized
Revolving Condition with parameter $\theta$. -/
def genRevolvingSet (θ : ℝ) : Set (ℕ → ℂ) :=
  {δ | SatisfiesGRC θ δ}

/-- Definitional unfolding of `genRevolvingSet`. -/
theorem genRevolvingSet_def (θ : ℝ) : genRevolvingSet θ = {δ | SatisfiesGRC θ δ} :=
  rfl

/-- Membership characterization for `genRevolvingSet θ`. -/
@[simp, grind =]
theorem mem_genRevolvingSet_iff {θ : ℝ} {δ : ℕ → ℂ} :
    δ ∈ genRevolvingSet θ ↔ SatisfiesGRC θ δ :=
  Iff.rfl

/-- Every entry of a sequence satisfying `SatisfiesGRC θ` has norm at most `1`. -/
theorem norm_le_one_of_satisfiesGRC {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesGRC θ δ) (n : ℕ) :
    ‖δ n‖ ≤ 1 :=
  norm_le_one_of_mem_revolvingAlphabet (h.1 n)

/-- The identically zero sequence satisfies `SatisfiesGRC θ`. -/
theorem satisfiesGRC_zero (θ : ℝ) : SatisfiesGRC θ 0 :=
  ⟨fun _ ↦ zero_mem_revolvingAlphabet θ, fun _ _ h ↦ absurd rfl h.2.1⟩

/-- Step-by-step characterization of `SatisfiesGRC θ δ` via `Nat.findGreatest`. -/
theorem satisfiesGRC_iff_findGreatest {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesGRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ k : ℕ, (∃ j ≤ k, δ j ≠ 0) →
          let j₀ := Nat.findGreatest (fun j ↦ δ j ≠ 0) k
          δ (k + 1) = 0 ∨ δ (k + 1) = rotUnit θ * δ j₀ := by
  rw [satisfiesGRC_iff]
  exact and_congr_right'
    (forall_isAdjacentNonzero_iff_findGreatest (R := fun _ x y ↦ y = rotUnit θ * x))

/-- `SatisfiesGRC θ` is closed under dropping the head entry via `seqTail`. -/
theorem satisfiesGRC_seqTail {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesGRC θ δ) :
    SatisfiesGRC θ (seqTail δ) :=
  ⟨fun n ↦ h.1 (n + 1), fun _ _ hadj ↦ h.2 _ _ (isAdjacentNonzero_seqTail_iff.mp hadj)⟩

/-- Prepending `0` preserves `SatisfiesGRC θ` in both directions. -/
theorem satisfiesGRC_seqCons_zero_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesGRC θ (seqCons 0 δ) ↔ SatisfiesGRC θ δ := by
  constructor
  · intro h
    simpa using satisfiesGRC_seqTail h
  · intro h
    refine ⟨?_, ?_⟩
    · rintro (_ | n)
      · exact zero_mem_revolvingAlphabet θ
      · exact h.1 n
    · intro n m hadj
      rcases isAdjacentNonzero_seqCons_zero_iff.mp hadj with ⟨n', m', rfl, rfl, hadj'⟩
      exact h.2 n' m' hadj'

/-- Scaling every entry of a `GRC` sequence by `(rotUnit θ) ^ k` preserves `SatisfiesGRC θ`. -/
theorem satisfiesGRC_rotUnit_zpow_mul {θ : ℝ} {δ : ℕ → ℂ} (k : ℤ) (h : SatisfiesGRC θ δ) :
    SatisfiesGRC θ (fun n ↦ rotUnit θ ^ k * δ n) := by
  have hne : rotUnit θ ^ k ≠ 0 := zpow_ne_zero k (rotUnit_ne_zero θ)
  refine ⟨fun n ↦ rotUnit_zpow_mul_mem_revolvingAlphabet k (h.1 n), fun n m hadj ↦ ?_⟩
  have hadj' : IsAdjacentNonzero δ n m := (isAdjacentNonzero_const_mul_iff hne).mp hadj
  dsimp only
  rw [h.2 n m hadj', mul_left_comm]

/-- Scaling every entry of a `GRC` sequence by `(rotUnit θ) ^ l` (`l : ℕ`) preserves
`SatisfiesGRC θ`. -/
theorem satisfiesGRC_rotUnit_pow_mul {θ : ℝ} {δ : ℕ → ℂ} (l : ℕ) (h : SatisfiesGRC θ δ) :
    SatisfiesGRC θ (fun n ↦ rotUnit θ ^ l * δ n) := by
  simpa using satisfiesGRC_rotUnit_zpow_mul (l : ℤ) h

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, the set of sequences in
`ℕ → revolvingAlphabet θ` satisfying `SatisfiesGRC θ` is closed in the product topology. -/
theorem isClosed_satisfiesGRC_subtype {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    IsClosed {x : ℕ → revolvingAlphabet θ | SatisfiesGRC θ (fun i ↦ (x i : ℂ))} := by
  have heq :
      {x : ℕ → revolvingAlphabet θ | SatisfiesGRC θ (fun i ↦ (x i : ℂ))} =
        {x : ℕ → revolvingAlphabet θ |
          ∀ n m, IsAdjacentNonzero (fun i ↦ (x i : ℂ)) n m →
            (x m : ℂ) = rotUnit θ * (x n : ℂ)} := by
    ext x
    simp [satisfiesGRC_iff]
  rw [heq]
  exact isClosed_adjacentRule_subtype (finite_revolvingAlphabet hp hθ)
    (fun _ a b ↦ b = rotUnit θ * a)

/-- Prepending `1` to `rotUnit θ • δ` produces a normalized `GRC` sequence if and only if `δ` itself
is a normalized `GRC` sequence. -/
theorem satisfiesGRC_seqCons_one_rotUnit_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesGRC θ (seqCons 1 (fun n ↦ rotUnit θ * δ n)) ∧
        IsFirstNonzeroOne (seqCons 1 (fun n ↦ rotUnit θ * δ n)) ↔
      SatisfiesGRC θ δ ∧ IsFirstNonzeroOne δ := by
  have hrot : rotUnit θ ≠ 0 := rotUnit_ne_zero θ
  constructor
  · rintro ⟨hgrc, _⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n
      have hmem : rotUnit θ * δ n ∈ revolvingAlphabet θ := hgrc.1 (n + 1)
      simpa [← mul_assoc] using rotUnit_neg_mul_mem_revolvingAlphabet hmem
    · intro n m hadj
      have hadj_mul : IsAdjacentNonzero (fun i ↦ rotUnit θ * δ i) n m :=
        (isAdjacentNonzero_const_mul_iff hrot).mpr hadj
      have hadj_cons :
          IsAdjacentNonzero (seqCons 1 (fun i ↦ rotUnit θ * δ i)) (n + 1) (m + 1) :=
        (isAdjacentNonzero_seqCons_succ_succ_iff 1).mpr hadj_mul
      have heq : rotUnit θ * δ m = rotUnit θ * (rotUnit θ * δ n) := hgrc.2 (n + 1) (m + 1) hadj_cons
      exact mul_left_cancel₀ hrot heq
    · intro m hk hm
      have hadj0 : IsAdjacentNonzero (seqCons 1 (fun i ↦ rotUnit θ * δ i)) 0 (m + 1) :=
        (isAdjacentNonzero_seqCons_zero_succ_iff one_ne_zero).mpr
          ⟨mul_ne_zero hrot hm, fun k hkm ↦ by simp [hk k hkm]⟩
      have heq : rotUnit θ * δ m = rotUnit θ * 1 := hgrc.2 0 (m + 1) hadj0
      exact mul_left_cancel₀ hrot heq
  · rintro ⟨hgrc, hfirst⟩
    refine ⟨⟨?_, ?_⟩, isFirstNonzeroOne_seqCons_one _⟩
    · rintro (_ | n)
      · exact one_mem_revolvingAlphabet θ
      · exact rotUnit_mul_mem_revolvingAlphabet (hgrc.1 n)
    · intro n m hadj
      rcases (isAdjacentNonzero_seqCons_of_ne_zero_iff one_ne_zero).mp hadj with
        ⟨rfl, m', rfl, hm_ne, hk0⟩ | ⟨n', m', rfl, rfl, hadj_mul⟩
      · have hm' : δ m' ≠ 0 := right_ne_zero_of_mul hm_ne
        have hk0' : ∀ k < m', δ k = 0 := fun k hkm ↦
          (mul_eq_zero.mp (hk0 k hkm)).resolve_left hrot
        simp [hfirst m' hk0' hm']
      · have hadj' : IsAdjacentNonzero δ n' m' :=
          (isAdjacentNonzero_const_mul_iff hrot).mp hadj_mul
        simp [hgrc.2 n' m' hadj']

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, every sequence $\delta \in W_\theta$ factors as
$\delta_n = (e^{i\theta})^l \delta'_n$ for some $l < p$ and some $\delta' \in W_\theta$ satisfying
`IsFirstNonzeroOne δ'`. -/
theorem exists_rotUnit_pow_mul_isFirstNonzeroOne {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) {δ : ℕ → ℂ}
    (hδ : δ ∈ genRevolvingSet θ) :
    ∃ l < p, ∃ δ' ∈ genRevolvingSet θ, IsFirstNonzeroOne δ' ∧
      δ = fun n ↦ rotUnit θ ^ l * δ' n := by
  by_cases hex : ∃ n : ℕ, δ n ≠ 0
  · let n₀ : ℕ := Nat.find hex
    have hn₀_ne : δ n₀ ≠ 0 := Nat.find_spec hex
    have hn₀_min : ∀ k < n₀, δ k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
    have hmem : δ n₀ ∈ revolvingAlphabet θ := hδ.1 n₀
    rw [revolvingAlphabet_eq_insert_image_Iio hp hθ] at hmem
    rcases hmem with h0 | ⟨l, hl_lt, hl_eq⟩
    · exact absurd h0 hn₀_ne
    · dsimp only at hl_eq
      rw [← rotUnit_pow] at hl_eq
      let δ' : ℕ → ℂ := fun n ↦ rotUnit θ ^ (-(l : ℤ)) * δ n
      have hne_inv : rotUnit θ ^ (-(l : ℤ)) ≠ 0 := zpow_ne_zero _ (rotUnit_ne_zero θ)
      refine ⟨l, hl_lt, δ', satisfiesGRC_rotUnit_zpow_mul (-(l : ℤ)) hδ, ?_, ?_⟩
      · intro m hkm hm_ne
        have hm_δ : δ m ≠ 0 := right_ne_zero_of_mul hm_ne
        have hle : n₀ ≤ m := Nat.find_min' hex hm_δ
        rcases hle.eq_or_lt with rfl | hlt
        · dsimp only [δ']
          rw [← hl_eq, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ), neg_add_cancel, zpow_zero]
        · have : δ n₀ = 0 := (mul_eq_zero.mp (hkm n₀ hlt)).resolve_left hne_inv
          exact absurd this hn₀_ne
      · ext n
        dsimp only [δ']
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ), add_neg_cancel,
          zpow_zero, one_mul]
  · refine ⟨0, hp, 0, satisfiesGRC_zero θ, isFirstNonzeroOne_zero, ?_⟩
    push Not at hex
    ext n
    simp [hex n]

end Papers.arxiv_2106_10549
