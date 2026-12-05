module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SymmetricGroup
public import Papers.arxiv_2107_07833.CubeFKN

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closeness Predicates and Coset-Family Moment Identities on $S_n$

Section 1 $L_2$, $L_0$, and $L_\infty$ closeness predicates, coset sums, coset unions,
non-disjoint coset pairs, exact first/second-moment formulas, and $\varepsilon$-disjoint coset
families on `Equiv.Perm (Fin n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.IsCloseToLinear`, `Papers.arxiv_2107_07833.IsCloseToBooleanL2`,
  `Papers.arxiv_2107_07833.IsCloseToBooleanL0`,
  `Papers.arxiv_2107_07833.IsCloseToBooleanLinf`: Section 1 closeness predicates on
  `Equiv.Perm (Fin n)`.
- `Papers.arxiv_2107_07833.cosetSum`, `Papers.arxiv_2107_07833.cosetUnion`,
  `Papers.arxiv_2107_07833.nonDisjointCosetPairs`,
  `Papers.arxiv_2107_07833.IsEpsDisjointCosetFamily`,
  `Papers.arxiv_2107_07833.symExpect_cosetSum_mul_sub_one`,
  `Papers.arxiv_2107_07833.symExpect_cosetSum_sq`: coset sums, coset unions, non-disjoint coset
  pairs, second-moment identities, and $\varepsilon$-disjoint coset families.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 1: `IsCloseToLinear`, `IsCloseToBooleanL2`,
    `IsCloseToBooleanL0`, `IsCloseToBooleanLinf`, `cosetSum`, `cosetUnion`,
    `nonDisjointCosetPairs`, `IsEpsDisjointCosetFamily`.
  - Section 2.5 (`\label{sec:sum-of-cosets}`, lines 641–644): `symExpect_cosetSum_mul_sub_one`,
    `symExpect_cosetSum_sq`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Section 1 Closeness Predicates on `Equiv.Perm (Fin n)` -/

section ClosenessPredicates

/-- Predicate asserting that $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to \mathbb{R}$ is
$\varepsilon$-close to linear in $L_2$: $\mathbb{E}[(f - g)^2] \le \varepsilon$ for some linear
function $g$. -/
def IsCloseToLinear {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∃ g : Equiv.Perm (Fin n) → ℝ, IsPermLinear g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε

/-- Definitional unfolding of `IsCloseToLinear`. -/
theorem isCloseToLinear_def {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    IsCloseToLinear ε f =
      (∃ g : Equiv.Perm (Fin n) → ℝ,
        IsPermLinear g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε) := by rfl

@[simp, grind =] theorem isCloseToLinear_iff {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ} :
    IsCloseToLinear ε f ↔
      ∃ g : Equiv.Perm (Fin n) → ℝ,
        IsPermLinear g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε := by rfl

/-- Any $L_2$ linear-closeness tolerance $\varepsilon$ is nonnegative. -/
theorem IsCloseToLinear.nonneg {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToLinear ε f) : 0 ≤ ε := by
  obtain ⟨g, _, hg⟩ := isCloseToLinear_iff.mp h
  exact (symExpect_nonneg fun _ ↦ sq_nonneg _).trans hg

/-- Monotonicity of `IsCloseToLinear` in the error parameter $\varepsilon$. -/
theorem IsCloseToLinear.mono {n : ℕ} {ε ε' : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToLinear ε f) (hε : ε ≤ ε') : IsCloseToLinear ε' f := by
  obtain ⟨g, hg, herr⟩ := isCloseToLinear_iff.mp h
  exact isCloseToLinear_iff.mpr ⟨g, hg, herr.trans hε⟩

/-- Complement closure of `IsCloseToLinear` under $f \mapsto 1 - f$ for $n \ge 1$. -/
theorem IsCloseToLinear.one_sub {n : ℕ} [NeZero n] {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToLinear ε f) : IsCloseToLinear ε (fun π ↦ 1 - f π) := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨g, hg, herr⟩ := isCloseToLinear_iff.mp h
  refine isCloseToLinear_iff.mpr ⟨fun π ↦ 1 - g π, hg.one_sub, ?_⟩
  rwa [show (fun π : Equiv.Perm (Fin n) ↦ ((1 - f π) - (1 - g π)) ^ 2) =
    fun π ↦ (f π - g π) ^ 2 by ext π; ring]

/-- Mean-matching refinement: if $f$ is $\varepsilon$-close to linear on
$\mathrm{Perm}(\mathrm{Fin}\,n)$ ($n \ge 1$), then there exists a linear function $F$ with
$\mathbb{E}[F] = \mathbb{E}[f]$ and $\mathbb{E}[(f - F)^2] \le \varepsilon$. -/
theorem IsCloseToLinear.exists_mean_eq {n : ℕ} [NeZero n] {ε : ℝ}
    {f : Equiv.Perm (Fin n) → ℝ} (h : IsCloseToLinear ε f) :
    ∃ F : Equiv.Perm (Fin n) → ℝ,
      IsPermLinear F ∧ symExpect F = symExpect f ∧
        symExpect (fun π ↦ (f π - F π) ^ 2) ≤ ε := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨g, hg, herr⟩ := isCloseToLinear_iff.mp h
  let μ : ℝ := symExpect f - symExpect g
  let F : Equiv.Perm (Fin n) → ℝ := fun π ↦ g π + μ
  refine ⟨F, hg.add (isPermLinear_const μ), ?_, ?_⟩
  · rw [symExpect_add, symExpect_const]; dsimp [μ]; ring
  · have hpyth : symExpect (fun π ↦ (f π - F π) ^ 2) =
        symExpect (fun π ↦ (f π - g π) ^ 2) - μ ^ 2 := by
      rw [show (fun π ↦ (f π - F π) ^ 2) =
          fun π ↦ (f π - g π) ^ 2 - 2 * μ * (f π - g π) + μ ^ 2 by
          ext π; dsimp [F]; ring,
        symExpect_add, symExpect_sub, symExpect_smul, symExpect_sub, symExpect_const]
      dsimp [μ]; ring
    nlinarith [sq_nonneg μ]

/-- Predicate asserting that $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to \mathbb{R}$ is
$\varepsilon$-close to Boolean in $L_2$:
$\mathbb{E}[\mathrm{dist}(f(\pi), \{0, 1\})^2] \le \varepsilon$. -/
def IsCloseToBooleanL2 {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : Prop :=
  symExpect (fun π ↦ distZeroOne (f π) ^ 2) ≤ ε

/-- Definitional unfolding of `IsCloseToBooleanL2`. -/
theorem isCloseToBooleanL2_def {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    IsCloseToBooleanL2 ε f = (symExpect (fun π ↦ distZeroOne (f π) ^ 2) ≤ ε) := by rfl

@[simp, grind =] theorem isCloseToBooleanL2_iff {n : ℕ} {ε : ℝ}
    {f : Equiv.Perm (Fin n) → ℝ} :
    IsCloseToBooleanL2 ε f ↔ symExpect (fun π ↦ distZeroOne (f π) ^ 2) ≤ ε := by rfl

/-- Any $L_2$ Boolean-closeness tolerance $\varepsilon$ is nonnegative. -/
theorem IsCloseToBooleanL2.nonneg {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL2 ε f) : 0 ≤ ε :=
  (symExpect_nonneg fun _ ↦ sq_nonneg _).trans (isCloseToBooleanL2_iff.mp h)

/-- Monotonicity of `IsCloseToBooleanL2` in $\varepsilon$. -/
theorem IsCloseToBooleanL2.mono {n : ℕ} {ε ε' : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL2 ε f) (hε : ε ≤ ε') : IsCloseToBooleanL2 ε' f :=
  isCloseToBooleanL2_iff.mpr ((isCloseToBooleanL2_iff.mp h).trans hε)

/-- Complement closure of `IsCloseToBooleanL2` under $f \mapsto 1 - f$. -/
theorem IsCloseToBooleanL2.one_sub {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL2 ε f) : IsCloseToBooleanL2 ε (fun π ↦ 1 - f π) := by
  rw [isCloseToBooleanL2_iff] at h ⊢; simp_rw [distZeroOne_one_sub]; exact h

/-- Predicate asserting that $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to \mathbb{R}$ is
$\varepsilon$-close to Boolean in $L_0$: $\Pr[f(\pi) \notin \{0, 1\}] \le \varepsilon$. -/
def IsCloseToBooleanL0 {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : Prop :=
  symProb (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) ≤ ε

/-- Definitional unfolding of `IsCloseToBooleanL0`. -/
theorem isCloseToBooleanL0_def {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    IsCloseToBooleanL0 ε f = (symProb (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) ≤ ε) := by rfl

@[simp, grind =] theorem isCloseToBooleanL0_iff {n : ℕ} {ε : ℝ}
    {f : Equiv.Perm (Fin n) → ℝ} :
    IsCloseToBooleanL0 ε f ↔ symProb (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) ≤ ε := by rfl

/-- Any $L_0$ Boolean-closeness tolerance $\varepsilon$ is nonnegative. -/
theorem IsCloseToBooleanL0.nonneg {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL0 ε f) : 0 ≤ ε :=
  (symProb_nonneg _).trans (isCloseToBooleanL0_iff.mp h)

/-- Monotonicity of `IsCloseToBooleanL0` in $\varepsilon$. -/
theorem IsCloseToBooleanL0.mono {n : ℕ} {ε ε' : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL0 ε f) (hε : ε ≤ ε') : IsCloseToBooleanL0 ε' f :=
  isCloseToBooleanL0_iff.mpr ((isCloseToBooleanL0_iff.mp h).trans hε)

/-- Complement closure of `IsCloseToBooleanL0` under $f \mapsto 1 - f$. -/
theorem IsCloseToBooleanL0.one_sub {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanL0 ε f) : IsCloseToBooleanL0 ε (fun π ↦ 1 - f π) :=
  isCloseToBooleanL0_iff.mpr <|
    (symProb_mono fun _ ⟨h0, h1⟩ ↦ ⟨fun e ↦ h1 (by linarith), fun e ↦ h0 (by linarith)⟩).trans
      (isCloseToBooleanL0_iff.mp h)

/-- Predicate asserting that $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to \mathbb{R}$ is
$\varepsilon$-close to Boolean in $L_\infty$:
$\forall \pi, \mathrm{dist}(f(\pi), \{0, 1\}) \le \varepsilon$. -/
def IsCloseToBooleanLinf {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε

/-- Definitional unfolding of `IsCloseToBooleanLinf`. -/
theorem isCloseToBooleanLinf_def {n : ℕ} (ε : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    IsCloseToBooleanLinf ε f = (∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε) := by rfl

@[simp, grind =] theorem isCloseToBooleanLinf_iff {n : ℕ} {ε : ℝ}
    {f : Equiv.Perm (Fin n) → ℝ} :
    IsCloseToBooleanLinf ε f ↔ ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε := by rfl

/-- Any $L_\infty$ Boolean-closeness tolerance $\varepsilon$ is nonnegative. -/
theorem IsCloseToBooleanLinf.nonneg {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanLinf ε f) : 0 ≤ ε :=
  (distZeroOne_nonneg (f 1)).trans (isCloseToBooleanLinf_iff.mp h 1)

/-- Monotonicity of `IsCloseToBooleanLinf` in $\varepsilon$. -/
theorem IsCloseToBooleanLinf.mono {n : ℕ} {ε ε' : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanLinf ε f) (hε : ε ≤ ε') : IsCloseToBooleanLinf ε' f :=
  isCloseToBooleanLinf_iff.mpr fun π ↦ (isCloseToBooleanLinf_iff.mp h π).trans hε

/-- Complement closure of `IsCloseToBooleanLinf` under $f \mapsto 1 - f$. -/
theorem IsCloseToBooleanLinf.one_sub {n : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → ℝ}
    (h : IsCloseToBooleanLinf ε f) : IsCloseToBooleanLinf ε (fun π ↦ 1 - f π) :=
  isCloseToBooleanLinf_iff.mpr fun π ↦ by
    rw [distZeroOne_one_sub]; exact isCloseToBooleanLinf_iff.mp h π

end ClosenessPredicates

/-! ### Coset Sums, Coset Unions, Non-Disjoint Pairs, and $\varepsilon$-Disjoint Families -/

section CosetFamilies

/-- Sum of coset indicators $\sum_{(i, j) \in \mathcal{C}} x_{i, j}(\pi)$ on
`Equiv.Perm (Fin n)`. -/
def cosetSum {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ p ∈ 𝒞, permCoord p.1 p.2 π

/-- Definitional unfolding of `cosetSum`. -/
theorem cosetSum_def {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    cosetSum 𝒞 = fun π : Equiv.Perm (Fin n) ↦ ∑ p ∈ 𝒞, permCoord p.1 p.2 π := by rfl

@[simp, grind =] theorem cosetSum_apply {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) :
    cosetSum 𝒞 π = ∑ p ∈ 𝒞, permCoord p.1 p.2 π := by rfl

@[simp, grind =] theorem cosetSum_empty {n : ℕ} :
    cosetSum (∅ : Finset (Fin n × Fin n)) = 0 := by ext π; simp

/-- Pointwise evaluation of `cosetSum` as the count of cosets in $\mathcal{C}$ hit by $\pi$. -/
theorem cosetSum_eq_natCast_card_filter {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) :
    cosetSum 𝒞 π = ((𝒞.filter fun p ↦ π p.1 = p.2).card : ℝ) := by
  rw [cosetSum_apply, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    by_cases h : π p.1 = p.2 <;> simp [permCoord_of_eq, permCoord_of_ne, h]

/-- Every coset sum is pointwise nonnegative. -/
theorem cosetSum_nonneg {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    0 ≤ cosetSum 𝒞 π := by
  rw [cosetSum_eq_natCast_card_filter]; exact Nat.cast_nonneg _

/-- Every coset sum `cosetSum 𝒞` is a linear function on `Equiv.Perm (Fin n)`. -/
theorem isPermLinear_cosetSum {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    IsPermLinear (cosetSum 𝒞) := by
  refine isPermLinear_iff.mpr ⟨fun i j ↦ if (i, j) ∈ 𝒞 then 1 else 0, fun π ↦ ?_⟩
  rw [cosetSum_apply, ← Fintype.sum_prod_type']
  simp [Finset.sum_ite_mem]

/-- Exact first moment $\mathbb{E}[\sum_{(i, j) \in \mathcal{C}} x_{i, j}] = |\mathcal{C}| / n$. -/
theorem symExpect_cosetSum {n : ℕ} [NeZero n] (𝒞 : Finset (Fin n × Fin n)) :
    symExpect (cosetSum 𝒞) = (𝒞.card : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [cosetSum_def, symExpect_sum]
  simp_rw [symExpect_permCoord, Fintype.card_fin]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Indicator of the union of cosets $\mathbf{1}_{\exists (i, j) \in \mathcal{C},\, \pi(i) = j}$
on `Equiv.Perm (Fin n)`. -/
def cosetUnion {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℝ :=
  if ∃ p ∈ 𝒞, π p.1 = p.2 then 1 else 0

/-- Definitional unfolding of `cosetUnion`. -/
theorem cosetUnion_def {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    cosetUnion 𝒞 = fun π : Equiv.Perm (Fin n) ↦ if ∃ p ∈ 𝒞, π p.1 = p.2 then 1 else 0 := by rfl

@[simp, grind =] theorem cosetUnion_apply {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) :
    cosetUnion 𝒞 π = if ∃ p ∈ 𝒞, π p.1 = p.2 then 1 else 0 := by rfl

@[simp, grind =] theorem cosetUnion_empty {n : ℕ} :
    cosetUnion (∅ : Finset (Fin n × Fin n)) = 0 := by ext π; simp

/-- Every coset-union indicator takes values in $\{0, 1\}$. -/
theorem isBooleanValued_cosetUnion {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    IsBooleanValued (cosetUnion 𝒞) :=
  isBooleanValued_iff.mpr fun π ↦ by
    rw [cosetUnion_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- For nonempty $\mathcal{C}$, `cosetUnion 𝒞` coincides with
$\max_{(i, j) \in \mathcal{C}} x_{i, j}(\pi)$. -/
theorem cosetUnion_eq_sup'_permCoord {n : ℕ} {𝒞 : Finset (Fin n × Fin n)} (h : 𝒞.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    cosetUnion 𝒞 π = 𝒞.sup' h (fun p ↦ permCoord p.1 p.2 π) := by
  rw [cosetUnion_apply]
  split_ifs with hex
  · rcases hex with ⟨p₀, hp₀, hπ₀⟩
    refine le_antisymm ?_ (Finset.sup'_le h _ fun p _ ↦ ?_)
    · exact (permCoord_of_eq hπ₀).symm.trans_le
        (Finset.le_sup' (fun p : Fin n × Fin n ↦ permCoord p.1 p.2 π) hp₀)
    · rcases isBooleanValued_iff.mp (isBooleanValued_permCoord p.1 p.2) π with h0 | h1 <;>
        linarith
  · push Not at hex
    refine (le_antisymm ?_ ?_).symm
    · exact Finset.sup'_le h _ fun p hp ↦ (permCoord_of_ne (hex p hp)).le
    · obtain ⟨p₀, hp₀⟩ := h
      exact (permCoord_of_ne (hex p₀ hp₀)).symm.trans_le
        (Finset.le_sup' (fun p : Fin n × Fin n ↦ permCoord p.1 p.2 π) hp₀)

/-- Pointwise rounding identity
$\mathrm{cosetUnion}(\mathcal{C})(\pi) = \mathrm{round}(\mathrm{cosetSum}(\mathcal{C})(\pi),
\{0, 1\})$. -/
theorem cosetUnion_eq_roundZeroOne_cosetSum {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) :
    cosetUnion 𝒞 π = roundZeroOne (cosetSum 𝒞 π) := by
  rw [cosetSum_eq_natCast_card_filter, roundZeroOne_natCast_eq_min, cosetUnion_apply]
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  by_cases hex : ∃ p ∈ 𝒞, π p.1 = p.2
  · rcases hex with ⟨p, hp, hπ⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨p, hp, hπ⟩ h),
      ite_eq_right_iff.mpr (fun hall ↦ absurd hπ (hall hp))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
    symm
    exact ite_eq_left_iff.mpr (fun hnot ↦ absurd (fun _ hp hπ ↦ hex ⟨_, hp, hπ⟩) hnot)

/-- Unordered pairs $\{(i_1, j_1), (i_2, j_2)\} \subseteq \mathcal{C}$ of distinct cosets whose
underlying permutation sets intersect. -/
def nonDisjointCosetPairs {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    Finset (Finset (Fin n × Fin n)) :=
  (𝒞.powersetCard 2).filter fun s ↦ ∃ π : Equiv.Perm (Fin n), ∀ p ∈ s, π p.1 = p.2

/-- Definitional unfolding of `nonDisjointCosetPairs`. -/
theorem nonDisjointCosetPairs_def {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    nonDisjointCosetPairs 𝒞 =
      (𝒞.powersetCard 2).filter fun s ↦ ∃ π : Equiv.Perm (Fin n), ∀ p ∈ s, π p.1 = p.2 := by rfl

@[simp, grind =] theorem mem_nonDisjointCosetPairs_iff {n : ℕ}
    {𝒞 s : Finset (Fin n × Fin n)} :
    s ∈ nonDisjointCosetPairs 𝒞 ↔
      s ∈ 𝒞.powersetCard 2 ∧ ∃ π : Equiv.Perm (Fin n), ∀ p ∈ s, π p.1 = p.2 :=
  Finset.mem_filter

@[simp] theorem nonDisjointCosetPairs_empty {n : ℕ} :
    nonDisjointCosetPairs (∅ : Finset (Fin n × Fin n)) = ∅ := by
  ext s
  simp only [mem_nonDisjointCosetPairs_iff, Finset.mem_powersetCard, Finset.subset_empty,
    Finset.notMem_empty, iff_false, not_and]
  rintro ⟨rfl, hc⟩
  simp at hc

/-- Two cosets $p, q$ form an unordered non-disjoint pair in $\mathcal{C}$ if and only if
$p, q \in \mathcal{C}$, $p_1 \neq q_1$, and $p_2 \neq q_2$. -/
theorem pair_mem_nonDisjointCosetPairs_iff {n : ℕ} {𝒞 : Finset (Fin n × Fin n)}
    {p q : Fin n × Fin n} :
    ({p, q} : Finset (Fin n × Fin n)) ∈ nonDisjointCosetPairs 𝒞 ↔
      p ∈ 𝒞 ∧ q ∈ 𝒞 ∧ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rw [mem_nonDisjointCosetPairs_iff, Finset.mem_powersetCard]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [Finset.card_pair hpq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    have hnd : (∃ π : Equiv.Perm (Fin n), π p.1 = p.2 ∧ π q.1 = q.2) ↔
        (p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
      rw [← not_disjoint_permCoset_iff, Set.not_disjoint_iff]
      simp [hpq]
    rw [hnd]; tauto

/-- Ordered-vs-unordered double counting of non-disjoint coset pairs in $\mathcal{C}$. -/
theorem two_mul_card_nonDisjointCosetPairs {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    2 * (nonDisjointCosetPairs 𝒞).card =
      ((𝒞 ×ˢ 𝒞).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2).card := by
  let D := (𝒞 ×ˢ 𝒞).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2
  have hmaps : ∀ pq ∈ D, ({pq.1, pq.2} : Finset (Fin n × Fin n)) ∈ nonDisjointCosetPairs 𝒞 := by
    intro pq hpq
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hmem
    exact pair_mem_nonDisjointCosetPairs_iff.mpr ⟨hp, hq, h1, h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ s ∈ nonDisjointCosetPairs 𝒞,
      (D.filter fun pq ↦ ({pq.1, pq.2} : Finset (Fin n × Fin n)) = s).card = 2 := by
    intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (mem_nonDisjointCosetPairs_iff.mp hs).1
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨hp, hq, h1, h2⟩ := pair_mem_nonDisjointCosetPairs_iff.mp hs
    have hset : (D.filter fun pq ↦ ({pq.1, pq.2} : Finset (Fin n × Fin n)) = {p, q}) =
        {(p, q), (q, p)} := by
      ext ⟨u, v⟩
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨_, hu1, _⟩, heq⟩ ↦ ?_, ?_⟩
      · have huv : u ≠ v := fun e ↦ hu1 (congrArg Prod.fst e)
        have hmem_u : u = p ∨ u = q := by simpa using Finset.ext_iff.mp heq u
        have hmem_v : v = p ∨ v = q := by simpa using Finset.ext_iff.mp heq v
        rcases hmem_u with rfl | rfl <;> rcases hmem_v with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hp, hq⟩, h1, h2⟩, rfl⟩
        · exact ⟨⟨⟨hq, hp⟩, h1.symm, h2.symm⟩, Finset.pair_comm _ _⟩
    rw [hset, Finset.card_pair (fun h ↦ hpq (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Falling second moment $\mathbb{E}[h(h - 1)] = 2 P / (n (n - 1))$ for
$h = \mathrm{cosetSum}(\mathcal{C})$ and $P = |\mathrm{nonDisjointCosetPairs}(\mathcal{C})|$. -/
theorem symExpect_cosetSum_mul_sub_one {n : ℕ} (hn : 2 ≤ n)
    (𝒞 : Finset (Fin n × Fin n)) :
    symExpect (fun π ↦ cosetSum 𝒞 π * (cosetSum 𝒞 π - 1)) =
      (2 * (nonDisjointCosetPairs 𝒞).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpt : ∀ π : Equiv.Perm (Fin n),
      cosetSum 𝒞 π * (cosetSum 𝒞 π - 1) =
        ∑ pq ∈ (𝒞 ×ˢ 𝒞).filter (fun pq ↦ pq.1 ≠ pq.2),
          permCoord pq.1.1 pq.1.2 π * permCoord pq.2.1 pq.2.2 π := fun π ↦ by
    have hsq : cosetSum 𝒞 π ^ 2 =
        ∑ pq ∈ 𝒞 ×ˢ 𝒞, permCoord pq.1.1 pq.1.2 π * permCoord pq.2.1 pq.2.2 π := by
      rw [cosetSum_apply, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_filter_add_sum_filter_not (𝒞 ×ˢ 𝒞) (fun pq ↦ pq.1 ≠ pq.2)] at hsq
    have hdiag : (∑ pq ∈ (𝒞 ×ˢ 𝒞).filter (fun pq ↦ ¬ pq.1 ≠ pq.2),
        permCoord pq.1.1 pq.1.2 π * permCoord pq.2.1 pq.2.2 π) = cosetSum 𝒞 π := by
      rw [cosetSum_apply]
      refine Finset.sum_nbij' (fun pq ↦ pq.1) (fun p ↦ (p, p)) ?_ ?_ ?_ ?_ ?_
      · intro pq hpq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, not_not.mpr rfl⟩
      · intro pq hpq
        have heq : pq.1 = pq.2 := not_not.mp (Finset.mem_filter.mp hpq).2
        exact Prod.ext rfl heq
      · intro _ _; rfl
      · intro pq hpq
        have heq : pq.1 = pq.2 := not_not.mp (Finset.mem_filter.mp hpq).2
        rw [← heq, ← sq, permCoord_sq]
    linarith
  simp_rw [hpt]
  rw [symExpect_sum]
  let D := (𝒞 ×ˢ 𝒞).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2
  have hsub : D ⊆ (𝒞 ×ˢ 𝒞).filter (fun pq ↦ pq.1 ≠ pq.2) := fun pq hpq ↦ by
    obtain ⟨hm, h1, _⟩ := Finset.mem_filter.mp hpq
    exact Finset.mem_filter.mpr ⟨hm, fun e ↦ h1 (congrArg Prod.fst e)⟩
  rw [← Finset.sum_subset hsub]
  · have hconst : ∀ pq ∈ D,
        symExpect (fun π ↦ permCoord pq.1.1 pq.1.2 π * permCoord pq.2.1 pq.2.2 π) =
          1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      intro pq hpq
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpq
      simpa [Fintype.card_fin] using symExpect_permCoord_mul_of_ne h1 h2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : (D.card : ℝ) = 2 * (nonDisjointCosetPairs 𝒞).card := by
      exact_mod_cast (two_mul_card_nonDisjointCosetPairs 𝒞).symm
    exact eq_div_of_mul_eq hn_pos.ne' (by rw [div_mul_cancel₀ _ hn_pos.ne', hcard])
  · intro pq hpq hnot
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hpq
    have hsame : pq.1.1 = pq.2.1 ∨ pq.1.2 = pq.2.2 := by
      by_contra hboth
      push Not at hboth
      exact hnot (Finset.mem_filter.mpr ⟨hm, hboth⟩)
    rcases hsame with h1 | h2
    · have h2ne : pq.1.2 ≠ pq.2.2 := fun e ↦ hne (Prod.ext h1 e)
      rw [h1]; exact symExpect_permCoord_mul_eq_zero_of_same_row h2ne
    · have h1ne : pq.1.1 ≠ pq.2.1 := fun e ↦ hne (Prod.ext e h2)
      rw [h2]; exact symExpect_permCoord_mul_eq_zero_of_same_col h1ne

/-- Exact second moment
$\mathbb{E}[\mathrm{cosetSum}(\mathcal{C})^2] = |\mathcal{C}| / n + 2 P / (n (n - 1))$. -/
theorem symExpect_cosetSum_sq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (𝒞 : Finset (Fin n × Fin n)) :
    symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) =
      (𝒞.card : ℝ) / (n : ℝ) +
        (2 * (nonDisjointCosetPairs 𝒞).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [show (fun π ↦ cosetSum 𝒞 π ^ 2) =
      fun π ↦ cosetSum 𝒞 π + cosetSum 𝒞 π * (cosetSum 𝒞 π - 1) by ext π; ring,
    symExpect_add, symExpect_cosetSum, symExpect_cosetSum_mul_sub_one hn]

/-- Predicate asserting that $\mathcal{C} \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ is an
$(L, \varepsilon)$-disjoint family of cosets: $|\mathcal{C}| \le L n$ and the number of unordered
non-disjoint coset pairs in $\mathcal{C}$ is at most $L \varepsilon n^2$. -/
def IsEpsDisjointCosetFamily {n : ℕ} (L ε : ℝ) (𝒞 : Finset (Fin n × Fin n)) : Prop :=
  0 < L ∧ 0 ≤ ε ∧ (𝒞.card : ℝ) ≤ L * (n : ℝ) ∧
    ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ L * ε * (n : ℝ) ^ 2

/-- Definitional unfolding of `IsEpsDisjointCosetFamily`. -/
theorem isEpsDisjointCosetFamily_def {n : ℕ} (L ε : ℝ) (𝒞 : Finset (Fin n × Fin n)) :
    IsEpsDisjointCosetFamily L ε 𝒞 =
      (0 < L ∧ 0 ≤ ε ∧ (𝒞.card : ℝ) ≤ L * (n : ℝ) ∧
        ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ L * ε * (n : ℝ) ^ 2) := by rfl

@[simp, grind =] theorem isEpsDisjointCosetFamily_iff {n : ℕ} {L ε : ℝ}
    {𝒞 : Finset (Fin n × Fin n)} :
    IsEpsDisjointCosetFamily L ε 𝒞 ↔
      0 < L ∧ 0 ≤ ε ∧ (𝒞.card : ℝ) ≤ L * (n : ℝ) ∧
        ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ L * ε * (n : ℝ) ^ 2 := by rfl

/-- The empty coset family is $(L, \varepsilon)$-disjoint for any $L > 0$ and
$\varepsilon \ge 0$. -/
theorem isEpsDisjointCosetFamily_empty {n : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) :
    IsEpsDisjointCosetFamily L ε (∅ : Finset (Fin n × Fin n)) := by
  refine ⟨hL, hε, ?_, ?_⟩
  · rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hL.le (Nat.cast_nonneg n)
  · rw [nonDisjointCosetPairs_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hL.le hε) (sq_nonneg _)

/-- Monotonicity of `IsEpsDisjointCosetFamily` in the constant $L$. -/
theorem IsEpsDisjointCosetFamily.mono_left {n : ℕ} {L L' ε : ℝ}
    {𝒞 : Finset (Fin n × Fin n)} (h : IsEpsDisjointCosetFamily L ε 𝒞) (hLL' : L ≤ L') :
    IsEpsDisjointCosetFamily L' ε 𝒞 := by
  obtain ⟨hL, hε, hcard, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h
  refine isEpsDisjointCosetFamily_iff.mpr ⟨hL.trans_le hLL', hε, hcard.trans ?_, hpairs.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hLL' (Nat.cast_nonneg n)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLL' hε) (sq_nonneg _)

/-- Any coset family $\mathcal{C}$ with zero non-disjoint pairs defines a permutation dictator
`cosetSum 𝒞`. -/
theorem isPermDictator_cosetSum_of_nonDisjointCosetPairs_eq_empty {n : ℕ} [NeZero n]
    {𝒞 : Finset (Fin n × Fin n)} (h : nonDisjointCosetPairs 𝒞 = ∅) :
    IsPermDictator (cosetSum 𝒞) := by
  have : Nonempty (Fin n) := ⟨0⟩
  refine isPermDictator_iff_disjoint_coset_sum.mpr ⟨𝒞, fun p hp q hq hpq ↦ ?_, fun _ ↦ rfl⟩
  dsimp only
  rw [disjoint_permCoset_iff hpq]
  by_contra hnot
  push Not at hnot
  have hmem : ({p, q} : Finset (Fin n × Fin n)) ∈ nonDisjointCosetPairs 𝒞 :=
    pair_mem_nonDisjointCosetPairs_iff.mpr ⟨hp, hq, hnot.1, hnot.2⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

/-- Every permutation dictator $H$ on `Equiv.Perm (Fin n)` ($n \ge 1$) equals `cosetSum 𝒞` for a
pairwise-disjoint coset family $\mathcal{C}$, which is $(L, \varepsilon)$-disjoint for all
$L \ge 1$ and $\varepsilon \ge 0$. -/
theorem IsPermDictator.exists_isEpsDisjointCosetFamily {n : ℕ} [NeZero n]
    {H : Equiv.Perm (Fin n) → ℝ} (hH : IsPermDictator H) {L ε : ℝ}
    (hL : 1 ≤ L) (hε : 0 ≤ ε) :
    ∃ 𝒞 : Finset (Fin n × Fin n), IsEpsDisjointCosetFamily L ε 𝒞 ∧ H = cosetSum 𝒞 := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨𝒞, hpair, hsum⟩ := isPermDictator_iff_disjoint_coset_sum.mp hH
  have hHeq : H = cosetSum 𝒞 := funext hsum
  have hempty : nonDisjointCosetPairs 𝒞 = ∅ := by
    ext s
    simp only [Finset.notMem_empty, iff_false]
    intro hs
    obtain ⟨h2, π, hπ⟩ := mem_nonDisjointCosetPairs_iff.mp hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : p ∈ 𝒞 := hsub (Finset.mem_insert_self p {q})
    have hq : q ∈ 𝒞 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    exact Set.disjoint_left.mp (hpair hp hq hpq)
      (mem_permCoset_iff.mpr (hπ p (Finset.mem_insert_self p {q})))
      (mem_permCoset_iff.mpr (hπ q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))))
  have hcard : (𝒞.card : ℝ) ≤ L * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hexp_le : symExpect (cosetSum 𝒞) ≤ 1 := by
      rw [← hHeq]
      refine (symExpect_mono (g := fun _ ↦ 1) fun π ↦ ?_).trans_eq (symExpect_const 1)
      rcases isBooleanValued_iff.mp hH.isBooleanValued π with h0 | h1 <;> linarith
    rw [symExpect_cosetSum, div_le_one hn_pos] at hexp_le
    nlinarith
  refine ⟨𝒞, isEpsDisjointCosetFamily_iff.mpr ⟨by linarith, hε, hcard, ?_⟩, hHeq⟩
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  positivity

end CosetFamilies

end Papers.arxiv_2107_07833
