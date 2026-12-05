module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossi Lonke, "The real part of the
   complementary error function", arXiv:2101.07369, https://arxiv.org/abs/2101.07369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Closed Angular Sectors for Error Function Real-Part Bounds

This module formalizes the two closed angular sectors $S$ and $T = -S$ in the complex plane
associated with the real-part lower bounds $\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$ on $S$ and
$\mathrm{Re}(\mathrm{erf}(z)) \ge 0$ on $T$.

Since Mathlib totalizes `Complex.arg 0 = 0`, the closed sector
$S = \{0\} \cup \{z \in \mathbb{C} : |\arg z| \ge 3\pi/4\}$ includes $0$ explicitly so that
$T = -S = \{z \in \mathbb{C} : |\arg z| \le \pi/4\}$ holds unconditionally, including at the origin.

## Main declarations

- `Papers.arxiv_2101_07369.erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.erfcNonnegReSector_def`:
  the closed sector $S = \{0\} \cup \{z \in \mathbb{C} : |\arg z| \ge 3\pi/4\}$.
- `Papers.arxiv_2101_07369.erfNonnegReSector`,
  `Papers.arxiv_2101_07369.erfNonnegReSector_def`:
  the closed sector $T = \{z \in \mathbb{C} : |\arg z| \le \pi/4\}$.
- `Papers.arxiv_2101_07369.zero_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.zero_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.mem_erfcNonnegReSector_iff_ne_zero`:
  origin membership and nonzero angular form.
- `Papers.arxiv_2101_07369.mem_erfNonnegReSector_iff`,
  `Papers.arxiv_2101_07369.re_nonneg_of_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.sq_im_le_sq_re_of_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.mem_erfcNonnegReSector_iff`:
  Cartesian characterizations ($|\mathrm{Im}\, z| \le \mathrm{Re}\, z$ on $T$, and
  $\mathrm{Re}\, z \le 0 \land |\mathrm{Im}\, z| \le -\mathrm{Re}\, z$ on $S$).
- `Papers.arxiv_2101_07369.neg_mem_erfNonnegReSector_iff`,
  `Papers.arxiv_2101_07369.neg_erfcNonnegReSector_eq`,
  `Papers.arxiv_2101_07369.neg_erfNonnegReSector_eq`: negation duality $T = -S$ and $-T = S$.
- `Papers.arxiv_2101_07369.conj_mem_erfNonnegReSector_iff`,
  `Papers.arxiv_2101_07369.conj_mem_erfcNonnegReSector_iff`:
  complex conjugation invariance of $T$ and $S$.
- `Papers.arxiv_2101_07369.neg_one_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.neg_one_add_I_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.not_one_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.not_I_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.one_add_I_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.not_neg_one_mem_erfNonnegReSector`:
  concrete membership and non-membership witnesses.

## Source correspondence

- `main.tex` (`arXiv:2101.07369`):
  - Lines 58–60: definition of $S = \{z \in \mathbb{C} : |\mathrm{Arg}\, z| \ge 3\pi/4\}$.
  - Line 67 (Proposition, ``): equality condition $z = 0$ confirming $0 \in S$.
  - Lines 75–76: definition of the reflected sector
    $T = -S = \{z \in \mathbb{C} : |\mathrm{Arg}\, z| \le \pi/4\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_07369

open Complex
open scoped Pointwise

private lemma abs_arg_eq_arccos {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  rw [← Complex.cos_arg hz, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

private lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]

private lemma abs_arg_neg {z : ℂ} (hz : z ≠ 0) : |(-z).arg| = Real.pi - |z.arg| := by
  rw [abs_arg_eq_arccos (neg_ne_zero.mpr hz), abs_arg_eq_arccos hz,
    neg_re, norm_neg, neg_div, Real.arccos_neg]

/-- The closed angular sector $S = \{0\} \cup \{z \in \mathbb{C} : |\arg z| \ge 3\pi/4\}$
on which $\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$. Note that $0$ is included explicitly because
Mathlib totalizes `Complex.arg 0 = 0`. -/
def erfcNonnegReSector : Set ℂ :=
  {z : ℂ | z = 0 ∨ 3 * Real.pi / 4 ≤ |z.arg|}

/-- The closed angular sector $T = \{z \in \mathbb{C} : |\arg z| \le \pi/4\}$
on which $\mathrm{Re}(\mathrm{erf}(z)) \ge 0$. -/
def erfNonnegReSector : Set ℂ :=
  {z : ℂ | |z.arg| ≤ Real.pi / 4}

/-- Unfolding lemma for `Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem erfcNonnegReSector_def :
    erfcNonnegReSector = {z : ℂ | z = 0 ∨ 3 * Real.pi / 4 ≤ |z.arg|} := by
  rfl

/-- Unfolding lemma for `Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem erfNonnegReSector_def :
    erfNonnegReSector = {z : ℂ | |z.arg| ≤ Real.pi / 4} := by
  rfl

/-- The origin belongs to `Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
@[simp]
theorem zero_mem_erfcNonnegReSector : (0 : ℂ) ∈ erfcNonnegReSector :=
  Or.inl rfl

/-- The origin belongs to `Papers.arxiv_2101_07369.erfNonnegReSector`. -/
@[simp]
theorem zero_mem_erfNonnegReSector : (0 : ℂ) ∈ erfNonnegReSector := by
  rw [erfNonnegReSector_def, Set.mem_ofPred_eq, arg_zero, abs_zero]
  positivity

/-- For nonzero $z \in \mathbb{C}$, membership in `Papers.arxiv_2101_07369.erfcNonnegReSector`
is equivalent to $3\pi / 4 \le |\arg z|$. -/
theorem mem_erfcNonnegReSector_iff_ne_zero {z : ℂ} (hz : z ≠ 0) :
    z ∈ erfcNonnegReSector ↔ 3 * Real.pi / 4 ≤ |z.arg| := by
  simp [erfcNonnegReSector_def, hz]

/-- A complex number belongs to `Papers.arxiv_2101_07369.erfNonnegReSector` if and only if
$|\mathrm{Im}\, z| \le \mathrm{Re}\, z$. -/
theorem mem_erfNonnegReSector_iff {z : ℂ} :
    z ∈ erfNonnegReSector ↔ |z.im| ≤ z.re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [erfNonnegReSector_def, Set.mem_ofPred_eq]
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [abs_arg_eq_arccos hz, Real.arccos_le_pi_div_four,
      div_le_div_iff₀ zero_lt_two hnorm]
    constructor
    · intro h
      have hre : 0 ≤ z.re := by
        have h0 : 0 ≤ √2 * ‖z‖ := by positivity
        linarith
      have hsq : (√2 * ‖z‖) ^ 2 ≤ (z.re * 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      rw [mul_pow, Real.sq_sqrt zero_le_two, sq_norm_eq, mul_pow] at hsq
      have him_sq : z.im ^ 2 ≤ z.re ^ 2 := by linarith
      exact (sq_le_sq.mp him_sq).trans_eq (abs_of_nonneg hre)
    · intro h
      have hre : 0 ≤ z.re := (abs_nonneg z.im).trans h
      have him_sq : z.im ^ 2 ≤ z.re ^ 2 :=
        sq_le_sq.mpr (h.trans_eq (abs_of_nonneg hre).symm)
      have hsq : (√2 * ‖z‖) ^ 2 ≤ (z.re * 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, sq_norm_eq, mul_pow]
        linarith
      have habs : |√2 * ‖z‖| ≤ |z.re * 2| := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs

/-- Any element of `Papers.arxiv_2101_07369.erfNonnegReSector` has nonnegative real part. -/
theorem re_nonneg_of_mem_erfNonnegReSector {z : ℂ} (hz : z ∈ erfNonnegReSector) :
    0 ≤ z.re :=
  (abs_nonneg z.im).trans (mem_erfNonnegReSector_iff.mp hz)

/-- Any element $z \in \mathbb{C}$ of `Papers.arxiv_2101_07369.erfNonnegReSector` satisfies
$(\mathrm{Im}\, z)^2 \le (\mathrm{Re}\, z)^2$. -/
theorem sq_im_le_sq_re_of_mem_erfNonnegReSector {z : ℂ} (hz : z ∈ erfNonnegReSector) :
    z.im ^ 2 ≤ z.re ^ 2 := by
  have h := mem_erfNonnegReSector_iff.mp hz
  exact sq_le_sq.mpr (h.trans_eq (abs_of_nonneg ((abs_nonneg z.im).trans h)).symm)

/-- Negation swaps membership between `Papers.arxiv_2101_07369.erfcNonnegReSector` and
`Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem neg_mem_erfNonnegReSector_iff {z : ℂ} :
    -z ∈ erfNonnegReSector ↔ z ∈ erfcNonnegReSector := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [erfNonnegReSector_def, erfcNonnegReSector_def, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, abs_arg_neg hz]
    constructor
    · intro h
      exact Or.inr (by linarith)
    · rintro (rfl | h)
      · exact absurd rfl hz
      · linarith

/-- A complex number belongs to `Papers.arxiv_2101_07369.erfcNonnegReSector` if and only if
$\mathrm{Re}\, z \le 0$ and $|\mathrm{Im}\, z| \le -\mathrm{Re}\, z$. -/
theorem mem_erfcNonnegReSector_iff {z : ℂ} :
    z ∈ erfcNonnegReSector ↔ z.re ≤ 0 ∧ |z.im| ≤ -z.re := by
  rw [← neg_mem_erfNonnegReSector_iff, mem_erfNonnegReSector_iff, neg_im, neg_re, abs_neg]
  exact ⟨fun h ↦ ⟨by linarith [abs_nonneg z.im], h⟩, fun h ↦ h.2⟩

/-- Pointwise negation of `Papers.arxiv_2101_07369.erfcNonnegReSector` equals
`Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem neg_erfcNonnegReSector_eq : -erfcNonnegReSector = erfNonnegReSector := by
  ext z
  rw [Set.mem_neg, ← neg_mem_erfNonnegReSector_iff, neg_neg]

/-- Pointwise negation of `Papers.arxiv_2101_07369.erfNonnegReSector` equals
`Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem neg_erfNonnegReSector_eq : -erfNonnegReSector = erfcNonnegReSector := by
  ext z
  rw [Set.mem_neg, neg_mem_erfNonnegReSector_iff]

/-- `Papers.arxiv_2101_07369.erfNonnegReSector` is invariant under complex conjugation. -/
theorem conj_mem_erfNonnegReSector_iff {z : ℂ} :
    starRingEnd ℂ z ∈ erfNonnegReSector ↔ z ∈ erfNonnegReSector := by
  simp only [mem_erfNonnegReSector_iff, conj_im, conj_re, abs_neg]

/-- `Papers.arxiv_2101_07369.erfcNonnegReSector` is invariant under complex conjugation. -/
theorem conj_mem_erfcNonnegReSector_iff {z : ℂ} :
    starRingEnd ℂ z ∈ erfcNonnegReSector ↔ z ∈ erfcNonnegReSector := by
  simp only [mem_erfcNonnegReSector_iff, conj_re, conj_im, abs_neg]

/-- Membership witness: `-1 : ℂ` belongs to `Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem neg_one_mem_erfcNonnegReSector : (-1 : ℂ) ∈ erfcNonnegReSector := by
  rw [mem_erfcNonnegReSector_iff]
  norm_num

/-- Boundary membership witness: `-1 + Complex.I` belongs to
`Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem neg_one_add_I_mem_erfcNonnegReSector : (-1 + I : ℂ) ∈ erfcNonnegReSector := by
  rw [mem_erfcNonnegReSector_iff]
  norm_num

/-- Non-membership witness: `1 : ℂ` does not belong to
`Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem not_one_mem_erfcNonnegReSector : (1 : ℂ) ∉ erfcNonnegReSector := by
  rw [mem_erfcNonnegReSector_iff]
  norm_num

/-- Non-membership witness: `Complex.I` does not belong to
`Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem not_I_mem_erfcNonnegReSector : I ∉ erfcNonnegReSector := by
  rw [mem_erfcNonnegReSector_iff]
  norm_num

/-- Boundary membership witness: `1 + Complex.I` belongs to
`Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem one_add_I_mem_erfNonnegReSector : (1 + I : ℂ) ∈ erfNonnegReSector := by
  rw [mem_erfNonnegReSector_iff]
  norm_num

/-- Non-membership witness: `-1 : ℂ` does not belong to
`Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem not_neg_one_mem_erfNonnegReSector : (-1 : ℂ) ∉ erfNonnegReSector := by
  rw [mem_erfNonnegReSector_iff]
  norm_num

end Papers.arxiv_2101_07369
