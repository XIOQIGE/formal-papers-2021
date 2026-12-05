module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.ReinhardtHypersurface
public import Papers.arxiv_2110_06704.InceJacobiSpectrum

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

Formalizes compiling counterexamples on genuine carriers and sharp repaired statements under
standard Lean axioms for the two compiled-TeX discrepancies in Dall'Ara and Son (*An upper bound
for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*,
`main.tex`, `arXiv:2110.06704v1`).

## Main declarations

* `Papers.arxiv_2110_06704.literalThm1Set` and
  `Papers.arxiv_2110_06704.literalThm1SetUnconstrained`: literal defining sets from the
  circle hypersurface equation in which both logarithmic terms depend on `‖p.1‖`.
* `Papers.arxiv_2110_06704.literalThm1Set_not_bounded`,
  `Papers.arxiv_2110_06704.literalThm1Set_not_compact`,
  `Papers.arxiv_2110_06704.reinhardtHypersurface_ne_literalThm1Set`, and
  `Papers.arxiv_2110_06704.circleGeneratingCurve_one_erratum_witness`: non-compactness and
  non-equality proofs contrasting the literal equation against the compact hypersurface
  `reinhardtHypersurface γ` and the corrected characterization `reinhardtHypersurface_circle_iff`.
* `Papers.arxiv_2110_06704.openSectorAngle` and
  `Papers.arxiv_2110_06704.mem_openSectorAngle_arctan_iff`: equivalence between the angular
  sector `{w : ℂ | w ≠ 0 ∧ |Complex.arg w| < Real.arctan r}` and
  `{w : ℂ | 0 < w.re ∧ |w.im| < r * w.re}`.
* `Papers.arxiv_2110_06704.tridiag_sector_map_strict_counterexample`,
  `Papers.arxiv_2110_06704.tridiag_sector_map_counterexample_of_re_neg`,
  `Papers.arxiv_2110_06704.tridiag_sector_map_repaired_angle`, and
  `Papers.arxiv_2110_06704.tridiag_strict_example_lemma_holds`: strict non-diagonal tridiagonal
  counterexample (`diag = ![1, 4]`, `sup = ![1]`, `sub = ![-1]`) showing failure of the proof's
  intermediate sector inclusion on `z.re < 0`, paired with the sharp repair
  `tridiag_sector_map_of_re_nonneg` and unconditional eigenvalue avoidance via
  `re_eigenvalue_ge_min_diag` and `tridiag_no_eigenvalue_in_sector`.

## Source correspondence

* `main.tex:152` (circle hypersurface display in `thm:1`): repeats `|z|` in `(log b|z|)²` instead
  of `(log b|w|)²`. Whenever nonempty, the literal set is invariant in the `w`-coordinate (for all
  `w ≠ 0`, or all `w : ℂ` without `zw ≠ 0`), hence unbounded and non-compact, whereas
  `reinhardtHypersurface γ` is compact (`isCompact_reinhardtHypersurface`) and characterized by
  `reinhardtHypersurface_circle_iff`.
* `main.tex:493` (sector-inclusion claim in the proof of `lem:tridiag_matrix`): claims
  `z ↦ δ_k - z` maps `T = openSectorRegion μ δ` into `S(θ_k)` where `tan θ_k = δ / δ_k`. This
  fails whenever `δ_k > μ` and `Re(z) < 0` (even for strictly non-degenerate tridiagonal matrices
  with `μ_k ν_k < 0`), holds sharply on `Re(z) ≥ 0` (`tridiag_sector_map_of_re_nonneg`), and the
  lemma itself remains unconditionally true (`tridiag_no_eigenvalue_in_sector`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Matrix Real

namespace Papers.arxiv_2110_06704

/-! ### 1. Circle hypersurface defining equation (`main.tex:152`) -/

/-- Literal circle hypersurface set (restricted to `ℂ* × ℂ*`) in which both logarithmic terms
use `‖p.1‖` instead of `‖p.1‖` and `‖p.2‖`. -/
@[expose]
def literalThm1Set (a b ell : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2)}

theorem literalThm1Set_def (a b ell : ℝ) :
    literalThm1Set a b ell =
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2)} :=
  rfl

@[simp, grind =]
theorem mem_literalThm1Set_iff {a b ell : ℝ} {p : ℂ × ℂ} :
    p ∈ literalThm1Set a b ell ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2) :=
  Iff.rfl

/-- Unconstrained literal circle hypersurface set without the `p.1 ≠ 0 ∧ p.2 ≠ 0` guard; because
`p.2` does not appear in the defining equation, every `(z₀, w)` lies in the set once `(z₀, w₀)`
does. -/
@[expose]
def literalThm1SetUnconstrained (a b ell : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ |
    (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2)}

theorem literalThm1SetUnconstrained_def (a b ell : ℝ) :
    literalThm1SetUnconstrained a b ell =
      {p : ℂ × ℂ |
        (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2)} :=
  rfl

@[simp, grind =]
theorem mem_literalThm1SetUnconstrained_iff {a b ell : ℝ} {p : ℂ × ℂ} :
    p ∈ literalThm1SetUnconstrained a b ell ↔
      (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.1‖)) ^ 2 = ell ^ 2 / (4 * Real.pi ^ 2) :=
  Iff.rfl

theorem literalThm1Set_subset_unconstrained (a b ell : ℝ) :
    literalThm1Set a b ell ⊆ literalThm1SetUnconstrained a b ell :=
  fun _ hp ↦ hp.2.2

theorem literalThm1Set_mem_of_snd_ne_zero {a b ell : ℝ} {z₀ w₀ w : ℂ}
    (hp : (z₀, w₀) ∈ literalThm1Set a b ell) (hw : w ≠ 0) :
    (z₀, w) ∈ literalThm1Set a b ell :=
  ⟨hp.1, hw, hp.2.2⟩

theorem literalThm1SetUnconstrained_mem_forall_snd {a b ell : ℝ} {z₀ w₀ : ℂ}
    (hp : (z₀, w₀) ∈ literalThm1SetUnconstrained a b ell) (w : ℂ) :
    (z₀, w) ∈ literalThm1SetUnconstrained a b ell :=
  hp

/-- Explicit family of points `(exp(1 / √2), w)` belonging to `literalThm1Set 1 1 (2π)` for
every `w ≠ 0`. -/
theorem exp_inv_sqrt_two_mem_literalThm1Set (w : ℂ) (hw : w ≠ 0) :
    ((Real.exp (1 / Real.sqrt 2) : ℂ), w) ∈ literalThm1Set 1 1 (2 * Real.pi) := by
  have hpos : 0 < Real.exp (1 / Real.sqrt 2) := Real.exp_pos _
  have hz_ne : ((Real.exp (1 / Real.sqrt 2) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm : ‖(Real.exp (1 / Real.sqrt 2) : ℂ)‖ = Real.exp (1 / Real.sqrt 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨hz_ne, hw, ?_⟩
  rw [hnorm, one_mul, Real.log_exp]
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  have hpi : (2 * Real.pi) ^ 2 / (4 * Real.pi ^ 2) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

theorem exp_inv_sqrt_two_mem_literalThm1SetUnconstrained (w : ℂ) :
    ((Real.exp (1 / Real.sqrt 2) : ℂ), w) ∈ literalThm1SetUnconstrained 1 1 (2 * Real.pi) := by
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℂ, w0 ≠ 0 := ⟨1, one_ne_zero⟩
  exact literalThm1SetUnconstrained_mem_forall_snd
    (literalThm1Set_subset_unconstrained _ _ _ (exp_inv_sqrt_two_mem_literalThm1Set w0 hw0)) w

private lemma not_isBounded_of_forall_snd_ne_zero {s : Set (ℂ × ℂ)} {z₀ : ℂ}
    (hmem : ∀ w : ℂ, w ≠ 0 → (z₀, w) ∈ s) : ¬ Bornology.IsBounded s := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  let R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by positivity
  have hw_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hle := hC (z₀, (R : ℂ)) (hmem (R : ℂ) hw_ne)
  have hnorm : R ≤ ‖(z₀, (R : ℂ))‖ := by
    have hRnorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    calc
      R = ‖(R : ℂ)‖ := hRnorm.symm
      _ ≤ ‖(z₀, (R : ℂ))‖ := le_max_right _ _
  have hlt : C < R := lt_of_le_of_lt (le_max_left C 0) (lt_add_one (max C 0))
  linarith

/-- Whenever `literalThm1Set a b ell` is nonempty, it contains `(z₀, w)` for all `w ≠ 0` and is
therefore unbounded. -/
theorem literalThm1Set_not_bounded {a b ell : ℝ} (hne : (literalThm1Set a b ell).Nonempty) :
    ¬ Bornology.IsBounded (literalThm1Set a b ell) := by
  obtain ⟨⟨z₀, w₀⟩, hp⟩ := hne
  exact not_isBounded_of_forall_snd_ne_zero fun w hw ↦ literalThm1Set_mem_of_snd_ne_zero hp hw

/-- Whenever `literalThm1Set a b ell` is nonempty, it is not compact. -/
theorem literalThm1Set_not_compact {a b ell : ℝ} (hne : (literalThm1Set a b ell).Nonempty) :
    ¬ IsCompact (literalThm1Set a b ell) :=
  fun hc ↦ literalThm1Set_not_bounded hne hc.isBounded

/-- Whenever `literalThm1SetUnconstrained a b ell` is nonempty, it is unbounded. -/
theorem literalThm1SetUnconstrained_not_bounded {a b ell : ℝ}
    (hne : (literalThm1SetUnconstrained a b ell).Nonempty) :
    ¬ Bornology.IsBounded (literalThm1SetUnconstrained a b ell) := by
  obtain ⟨⟨z₀, w₀⟩, hp⟩ := hne
  exact not_isBounded_of_forall_snd_ne_zero fun w _ ↦
    literalThm1SetUnconstrained_mem_forall_snd hp w

/-- Whenever `literalThm1SetUnconstrained a b ell` is nonempty, it is not compact. -/
theorem literalThm1SetUnconstrained_not_compact {a b ell : ℝ}
    (hne : (literalThm1SetUnconstrained a b ell).Nonempty) :
    ¬ IsCompact (literalThm1SetUnconstrained a b ell) :=
  fun hc ↦ literalThm1SetUnconstrained_not_bounded hne hc.isBounded

/-- No closed Reinhardt hypersurface `reinhardtHypersurface γ` equals `literalThm1Set a b γ.ell`
for any `a, b : ℝ`: `reinhardtHypersurface γ` is nonempty and compact, whereas any nonempty
`literalThm1Set a b γ.ell` is non-compact. -/
theorem reinhardtHypersurface_ne_literalThm1Set (γ : GeneratingCurve) (a b : ℝ) :
    reinhardtHypersurface γ ≠ literalThm1Set a b γ.ell := by
  intro heq
  by_cases hne : (literalThm1Set a b γ.ell).Nonempty
  · exact literalThm1Set_not_compact hne (heq ▸ isCompact_reinhardtHypersurface γ)
  · obtain ⟨p, hp⟩ := nonempty_reinhardtHypersurface γ
    exact hne ⟨p, heq ▸ hp⟩

/-- No closed Reinhardt hypersurface `reinhardtHypersurface γ` equals the unconstrained literal set
`literalThm1SetUnconstrained a b γ.ell` for any `a, b : ℝ`. -/
theorem reinhardtHypersurface_ne_literalThm1SetUnconstrained (γ : GeneratingCurve) (a b : ℝ) :
    reinhardtHypersurface γ ≠ literalThm1SetUnconstrained a b γ.ell := by
  intro heq
  by_cases hne : (literalThm1SetUnconstrained a b γ.ell).Nonempty
  · exact literalThm1SetUnconstrained_not_compact hne (heq ▸ isCompact_reinhardtHypersurface γ)
  · obtain ⟨p, hp⟩ := nonempty_reinhardtHypersurface γ
    exact hne ⟨p, heq ▸ hp⟩

/-- Concrete instantiation on `circleGeneratingCurve 1 one_pos`: `reinhardtHypersurface γ` is
compact, agrees with the repaired logarithmic equation using `‖p.1‖` and `‖p.2‖`, and disagrees
with `literalThm1Set a b γ.ell` for all `a, b > 0` (with `literalThm1Set 1 1 γ.ell` explicitly
containing `(exp(1 / √2), w)` for all `w ≠ 0`, hence unbounded and non-compact). -/
theorem circleGeneratingCurve_one_erratum_witness :
    let γ := GeneratingCurve.circleGeneratingCurve 1 one_pos
    γ.IsCircle ∧ IsCompact (reinhardtHypersurface γ) ∧
      (∀ w : ℂ, w ≠ 0 → ((Real.exp (1 / Real.sqrt 2) : ℂ), w) ∈ literalThm1Set 1 1 γ.ell) ∧
      ¬ Bornology.IsBounded (literalThm1Set 1 1 γ.ell) ∧
      ¬ IsCompact (literalThm1Set 1 1 γ.ell) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → reinhardtHypersurface γ ≠ literalThm1Set a b γ.ell) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        reinhardtHypersurface γ = {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
          (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.2‖)) ^ 2 =
            γ.ell ^ 2 / (4 * Real.pi ^ 2)}) := by
  let γ := GeneratingCurve.circleGeneratingCurve 1 one_pos
  have hell : γ.ell = 2 * Real.pi := by
    change 2 * Real.pi / 1 = 2 * Real.pi
    exact div_one (2 * Real.pi)
  have hcirc : γ.IsCircle := GeneratingCurve.isCircle_circleGeneratingCurve 1 one_pos
  have hmem : ∀ w : ℂ, w ≠ 0 →
      ((Real.exp (1 / Real.sqrt 2) : ℂ), w) ∈ literalThm1Set 1 1 γ.ell := by
    intro w hw
    rw [hell]
    exact exp_inv_sqrt_two_mem_literalThm1Set w hw
  have hne : (literalThm1Set 1 1 γ.ell).Nonempty :=
    ⟨_, hmem 1 one_ne_zero⟩
  refine ⟨hcirc, isCompact_reinhardtHypersurface γ, hmem,
    literalThm1Set_not_bounded hne, literalThm1Set_not_compact hne,
    fun a b _ _ ↦ reinhardtHypersurface_ne_literalThm1Set γ a b,
    (reinhardtHypersurface_circle_iff γ).mp hcirc⟩

/-! ### 2. Intermediate sector-inclusion claim (`main.tex:493`) -/

/-- Open angular sector `S(θ) = {w ∈ ℂ | w ≠ 0 ∧ |arg w| < θ}`. -/
@[expose]
def openSectorAngle (theta : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ |Complex.arg w| < theta}

theorem openSectorAngle_def (theta : ℝ) :
    openSectorAngle theta = {w : ℂ | w ≠ 0 ∧ |Complex.arg w| < theta} :=
  rfl

@[simp, grind =]
theorem mem_openSectorAngle_iff {theta : ℝ} {w : ℂ} :
    w ∈ openSectorAngle theta ↔ w ≠ 0 ∧ |Complex.arg w| < theta :=
  Iff.rfl

/-- Membership in `openSectorAngle (arctan r)` is equivalent to `0 < w.re` and
`|w.im| < r * w.re`. -/
theorem mem_openSectorAngle_arctan_iff (r : ℝ) {w : ℂ} :
    w ∈ openSectorAngle (Real.arctan r) ↔ 0 < w.re ∧ |w.im| < r * w.re := by
  constructor
  · rintro ⟨hw, harg⟩
    have hpi : |Complex.arg w| < Real.pi / 2 := harg.trans (Real.arctan_lt_pi_div_two r)
    have hre : 0 < w.re :=
      (Complex.abs_arg_lt_pi_div_two_iff.mp hpi).resolve_right hw
    have hIoo : -(Real.pi / 2) < Complex.arg w ∧ Complex.arg w < Real.pi / 2 := abs_lt.mp hpi
    have hlt : Complex.arg w < Real.arctan r := (abs_lt.mp harg).2
    have hgt : -Real.arctan r < Complex.arg w := (abs_lt.mp harg).1
    have htan_lt : Real.tan (Complex.arg w) < r := by
      rw [← Real.arctan_tan hIoo.1 hIoo.2] at hlt
      exact Real.arctan_lt_arctan_iff.mp hlt
    have htan_gt : -r < Real.tan (Complex.arg w) := by
      rw [← Real.arctan_neg, ← Real.arctan_tan hIoo.1 hIoo.2] at hgt
      exact Real.arctan_lt_arctan_iff.mp hgt
    have habs : |Real.tan (Complex.arg w)| < r := abs_lt.mpr ⟨htan_gt, htan_lt⟩
    rw [Complex.tan_arg, abs_div, abs_of_pos hre, div_lt_iff₀ hre] at habs
    exact ⟨hre, habs⟩
  · rintro ⟨hre, him⟩
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hpi : |Complex.arg w| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hIoo : -(Real.pi / 2) < Complex.arg w ∧ Complex.arg w < Real.pi / 2 := abs_lt.mp hpi
    have habs : |Real.tan (Complex.arg w)| < r := by
      rw [Complex.tan_arg, abs_div, abs_of_pos hre, div_lt_iff₀ hre]
      exact him
    have htan_lt : Real.tan (Complex.arg w) < r := (abs_lt.mp habs).2
    have htan_gt : -r < Real.tan (Complex.arg w) := (abs_lt.mp habs).1
    refine ⟨hw, abs_lt.mpr ⟨?_, ?_⟩⟩
    · rw [← Real.arctan_neg, ← Real.arctan_tan hIoo.1 hIoo.2]
      exact Real.arctan_lt_arctan_iff.mpr htan_gt
    · rw [← Real.arctan_tan hIoo.1 hIoo.2]
      exact Real.arctan_lt_arctan_iff.mpr htan_lt

/-- Strictly non-diagonal `2 × 2` counterexample strengthening `tridiag_sector_map_counterexample`
with `sup = ![1]` and `sub = ![-1]` (`sup k * sub k = -1 < 0`): `z = -4 + 3i` lies in
`openSectorRegion 1 (4 / 5)`, yet `(diag 1 : ℂ) - z` fails both the slope bound
`|w.im| < ((4 / 5) / diag 1) * w.re` and membership in `openSectorAngle (arctan ((4 / 5) / 4))`. -/
theorem tridiag_sector_map_strict_counterexample :
    let diag : Fin 2 → ℝ := ![1, 4]
    let sup : Fin 1 → ℝ := ![1]
    let sub : Fin 1 → ℝ := ![-1]
    let z : ℂ := -4 + 3 * Complex.I
    (∀ k, 0 < diag k) ∧ (∀ k, sup k * sub k < 0) ∧
      (0 < (4 : ℝ) / 5 ∧ (4 : ℝ) / 5 ≤ Real.pi / 2 * (∑ k : Fin 2, (diag k)⁻¹)⁻¹) ∧
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag = 1 ∧
      z ∈ openSectorRegion 1 (4 / 5) ∧
      ¬ |((diag 1 : ℂ) - z).im| < ((4 / 5) / diag 1) * ((diag 1 : ℂ) - z).re ∧
      ((diag 1 : ℂ) - z) ∉ openSectorAngle (Real.arctan (((4 : ℝ) / 5) / diag 1)) := by
  let diag : Fin 2 → ℝ := ![1, 4]
  let sup : Fin 1 → ℝ := ![1]
  let sub : Fin 1 → ℝ := ![-1]
  let z : ℂ := -4 + 3 * Complex.I
  have hbase := tridiag_sector_map_counterexample
  have hdiag : ∀ k, 0 < diag k := hbase.1
  have hoff : ∀ k, sup k * sub k < 0 := fun k ↦ by fin_cases k; norm_num [sup, sub]
  have hdelta : 0 < (4 : ℝ) / 5 ∧
      (4 : ℝ) / 5 ≤ Real.pi / 2 * (∑ k : Fin 2, (diag k)⁻¹)⁻¹ := hbase.2.2.1
  have hinf : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag = 1 := by
    refine le_antisymm (Finset.inf'_le diag (Finset.mem_univ 0)) ?_
    exact Finset.le_inf' ⟨0, Finset.mem_univ _⟩ _ fun k _ ↦ by fin_cases k <;> norm_num [diag]
  have hz_mem : z ∈ openSectorRegion 1 (4 / 5) := by
    rw [mem_openSectorRegion_iff]
    have hre : z.re = -4 := by simp [z]
    have him : z.im = 3 := by simp [z]
    rw [hre, him]
    norm_num
  have hfail : ¬ |((diag 1 : ℂ) - z).im| < ((4 / 5) / diag 1) * ((diag 1 : ℂ) - z).re := by
    intro hbad
    have hd1 : diag 1 = 4 := rfl
    have hre : ((4 : ℂ) - z).re = 8 := by simp [z]; norm_num
    have him : ((4 : ℂ) - z).im = -3 := by simp [z]
    rw [hd1, show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num, hre, him] at hbad
    norm_num at hbad
  have hfail_ang :
      ((diag 1 : ℂ) - z) ∉ openSectorAngle (Real.arctan (((4 : ℝ) / 5) / diag 1)) := by
    rw [mem_openSectorAngle_arctan_iff]
    exact fun h ↦ hfail h.2
  exact ⟨hdiag, hoff, hdelta, hinf, hz_mem, hfail, hfail_ang⟩

/-- Sharp repair of the intermediate sector-inclusion claim in angular form on `0 ≤ z.re`,
combining `tridiag_sector_map_of_re_nonneg` with `mem_openSectorAngle_arctan_iff`. -/
theorem tridiag_sector_map_repaired_angle {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} (hdiag : ∀ k, 0 < diag k) {delta : ℝ} (hdelta : 0 < delta)
    {z : ℂ} (hz_re : 0 ≤ z.re)
    (hz : z ∈ openSectorRegion (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag) delta)
    (k : Fin N) :
    ((diag k : ℂ) - z) ∈ openSectorAngle (Real.arctan (delta / diag k)) :=
  (mem_openSectorAngle_arctan_iff (delta / diag k)).mpr
    (tridiag_sector_map_of_re_nonneg hN hdiag hdelta hz_re hz k)

/-- General left-half-plane failure of the intermediate sector inclusion: whenever `μ < diag k`
and `x < 0`, choosing `y` strictly between `(δ / diag k) * (diag k - x)` and
`δ * (1 - x / μ)` gives `z = x + i y ∈ openSectorRegion μ δ` whose image `(diag k : ℂ) - z` fails
both the sector slope bound and membership in `openSectorAngle (arctan (δ / diag k))`. This
shows that the hypothesis `0 ≤ z.re` in `tridiag_sector_map_of_re_nonneg` is sharp. -/
theorem tridiag_sector_map_counterexample_of_re_neg {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} (hdiag : ∀ k, 0 < diag k) {delta : ℝ} (hdelta : 0 < delta)
    {k : Fin N} (hk : Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag < diag k)
    {x : ℝ} (hx : x < 0) :
    ∃ z ∈ openSectorRegion (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag) delta,
      z.re = x ∧
        ¬ |((diag k : ℂ) - z).im| < (delta / diag k) * ((diag k : ℂ) - z).re ∧
        ((diag k : ℂ) - z) ∉ openSectorAngle (Real.arctan (delta / diag k)) := by
  let mu := Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag
  have hmu_pos : 0 < mu := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hdiag j
  have hdk_pos : 0 < diag k := hdiag k
  let a : ℝ := (delta / diag k) * (diag k - x)
  let b : ℝ := delta * (1 - x / mu)
  have ha_pos : 0 < a := by
    have hsub : 0 < diag k - x := by linarith
    exact mul_pos (div_pos hdelta hdk_pos) hsub
  have hab : a < b := by
    have hdiff : b - a = delta * (-x) * (mu⁻¹ - (diag k)⁻¹) := by
      dsimp only [a, b]
      field_simp [hmu_pos.ne', hdk_pos.ne']
      ring
    have hinv : (diag k)⁻¹ < mu⁻¹ := inv_strictAnti₀ hmu_pos hk
    have hpos : 0 < delta * (-x) * (mu⁻¹ - (diag k)⁻¹) :=
      mul_pos (mul_pos hdelta (neg_pos.mpr hx)) (sub_pos.mpr hinv)
    linarith
  let y : ℝ := (a + b) / 2
  have hy_pos : 0 < y := by dsimp only [y]; linarith
  have hya : a < y := by dsimp only [y]; linarith
  have hyb : y < b := by dsimp only [y]; linarith
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hfail : ¬ |((diag k : ℂ) - z).im| < (delta / diag k) * ((diag k : ℂ) - z).re := by
    have hw_re : ((diag k : ℂ) - z).re = diag k - x := by simp [z]
    have hw_im : ((diag k : ℂ) - z).im = -y := by simp [z]
    rw [hw_re, hw_im, abs_neg, abs_of_pos hy_pos]
    exact not_lt.mpr hya.le
  refine ⟨z, ?_, hz_re, hfail, ?_⟩
  · rw [mem_openSectorRegion_iff, hz_re, hz_im, abs_of_pos hy_pos]
    exact ⟨hx.trans hmu_pos, hyb⟩
  · rw [mem_openSectorAngle_arctan_iff]
    exact fun h ↦ hfail h.2

/-- Although the intermediate sector map fails for `z.re < 0`, the lemma's eigenvalue-avoidance
conclusion remains true for `diag = ![1, 4]`, `sup = ![1]`, `sub = ![-1]` by
`re_eigenvalue_ge_min_diag` and `tridiag_no_eigenvalue_in_sector`. -/
theorem tridiag_strict_example_lemma_holds :
    let diag : Fin 2 → ℝ := ![1, 4]
    let sup : Fin 1 → ℝ := ![1]
    let sub : Fin 1 → ℝ := ![-1]
    (∀ z : ℂ, ∀ v : Fin 2 → ℂ, v ≠ 0 →
      (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v → 1 ≤ z.re) ∧
    (∀ z ∈ openSectorRegion 1 (4 / 5),
      ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v) := by
  let diag : Fin 2 → ℝ := ![1, 4]
  let sup : Fin 1 → ℝ := ![1]
  let sub : Fin 1 → ℝ := ![-1]
  have hdiag : ∀ k, 0 < diag k := fun k ↦ by fin_cases k <;> norm_num [diag]
  have hoff : ∀ k, sup k * sub k ≤ 0 := fun k ↦ by fin_cases k; norm_num [sup, sub]
  have hsum : ∑ k : Fin 2, (diag k)⁻¹ = 5 / 4 := by
    rw [Fin.sum_univ_two]; norm_num [diag]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hdelta : 0 < (4 : ℝ) / 5 ∧
      (4 : ℝ) / 5 ≤ Real.pi / 2 * (∑ k : Fin 2, (diag k)⁻¹)⁻¹ := by
    refine ⟨by norm_num, ?_⟩
    rw [hsum]
    linarith
  have hinf : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag = 1 := by
    refine le_antisymm (Finset.inf'_le diag (Finset.mem_univ 0)) ?_
    exact Finset.le_inf' ⟨0, Finset.mem_univ _⟩ _ fun k _ ↦ by fin_cases k <;> norm_num [diag]
  refine ⟨fun z v hv0 hv ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hinf]
    exact re_eigenvalue_ge_min_diag (by norm_num) hoff hv0 hv
  · rw [← hinf] at hz
    exact tridiag_no_eigenvalue_in_sector (by norm_num) hdiag hoff hdelta hz

end Papers.arxiv_2110_06704

end
