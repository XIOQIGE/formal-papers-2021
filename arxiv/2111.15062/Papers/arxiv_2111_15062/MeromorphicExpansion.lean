module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15062.MeromorphicTools

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Pole-Locus Topology, Half-Spaces, and Block-Wise Pole Expansions

This module establishes the topological and complex-analytic infrastructure for the global
meromorphic continuation of $I_\sigma$ and $\zeta^{\mathcal{C}}$ in Section 2 of Jiangtao Li's
paper `"A continuous version of multiple zeta functions and multiple zeta values"`
(`arXiv:2111.15062v2`, `main.tex`, v2 lines 120–125 and
267–313):

1. Local hyperplane description and closedness of the chamber pole locus `sigmaTruePoleSet σ` and
   total pole locus `cmzvPoleSet r`.
2. Open convex half-spaces `sigmaHalfSpace σ N` and analytic uniqueness on convex open sets minus
   countably many complex hyperplanes.
3. Right-to-left holomorphic Taylor expansion inside each constant-`sigmaTailStart σ` block,
   yielding `exists_sigma_poleExpansion`.

The global continuations (`contMZVSimplexCont`, `contMZVCont`) and headline theorems (repaired
Proposition `\label{ac}` and Theorem `\label{cmzv}`) are proved on top of this module in
`Papers/arxiv_2111_15062/MeromorphicTheorem.lean`.

## Main declarations

- `Papers.arxiv_2111_15062.tailLinear`: affine hyperplane form
  $\sum_{j \ge a} s_j - c$.
- `Papers.arxiv_2111_15062.isClosed_sigmaTruePoleSet`,
  `Papers.arxiv_2111_15062.isClosed_cmzvPoleSet`: closedness of the chamber and total pole loci.
- `Papers.arxiv_2111_15062.sigmaHalfSpace`: open convex half-space where every chamber exponent
  has real part $> -N$.
- `Papers.arxiv_2111_15062.eqOn_of_convex_sdiff_countable_hyperplanes`,
  `Papers.arxiv_2111_15062.eqOn_sigmaHalfSpace_sdiff_poles`: complex analytic uniqueness away
  from countable hyperplane unions.
- `Papers.arxiv_2111_15062.PoleTerm`, `Papers.arxiv_2111_15062.evalPoleTerms`,
  `Papers.arxiv_2111_15062.exists_sigma_poleExpansion`: finite pole-term expansion of $I_\sigma$
  on `sigmaHalfSpace σ N`.

## Source correspondence

- Supporting lemmas for repaired Proposition `\label{ac}` (`v2 lines 267–308`) and Theorem
  `\label{cmzv}` (`v2 lines 120–125`, `310`), consumed by
  `Papers/arxiv_2111_15062/MeromorphicTheorem.lean`.

## Formalization Notes

See `Papers/arxiv_2111_15062/README.md` and `prop_ac_literal_counterexample` in
`Papers/arxiv_2111_15062/MeromorphicContinuation.lean`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Pole-Locus Topology, Half-Spaces, and Uniqueness -/

section PoleLocusAndUniqueness

/-- Affine linear form $\sum_{j \ge a} s_j - c$ defining a tail-sum pole hyperplane in
$\mathbb{C}^r$. -/
def tailLinear {r : ℕ} (a : Fin r) (c : ℤ) (s : Fin r → ℂ) : ℂ :=
  (∑ j ∈ Finset.Ici a, s j) - (c : ℂ)

/-- Definitional characterization of `tailLinear`. -/
lemma tailLinear_def {r : ℕ} (a : Fin r) (c : ℤ) (s : Fin r → ℂ) :
    tailLinear a c s = (∑ j ∈ Finset.Ici a, s j) - (c : ℂ) := by rfl

/-- Evaluation of `tailLinear` at the hyperplane parameters of `sigmaYExponent σ p s + n`. -/
lemma tailLinear_eq_sigmaYExponent_add {r : ℕ} (σ : Equiv.Perm (Fin r))
    (p : Fin r) (n : ℕ) (s : Fin r → ℂ) :
    tailLinear (sigmaTailStart σ p) ((p.1 + 1 : ℤ) - (n : ℤ)) s =
      sigmaYExponent σ p s + (n : ℂ) := by
  rw [tailLinear_def, sigmaYExponent_eq_sum_Ici]
  push_cast
  ring

/-- Every affine form `tailLinear a c` is analytic on $\mathbb{C}^r$. -/
lemma analyticAt_tailLinear {r : ℕ} (a : Fin r) (c : ℤ) (s : Fin r → ℂ) :
    AnalyticAt ℂ (tailLinear a c) s := by
  rw [show tailLinear a c = fun z ↦ (∑ j ∈ Finset.Ici a, z j) - (c : ℂ) from
    funext (tailLinear_def a c)]
  refine (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_).sub analyticAt_const
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j).analyticAt s

private lemma norm_tailSum_sub_le {r : ℕ} (a : Fin r) (s s₀ : Fin r → ℂ) :
    ‖(∑ j ∈ Finset.Ici a, s j) - ∑ j ∈ Finset.Ici a, s₀ j‖ ≤ (r : ℝ) * ‖s - s₀‖ := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ Finset.Ici a, (s j - s₀ j)‖
      ≤ ∑ j ∈ Finset.Ici a, ‖s j - s₀ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ici a, ‖s - s₀‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (s - s₀) j
    _ = ((Finset.Ici a).card : ℝ) * ‖s - s₀‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * ‖s - s₀‖ := by
        gcongr
        exact_mod_cast (Finset.Ici a).card_le_univ.trans_eq (Fintype.card_fin r)

/-- Around any $s_0 \in \mathbb{C}^r$, `sigmaTruePoleSet σ` coincides locally with the finite
union of hyperplanes `sigmaPoleHyperplanesAt σ s₀` passing through $s_0$. -/
lemma exists_ball_sigmaTruePoleSet_iff {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s₀ : Fin r → ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ ball s₀ ρ,
      (s ∈ sigmaTruePoleSet σ ↔
        ∃ h ∈ sigmaPoleHyperplanesAt σ s₀, tailLinear h.1 h.2 s = 0) := by
  let M : ℕ :=
    Finset.univ.fold max 0 fun p : Fin r ↦
      Nat.floor (max 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1)) + 1
  have hM_ge : ∀ p : Fin r,
      -(sigmaYExponent σ p s₀).re + (r : ℝ) + 1 < (M : ℝ) := fun p ↦ by
    have hle : Nat.floor (max 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1)) + 1 ≤ M :=
      (Finset.le_fold_max (s := (Finset.univ : Finset (Fin r))) (b := 0)
        (f := fun q : Fin r ↦
          Nat.floor (max 0 (-(sigmaYExponent σ q s₀).re + (r : ℝ) + 1)) + 1) _).mpr
        (Or.inr ⟨p, Finset.mem_univ p, le_rfl⟩)
    have hlt : max 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1) <
        ((Nat.floor (max 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have hcast :
        ((Nat.floor (max 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1)) + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr hle
    linarith [le_max_right 0 (-(sigmaYExponent σ p s₀).re + (r : ℝ) + 1)]
  let badPairs : Finset (Fin r × ℕ) :=
    (Finset.univ ×ˢ Finset.range M).filter fun pn ↦ sigmaYExponent σ pn.1 s₀ + (pn.2 : ℂ) ≠ 0
  let ρ : ℝ :=
    badPairs.fold min 1 fun pn ↦
      ‖sigmaYExponent σ pn.1 s₀ + (pn.2 : ℂ)‖ / ((r : ℝ) + 1)
  have hρ_le_one : ρ ≤ 1 :=
    (Finset.fold_min_le (s := badPairs) (b := (1 : ℝ))
      (f := fun pn : Fin r × ℕ ↦ ‖sigmaYExponent σ pn.1 s₀ + (pn.2 : ℂ)‖ / ((r : ℝ) + 1)) 1).mpr
      (Or.inl le_rfl)
  have hρ_pos : 0 < ρ := by
    rw [show ρ = badPairs.fold min 1
        (fun pn ↦ ‖sigmaYExponent σ pn.1 s₀ + (pn.2 : ℂ)‖ / ((r : ℝ) + 1)) from rfl,
      Finset.lt_fold_min]
    refine ⟨zero_lt_one, fun pn hpn ↦ ?_⟩
    exact div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hpn).2) (by positivity)
  have hρ_le_pair : ∀ pn ∈ badPairs,
      ρ ≤ ‖sigmaYExponent σ pn.1 s₀ + (pn.2 : ℂ)‖ / ((r : ℝ) + 1) := fun pn hpn ↦
    (Finset.fold_min_le (s := badPairs) (b := (1 : ℝ))
      (f := fun q : Fin r × ℕ ↦ ‖sigmaYExponent σ q.1 s₀ + (q.2 : ℂ)‖ / ((r : ℝ) + 1)) _).mpr
      (Or.inr ⟨pn, hpn, le_rfl⟩)
  refine ⟨ρ, hρ_pos, fun s hs ↦ ⟨fun hmem ↦ ?_, fun ⟨h, hh, hzero⟩ ↦ ?_⟩⟩
  · rcases mem_sigmaTruePoleSet_iff.mp hmem with ⟨p, n, hpn⟩
    have hdist : ‖s - s₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hdiff_le :
        ‖(sigmaYExponent σ p s + (n : ℂ)) - (sigmaYExponent σ p s₀ + (n : ℂ))‖ ≤
          (r : ℝ) * ‖s - s₀‖ := by
      have heq : (sigmaYExponent σ p s + (n : ℂ)) - (sigmaYExponent σ p s₀ + (n : ℂ)) =
          (∑ j ∈ Finset.Ici (sigmaTailStart σ p), s j) -
            ∑ j ∈ Finset.Ici (sigmaTailStart σ p), s₀ j := by
        rw [sigmaYExponent_eq_sum_Ici, sigmaYExponent_eq_sum_Ici]; ring
      rw [heq]
      exact norm_tailSum_sub_le (sigmaTailStart σ p) s s₀
    have hn_lt : n < M := by
      have hre_diff :
          |(sigmaYExponent σ p s).re - (sigmaYExponent σ p s₀).re| ≤ (r : ℝ) * ‖s - s₀‖ := by
        have h1 := Complex.abs_re_le_norm
          ((sigmaYExponent σ p s + (n : ℂ)) - (sigmaYExponent σ p s₀ + (n : ℂ)))
        have hsub_eq :
            (sigmaYExponent σ p s + (n : ℂ) - (sigmaYExponent σ p s₀ + (n : ℂ))).re =
              (sigmaYExponent σ p s).re - (sigmaYExponent σ p s₀).re := by
          simp only [Complex.sub_re, Complex.add_re]
          ring
        rw [hsub_eq] at h1
        exact h1.trans hdiff_le
      have hre_zero : (sigmaYExponent σ p s).re + (n : ℝ) = 0 := by
        have := congrArg Complex.re hpn
        simpa only [Complex.add_re, Complex.natCast_re, Complex.zero_re] using this
      have hlt1 : (r : ℝ) * ‖s - s₀‖ ≤ (r : ℝ) := by
        calc (r : ℝ) * ‖s - s₀‖ ≤ (r : ℝ) * 1 := by
              gcongr; exact hdist.le.trans hρ_le_one
          _ = (r : ℝ) := mul_one _
      have hn_real : (n : ℝ) < (M : ℝ) := by
        have habs := (abs_le.mp hre_diff).1
        linarith [hM_ge p]
      exact Nat.cast_lt.mp hn_real
    have hzero₀ : sigmaYExponent σ p s₀ + (n : ℂ) = 0 := by
      by_contra hne₀
      have hmem_bad : (p, n) ∈ badPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ p,
          Finset.mem_range.mpr hn_lt⟩, hne₀⟩
      have hρ_le := hρ_le_pair (p, n) hmem_bad
      rw [hpn, zero_sub, norm_neg] at hdiff_le
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hlt_norm : (r : ℝ) * ‖s - s₀‖ < ‖sigmaYExponent σ p s₀ + (n : ℂ)‖ := by
        have h1 : (r : ℝ) * ‖s - s₀‖ ≤ ((r : ℝ) + 1) * ‖s - s₀‖ := by
          nlinarith [norm_nonneg (s - s₀)]
        have h2 : ((r : ℝ) + 1) * ‖s - s₀‖ < ((r : ℝ) + 1) * ρ := by gcongr
        have h3 : ((r : ℝ) + 1) * ρ ≤ ‖sigmaYExponent σ p s₀ + (n : ℂ)‖ := by
          have := mul_le_mul_of_nonneg_left hρ_le hr1_pos.le
          rwa [mul_div_cancel₀ _ hr1_pos.ne'] at this
        linarith
      linarith
    refine ⟨(sigmaTailStart σ p, (p.1 + 1 : ℤ) - (n : ℤ)), ?_, ?_⟩
    · refine mem_sigmaPoleHyperplanesAt_iff.mpr ⟨⟨p, n, rfl, rfl⟩, ?_⟩
      have := tailLinear_eq_sigmaYExponent_add σ p n s₀
      rw [hzero₀, tailLinear_def] at this
      exact sub_eq_zero.mp this
    · rw [tailLinear_eq_sigmaYExponent_add, hpn]
  · rcases mem_sigmaPoleHyperplanesAt_iff.mp hh with ⟨⟨p, n, hp1, hp2⟩, _⟩
    refine mem_sigmaTruePoleSet_iff.mpr ⟨p, n, ?_⟩
    rw [← tailLinear_eq_sigmaYExponent_add σ p n s, hp1, hp2]
    exact hzero

/-- The true chamber pole locus `sigmaTruePoleSet σ` is closed in $\mathbb{C}^r$. -/
theorem isClosed_sigmaTruePoleSet {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    IsClosed (sigmaTruePoleSet σ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro s₀ hs₀
  obtain ⟨ρ, hρ_pos, hiff⟩ := exists_ball_sigmaTruePoleSet_iff σ s₀
  refine ⟨ρ, hρ_pos, fun s hs hmem ↦ ?_⟩
  rcases (hiff s hs).mp hmem with ⟨h, hh, _⟩
  rcases mem_sigmaPoleHyperplanesAt_iff.mp hh with ⟨⟨p, n, hp1, hp2⟩, hsum⟩
  apply hs₀
  refine mem_sigmaTruePoleSet_iff.mpr ⟨p, n, ?_⟩
  rw [← tailLinear_eq_sigmaYExponent_add σ p n s₀, hp1, hp2, tailLinear_def, hsum, sub_self]

private lemma exists_ball_cmzvPoleSet_iff {r : ℕ} (s₀ : Fin r → ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ ball s₀ ρ,
      (s ∈ cmzvPoleSet r ↔
        ∃ h ∈ cmzvPoleHyperplanesAt s₀, tailLinear h.1 h.2 s = 0) := by
  let M : ℕ :=
    Finset.univ.fold max 0 fun a : Fin r ↦
      Nat.floor (max 0 (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1)) + 1
  have hM_ge : ∀ a : Fin r,
      ((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1 < (M : ℝ) := fun a ↦ by
    have hle :
        Nat.floor (max 0 (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1)) + 1
          ≤ M :=
      (Finset.le_fold_max (s := (Finset.univ : Finset (Fin r))) (b := 0)
        (f := fun q : Fin r ↦ Nat.floor (max 0
          (((r - q.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici q, (s₀ j).re) + (r : ℝ) + 1)) + 1) _).mpr
        (Or.inr ⟨a, Finset.mem_univ a, le_rfl⟩)
    have hlt : max 0 (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1) <
        ((Nat.floor (max 0
          (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have hcast :
        ((Nat.floor (max 0
          (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1)) + 1 : ℕ) : ℝ) ≤
        (M : ℝ) := Nat.cast_le.mpr hle
    linarith [le_max_right 0 (((r - a.1 : ℕ) : ℝ) - (∑ j ∈ Finset.Ici a, (s₀ j).re) + (r : ℝ) + 1)]
  let f : Fin r × ℕ → (Fin r → ℂ) → ℂ := fun an s ↦
    tailLinear an.1 (((r - an.1.1 : ℕ) : ℤ) - (an.2 : ℤ)) s
  let badPairs : Finset (Fin r × ℕ) :=
    (Finset.univ ×ˢ Finset.range M).filter fun an ↦ f an s₀ ≠ 0
  let ρ : ℝ := badPairs.fold min 1 fun an ↦ ‖f an s₀‖ / ((r : ℝ) + 1)
  have hρ_le_one : ρ ≤ 1 :=
    (Finset.fold_min_le (s := badPairs) (b := (1 : ℝ))
      (f := fun an : Fin r × ℕ ↦ ‖f an s₀‖ / ((r : ℝ) + 1)) 1).mpr (Or.inl le_rfl)
  have hρ_pos : 0 < ρ := by
    rw [show ρ = badPairs.fold min 1 (fun an ↦ ‖f an s₀‖ / ((r : ℝ) + 1)) from rfl,
      Finset.lt_fold_min]
    refine ⟨zero_lt_one, fun an han ↦ ?_⟩
    exact div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp han).2) (by positivity)
  have hρ_le_pair : ∀ an ∈ badPairs, ρ ≤ ‖f an s₀‖ / ((r : ℝ) + 1) := fun an han ↦
    (Finset.fold_min_le (s := badPairs) (b := (1 : ℝ))
      (f := fun q : Fin r × ℕ ↦ ‖f q s₀‖ / ((r : ℝ) + 1)) _).mpr (Or.inr ⟨an, han, le_rfl⟩)
  refine ⟨ρ, hρ_pos, fun s hs ↦ ⟨fun hmem ↦ ?_, fun ⟨h, hh, hzero⟩ ↦ ?_⟩⟩
  · rcases mem_cmzvPoleSet_iff.mp hmem with ⟨a, n, han⟩
    have hdist : ‖s - s₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hfs_zero : f (a, n) s = 0 := by
      simp only [f, tailLinear_def, han]; push_cast; ring
    have hdiff_le : ‖f (a, n) s - f (a, n) s₀‖ ≤ (r : ℝ) * ‖s - s₀‖ := by
      have heq : f (a, n) s - f (a, n) s₀ =
          (∑ j ∈ Finset.Ici a, s j) - ∑ j ∈ Finset.Ici a, s₀ j := by
        simp only [f, tailLinear_def]; ring
      rw [heq]
      exact norm_tailSum_sub_le a s s₀
    have hn_lt : n < M := by
      have hre_diff :
          |(∑ j ∈ Finset.Ici a, (s j).re) - ∑ j ∈ Finset.Ici a, (s₀ j).re| ≤
            (r : ℝ) * ‖s - s₀‖ := by
        have h1 := Complex.abs_re_le_norm ((∑ j ∈ Finset.Ici a, s j) - ∑ j ∈ Finset.Ici a, s₀ j)
        simp only [Complex.sub_re, Complex.re_sum] at h1
        exact h1.trans (norm_tailSum_sub_le a s s₀)
      have hre_eq : ∑ j ∈ Finset.Ici a, (s j).re = ((r - a.1 : ℕ) : ℝ) - (n : ℝ) := by
        have := congrArg Complex.re han
        simpa only [Complex.re_sum, Complex.sub_re, Complex.natCast_re] using this
      have hlt1 : (r : ℝ) * ‖s - s₀‖ ≤ (r : ℝ) := by
        calc (r : ℝ) * ‖s - s₀‖ ≤ (r : ℝ) * 1 := by gcongr; exact hdist.le.trans hρ_le_one
          _ = (r : ℝ) := mul_one _
      have hn_real : (n : ℝ) < (M : ℝ) := by
        have habs := (abs_le.mp hre_diff).1
        linarith [hM_ge a]
      exact Nat.cast_lt.mp hn_real
    have hzero₀ : f (a, n) s₀ = 0 := by
      by_contra hne₀
      have hmem_bad : (a, n) ∈ badPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a,
          Finset.mem_range.mpr hn_lt⟩, hne₀⟩
      have hρ_le := hρ_le_pair (a, n) hmem_bad
      rw [hfs_zero, zero_sub, norm_neg] at hdiff_le
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hlt_norm : (r : ℝ) * ‖s - s₀‖ < ‖f (a, n) s₀‖ := by
        have h1 : (r : ℝ) * ‖s - s₀‖ ≤ ((r : ℝ) + 1) * ‖s - s₀‖ := by
          nlinarith [norm_nonneg (s - s₀)]
        have h2 : ((r : ℝ) + 1) * ‖s - s₀‖ < ((r : ℝ) + 1) * ρ := by gcongr
        have h3 : ((r : ℝ) + 1) * ρ ≤ ‖f (a, n) s₀‖ := by
          have := mul_le_mul_of_nonneg_left hρ_le hr1_pos.le
          rwa [mul_div_cancel₀ _ hr1_pos.ne'] at this
        linarith
      linarith
    refine ⟨(a, ((r - a.1 : ℕ) : ℤ) - (n : ℤ)), ?_, hfs_zero⟩
    refine mem_cmzvPoleHyperplanesAt_iff.mpr ⟨⟨n, rfl⟩, ?_⟩
    exact sub_eq_zero.mp hzero₀
  · rcases mem_cmzvPoleHyperplanesAt_iff.mp hh with ⟨⟨n, hn⟩, _⟩
    refine mem_cmzvPoleSet_iff.mpr ⟨h.1, n, ?_⟩
    rw [tailLinear_def, ← hn] at hzero
    push_cast at hzero
    exact sub_eq_zero.mp hzero

/-- The total pole locus `cmzvPoleSet r` of $\zeta^{\mathcal{C}}$ is closed in $\mathbb{C}^r$. -/
theorem isClosed_cmzvPoleSet (r : ℕ) : IsClosed (cmzvPoleSet r) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro s₀ hs₀
  obtain ⟨ρ, hρ_pos, hiff⟩ := exists_ball_cmzvPoleSet_iff s₀
  refine ⟨ρ, hρ_pos, fun s hs hmem ↦ ?_⟩
  rcases (hiff s hs).mp hmem with ⟨h, hh, _⟩
  rcases mem_cmzvPoleHyperplanesAt_iff.mp hh with ⟨⟨n, hn⟩, hsum⟩
  apply hs₀
  refine mem_cmzvPoleSet_iff.mpr ⟨h.1, n, ?_⟩
  rw [hsum, ← hn]; push_cast; rfl

/-- Open half-space where every chamber exponent $\alpha_p(s)$ satisfies
$\mathrm{Re}(\alpha_p(s)) > -N$. -/
def sigmaHalfSpace {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ p : Fin r, -(N : ℝ) < (sigmaYExponent σ p s).re}

/-- Membership characterization for `sigmaHalfSpace`. -/
@[simp]
lemma mem_sigmaHalfSpace_iff {r : ℕ} {σ : Equiv.Perm (Fin r)} {N : ℕ} {s : Fin r → ℂ} :
    s ∈ sigmaHalfSpace σ N ↔ ∀ p : Fin r, -(N : ℝ) < (sigmaYExponent σ p s).re :=
  Iff.rfl

/-- `sigmaHalfSpace σ N` is open in $\mathbb{C}^r$. -/
lemma isOpen_sigmaHalfSpace {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    IsOpen (sigmaHalfSpace σ N) := by
  have heq : sigmaHalfSpace σ N =
      ⋂ p : Fin r, {s : Fin r → ℂ | -(N : ℝ) < (sigmaYExponent σ p s).re} := by ext s; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const ?_
  have hc : Continuous (fun s : Fin r → ℂ ↦ (sigmaYExponent σ p s).re) := by
    have : (fun s : Fin r → ℂ ↦ (sigmaYExponent σ p s).re) =
        fun s ↦ (∑ j ∈ Finset.Ici (sigmaTailStart σ p), (s j).re) - ((p.1 + 1 : ℕ) : ℝ) := by
      ext s; rw [sigmaYExponent_eq_sum_Ici]; simp [Complex.re_sum]
    rw [this]; fun_prop
  exact hc

/-- `sigmaHalfSpace σ N` is convex in $\mathbb{C}^r$. -/
lemma convex_sigmaHalfSpace {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    Convex ℝ (sigmaHalfSpace σ N) := by
  intro x hx y hy a b ha hb hab p
  have hlin : (sigmaYExponent σ p (a • x + b • y)).re =
      a * (sigmaYExponent σ p x).re + b * (sigmaYExponent σ p y).re := by
    rw [sigmaYExponent_eq_sum_Ici, sigmaYExponent_eq_sum_Ici, sigmaYExponent_eq_sum_Ici]
    simp only [Complex.sub_re, Complex.re_sum, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linear_combination ((p.1 + 1 : ℕ) : ℝ) * hab
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith [hy p]
  · have hmul1 : a * (-(N : ℝ)) < a * (sigmaYExponent σ p x).re :=
      mul_lt_mul_of_pos_left (hx p) ha_pos
    have hmul2 : b * (-(N : ℝ)) ≤ b * (sigmaYExponent σ p y).re :=
      mul_le_mul_of_nonneg_left (hy p).le hb
    have hsum : a * (-(N : ℝ)) + b * (-(N : ℝ)) = -(N : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith

/-- The convergence region is contained in every `sigmaHalfSpace σ N`. -/
lemma cmzvConvRegion_subset_sigmaHalfSpace {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    cmzvConvRegion r ⊆ sigmaHalfSpace σ N := fun s hs p ↦ by
  have hpos := sigmaYExponent_re_pos_of_mem_cmzvConvRegion σ p hs
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- The convergence region is disjoint from `sigmaTruePoleSet σ`. -/
lemma cmzvConvRegion_disjoint_sigmaTruePoleSet {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Disjoint (cmzvConvRegion r) (sigmaTruePoleSet σ) := by
  rw [Set.disjoint_left]
  intro s hs hmem
  rcases mem_sigmaTruePoleSet_iff.mp hmem with ⟨p, n, hpn⟩
  have hpos := sigmaYExponent_re_pos_of_mem_cmzvConvRegion σ p hs
  have hre := congrArg Complex.re hpn
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The constant vector `(2, …, 2)` lies in `cmzvConvRegion r`. -/
lemma two_mem_cmzvConvRegion (r : ℕ) :
    (fun _ : Fin r ↦ (2 : ℂ)) ∈ cmzvConvRegion r := by
  refine mem_cmzvConvRegion_iff.mpr fun i ↦ ?_
  simp only [Complex.re_ofNat, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((r - i.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt i.isLt
  linarith

private lemma convex_thickening_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (ρ : ℝ) : Convex ℝ (Metric.thickening ρ S) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_thickening_iff] at hx hy ⊢
  rcases hx with ⟨x', hx', hdx⟩
  rcases hy with ⟨y', hy', hdy⟩
  refine ⟨a • x' + b • y', hS hx' hy' ha hb hab, ?_⟩
  rw [dist_eq_norm] at hdx hdy ⊢
  have hsub : (a • x + b • y) - (a • x' + b • y') = a • (x - x') + b • (y - y') := by
    module
  rw [hsub]
  calc ‖a • (x - x') + b • (y - y')‖
      ≤ ‖a • (x - x')‖ + ‖b • (y - y')‖ := norm_add_le _ _
    _ = a * ‖x - x'‖ + b * ‖y - y'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ρ + b * ρ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · have h1 : a * ‖x - x'‖ < a * ρ := mul_lt_mul_of_pos_left hdx ha_pos
          have h2 : b * ‖y - y'‖ ≤ b * ρ := mul_le_mul_of_nonneg_left hdy.le hb
          linarith
    _ = ρ := by rw [← add_mul, hab, one_mul]

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

/-- Complex analytic uniqueness on a convex open set $U \subseteq \mathbb{C}^r$ minus a closed set
$P$ meeting every complex line through a point of $P^c$ in at most countably many points. -/
lemma eqOn_of_convex_sdiff_countable_hyperplanes {r : ℕ}
    {U P : Set (Fin r → ℂ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hP_closed : IsClosed P)
    (hP_line : ∀ x y : Fin r → ℂ, x ∉ P →
      ({z : ℂ | x + z • (y - x) ∈ P}).Countable)
    {f₁ f₂ : (Fin r → ℂ) → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (U \ P)) (hf₂ : AnalyticOnNhd ℂ f₂ (U \ P))
    {x₀ : Fin r → ℂ} (hx₀ : x₀ ∈ U \ P) (heq : f₁ =ᶠ[𝓝 x₀] f₂) :
    Set.EqOn f₁ f₂ (U \ P) := by
  intro y hy
  let γ : ℂ → (Fin r → ℂ) := fun z ↦ x₀ + z • (y - x₀)
  have hγ_an : ∀ z : ℂ, AnalyticAt ℂ γ z := fun z ↦
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hU_pre_open : IsOpen (γ ⁻¹' U) := hU_open.preimage hγ_cont
  have hseg01 : (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ⊆ γ ⁻¹' U := by
    rintro _ ⟨t, ht, rfl⟩
    change x₀ + (t : ℂ) • (y - x₀) ∈ U
    have heq_comb : x₀ + (t : ℂ) • (y - x₀) = (1 - t) • x₀ + t • y := by
      ext j; simp [Complex.real_smul]; ring
    rw [heq_comb]
    exact hU_conv hx₀.1 hy.1 (by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨η, hη_pos, hthick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hU_pre_open hseg01
  let B : Set ℂ := γ ⁻¹' P
  have hB_count : B.Countable := hP_line x₀ y hx₀.2
  have h0_not_B : (0 : ℂ) ∉ B := by simpa [B, γ] using hx₀.2
  have h1_not_B : (1 : ℂ) ∉ B := by simpa [B, γ] using hy.2
  let badU : Set ℝ :=
    ((fun z : ℂ ↦ z.im / (2 * z.re)) '' B) ∪ ((fun z : ℂ ↦ z.im / (2 * (1 - z.re))) '' B)
  have hbadU_count : badU.Countable := (hB_count.image _).union (hB_count.image _)
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) (η / 2)).Countable := by
    intro hc
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) (η / 2)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_Ioo_real (half_pos hη_pos)] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hex_u : ∃ u ∈ Set.Ioo (0 : ℝ) (η / 2), u ∉ badU := by
    by_contra hall
    push Not at hall
    exact hIoo_uncount (hbadU_count.mono hall)
  obtain ⟨u, hu, hu_not_bad⟩ := hex_u
  let m : ℂ := ⟨1 / 2, u⟩
  have hseg1_sub : segment ℝ (0 : ℂ) m ⊆ γ ⁻¹' (U \ P) := by
    intro z hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hz_eq : a • (0 : ℂ) + b • m = ⟨b / 2, b * u⟩ := by
      apply Complex.ext <;> simp [m, Complex.real_smul]; ring
    refine ⟨?_, ?_⟩
    · refine hthick ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨((b / 2 : ℝ) : ℂ), ⟨b / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hz_eq, dist_eq_norm]
      have hdiff : (⟨b / 2, b * u⟩ : ℂ) - ((b / 2 : ℝ) : ℂ) = (b * u : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hb hu.1.le)]
      nlinarith [hu.2]
    · intro hmemB
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb with rfl | hpos
        · exfalso
          have h0B : (0 : ℂ) ∈ B := by simpa [B] using hmemB
          exact h0_not_B h0B
        · exact hpos
      apply hu_not_bad
      refine Or.inl ⟨a • (0 : ℂ) + b • m, hmemB, ?_⟩
      rw [hz_eq]
      dsimp only
      field_simp [hb_pos.ne']
  have hseg2_sub : segment ℝ m (1 : ℂ) ⊆ γ ⁻¹' (U \ P) := by
    intro z hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hz_eq : a • m + b • (1 : ℂ) = ⟨1 - a / 2, a * u⟩ := by
      apply Complex.ext <;> simp [m, Complex.real_smul]; linarith
    refine ⟨?_, ?_⟩
    · refine hthick ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨((1 - a / 2 : ℝ) : ℂ), ⟨1 - a / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hz_eq, dist_eq_norm]
      have hdiff : (⟨1 - a / 2, a * u⟩ : ℂ) - ((1 - a / 2 : ℝ) : ℂ) = (a * u : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ha hu.1.le)]
      nlinarith [hu.2]
    · intro hmemB
      have ha_pos : 0 < a := by
        rcases eq_or_lt_of_le ha with rfl | hpos
        · have hb1 : b = 1 := by linarith
          subst hb1
          exfalso
          have h1B : (1 : ℂ) ∈ B := by simpa [B] using hmemB
          exact h1_not_B h1B
        · exact hpos
      apply hu_not_bad
      refine Or.inr ⟨a • m + b • (1 : ℂ), hmemB, ?_⟩
      rw [hz_eq]
      dsimp only
      have hsub : 1 - (1 - a / 2) = a / 2 := by ring
      rw [hsub]
      field_simp [ha_pos.ne']
  have hopen_pre : IsOpen (γ ⁻¹' (U \ P)) := (hU_open.sdiff hP_closed).preimage hγ_cont
  obtain ⟨ρ₁, hρ₁_pos, hT₁⟩ :=
    (isCompact_segment_complex (0 : ℂ) m).exists_thickening_subset_open hopen_pre hseg1_sub
  obtain ⟨ρ₂, hρ₂_pos, hT₂⟩ :=
    (isCompact_segment_complex m (1 : ℂ)).exists_thickening_subset_open hopen_pre hseg2_sub
  have hg₁ : AnalyticOnNhd ℂ (f₁ ∘ γ) (γ ⁻¹' (U \ P)) := fun z hz ↦ (hf₁ _ hz).comp (hγ_an z)
  have hg₂ : AnalyticOnNhd ℂ (f₂ ∘ γ) (γ ⁻¹' (U \ P)) := fun z hz ↦ (hf₂ _ hz).comp (hγ_an z)
  have heq0 : (f₁ ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (f₂ ∘ γ) := by
    have hγ0 : γ 0 = x₀ := by simp [γ]
    exact (hγ_cont.continuousAt.tendsto.eventually (hγ0 ▸ heq))
  have hT₁_eq : Set.EqOn (f₁ ∘ γ) (f₂ ∘ γ) (Metric.thickening ρ₁ (segment ℝ (0 : ℂ) m)) :=
    (hg₁.mono hT₁).eqOn_of_preconnected_of_eventuallyEq (hg₂.mono hT₁)
      (convex_thickening_of_convex (convex_segment _ _) ρ₁).isPreconnected
      (Metric.self_subset_thickening hρ₁_pos _ (left_mem_segment ℝ (0 : ℂ) m)) heq0
  have heqm : (f₁ ∘ γ) =ᶠ[𝓝 m] (f₂ ∘ γ) := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hρ₁_pos _ (right_mem_segment ℝ (0 : ℂ) m))] with z hz
    exact hT₁_eq hz
  have hT₂_eq : Set.EqOn (f₁ ∘ γ) (f₂ ∘ γ) (Metric.thickening ρ₂ (segment ℝ m (1 : ℂ))) :=
    (hg₁.mono hT₂).eqOn_of_preconnected_of_eventuallyEq (hg₂.mono hT₂)
      (convex_thickening_of_convex (convex_segment _ _) ρ₂).isPreconnected
      (Metric.self_subset_thickening hρ₂_pos _ (left_mem_segment ℝ m (1 : ℂ))) heqm
  have h1_eq := hT₂_eq (Metric.self_subset_thickening hρ₂_pos _ (right_mem_segment ℝ m (1 : ℂ)))
  simpa [γ] using h1_eq

private lemma line_inter_sigmaTruePoleSet_countable {r : ℕ} (σ : Equiv.Perm (Fin r))
    (x y : Fin r → ℂ) (hx : x ∉ sigmaTruePoleSet σ) :
    ({z : ℂ | x + z • (y - x) ∈ sigmaTruePoleSet σ}).Countable := by
  have heq : {z : ℂ | x + z • (y - x) ∈ sigmaTruePoleSet σ} =
      ⋃ pn : Fin r × ℕ, {z : ℂ | sigmaYExponent σ pn.1 (x + z • (y - x)) + (pn.2 : ℂ) = 0} := by
    ext z; simp [mem_sigmaTruePoleSet_iff]
  rw [heq]
  refine Set.countable_iUnion fun ⟨p, n⟩ ↦ ?_
  have hsub : {z : ℂ | sigmaYExponent σ p (x + z • (y - x)) + (n : ℂ) = 0} ⊆
      {(-(sigmaYExponent σ p x + (n : ℂ))) /
        ∑ j ∈ Finset.Ici (sigmaTailStart σ p), (y j - x j)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hlin : sigmaYExponent σ p (x + z • (y - x)) + (n : ℂ) =
        (sigmaYExponent σ p x + (n : ℂ)) +
          z * ∑ j ∈ Finset.Ici (sigmaTailStart σ p), (y j - x j) := by
      simp only [sigmaYExponent_eq_sum_Ici, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hlin] at hz
    have hx_ne : sigmaYExponent σ p x + (n : ℂ) ≠ 0 := fun h0 ↦
      hx (mem_sigmaTruePoleSet_iff.mpr ⟨p, n, h0⟩)
    have hcoeff_ne : ∑ j ∈ Finset.Ici (sigmaTailStart σ p), (y j - x j) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hz
      exact hx_ne hz
    rw [Set.mem_singleton_iff, eq_div_iff hcoeff_ne]
    linear_combination hz
  exact (Set.countable_singleton _).mono hsub

/-- Every complex line through a point outside `cmzvPoleSet r` intersects `cmzvPoleSet r` in at
most countably many points. -/
lemma line_inter_cmzvPoleSet_countable {r : ℕ}
    (x y : Fin r → ℂ) (hx : x ∉ cmzvPoleSet r) :
    ({z : ℂ | x + z • (y - x) ∈ cmzvPoleSet r}).Countable := by
  have heq : {z : ℂ | x + z • (y - x) ∈ cmzvPoleSet r} =
      ⋃ an : Fin r × ℕ,
        {z : ℂ | ∑ j ∈ Finset.Ici an.1, (x + z • (y - x)) j =
          ((r - an.1.1 : ℕ) : ℂ) - (an.2 : ℂ)} := by
    ext z; simp [mem_cmzvPoleSet_iff]
  rw [heq]
  refine Set.countable_iUnion fun ⟨a, n⟩ ↦ ?_
  have hsub : {z : ℂ | ∑ j ∈ Finset.Ici a, (x + z • (y - x)) j =
        ((r - a.1 : ℕ) : ℂ) - (n : ℂ)} ⊆
      {(((r - a.1 : ℕ) : ℂ) - (n : ℂ) - ∑ j ∈ Finset.Ici a, x j) /
        ∑ j ∈ Finset.Ici a, (y j - x j)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hz
    have hx_ne : ∑ j ∈ Finset.Ici a, x j ≠ ((r - a.1 : ℕ) : ℂ) - (n : ℂ) := fun h0 ↦
      hx (mem_cmzvPoleSet_iff.mpr ⟨a, n, h0⟩)
    have hcoeff_ne : ∑ j ∈ Finset.Ici a, (y j - x j) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hz
      exact hx_ne hz
    rw [Set.mem_singleton_iff, eq_div_iff hcoeff_ne]
    linear_combination hz
  exact (Set.countable_singleton _).mono hsub

/-- Two holomorphic functions on `sigmaHalfSpace σ N \ sigmaTruePoleSet σ` agreeing on
`cmzvConvRegion r` agree everywhere on `sigmaHalfSpace σ N \ sigmaTruePoleSet σ`. -/
lemma eqOn_sigmaHalfSpace_sdiff_poles {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    {f₁ f₂ : (Fin r → ℂ) → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (sigmaHalfSpace σ N \ sigmaTruePoleSet σ))
    (hf₂ : AnalyticOnNhd ℂ f₂ (sigmaHalfSpace σ N \ sigmaTruePoleSet σ))
    (hconv : Set.EqOn f₁ f₂ (cmzvConvRegion r)) :
    Set.EqOn f₁ f₂ (sigmaHalfSpace σ N \ sigmaTruePoleSet σ) := by
  have hx₀_conv : (fun _ : Fin r ↦ (2 : ℂ)) ∈ cmzvConvRegion r := two_mem_cmzvConvRegion r
  have hx₀ : (fun _ : Fin r ↦ (2 : ℂ)) ∈ sigmaHalfSpace σ N \ sigmaTruePoleSet σ :=
    ⟨cmzvConvRegion_subset_sigmaHalfSpace σ N hx₀_conv,
      Set.disjoint_left.mp (cmzvConvRegion_disjoint_sigmaTruePoleSet σ) hx₀_conv⟩
  have heq : f₁ =ᶠ[𝓝 (fun _ : Fin r ↦ (2 : ℂ))] f₂ := by
    filter_upwards [(isOpen_cmzvConvRegion r).mem_nhds hx₀_conv] with s hs
    exact hconv hs
  exact eqOn_of_convex_sdiff_countable_hyperplanes (isOpen_sigmaHalfSpace σ N)
    (convex_sigmaHalfSpace σ N) (isClosed_sigmaTruePoleSet σ)
    (line_inter_sigmaTruePoleSet_countable σ) hf₁ hf₂ hx₀ heq

end PoleLocusAndUniqueness

/-! ### 2. Block-Wise Pole-Term Expansion -/

section BlockPoleExpansion

/-- A single term in a meromorphic partial-fraction expansion with pairwise distinct simple linear
pole hyperplanes `poles` and holomorphic numerator `num`. -/
structure PoleTerm (r : ℕ) where
  /-- Finite set of simple pole hyperplane parameters `(a, c)`. -/
  poles : Finset (Fin r × ℤ)
  /-- Holomorphic numerator depending on `(s, u)`. -/
  num : (Fin r → ℂ) × (Fin r → ℂ) → ℂ

/-- Evaluates a finite sum of `PoleTerm r` expressions at `(s, u)`. -/
noncomputable def evalPoleTerms {r : ℕ} (terms : List (PoleTerm r))
    (s u : Fin r → ℂ) : ℂ :=
  (terms.map fun t ↦ t.num (s, u) * ∏ h ∈ t.poles, (tailLinear h.1 h.2 s)⁻¹).sum

/-- Definitional characterization of `evalPoleTerms`. -/
lemma evalPoleTerms_def {r : ℕ} (terms : List (PoleTerm r)) (s u : Fin r → ℂ) :
    evalPoleTerms terms s u =
      (terms.map fun t ↦ t.num (s, u) * ∏ h ∈ t.poles, (tailLinear h.1 h.2 s)⁻¹).sum := by
  rfl

private lemma evalPoleTerms_append {r : ℕ} (l₁ l₂ : List (PoleTerm r)) (s u : Fin r → ℂ) :
    evalPoleTerms (l₁ ++ l₂) s u = evalPoleTerms l₁ s u + evalPoleTerms l₂ s u := by
  simp [evalPoleTerms_def, List.map_append, List.sum_append]

private lemma evalPoleTerms_flatMap {r : ℕ} {α : Type*} (l : List α)
    (f : α → List (PoleTerm r)) (s u : Fin r → ℂ) :
    evalPoleTerms (l.flatMap f) s u = (l.map fun a ↦ evalPoleTerms (f a) s u).sum := by
  induction l with
  | nil => simp [evalPoleTerms_def]
  | cons a t ih =>
    simp only [List.flatMap_cons, evalPoleTerms_append, List.map_cons, List.sum_cons, ih]

private lemma list_mul_sum {α : Type*} [NonUnitalNonAssocSemiring α] (c : α) (l : List α) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private def blockExp {r : ℕ} (L : ℕ) (a : Fin r) (shift : ℕ) {d : ℕ}
    (j : Fin d) (s : Fin r → ℂ) : ℂ :=
  tailLinear a ((L + j.1 + 1 : ℤ) - (shift : ℤ)) s

private lemma blockExp_add_nat {r : ℕ} (L : ℕ) (a : Fin r) (shift k : ℕ) {d : ℕ}
    (j : Fin d) (s : Fin r → ℂ) :
    blockExp L a shift j s + (k : ℂ) = blockExp L a (shift + k) j s := by
  simp only [blockExp, tailLinear_def]; push_cast; ring

private lemma blockExp_re_pos_of_halfSpace {r L d : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    (hLd : L + d ≤ r) (a : Fin r)
    (ha : ∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a)
    (shift : ℕ) {s : Fin r → ℂ} (hs : s ∈ sigmaHalfSpace σ N) (j : Fin d) :
    0 < (blockExp L a (shift + (N + 1)) j s).re := by
  have hp := hs ⟨L + j.1, by omega⟩
  rw [sigmaYExponent_eq_sum_Ici, ha j] at hp
  simp only [blockExp, tailLinear_def, Complex.sub_re, Complex.re_sum, Complex.natCast_re,
    Complex.intCast_re] at hp ⊢
  push_cast at hp ⊢
  have hsh : (0 : ℝ) ≤ (shift : ℝ) := Nat.cast_nonneg shift
  linarith

private lemma blockExp_re_pos_of_conv {r L d : ℕ} (σ : Equiv.Perm (Fin r))
    (hLd : L + d ≤ r) (a : Fin r)
    (ha : ∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a)
    (shift : ℕ) {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) (j : Fin d) :
    0 < (blockExp L a shift j s).re := by
  have hp := sigmaYExponent_re_pos_of_mem_cmzvConvRegion σ ⟨L + j.1, by omega⟩ hs
  rw [sigmaYExponent_eq_sum_Ici, ha j] at hp
  simp only [blockExp, tailLinear_def, Complex.sub_re, Complex.re_sum, Complex.natCast_re,
    Complex.intCast_re] at hp ⊢
  push_cast at hp ⊢
  have hsh : (0 : ℝ) ≤ (shift : ℝ) := Nat.cast_nonneg shift
  linarith

private lemma fillBlock_last_eq_prod {r L d : ℕ} (hLd : L + (d + 1) ≤ r)
    (u : Fin r → ℂ) (y : Fin (d + 1) → ℝ) :
    fillBlock L (d + 1) u y ⟨L + d, by omega⟩ = ∏ j : Fin (d + 1), (y j : ℂ) := by
  rw [fillBlock_def]
  have hcond : L ≤ L + d ∧ L + d < L + (d + 1) := by omega
  rw [dite_eq_left hcond, Complex.ofReal_prod]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]
  omega

private lemma update_fillBlock_snoc {r L d : ℕ} (hLd : L + (d + 1) ≤ r)
    (u : Fin r → ℂ) (y' : Fin d → ℝ) (t : ℝ) :
    Function.update (fillBlock L (d + 1) u (Fin.snoc y' t)) ⟨L + d, by omega⟩ 0 =
      Function.update (fillBlock L d u y') ⟨L + d, by omega⟩ 0 := by
  ext q
  by_cases hq : q = ⟨L + d, by omega⟩
  · subst hq; simp
  · simp only [Function.update_of_ne hq, fillBlock_def]
    have hq_ne : q.1 ≠ L + d := fun h ↦ hq (Fin.ext h)
    by_cases h1 : L ≤ q.1 ∧ q.1 < L + d
    · have h2 : L ≤ q.1 ∧ q.1 < L + (d + 1) := ⟨h1.1, by omega⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      congr 1
      have hIic : Finset.Iic (⟨q.1 - L, by omega⟩ : Fin (d + 1)) =
          (Finset.Iic (⟨q.1 - L, by omega⟩ : Fin d)).map Fin.castSuccEmb := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply, Fin.le_iff_val_le_val]
        constructor
        · intro hj
          refine ⟨⟨j.1, by omega⟩, by dsimp; omega, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩
          simpa using hi
      rw [hIic, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    · have h2 : ¬ (L ≤ q.1 ∧ q.1 < L + (d + 1)) := by omega
      rw [dite_eq_right h2, dite_eq_right h1]

private lemma exists_block_poleExpansion {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (a : Fin r) :
    ∀ (d : ℕ) (hLd : L + d ≤ r),
      (∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a) →
      ∀ (shift : ℕ) (G : (Fin r → ℂ) × (Fin r → ℂ) → ℂ),
        AnalyticOnNhd ℂ G (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) →
        ∃ terms : List (PoleTerm r),
          (∀ t ∈ terms, AnalyticOnNhd ℂ t.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) ∧
          (∀ t ∈ terms, ∀ h ∈ t.poles,
            h.1 = a ∧
            (∃ (q : Fin r) (n : ℕ), L ≤ q.1 ∧ q.1 < L + d ∧
              sigmaTailStart σ q = a ∧ ((q.1 + 1 : ℤ) - (n : ℤ)) = h.2) ∧
            h.2 ≤ (L + d : ℤ) - (shift : ℤ)) ∧
          (∀ s ∈ cmzvConvRegion r, ∀ u ∈ unitCubeNhd r δ,
            (∫ y in unitCube d,
              (∏ j : Fin d, (y j : ℂ) ^ (blockExp L a shift j s - 1)) *
                G (s, fillBlock L d u y)) =
            evalPoleTerms terms s u) := by
  intro d
  induction d with
  | zero =>
    intro hLd _ shift G hG
    refine ⟨[⟨∅, G⟩], ?_, ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hG
    · intro t ht h hh; simp only [List.mem_singleton] at ht; subst ht; simp at hh
    · intro s _ u _
      have huniv : unitCube 0 = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ mem_unitCube_iff.mpr fun j ↦ Fin.elim0 j
      have hfill : ∀ y : Fin 0 → ℝ, fillBlock L 0 u y = u := fun y ↦ funext fun q ↦ by
        rw [fillBlock_def, dite_eq_right (by omega)]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hfill, huniv,
        setIntegral_const, Measure.real, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one,
        one_smul, evalPoleTerms_def, List.map_singleton, List.sum_singleton, mul_one]
  | succ d ih =>
    intro hLd ha shift G hG
    let p_last : Fin r := ⟨L + d, by omega⟩
    let G_k : ℕ → (Fin r → ℂ) × (Fin r → ℂ) → ℂ := fun k x ↦
      ((k.factorial : ℂ)⁻¹) * coordEvalZero p_last (coordPartialDeriv p_last k G) x
    have hG_k_an : ∀ k : ℕ, AnalyticOnNhd ℂ (G_k k) (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) :=
      fun k x hx ↦ analyticAt_const.mul
        (analyticOnNhd_coordEvalZero p_last hδ (analyticOnNhd_coordPartialDeriv p_last k hG) x hx)
    have hLd' : L + d ≤ r := by omega
    have ha' : ∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a := fun j ↦ ha j.castSucc
    have hsub : ∀ k : ℕ,
        ∃ terms_k : List (PoleTerm r),
          (∀ t ∈ terms_k, AnalyticOnNhd ℂ t.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) ∧
          (∀ t ∈ terms_k, ∀ h ∈ t.poles,
            h.1 = a ∧
            (∃ (q : Fin r) (n : ℕ), L ≤ q.1 ∧ q.1 < L + d ∧
              sigmaTailStart σ q = a ∧ ((q.1 + 1 : ℤ) - (n : ℤ)) = h.2) ∧
            h.2 ≤ (L + d : ℤ) - ((shift + k : ℕ) : ℤ)) ∧
          (∀ s ∈ cmzvConvRegion r, ∀ u ∈ unitCubeNhd r δ,
            (∫ y in unitCube d,
              (∏ j : Fin d, (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L d u y)) =
            evalPoleTerms terms_k s u) :=
      fun k ↦ ih hLd' ha' (shift + k) (G_k k) (hG_k_an k)
    choose terms_k htk_an htk_poles htk_eq using hsub
    let c_k : ℕ → ℤ := fun k ↦ (L + d + 1 : ℤ) - ((shift + k : ℕ) : ℤ)
    let liftTerm : ℕ → PoleTerm r → PoleTerm r := fun k t ↦
      ⟨insert (a, c_k k) t.poles, t.num⟩
    let remNum : (Fin r → ℂ) × (Fin r → ℂ) → ℂ := fun x ↦
      ∫ y in unitCube (d + 1),
        (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + (N + 1)) j x.1 - 1)) *
          coordTaylorRem p_last N G (x.1, fillBlock L (d + 1) x.2 y)
    have hrem_an : AnalyticOnNhd ℂ remNum (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) := by
      let Lα : Fin (d + 1) → (Fin r → ℂ) →L[ℂ] ℂ := fun _ ↦
        ∑ i ∈ Finset.Ici a, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i
      let cα : Fin (d + 1) → ℂ := fun j ↦
        -((((L + j.1 + 1 : ℤ) - ((shift + (N + 1) : ℕ) : ℤ) : ℤ)) : ℂ)
      refine analyticOnNhd_cubePowerIntegral (r := r) (L := L) (d := d + 1)
        (isOpen_sigmaHalfSpace σ N) hδ (Lα := Lα) (cα := cα) (fun j s ↦ ?_)
        (fun s hs j ↦ blockExp_re_pos_of_halfSpace σ N hLd a ha shift hs j)
        (analyticOnNhd_coordTaylorRem p_last N (isOpen_sigmaHalfSpace σ N) hG)
      simp only [blockExp, tailLinear_def, Lα, cα, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, sub_eq_add_neg]
    let allTerms : List (PoleTerm r) :=
      ((List.range (N + 1)).flatMap fun k ↦ (terms_k k).map (liftTerm k)) ++ [⟨∅, remNum⟩]
    refine ⟨allTerms, ?_, ?_, ?_⟩
    · intro t ht
      simp only [allTerms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_singleton] at ht
      rcases ht with ⟨k, _, t', ht', rfl⟩ | rfl
      · exact htk_an k t' ht'
      · exact hrem_an
    · intro t ht h hh
      simp only [allTerms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_singleton] at ht
      rcases ht with ⟨k, _, t', ht', rfl⟩ | rfl
      · simp only [liftTerm, Finset.mem_insert] at hh
        rcases hh with rfl | hh'
        · refine ⟨rfl, ⟨p_last, shift + k, ?_, ?_, ha (Fin.last d), ?_⟩, ?_⟩
          · dsimp only [p_last]; omega
          · dsimp only [p_last]; omega
          · dsimp only [p_last, c_k]; push_cast; ring
          · dsimp only [c_k]; omega
        · rcases htk_poles k t' ht' h hh' with ⟨ha_eq, ⟨q, n, hq1, hq2, hqa, hqn⟩, hle⟩
          refine ⟨ha_eq, ⟨q, n, hq1, by omega, hqa, hqn⟩, by omega⟩
      · simp at hh
    · intro s hs u hu
      have hsV : s ∈ sigmaHalfSpace σ N := cmzvConvRegion_subset_sigmaHalfSpace σ N hs
      have hterm_int : ∀ k : ℕ,
          IntegrableOn
            (fun y : Fin (d + 1) → ℝ ↦
              (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L (d + 1) u y))
            (unitCube (d + 1)) := fun k ↦
        integrableOn_cubePower (L := L) (x := (s, u)) hδ
          (fun j ↦ blockExp_re_pos_of_conv σ hLd a ha (shift + k) hs j)
          (hG_k_an k) ⟨hsV, hu⟩
      have hrem_int :
          IntegrableOn
            (fun y : Fin (d + 1) → ℝ ↦
              (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + (N + 1)) j s - 1)) *
                coordTaylorRem p_last N G (s, fillBlock L (d + 1) u y))
            (unitCube (d + 1)) :=
        integrableOn_cubePower (L := L) (x := (s, u)) hδ
          (fun j ↦ blockExp_re_pos_of_conv σ hLd a ha (shift + (N + 1)) hs j)
          (analyticOnNhd_coordTaylorRem p_last N (isOpen_sigmaHalfSpace σ N) hG) ⟨hsV, hu⟩
      have hpow_mul : ∀ (y : Fin (d + 1) → ℝ) (k : ℕ), y ∈ unitCube (d + 1) →
          (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a shift j s - 1)) *
            (fillBlock L (d + 1) u y p_last) ^ k =
          ∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1) := by
        intro y k hy
        rw [fillBlock_last_eq_prod hLd u y, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hy_ne : (y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((mem_unitCube_iff.mp hy) j).1.ne'
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy_ne]
        congr 1
        rw [← blockExp_add_nat]; ring
      have hpt : Set.EqOn
          (fun y : Fin (d + 1) → ℝ ↦
            (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a shift j s - 1)) *
              G (s, fillBlock L (d + 1) u y))
          (fun y : Fin (d + 1) → ℝ ↦
            (∑ k ∈ Finset.range (N + 1),
              (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L (d + 1) u y)) +
            (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + (N + 1)) j s - 1)) *
              coordTaylorRem p_last N G (s, fillBlock L (d + 1) u y))
          (unitCube (d + 1)) := fun y hy ↦ by
        dsimp only
        have hmem_x : (s, fillBlock L (d + 1) u y) ∈ sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ :=
          ⟨hsV, fillBlock_mem_unitCubeNhd hδ hu fun j ↦
            Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)⟩
        rw [coordTaylor_expansion p_last N hG hmem_x, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [G_k]
          rw [← hpow_mul y k hy]; ring
        · rw [← hpow_mul y (N + 1) hy]; ring
      have hsum_ie : ∀ S : Finset ℕ,
          IntegrableOn (fun y : Fin (d + 1) → ℝ ↦ ∑ k ∈ S,
            (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L (d + 1) u y)) (unitCube (d + 1)) ∧
          (∫ y in unitCube (d + 1), ∑ k ∈ S,
            (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L (d + 1) u y)) =
          ∑ k ∈ S, ∫ y in unitCube (d + 1),
            (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L (d + 1) u y) := fun S ↦
        Finset.induction_on S (by simp) fun k S hk ⟨ih_i, ih_e⟩ ↦ by
          simp_rw [Finset.sum_insert hk]
          exact ⟨(hterm_int k).add ih_i, by rw [integral_add (hterm_int k) ih_i, ih_e]⟩
      rw [setIntegral_congr_fun (measurableSet_unitCube (d + 1)) hpt,
        integral_add (hsum_ie _).1 hrem_int, (hsum_ie _).2]
      simp only [allTerms, evalPoleTerms_append, evalPoleTerms_flatMap]
      simp only [evalPoleTerms_def, List.map_singleton, List.sum_singleton, Finset.prod_empty,
        mul_one]
      congr 1
      have hsum_list :
          (∑ k ∈ Finset.range (N + 1),
            ∫ y in unitCube (d + 1),
              (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L (d + 1) u y)) =
          ((List.range (N + 1)).map fun k ↦
            ∫ y in unitCube (d + 1),
              (∏ j : Fin (d + 1), (y j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L (d + 1) u y)).sum := by
        rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
      rw [hsum_list]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      rw [integral_unitCube_snoc (hterm_int k)]
      have hinner : ∀ y' ∈ unitCube d,
          (∫ t in Set.Ioo (0 : ℝ) 1,
            (∏ j : Fin (d + 1),
              ((Fin.snoc (α := fun _ ↦ ℝ) y' t j : ℝ) : ℂ) ^
                (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L (d + 1) u (Fin.snoc (α := fun _ ↦ ℝ) y' t))) =
          (tailLinear a (c_k k) s)⁻¹ *
            ((∏ j : Fin d, (y' j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L d u y')) := fun y' _ ↦ by
        have hcongr_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            (∏ j : Fin (d + 1),
              ((Fin.snoc (α := fun _ ↦ ℝ) y' t j : ℝ) : ℂ) ^
                (blockExp L a (shift + k) j s - 1)) *
              G_k k (s, fillBlock L (d + 1) u (Fin.snoc (α := fun _ ↦ ℝ) y' t)) =
            ((t : ℂ) ^ (tailLinear a (c_k k) s - 1)) *
              ((∏ j : Fin d, (y' j : ℂ) ^ (blockExp L a (shift + k) j s - 1)) *
                G_k k (s, fillBlock L d u y')) := fun t _ ↦ by
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, G_k, coordEvalZero_apply]
          rw [update_fillBlock_snoc hLd u y' t]
          have hlast_exp : blockExp L a (shift + k) (Fin.last d) s = tailLinear a (c_k k) s := by
            simp [blockExp, c_k]
          rw [hlast_exp]
          have hcast_prod :
              (∏ i : Fin d, (y' i : ℂ) ^ (blockExp L a (shift + k) i.castSucc s - 1)) =
              ∏ i : Fin d, (y' i : ℂ) ^ (blockExp L a (shift + k) i s - 1) :=
            Finset.prod_congr rfl fun _ _ ↦ by simp [blockExp]
          rw [hcast_prod]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr_t, integral_mul_const]
        have hre_pos : 0 < (tailLinear a (c_k k) s).re := by
          have := blockExp_re_pos_of_conv σ hLd a ha (shift + k) hs (Fin.last d)
          simpa [blockExp, c_k] using this
        rw [(integral_Ioo_cpow_sub_one hre_pos).2]
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hinner, integral_const_mul,
        htk_eq k s hs u hu]
      simp only [evalPoleTerms_def, List.map_map, Function.comp_def, liftTerm]
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      have hnotmem : (a, c_k k) ∉ t.poles := fun hmem ↦ by
        have hle := (htk_poles k t ht (a, c_k k) hmem).2.2; dsimp only [c_k] at hle; omega
      rw [Finset.prod_insert hnotmem]; dsimp only [Function.comp_apply]; ring

private def fillPrefix {r : ℕ} (σ : Equiv.Perm (Fin r)) (n : ℕ) (hn : n ≤ r)
    (u : Fin r → ℂ) (y : Fin n → ℝ) : Fin r → ℂ :=
  fun q ↦
    if h : q.1 < n then
      ((∏ j ∈ (Finset.Iic (⟨q.1, h⟩ : Fin n)).filter
        (fun j ↦ sigmaTailStart σ ⟨j.1, by omega⟩ = sigmaTailStart σ q), y j : ℝ) : ℂ)
    else u q

private lemma fillPrefix_mem_unitCubeNhd {r n : ℕ} (σ : Equiv.Perm (Fin r)) (hn : n ≤ r)
    {δ : ℝ} (hδ : 0 < δ) {u : Fin r → ℂ} (hu : u ∈ unitCubeNhd r δ) {y : Fin n → ℝ}
    (hy : ∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1) :
    fillPrefix σ n hn u y ∈ unitCubeNhd r δ := by
  refine mem_unitCubeNhd_iff.mpr fun q ↦ ?_
  simp only [fillPrefix]
  split_ifs with h
  · exact ofReal_mem_unitIntervalNhd hδ ⟨Finset.prod_nonneg fun j _ ↦ (hy j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2)⟩
  · exact (mem_unitCubeNhd_iff.mp hu) q

private lemma continuous_fillPrefix {r n : ℕ} (σ : Equiv.Perm (Fin r)) (hn : n ≤ r)
    (u : Fin r → ℂ) : Continuous (fun y : Fin n → ℝ ↦ fillPrefix σ n hn u y) := by
  refine continuous_pi fun q ↦ ?_
  simp only [fillPrefix]
  split_ifs with h
  · exact Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun j _ ↦ continuous_apply j)
  · exact continuous_const

private lemma integrableOn_fillPrefix {r n : ℕ} (σ : Equiv.Perm (Fin r)) (hn : n ≤ r)
    {V : Set (Fin r → ℂ)} {δ : ℝ} (hδ : 0 < δ)
    {G : (Fin r → ℂ) × (Fin r → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G (V ×ˢ unitCubeNhd r δ))
    {s : Fin r → ℂ} (hsV : s ∈ V) (hs : s ∈ cmzvConvRegion r)
    {u : Fin r → ℂ} (hu : u ∈ unitCubeNhd r δ) :
    IntegrableOn
      (fun y : Fin n → ℝ ↦
        (∏ j : Fin n, (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
          G (s, fillPrefix σ n hn u y))
      (unitCube n) := by
  let cubeIcc : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hfill_c : Continuous (fun y : Fin n → ℝ ↦ (s, fillPrefix σ n hn u y)) :=
    continuous_const.prodMk (continuous_fillPrefix σ hn u)
  have hfill_m : ∀ y ∈ cubeIcc, (s, fillPrefix σ n hn u y) ∈ V ×ˢ unitCubeNhd r δ := fun y hy ↦
    ⟨hsV, fillPrefix_mem_unitCubeNhd σ hn hδ hu fun j ↦ hy j trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuousOn.comp hfill_c.continuousOn hfill_m)
  have hcpow_c : ∀ j : Fin n, ContinuousOn
      (fun y : Fin n → ℝ ↦ (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1))
      (unitCube n) := fun j y hy ↦
    (ContinuousAt.comp (f := fun p : Fin n → ℝ ↦ p j)
      (Complex.continuousAt_ofReal_cpow_const (y j) (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)
        (Or.inr ((mem_unitCube_iff.mp hy) j).1.ne'))
      ((continuous_apply j).continuousAt (x := y))).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun y : Fin n → ℝ ↦
        (∏ j : Fin n, (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
          G (s, fillPrefix σ n hn u y))
      (volume.restrict (unitCube n)) :=
    ((continuousOn_finsetProd _ fun j _ ↦ hcpow_c j).mul
      (hG.continuousOn.comp hfill_c.continuousOn fun y hy ↦
        hfill_m y fun j _ ↦
          Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j))).aestronglyMeasurable
      (measurableSet_unitCube n)
  have hdom : IntegrableOn
      (fun y : Fin n → ℝ ↦
        max M 0 * ∏ j : Fin n, y j ^ ((sigmaYExponent σ ⟨j.1, by omega⟩ s).re - 1))
      (unitCube n) :=
    (integrableOn_unitCube_prod fun j ↦
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith [sigmaYExponent_re_pos_of_mem_cmzvConvRegion σ ⟨j.1, by omega⟩ hs])).const_mul
      _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube n)] with y hy
  rw [norm_mul, norm_prod, mul_comm (max M 0)]
  have hprod_eq :
      (∏ j : Fin n, ‖(y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)‖) =
      ∏ j : Fin n, y j ^ ((sigmaYExponent σ ⟨j.1, by omega⟩ s).re - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ((mem_unitCube_iff.mp hy) j).1, Complex.sub_re,
        Complex.one_re]
  rw [hprod_eq]
  exact mul_le_mul_of_nonneg_left
    ((hM y fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)).trans (le_max_left _ _))
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg ((mem_unitCube_iff.mp hy) j).1.le _)

private lemma fillPrefix_r_eq_blockProd {r : ℕ} (σ : Equiv.Perm (Fin r))
    (u : Fin r → ℂ) (y : Fin r → ℝ) :
    fillPrefix σ r le_rfl u y = fun q ↦ (blockProd σ y q : ℂ) := by
  ext q
  simp only [fillPrefix, q.isLt, ↓reduceDIte, blockProd_def]

private def IsBlockBoundary {r : ℕ} (σ : Equiv.Perm (Fin r)) (n : ℕ) : Prop :=
  ∀ p q : Fin r, p.1 < n → n ≤ q.1 → sigmaTailStart σ q < sigmaTailStart σ p

private lemma fillPrefix_append_eq_fillBlock {r L d : ℕ} (σ : Equiv.Perm (Fin r))
    (hLd : L + d ≤ r) (hL_bd : IsBlockBoundary σ L) (a : Fin r)
    (ha : ∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a)
    (u : Fin r → ℂ) (y₁ : Fin L → ℝ) (y₂ : Fin d → ℝ) :
    fillPrefix σ (L + d) hLd u (Fin.append y₁ y₂) =
      fillBlock L d (fillPrefix σ L (by omega) u y₁) y₂ := by
  ext q
  rw [fillBlock_def]
  by_cases h1 : q.1 < L
  · have hnot : ¬ (L ≤ q.1 ∧ q.1 < L + d) := by omega
    rw [dite_eq_right hnot]
    simp only [fillPrefix, h1, show q.1 < L + d by omega, ↓reduceDIte]
    congr 1
    let emb : Fin L ↪ Fin (L + d) := ⟨Fin.castAdd d, Fin.castAdd_injective L d⟩
    have hfilt :
        (Finset.Iic (⟨q.1, by omega⟩ : Fin (L + d))).filter
          (fun j ↦ sigmaTailStart σ ⟨j.1, by omega⟩ = sigmaTailStart σ q) =
        ((Finset.Iic (⟨q.1, h1⟩ : Fin L)).filter
          (fun j ↦ sigmaTailStart σ ⟨j.1, by omega⟩ = sigmaTailStart σ q)).map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Fin.le_iff_val_le_val]
      constructor
      · rintro ⟨hj, hts⟩
        refine ⟨⟨j.1, by omega⟩, ⟨hj, hts⟩, Fin.ext rfl⟩
      · rintro ⟨i, ⟨hi, hts⟩, rfl⟩
        exact ⟨hi, hts⟩
    rw [hfilt, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [emb, Fin.append_left]
  · by_cases h2 : q.1 < L + d
    · have hcond : L ≤ q.1 ∧ q.1 < L + d := ⟨by omega, h2⟩
      rw [dite_eq_left hcond]
      simp only [fillPrefix, h2, ↓reduceDIte]
      congr 1
      have hq_a : sigmaTailStart σ q = a := by
        have := ha ⟨q.1 - L, by omega⟩
        have hqeq : (⟨L + (q.1 - L), by omega⟩ : Fin r) = q := Fin.ext (by dsimp; omega)
        rwa [hqeq] at this
      let emb : Fin d ↪ Fin (L + d) := ⟨Fin.natAdd L, Fin.natAdd_injective d L⟩
      have hfilt :
          (Finset.Iic (⟨q.1, h2⟩ : Fin (L + d))).filter
            (fun j ↦ sigmaTailStart σ ⟨j.1, by omega⟩ = sigmaTailStart σ q) =
          (Finset.Iic (⟨q.1 - L, by omega⟩ : Fin d)).map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk, Fin.le_iff_val_le_val]
        constructor
        · rintro ⟨hj, hts⟩
          have hj_ge : L ≤ j.1 := by
            by_contra hlt
            have hlt' : j.1 < L := by omega
            have hstrict := hL_bd ⟨j.1, by omega⟩ q hlt' hcond.1
            exact hstrict.ne hts.symm
          refine ⟨⟨j.1 - L, by omega⟩, by dsimp; omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨by dsimp; omega, ?_⟩
          rw [hq_a]
          exact ha i
      rw [hfilt, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [emb, Fin.append_right]
    · have hnot : ¬ (L ≤ q.1 ∧ q.1 < L + d) := by omega
      rw [dite_eq_right hnot]
      simp only [fillPrefix, h1, h2, ↓reduceDIte]

private lemma exists_prefix_poleExpansion {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) (hn : n ≤ r), IsBlockBoundary σ n →
      ∀ (G : (Fin r → ℂ) × (Fin r → ℂ) → ℂ),
        AnalyticOnNhd ℂ G (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) →
        ∃ terms : List (PoleTerm r),
          (∀ t ∈ terms, AnalyticOnNhd ℂ t.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) ∧
          (∀ t ∈ terms, ∀ h ∈ t.poles,
            ∃ (q : Fin r) (k : ℕ), q.1 < n ∧
              sigmaTailStart σ q = h.1 ∧ ((q.1 + 1 : ℤ) - (k : ℤ)) = h.2) ∧
          (∀ s ∈ cmzvConvRegion r, ∀ u ∈ unitCubeNhd r δ,
            (∫ y in unitCube n,
              (∏ j : Fin n, (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                G (s, fillPrefix σ n hn u y)) =
            evalPoleTerms terms s u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hn_bd G hG
    cases n with
    | zero =>
      refine ⟨[⟨∅, G⟩], ?_, ?_, ?_⟩
      · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hG
      · intro t ht h hh; simp only [List.mem_singleton] at ht; subst ht; simp at hh
      · intro s _ u _
        have huniv : unitCube 0 = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ mem_unitCube_iff.mpr fun j ↦ Fin.elim0 j
        have hfill : ∀ y : Fin 0 → ℝ, fillPrefix σ 0 hn u y = u := fun y ↦ funext fun q ↦ by
          simp [fillPrefix]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hfill, huniv,
          setIntegral_const, Measure.real, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one,
          one_smul, evalPoleTerms_def, List.map_singleton, List.sum_singleton, mul_one]
    | succ m =>
      let p_end : Fin r := ⟨m, by omega⟩
      let a : Fin r := sigmaTailStart σ p_end
      let blkSet : Finset (Fin r) :=
        Finset.univ.filter fun p : Fin r ↦ p.1 < m + 1 ∧ sigmaTailStart σ p = a
      have hblk_ne : blkSet.Nonempty :=
        ⟨p_end, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p_end]; omega, rfl⟩⟩
      let p_start : Fin r := blkSet.min' hblk_ne
      have hp_start_mem : p_start ∈ blkSet := Finset.min'_mem blkSet hblk_ne
      let L : ℕ := p_start.1
      let d : ℕ := m + 1 - L
      have hL_lt : L < m + 1 := (Finset.mem_filter.mp hp_start_mem).2.1
      have hLd_eq : L + d = m + 1 := by omega
      have hLd : L + d ≤ r := by omega
      have ha : ∀ j : Fin d, sigmaTailStart σ ⟨L + j.1, by omega⟩ = a := fun j ↦ by
        have hle1 : p_start ≤ ⟨L + j.1, by omega⟩ := Fin.le_iff_val_le_val.mpr (by dsimp [L]; omega)
        have hle2 : (⟨L + j.1, by omega⟩ : Fin r) ≤ p_end :=
          Fin.le_iff_val_le_val.mpr (by dsimp [p_end]; omega)
        have ha_start : sigmaTailStart σ p_start = a := (Finset.mem_filter.mp hp_start_mem).2.2
        exact le_antisymm (ha_start ▸ sigmaTailStart_antitone σ hle1)
          (sigmaTailStart_antitone σ hle2)
      have hL_bd : IsBlockBoundary σ L := fun p q hp hq ↦ by
        by_cases hq_lt : q.1 < m + 1
        · have hq_a : sigmaTailStart σ q = a := by
            have := ha ⟨q.1 - L, by omega⟩
            have hqeq : (⟨L + (q.1 - L), by omega⟩ : Fin r) = q := Fin.ext (by dsimp; omega)
            rwa [hqeq] at this
          rw [hq_a]
          have hge : a ≤ sigmaTailStart σ p :=
            sigmaTailStart_antitone σ (Fin.le_iff_val_le_val.mpr (by dsimp [p_end]; omega))
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          have hmem : p ∈ blkSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, heq.symm⟩
          have hle_start := Finset.min'_le blkSet p hmem
          exact not_le_of_gt hp (Fin.le_iff_val_le_val.mp hle_start)
        · exact hn_bd p q (by omega) (by omega)
      obtain ⟨terms₂, ht₂_an, ht₂_poles, ht₂_eq⟩ :=
        exists_block_poleExpansion σ N hδ L a d hLd ha 0 G hG
      have hleft : ∀ t₂ : PoleTerm r,
          AnalyticOnNhd ℂ t₂.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) →
          ∃ terms₁ : List (PoleTerm r),
            (∀ t₁ ∈ terms₁, AnalyticOnNhd ℂ t₁.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) ∧
            (∀ t₁ ∈ terms₁, ∀ h ∈ t₁.poles,
              ∃ (q : Fin r) (k : ℕ), q.1 < L ∧
                sigmaTailStart σ q = h.1 ∧ ((q.1 + 1 : ℤ) - (k : ℤ)) = h.2) ∧
            (∀ s ∈ cmzvConvRegion r, ∀ u ∈ unitCubeNhd r δ,
              (∫ y₁ in unitCube L,
                (∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  t₂.num (s, fillPrefix σ L (by omega) u y₁)) =
              evalPoleTerms terms₁ s u) :=
        fun t₂ ht₂ ↦ ih L hL_lt (by omega) hL_bd t₂.num ht₂
      classical
      let getLeft : PoleTerm r → List (PoleTerm r) := fun t₂ ↦
        if h : AnalyticOnNhd ℂ t₂.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) then
          (hleft t₂ h).choose
        else []
      let combined : List (PoleTerm r) :=
        terms₂.flatMap fun t₂ ↦
          (getLeft t₂).map fun t₁ ↦ ⟨t₁.poles ∪ t₂.poles, t₁.num⟩
      have hgetLeft_spec : ∀ t₂ ∈ terms₂,
          (∀ t₁ ∈ getLeft t₂, AnalyticOnNhd ℂ t₁.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) ∧
          (∀ t₁ ∈ getLeft t₂, ∀ h ∈ t₁.poles,
            ∃ (q : Fin r) (k : ℕ), q.1 < L ∧
              sigmaTailStart σ q = h.1 ∧ ((q.1 + 1 : ℤ) - (k : ℤ)) = h.2) ∧
          (∀ s ∈ cmzvConvRegion r, ∀ u ∈ unitCubeNhd r δ,
            (∫ y₁ in unitCube L,
              (∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                t₂.num (s, fillPrefix σ L (by omega) u y₁)) =
            evalPoleTerms (getLeft t₂) s u) := fun t₂ ht₂ ↦ by
        have h := ht₂_an t₂ ht₂
        simpa [getLeft, dite_eq_left h] using (hleft t₂ h).choose_spec
      refine ⟨combined, ?_, ?_, ?_⟩
      · intro t ht
        simp only [combined, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨t₂, ht₂, t₁, ht₁, rfl⟩
        exact (hgetLeft_spec t₂ ht₂).1 t₁ ht₁
      · intro t ht h hh
        simp only [combined, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨t₂, ht₂, t₁, ht₁, rfl⟩
        rcases Finset.mem_union.mp hh with hh₁ | hh₂
        · rcases (hgetLeft_spec t₂ ht₂).2.1 t₁ ht₁ h hh₁ with ⟨q, k, hq, h1, h2⟩
          exact ⟨q, k, by omega, h1, h2⟩
        · rcases (ht₂_poles t₂ ht₂ h hh₂).2.1 with ⟨q, k, _, hq2, hqa, hqk⟩
          exact ⟨q, k, by omega, hqa.trans (ht₂_poles t₂ ht₂ h hh₂).1.symm, hqk⟩
      · intro s hs u hu
        have hsV : s ∈ sigmaHalfSpace σ N := cmzvConvRegion_subset_sigmaHalfSpace σ N hs
        let e : Fin (L + d) ≃ Fin (m + 1) := finCongr hLd_eq
        let me := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) e
        have hmp : MeasurePreserving me volume volume :=
          volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) e
        have hpre : me ⁻¹' unitCube (m + 1) = unitCube (L + d) := by
          ext y
          simp only [mem_preimage, mem_unitCube_iff, me, MeasurableEquiv.coe_piCongrLeft,
            Equiv.piCongrLeft_apply]
          constructor
          · intro hy j
            simpa [Equiv.symm_apply_apply] using hy (e j)
          · intro hy j
            exact hy (e.symm j)
        have hcast_int :
            (∫ y in unitCube (m + 1),
              (∏ j : Fin (m + 1), (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                G (s, fillPrefix σ (m + 1) hn u y)) =
            ∫ y in unitCube (L + d),
              (∏ j : Fin (L + d), (y j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                G (s, fillPrefix σ (L + d) hLd u y) := by
          rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding _ (unitCube (m + 1)), hpre]
          refine setIntegral_congr_fun (measurableSet_unitCube (L + d)) fun y _ ↦ ?_
          congr 1
          · rw [← Equiv.prod_comp e]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have heval : (me y) (e j) = y j := by
              simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
            have hfin : (⟨(e j).1, by omega⟩ : Fin r) = ⟨j.1, by omega⟩ := Fin.ext rfl
            rw [heval, hfin]
          · congr 1
            refine Prod.ext rfl (funext fun q ↦ ?_)
            dsimp only [fillPrefix]
            by_cases hq : q.1 < L + d
            · have hq' : q.1 < m + 1 := by omega
              rw [dite_eq_left hq', dite_eq_left hq]; congr 1
              refine Finset.prod_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val] at hj ⊢
                exact ⟨by simpa [e] using hj.1, by simpa [e] using hj.2⟩
              · intro _ _ _ _ heq; exact e.symm.injective heq
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val] at hj
                refine ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
                  (Fin.le_iff_val_le_val.mpr (by simpa [e] using hj.1)),
                  by simpa [e] using hj.2⟩, e.symm_apply_apply j⟩
              · intro j _
                simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
            · have hq' : ¬ q.1 < m + 1 := by omega
              rw [dite_eq_right hq', dite_eq_right hq]
        rw [hcast_int]
        have hf_int := integrableOn_fillPrefix σ hLd hδ hG hsV hs hu
        have hf_split_pt : ∀ (y₁ : Fin L → ℝ) (y₂ : Fin d → ℝ),
            (∏ j : Fin (L + d),
              ((Fin.append y₁ y₂ : Fin (L + d) → ℝ) j : ℂ) ^
                (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
              G (s, fillPrefix σ (L + d) hLd u (Fin.append y₁ y₂)) =
            (∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
              ((∏ j : Fin d, (y₂ j : ℂ) ^ (blockExp L a 0 j s - 1)) *
                G (s, fillBlock L d (fillPrefix σ L (by omega) u y₁) y₂)) := fun y₁ y₂ ↦ by
          rw [Fin.prod_univ_add, fillPrefix_append_eq_fillBlock σ hLd hL_bd a ha u y₁ y₂]
          have hleft_p :
              (∏ i : Fin L,
                ((Fin.append y₁ y₂ : Fin (L + d) → ℝ) (Fin.castAdd d i) : ℂ) ^
                  (sigmaYExponent σ ⟨(Fin.castAdd d i).1, by omega⟩ s - 1)) =
              ∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [Fin.append_left]
              rfl
          have hright_p :
              (∏ i : Fin d,
                ((Fin.append y₁ y₂ : Fin (L + d) → ℝ) (Fin.natAdd L i) : ℂ) ^
                  (sigmaYExponent σ ⟨(Fin.natAdd L i).1, by omega⟩ s - 1)) =
              ∏ j : Fin d, (y₂ j : ℂ) ^ (blockExp L a 0 j s - 1) :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [Fin.append_right]
              congr 1; congr 1
              rw [sigmaYExponent_eq_sum_Ici]
              have hnat : (⟨(Fin.natAdd L j).1, by omega⟩ : Fin r) = ⟨L + j.1, by omega⟩ :=
                Fin.ext (by simp)
              rw [hnat, ha j]
              simp [blockExp, tailLinear_def]
          rw [hleft_p, hright_p]; ring
        have hf_slice : ∀ y₁ ∈ unitCube L,
            IntegrableOn
              (fun y₂ : Fin d → ℝ ↦
                (∏ j : Fin (L + d),
                  ((Fin.append y₁ y₂ : Fin (L + d) → ℝ) j : ℂ) ^
                    (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  G (s, fillPrefix σ (L + d) hLd u (Fin.append y₁ y₂)))
              (unitCube d) := fun y₁ hy₁ ↦ by
          have hu₁ : fillPrefix σ L (by omega) u y₁ ∈ unitCubeNhd r δ :=
            fillPrefix_mem_unitCubeNhd σ (by omega) hδ hu fun j ↦
              Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy₁) j)
          have hcube_int : IntegrableOn
              (fun y₂ : Fin d → ℝ ↦
                (∏ j : Fin d, (y₂ j : ℂ) ^ (blockExp L a 0 j s - 1)) *
                  G (s, fillBlock L d (fillPrefix σ L (by omega) u y₁) y₂))
              (unitCube d) :=
            integrableOn_cubePower (L := L) (d := d)
              (x := (s, fillPrefix σ L (by omega) u y₁)) hδ
              (fun j ↦ blockExp_re_pos_of_conv σ hLd a ha 0 hs j) hG ⟨hsV, hu₁⟩
          have hmul_int : IntegrableOn
              (fun y₂ : Fin d → ℝ ↦
                (∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  ((∏ j : Fin d, (y₂ j : ℂ) ^ (blockExp L a 0 j s - 1)) *
                    G (s, fillBlock L d (fillPrefix σ L (by omega) u y₁) y₂)))
              (unitCube d) :=
            hcube_int.const_mul _
          exact hmul_int.congr_fun (fun y₂ _ ↦ (hf_split_pt y₁ y₂).symm) (measurableSet_unitCube d)
        rw [integral_unitCube_add hf_int hf_slice]
        have hinner_eq : Set.EqOn
            (fun y₁ : Fin L → ℝ ↦
              ∫ y₂ in unitCube d,
                (∏ j : Fin (L + d),
                  ((Fin.append y₁ y₂ : Fin (L + d) → ℝ) j : ℂ) ^
                    (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  G (s, fillPrefix σ (L + d) hLd u (Fin.append y₁ y₂)))
            (fun y₁ : Fin L → ℝ ↦
              (terms₂.map fun t₂ ↦
                ((∏ h ∈ t₂.poles, (tailLinear h.1 h.2 s)⁻¹) *
                  ((∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                    t₂.num (s, fillPrefix σ L (by omega) u y₁)))).sum)
            (unitCube L) := fun y₁ hy₁ ↦ by
          dsimp only
          have hu₁ : fillPrefix σ L (by omega) u y₁ ∈ unitCubeNhd r δ :=
            fillPrefix_mem_unitCubeNhd σ (by omega) hδ hu fun j ↦
              Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy₁) j)
          rw [setIntegral_congr_fun (measurableSet_unitCube d) fun y₂ _ ↦ hf_split_pt y₁ y₂,
            integral_const_mul, ht₂_eq s hs _ hu₁]
          simp only [evalPoleTerms_def, list_mul_sum, List.map_map, Function.comp_def]
          congr 1
          refine List.map_congr_left fun t₂ _ ↦ by ring
        rw [setIntegral_congr_fun (measurableSet_unitCube L) hinner_eq]
        have hint_list : ∀ l : List (PoleTerm r),
            (∀ t₂ ∈ l, AnalyticOnNhd ℂ t₂.num (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ)) →
            IntegrableOn (fun y₁ : Fin L → ℝ ↦
              (l.map fun t₂ ↦ (∏ h ∈ t₂.poles, (tailLinear h.1 h.2 s)⁻¹) *
                ((∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  t₂.num (s, fillPrefix σ L (by omega) u y₁))).sum) (unitCube L) ∧
            (∫ y₁ in unitCube L,
              (l.map fun t₂ ↦ (∏ h ∈ t₂.poles, (tailLinear h.1 h.2 s)⁻¹) *
                ((∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                  t₂.num (s, fillPrefix σ L (by omega) u y₁))).sum) =
            (l.map fun t₂ ↦
              (∏ h ∈ t₂.poles, (tailLinear h.1 h.2 s)⁻¹) *
                ∫ y₁ in unitCube L,
                  (∏ j : Fin L, (y₁ j : ℂ) ^ (sigmaYExponent σ ⟨j.1, by omega⟩ s - 1)) *
                    t₂.num (s, fillPrefix σ L (by omega) u y₁)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons t₂ ts ihts =>
            intro hl
            simp only [List.map_cons, List.sum_cons]
            have ht₂_int := (integrableOn_fillPrefix σ (n := L) (by omega) hδ
              (hl t₂ List.mem_cons_self) hsV hs hu).const_mul
              (∏ h ∈ t₂.poles, (tailLinear h.1 h.2 s)⁻¹)
            have ⟨hts_i, hts_e⟩ := ihts fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
            exact ⟨ht₂_int.add hts_i, by rw [integral_add ht₂_int hts_i, integral_const_mul, hts_e]⟩
        rw [(hint_list terms₂ ht₂_an).2]
        simp only [combined, evalPoleTerms_flatMap]
        congr 1
        refine List.map_congr_left fun t₂ ht₂ ↦ ?_
        rw [(hgetLeft_spec t₂ ht₂).2.2 s hs u hu]
        simp only [evalPoleTerms_def, list_mul_sum, List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun t₁ ht₁ ↦ ?_
        have hdisj : Disjoint t₁.poles t₂.poles := by
          rw [Finset.disjoint_left]
          intro h hh₁ hh₂
          rcases (hgetLeft_spec t₂ ht₂).2.1 t₁ ht₁ h hh₁ with ⟨q, _, hqL, hq1, _⟩
          have h2a := (ht₂_poles t₂ ht₂ h hh₂).1
          have hstrict := hL_bd q ⟨L, by omega⟩ hqL le_rfl
          have hLa : sigmaTailStart σ ⟨L, by omega⟩ = a := by
            simpa using ha ⟨0, by omega⟩
          rw [hLa] at hstrict
          exact hstrict.ne (h2a.symm.trans hq1.symm)
        rw [Finset.prod_union hdisj]
        ring

/-- Every permutation-chamber integral $I_\sigma$ admits a finite pole-term expansion on
`sigmaHalfSpace σ N` with holomorphic numerators and pairwise distinct simple linear pole factors
lying inside `sigmaTruePoleSet σ`. -/
lemma exists_sigma_poleExpansion {r : ℕ} (σ : Equiv.Perm (Fin r)) (N : ℕ) :
    ∃ terms : List (PoleTerm r),
      (∀ t ∈ terms, AnalyticOnNhd ℂ (fun s ↦ t.num (s, 0)) (sigmaHalfSpace σ N)) ∧
      (∀ t ∈ terms, ∀ h ∈ t.poles,
        ∃ (q : Fin r) (k : ℕ), sigmaTailStart σ q = h.1 ∧ ((q.1 + 1 : ℤ) - (k : ℤ)) = h.2) ∧
      (∀ s ∈ cmzvConvRegion r, contMZVSimplexIntegral σ s = evalPoleTerms terms s 0) := by
  obtain ⟨δ, hδ, hphi_an⟩ := exists_delta_blockPhi_analytic σ
  have hphi_half : AnalyticOnNhd ℂ (blockPhi σ) (sigmaHalfSpace σ N ×ˢ unitCubeNhd r δ) :=
    hphi_an.mono fun x hx ↦ ⟨trivial, hx.2⟩
  have hr_bd : IsBlockBoundary σ r := fun _ q _ hq ↦ (not_le_of_gt q.isLt hq).elim
  obtain ⟨terms, ht_an, ht_poles, ht_eq⟩ :=
    exists_prefix_poleExpansion σ N hδ r le_rfl hr_bd (blockPhi σ) hphi_half
  refine ⟨terms, ?_, ?_, ?_⟩
  · intro t ht s hs
    have hpair : AnalyticAt ℂ (fun z : Fin r → ℂ ↦ (z, (0 : Fin r → ℂ))) s :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (f := fun z : Fin r → ℂ ↦ (z, (0 : Fin r → ℂ)))
      (g := t.num) (ht_an t ht (s, 0) ⟨hs, zero_mem_unitCubeNhd hδ⟩) hpair
  · intro t ht h hh
    rcases ht_poles t ht h hh with ⟨q, k, _, h1, h2⟩
    exact ⟨q, k, h1, h2⟩
  · intro s hs
    rw [contMZVSimplexIntegral_eq_cube_integral σ s, ← ht_eq s hs 0 (zero_mem_unitCubeNhd hδ)]
    rw [unitCube_def]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_
    rw [fillPrefix_r_eq_blockProd σ 0 y, blockPhi_blockProd_eq σ s y]

end BlockPoleExpansion

end Papers.arxiv_2111_15062
