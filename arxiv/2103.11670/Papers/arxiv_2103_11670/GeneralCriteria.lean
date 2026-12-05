module
/- Source paper attribution (adapted work):
   Authors: Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Title: "Absolute stability and absolute hyperbolicity in systems with discrete time-delays".
   Source: arXiv:2103.11670 (arXiv:2103.11670v1), https://arxiv.org/abs/2103.11670
   (published in Journal of Differential Equations, https://doi.org/10.1016/j.jde.2022.02.026).
   Copyright (c) 2021-2022 Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code (including Section 5 Disclaimer of Warranties, provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
   paper; the original authors do not endorse this adaptation (no endorsement implied). -/

public import Papers.arxiv_2103_11670.Defs

import Papers.arxiv_2103_11670.PhasePerturbation
import Papers.arxiv_2103_11670.Resonance
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# General Criteria for Absolute Stability and Hierarchical-Delay Equivalence

This module establishes the main multi-delay criteria for absolute stability and absolute
hyperbolicity, the equivalence with asymptotic stability under hierarchically large time-delays
(together with its single-delay large-delay specialization), the left-half-plane stability of
multi-delay hierarchical asymptotic spectral sets, and concrete non-commuting `Fin 2` two-delay DDE
witnesses from Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, and Dmitry Turaev, *Absolute
stability and absolute hyperbolicity in systems with discrete time-delays* (`arXiv:2103.11670v1`):

1. **Equivalence of the spectral and almost-Hurwitz conditions** (`ODE`):
   exact equivalence between `(A1.1)` instantaneous Hurwitz stability of $A_0$, `(A1.2)`
   nonsingularity of $S(0)$, and `(A1.3)` absence of nonzero purely imaginary eigenvalues across the
   torus feedback family $S(\Phi)$, and the compact pair `(A1.2)` nonsingularity of $S(0)$ plus
   `(A2.2)` uniform almost-Hurwitz stability of $S(\Phi)$
   (`ODE.generalCriteria_iff_almostHurwitzCriteria`), together with equivalence of nonsingularity
   and Hurwitz stability of $S(0)$ under instantaneous stability and absence of resonances
   (`ODE.isUnit_feedbackMatrix_zero_iff_isHurwitz`).
2. **General criteria for absolute stability and absolute hyperbolicity** (`ODE`):
   characterization of `ODE.IsAbsolutelyStable` via `(A1.1)`–`(A1.3)`
   (`ODE.isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance`), via instantaneous Hurwitz
   stability paired with `ODE.IsAbsolutelyHyperbolic`
   (`ODE.isAbsolutelyStable_iff_isHurwitz_and_isAbsolutelyHyperbolic`), combined with the criterion
   for `ODE.IsAbsolutelyHyperbolic` (`ODE.isAbsolutelyStable_and_isAbsolutelyHyperbolic_criteria`),
   and via `(A1.2)` plus `(A2.2)` (`ODE.isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz`).
3. **Equivalence with hierarchically large delays and single-delay large delays** (`ODE`):
   exact equivalence between `ODE.IsAbsolutelyStable` across all nonnegative delays and stability
   for hierarchically large time-delays $\tau_k = \nu_k \varepsilon^{-(k+1)}$ at all sufficiently
   small $\varepsilon > 0$ (`ODE.isAbsolutelyStable_iff_eventually_hierarchicalDelay`), and the
   single-delay equivalence with stability for all delays $\tau > \tau_L$
   (`ODE.isAbsolutelyStable_singleDelay_iff_exists_gt`).
4. **Truncated feedback stability and multi-delay hierarchical spectral sets** (`ODE`):
   absence of nonzero purely imaginary eigenvalues and almost-Hurwitz stability for all partial
   feedback sums $A_0 + \sum_{l < k} e^{i\varphi_l} A_l$ under absolute stability
   (`ODE.IsAbsolutelyStable.imag_notMem_spectrum_partial_feedback`,
   `ODE.IsAbsolutelyStable.isAlmostHurwitz_partial_feedback`), and strict left-half-plane location
   (`z.re < 0`) of every nonzero-frequency element `z ∈ ODE.hierarchicalSpectralSet A₀ A ε k`
   (`ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero`) and of every
   nonzero element when `A k` is nonsingular
   (`ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_isUnit`).
5. **Intended-domain `Fin 2` non-commuting two-delay DDE witnesses** (`ODE`):
   concrete non-commuting, non-diagonal complex `2 × 2` two-delay systems demonstrating joint
   consistency of absolute stability (`ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable`)
   and separating absolute hyperbolicity from absolute stability
   (`ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyHyperbolic_not_isAbsolutelyStable`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_11670`:

* `ODE.generalCriteria_iff_almostHurwitzCriteria`,
  `ODE.isUnit_feedbackMatrix_zero_iff_isHurwitz`.
* `ODE.isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance`,
  `ODE.isAbsolutelyStable_iff_isHurwitz_and_isAbsolutelyHyperbolic`,
  `ODE.isAbsolutelyStable_and_isAbsolutelyHyperbolic_criteria`,
  `ODE.isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz`.
* `ODE.isAbsolutelyStable_iff_eventually_hierarchicalDelay`,
  `ODE.isAbsolutelyStable_singleDelay_iff_exists_gt`.
* `ODE.IsAbsolutelyStable.imag_notMem_spectrum_partial_feedback`,
  `ODE.IsAbsolutelyStable.isAlmostHurwitz_partial_feedback`,
  `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero`,
  `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_isUnit`.
* `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable`,
  `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyHyperbolic_not_isAbsolutelyStable`.

## Source correspondence

- Source file: `as-v15.tex` (`arXiv:2103.11670v1`).
- Section 2 general criterion `` (`as-v15.tex`, lines 199–211 and 1092–1226)
  and zero-delay $S(0)$ Hurwitz remark (`as-v15.tex`, lines 218–223):
  `ODE.isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance`,
  `ODE.isAbsolutelyStable_iff_isHurwitz_and_isAbsolutelyHyperbolic`,
  `ODE.isAbsolutelyStable_and_isAbsolutelyHyperbolic_criteria`,
  `ODE.isUnit_feedbackMatrix_zero_iff_isHurwitz`.
- Section 2 almost-Hurwitz criterion `` (`as-v15.tex`, lines 248–255 and
  1092–1162) and Section 6 equivalence of conditions (`as-v15.tex`, lines 1094–1130):
  `ODE.generalCriteria_iff_almostHurwitzCriteria`,
  `ODE.isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz`.
- Section 2 single-delay large-delay corollary `` (`as-v15.tex`,
  lines 263–268): `ODE.isAbsolutelyStable_singleDelay_iff_exists_gt`.
- Section 2 and Section 5.1 hierarchical-delay equivalence ``
  (`as-v15.tex`, lines 272–280 and 878–941):
  `ODE.isAbsolutelyStable_iff_eventually_hierarchicalDelay`.
- Section 5.2 truncated feedback stability and multi-delay hierarchical asymptotic spectral set
  stability ``, `` (`as-v15.tex`, lines 955–998):
  `ODE.IsAbsolutelyStable.imag_notMem_spectrum_partial_feedback`,
  `ODE.IsAbsolutelyStable.isAlmostHurwitz_partial_feedback`,
  `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero`,
  `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_isUnit`.
- Concrete `Fin 2` non-commuting two-delay intended-domain witnesses:
  `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable`,
  `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyHyperbolic_not_isAbsolutelyStable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_11670

open Filter Metric Set Topology
open scoped _root_.Matrix

namespace ODE

/-! ### General Criteria for Absolute Stability and Hierarchical-Delay Equivalence -/

section CriteriaAndHierarchicalEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Equivalence between the three-part spectral conditions and the almost-Hurwitz conditions.**
For any instantaneous matrix `A₀` and delay matrices `A : Fin m → Matrix ι ι ℂ`, the conjunction of
instantaneous Hurwitz stability `Matrix.IsHurwitz A₀`, nonsingularity of `feedbackMatrix A₀ A 0`,
and absence of nonzero purely imaginary eigenvalues across `feedbackMatrix A₀ A Φ` is equivalent to
nonsingularity of `feedbackMatrix A₀ A 0` together with uniform almost-Hurwitz stability of
`feedbackMatrix A₀ A Φ` for all `Φ : Fin m → Real.Angle`. -/
theorem generalCriteria_iff_almostHurwitzCriteria
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    (Matrix.IsHurwitz A₀ ∧ IsUnit (feedbackMatrix A₀ A 0) ∧
      ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
        Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)) ↔
      (IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ Φ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (feedbackMatrix A₀ A Φ)) := by
  constructor
  · rintro ⟨hA₀, h0, hno_res⟩
    exact ⟨h0, (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ A).2 hno_res⟩
  · rintro ⟨h0, hAH⟩
    have hA₀ := isHurwitz_of_isUnit_zero_and_forall_isAlmostHurwitz_feedbackMatrix h0 hAH
    exact ⟨hA₀, h0, (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ A).1 hAH⟩

/-- **Zero-phase nonsingularity versus Hurwitz stability.** When `A₀` is Hurwitz and no nonzero
purely imaginary eigenvalue occurs in `spectrum ℂ (feedbackMatrix A₀ A Φ)` for any `Φ`, the
zero-phase feedback matrix `feedbackMatrix A₀ A 0` is nonsingular (`IsUnit`) if and only if it is
Hurwitz. -/
theorem isUnit_feedbackMatrix_zero_iff_isHurwitz
    {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀) {A : Fin m → Matrix ι ι ℂ}
    (hno_res : ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
      Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)) :
    IsUnit (feedbackMatrix A₀ A 0) ↔ Matrix.IsHurwitz (feedbackMatrix A₀ A 0) := by
  refine ⟨fun h0 ↦ ?_, Matrix.IsHurwitz.isUnit⟩
  have hAH := (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ A).2 hno_res 0
  exact Matrix.isHurwitz_iff_isAlmostHurwitz_and_isUnit.2 ⟨hAH, h0⟩

private lemma isAbsolutelyStable_of_generalCriteria
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (h0 : IsUnit (feedbackMatrix A₀ A 0))
    (hno_res : ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
      Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)) :
    IsAbsolutelyStable A₀ A := by
  have hS0 : Matrix.IsHurwitz (feedbackMatrix A₀ A 0) :=
    (isUnit_feedbackMatrix_zero_iff_isHurwitz hA₀ hno_res).1 h0
  have hhyp : IsAbsolutelyHyperbolic A₀ A :=
    (isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance A₀ A).2 ⟨h0, hno_res⟩
  exact isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic hS0 hhyp

private lemma eventually_hierarchicalDelay_of_isAbsolutelyStable
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    (hAS : IsAbsolutelyStable A₀ A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε₀ →
      ∀ ν : Fin m → ℝ, IsHierarchicalScale ε ν →
        ∀ s : ℂ, delayCharQuasipoly A₀ A (hierarchicalDelay ε ν) s = 0 → s.re < 0 :=
  ⟨1, one_pos, fun ε hε ν hν s hs ↦
    isAbsolutelyStable_iff.1 hAS (hierarchicalDelay ε ν)
      (fun k ↦ hν.hierarchicalDelay_nonneg hε.1.le k) s hs⟩

private lemma generalCriteria_of_eventually_hierarchicalDelay
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hhier : ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε₀ →
      ∀ ν : Fin m → ℝ, IsHierarchicalScale ε ν →
        ∀ s : ℂ, delayCharQuasipoly A₀ A (hierarchicalDelay ε ν) s = 0 → s.re < 0) :
    Matrix.IsHurwitz A₀ ∧ IsUnit (feedbackMatrix A₀ A 0) ∧
      ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
        Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ) := by
  have h0 : IsUnit (feedbackMatrix A₀ A 0) := by
    by_contra hnot_unit
    let ε₁ : ℝ := ε₀ / 2
    have hε₁_mem : ε₁ ∈ Set.Ioo 0 ε₀ := ⟨half_pos hε₀, half_lt_self hε₀⟩
    have hscale : IsHierarchicalScale ε₁ (fun _ : Fin m ↦ (1 : ℝ)) :=
      isHierarchicalScale_const_one (half_pos hε₀)
    have hroot : delayCharQuasipoly A₀ A (hierarchicalDelay ε₁ (fun _ ↦ 1)) 0 = 0 :=
      (delayCharQuasipoly_zero_eq_zero_iff A₀ A _).2 hnot_unit
    have hlt := hhier ε₁ hε₁_mem (fun _ ↦ 1) hscale 0 hroot
    simp at hlt
  have hno_res : ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
      Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ) := by
    intro Φ ω hω hres
    obtain ⟨ε, ν, _, hε_mem, hscale, _, hroot⟩ :=
      exists_hierarchicalDelay_resonant_lt hω hres hε₀
    have hlt := hhier ε hε_mem ν hscale (Complex.I * (ω : ℂ)) hroot
    simp at hlt
  refine ⟨?_, h0, hno_res⟩
  rw [Matrix.isHurwitz_iff]
  intro s₀ hs₀
  by_contra! hs₀_re
  rcases eq_or_lt_of_le hs₀_re with hs₀_eq | hs₀_pos
  · have hs₀_im : Complex.I * (s₀.im : ℂ) ∈ spectrum ℂ A₀ := by
      have heq : s₀ = Complex.I * (s₀.im : ℂ) := by
        apply Complex.ext <;> simp [← hs₀_eq]
      rwa [← heq]
    rcases imag_mem_spectrum_feedbackMatrix_dichotomy hs₀_im A with
        ⟨ω, Φ, hω, hres⟩ | ⟨_, hall⟩
    · exact hno_res Φ ω hω hres
    · exact Matrix.zero_mem_spectrum_complex_iff_not_isUnit.1 (hall 0) h0
  · obtain ⟨T, hT_pos, hT⟩ := exists_large_delay_unstable_root_of_re_pos A hs₀ hs₀_pos
    let B : ℝ := min ε₀ (min 1 T⁻¹)
    have hB_pos : 0 < B := lt_min hε₀ (lt_min one_pos (inv_pos.2 hT_pos))
    let ε : ℝ := B / 2
    have hε_pos : 0 < ε := half_pos hB_pos
    have hε_lt_B : ε < B := half_lt_self hB_pos
    have hε_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_pos, hε_lt_B.trans_le (min_le_left _ _)⟩
    have hε_lt_one : ε < 1 :=
      hε_lt_B.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_lt_Tinv : ε < T⁻¹ :=
      hε_lt_B.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hτ_large : ∀ k : Fin m, T ≤ hierarchicalDelay ε (fun _ ↦ 1) k := by
      intro k
      rw [hierarchicalDelay_apply, one_mul]
      have hpow_pos : 0 < ε ^ (k.val + 1) := pow_pos hε_pos (k.val + 1)
      have hpow_le : ε ^ (k.val + 1) ≤ ε := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hε_pos.le (pow_le_one₀ hε_pos.le hε_lt_one.le)
      have hpow_lt : ε ^ (k.val + 1) < T⁻¹ := hpow_le.trans_lt hε_lt_Tinv
      exact ((lt_inv_comm₀ hpow_pos hT_pos).1 hpow_lt).le
    obtain ⟨s, hs_pos, hs_root⟩ := hT (hierarchicalDelay ε (fun _ ↦ 1)) hτ_large
    have hs_neg :=
      hhier ε hε_mem (fun _ ↦ 1) (isHierarchicalScale_const_one hε_pos) s hs_root
    linarith

/-- **General spectral criterion for absolute stability.** A linear discrete-delay system `(A₀, A)`
is absolutely stable if and only if:
1. `A₀` is Hurwitz (instantaneous stability),
2. `feedbackMatrix A₀ A 0` is nonsingular (`IsUnit`), and
3. for every phase vector `Φ : Fin m → Real.Angle` and every nonzero real frequency `ω ≠ 0`,
   `Complex.I * ω ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)` (no resonance). -/
theorem isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ A ↔
      Matrix.IsHurwitz A₀ ∧ IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
          Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ) := by
  constructor
  · intro hAS
    obtain ⟨ε₀, hε₀, hhier⟩ := eventually_hierarchicalDelay_of_isAbsolutelyStable hAS
    exact generalCriteria_of_eventually_hierarchicalDelay hε₀ hhier
  · rintro ⟨hA₀, h0, hno_res⟩
    exact isAbsolutelyStable_of_generalCriteria hA₀ h0 hno_res

/-- **Decomposition of absolute stability into instantaneous Hurwitz stability and absolute
hyperbolicity.** A linear discrete-delay system `(A₀, A)` is absolutely stable if and only if `A₀`
is Hurwitz and `(A₀, A)` is absolutely hyperbolic. -/
theorem isAbsolutelyStable_iff_isHurwitz_and_isAbsolutelyHyperbolic
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ A ↔ Matrix.IsHurwitz A₀ ∧ IsAbsolutelyHyperbolic A₀ A := by
  rw [isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance,
    isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance]

/-- **Combined general spectral criteria for absolute stability and absolute hyperbolicity.**
Pairs the necessary and sufficient finite-dimensional spectral criteria for `ODE.IsAbsolutelyStable`
and `ODE.IsAbsolutelyHyperbolic` of a multi-delay linear system `(A₀, A)`. -/
theorem isAbsolutelyStable_and_isAbsolutelyHyperbolic_criteria
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    (IsAbsolutelyStable A₀ A ↔
      Matrix.IsHurwitz A₀ ∧ IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
          Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)) ∧
    (IsAbsolutelyHyperbolic A₀ A ↔
      IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
          Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ)) :=
  ⟨isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance A₀ A,
    isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance A₀ A⟩

/-- **Almost-Hurwitz criterion for absolute stability.** A linear discrete-delay system `(A₀, A)` is
absolutely stable if and only if `feedbackMatrix A₀ A 0` is nonsingular (`IsUnit`) and
`feedbackMatrix A₀ A Φ` is almost Hurwitz for every phase vector `Φ : Fin m → Real.Angle`. -/
theorem isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ A ↔
      IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ Φ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (feedbackMatrix A₀ A Φ) :=
  (isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance A₀ A).trans
    (generalCriteria_iff_almostHurwitzCriteria A₀ A)

/-- **Equivalence of absolute stability and stability for hierarchically large time-delays.** A
linear discrete-delay system `(A₀, A)` is absolutely stable across all nonnegative delay vectors if
and only if there exists a threshold `ε₀ > 0` such that for all `ε ∈ Set.Ioo 0 ε₀` and all
hierarchical delay scales `ν` satisfying `ODE.IsHierarchicalScale ε ν`, every root `s : ℂ` of
`ODE.delayCharQuasipoly A₀ A (ODE.hierarchicalDelay ε ν)` has strictly negative real part
(`s.re < 0`). -/
theorem isAbsolutelyStable_iff_eventually_hierarchicalDelay
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ A ↔
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε₀ →
        ∀ ν : Fin m → ℝ, IsHierarchicalScale ε ν →
          ∀ s : ℂ, delayCharQuasipoly A₀ A (hierarchicalDelay ε ν) s = 0 → s.re < 0 := by
  constructor
  · exact eventually_hierarchicalDelay_of_isAbsolutelyStable
  · rintro ⟨ε₀, hε₀, hhier⟩
    obtain ⟨hA₀, h0, hno_res⟩ := generalCriteria_of_eventually_hierarchicalDelay hε₀ hhier
    exact isAbsolutelyStable_of_generalCriteria hA₀ h0 hno_res

/-- **Single-delay equivalence between absolute stability and large-delay stability.** A linear DDE
with a single discrete delay `(A₀, fun _ : Fin 1 ↦ A₁)` is absolutely stable across all delays
`τ ≥ 0` if and only if there exists a threshold `τ_L : ℝ` such that for every delay `τ > τ_L`, all
characteristic roots `s : ℂ` of `ODE.delayCharQuasipoly A₀ (fun _ ↦ A₁) (fun _ ↦ τ)` satisfy
`s.re < 0`. -/
theorem isAbsolutelyStable_singleDelay_iff_exists_gt
    (A₀ A₁ : Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁) ↔
      ∃ τ_L : ℝ, ∀ τ : ℝ, τ_L < τ →
        ∀ s : ℂ, delayCharQuasipoly A₀ (fun _ : Fin 1 ↦ A₁) (fun _ ↦ τ) s = 0 → s.re < 0 := by
  constructor
  · exact fun hAS ↦
      ⟨0, fun τ hτ s hs ↦ isAbsolutelyStable_iff.1 hAS (fun _ ↦ τ) (fun _ ↦ hτ.le) s hs⟩
  · rintro ⟨τ_L, hτ_L⟩
    rw [isAbsolutelyStable_iff_eventually_hierarchicalDelay]
    let M : ℝ := max τ_L 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.2 hM_pos, fun ε hε ν hν s hs ↦ ?_⟩
    have hdelay : hierarchicalDelay ε ν = fun _ : Fin 1 ↦ ε⁻¹ := by
      ext k
      rw [Fin.eq_zero k, hierarchicalDelay_zero hν]
    rw [hdelay] at hs
    have hM_lt : M < ε⁻¹ := (lt_inv_comm₀ hε.1 hM_pos).1 hε.2
    exact hτ_L ε⁻¹ ((le_max_left τ_L 1).trans_lt hM_lt) s hs

end CriteriaAndHierarchicalEquivalence

/-! ### Truncated Feedback Stability and Multi-Delay Hierarchical Spectral Sets -/

section HierarchicalSpectralSetStability

private lemma partial_feedback_succ_update {ι : Type*} {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    {r : ℕ} (hr : r < m) (Φ : Fin m → Real.Angle) (φ : Real.Angle) :
    A₀ + (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r + 1),
        (((Function.update Φ ⟨r, hr⟩ φ) l).toCircle : ℂ) • A l) =
      (A₀ + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r),
        ((Φ l).toCircle : ℂ) • A l) + (φ.toCircle : ℂ) • A ⟨r, hr⟩ := by
  let kr : Fin m := ⟨r, hr⟩
  have hfilter : Finset.univ.filter (fun l : Fin m ↦ l.val < r + 1) =
      insert kr (Finset.univ.filter (fun l : Fin m ↦ l.val < r)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | heq
      · exact Or.inr h
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | h)
      · exact Nat.lt_succ_self r
      · exact Nat.lt_succ_of_lt h
  have hnotMem : kr ∉ Finset.univ.filter (fun l : Fin m ↦ l.val < r) := by
    simp [kr]
  rw [hfilter, Finset.sum_insert hnotMem, Function.update_self, add_comm ((φ.toCircle : ℂ) • A kr),
    ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l ≠ kr := by
    rintro rfl
    exact hnotMem hl
  rw [Function.update_of_ne hne]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Absence of nonzero purely imaginary eigenvalues in truncated feedback families.** If `(A₀, A)`
is absolutely stable, then for every truncation level `r ≤ m`, every phase vector
`Φ : Fin m → Real.Angle`, and every nonzero real frequency `ω ≠ 0`, `Complex.I * ω` does not belong
to the spectrum of the partial feedback matrix
$A_0 + \sum_{l < r} e^{i\varphi_l} A_l$. -/
theorem IsAbsolutelyStable.imag_notMem_spectrum_partial_feedback
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyStable A₀ A)
    {r : ℕ} (hr : r ≤ m) (Φ : Fin m → Real.Angle) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.I * (ω : ℂ) ∉
      spectrum ℂ (A₀ + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r),
        ((Φ l).toCircle : ℂ) • A l) := by
  obtain ⟨_, _, hno_res⟩ :=
    (isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance A₀ A).1 h
  suffices hstep : ∀ d : ℕ, ∀ r' : ℕ, r' + d = m →
      ∀ (Φ' : Fin m → Real.Angle) (ω' : ℝ), ω' ≠ 0 →
        Complex.I * (ω' : ℂ) ∉
          spectrum ℂ (A₀ + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r'),
            ((Φ' l).toCircle : ℂ) • A l) by
    exact hstep (m - r) r (Nat.add_sub_of_le hr) Φ ω hω
  intro d
  induction d with
  | zero =>
    intro r' hr' Φ' ω' hω'
    have hr'_eq : r' = m := by omega
    subst r'
    have huniv : Finset.univ.filter (fun l : Fin m ↦ l.val < m) = Finset.univ := by
      ext l
      simp
    rw [huniv, ← feedbackMatrix_def]
    exact hno_res Φ' ω' hω'
  | succ d ih =>
    intro r' hr' Φ' ω' hω' hmem
    have hr'_lt : r' < m := by omega
    rcases Matrix.imag_mem_spectrum_add_angle_smul_dichotomy hmem (A ⟨r', hr'_lt⟩) with
        ⟨ω'', φ, hω'', hmem''⟩ | ⟨hω'0, _⟩
    · rw [← partial_feedback_succ_update A₀ A hr'_lt Φ' φ] at hmem''
      exact ih (r' + 1) (by omega) (Function.update Φ' ⟨r', hr'_lt⟩ φ) ω'' hω'' hmem''
    · exact hω' hω'0

/-- **Almost-Hurwitz stability of truncated feedback matrices.** If `(A₀, A)` is absolutely stable,
then for every index `k : Fin m` and every phase vector `Φ : Fin m → Real.Angle`, the partial
feedback matrix $A_0 + \sum_{l < k} e^{i\varphi_l} A_l$ is almost Hurwitz. -/
theorem IsAbsolutelyStable.isAlmostHurwitz_partial_feedback
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyStable A₀ A)
    (k : Fin m) (Φ : Fin m → Real.Angle) :
    Matrix.IsAlmostHurwitz (A₀ + ∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l) := by
  obtain ⟨hA₀, _, _⟩ :=
    (isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance A₀ A).1 h
  let A_trunc : Fin m → Matrix ι ι ℂ := fun l ↦ if l < k then A l else 0
  have heq : ∀ Ψ : Fin m → Real.Angle,
      feedbackMatrix A₀ A_trunc Ψ =
        A₀ + ∑ l ∈ Finset.univ.filter (· < k), ((Ψ l).toCircle : ℂ) • A l := by
    intro Ψ
    rw [feedbackMatrix_def, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l < k <;> simp [A_trunc, hlk]
  have hAH : ∀ Ψ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (feedbackMatrix A₀ A_trunc Ψ) := by
    refine (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ A_trunc).2 fun Ψ ω hω ↦ ?_
    rw [heq Ψ]
    have hfilt : Finset.univ.filter (· < k) =
        Finset.univ.filter (fun l : Fin m ↦ l.val < k.val) := rfl
    rw [hfilt]
    exact h.imag_notMem_spectrum_partial_feedback k.isLt.le Ψ hω
  simpa only [heq Φ] using hAH Φ

private lemma injective_inv_succ_angle :
    Function.Injective (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : Real.Angle)) := by
  intro a b hab
  have hcos := congrArg Real.Angle.cos hab
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe] at hcos
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have ha_mem : 1 / ((a : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, ((div_le_one (by positivity)).2
      (by linarith [Nat.cast_nonneg (α := ℝ) a])).trans hpi⟩
  have hb_mem : 1 / ((b : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, ((div_le_one (by positivity)).2
      (by linarith [Nat.cast_nonneg (α := ℝ) b])).trans hpi⟩
  have heq := Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
  have hdiv := (div_eq_div_iff (by positivity : ((a : ℝ) + 1) ≠ 0)
    (by positivity : ((b : ℝ) + 1) ≠ 0)).1 heq
  have hreal : (a : ℝ) = b := by linarith
  exact_mod_cast hreal

private lemma tendsto_toCircle_inv_succ :
    Tendsto (fun n : ℕ ↦ ((((1 / ((n : ℝ) + 1) : ℝ) : Real.Angle)).toCircle : ℂ))
      atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ ((((1 / ((n : ℝ) + 1) : ℝ) : Real.Angle)).toCircle : ℂ)) =
      fun n : ℕ ↦ Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
    ext n
    rw [Real.Angle.toCircle_coe, Circle.coe_exp]
  rw [heq]
  have hlim_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_arg : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have hmul := ((Complex.continuous_ofReal.tendsto 0).comp hlim_real).mul_const Complex.I
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using hmul
  have hcexp := (Complex.continuous_exp.tendsto 0).comp hlim_arg
  simpa only [Function.comp_def, Complex.exp_zero] using hcexp

private lemma differentiable_affine_det (M N : Matrix ι ι ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ (M - w • N).det) := by
  have heq : (fun w : ℂ ↦ (M - w • N).det) =
      fun w : ℂ ↦ ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, (M (σ i) i - w * N (σ i) i) := by
    ext w
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hprod : ∀ (σ : Equiv.Perm ι) (T : Finset ι),
      Differentiable ℂ (fun w : ℂ ↦ ∏ i ∈ T, (M (σ i) i - w * N (σ i) i)) := by
    intro σ T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have hmul : (fun w : ℂ ↦ ∏ i ∈ insert a T, (M (σ i) i - w * N (σ i) i)) =
          fun w : ℂ ↦ (M (σ a) a - w * N (σ a) a) * ∏ i ∈ T, (M (σ i) i - w * N (σ i) i) := by
        ext w
        exact Finset.prod_insert ha
      rw [hmul]
      exact ((differentiable_const _).sub (differentiable_id.mul_const _)).mul ih
  have hsum : ∀ U : Finset (Equiv.Perm ι),
      Differentiable ℂ (fun w : ℂ ↦ ∑ σ ∈ U,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, (M (σ i) i - w * N (σ i) i)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert σ U hσ ih =>
      have hadd : (fun w : ℂ ↦ ∑ τ ∈ insert σ U,
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : ι, (M (τ i) i - w * N (τ i) i)) =
          fun w : ℂ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : ι, (M (σ i) i - w * N (σ i) i)) +
            ∑ τ ∈ U, ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : ι, (M (τ i) i - w * N (τ i) i) := by
        ext w
        exact Finset.sum_insert hσ
      rw [hadd]
      exact ((hprod σ Finset.univ).const_mul _).add ih
  exact hsum Finset.univ

private lemma tendstoLocallyUniformlyOn_affine_det
    (C B N : Matrix ι ι ℂ) {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 1)) (Ω : Set ℂ)
    (hΩ : IsOpen Ω) :
    TendstoLocallyUniformlyOn (fun n w ↦ (C - c n • B - w • N).det)
      (fun w ↦ (C - B - w • N).det) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let P : ℂ × ℂ → ℂ := fun p ↦ (C - p.1 • B - p.2 • N).det
  have hP_cont : Continuous P :=
    (((continuous_const.sub (continuous_fst.smul continuous_const)).sub
      (continuous_snd.smul continuous_const))).matrix_det
  have hcomp : IsCompact (closedBall (1 : ℂ) 1 ×ˢ K) :=
    (isCompact_closedBall (1 : ℂ) 1).prod hK
  obtain ⟨η, hη_pos, hP_unif⟩ :=
    Metric.uniformContinuousOn_iff.1
      (hcomp.uniformContinuousOn_of_continuous hP_cont.continuousOn) δ hδ
  filter_upwards [hc (Metric.ball_mem_nhds 1 (lt_min one_pos hη_pos))] with n hn w hw
  have h1_cb : (1 : ℂ) ∈ closedBall (1 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hn_cb : c n ∈ closedBall (1 : ℂ) 1 :=
    mem_closedBall.2 ((mem_ball.1 hn).trans_le (min_le_left _ _)).le
  have hp_dist : dist ((1 : ℂ), w) (c n, w) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact (mem_ball.1 hn).trans_le (min_le_right _ _)
  have hP1 : P (1, w) = (C - B - w • N).det := by simp [P]
  rw [← hP1]
  exact hP_unif (1, w) ⟨h1_cb, hw⟩ (c n, w) ⟨hn_cb, hw⟩ hp_dist

private lemma det_imag_sub_smul_ne_zero_of_isHurwitz
    {H B : Matrix ι ι ℂ} (hH : Matrix.IsHurwitz H)
    (hno_res : ∀ (ω' : ℝ) (φ : Real.Angle), ω' ≠ 0 →
      Complex.I * (ω' : ℂ) ∉ spectrum ℂ (H + (φ.toCircle : ℂ) • B))
    {ω : ℝ} (hω : ω ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H - w • B).det ≠ 0 := by
  have hAH_one : ∀ φ : Real.Angle, Matrix.IsAlmostHurwitz (H + (φ.toCircle : ℂ) • B) := by
    have hfb := (forall_isAlmostHurwitz_feedbackMatrix_iff hH (fun _ : Fin 1 ↦ B)).2
      fun Φ ω' hω' ↦ by
        rw [feedbackMatrix_fin_one]
        exact hno_res ω' (Φ 0) hω'
    intro φ
    simpa only [feedbackMatrix_fin_one] using hfb (fun _ ↦ φ)
  have hsr : spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - H)⁻¹ * B) < 1 :=
    (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hH B).2 hAH_one ω hω
  have hnorm_lt : ∀ μ ∈ spectrum ℂ (((Complex.I * (ω : ℂ)) • 1 - H)⁻¹ * B), ‖μ‖ < 1 :=
    (Matrix.isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one _).1
      ((Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one _).2 hsr)
  let R : Matrix ι ι ℂ := (Complex.I * (ω : ℂ)) • 1 - H
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 (hH.isUnit_imag_sub ω)
  have hR_ne : R.det ≠ 0 := isUnit_iff_ne_zero.1 hR_unit
  by_cases hw0 : w = 0
  · subst hw0
    simpa [R] using hR_ne
  · intro hdet
    have hmul : R * (w⁻¹ • (1 : Matrix ι ι ℂ) - R⁻¹ * B) = w⁻¹ • (R - w • B) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul, mul_sub, Algebra.mul_smul_comm,
        mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit, one_mul]
    have hdet_mul := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_smul, show R - w • B =
      (Complex.I * (ω : ℂ)) • 1 - H - w • B from rfl, hdet, mul_zero] at hdet_mul
    have hmem : w⁻¹ ∈ spectrum ℂ (R⁻¹ * B) :=
      Matrix.mem_spectrum_complex_iff_det_eq_zero.2
        ((mul_eq_zero.1 hdet_mul).resolve_left hR_ne)
    have hlt_inv : ‖w⁻¹‖ < 1 := hnorm_lt w⁻¹ hmem
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_inv] at hlt_inv
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    linarith [(inv_lt_one₀ hw_pos).1 hlt_inv]

/-- **Left-half-plane stability of multi-delay hierarchical asymptotic spectral sets.** If `(A₀, A)`
is absolutely stable, then for every scale parameter `ε > 0`, every timescale index `k : Fin m`, and
every `z ∈ ODE.hierarchicalSpectralSet A₀ A ε k` with nonzero imaginary part (`z.im ≠ 0`), one has
`z.re < 0`. -/
theorem IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyStable A₀ A)
    {ε : ℝ} (hε : 0 < ε) (k : Fin m) {z : ℂ}
    (hz : z ∈ hierarchicalSpectralSet A₀ A ε k) (him : z.im ≠ 0) :
    z.re < 0 := by
  obtain ⟨hA₀, _, _⟩ :=
    (isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance A₀ A).1 h
  obtain ⟨ω, Φ, Y, hY_ne, hdet, rfl⟩ := mem_hierarchicalSpectralSet_iff.1 hz
  have hω : ω ≠ 0 := by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, add_zero, zero_add, ne_eq] using him
  let B : Matrix ι ι ℂ := ∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l
  let M : Real.Angle → Matrix ι ι ℂ := fun ψ ↦ A₀ + (ψ.toCircle : ℂ) • B
  have hM_eq : ∀ ψ : Real.Angle,
      M ψ = A₀ + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < k.val),
        (((Φ l + ψ).toCircle : ℂ) • A l) := by
    intro ψ
    have hfilt : Finset.univ.filter (· < k) =
        Finset.univ.filter (fun l : Fin m ↦ l.val < k.val) := rfl
    dsimp only [M, B]
    rw [hfilt, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Real.Angle.toCircle_add, Circle.coe_mul, mul_comm, mul_smul]
  have hM_no_res : ∀ (ψ : Real.Angle) (ω' : ℝ), ω' ≠ 0 →
      Complex.I * (ω' : ℂ) ∉ spectrum ℂ (M ψ) := by
    intro ψ ω' hω'
    rw [hM_eq ψ]
    exact h.imag_notMem_spectrum_partial_feedback k.isLt.le (fun l ↦ Φ l + ψ) hω'
  have hMk_no_res : ∀ (ψ : Real.Angle) (ω' : ℝ) (φ : Real.Angle), ω' ≠ 0 →
      Complex.I * (ω' : ℂ) ∉ spectrum ℂ (M ψ + (φ.toCircle : ℂ) • A k) := by
    intro ψ ω' φ hω'
    rw [hM_eq ψ, ← partial_feedback_succ_update A₀ A k.isLt (fun l ↦ Φ l + ψ) φ]
    exact h.imag_notMem_spectrum_partial_feedback k.isLt
      (Function.update (fun l ↦ Φ l + ψ) k φ) hω'
  have hex_S : ∃ S : Finset Real.Angle, ∀ ψ : Real.Angle, ψ ∉ S → Matrix.IsHurwitz (M ψ) := by
    rcases Matrix.hurwitz_add_angle_smul_trichotomy hA₀ B with
        hI | ⟨ω', ψ, hω', hres⟩ | ⟨S, _, _, _, hnotS⟩
    · exact ⟨∅, fun ψ _ ↦ hI ψ⟩
    · exact (hM_no_res ψ ω' hω' hres).elim
    · exact ⟨S, hnotS⟩
  obtain ⟨S, hS⟩ := hex_S
  have hY_gt_one : 1 < ‖Y‖ := by
    by_contra! hY_le
    rcases eq_or_lt_of_le hY_le with hY_eq | hY_lt
    · let φ : Real.Angle := (Complex.arg Y : Real.Angle)
      have hφ_eq : (φ.toCircle : ℂ) = Y := by
        simpa [φ, hY_eq, Real.Angle.toCircle_coe, Circle.coe_exp] using
          Complex.norm_mul_exp_arg_mul_I Y
      have hmem : Complex.I * (ω : ℂ) ∈ spectrum ℂ (M 0 + (φ.toCircle : ℂ) • A k) := by
        rw [Matrix.mem_spectrum_complex_iff_det_eq_zero]
        have hM0 : M 0 = A₀ + B := by simp [M]
        rw [hM0, hφ_eq, ← sub_sub, ← sub_sub]
        exact hdet
      exact hMk_no_res 0 ω φ hω hmem
    · let ψ : ℕ → Real.Angle := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : Real.Angle)
      let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
      let F : ℕ → ℂ → ℂ := fun n w ↦
        ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - M (ψ n) - w • A k).det
      let g : ℂ → ℂ := fun w ↦
        ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - M 0 - w • A k).det
      have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) Ω :=
        Filter.Eventually.of_forall fun n ↦
          (differentiable_affine_det ((Complex.I * (ω : ℂ)) • 1 - M (ψ n)) (A k)).differentiableOn
      have hconv : TendstoLocallyUniformlyOn F g atTop Ω := by
        have hF_eq : F = fun n w ↦ (((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A₀) -
            (((ψ n).toCircle : ℂ)) • B - w • A k).det := by
          ext n w
          simp [F, M, sub_sub]
        have hg_eq : g = fun w ↦ (((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A₀) -
            B - w • A k).det := by
          ext w
          simp [g, M, sub_sub]
        rw [hF_eq, hg_eq]
        exact tendstoLocallyUniformlyOn_affine_det _ B (A k) tendsto_toCircle_inv_succ Ω
          isOpen_ball
      have hev_notMem : ∀ᶠ n in atTop, ψ n ∉ S := by
        have hfin : (ψ ⁻¹' (S : Set Real.Angle)).Finite :=
          S.finite_toSet.preimage injective_inv_succ_angle.injOn
        rw [← Nat.cofinite_eq_atTop]
        exact hfin.compl_mem_cofinite
      have hne_freq : ∃ᶠ n in atTop, ∀ w ∈ Ω, F n w ≠ 0 :=
        (hev_notMem.mono fun n hn w hw ↦
          det_imag_sub_smul_ne_zero_of_isHurwitz (hS (ψ n) hn) (hMk_no_res (ψ n)) hω hw).frequently
      have hg0_ne : g 0 ≠ 0 := by
        intro hg0
        have hM0_AH : Matrix.IsAlmostHurwitz (M 0) := by
          simpa [M, B] using h.isAlmostHurwitz_partial_feedback k Φ
        have hmem0 : Complex.I * (ω : ℂ) ∈ spectrum ℂ (M 0) :=
          Matrix.mem_spectrum_complex_iff_det_eq_zero.2 (by simpa [g] using hg0)
        have hne_im : Complex.I * (ω : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω)
        have hlt0 := Matrix.isAlmostHurwitz_iff.1 hM0_AH _ hmem0 hne_im
        simp at hlt0
      have hnc : ¬ ∀ w ∈ Ω, g w = 0 := fun hall ↦ hg0_ne (hall 0 (mem_ball_self zero_lt_one))
      have hg_ne := TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        hF_diff hconv hne_freq hnc
      have hY_Ω : Y ∈ Ω := by simpa [Ω] using hY_lt
      have hgY : g Y = 0 := by simpa [g, M, B, sub_sub] using hdet
      exact hg_ne Y hY_Ω hgY
  have hre : ((((-Real.log ‖Y‖) * ε ^ (k.val + 1) : ℝ) : ℂ) + Complex.I * (ω : ℂ)).re =
      (-Real.log ‖Y‖) * ε ^ (k.val + 1) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
  rw [hre]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos hY_gt_one)) (pow_pos hε (k.val + 1))

/-- **Left-half-plane stability of non-degenerate multi-delay hierarchical spectral sets.**
If `(A₀, A)` is absolutely stable and the level-`k` delay matrix `A k` is nonsingular (`IsUnit`),
then for every scale parameter `ε > 0`, every nonzero point
`z ∈ ODE.hierarchicalSpectralSet A₀ A ε k` (including points with `z.im = 0`) has strictly negative
real part (`z.re < 0`). -/
theorem IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_isUnit
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyStable A₀ A)
    {ε : ℝ} (hε : 0 < ε) {k : Fin m} (hk : IsUnit (A k)) {z : ℂ}
    (hz : z ∈ hierarchicalSpectralSet A₀ A ε k) (hz_ne : z ≠ 0) :
    z.re < 0 := by
  by_cases him : z.im ≠ 0
  · exact h.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero hε k hz him
  · have him0 : z.im = 0 := not_ne_iff.1 him
    obtain ⟨ω, Φ, Y, hY_ne, hdet, rfl⟩ := mem_hierarchicalSpectralSet_iff.1 hz
    have hω0 : ω = 0 := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, add_zero, zero_add] using him0
    subst hω0
    have hY_norm_ne : ‖Y‖ ≠ 1 := by
      intro hnorm
      apply hz_ne
      simp [hnorm]
    let B : Matrix ι ι ℂ := ∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l
    let M₀ : Matrix ι ι ℂ := A₀ + B
    have hM₀_AH : Matrix.IsAlmostHurwitz M₀ := h.isAlmostHurwitz_partial_feedback k Φ
    have hzero_notMem : (0 : ℂ) ∉ spectrum ℂ M₀ := by
      intro h0
      have h0' : Complex.I * ((0 : ℝ) : ℂ) ∈ spectrum ℂ M₀ := by
        simpa only [Complex.ofReal_zero, mul_zero] using h0
      rcases Matrix.imag_mem_spectrum_add_angle_smul_dichotomy h0' (A k) with
          ⟨ω', φ, hω', hmem'⟩ | ⟨_, hmem_all⟩
      · have hfilt : Finset.univ.filter (· < k) =
            Finset.univ.filter (fun l : Fin m ↦ l.val < k.val) := rfl
        have hmem'' : Complex.I * (ω' : ℂ) ∈ spectrum ℂ (A₀ +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < k.val),
              ((Φ l).toCircle : ℂ) • A l + (φ.toCircle : ℂ) • A k) := by
          simpa only [M₀, B, hfilt] using hmem'
        rw [← partial_feedback_succ_update A₀ A k.isLt Φ φ] at hmem''
        exact h.imag_notMem_spectrum_partial_feedback k.isLt (Function.update Φ k φ) hω' hmem''
      · have hk_det : IsUnit (A k).det := (Matrix.isUnit_iff_isUnit_det (A k)).1 hk
        have hk_ne : (A k).det ≠ 0 := hk_det.ne_zero
        have hdet_phi : ∀ φ : Real.Angle,
            (-(φ.toCircle : ℂ) • (1 : Matrix ι ι ℂ) - (A k)⁻¹ * M₀).det = 0 := by
          intro φ
          have hmemφ := Matrix.mem_spectrum_complex_iff_det_eq_zero.1 (hmem_all φ)
          have hmul : A k * (-(φ.toCircle : ℂ) • (1 : Matrix ι ι ℂ) - (A k)⁻¹ * M₀) =
              ((0 : ℂ) • (1 : Matrix ι ι ℂ) - (M₀ + (φ.toCircle : ℂ) • A k)) := by
            rw [zero_smul, zero_sub, mul_sub, Algebra.mul_smul_comm, mul_one,
              ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (A k) hk_det, one_mul, neg_smul,
              neg_add_rev, sub_eq_add_neg]
          have hdet_mul := congrArg Matrix.det hmul
          rw [Matrix.det_mul, hmemφ] at hdet_mul
          exact (mul_eq_zero.1 hdet_mul).resolve_left hk_ne
        let P : Polynomial ℂ := ((A k)⁻¹ * M₀).charpoly
        let S : Finset ℂ := P.roots.toFinset
        have hP_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
        have hmem_S : ∀ φ : Real.Angle, -(φ.toCircle : ℂ) ∈ S := by
          intro φ
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          exact Matrix.mem_spectrum_complex_iff_isRoot_charpoly.1
            (Matrix.mem_spectrum_complex_iff_det_eq_zero.2 (hdet_phi φ))
        let f : ℕ → ℂ := fun n ↦ -((((1 / ((n : ℝ) + 1) : ℝ) : Real.Angle)).toCircle : ℂ)
        have hf_inj : Function.Injective f := by
          intro a b hab
          have hcos := congrArg (fun w : ℂ ↦ (-w).re) hab
          simp only [f, neg_neg, Real.Angle.toCircle_coe, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_re] at hcos
          have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
          have ha_mem : 1 / ((a : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
            ⟨by positivity, ((div_le_one (by positivity)).2
              (by linarith [Nat.cast_nonneg (α := ℝ) a])).trans hpi⟩
          have hb_mem : 1 / ((b : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
            ⟨by positivity, ((div_le_one (by positivity)).2
              (by linarith [Nat.cast_nonneg (α := ℝ) b])).trans hpi⟩
          have heq := Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
          have hdiv := (div_eq_div_iff (by positivity : ((a : ℝ) + 1) ≠ 0)
            (by positivity : ((b : ℝ) + 1) ≠ 0)).1 heq
          have hreal : (a : ℝ) = b := by linarith
          exact_mod_cast hreal
        have hsub : (Finset.range (S.card + 1)).image f ⊆ S := by
          intro w hw
          rcases Finset.mem_image.1 hw with ⟨n, _, rfl⟩
          exact hmem_S _
        have hcard : S.card + 1 ≤ S.card := by
          calc
            S.card + 1 = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
            _ = ((Finset.range (S.card + 1)).image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ S.card := Finset.card_le_card hsub
        omega
    have hM₀_H : Matrix.IsHurwitz M₀ :=
      Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hM₀_AH, hzero_notMem⟩
    have hM₀_k_AH : ∀ φ : Real.Angle, Matrix.IsAlmostHurwitz (M₀ + (φ.toCircle : ℂ) • A k) := by
      have hfb := (forall_isAlmostHurwitz_feedbackMatrix_iff hM₀_H (fun _ : Fin 1 ↦ A k)).2
        fun Φ' ω' hω' ↦ by
          have hfilt : Finset.univ.filter (· < k) =
              Finset.univ.filter (fun l : Fin m ↦ l.val < k.val) := rfl
          rw [feedbackMatrix_fin_one]
          have hupd : M₀ + ((Φ' 0).toCircle : ℂ) • A k = A₀ +
              ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < k.val + 1),
                (((Function.update Φ k (Φ' 0)) l).toCircle : ℂ) • A l := by
            simpa only [M₀, B, hfilt] using
              (partial_feedback_succ_update A₀ A k.isLt Φ (Φ' 0)).symm
          rw [hupd]
          exact h.imag_notMem_spectrum_partial_feedback k.isLt (Function.update Φ k (Φ' 0)) hω'
      intro φ
      simpa only [feedbackMatrix_fin_one] using hfb (fun _ ↦ φ)
    have hsr : ∀ ω' : ℝ, ω' ≠ 0 →
        spectralRadius ℂ (((Complex.I * (ω' : ℂ)) • 1 - M₀)⁻¹ * A k) < 1 :=
      (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hM₀_H (A k)).2 hM₀_k_AH
    have hnegM₀_unit : IsUnit (-M₀).det :=
      (Matrix.isUnit_iff_isUnit_det (-M₀)).1 hM₀_H.isUnit.neg
    have hnegM₀_ne : (-M₀).det ≠ 0 := hnegM₀_unit.ne_zero
    have hmul : (-M₀) * (Y⁻¹ • (1 : Matrix ι ι ℂ) - (-M₀)⁻¹ * A k) =
        Y⁻¹ • (-M₀ - Y • A k) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hY_ne, one_smul, mul_sub, Algebra.mul_smul_comm,
        mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (-M₀) hnegM₀_unit, one_mul]
    have hdet_mul := congrArg Matrix.det hmul
    have hdet0 : (-M₀ - Y • A k).det = 0 := by
      have heq : -M₀ - Y • A k =
          (Complex.I * (0 : ℂ)) • (1 : Matrix ι ι ℂ) - A₀ - B - Y • A k := by
        simp only [M₀, mul_zero, zero_smul, zero_sub]
        abel
      rw [heq]
      exact hdet
    rw [Matrix.det_mul, Matrix.det_smul, hdet0, mul_zero] at hdet_mul
    have hmem : Y⁻¹ ∈ spectrum ℂ ((-M₀)⁻¹ * A k) :=
      Matrix.mem_spectrum_complex_iff_det_eq_zero.2
        ((mul_eq_zero.1 hdet_mul).resolve_left hnegM₀_ne)
    have hinv_le : ‖Y⁻¹‖ ≤ 1 := norm_le_one_of_mem_spectrum_neg_inv_mul hM₀_H hsr hmem
    rw [norm_inv] at hinv_le
    have hY_ge_one : 1 ≤ ‖Y‖ := (inv_le_one₀ (norm_pos_iff.2 hY_ne)).1 hinv_le
    have hY_gt_one : 1 < ‖Y‖ := lt_of_le_of_ne hY_ge_one hY_norm_ne.symm
    have hre : ((((-Real.log ‖Y‖) * ε ^ (k.val + 1) : ℝ) : ℂ) +
        Complex.I * ((0 : ℝ) : ℂ)).re = (-Real.log ‖Y‖) * ε ^ (k.val + 1) := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]
    rw [hre]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos hY_gt_one))
      (pow_pos hε (k.val + 1))

end HierarchicalSpectralSetStability

/-! ### Non-Commuting `Fin 2` Two-Delay Intended-Domain Witnesses -/

section NoncommutingTwoDelayWitnesses

private noncomputable def witnessDelayA₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 / 4 : ℂ) else 0

private noncomputable def witnessDelayA₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 / 4 : ℂ)
    else if i = 1 ∧ j = 1 then Complex.I / 4
    else 0

private lemma witnessDelayA₁_mul_ne :
    witnessDelayA₁ * witnessDelayA₂ ≠ witnessDelayA₂ * witnessDelayA₁ := by
  intro heq
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 0).re) heq
  simp [witnessDelayA₁, witnessDelayA₂, Matrix.mul_apply] at h10

private lemma norm_ge_seven_fourths_of_two_le_abs_re {z w : ℂ}
    (hz : 2 ≤ |z.re|) (hw : ‖w‖ = 1 / 4) :
    (7 : ℝ) / 4 ≤ ‖z - w‖ := by
  have h1 : |z.re| - |w.re| ≤ |z.re - w.re| := abs_sub_abs_le_abs_sub z.re w.re
  have h2 : |z.re - w.re| ≤ ‖z - w‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have h3 : |w.re| ≤ 1 / 4 := (Complex.abs_re_le_norm w).trans_eq hw
  linarith

private lemma det_twoDelay_pencil_ne_zero {z₁ z₂ : ℂ}
    (hz₁ : 2 ≤ |z₁.re|) (hz₂ : 2 ≤ |z₂.re|) (u₁ u₂ : Circle) :
    (z₁ - (u₂ : ℂ) / 4) * (z₂ - Complex.I * (u₂ : ℂ) / 4) - (u₁ : ℂ) / 4 ≠ 0 := by
  intro hzero
  have heq : (z₁ - (u₂ : ℂ) / 4) * (z₂ - Complex.I * (u₂ : ℂ) / 4) = (u₁ : ℂ) / 4 :=
    sub_eq_zero.1 hzero
  have hw₁ : ‖(u₂ : ℂ) / 4‖ = 1 / 4 := by
    rw [norm_div, Circle.norm_coe]; norm_num
  have hw₂ : ‖Complex.I * (u₂ : ℂ) / 4‖ = 1 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Circle.norm_coe]; norm_num
  have hge₁ := norm_ge_seven_fourths_of_two_le_abs_re hz₁ hw₁
  have hge₂ := norm_ge_seven_fourths_of_two_le_abs_re hz₂ hw₂
  have hprod : (49 : ℝ) / 16 ≤
      ‖(z₁ - (u₂ : ℂ) / 4) * (z₂ - Complex.I * (u₂ : ℂ) / 4)‖ := by
    rw [norm_mul]
    nlinarith
  have hrhs : ‖(u₁ : ℂ) / 4‖ = 1 / 4 := by
    rw [norm_div, Circle.norm_coe]; norm_num
  rw [heq, hrhs] at hprod
  linarith

/-- **Intended-domain non-vacuity witness for absolute stability on `Fin 2` with `m = 2` delays.**
There exist non-commuting, non-diagonal `2 × 2` complex matrices `A₀, A₁, A₂` such that
`A₀ * A₁ ≠ A₁ * A₀`, `A₁ * A₂ ≠ A₂ * A₁`, `A₀` is Hurwitz, `feedbackMatrix A₀ ![A₁, A₂] Φ` is
Hurwitz for every `Φ : Fin 2 → Real.Angle` (in particular nonsingular at `0`), and the two-delay
system `(A₀, ![A₁, A₂])` is both absolutely stable and absolutely hyperbolic. -/
theorem exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable :
    ∃ A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ,
      A₀ * A₁ ≠ A₁ * A₀ ∧
      A₁ * A₂ ≠ A₂ * A₁ ∧
      Matrix.IsHurwitz A₀ ∧
      IsUnit (feedbackMatrix A₀ ![A₁, A₂] 0) ∧
      (∀ Φ : Fin 2 → Real.Angle, Matrix.IsHurwitz (feedbackMatrix A₀ ![A₁, A₂] Φ)) ∧
      IsAbsolutelyStable A₀ ![A₁, A₂] ∧
      IsAbsolutelyHyperbolic A₀ ![A₁, A₂] := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -2
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2
      else 0
  have hnc₀₁ : A₀ * witnessDelayA₁ ≠ witnessDelayA₁ * A₀ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [A₀, witnessDelayA₁, Matrix.mul_apply] at h00
  have hA₀ : Matrix.IsHurwitz A₀ := by
    rw [Matrix.isHurwitz_iff]
    intro s hs
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two] at hs
    have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀) 0 0 *
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀) 1 1 -
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀) 0 1 *
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀) 1 0 = (s + 2) * (s + 2) := by
      simp [A₀]
    rw [hdet, mul_self_eq_zero] at hs
    have hs_eq : s = -2 := eq_neg_of_add_eq_zero_left hs
    rw [hs_eq]
    norm_num
  have hH : ∀ Φ : Fin 2 → Real.Angle,
      Matrix.IsHurwitz (feedbackMatrix A₀ ![witnessDelayA₁, witnessDelayA₂] Φ) := by
    intro Φ
    rw [Matrix.isHurwitz_iff]
    intro s hs
    by_contra! hs_re
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two] at hs
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      s • 1 - feedbackMatrix A₀ ![witnessDelayA₁, witnessDelayA₂] Φ
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        ((s + 2) - ((Φ 1).toCircle : ℂ) / 4) *
          ((s + 2) - Complex.I * ((Φ 1).toCircle : ℂ) / 4) -
          ((Φ 0).toCircle : ℂ) / 4 := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, feedbackMatrix_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        A₀, witnessDelayA₁, witnessDelayA₂]
      norm_num
      ring
    have hz : 2 ≤ |(s + 2).re| := by
      have hre : (s + 2).re = s.re + 2 := by simp
      rw [hre, abs_of_pos (by linarith)]
      linarith
    exact det_twoDelay_pencil_ne_zero hz hz (Φ 0).toCircle (Φ 1).toCircle (hdet ▸ hs)
  have hAS : IsAbsolutelyStable A₀ ![witnessDelayA₁, witnessDelayA₂] :=
    (isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz A₀ _).2
      ⟨(hH 0).isUnit, fun Φ ↦ (hH Φ).isAlmostHurwitz⟩
  exact ⟨A₀, witnessDelayA₁, witnessDelayA₂, hnc₀₁, witnessDelayA₁_mul_ne, hA₀, (hH 0).isUnit,
    hH, hAS, hAS.isAbsolutelyHyperbolic⟩

/-- **Intended-domain witness separating absolute hyperbolicity from absolute stability on `Fin 2`
with `m = 2` delays.** There exist non-commuting, non-diagonal `2 × 2` complex matrices
`A₀, A₁, A₂` such that `A₀ * A₁ ≠ A₁ * A₀`, `A₁ * A₂ ≠ A₂ * A₁`, `A₀` is not Hurwitz, and the
two-delay system `(A₀, ![A₁, A₂])` is absolutely hyperbolic but not absolutely stable. -/
theorem exists_fin_two_noncommuting_twoDelay_isAbsolutelyHyperbolic_not_isAbsolutelyStable :
    ∃ A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ,
      A₀ * A₁ ≠ A₁ * A₀ ∧
      A₁ * A₂ ≠ A₂ * A₁ ∧
      ¬ Matrix.IsHurwitz A₀ ∧
      IsAbsolutelyHyperbolic A₀ ![A₁, A₂] ∧
      ¬ IsAbsolutelyStable A₀ ![A₁, A₂] := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2
      else 0
  have hnc₀₁ : B₀ * witnessDelayA₁ ≠ witnessDelayA₁ * B₀ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [B₀, witnessDelayA₁, Matrix.mul_apply] at h00
  have hnotH : ¬ Matrix.IsHurwitz B₀ := by
    intro hH
    have hmem : (2 : ℂ) ∈ spectrum ℂ B₀ := by
      rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two]
      simp [B₀]
    have hlt := Matrix.isHurwitz_iff.1 hH 2 hmem
    norm_num at hlt
  have hno_imag : ∀ (Φ : Fin 2 → Real.Angle) (ω : ℝ),
      Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix B₀ ![witnessDelayA₁, witnessDelayA₂] Φ) := by
    intro Φ ω hmem
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two] at hmem
    let N : Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.I * (ω : ℂ)) • 1 - feedbackMatrix B₀ ![witnessDelayA₁, witnessDelayA₂] Φ
    have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 =
        ((Complex.I * (ω : ℂ) - 2) - ((Φ 1).toCircle : ℂ) / 4) *
          ((Complex.I * (ω : ℂ) + 2) - Complex.I * ((Φ 1).toCircle : ℂ) / 4) -
          ((Φ 0).toCircle : ℂ) / 4 := by
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, feedbackMatrix_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        B₀, witnessDelayA₁, witnessDelayA₂]
      norm_num
      ring
    have hz₁ : 2 ≤ |(Complex.I * (ω : ℂ) - 2).re| := by simp
    have hz₂ : 2 ≤ |(Complex.I * (ω : ℂ) + 2).re| := by simp
    exact det_twoDelay_pencil_ne_zero hz₁ hz₂ (Φ 0).toCircle (Φ 1).toCircle (hdet ▸ hmem)
  have h0_unit : IsUnit (feedbackMatrix B₀ ![witnessDelayA₁, witnessDelayA₂] 0) := by
    by_contra hnot_unit
    have hmem0 : Complex.I * ((0 : ℝ) : ℂ) ∈
        spectrum ℂ (feedbackMatrix B₀ ![witnessDelayA₁, witnessDelayA₂] 0) := by
      simpa using Matrix.zero_mem_spectrum_complex_iff_not_isUnit.2 hnot_unit
    exact hno_imag 0 0 hmem0
  have hhyp : IsAbsolutelyHyperbolic B₀ ![witnessDelayA₁, witnessDelayA₂] :=
    (isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance B₀ _).2
      ⟨h0_unit, fun Φ ω _ ↦ hno_imag Φ ω⟩
  have hnotAS : ¬ IsAbsolutelyStable B₀ ![witnessDelayA₁, witnessDelayA₂] := fun hAS ↦
    hnotH ((isAbsolutelyStable_iff_isHurwitz_and_isAbsolutelyHyperbolic B₀ _).1 hAS).1
  exact ⟨B₀, witnessDelayA₁, witnessDelayA₂, hnc₀₁, witnessDelayA₁_mul_ne, hnotH, hhyp, hnotAS⟩

end NoncommutingTwoDelayWitnesses

end ODE

end Papers.arxiv_2103_11670
