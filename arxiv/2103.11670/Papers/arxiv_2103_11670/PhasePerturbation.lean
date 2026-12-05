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

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Phase-Perturbation Spectral Classifications and Extended Singular Resolvent Criteria

This module establishes the complex-analytic phase-perturbation theory for complex matrix pencils
$A + e^{i\varphi} B$ and multi-delay torus feedback families
$S(\Phi) = A_0 + \sum_{k=1}^m e^{i\varphi_k} A_k$, together with the extended singular resolvent
and asymptotic continuous spectrum characterizations from Serhiy Yanchuk, Matthias Wolfrum,
Tiago Pereira, and Dmitry Turaev, *Absolute stability and absolute hyperbolicity in systems with
discrete time-delays* (`arXiv:2103.11670v1`):

1. **Single-phase Hurwitz and imaginary-spectrum classifications**
   (`Papers.arxiv_2103_11670.Matrix`): Hurwitz stability of $A$ from uniform phase-perturbed
   Hurwitz stability of $A + e^{i\varphi} B$, the sharp mutually exclusive trichotomy alongside its
   literal disjunction and overlap refutation, the imaginary-eigenvalue phase dichotomy when
   $i\omega_0 \in \sigma(A)$, and existence of a nonzero closed-right-half-plane eigenvalue under
   phase perturbation when $A$ is non-Hurwitz and nonsingular.
2. **Multi-delay torus feedback classifications and instantaneous stability**
   (`Papers.arxiv_2103_11670.ODE`): equivalence between uniform almost-Hurwitz stability of
   $S(\Phi)$ and absence of nonzero purely imaginary eigenvalues when $A_0$ is Hurwitz, the sharp
   mutually exclusive trichotomy alongside its literal disjunction and overlap refutation, the
   multi-delay imaginary-eigenvalue dichotomy, and instantaneous Hurwitz stability of $A_0$ from
   nonsingularity of $S(0)$ and uniform almost-Hurwitz stability of $S(\Phi)$.
3. **Extended singular resolvent and asymptotic continuous spectrum criteria**
   (`Papers.arxiv_2103_11670.ODE`): spectral duality between
   $e^{-i\varphi} \in \sigma((i\omega I - A_0)^{-1} A_1)$ and $i\omega \in \sigma(A_0 + e^{i\varphi}
   A_1)$,
   spectral-radius characterizations of uniform Hurwitz and almost-Hurwitz stability, the
   zero-frequency spectral bound `‖μ‖ ≤ 1`, and stability of the asymptotic continuous spectrum.

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_11670`:

* `Matrix.isHurwitz_of_forall_angle_add_smul`, `Matrix.hurwitz_add_angle_smul_trichotomy`,
  `Matrix.hurwitz_add_angle_smul_cases_mutually_exclusive`,
  `Matrix.hurwitz_add_angle_smul_literal_cases`,
  `Matrix.exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase`,
  `Matrix.not_hurwitz_add_angle_smul_literal_cases_mutually_exclusive`.
* `Matrix.imag_mem_spectrum_add_angle_smul_dichotomy`,
  `Matrix.imag_mem_spectrum_add_angle_smul_exclusive_dichotomy`,
  `Matrix.exists_fin_two_imag_mem_spectrum_both_cases`,
  `Matrix.exists_angle_not_isAlmostHurwitz_of_not_isHurwitz`.
* `ODE.forall_isAlmostHurwitz_feedbackMatrix_iff`, `ODE.feedbackMatrix_hurwitz_trichotomy`,
  `ODE.feedbackMatrix_hurwitz_cases_mutually_exclusive`,
  `ODE.feedbackMatrix_hurwitz_literal_cases`,
  `ODE.exists_fin_two_feedbackMatrix_resonance_and_literal_zero_phase`,
  `ODE.not_feedbackMatrix_hurwitz_literal_cases_mutually_exclusive`.
* `ODE.imag_mem_spectrum_feedbackMatrix_dichotomy`,
  `ODE.imag_mem_spectrum_feedbackMatrix_exclusive_dichotomy`,
  `ODE.exists_fin_two_feedbackMatrix_imag_both_cases`,
  `ODE.isHurwitz_of_isUnit_zero_and_forall_isAlmostHurwitz_feedbackMatrix`.
* `ODE.inv_angle_mem_spectrum_imag_resolvent_mul_iff`,
  `ODE.forall_spectralRadius_imag_resolvent_mul_lt_one_iff`,
  `ODE.forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff`,
  `ODE.norm_le_one_of_mem_spectrum_neg_inv_mul`,
  `ODE.forall_mem_asymptoticContinuousSpectrum_re_neg_iff`.

## Source correspondence

- Source file: `as-v15.tex` (`arXiv:2103.11670v1`).
- Section 4.1 unlabelled Lemma (`as-v15.tex`, lines 387–390):
  `Matrix.isHurwitz_of_forall_angle_add_smul`.
- Section 4.1 Lemma `` (`as-v15.tex`, lines 415–426):
  `Matrix.hurwitz_add_angle_smul_trichotomy`,
  `Matrix.hurwitz_add_angle_smul_cases_mutually_exclusive`,
  `Matrix.hurwitz_add_angle_smul_literal_cases`,
  `Matrix.exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase`,
  `Matrix.not_hurwitz_add_angle_smul_literal_cases_mutually_exclusive`.
- Section 4.2 Lemma `` (`as-v15.tex`, lines 499–513):
  `ODE.inv_angle_mem_spectrum_imag_resolvent_mul_iff`,
  `ODE.forall_spectralRadius_imag_resolvent_mul_lt_one_iff`,
  `ODE.forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff`,
  `ODE.norm_le_one_of_mem_spectrum_neg_inv_mul`.
- Section 4.3 asymptotic continuous spectrum stability (`as-v15.tex`, lines 606–619):
  `ODE.forall_mem_asymptoticContinuousSpectrum_re_neg_iff`.
- Section 5.1 Lemma `` (`as-v15.tex`, lines 714–723):
  `Matrix.imag_mem_spectrum_add_angle_smul_dichotomy`,
  `Matrix.imag_mem_spectrum_add_angle_smul_exclusive_dichotomy`,
  `Matrix.exists_fin_two_imag_mem_spectrum_both_cases`.
- Section 5.1 Lemma `` (`as-v15.tex`, lines 749–760):
  `ODE.forall_isAlmostHurwitz_feedbackMatrix_iff`, `ODE.feedbackMatrix_hurwitz_trichotomy`,
  `ODE.feedbackMatrix_hurwitz_cases_mutually_exclusive`,
  `ODE.feedbackMatrix_hurwitz_literal_cases`,
  `ODE.exists_fin_two_feedbackMatrix_resonance_and_literal_zero_phase`,
  `ODE.not_feedbackMatrix_hurwitz_literal_cases_mutually_exclusive`.
- Section 5.1 Lemma `` (`as-v15.tex`, lines 811–819):
  `ODE.imag_mem_spectrum_feedbackMatrix_dichotomy`,
  `ODE.imag_mem_spectrum_feedbackMatrix_exclusive_dichotomy`,
  `ODE.exists_fin_two_feedbackMatrix_imag_both_cases`.
- Section 6 Lemma `` (`as-v15.tex`, lines 1031–1037) and instantaneous stability
  implication (`as-v15.tex`, lines 1097–1129):
  `Matrix.exists_angle_not_isAlmostHurwitz_of_not_isHurwitz`,
  `ODE.isHurwitz_of_isUnit_zero_and_forall_isAlmostHurwitz_feedbackMatrix`.

## Formalization notes

- Mutual exclusivity in ``, ``,
  ``, and `` (`as-v15.tex`,
  `arXiv:2103.11670v1`):
  - In `` and ``, the source text describes
    Cases I, II, and III as mutually exclusive while stating Case III only via $0 \in \sigma(\cdot)$
    on the singular phase locus and Hurwitz stability off that locus. Without requiring
    almost-Hurwitz stability at the singular phases, $A = \mathrm{diag}(-1, -1 + i)$, $B = I_2$
    satisfies both Case II ($i \in \sigma(A + B)$ at $\varphi = 0$) and the literal Case III
    ($0 \in \sigma(A + B)$ at $\varphi = 0$ and $A + e^{i\varphi} B$ Hurwitz for $\varphi \ne 0$).
    Including `Matrix.IsAlmostHurwitz` on the singular phase set (matching Eqs. (4.4)–(4.5) in the
    source proof and its use in Section 6) restores pairwise mutual exclusivity; both the sharp
    trichotomy and the literal disjunction, together with `Fin 2` overlap witnesses and negations
    of universal mutual exclusivity, are formalized below.
  - In `` and ``, the source text describes
    Cases I and II as mutually exclusive, whereas $A = \mathrm{diag}(0, -1)$,
    $B = \mathrm{diag}(0, 2)$, $\omega_0 = 0$ satisfies both literal cases simultaneously
    ($0 \in \sigma(A + e^{i\varphi} B)$ for all $\varphi$ and
    $i\sqrt{3} \in \sigma(A + e^{i\pi/3} B)$). Both the exhaustive literal disjunction (sufficient
    for all downstream proofs) and the explicitly exclusive dichotomy, together with `Fin 2`
    overlap witnesses, are formalized below.
-/

public section

namespace Papers.arxiv_2103_11670

open Polynomial Set
open scoped _root_.Matrix

/-! ### Private Complex-Analytic and Polynomial Pencil Helpers -/

section AnalyticHelpers

private lemma eventually_exists_mem_ball_eq_zero_iff {X : Type*} [TopologicalSpace X]
    {p : X → ℂ → ℂ} {c : ℂ} {R : ℝ} {x₀ : X}
    (hf : ∀ x : X, AnalyticOnNhd ℂ (p x) (Metric.closedBall c R))
    (hcont : Continuous (fun q : X × ℂ ↦ p q.1 q.2))
    (hsphere : ∀ z ∈ Metric.sphere c R, p x₀ z ≠ 0) :
    ∀ᶠ x in nhds x₀,
      (∃ z ∈ Metric.ball c R, p x z = 0) ↔ (∃ z ∈ Metric.ball c R, p x₀ z = 0) := by
  have htube : ∀ᶠ x in nhds x₀, ∀ z ∈ Metric.sphere c R, ‖p x₀ z - p x z‖ < ‖p x₀ z‖ := by
    refine (isCompact_sphere c R).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hopen : IsOpen {q : X × ℂ | ‖p x₀ q.2 - p q.1 q.2‖ < ‖p x₀ q.2‖} :=
      isOpen_lt ((hcont.comp (continuous_const.prodMk continuous_snd)).sub hcont).norm
        (hcont.comp (continuous_const.prodMk continuous_snd)).norm
    exact hopen.mem_nhds (by simp [norm_pos_iff.2 (hsphere z hz)])
  exact htube.mono fun x hx ↦ (TauCeti.rouche_exists_eq_zero_iff (hf x₀) (hf x) hx).symm

private lemma isClopen_setOf_exists_mem_ball_eq_zero {X : Type*} [TopologicalSpace X]
    {p : X → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ x : X, AnalyticOnNhd ℂ (p x) (Metric.closedBall c R))
    (hcont : Continuous (fun q : X × ℂ ↦ p q.1 q.2))
    (hsphere : ∀ x : X, ∀ z ∈ Metric.sphere c R, p x z ≠ 0) :
    IsClopen {x : X | ∃ z ∈ Metric.ball c R, p x z = 0} := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    exact (eventually_exists_mem_ball_eq_zero_iff hf hcont (hsphere x₀)).mono
      fun _ hx hmem ↦ hx₀ (hx.1 hmem)
  · rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    exact (eventually_exists_mem_ball_eq_zero_iff hf hcont (hsphere x₀)).mono
      fun _ hx ↦ hx.2 hx₀

private lemma analyticOnNhd_det_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (M + z • N).det) s := by
  classical
  have heq : (fun z : ℂ ↦ (M + z • N).det) =
      fun z : ℂ ↦ ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, (M (σ i) i + z * N (σ i) i) := by
    ext z
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  intro z _
  have hterm : ∀ σ : Equiv.Perm ι,
      AnalyticAt ℂ (fun w : ℂ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : ι, (M (σ i) i + w * N (σ i) i)) z := fun σ ↦ by
    refine analyticAt_const.mul ?_
    have hprod : ∀ T : Finset ι,
        AnalyticAt ℂ (fun w : ℂ ↦ ∏ i ∈ T, (M (σ i) i + w * N (σ i) i)) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert a T ha ih =>
        simp only [Finset.prod_insert ha]
        exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).mul ih
    exact hprod Finset.univ
  have hsum : ∀ U : Finset (Equiv.Perm ι),
      AnalyticAt ℂ (fun w : ℂ ↦ ∑ σ ∈ U, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : ι, (M (σ i) i + w * N (σ i) i)) z := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert σ U hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  exact hsum Finset.univ

private lemma analyticOnNhd_det_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (M - z • N).det) s := by
  have heq : (fun z : ℂ ↦ (M - z • N).det) = fun z : ℂ ↦ (M + z • (-N)).det := by
    ext z; rw [smul_neg, sub_eq_add_neg]
  rw [heq]
  exact analyticOnNhd_det_add_smul M (-N) s

private lemma continuous_imag_pencil_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Continuous (fun q : ℝ × ℂ ↦
      ((Complex.I * (q.1 : ℂ)) • (1 : Matrix ι ι ℂ) - A - q.2 • B).det) := by
  have h1 : Continuous (fun q : ℝ × ℂ ↦ (Complex.I * (q.1 : ℂ)) • (1 : Matrix ι ι ℂ) - A) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul
      continuous_const).sub continuous_const
  exact (h1.sub (continuous_snd.smul continuous_const)).matrix_det

private noncomputable def pencilDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) : ℂ[X] :=
  (Matrix.of fun i j ↦ Polynomial.C (M i j) + Polynomial.X * Polynomial.C (N i j)).det

private lemma eval_pencilDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (z : ℂ) :
    (pencilDetPoly M N).eval z = (M + z • N).det := by
  unfold pencilDetPoly
  rw [Matrix.det_apply, Matrix.det_apply]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma degree_pencilDetPoly_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) :
    (pencilDetPoly M N).degree ≤ (Fintype.card ι : WithBot ℕ) := by
  unfold pencilDetPoly
  rw [Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsign : ∀ p : ℂ[X], (Equiv.Perm.sign σ • p).degree ≤ p.degree := fun p ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine (hsign _).trans ((Polynomial.degree_prod_le _ _).trans ?_)
  have hfactor : ∀ i ∈ (Finset.univ : Finset ι),
      ((Matrix.of fun r c ↦
        Polynomial.C (M r c) + Polynomial.X * Polynomial.C (N r c)) (σ i) i).degree ≤ 1 := by
    intro i _
    simp only [Matrix.of_apply]
    have h01 : (0 : WithBot ℕ) ≤ 1 := by decide
    refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans h01) ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add (@Polynomial.degree_X_le ℂ _)
      (Polynomial.degree_C_le (a := N (σ i) i))
  simpa using Finset.sum_le_card_nsmul Finset.univ _ (1 : WithBot ℕ) hfactor

private lemma card_roots_pencilDetPoly_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (hne : pencilDetPoly M N ≠ 0) :
    (pencilDetPoly M N).roots.card ≤ Fintype.card ι :=
  WithBot.coe_le_coe.1 ((Polynomial.card_roots hne).trans (degree_pencilDetPoly_le M N))

private lemma toCircle_coe_injective :
    Function.Injective (fun φ : Real.Angle ↦ (φ.toCircle : ℂ)) := fun _ _ h ↦ by
  simpa [Real.Angle.arg_toCircle] using congrArg (fun z : ℂ ↦ (Complex.arg z : Real.Angle)) h

private lemma exists_angle_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ φ : Real.Angle, (φ.toCircle : ℂ) = z := by
  refine ⟨(Complex.arg z : Real.Angle), ?_⟩
  have hnorm : ‖z‖ = 1 := by simpa using hz
  simpa [hnorm, Real.Angle.toCircle_coe, Circle.coe_exp] using Complex.norm_mul_exp_arg_mul_I z

private lemma infinite_realAngle : Infinite Real.Angle := by
  refine Infinite.of_injective (fun n : ℕ ↦ ((Real.pi / ((n : ℝ) + 2) : ℝ) : Real.Angle)) ?_
  intro a b hab
  have hcos := congrArg Real.Angle.cos hab
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe] at hcos
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_mem : Real.pi / ((a : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(div_pos hpi (by positivity)).le,
      (div_lt_self hpi (by linarith [Nat.cast_nonneg (α := ℝ) a])).le⟩
  have hb_mem : Real.pi / ((b : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(div_pos hpi (by positivity)).le,
      (div_lt_self hpi (by linarith [Nat.cast_nonneg (α := ℝ) b])).le⟩
  have heq := Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
  have hdiv := (div_eq_div_iff (by positivity : ((a : ℝ) + 2) ≠ 0)
    (by positivity : ((b : ℝ) + 2) ≠ 0)).1 heq
  have hreal : (a : ℝ) = b := by nlinarith [hpi.ne']
  exact_mod_cast hreal

private lemma exists_radius_forall_sphere_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (z₀ : ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ z ∈ Metric.sphere z₀ ε, P.eval z ≠ 0 := by
  classical
  let S : Finset ℝ := P.roots.toFinset.image (fun w ↦ dist w z₀)
  let f : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hdiv := (div_eq_div_iff (by positivity) (by positivity)).1 hab
    have hreal : (a : ℝ) = b := by nlinarith [hδ.ne']
    exact_mod_cast hreal
  let T : Finset ℝ := (Finset.range (S.card + 1)).image f
  have hnot_sub : ¬ T ⊆ S := fun hsub ↦ by
    have hcard_le := Finset.card_le_card hsub
    have hcard_T : T.card = S.card + 1 := by
      dsimp [T]; rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    omega
  rw [Finset.subset_iff] at hnot_sub
  push Not at hnot_sub
  obtain ⟨_, hr_T, hr_notMem⟩ := hnot_sub
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hr_T
  refine ⟨f n, div_pos hδ (by positivity),
    div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n]), fun z hz hroot ↦ hr_notMem ?_⟩
  exact Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 hroot),
    Metric.mem_sphere.1 hz⟩

open scoped Matrix.Norms.Operator in
private lemma not_exists_ball_det_eq_zero_of_large_freq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {ω : ℝ} (hω : ‖A‖ + ‖B‖ < |ω|) :
    ¬ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det = 0 := by
  rintro ⟨z, hz, hdet⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [Matrix.det_isEmpty] at hdet
  · rw [Metric.mem_ball, dist_zero_right] at hz
    rw [sub_sub, ← Matrix.mem_spectrum_complex_iff_det_eq_zero] at hdet
    have hnorm_le : ‖Complex.I * (ω : ℂ)‖ ≤ ‖A + z • B‖ := spectrum.norm_le_norm_of_mem hdet
    have hnorm_lhs : ‖Complex.I * (ω : ℂ)‖ = |ω| := by simp [Real.norm_eq_abs]
    have hnorm_rhs : ‖A + z • B‖ ≤ ‖A‖ + ‖B‖ := by
      have h1 := norm_add_le A (z • B)
      rw [norm_smul] at h1
      linarith [mul_le_of_le_one_left (norm_nonneg B) hz.le]
    linarith

open scoped Matrix.Norms.Operator in
private lemma not_exists_ball_det_eq_zero_of_ne_zero_freq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hno_res : ∀ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (A + (φ.toCircle : ℂ) • B))
    {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) :
    ¬ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      ((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det = 0 := by
  intro hex
  let p : ℝ → ℂ → ℂ := fun ω z ↦
    ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det
  have hp_an : ∀ ω : ℝ, AnalyticOnNhd ℂ (p ω) (Metric.closedBall (0 : ℂ) 1) := fun ω ↦
    analyticOnNhd_det_sub_smul ((Complex.I * (ω : ℂ)) • 1 - A) B (Metric.closedBall 0 1)
  have hsphere : ∀ ω : ℝ, ω ≠ 0 → ∀ z ∈ Metric.sphere (0 : ℂ) 1, p ω z ≠ 0 := by
    intro ω hω z hz hpz
    obtain ⟨φ, rfl⟩ := exists_angle_of_mem_sphere hz
    exact hno_res ω φ hω
      (Matrix.mem_spectrum_complex_iff_det_eq_zero.2 (by simpa [p, sub_sub] using hpz))
  rcases lt_or_gt_of_ne hω₀ with hneg | hpos
  · let X := Set.Iic ω₀
    have : PreconnectedSpace X := Subtype.preconnectedSpace (convex_Iic ω₀).isPreconnected
    have hclopen : IsClopen {x : X | ∃ z ∈ Metric.ball (0 : ℂ) 1, p x.1 z = 0} :=
      isClopen_setOf_exists_mem_ball_eq_zero (fun x ↦ hp_an x.1)
        ((continuous_imag_pencil_det A B).comp (continuous_subtype_val.prodMap continuous_id))
        (fun x ↦ hsphere x.1 (x.2.trans_lt hneg).ne)
    have huniv := hclopen.eq_univ ⟨⟨ω₀, le_rfl⟩, hex⟩
    let ω_far : ℝ := min ω₀ (-(‖A‖ + ‖B‖ + 1))
    have hmem : (⟨ω_far, min_le_left _ _⟩ : X) ∈ Set.univ := Set.mem_univ _
    rw [← huniv] at hmem
    have hge : ω_far ≤ -(‖A‖ + ‖B‖ + 1) := min_le_right _ _
    have hneg' : ω_far < 0 := by linarith [norm_nonneg A, norm_nonneg B]
    exact not_exists_ball_det_eq_zero_of_large_freq A B
      (by rw [abs_of_neg hneg']; linarith) hmem
  · let X := Set.Ici ω₀
    have : PreconnectedSpace X := Subtype.preconnectedSpace (convex_Ici ω₀).isPreconnected
    have hclopen : IsClopen {x : X | ∃ z ∈ Metric.ball (0 : ℂ) 1, p x.1 z = 0} :=
      isClopen_setOf_exists_mem_ball_eq_zero (fun x ↦ hp_an x.1)
        ((continuous_imag_pencil_det A B).comp (continuous_subtype_val.prodMap continuous_id))
        (fun x ↦ hsphere x.1 (hpos.trans_le x.2).ne')
    have huniv := hclopen.eq_univ ⟨⟨ω₀, le_rfl⟩, hex⟩
    let ω_far : ℝ := max ω₀ (‖A‖ + ‖B‖ + 1)
    have hmem : (⟨ω_far, le_max_left _ _⟩ : X) ∈ Set.univ := Set.mem_univ _
    rw [← huniv] at hmem
    have hge : ‖A‖ + ‖B‖ + 1 ≤ ω_far := le_max_right _ _
    have hpos' : 0 < ω_far := by linarith [norm_nonneg A, norm_nonneg B]
    exact not_exists_ball_det_eq_zero_of_large_freq A B
      (by rw [abs_of_pos hpos']; linarith) hmem

private lemma not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hP : pencilDetPoly (-A) (-B) ≠ 0)
    (hno_res : ∀ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (A + (φ.toCircle : ℂ) • B))
    (ω₀ : ℝ) :
    ¬ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      ((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det = 0 := by
  by_cases hω₀ : ω₀ ≠ 0
  · exact not_exists_ball_det_eq_zero_of_ne_zero_freq hno_res hω₀
  push Not at hω₀
  subst hω₀
  rintro ⟨z₀, hz₀, hdet₀⟩
  have hz₀_norm : ‖z₀‖ < 1 := by simpa using hz₀
  obtain ⟨ε, hε_pos, hε_lt, hsphere⟩ :=
    exists_radius_forall_sphere_ne_zero hP z₀ (sub_pos.2 hz₀_norm)
  let p : ℝ → ℂ → ℂ := fun ω z ↦
    ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det
  have hp0_eq : ∀ z : ℂ, p 0 z = (pencilDetPoly (-A) (-B)).eval z := fun z ↦ by
    rw [eval_pencilDetPoly]
    refine congrArg Matrix.det ?_
    ext i j; simp [sub_eq_add_neg]
  have hp_an : ∀ ω : ℝ, AnalyticOnNhd ℂ (p ω) (Metric.closedBall z₀ ε) := fun ω ↦
    analyticOnNhd_det_sub_smul ((Complex.I * (ω : ℂ)) • 1 - A) B (Metric.closedBall z₀ ε)
  have hev := eventually_exists_mem_ball_eq_zero_iff (x₀ := (0 : ℝ)) hp_an
    (continuous_imag_pencil_det A B) (fun z hz ↦ by rw [hp0_eq]; exact hsphere z hz)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos
  obtain ⟨z₁, hz₁, hp₁⟩ := (hδ hdist).2 ⟨z₀, Metric.mem_ball_self hε_pos, hdet₀⟩
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    have htri : ‖z₁‖ ≤ ‖z₁ - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z₁ - z₀) z₀
    linarith
  exact not_exists_ball_det_eq_zero_of_ne_zero_freq hno_res (half_pos hδ_pos).ne'
    ⟨z₁, hz₁_ball, hp₁⟩

private lemma pencilDetPoly_neg_ne_zero_of_zero_notMem_spectrum {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (h0 : (0 : ℂ) ∉ spectrum ℂ A)
    (B : Matrix ι ι ℂ) :
    pencilDetPoly (-A) (-B) ≠ 0 := by
  intro heq
  have hev := eval_pencilDetPoly (-A) (-B) 0
  rw [heq, Polynomial.eval_zero, zero_smul, add_zero] at hev
  exact h0 (Matrix.mem_spectrum_complex_iff_det_eq_zero.2 (by simpa using hev.symm))

private lemma isClopen_setOf_exists_re_pos_of_no_imag {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℂ} (hM : Continuous M)
    (hno_imag : ∀ x : X, ∀ ω : ℝ, Complex.I * (ω : ℂ) ∉ spectrum ℂ (M x)) :
    IsClopen {x : X | ∃ s ∈ spectrum ℂ (M x), 0 < s.re} := by
  let p : X → ℂ → ℂ := fun x z ↦ ((1 - M x) + z • (1 + M x)).det
  have hiff_ball : ∀ x : X,
      (∃ z ∈ Metric.ball (0 : ℂ) 1, p x z = 0) ↔ ∃ s ∈ spectrum ℂ (M x), 0 < s.re := by
    intro x
    constructor
    · rintro ⟨z, hz, hpz⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz1 : 1 - z ≠ 0 := fun h0 ↦ by
        rw [← sub_eq_zero.1 h0, norm_one] at hz
        exact lt_irrefl 1 hz
      let s : ℂ := (1 + z) / (1 - z)
      have hmat : (1 - M x) + z • (1 + M x) = (1 - z) • (s • 1 - M x) := by
        have hs_mul : (1 - z) * s = 1 + z := mul_div_cancel₀ _ hz1
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 : Matrix ι ι ℂ) i j * hs_mul.symm
      dsimp only [p] at hpz
      rw [hmat, Matrix.det_smul, mul_eq_zero] at hpz
      have hs_mem : s ∈ spectrum ℂ (M x) := Matrix.mem_spectrum_complex_iff_det_eq_zero.2
        (hpz.resolve_left (pow_ne_zero _ hz1))
      refine ⟨s, hs_mem, ?_⟩
      have hs_plus : s + 1 = 2 / (1 - z) := by dsimp [s]; field_simp [hz1]; ring
      have hs_minus : s - 1 = z * (2 / (1 - z)) := by dsimp [s]; field_simp [hz1]; ring
      have h2_ne : (2 : ℂ) / (1 - z) ≠ 0 := div_ne_zero two_ne_zero hz1
      have hlt_norm : ‖s - 1‖ < ‖s + 1‖ := by
        rw [hs_minus, hs_plus, norm_mul]
        exact mul_lt_of_lt_one_left (norm_pos_iff.2 h2_ne) hz
      have hsq_lt : ‖s - 1‖ ^ 2 < ‖s + 1‖ ^ 2 :=
        pow_lt_pow_left₀ hlt_norm (norm_nonneg _) (by decide)
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq_lt
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
        Complex.add_im, Complex.one_im, sub_zero, add_zero] at hsq_lt
      nlinarith
    · rintro ⟨s, hs_mem, hs_re⟩
      have hs_ne : s + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre; linarith
      let z : ℂ := (s - 1) / (s + 1)
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [z]
        rw [norm_div, div_lt_one (norm_pos_iff.2 hs_ne)]
        have hsq : ‖s - 1‖ ^ 2 < ‖s + 1‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
            Complex.add_im, Complex.one_im, sub_zero, add_zero]
          nlinarith
        nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
      refine ⟨z, hz_ball, ?_⟩
      have hrel : 1 + z = (1 - z) * s := by dsimp [z]; field_simp [hs_ne]; ring
      have hmat : (1 - M x) + z • (1 + M x) = (1 - z) • (s • 1 - M x) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 : Matrix ι ι ℂ) i j * hrel
      dsimp only [p]
      rw [hmat, Matrix.det_smul, Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hs_mem, mul_zero]
  have hsphere : ∀ x : X, ∀ z ∈ Metric.sphere (0 : ℂ) 1, p x z ≠ 0 := by
    intro x z hz hpz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    dsimp only [p] at hpz
    by_cases hz1 : z = 1
    · subst hz1
      have h2 : (1 - M x) + (1 : ℂ) • (1 + M x) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_smul]; ring
      rw [h2, Matrix.det_smul, Matrix.det_one, mul_one] at hpz
      exact pow_ne_zero _ two_ne_zero hpz
    · have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
      let s : ℂ := (1 + z) / (1 - z)
      have hmat : (1 - M x) + z • (1 + M x) = (1 - z) • (s • 1 - M x) := by
        have hs_mul : (1 - z) * s = 1 + z := mul_div_cancel₀ _ h1z_ne
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 : Matrix ι ι ℂ) i j * hs_mul.symm
      rw [hmat, Matrix.det_smul, mul_eq_zero] at hpz
      have hs_mem : s ∈ spectrum ℂ (M x) := Matrix.mem_spectrum_complex_iff_det_eq_zero.2
        (hpz.resolve_left (pow_ne_zero _ h1z_ne))
      have hs_minus : s - 1 = z * (s + 1) := by dsimp [s]; field_simp [h1z_ne]; ring
      have hsq_eq : ‖s - 1‖ ^ 2 = ‖s + 1‖ ^ 2 := by rw [hs_minus, norm_mul, hz, one_mul]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq_eq
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
        Complex.add_im, Complex.one_im, sub_zero, add_zero] at hsq_eq
      have hs_re : s.re = 0 := by nlinarith
      have hs_eq : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [hs_re]
      rw [hs_eq] at hs_mem
      exact hno_imag x s.im hs_mem
  have hp_cont : Continuous (fun q : X × ℂ ↦ p q.1 q.2) :=
    ((continuous_const.sub (hM.comp continuous_fst)).add
      (continuous_snd.smul (continuous_const.add (hM.comp continuous_fst)))).matrix_det
  have hclopen := isClopen_setOf_exists_mem_ball_eq_zero
    (fun _ ↦ analyticOnNhd_det_add_smul _ _ _) hp_cont hsphere
  have hset : {x : X | ∃ z ∈ Metric.ball (0 : ℂ) 1, p x z = 0} =
      {x : X | ∃ s ∈ spectrum ℂ (M x), 0 < s.re} := Set.ext hiff_ball
  rwa [hset] at hclopen

private lemma exists_imag_mem_spectrum_on_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : Matrix.IsHurwitz A) (hb_not : ¬ Matrix.IsHurwitz (A + (b : ℂ) • B)) :
    ∃ t ∈ Set.Icc (0 : ℝ) b, ∃ ω : ℝ, Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (t : ℂ) • B) := by
  by_contra! hno
  let X := Set.Icc (0 : ℝ) b
  have : PreconnectedSpace X := Subtype.preconnectedSpace (convex_Icc 0 b).isPreconnected
  let M : X → Matrix ι ι ℂ := fun x ↦ A + (x.1 : ℂ) • B
  have hM : Continuous M :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  have hclopen := isClopen_setOf_exists_re_pos_of_no_imag hM (fun x ω ↦ hno x.1 x.2 ω)
  rw [Matrix.isHurwitz_iff] at hb_not
  push Not at hb_not
  obtain ⟨s, hs, hs_re⟩ := hb_not
  rcases eq_or_lt_of_le hs_re with hs_eq | hs_pos
  · have hs_im : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [← hs_eq]
    rw [hs_im] at hs
    exact hno b ⟨hb, le_rfl⟩ s.im hs
  · have huniv := hclopen.eq_univ ⟨⟨b, hb, le_rfl⟩, s, hs, hs_pos⟩
    have hmem0 : (⟨0, le_rfl, hb⟩ : X) ∈ Set.univ := Set.mem_univ _
    rw [← huniv] at hmem0
    obtain ⟨s₀, hs₀, hs₀_re⟩ := hmem0
    have hs₀' : s₀ ∈ spectrum ℂ A := by simpa [M] using hs₀
    exact (Matrix.isHurwitz_iff.1 h0 s₀ hs₀').not_gt hs₀_re

open scoped Matrix.Norms.Operator in
private lemma exists_lt_one_re_pos_of_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {s₁ : ℂ} (hs₁ : s₁ ∈ spectrum ℂ (A + B)) (hre : 0 < s₁.re) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ s ∈ spectrum ℂ (A + (t : ℂ) • B), 0 < s.re := by
  have hP_ne : pencilDetPoly (-A - B) (1 : Matrix ι ι ℂ) ≠ 0 := by
    intro h0
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · have hev0 := eval_pencilDetPoly (-A - B) 1 0
      rw [h0, Polynomial.eval_zero] at hev0
      simp [Matrix.det_isEmpty] at hev0
    · let w : ℂ := ((‖A + B‖ + 1 : ℝ) : ℂ)
      have hev := eval_pencilDetPoly (-A - B) 1 w
      rw [h0, Polynomial.eval_zero] at hev
      have hw_mem : w ∈ spectrum ℂ (A + B) := by
        rw [Matrix.mem_spectrum_complex_iff_det_eq_zero]
        have hmat : -A - B + w • (1 : Matrix ι ι ℂ) = w • 1 - (A + B) := by abel
        rw [← hmat]; exact hev.symm
      have hle := spectrum.norm_le_norm_of_mem hw_mem
      have hnorm : ‖w‖ = ‖A + B‖ + 1 := by
        dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  obtain ⟨ε, hε_pos, hε_lt, hsphere⟩ := exists_radius_forall_sphere_ne_zero hP_ne s₁ hre
  let p : ℝ → ℂ → ℂ := fun t z ↦ (z • (1 : Matrix ι ι ℂ) - (A + (t : ℂ) • B)).det
  have hp1_eq : ∀ z : ℂ, p 1 z = (pencilDetPoly (-A - B) 1).eval z := fun z ↦ by
    rw [eval_pencilDetPoly]
    refine congrArg Matrix.det ?_
    ext i j; simp [sub_eq_add_neg]; ring
  have hp_an : ∀ t : ℝ, AnalyticOnNhd ℂ (p t) (Metric.closedBall s₁ ε) := fun t ↦ by
    have heq : p t = fun z ↦ (-(A + (t : ℂ) • B) + z • (1 : Matrix ι ι ℂ)).det := by
      ext z; simp [p, sub_eq_add_neg, add_comm]
    rw [heq]; exact analyticOnNhd_det_add_smul _ _ _
  have hp_cont : Continuous (fun q : ℝ × ℂ ↦ p q.1 q.2) :=
    ((continuous_snd.smul continuous_const).sub
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul
        continuous_const))).matrix_det
  have hev := eventually_exists_mem_ball_eq_zero_iff (x₀ := (1 : ℝ)) hp_an hp_cont
    (fun z hz ↦ by rw [hp1_eq]; exact hsphere z hz)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t₁ : ℝ := max (1 / 2) (1 - δ / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht₁_lt : t₁ < 1 := max_lt (by norm_num) (by linarith)
  have ht₁_dist : dist t₁ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht₁_lt), neg_sub]
    linarith [le_max_right (1 / 2) (1 - δ / 2)]
  have hs₁_root : p 1 s₁ = 0 := by
    simpa [p] using Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hs₁
  obtain ⟨s, hs_ball, hpt₁⟩ := (hδ ht₁_dist).2 ⟨s₁, Metric.mem_ball_self hε_pos, hs₁_root⟩
  refine ⟨t₁, ht₁_pos, ht₁_lt, s, Matrix.mem_spectrum_complex_iff_det_eq_zero.2 hpt₁, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hs_ball
  have hre_diff : |s.re - s₁.re| ≤ ‖s - s₁‖ := by
    simpa [← Complex.sub_re] using Complex.abs_re_le_norm (s - s₁)
  linarith [(abs_le.1 hre_diff).1]

private lemma add_add_smul_neg {ι : Type*} (A N : Matrix ι ι ℂ) (s : ℝ) :
    (A + N) + (s : ℂ) • (-N) = A + ((1 - s : ℝ) : ℂ) • N := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma imag_notMem_of_isAlmostHurwitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Matrix.IsAlmostHurwitz M) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.I * (ω : ℂ) ∉ spectrum ℂ M := by
  intro hmem
  have hne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω)
  have hlt := Matrix.isAlmostHurwitz_iff.1 hM _ hmem hne
  simp at hlt

private lemma isAlmostHurwitz_add_angle_smul_of_no_resonance {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : Matrix.IsHurwitz A) {B : Matrix ι ι ℂ}
    (hno_res : ∀ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (A + (φ.toCircle : ℂ) • B))
    (φ : Real.Angle) :
    Matrix.IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B) := by
  rw [Matrix.isAlmostHurwitz_iff]
  intro s₁ hs₁ hs₁_ne
  by_contra! hs₁_re
  rcases eq_or_lt_of_le hs₁_re with hs₁_eq | hs₁_pos
  · have hs₁_im : s₁ = Complex.I * (s₁.im : ℂ) := by apply Complex.ext <;> simp [← hs₁_eq]
    have him_ne : s₁.im ≠ 0 := by
      intro him0
      apply hs₁_ne
      rw [hs₁_im, him0]
      simp
    rw [hs₁_im] at hs₁
    exact hno_res s₁.im φ him_ne hs₁
  · obtain ⟨t₁, ht₁_pos, ht₁_lt, s', hs'_mem, hs'_re⟩ :=
      exists_lt_one_re_pos_of_re_pos hs₁ hs₁_pos
    have ht₁_not : ¬ Matrix.IsHurwitz (A + (t₁ : ℂ) • ((φ.toCircle : ℂ) • B)) := fun hH ↦
      (Matrix.isHurwitz_iff.1 hH s' hs'_mem).not_gt hs'_re
    obtain ⟨t₀, ht₀_mem, ω₀, hω₀_mem⟩ :=
      exists_imag_mem_spectrum_on_Icc ht₁_pos.le hA ht₁_not
    let z₀ : ℂ := (t₀ : ℂ) * (φ.toCircle : ℂ)
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [z₀]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht₀_mem.1]
      exact ht₀_mem.2.trans_lt ht₁_lt
    have hz₀_det : ((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A - z₀ • B).det = 0 := by
      rw [sub_sub, ← Matrix.mem_spectrum_complex_iff_det_eq_zero]
      simpa [z₀, mul_smul] using hω₀_mem
    exact not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero
      (pencilDetPoly_neg_ne_zero_of_zero_notMem_spectrum hA.zero_notMem_spectrum B)
      hno_res ω₀ ⟨z₀, hz₀_ball, hz₀_det⟩

private lemma re_toCircle_lt_one_of_ne_zero {φ : Real.Angle} (hφ : φ ≠ 0) :
    ((φ.toCircle : ℂ)).re < 1 := by
  let z : ℂ := (φ.toCircle : ℂ)
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  rcases eq_or_lt_of_le (by nlinarith : z.re ≤ 1) with heq | hlt
  · exfalso
    have hz1 : z = 1 := by
      apply Complex.ext
      · simpa using heq
      · simp; nlinarith
    exact hφ (toCircle_coe_injective (by simpa [z] using hz1))
  · exact hlt

private lemma diagonal_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (i : ι) :
    d i ∈ spectrum ℂ (Matrix.diagonal d) := by
  rw [Matrix.mem_spectrum_complex_iff_det_eq_zero]
  have hdiag : d i • (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
      Matrix.diagonal (fun j ↦ d i - d j) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private lemma diagonal_add_smul_diagonal {ι : Type*} [DecidableEq ι]
    (d₁ d₂ : ι → ℂ) (c : ℂ) :
    Matrix.diagonal d₁ + c • Matrix.diagonal d₂ =
      Matrix.diagonal (fun i ↦ d₁ i + c * d₂ i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

end AnalyticHelpers

/-! ### Single-Phase Perturbation Theorems and Sharpness Counterexamples -/

namespace Matrix

section SinglePhasePerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
/-- **Hurwitz stability from uniform phase-perturbed Hurwitz stability.** If the phase-perturbed
matrix `A + e^{i φ} • B` is Hurwitz for every `φ : Real.Angle`, then `A` itself is Hurwitz. -/
theorem isHurwitz_of_forall_angle_add_smul {A B : Matrix ι ι ℂ}
    (h : ∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)) : IsHurwitz A := by
  by_contra hnot
  have h0_hurwitz : IsHurwitz (A + B) := by simpa using h 0
  have h1_not : ¬ IsHurwitz ((A + B) + ((1 : ℝ) : ℂ) • (-B)) := by simpa using hnot
  obtain ⟨s, hs, ω₀, hω₀⟩ := exists_imag_mem_spectrum_on_Icc zero_le_one h0_hurwitz h1_not
  let t : ℝ := 1 - s
  have ht_nonneg : 0 ≤ t := sub_nonneg.2 hs.2
  have ht_lt_one : t < 1 := by
    by_contra! hge
    have hs0 : s = 0 := by linarith [hs.1]
    subst hs0
    exact h0_hurwitz.imag_notMem_spectrum ω₀ (by simpa using hω₀)
  rw [add_add_smul_neg A B s] at hω₀
  let p : ℝ → ℂ → ℂ := fun ω z ↦
    ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A - z • B).det
  have hsphere : ∀ ω : ℝ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, p ω z ≠ 0 := by
    intro ω z hz hpz
    obtain ⟨φ, rfl⟩ := exists_angle_of_mem_sphere hz
    exact (h φ).imag_notMem_spectrum ω
      (Matrix.mem_spectrum_complex_iff_det_eq_zero.2 (by simpa [p, sub_sub] using hpz))
  have hclopen := isClopen_setOf_exists_mem_ball_eq_zero
    (fun ω : ℝ ↦ analyticOnNhd_det_sub_smul ((Complex.I * (ω : ℂ)) • 1 - A) B
      (Metric.closedBall (0 : ℂ) 1))
    (continuous_imag_pencil_det A B) hsphere
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht_nonneg]
    exact ht_lt_one
  have ht_det : p ω₀ (t : ℂ) = 0 := by
    simpa [p, t, sub_sub] using Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hω₀
  have huniv := hclopen.eq_univ ⟨ω₀, ⟨(t : ℂ), ht_ball, ht_det⟩⟩
  let ω_far : ℝ := ‖A‖ + ‖B‖ + 1
  have hmem_far : ω_far ∈ Set.univ := Set.mem_univ _
  rw [← huniv] at hmem_far
  have hpos : 0 < ω_far := by linarith [norm_nonneg A, norm_nonneg B]
  exact not_exists_ball_det_eq_zero_of_large_freq A B
    (by rw [abs_of_pos hpos]; linarith) hmem_far

/-- **Sharp single-phase Hurwitz perturbation trichotomy.** For any Hurwitz matrix `A` and complex
matrix `B`, one of three cases holds:
(I) `A + e^{i φ} • B` is Hurwitz for all `φ : Real.Angle`;
(II) there exist `ω ≠ 0` and `φ : Real.Angle` with `i ω ∈ spectrum ℂ (A + e^{i φ} • B)`; or
(III) there exists a nonempty finite set `S` of at most `Fintype.card ι` phases such that
`A + e^{i φ} • B` has `0` in its spectrum and is almost Hurwitz on `S`, and is Hurwitz outside
`S`. -/
theorem hurwitz_add_angle_smul_trichotomy {A : Matrix ι ι ℂ} (hA : IsHurwitz A)
    (B : Matrix ι ι ℂ) :
    (∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)) ∨
      (∃ (ω : ℝ) (φ : Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∨
      (∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card ι ∧
        (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B) ∧
          IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B)) ∧
        (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B))) := by
  by_cases hI : ∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)
  · exact Or.inl hI
  by_cases hII : ∃ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)
  · exact Or.inr (Or.inl hII)
  refine Or.inr (Or.inr ?_)
  push Not at hI hII
  obtain ⟨φ₀, hφ₀⟩ := hI
  have hAH : ∀ φ : Real.Angle, IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B) :=
    isAlmostHurwitz_add_angle_smul_of_no_resonance hA (fun ω φ hω ↦ hII ω φ hω)
  classical
  let P : ℂ[X] := pencilDetPoly A B
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hev := eval_pencilDetPoly A B 0
    rw [show pencilDetPoly A B = P from rfl, h0, Polynomial.eval_zero, zero_smul, add_zero] at hev
    exact hA.det_ne_zero hev.symm
  let S : Finset Real.Angle :=
    P.roots.toFinset.preimage (fun φ : Real.Angle ↦ (φ.toCircle : ℂ)) toCircle_coe_injective.injOn
  have hmem_S : ∀ φ : Real.Angle,
      φ ∈ S ↔ (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B) := fun φ ↦ by
    rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def, eval_pencilDetPoly, Matrix.zero_mem_spectrum_complex_iff_det_eq_zero]
  have hφ₀_S : φ₀ ∈ S := by
    rw [hmem_S]; by_contra h0
    exact hφ₀ (Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH φ₀, h0⟩)
  have hcard_le : S.card ≤ P.roots.toFinset.card := by
    rw [Finset.card_preimage]; exact Finset.card_filter_le _ _
  have hcard : S.card ≤ Fintype.card ι :=
    hcard_le.trans ((Multiset.toFinset_card_le _).trans (card_roots_pencilDetPoly_le hP_ne))
  exact ⟨S, ⟨φ₀, hφ₀_S⟩, hcard, fun φ hφ ↦ ⟨(hmem_S φ).1 hφ, hAH φ⟩, fun φ hφ ↦
    Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH φ, mt (hmem_S φ).2 hφ⟩⟩

/-- **Pairwise mutual exclusivity of the sharp single-phase Hurwitz trichotomy.** No two of the
three branches in `Matrix.hurwitz_add_angle_smul_trichotomy` can hold simultaneously. -/
theorem hurwitz_add_angle_smul_cases_mutually_exclusive (A B : Matrix ι ι ℂ) :
    ¬ ((∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)) ∧
        ∃ (ω : ℝ) (φ : Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
    ¬ ((∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)) ∧
        ∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card ι ∧
          (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B) ∧
            IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B)) ∧
          (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B))) ∧
    ¬ ((∃ (ω : ℝ) (φ : Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
        ∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card ι ∧
          (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B) ∧
            IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B)) ∧
          (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B))) := by
  refine ⟨fun ⟨hI, ω, φ, _, hmem⟩ ↦ (hI φ).imag_notMem_spectrum ω hmem,
    fun ⟨hI, _, ⟨φ, hφ⟩, _, hS, _⟩ ↦ (hI φ).zero_notMem_spectrum (hS φ hφ).1, ?_⟩
  rintro ⟨⟨ω, φ, hω, hmem⟩, S, _, _, hS, hnotS⟩
  by_cases hφ : φ ∈ S
  · exact imag_notMem_of_isAlmostHurwitz (hS φ hφ).2 hω hmem
  · exact (hnotS φ hφ).imag_notMem_spectrum ω hmem

/-- **Literal exhaustive single-phase Hurwitz disjunction.** For any Hurwitz matrix `A` and complex
matrix `B`, one of the three literal source cases holds (omitting `IsAlmostHurwitz` on `S`). -/
theorem hurwitz_add_angle_smul_literal_cases {A : Matrix ι ι ℂ} (hA : IsHurwitz A)
    (B : Matrix ι ι ℂ) :
    (∀ φ : Real.Angle, IsHurwitz (A + (φ.toCircle : ℂ) • B)) ∨
      (∃ (ω : ℝ) (φ : Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∨
      (∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card ι ∧
        (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
        (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B))) := by
  rcases hurwitz_add_angle_smul_trichotomy hA B with hI | hII | ⟨S, hne, hcard, hS, hnotS⟩
  · exact Or.inl hI
  · exact Or.inr (Or.inl hII)
  · exact Or.inr (Or.inr ⟨S, hne, hcard, fun φ hφ ↦ (hS φ hφ).1, hnotS⟩)

/-- **Overlap counterexample for the literal single-phase trichotomy on `Fin 2`.** There exist
`2 × 2` complex matrices `A` and `B` (`A = diag(-1, -1 + i)`, `B = 1`) such that `A` is Hurwitz
while both the nonzero imaginary resonance branch and the literal singular-phase branch (`S = {0}`
without `IsAlmostHurwitz`) hold simultaneously. -/
theorem exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, IsHurwitz A ∧
      (∃ (ω : ℝ) (φ : Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
      (∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card (Fin 2) ∧
        (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
        (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B))) := by
  let dA : Fin 2 → ℂ := ![-1, -1 + Complex.I]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal dA
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hpencil : ∀ φ : Real.Angle,
      A + (φ.toCircle : ℂ) • B = Matrix.diagonal (fun i ↦ dA i + (φ.toCircle : ℂ)) := fun φ ↦ by
    dsimp [A, B]; rw [← Matrix.diagonal_one, diagonal_add_smul_diagonal]; simp
  refine ⟨A, B, ?_, ⟨1, 0, one_ne_zero, ?_⟩, ⟨{0}, Finset.singleton_nonempty 0, by decide, ?_, ?_⟩⟩
  · rw [Matrix.isHurwitz_diagonal_iff, Fin.forall_fin_two]; simp [dA]
  · rw [hpencil 0]
    simpa [dA] using diagonal_mem_spectrum
      (fun i : Fin 2 ↦ dA i + ((0 : Real.Angle).toCircle : ℂ)) 1
  · intro φ hφ
    rw [Finset.mem_singleton.1 hφ, hpencil 0]
    simpa [dA] using diagonal_mem_spectrum
      (fun i : Fin 2 ↦ dA i + ((0 : Real.Angle).toCircle : ℂ)) 0
  · intro φ hφ
    have hre := re_toCircle_lt_one_of_ne_zero (Finset.mem_singleton.not.1 hφ)
    rw [hpencil φ, Matrix.isHurwitz_diagonal_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp [dA] <;> linarith

/-- The literal Case II and Case III branches are not universally mutually exclusive. -/
theorem not_hurwitz_add_angle_smul_literal_cases_mutually_exclusive :
    ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsHurwitz A →
      ¬ ((∃ (ω : ℝ) (φ : Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
        (∃ S : Finset Real.Angle, S.Nonempty ∧ S.card ≤ Fintype.card (Fin n) ∧
          (∀ φ ∈ S, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
          (∀ φ : Real.Angle, φ ∉ S → IsHurwitz (A + (φ.toCircle : ℂ) • B)))) :=
  fun h ↦ let ⟨A, B, hA, hII, hIII⟩ :=
    exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase; h 2 A B hA ⟨hII, hIII⟩

/-- **Single-phase imaginary-eigenvalue dichotomy.** If `i ω₀ ∈ spectrum ℂ A`, then for every
matrix `B`, either `A + e^{i φ} • B` admits a nonzero purely imaginary eigenvalue `i ω` (`ω ≠ 0`)
at some phase `φ`, or `ω₀ = 0` and `0 ∈ spectrum ℂ (A + e^{i φ} • B)` for all `φ : Real.Angle`. -/
theorem imag_mem_spectrum_add_angle_smul_dichotomy {A : Matrix ι ι ℂ} {ω₀ : ℝ}
    (hω₀ : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A) (B : Matrix ι ι ℂ) :
    (∃ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∨
      (ω₀ = 0 ∧ ∀ φ : Real.Angle, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) := by
  by_cases hI : ∃ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)
  · exact Or.inl hI
  refine Or.inr ?_
  push Not at hI
  have hdet0 : ((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A - (0 : ℂ) • B).det = 0 := by
    simpa using Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hω₀
  have hω₀_zero : ω₀ = 0 := by
    by_contra hne
    exact not_exists_ball_det_eq_zero_of_ne_zero_freq (fun ω φ hω ↦ hI ω φ hω) hne
      ⟨0, by simp, hdet0⟩
  subst hω₀_zero
  have hP0 : pencilDetPoly (-A) (-B) = 0 := by
    by_contra hP_ne
    exact not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero hP_ne
      (fun ω φ hω ↦ hI ω φ hω) 0 ⟨0, by simp, hdet0⟩
  refine ⟨rfl, fun φ ↦ ?_⟩
  rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, zero_smul, zero_sub]
  have hev := eval_pencilDetPoly (-A) (-B) (φ.toCircle : ℂ)
  rw [hP0, Polynomial.eval_zero] at hev
  rw [neg_add, ← smul_neg, hev]

/-- **Mutually exclusive single-phase imaginary-eigenvalue dichotomy.** If `i ω₀ ∈ spectrum ℂ A`,
then for every `B`, either `A + e^{i φ} • B` has a nonzero purely imaginary eigenvalue for some
phase `φ`, or no such nonzero purely imaginary eigenvalue exists for any phase, `ω₀ = 0`, and `0`
belongs to `spectrum ℂ (A + e^{i φ} • B)` for every `φ : Real.Angle`. -/
theorem imag_mem_spectrum_add_angle_smul_exclusive_dichotomy {A : Matrix ι ι ℂ} {ω₀ : ℝ}
    (hω₀ : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A) (B : Matrix ι ι ℂ) :
    (∃ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∨
      (ω₀ = 0 ∧ (∀ φ : Real.Angle, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
        ∀ (ω : ℝ) (φ : Real.Angle),
          ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) := by
  by_cases hI : ∃ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)
  · exact Or.inl hI
  · obtain ⟨h0, hall⟩ := (imag_mem_spectrum_add_angle_smul_dichotomy hω₀ B).resolve_left hI
    push Not at hI
    exact Or.inr ⟨h0, hall, fun ω φ hω ↦ hI ω φ hω⟩

/-- **Overlap counterexample for the literal single-phase imaginary-eigenvalue dichotomy on
`Fin 2`.** For `A = diag(0, -1)`, `B = diag(0, 2)`, and `ω₀ = 0`, one has `i ω₀ ∈ spectrum ℂ A`
while both literal branches of `Matrix.imag_mem_spectrum_add_angle_smul_dichotomy` hold
simultaneously. -/
theorem exists_fin_two_imag_mem_spectrum_both_cases :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (ω₀ : ℝ),
      Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A ∧
      (∃ (ω : ℝ) (φ : Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) ∧
      (ω₀ = 0 ∧ ∀ φ : Real.Angle, (0 : ℂ) ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B)) := by
  let dA : Fin 2 → ℂ := ![0, -1]
  let dB : Fin 2 → ℂ := ![0, 2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal dA
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal dB
  have hpencil : ∀ φ : Real.Angle,
      A + (φ.toCircle : ℂ) • B = Matrix.diagonal (fun i ↦ dA i + (φ.toCircle : ℂ) * dB i) :=
    fun φ ↦ diagonal_add_smul_diagonal dA dB (φ.toCircle : ℂ)
  refine ⟨A, B, 0, by simpa [A, dA] using diagonal_mem_spectrum dA 0, ?_, rfl, fun φ ↦ ?_⟩
  · let φ₀ : Real.Angle := ((Real.pi / 3 : ℝ) : Real.Angle)
    refine ⟨Real.sqrt 3, φ₀, by positivity, ?_⟩
    rw [hpencil φ₀]
    have hφ₀ : (φ₀.toCircle : ℂ) = (1 : ℂ) / 2 + ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      rw [Real.Angle.coe_toCircle]
      simp only [φ₀, Real.Angle.cos_coe, Real.Angle.sin_coe,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hentry : dA 1 + (φ₀.toCircle : ℂ) * dB 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
      dsimp [dA, dB]; rw [hφ₀]; ring
    rw [← hentry]
    exact diagonal_mem_spectrum (fun i ↦ dA i + (φ₀.toCircle : ℂ) * dB i) 1
  · rw [hpencil φ]
    simpa [dA, dB] using diagonal_mem_spectrum (fun i ↦ dA i + (φ.toCircle : ℂ) * dB i) 0

/-- **Existence of a nonzero closed-right-half-plane eigenvalue under phase perturbation.** If `A`
is not Hurwitz and `0 ∉ spectrum ℂ A`, then for every matrix `B` there exists a phase
`φ : Real.Angle` such that `A + e^{i φ} • B` is not Hurwitz and possesses a nonzero eigenvalue with
nonnegative real part. -/
theorem exists_angle_not_isAlmostHurwitz_of_not_isHurwitz {A : Matrix ι ι ℂ}
    (hA : ¬ IsHurwitz A) (h0 : (0 : ℂ) ∉ spectrum ℂ A) (B : Matrix ι ι ℂ) :
    ∃ φ : Real.Angle, ¬ IsHurwitz (A + (φ.toCircle : ℂ) • B) ∧
      ∃ s ∈ spectrum ℂ (A + (φ.toCircle : ℂ) • B), s ≠ 0 ∧ 0 ≤ s.re := by
  suffices hex : ∃ φ : Real.Angle, ¬ IsAlmostHurwitz (A + (φ.toCircle : ℂ) • B) by
    obtain ⟨φ, hnotAH⟩ := hex
    have hnotH : ¬ IsHurwitz (A + (φ.toCircle : ℂ) • B) := fun hH ↦ hnotAH hH.isAlmostHurwitz
    rw [Matrix.isAlmostHurwitz_iff] at hnotAH
    push Not at hnotAH
    obtain ⟨s, hs, hs_ne, hs_re⟩ := hnotAH
    exact ⟨φ, hnotH, s, hs, hs_ne, hs_re⟩
  by_contra! hAH
  have hno_res : ∀ (ω : ℝ) (φ : Real.Angle),
      ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (A + (φ.toCircle : ℂ) • B) :=
    fun _ φ hω ↦ imag_notMem_of_isAlmostHurwitz (hAH φ) hω
  have hA_no_imag : ∀ ω : ℝ, Complex.I * (ω : ℂ) ∉ spectrum ℂ A := fun ω hmem ↦ by
    have hω_ne : ω ≠ 0 := fun hω0 ↦ h0 (by simpa [hω0] using hmem)
    rcases imag_mem_spectrum_add_angle_smul_dichotomy hmem B with ⟨ω', φ, hω', hmem'⟩ | ⟨hω0, _⟩
    · exact hno_res ω' φ hω' hmem'
    · exact hω_ne hω0
  classical
  let P : ℂ[X] := pencilDetPoly A B
  have hP_ne : P ≠ 0 := fun heq ↦ by
    have hev := eval_pencilDetPoly A B 0
    rw [show pencilDetPoly A B = P from rfl, heq, Polynomial.eval_zero, zero_smul, add_zero] at hev
    exact h0 (Matrix.zero_mem_spectrum_complex_iff_det_eq_zero.2 hev.symm)
  let S : Finset Real.Angle :=
    P.roots.toFinset.preimage (fun φ : Real.Angle ↦ (φ.toCircle : ℂ)) toCircle_coe_injective.injOn
  have : Infinite Real.Angle := infinite_realAngle
  obtain ⟨φ₁, hφ₁_notMem⟩ := Infinite.exists_notMem_finset S
  have hφ₁_zero_notMem : (0 : ℂ) ∉ spectrum ℂ (A + (φ₁.toCircle : ℂ) • B) := fun hmem0 ↦
    hφ₁_notMem <| Finset.mem_preimage.2 <| Multiset.mem_toFinset.2 <|
      (Polynomial.mem_roots hP_ne).2 <| by
        rw [Polynomial.IsRoot.def, eval_pencilDetPoly]
        exact Matrix.zero_mem_spectrum_complex_iff_det_eq_zero.1 hmem0
  have hM₀ : IsHurwitz (A + (φ₁.toCircle : ℂ) • B) :=
    Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH φ₁, hφ₁_zero_notMem⟩
  have hM₁_not : ¬ IsHurwitz ((A + (φ₁.toCircle : ℂ) • B) +
      ((1 : ℝ) : ℂ) • (-((φ₁.toCircle : ℂ) • B))) := by simpa using hA
  obtain ⟨s, hs, ω₀, hω₀_mem⟩ := exists_imag_mem_spectrum_on_Icc zero_le_one hM₀ hM₁_not
  let t : ℝ := 1 - s
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hA_no_imag ω₀ (by simpa using hω₀_mem)).elim
    · linarith
  have ht_lt_one : t < 1 := by
    rcases eq_or_lt_of_le hs.1 with h0_eq | hgt
    · rw [← h0_eq] at hω₀_mem
      exact (hM₀.imag_notMem_spectrum ω₀ (by simpa using hω₀_mem)).elim
    · linarith
  rw [add_add_smul_neg A ((φ₁.toCircle : ℂ) • B) s, ← mul_smul] at hω₀_mem
  let z₀ : ℂ := ((1 - s : ℝ) : ℂ) * (φ₁.toCircle : ℂ)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [z₀]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact ht_lt_one
  have hz₀_det : ((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A - z₀ • B).det = 0 := by
    simpa [z₀, sub_sub] using Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hω₀_mem
  exact not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero
    (pencilDetPoly_neg_ne_zero_of_zero_notMem_spectrum h0 B) hno_res ω₀ ⟨z₀, hz₀_ball, hz₀_det⟩

end SinglePhasePerturbation

end Matrix

/-! ### Multi-Delay Torus Feedback Classifications and Extended Singular Resolvent Criteria -/

namespace ODE

section MultiDelayPhasePerturbation

private lemma feedbackMatrix_const {ι : Type*} {m : ℕ} (A₀ : Matrix ι ι ℂ)
    (A : Fin m → Matrix ι ι ℂ) (ψ : Real.Angle) :
    ODE.feedbackMatrix A₀ A (fun _ ↦ ψ) = A₀ + (ψ.toCircle : ℂ) • ∑ k : Fin m, A k := by
  simpa using ODE.feedbackMatrix_add_const A₀ A 0 ψ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Equivalence between uniform almost-Hurwitz feedback stability and absence of resonances.**
When `A₀` is Hurwitz, the feedback matrix `feedbackMatrix A₀ A Φ` is almost Hurwitz for every
`Φ : Fin m → Real.Angle` if and only if no nonzero purely imaginary number `i ω` (`ω ≠ 0`) lies in
`spectrum ℂ (feedbackMatrix A₀ A Φ)` for any `Φ`. -/
theorem forall_isAlmostHurwitz_feedbackMatrix_iff {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀)
    (A : Fin m → Matrix ι ι ℂ) :
    (∀ Φ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ)) ↔
      ∀ (Φ : Fin m → Real.Angle) (ω : ℝ),
        ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ) := by
  refine ⟨fun hAH Φ _ hω ↦ imag_notMem_of_isAlmostHurwitz (hAH Φ) hω, fun hno_res Φ ↦ ?_⟩
  let BΦ : Matrix ι ι ℂ := ∑ k : Fin m, ((Φ k).toCircle : ℂ) • A k
  have hshift : ∀ ψ : Real.Angle,
      A₀ + (ψ.toCircle : ℂ) • BΦ = ODE.feedbackMatrix A₀ A (fun k ↦ Φ k + ψ) :=
    fun ψ ↦ (ODE.feedbackMatrix_add_const A₀ A Φ ψ).symm
  have hΦ_eq : ODE.feedbackMatrix A₀ A Φ = A₀ + ((0 : Real.Angle).toCircle : ℂ) • BΦ := by
    simpa using (hshift 0).symm
  rw [hΦ_eq]
  rcases Matrix.hurwitz_add_angle_smul_trichotomy hA₀ BΦ with hI | ⟨ω, ψ, hω, hmem⟩ |
      ⟨S, _, _, hS, hnotS⟩
  · exact (hI 0).isAlmostHurwitz
  · rw [hshift ψ] at hmem; exact (hno_res (fun k ↦ Φ k + ψ) ω hω hmem).elim
  · by_cases h0 : (0 : Real.Angle) ∈ S
    · exact (hS 0 h0).2
    · exact (hnotS 0 h0).isAlmostHurwitz

/-- **Sharp multi-delay feedback Hurwitz trichotomy.** For any Hurwitz matrix `A₀` and delay
matrices `A : Fin m → Matrix ι ι ℂ`, one of three cases holds:
(I) `feedbackMatrix A₀ A Φ` is Hurwitz for all `Φ : Fin m → Real.Angle`;
(II) there exist `ω ≠ 0` and `Φ` such that `i ω ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)`; or
(III) there exists a nonempty proper subset `T₀` of `(Fin m → Real.Angle)` on which
`feedbackMatrix A₀ A Φ` has `0` in its spectrum and is almost Hurwitz, while outside `T₀` it is
Hurwitz. -/
theorem feedbackMatrix_hurwitz_trichotomy {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀)
    (A : Fin m → Matrix ι ι ℂ) :
    (∀ Φ : Fin m → Real.Angle, Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∨
      (∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∨
      (∃ T₀ : Set (Fin m → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
        (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ) ∧
          Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∧
        (∀ Φ : Fin m → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ))) := by
  by_cases hI : ∀ Φ : Fin m → Real.Angle, Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ)
  · exact Or.inl hI
  by_cases hII : ∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)
  · exact Or.inr (Or.inl hII)
  refine Or.inr (Or.inr ?_)
  push Not at hI hII
  obtain ⟨Φ₀, hΦ₀⟩ := hI
  have hAH : ∀ Φ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ) :=
    (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ A).2 (fun Φ ω hω ↦ hII ω Φ hω)
  let T₀ : Set (Fin m → Real.Angle) := {Φ | (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)}
  have hΦ₀_mem : Φ₀ ∈ T₀ := by
    by_contra h0
    exact hΦ₀ (Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH Φ₀, h0⟩)
  have hne_univ : T₀ ≠ Set.univ := fun huniv ↦ by
    let B₀ : Matrix ι ι ℂ := ∑ k : Fin m, A k
    have hall_zero : ∀ ψ : Real.Angle, (0 : ℂ) ∈ spectrum ℂ (A₀ + (ψ.toCircle : ℂ) • B₀) := by
      intro ψ
      rw [← feedbackMatrix_const A₀ A ψ]
      have hmem_univ : (fun _ : Fin m ↦ ψ) ∈ Set.univ := Set.mem_univ _
      rwa [← huniv] at hmem_univ
    rcases Matrix.hurwitz_add_angle_smul_trichotomy hA₀ B₀ with hB_I | ⟨ω, ψ, hω, hmem⟩ |
        ⟨S, _, _, _, hnotS⟩
    · exact (hB_I 0).zero_notMem_spectrum (hall_zero 0)
    · rw [← feedbackMatrix_const A₀ A ψ] at hmem
      exact hII ω (fun _ ↦ ψ) hω hmem
    · have : Infinite Real.Angle := infinite_realAngle
      obtain ⟨ψ, hψ_notMem⟩ := Infinite.exists_notMem_finset S
      exact (hnotS ψ hψ_notMem).zero_notMem_spectrum (hall_zero ψ)
  exact ⟨T₀, ⟨Φ₀, hΦ₀_mem⟩, hne_univ, fun Φ hΦ ↦ ⟨hΦ, hAH Φ⟩, fun Φ hΦ ↦
    Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH Φ, hΦ⟩⟩

/-- **Pairwise mutual exclusivity of the sharp multi-delay feedback Hurwitz trichotomy.** No two of
the three branches in `ODE.feedbackMatrix_hurwitz_trichotomy` can hold simultaneously. -/
theorem feedbackMatrix_hurwitz_cases_mutually_exclusive (A₀ : Matrix ι ι ℂ)
    (A : Fin m → Matrix ι ι ℂ) :
    ¬ ((∀ Φ : Fin m → Real.Angle, Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∧
        ∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
    ¬ ((∀ Φ : Fin m → Real.Angle, Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∧
        ∃ T₀ : Set (Fin m → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
          (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ) ∧
            Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∧
          (∀ Φ : Fin m → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ))) ∧
    ¬ ((∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
        ∃ T₀ : Set (Fin m → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
          (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ) ∧
            Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∧
          (∀ Φ : Fin m → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ))) := by
  refine ⟨fun ⟨hI, ω, Φ, _, hmem⟩ ↦ (hI Φ).imag_notMem_spectrum ω hmem,
    fun ⟨hI, _, ⟨Φ, hΦ⟩, _, hT₀, _⟩ ↦ (hI Φ).zero_notMem_spectrum (hT₀ Φ hΦ).1, ?_⟩
  rintro ⟨⟨ω, Φ, hω, hmem⟩, T₀, _, _, hT₀, hnotT₀⟩
  by_cases hΦ : Φ ∈ T₀
  · exact imag_notMem_of_isAlmostHurwitz (hT₀ Φ hΦ).2 hω hmem
  · exact (hnotT₀ Φ hΦ).imag_notMem_spectrum ω hmem

/-- **Literal exhaustive multi-delay feedback Hurwitz disjunction.** For any Hurwitz matrix `A₀`
and delay matrices `A`, one of the three literal source cases holds (omitting `IsAlmostHurwitz` on
`T₀`). -/
theorem feedbackMatrix_hurwitz_literal_cases {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀)
    (A : Fin m → Matrix ι ι ℂ) :
    (∀ Φ : Fin m → Real.Angle, Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ)) ∨
      (∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∨
      (∃ T₀ : Set (Fin m → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
        (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
        (∀ Φ : Fin m → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ))) := by
  rcases feedbackMatrix_hurwitz_trichotomy hA₀ A with hI | hII | ⟨T₀, hne, hproper, hT₀, hnotT₀⟩
  · exact Or.inl hI
  · exact Or.inr (Or.inl hII)
  · exact Or.inr (Or.inr ⟨T₀, hne, hproper, fun Φ hΦ ↦ (hT₀ Φ hΦ).1, hnotT₀⟩)

/-- **Overlap counterexample for the literal multi-delay feedback trichotomy (`Fin 2`, `m = 1`).**
There exist `2 × 2` matrices `A₀` and `A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ` such that `A₀` is
Hurwitz while both the nonzero imaginary resonance branch and the literal singular-phase branch hold
simultaneously. -/
theorem exists_fin_two_feedbackMatrix_resonance_and_literal_zero_phase :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsHurwitz A₀ ∧
      (∃ (ω : ℝ) (Φ : Fin 1 → Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
      (∃ T₀ : Set (Fin 1 → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
        (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
        (∀ Φ : Fin 1 → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (ODE.feedbackMatrix A₀ A Φ))) := by
  obtain ⟨A₀, B, hA₀, ⟨ω, φ, hω, hres⟩, ⟨S, ⟨φ₀, hφ₀⟩, _, hS, hnotS⟩⟩ :=
    Matrix.exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase
  let T₀ : Set (Fin 1 → Real.Angle) := {Φ | Φ 0 ∈ S}
  have hne_univ : T₀ ≠ Set.univ := fun huniv ↦ by
    have : Infinite Real.Angle := infinite_realAngle
    obtain ⟨ψ, hψ_notMem⟩ := Infinite.exists_notMem_finset S
    have hmem_univ : (fun _ : Fin 1 ↦ ψ) ∈ Set.univ := Set.mem_univ _
    rw [← huniv] at hmem_univ
    exact hψ_notMem hmem_univ
  refine ⟨A₀, fun _ ↦ B, hA₀, ⟨ω, fun _ ↦ φ, hω, by rwa [ODE.feedbackMatrix_fin_one]⟩,
    ⟨T₀, ⟨fun _ ↦ φ₀, hφ₀⟩, hne_univ, fun Φ hΦ ↦ ?_, fun Φ hΦ ↦ ?_⟩⟩
  · rw [ODE.feedbackMatrix_fin_one]; exact hS (Φ 0) hΦ
  · rw [ODE.feedbackMatrix_fin_one]; exact hnotS (Φ 0) hΦ

/-- The literal Case II and Case III feedback branches are not universally mutually exclusive. -/
theorem not_feedbackMatrix_hurwitz_literal_cases_mutually_exclusive :
    ¬ ∀ (n m : ℕ) (A₀ : Matrix (Fin n) (Fin n) ℂ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      Matrix.IsHurwitz A₀ →
      ¬ ((∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
          ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)) ∧
        (∃ T₀ : Set (Fin m → Real.Angle), T₀.Nonempty ∧ T₀ ≠ Set.univ ∧
          (∀ Φ ∈ T₀, (0 : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)) ∧
          (∀ Φ : Fin m → Real.Angle, Φ ∉ T₀ → Matrix.IsHurwitz (feedbackMatrix A₀ A Φ)))) :=
  fun h ↦ let ⟨A₀, A, hA₀, hII, hIII⟩ :=
    exists_fin_two_feedbackMatrix_resonance_and_literal_zero_phase; h 2 1 A₀ A hA₀ ⟨hII, hIII⟩

/-- **Multi-delay imaginary-eigenvalue dichotomy.** If `i ω₀ ∈ spectrum ℂ A₀`, then for every
family of delay matrices `A : Fin m → Matrix ι ι ℂ`, either `feedbackMatrix A₀ A Φ` admits a
nonzero purely imaginary eigenvalue `i ω` (`ω ≠ 0`) at some `Φ`, or `ω₀ = 0` and
`0 ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)` for all `Φ : Fin m → Real.Angle`. -/
theorem imag_mem_spectrum_feedbackMatrix_dichotomy {A₀ : Matrix ι ι ℂ} {ω₀ : ℝ}
    (hω₀ : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A₀) (A : Fin m → Matrix ι ι ℂ) :
    (∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∨
      (ω₀ = 0 ∧ ∀ Φ : Fin m → Real.Angle, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) := by
  by_cases hI : ∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)
  · exact Or.inl hI
  refine Or.inr ?_
  push Not at hI
  have hfor_Φ : ∀ Φ : Fin m → Real.Angle,
      ω₀ = 0 ∧ ∀ ψ : Real.Angle,
        (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A (fun k ↦ Φ k + ψ)) := fun Φ ↦ by
    let BΦ : Matrix ι ι ℂ := ∑ k : Fin m, ((Φ k).toCircle : ℂ) • A k
    rcases Matrix.imag_mem_spectrum_add_angle_smul_dichotomy hω₀ BΦ with ⟨ω, ψ, hω, hmem⟩ |
        ⟨h0, hall⟩
    · rw [← ODE.feedbackMatrix_add_const A₀ A Φ ψ] at hmem
      exact (hI ω (fun k ↦ Φ k + ψ) hω hmem).elim
    · exact ⟨h0, fun ψ ↦ by rw [ODE.feedbackMatrix_add_const A₀ A Φ ψ]; exact hall ψ⟩
  exact ⟨(hfor_Φ 0).1, fun Φ ↦ by simpa using (hfor_Φ Φ).2 0⟩

/-- **Mutually exclusive multi-delay imaginary-eigenvalue dichotomy.** If `i ω₀ ∈ spectrum ℂ A₀`,
then either `feedbackMatrix A₀ A Φ` admits a nonzero purely imaginary eigenvalue for some `Φ`, or
no such nonzero purely imaginary eigenvalue exists for any `Φ`, `ω₀ = 0`, and
`0 ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)` for all `Φ : Fin m → Real.Angle`. -/
theorem imag_mem_spectrum_feedbackMatrix_exclusive_dichotomy {A₀ : Matrix ι ι ℂ} {ω₀ : ℝ}
    (hω₀ : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A₀) (A : Fin m → Matrix ι ι ℂ) :
    (∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∨
      (ω₀ = 0 ∧ (∀ Φ : Fin m → Real.Angle, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
        ∀ (ω : ℝ) (Φ : Fin m → Real.Angle),
          ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) := by
  by_cases hI : ∃ (ω : ℝ) (Φ : Fin m → Real.Angle),
      ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)
  · exact Or.inl hI
  · obtain ⟨h0, hall⟩ := (imag_mem_spectrum_feedbackMatrix_dichotomy hω₀ A).resolve_left hI
    push Not at hI
    exact Or.inr ⟨h0, hall, fun ω Φ hω ↦ hI ω Φ hω⟩

/-- **Overlap counterexample for the literal multi-delay imaginary-eigenvalue dichotomy
(`Fin 2`, `m = 1`).** There exist `2 × 2` matrices `A₀`, `A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ`,
and `ω₀ : ℝ` such that `i ω₀ ∈ spectrum ℂ A₀` while both literal branches of
`ODE.imag_mem_spectrum_feedbackMatrix_dichotomy` hold simultaneously. -/
theorem exists_fin_two_feedbackMatrix_imag_both_cases :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (ω₀ : ℝ),
      Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ A₀ ∧
      (∃ (ω : ℝ) (Φ : Fin 1 → Real.Angle),
        ω ≠ 0 ∧ Complex.I * (ω : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) ∧
      (ω₀ = 0 ∧
        ∀ Φ : Fin 1 → Real.Angle, (0 : ℂ) ∈ spectrum ℂ (ODE.feedbackMatrix A₀ A Φ)) := by
  obtain ⟨A₀, B, ω₀, hω₀, ⟨ω, φ, hω, hres⟩, h0, hall⟩ :=
    Matrix.exists_fin_two_imag_mem_spectrum_both_cases
  exact ⟨A₀, fun _ ↦ B, ω₀, hω₀, ⟨ω, fun _ ↦ φ, hω, by rwa [ODE.feedbackMatrix_fin_one]⟩,
    h0, fun Φ ↦ by rw [ODE.feedbackMatrix_fin_one]; exact hall (Φ 0)⟩

/-- **Instantaneous Hurwitz stability from zero-phase nonsingularity and uniform almost-Hurwitz
feedback stability.** If `feedbackMatrix A₀ A 0` is nonsingular (`IsUnit`) and
`feedbackMatrix A₀ A Φ` is almost Hurwitz for every `Φ : Fin m → Real.Angle`, then `A₀` is
Hurwitz. -/
theorem isHurwitz_of_isUnit_zero_and_forall_isAlmostHurwitz_feedbackMatrix
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    (h0 : IsUnit (ODE.feedbackMatrix A₀ A 0))
    (hAH : ∀ Φ : Fin m → Real.Angle, Matrix.IsAlmostHurwitz (ODE.feedbackMatrix A₀ A Φ)) :
    Matrix.IsHurwitz A₀ := by
  by_contra hnotH
  by_cases h0_mem : (0 : ℂ) ∈ spectrum ℂ A₀
  · have hmem_im : Complex.I * ((0 : ℝ) : ℂ) ∈ spectrum ℂ A₀ := by simpa using h0_mem
    rcases imag_mem_spectrum_feedbackMatrix_dichotomy hmem_im A with ⟨_, Φ, hω, hres⟩ | ⟨_, hall⟩
    · exact imag_notMem_of_isAlmostHurwitz (hAH Φ) hω hres
    · exact Matrix.zero_mem_spectrum_complex_iff_not_isUnit.1 (hall 0) h0
  · obtain ⟨ψ, _, s, hs_mem, hs_ne, hs_re⟩ :=
      Matrix.exists_angle_not_isAlmostHurwitz_of_not_isHurwitz hnotH h0_mem (∑ k : Fin m, A k)
    rw [← feedbackMatrix_const A₀ A ψ] at hs_mem
    exact (Matrix.isAlmostHurwitz_iff.1 (hAH (fun _ ↦ ψ)) s hs_mem hs_ne).not_ge hs_re

end MultiDelayPhasePerturbation

section ExtendedSingularAndAsymptoticSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_spectrum_imag_resolvent_mul_iff_det_eq_zero {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (A₁ : Matrix ι ι ℂ) (ω : ℝ) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) ↔
      ((Complex.I * (ω : ℂ)) • 1 - A₀ - μ⁻¹ • A₁).det = 0 := by
  let R : Matrix ι ι ℂ := (Complex.I * (ω : ℂ)) • 1 - A₀
  have hR_det_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 (hA₀.isUnit_imag_sub ω)
  have hR_det_ne : R.det ≠ 0 := isUnit_iff_ne_zero.1 hR_det_unit
  have hrhs : μ • (R - μ⁻¹ • A₁) = μ • R - A₁ := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  have hmul : R * (μ • (1 : Matrix ι ι ℂ) - R⁻¹ * A₁) = μ • (R - μ⁻¹ • A₁) := by
    rw [hrhs, mul_sub, Algebra.mul_smul_comm, mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hR_det_unit, one_mul]
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_smul] at hdet_eq
  rw [Matrix.mem_spectrum_complex_iff_det_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · dsimp [R] at hdet_eq ⊢; rw [h0, mul_zero] at hdet_eq
    exact (mul_eq_zero.1 hdet_eq.symm).resolve_left (pow_ne_zero _ hμ)
  · dsimp [R] at hdet_eq ⊢; rw [h0, mul_zero] at hdet_eq
    exact (mul_eq_zero.1 hdet_eq).resolve_left hR_det_ne

private lemma spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one
    (M : Matrix ι ι ℂ) :
    spectralRadius ℂ M < 1 ↔ ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1 :=
  (Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one M).symm.trans
    (Matrix.isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one M)

/-- **Spectral duality between the imaginary-axis resolvent pencil and phase perturbation.** When
`A₀` is Hurwitz, `e^{-i φ}` belongs to `spectrum ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁)` if and
only if `Complex.I * ω` belongs to `spectrum ℂ (A₀ + e^{i φ} • A₁)`. -/
theorem inv_angle_mem_spectrum_imag_resolvent_mul_iff {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (A₁ : Matrix ι ι ℂ) (ω : ℝ) (φ : Real.Angle) :
    ((-φ).toCircle : ℂ) ∈ spectrum ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) ↔
      Complex.I * (ω : ℂ) ∈ spectrum ℂ (A₀ + (φ.toCircle : ℂ) • A₁) := by
  have hμ_ne : ((-φ).toCircle : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hμ_inv : ((-φ).toCircle : ℂ)⁻¹ = (φ.toCircle : ℂ) := by
    rw [Real.Angle.toCircle_neg, Circle.coe_inv, inv_inv]
  rw [mem_spectrum_imag_resolvent_mul_iff_det_eq_zero hA₀ A₁ ω hμ_ne, hμ_inv,
    Matrix.mem_spectrum_complex_iff_det_eq_zero, sub_sub]

/-- **Spectral-radius criterion for uniform single-delay phase almost-Hurwitz stability.** When
`A₀` is Hurwitz, `spectralRadius ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁) < 1` holds for every
nonzero `ω : ℝ` if and only if `A₀ + e^{i φ} • A₁` is almost Hurwitz for every `φ : Real.Angle`. -/
theorem forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (A₁ : Matrix ι ι ℂ) :
    (∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1) ↔
      (∀ φ : Real.Angle, Matrix.IsAlmostHurwitz (A₀ + (φ.toCircle : ℂ) • A₁)) := by
  simp_rw [spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one]
  constructor
  · intro hsr
    refine isAlmostHurwitz_add_angle_smul_of_no_resonance hA₀ fun ω φ hω hmem ↦ ?_
    have hlt := hsr ω hω ((-φ).toCircle : ℂ)
      ((inv_angle_mem_spectrum_imag_resolvent_mul_iff hA₀ A₁ ω φ).2 hmem)
    rw [Circle.norm_coe] at hlt
    exact lt_irrefl 1 hlt
  · intro hAH ω hω μ hμ
    have hno_res : ∀ (ω' : ℝ) (φ : Real.Angle),
        ω' ≠ 0 → Complex.I * (ω' : ℂ) ∉ spectrum ℂ (A₀ + (φ.toCircle : ℂ) • A₁) :=
      fun _ φ hω' ↦ imag_notMem_of_isAlmostHurwitz (hAH φ) hω'
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · by_contra! hge
      have hdet := (mem_spectrum_imag_resolvent_mul_iff_det_eq_zero hA₀ A₁ ω hμ0).1 hμ
      have hinv_le : ‖μ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
      rcases eq_or_lt_of_le hinv_le with hinv_eq | hinv_lt
      · have hsp : μ⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]; exact hinv_eq
        obtain ⟨φ, hφ_eq⟩ := exists_angle_of_mem_sphere hsp
        have hmem : Complex.I * (ω : ℂ) ∈ spectrum ℂ (A₀ + (φ.toCircle : ℂ) • A₁) := by
          rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, ← sub_sub, hφ_eq]
          exact hdet
        exact hno_res ω φ hω hmem
      · exact not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero
          (pencilDetPoly_neg_ne_zero_of_zero_notMem_spectrum hA₀.zero_notMem_spectrum A₁)
          hno_res ω ⟨μ⁻¹, by simpa using hinv_lt, hdet⟩

/-- **Zero-frequency eigenvalue modulus bound for the singular map matrix `(-A₀)⁻¹ * A₁`.** When
`A₀` is Hurwitz and `spectralRadius ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁) < 1` holds for all
`ω ≠ 0`, every eigenvalue `μ ∈ spectrum ℂ ((-A₀)⁻¹ * A₁)` satisfies `‖μ‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_neg_inv_mul {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀)
    {A₁ : Matrix ι ι ℂ}
    (h : ∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((-A₀)⁻¹ * A₁)) :
    ‖μ‖ ≤ 1 := by
  by_contra! hgt
  have hμ_ne : μ ≠ 0 := by rintro rfl; simp at hgt; linarith
  have hinv_lt : ‖μ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
  have hμ_mem0 : μ ∈ spectrum ℂ (((Complex.I * ((0 : ℝ) : ℂ)) • 1 - A₀)⁻¹ * A₁) := by
    simpa using hμ
  have hdet := (mem_spectrum_imag_resolvent_mul_iff_det_eq_zero hA₀ A₁ 0 hμ_ne).1 hμ_mem0
  have hAH := (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hA₀ A₁).1 h
  exact not_exists_ball_det_eq_zero_of_pencilDetPoly_ne_zero
    (pencilDetPoly_neg_ne_zero_of_zero_notMem_spectrum hA₀.zero_notMem_spectrum A₁)
    (fun _ φ hω' ↦ imag_notMem_of_isAlmostHurwitz (hAH φ) hω') 0
    ⟨μ⁻¹, by simpa using hinv_lt, hdet⟩

/-- **Spectral-radius criterion for uniform single-delay phase Hurwitz stability.** When `A₀` is
Hurwitz, `spectralRadius ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁) < 1` holds for every `ω : ℝ` if and
only if `A₀ + e^{i φ} • A₁` is Hurwitz for every `φ : Real.Angle`. -/
theorem forall_spectralRadius_imag_resolvent_mul_lt_one_iff {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (A₁ : Matrix ι ι ℂ) :
    (∀ ω : ℝ, spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1) ↔
      (∀ φ : Real.Angle, Matrix.IsHurwitz (A₀ + (φ.toCircle : ℂ) • A₁)) := by
  constructor
  · intro hsr φ
    have hAH := (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hA₀ A₁).1
      (fun ω _ ↦ hsr ω) φ
    refine Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum.2 ⟨hAH, fun h0 ↦ ?_⟩
    have h0_im : Complex.I * ((0 : ℝ) : ℂ) ∈ spectrum ℂ (A₀ + (φ.toCircle : ℂ) • A₁) := by
      simpa using h0
    have hmem := (inv_angle_mem_spectrum_imag_resolvent_mul_iff hA₀ A₁ 0 φ).2 h0_im
    have hlt := (spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one _).1 (hsr 0) _ hmem
    rw [Circle.norm_coe] at hlt
    exact lt_irrefl 1 hlt
  · intro hH ω
    have hne0 := (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hA₀ A₁).2
      fun φ ↦ (hH φ).isAlmostHurwitz
    by_cases hω : ω ≠ 0
    · exact hne0 ω hω
    · push Not at hω; subst hω
      rw [spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one]
      intro μ hμ
      have hμ' : μ ∈ spectrum ℂ ((-A₀)⁻¹ * A₁) := by simpa using hμ
      rcases eq_or_lt_of_le (norm_le_one_of_mem_spectrum_neg_inv_mul hA₀ hne0 hμ') with heq | hlt
      · exfalso
        obtain ⟨φ, hφ_eq⟩ := exists_angle_of_mem_sphere (by simpa using heq)
        have hmem_neg : ((-(-φ)).toCircle : ℂ) ∈
            spectrum ℂ (((Complex.I * ((0 : ℝ) : ℂ)) • 1 - A₀)⁻¹ * A₁) := by
          simpa [neg_neg, hφ_eq] using hμ
        exact (hH (-φ)).imag_notMem_spectrum 0
          ((inv_angle_mem_spectrum_imag_resolvent_mul_iff hA₀ A₁ 0 (-φ)).1 hmem_neg)
      · exact hlt

/-- **Asymptotic continuous spectrum criterion for the nonzero-frequency resolvent condition.**
When `A₀` is Hurwitz and `0 < τ`, one has
`spectralRadius ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁) < 1` for all `ω ≠ 0` if and only if every
nonzero element `z ∈ ODE.asymptoticContinuousSpectrum A₀ A₁ τ` has strictly negative real part
(`z.re < 0`). -/
theorem forall_mem_asymptoticContinuousSpectrum_re_neg_iff {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) (A₁ : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 < τ) :
    (∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1) ↔
      (∀ z ∈ ODE.asymptoticContinuousSpectrum A₀ A₁ τ, z ≠ 0 → z.re < 0) := by
  constructor
  · intro hsr z hz hz_ne
    rw [ODE.mem_asymptoticContinuousSpectrum_iff] at hz
    obtain ⟨ω, Y, hY_ne, hdet, rfl⟩ := hz
    have hY_pos : 0 < ‖Y‖ := norm_pos_iff.2 hY_ne
    have hμ_mem : Y⁻¹ ∈ spectrum ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) :=
      (mem_spectrum_imag_resolvent_mul_iff_det_eq_zero hA₀ A₁ ω (inv_ne_zero hY_ne)).2
        (by simpa using hdet)
    have hY_gt_one : 1 < ‖Y‖ := by
      by_cases hω : ω ≠ 0
      · have hlt := (spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one _).1
          (hsr ω hω) Y⁻¹ hμ_mem
        rw [norm_inv] at hlt
        exact (inv_lt_one₀ hY_pos).1 hlt
      · push Not at hω; subst hω
        have hle := norm_le_one_of_mem_spectrum_neg_inv_mul hA₀ hsr (by simpa using hμ_mem)
        rw [norm_inv] at hle
        rcases eq_or_lt_of_le ((inv_le_one₀ hY_pos).1 hle) with heq | hgt
        · exact (hz_ne (by simp [← heq])).elim
        · exact hgt
    have hre : ((((-Real.log ‖Y‖) / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ)).re =
        (-Real.log ‖Y‖) / τ := by simp
    rw [hre]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos hY_gt_one)) hτ
  · intro hasymp ω hω
    rw [spectralRadius_lt_one_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · let Y : ℂ := μ⁻¹
      have hY_ne : Y ≠ 0 := inv_ne_zero hμ0
      have hdet : ((Complex.I * (ω : ℂ)) • 1 - A₀ - Y • A₁).det = 0 :=
        (mem_spectrum_imag_resolvent_mul_iff_det_eq_zero hA₀ A₁ ω hμ0).1 hμ
      let z : ℂ := (((-Real.log ‖Y‖) / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ)
      have hz_mem : z ∈ ODE.asymptoticContinuousSpectrum A₀ A₁ τ :=
        ODE.mem_asymptoticContinuousSpectrum_iff.2 ⟨ω, Y, hY_ne, hdet, rfl⟩
      have hz_ne : z ≠ 0 := fun hz0 ↦ hω (by simpa [z] using congrArg Complex.im hz0)
      have hz_re : (-Real.log ‖Y‖) / τ < 0 := by simpa [z] using hasymp z hz_mem hz_ne
      have hneg : -Real.log ‖Y‖ < 0 := by
        have hmul := (div_lt_iff₀ hτ).1 hz_re
        linarith
      have hY_gt_one : 1 < ‖Y‖ :=
        (Real.log_pos_iff (norm_pos_iff.2 hY_ne).le).1 (neg_lt_zero.1 hneg)
      dsimp [Y] at hY_gt_one
      rw [norm_inv] at hY_gt_one
      exact (one_lt_inv₀ (norm_pos_iff.2 hμ0)).1 hY_gt_one

end ExtendedSingularAndAsymptoticSpectrum

end ODE

end Papers.arxiv_2103_11670
