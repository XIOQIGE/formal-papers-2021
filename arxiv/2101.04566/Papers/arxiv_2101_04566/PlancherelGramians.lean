module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, "Frequency Limited H_2 Optimal Model
   Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiGeneralizedSylvester
public import Papers.arxiv_2101_04566.FilterLimits
public import Papers.arxiv_2101_04566.FrequencyLimited
public import Papers.arxiv_2101_04566.InfiniteHorizon

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Filter Limits, Plancherel Gramian Equivalence, and Real $\mathcal{H}_2$ Duality

This module bridges the frequency-domain and time-domain Gramian theories of Sections 2 and 3 of
Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain,
*Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`) under standard Lean axioms:

1. **General Hurwitz pencil filter limits and infinite-horizon frequency Lyapunov equations**:
   * `tendsto_freqLimitedFilterLeft_atTop` and `tendsto_freqLimitedFilterRight_atTop`: for every
     Hurwitz pencil `(E, A)` (via complex Schur triangularization), the symmetric
     frequency-limited filters on $[-R, R]$ converge to $\frac{1}{2} I_n$ as $R \to +\infty$.
   * `tendsto_freqLimitedCtrlGramian_atTop` and `tendsto_freqLimitedObsGramian_atTop`: convergence
     of $(P_{[-R, R]}, Q_{[-R, R]})$ to `(infiniteFreqCtrlGramian, infiniteFreqObsGramian)`.
   * `infiniteFreqCtrlGramian_lyap` and `infiniteFreqObsGramian_lyap`: direct proof that the
     frequency-domain infinite-horizon Gramians solve \eqref{eq:stablyapunov}.
2. **Unique solvability of infinite-horizon and frequency-limited complex Lyapunov equations**:
   * `existsUnique_infiniteFreqCtrlLyap`, `existsUnique_infiniteFreqObsLyap`,
     `existsUnique_freqLimitedCtrlLyap`, and `existsUnique_freqLimitedObsLyap`: unique solvability
     of \eqref{eq:stablyapunov} and \eqref{eq:flmor:flimgrams} for any `IsHurwitzPencil E A`.
3. **Plancherel time-frequency Gramian coincidence and real $\mathcal{H}_2$-error norm**:
   * `isHurwitzPencil_toComplex`, `genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian`, and
     `genObsGramian_toComplex_eq_infiniteFreqObsGramian`: time-domain and frequency-domain Gramians
     coincide on every real Hurwitz descriptor realization.
   * `h2NormSq_real_sub_transfer_eq_trace` and `h2Norm_real_sub_transfer_eq_sqrt_trace`: connects
     the imaginary-axis $\mathcal{H}_2$-error norm \eqref{eq:gensys:eerr} directly to the real
     error Lyapunov traces differentiated in `WilsonConditions`.
   * `trace_errorRealization_herm_ctrl` and `trace_errorRealization_herm_obs`: Hermitian block
     trace expansions for frequency-limited error Gramians.

## Main declarations

* `Papers.arxiv_2101_04566.tendsto_freqLimitedFilterLeft_atTop`,
  `Papers.arxiv_2101_04566.tendsto_freqLimitedFilterRight_atTop`,
  `Papers.arxiv_2101_04566.infiniteFreqCtrlGramian_lyap`,
  `Papers.arxiv_2101_04566.infiniteFreqObsGramian_lyap`.
* `Papers.arxiv_2101_04566.existsUnique_freqLimitedCtrlLyap`,
  `Papers.arxiv_2101_04566.existsUnique_freqLimitedObsLyap`,
  `Papers.arxiv_2101_04566.genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian`,
  `Papers.arxiv_2101_04566.genObsGramian_toComplex_eq_infiniteFreqObsGramian`.
* `Papers.arxiv_2101_04566.h2NormSq_real_sub_transfer_eq_trace`,
  `Papers.arxiv_2101_04566.h2Norm_real_sub_transfer_eq_sqrt_trace`,
  `Papers.arxiv_2101_04566.trace_errorRealization_herm_ctrl`,
  `Papers.arxiv_2101_04566.trace_errorRealization_herm_obs`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, lines 105--120, \eqref{eq:stablyapunov},
  \eqref{eq:gensys:eerr}--\eqref{eq:gensys:rsleq}.
* Section 3, \eqref{eq:sec:flmor:flgram}--\eqref{eq:flmor:eerr}.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Filter Matrix MeasureTheory Topology
open scoped Matrix

/-! ### 1. Matrix Principal-Value Filter Limits and Infinite-Horizon Lyapunov Equations -/

section MatrixFilterAndLyapunov

open scoped Matrix.Norms.L2Operator

/-- **Principal-value limit of `freqLimitedFilterLeft` on $[-R, R]$**: for any Hurwitz pencil
`IsHurwitzPencil E A`, as $R \to +\infty$, `freqLimitedFilterLeft E A (-R) R` converges to
$\frac{1}{2} I_n$. -/
theorem tendsto_freqLimitedFilterLeft_atTop {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    Tendsto (fun R : ℝ ↦ freqLimitedFilterLeft E A (-R) R)
      atTop (𝓝 ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))) := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp h.1
  let A₀ : Matrix n n ℂ := A * E⁻¹
  have hA₀_unit : ∀ s : ℂ, 0 ≤ s.re → IsUnit (s • (1 : Matrix n n ℂ) - A₀) := by
    intro s hs
    have hfac : (s • E - A) * E⁻¹ = s • (1 : Matrix n n ℂ) - A₀ := by
      simp [A₀, Matrix.sub_mul, Matrix.mul_nonsing_inv E hEdet]
    rw [← hfac, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det _).mp (h.2 s hs),
      (isUnit_iff_isUnit_det E⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr h.1)⟩
  have hER : ∀ ν : ℝ, E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹ =
      ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀)⁻¹ := by
    intro ν
    have hu : IsUnit ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀) :=
      hA₀_unit (Complex.I * (ν : ℂ)) (by simp)
    have hdet0 : IsUnit ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀).det :=
      (isUnit_iff_isUnit_det _).mp hu
    have hpen : (Complex.I * (ν : ℂ)) • E - A =
        ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀) * E := by
      simp [A₀, Matrix.sub_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul E hEdet]
    have hinv : (((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀) * E)⁻¹ =
        E⁻¹ * ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₀)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc E E⁻¹, Matrix.mul_nonsing_inv E hEdet,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet0]
    rw [hpen, hinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
  have hred : ∀ R : ℝ, freqLimitedFilterLeft E A (-R) R = freqLimitedFilterLeft 1 A₀ (-R) R := by
    intro R
    simp only [freqLimitedFilterLeft_def, Matrix.one_mul, hER]
  simp_rw [hred]
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A_fin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A₀
  obtain ⟨Q, hQ, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular A_fin
  set S : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := star Q * A_fin * Q
  have hQQ : Q * Qᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQ'Q : Qᴴ * Q = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hA_fin : A_fin = Q * S * Qᴴ := by
    simp only [S, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [hQQ, Matrix.mul_one, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul]
  have hre : ∀ j : Fin (Fintype.card n), (S j j).re < 0 := by
    intro j
    by_contra hge
    have h0 : 0 ≤ (S j j).re := not_lt.mp hge
    have hu := hA₀_unit (S j j) h0
    have hu_fin : IsUnit (S j j • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
        A_fin) := by
      have hmat_eq : S j j • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - A_fin =
          reindex e e (S j j • (1 : Matrix n n ℂ) - A₀) := by
        ext a b; by_cases hab : a = b <;> simp [A_fin, reindex_apply, hab]
      have hdet_eq : (S j j • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
          A_fin).det = (S j j • (1 : Matrix n n ℂ) - A₀).det := by
        rw [hmat_eq, det_reindex_self]
      rw [isUnit_iff_isUnit_det, hdet_eq, ← isUnit_iff_isUnit_det]
      exact hu
    have hconj : Qᴴ * (S j j • 1 - A_fin) * Q = S j j • 1 - S := by
      rw [hA_fin]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      rw [hQ'Q, Matrix.mul_one, ← Matrix.mul_assoc Qᴴ Q, hQ'Q, Matrix.one_mul]
    have hS_unit : IsUnit (S j j • 1 - S) := by
      rw [← hconj, isUnit_iff_isUnit_det, det_mul, det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
      have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp ⟨⟨Q, Qᴴ, hQQ, hQ'Q⟩, rfl⟩
      have hQ'det : IsUnit Qᴴ.det := (isUnit_iff_isUnit_det Qᴴ).mp ⟨⟨Qᴴ, Q, hQ'Q, hQQ⟩, rfl⟩
      exact ⟨⟨hQ'det, (isUnit_iff_isUnit_det _).mp hu_fin⟩, hQdet⟩
    have htri_sub : (S j j • 1 - S).IsUpperTriangular :=
      fun a b hab ↦ by
        change b < a at hab
        simp [Matrix.one_apply_ne (ne_of_gt hab), htri hab]
    have hdet_zero : (S j j • 1 - S).det = 0 := by
      rw [det_of_isUpperTriangular htri_sub]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hS_unit) hdet_zero
  let f_alg := reindexAlgEquiv ℂ ℂ e.symm
  let L_lift : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ f_alg (Q * X * Qᴴ)
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c X ↦ by
        change f_alg (Q * ((c : ℂ) • X) * Qᴴ) = (c : ℂ) • f_alg (Q * X * Qᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul, map_smul f_alg]
      cont := by
        refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
        have hc : Continuous fun X : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ ↦
            Q * X * Qᴴ :=
          (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        exact ((continuous_apply (e b)).comp (continuous_apply (e a))).comp hc }
  have hrel : ∀ R : ℝ, freqLimitedFilterLeft 1 A₀ (-R) R =
      L_lift (freqLimitedFilterLeft 1 S (-R) R) := by
    intro R
    have hcontS : Continuous fun ν : ℝ ↦
        ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
          S)⁻¹ := by
      rw [continuous_iff_continuousAt]
      intro ν
      have htri_sub : ((Complex.I * (ν : ℂ)) •
          (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - S).IsUpperTriangular :=
        fun a b hab ↦ by
          change b < a at hab
          simp [Matrix.one_apply_ne (ne_of_gt hab), htri hab]
      have hdet_ne : ((Complex.I * (ν : ℂ)) •
          (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - S).det ≠ 0 := by
        rw [det_of_isUpperTriangular htri_sub]
        refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
        have hr := congrArg Complex.re h0; simp at hr; linarith [hre j]
      have hlin : Continuous fun t : ℝ ↦
          (Complex.I * (t : ℂ)) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
            S :=
        ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub
          continuous_const
      exact ContinuousAt.comp
        (g := fun M : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ ↦ M⁻¹)
        (f := fun t : ℝ ↦
          (Complex.I * (t : ℂ)) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - S)
        (continuousAt_matrix_inv _ (by
          simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne))
        hlin.continuousAt
    rw [freqLimitedFilterLeft_def, freqLimitedFilterLeft_def]
    simp only [Matrix.one_mul]
    have hcomm := L_lift.intervalIntegral_comp_comm (hcontS.intervalIntegrable (μ := volume) (-R) R)
    have hsmul : L_lift (((2 * Real.pi : ℂ)⁻¹) •
        ∫ ν in (-R)..R, ((Complex.I * (ν : ℂ)) • 1 - S)⁻¹) =
        ((2 * Real.pi : ℂ)⁻¹) • L_lift (∫ ν in (-R)..R, ((Complex.I * (ν : ℂ)) • 1 - S)⁻¹) := by
      change f_alg (Q * (((2 * Real.pi : ℂ)⁻¹) • _) * Qᴴ) =
        ((2 * Real.pi : ℂ)⁻¹) • f_alg (Q * _ * Qᴴ)
      rw [Matrix.mul_smul, Matrix.smul_mul, map_smul f_alg]
    rw [hsmul, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    have htri_sub : ((Complex.I * (ν : ℂ)) •
        (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - S).IsUpperTriangular :=
      fun a b hab ↦ by
        change b < a at hab
        simp [Matrix.one_apply_ne (ne_of_gt hab), htri hab]
    have hS_det : IsUnit ((Complex.I * (ν : ℂ)) •
        (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - S).det := by
      rw [det_of_isUpperTriangular htri_sub, isUnit_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
      have hr := congrArg Complex.re h0; simp at hr; linarith [hre j]
    have hprod_fin : ((Complex.I * (ν : ℂ)) • 1 - A_fin) *
        (Q * ((Complex.I * (ν : ℂ)) • 1 - S)⁻¹ * Qᴴ) = 1 := by
      have hpen : (Complex.I * (ν : ℂ)) • 1 - A_fin =
          Q * ((Complex.I * (ν : ℂ)) • 1 - S) * Qᴴ := by
        rw [hA_fin, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc, hQQ]
      rw [hpen]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ Q, hQ'Q, Matrix.one_mul,
        ← Matrix.mul_assoc ((Complex.I * (ν : ℂ)) • 1 - S),
        Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul, hQQ]
    have hsub_eq : f_alg ((Complex.I * (ν : ℂ)) • 1 - A_fin) =
        (Complex.I * (ν : ℂ)) • 1 - A₀ := by
      rw [map_sub, map_smul f_alg, map_one]
      ext a b; simp [f_alg, A_fin, Matrix.coe_reindexAlgEquiv, reindex_apply]
    refine Matrix.inv_eq_right_inv ?_
    change ((Complex.I * (ν : ℂ)) • 1 - A₀) *
      f_alg (Q * ((Complex.I * (ν : ℂ)) • 1 - S)⁻¹ * Qᴴ) = 1
    rw [← hsub_eq, ← map_mul, hprod_fin, map_one]
  simp_rw [hrel]
  have hlim := L_lift.continuous.continuousAt.tendsto.comp
    (tendsto_freqLimitedFilterLeft_of_isUpperTriangular htri hre)
  have hval : L_lift ((2⁻¹ : ℂ) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)) =
      (2⁻¹ : ℂ) • (1 : Matrix n n ℂ) := by
    change f_alg (Q * ((2⁻¹ : ℂ) • 1) * Qᴴ) = (2⁻¹ : ℂ) • 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ, map_smul f_alg, map_one]
  rwa [hval] at hlim

/-- **Principal-value limit of `freqLimitedFilterRight` on $[-R, R]$**: for any Hurwitz pencil
`IsHurwitzPencil E A`, as $R \to +\infty$, `freqLimitedFilterRight E A (-R) R` converges to
$\frac{1}{2} I_n$. -/
theorem tendsto_freqLimitedFilterRight_atTop {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    Tendsto (fun R : ℝ ↦ freqLimitedFilterRight E A (-R) R)
      atTop (𝓝 ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))) := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp h.1
  let A₁ : Matrix n n ℂ := E⁻¹ * A
  have h1 : IsHurwitzPencil 1 A₁ := by
    refine ⟨isUnit_one, fun s hs ↦ ?_⟩
    have hfac : E⁻¹ * (s • E - A) = s • (1 : Matrix n n ℂ) - A₁ := by
      simp [A₁, Matrix.mul_sub, Matrix.nonsing_inv_mul E hEdet]
    rw [← hfac, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det E⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr h.1),
      (isUnit_iff_isUnit_det _).mp (h.2 s hs)⟩
  have hRE : ∀ ν : ℝ, ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E =
      1 * ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₁)⁻¹ := by
    intro ν
    have hu := h1.2 (Complex.I * (ν : ℂ)) (by simp)
    have hdet1 : IsUnit ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₁).det :=
      (isUnit_iff_isUnit_det _).mp hu
    have hpen : (Complex.I * (ν : ℂ)) • E - A =
        E * ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₁) := by
      simp [A₁, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hEdet]
    have hinv : (E * ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₁))⁻¹ =
        ((Complex.I * (ν : ℂ)) • (1 : Matrix n n ℂ) - A₁)⁻¹ * E⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((Complex.I * (ν : ℂ)) • 1 - A₁),
        Matrix.mul_nonsing_inv _ hdet1, Matrix.one_mul, Matrix.mul_nonsing_inv E hEdet]
    rw [hpen, hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul E hEdet, Matrix.mul_one,
      Matrix.one_mul]
  have hred : ∀ R : ℝ, freqLimitedFilterRight E A (-R) R = freqLimitedFilterLeft 1 A₁ (-R) R := by
    intro R
    simp only [freqLimitedFilterRight_def, freqLimitedFilterLeft_def, hRE]
  simp_rw [hred]
  exact tendsto_freqLimitedFilterLeft_atTop h1

/-- **Symmetric frequency-band convergence of `freqLimitedCtrlGramian` to
`infiniteFreqCtrlGramian`**. -/
theorem tendsto_freqLimitedCtrlGramian_atTop {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (B : Matrix n p ℂ) :
    Tendsto (fun R : ℝ ↦ freqLimitedCtrlGramian E A B (-R) R)
      atTop (𝓝 (infiniteFreqCtrlGramian E A B)) := by
  have hint := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_infiniteFreqCtrlGramian h B) tendsto_neg_atTop_atBot tendsto_id
  exact (Continuous.const_smul continuous_id ((2 * Real.pi : ℂ)⁻¹)).continuousAt.tendsto.comp hint

/-- **Symmetric frequency-band convergence of `freqLimitedObsGramian` to
`infiniteFreqObsGramian`**. -/
theorem tendsto_freqLimitedObsGramian_atTop {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (C : Matrix m n ℂ) :
    Tendsto (fun R : ℝ ↦ freqLimitedObsGramian E A C (-R) R)
      atTop (𝓝 (infiniteFreqObsGramian E A C)) := by
  have hint := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_infiniteFreqObsGramian h C) tendsto_neg_atTop_atBot tendsto_id
  exact (Continuous.const_smul continuous_id ((2 * Real.pi : ℂ)⁻¹)).continuousAt.tendsto.comp hint

/-- **Continuous-time algebraic Lyapunov equation for `infiniteFreqCtrlGramian`**: for any Hurwitz
pencil `IsHurwitzPencil E A`, `P := infiniteFreqCtrlGramian E A B` solves
$A P E^\mathrm{H} + E P A^\mathrm{H} + B B^\mathrm{H} = 0$. -/
theorem infiniteFreqCtrlGramian_lyap {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (B : Matrix n p ℂ) :
    let P := infiniteFreqCtrlGramian E A B
    A * P * Eᴴ + E * P * Aᴴ + B * Bᴴ = 0 := by
  intro P
  have hct : Continuous fun M : Matrix n n ℂ ↦ Mᴴ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hP := tendsto_freqLimitedCtrlGramian_atTop h B
  have hB := tendsto_freqLimitedFilterLeft_atTop h
  have hB_adj : Tendsto (fun R : ℝ ↦ (freqLimitedFilterLeft E A (-R) R)ᴴ)
      atTop (𝓝 (((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ)) :=
    hct.continuousAt.tendsto.comp hB
  have hlhs : Tendsto (fun R : ℝ ↦
      A * freqLimitedCtrlGramian E A B (-R) R * Eᴴ +
        E * freqLimitedCtrlGramian E A B (-R) R * Aᴴ +
        freqLimitedFilterLeft E A (-R) R * (B * Bᴴ) +
        (B * Bᴴ) * (freqLimitedFilterLeft E A (-R) R)ᴴ)
      atTop (𝓝 (A * P * Eᴴ + E * P * Aᴴ +
        ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ)) * (B * Bᴴ) +
        (B * Bᴴ) * ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ)) :=
    ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        |>.continuousAt.tendsto.comp hP).add
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        |>.continuousAt.tendsto.comp hP)).add
      ((continuous_id.matrix_mul continuous_const).continuousAt.tendsto.comp hB)).add
      ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hB_adj)
  have hzero : Tendsto (fun R : ℝ ↦
      A * freqLimitedCtrlGramian E A B (-R) R * Eᴴ +
        E * freqLimitedCtrlGramian E A B (-R) R * Aᴴ +
        freqLimitedFilterLeft E A (-R) R * (B * Bᴴ) +
        (B * Bᴴ) * (freqLimitedFilterLeft E A (-R) R)ᴴ)
      atTop (𝓝 (0 : Matrix n n ℂ)) := by
    refine tendsto_const_nhds.congr fun R ↦ ?_
    exact (freqLimitedCtrlGramian_lyap B fun ν _ ↦ h.2 (Complex.I * (ν : ℂ)) (by simp)).symm
  have heq := tendsto_nhds_unique hlhs hzero
  have hhalf : ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ)) * (B * Bᴴ) +
      (B * Bᴴ) * ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ = B * Bᴴ := by
    ext i j; simp [conjTranspose_smul]; ring
  simpa only [add_assoc, hhalf] using heq

/-- **Continuous-time algebraic Lyapunov equation for `infiniteFreqObsGramian`**: for any Hurwitz
pencil `IsHurwitzPencil E A`, `Q := infiniteFreqObsGramian E A C` solves
$A^\mathrm{H} Q E + E^\mathrm{H} Q A + C^\mathrm{H} C = 0$. -/
theorem infiniteFreqObsGramian_lyap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (C : Matrix m n ℂ) :
    let Q := infiniteFreqObsGramian E A C
    Aᴴ * Q * E + Eᴴ * Q * A + Cᴴ * C = 0 := by
  intro Q
  have hct : Continuous fun M : Matrix n n ℂ ↦ Mᴴ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hQ := tendsto_freqLimitedObsGramian_atTop h C
  have hC := tendsto_freqLimitedFilterRight_atTop h
  have hC_adj : Tendsto (fun R : ℝ ↦ (freqLimitedFilterRight E A (-R) R)ᴴ)
      atTop (𝓝 (((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ)) :=
    hct.continuousAt.tendsto.comp hC
  have hlhs : Tendsto (fun R : ℝ ↦
      Aᴴ * freqLimitedObsGramian E A C (-R) R * E +
        Eᴴ * freqLimitedObsGramian E A C (-R) R * A +
        (freqLimitedFilterRight E A (-R) R)ᴴ * (Cᴴ * C) +
        (Cᴴ * C) * freqLimitedFilterRight E A (-R) R)
      atTop (𝓝 (Aᴴ * Q * E + Eᴴ * Q * A +
        ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ * (Cᴴ * C) +
        (Cᴴ * C) * ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ)))) :=
    ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        |>.continuousAt.tendsto.comp hQ).add
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        |>.continuousAt.tendsto.comp hQ)).add
      ((continuous_id.matrix_mul continuous_const).continuousAt.tendsto.comp hC_adj)).add
      ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hC)
  have hzero : Tendsto (fun R : ℝ ↦
      Aᴴ * freqLimitedObsGramian E A C (-R) R * E +
        Eᴴ * freqLimitedObsGramian E A C (-R) R * A +
        (freqLimitedFilterRight E A (-R) R)ᴴ * (Cᴴ * C) +
        (Cᴴ * C) * freqLimitedFilterRight E A (-R) R)
      atTop (𝓝 (0 : Matrix n n ℂ)) := by
    refine tendsto_const_nhds.congr fun R ↦ ?_
    exact (freqLimitedObsGramian_lyap C fun ν _ ↦ h.2 (Complex.I * (ν : ℂ)) (by simp)).symm
  have heq := tendsto_nhds_unique hlhs hzero
  have hhalf : ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ))ᴴ * (Cᴴ * C) +
      (Cᴴ * C) * ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ)) = Cᴴ * C := by
    ext i j; simp [conjTranspose_smul]; ring
  simpa only [add_assoc, hhalf] using heq

end MatrixFilterAndLyapunov

/-! ### 2. Unique Complex Lyapunov Solvability and Plancherel Coincidence -/

section PlancherelAndTrace

open scoped Matrix.Norms.L2Operator

private lemma isHurwitzPencil_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    IsHurwitzPencil Eᴴ Aᴴ := by
  have hdet_unit : ∀ M : Matrix n n ℂ, IsUnit M → IsUnit Mᴴ := fun M hM ↦ by
    rw [isUnit_iff_isUnit_det, det_conjTranspose, isUnit_iff_ne_zero, star_ne_zero]
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M).mp hM)
  refine ⟨hdet_unit E h.1, fun s hs ↦ ?_⟩
  have hpen : s • Eᴴ - Aᴴ = ((star s) • E - A)ᴴ := by
    simp [conjTranspose_sub, conjTranspose_smul]
  rw [hpen]
  exact hdet_unit _ (h.2 (star s) (by simpa [Complex.star_def] using hs))

private lemma eq_of_isHurwitzPencil_ctrlLyap {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) {X₁ X₂ F : Matrix n n ℂ}
    (h1 : A * X₁ * Eᴴ + E * X₁ * Aᴴ + F = 0)
    (h2 : A * X₂ * Eᴴ + E * X₂ * Aᴴ + F = 0) :
    X₁ = X₂ := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp h.1
  have hEinvE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hEdet
  have hEinvEH : Eᴴ * (E⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hEinvE, conjTranspose_one]
  let A₀ : Matrix n n ℂ := E⁻¹ * A
  have hred : ∀ X : Matrix n n ℂ, A * X * Eᴴ + E * X * Aᴴ + F = 0 →
      A₀ * X + 1 * X * A₀ᴴ + E⁻¹ * F * (E⁻¹)ᴴ = 0 := fun X hX ↦ by
    have hm := congrArg (fun M ↦ E⁻¹ * M * (E⁻¹)ᴴ) hX
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul] at hm ⊢
    have t1 : E⁻¹ * (A * X * Eᴴ) * (E⁻¹)ᴴ = A₀ * X := by
      simp only [A₀, Matrix.mul_assoc, hEinvEH, Matrix.mul_one]
    have t2 : E⁻¹ * (E * X * Aᴴ) * (E⁻¹)ᴴ = X * A₀ᴴ := by
      have hA₀H : Aᴴ * (E⁻¹)ᴴ = A₀ᴴ := by simp [A₀, conjTranspose_mul]
      calc E⁻¹ * (E * X * Aᴴ) * (E⁻¹)ᴴ
          = (E⁻¹ * E) * X * (Aᴴ * (E⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = X * A₀ᴴ := by rw [hEinvE, Matrix.one_mul, hA₀H]
    rwa [t1, t2] at hm
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let f := reindexAlgEquiv ℂ ℂ e
  have hdet_ne : ∀ s : ℂ, 0 ≤ s.re →
      (s • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - f A₀).det ≠ 0 := by
    intro s hs
    have hfac : E * (s • (1 : Matrix n n ℂ) - A₀) = s • E - A := by
      simp [A₀, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hEdet]
    have hu0 : IsUnit (s • (1 : Matrix n n ℂ) - A₀).det := by
      have hm := (isUnit_iff_isUnit_det _).mp (hfac ▸ h.2 s hs)
      rwa [det_mul, IsUnit.mul_iff, and_iff_right hEdet] at hm
    have hf_eq : s • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - f A₀ =
        reindex e e (s • (1 : Matrix n n ℂ) - A₀) := by
      rw [← map_one f, ← map_smul f, ← map_sub]
      simp [f, Matrix.coe_reindexAlgEquiv]
    rw [hf_eq, det_reindex_self]
    exact isUnit_iff_ne_zero.mp hu0
  have hspec : ∀ μ : ℂ, (f A₀ᴴ).charpoly.eval μ = 0 → (f A₀ + μ • 1).det ≠ 0 := by
    intro μ hμ
    rw [Matrix.eval_charpoly] at hμ
    have hconj_mat : (Matrix.scalar (Fin (Fintype.card n)) (star μ) - f A₀)ᴴ =
        Matrix.scalar (Fin (Fintype.card n)) μ - f A₀ᴴ := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [f, Matrix.coe_reindexAlgEquiv, reindex_apply, Matrix.scalar_apply]
      · simp [f, Matrix.coe_reindexAlgEquiv, reindex_apply, Matrix.scalar_apply, hij, Ne.symm hij]
    have hstar_det : (Matrix.scalar (Fin (Fintype.card n)) (star μ) - f A₀).det = 0 := by
      apply star_eq_zero.mp
      rw [← det_conjTranspose, hconj_mat, hμ]
    have hsc_star : Matrix.scalar (Fin (Fintype.card n)) (star μ) = (star μ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hsc_star] at hstar_det
    have hμ_re : μ.re < 0 := by
      by_contra hge
      have hs_re : 0 ≤ (star μ).re := by simpa [Complex.star_def] using not_lt.mp hge
      exact hdet_ne (star μ) hs_re hstar_det
    have hneg_ne := hdet_ne (-μ) (by simp; linarith)
    intro hdet0
    have hneg_eq : (-μ) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - f A₀ =
        (-1 : ℂ) • (f A₀ + μ • 1) := by
      ext i j; simp; ring
    rw [hneg_eq, det_smul, Fintype.card_fin, hdet0, mul_zero] at hneg_ne
    exact hneg_ne rfl
  obtain ⟨_, _, huniq⟩ := existsUnique_semiGenSylvester_complex (f A₀) 1 (f A₀ᴴ) hspec
    (f (E⁻¹ * F * (E⁻¹)ᴴ))
  have hf1 : f A₀ * f X₁ + 1 * f X₁ * f A₀ᴴ + f (E⁻¹ * F * (E⁻¹)ᴴ) = 0 := by
    simpa only [map_add, map_mul, map_one, map_zero] using congrArg f (hred X₁ h1)
  have hf2 : f A₀ * f X₂ + 1 * f X₂ * f A₀ᴴ + f (E⁻¹ * F * (E⁻¹)ᴴ) = 0 := by
    simpa only [map_add, map_mul, map_one, map_zero] using congrArg f (hred X₂ h2)
  exact f.injective ((huniq (f X₁) hf1).trans (huniq (f X₂) hf2).symm)

private lemma eq_of_isHurwitzPencil_obsLyap {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) {Y₁ Y₂ G : Matrix n n ℂ}
    (h1 : Aᴴ * Y₁ * E + Eᴴ * Y₁ * A + G = 0)
    (h2 : Aᴴ * Y₂ * E + Eᴴ * Y₂ * A + G = 0) :
    Y₁ = Y₂ := by
  refine eq_of_isHurwitzPencil_ctrlLyap (isHurwitzPencil_conjTranspose h)
    (F := G) ?_ ?_ <;> simpa [conjTranspose_conjTranspose]

/-- **Unique solvability of the complex infinite-horizon controllability Lyapunov equation**: for
any Hurwitz pencil `IsHurwitzPencil E A`, `infiniteFreqCtrlGramian E A B` is the unique solution of
$A P E^\mathrm{H} + E P A^\mathrm{H} + B B^\mathrm{H} = 0$. -/
theorem existsUnique_infiniteFreqCtrlLyap {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (B : Matrix n p ℂ) :
    ∃! P : Matrix n n ℂ, A * P * Eᴴ + E * P * Aᴴ + B * Bᴴ = 0 :=
  ⟨infiniteFreqCtrlGramian E A B, infiniteFreqCtrlGramian_lyap h B, fun _ hP ↦
    eq_of_isHurwitzPencil_ctrlLyap h hP (infiniteFreqCtrlGramian_lyap h B)⟩

/-- **Unique solvability of the complex infinite-horizon observability Lyapunov equation**: for any
Hurwitz pencil `IsHurwitzPencil E A`, `infiniteFreqObsGramian E A C` is the unique solution of
$A^\mathrm{H} Q E + E^\mathrm{H} Q A + C^\mathrm{H} C = 0$. -/
theorem existsUnique_infiniteFreqObsLyap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (C : Matrix m n ℂ) :
    ∃! Q : Matrix n n ℂ, Aᴴ * Q * E + Eᴴ * Q * A + Cᴴ * C = 0 :=
  ⟨infiniteFreqObsGramian E A C, infiniteFreqObsGramian_lyap h C, fun _ hQ ↦
    eq_of_isHurwitzPencil_obsLyap h hQ (infiniteFreqObsGramian_lyap h C)⟩

/-- **Unique solvability of the frequency-limited controllability Lyapunov equation**: for any
Hurwitz pencil `IsHurwitzPencil E A`, `freqLimitedCtrlGramian E A B ω₁ ω₂` is the unique matrix
$P_\omega$ satisfying
$A P_\omega E^\mathrm{H} + E P_\omega A^\mathrm{H} + B_\omega B B^\mathrm{H}
+ B B^\mathrm{H} B_\omega^\mathrm{H} = 0$. -/
theorem existsUnique_freqLimitedCtrlLyap {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (B : Matrix n p ℂ) (ω₁ ω₂ : ℝ) :
    let Bω := freqLimitedFilterLeft E A ω₁ ω₂
    ∃! Pω : Matrix n n ℂ,
      A * Pω * Eᴴ + E * Pω * Aᴴ + Bω * (B * Bᴴ) + (B * Bᴴ) * Bωᴴ = 0 := by
  intro Bω
  have hsol := freqLimitedCtrlGramian_lyap (ω₁ := ω₁) (ω₂ := ω₂) B
    fun ν _ ↦ h.2 (Complex.I * (ν : ℂ)) (by simp)
  exact ⟨freqLimitedCtrlGramian E A B ω₁ ω₂, hsol, fun Pω hPω ↦
    eq_of_isHurwitzPencil_ctrlLyap h (by simpa only [add_assoc] using hPω)
      (by simpa only [add_assoc] using hsol)⟩

/-- **Unique solvability of the frequency-limited observability Lyapunov equation**: for any
Hurwitz pencil `IsHurwitzPencil E A`, `freqLimitedObsGramian E A C ω₁ ω₂` is the unique matrix
$Q_\omega$ satisfying
$A^\mathrm{H} Q_\omega E + E^\mathrm{H} Q_\omega A + C_\omega^\mathrm{H} C^\mathrm{H} C
+ C^\mathrm{H} C C_\omega = 0$. -/
theorem existsUnique_freqLimitedObsLyap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (C : Matrix m n ℂ) (ω₁ ω₂ : ℝ) :
    let Cω := freqLimitedFilterRight E A ω₁ ω₂
    ∃! Qω : Matrix n n ℂ,
      Aᴴ * Qω * E + Eᴴ * Qω * A + Cωᴴ * (Cᴴ * C) + (Cᴴ * C) * Cω = 0 := by
  intro Cω
  have hsol := freqLimitedObsGramian_lyap (ω₁ := ω₁) (ω₂ := ω₂) C
    fun ν _ ↦ h.2 (Complex.I * (ν : ℂ)) (by simp)
  exact ⟨freqLimitedObsGramian E A C ω₁ ω₂, hsol, fun Qω hQω ↦
    eq_of_isHurwitzPencil_obsLyap h (by simpa only [add_assoc] using hQω)
      (by simpa only [add_assoc] using hsol)⟩

private lemma aeval_charpoly_eq_eval_map {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly = (M.map Complex.ofReal).charpoly.eval z := by
  have hmap : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- Complexification of a real realization with invertible `E` and Hurwitz `E⁻¹ * A` yields a
Hurwitz matrix pencil `IsHurwitzPencil sys.toComplex.E sys.toComplex.A`. -/
theorem isHurwitzPencil_toComplex {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : DescriptorRealization n p m ℝ) (hE : IsUnit sys.E)
    (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    IsHurwitzPencil sys.toComplex.E sys.toComplex.A := by
  rw [DescriptorRealization.toComplex_E, DescriptorRealization.toComplex_A,
    isHurwitzPencil_map_ofReal_iff]
  refine ⟨hE, fun s hs ↦ ?_⟩
  have hEdet : IsUnit sys.E.det := (isUnit_iff_isUnit_det sys.E).mp hE
  let Eℂ := sys.E.map Complex.ofReal
  let Aℂ := sys.A.map Complex.ofReal
  let Mℝ := sys.E⁻¹ * sys.A
  have hEEinv : Eℂ * (sys.E⁻¹).map Complex.ofReal = 1 := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) (Matrix.mul_nonsing_inv sys.E hEdet)
    have hmul : (sys.E * sys.E⁻¹).map Complex.ofReal = Eℂ * (sys.E⁻¹).map Complex.ofReal := by
      ext i j; simp [Eℂ, Matrix.mul_apply]
    have hone : (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rwa [hmul, hone] at h1
  have hMℂ : (sys.E⁻¹).map Complex.ofReal * Aℂ = Mℝ.map Complex.ofReal := by
    ext i j; simp [Aℂ, Mℝ, Matrix.mul_apply]
  have hfac : Eℂ * (s • (1 : Matrix n n ℂ) - Mℝ.map Complex.ofReal) = s • Eℂ - Aℂ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← hMℂ, ← Matrix.mul_assoc, hEEinv,
      Matrix.one_mul]
  rw [← hfac, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff]
  have hEℂ_det : IsUnit Eℂ.det := by
    have hd : Eℂ.det = ((sys.E.det : ℝ) : ℂ) := (RingHom.map_det Complex.ofRealHom sys.E).symm
    rw [hd, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
    exact isUnit_iff_ne_zero.mp hEdet
  refine ⟨hEℂ_det, ?_⟩
  rw [isUnit_iff_ne_zero]
  intro hdet0
  have hroot : Polynomial.aeval s Mℝ.charpoly = 0 := by
    rw [aeval_charpoly_eq_eval_map, Matrix.eval_charpoly]
    have hsc : Matrix.scalar n s = s • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rwa [hsc]
  have hneg := Matrix.isHurwitzStable_iff.mp hH s hroot
  linarith

/-- **Plancherel coincidence of time-domain and frequency-domain controllability Gramians**: for
any real descriptor realization `sys` with invertible `sys.E` and Hurwitz `sys.E⁻¹ * sys.A`, the
complexified time-domain controllability Gramian `(genCtrlGramian sys).map Complex.ofReal` equals
`infiniteFreqCtrlGramian sys.toComplex.E sys.toComplex.A sys.toComplex.B`. -/
theorem genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DescriptorRealization n p m ℝ) (hE : IsUnit sys.E)
    (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    (genCtrlGramian sys).map Complex.ofReal =
      infiniteFreqCtrlGramian sys.toComplex.E sys.toComplex.A sys.toComplex.B := by
  have hHurw := isHurwitzPencil_toComplex sys hE hH
  have hmap : sys.toComplex.A * (genCtrlGramian sys).map Complex.ofReal * sys.toComplex.Eᴴ +
      sys.toComplex.E * (genCtrlGramian sys).map Complex.ofReal * sys.toComplex.Aᴴ +
      sys.toComplex.B * sys.toComplex.Bᴴ = 0 := by
    have hm := congrArg (Matrix.map · Complex.ofReal) (genCtrlGramian_lyap sys hE hH)
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun hm i) j
  exact eq_of_isHurwitzPencil_ctrlLyap hHurw hmap
    (infiniteFreqCtrlGramian_lyap hHurw sys.toComplex.B)

/-- **Plancherel coincidence of time-domain and frequency-domain observability Gramians**: for any
real descriptor realization `sys` with invertible `sys.E` and Hurwitz `sys.E⁻¹ * sys.A`, the
complexified time-domain observability Gramian `(genObsGramian sys).map Complex.ofReal` equals
`infiniteFreqObsGramian sys.toComplex.E sys.toComplex.A sys.toComplex.C`. -/
theorem genObsGramian_toComplex_eq_infiniteFreqObsGramian {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (sys : DescriptorRealization n p m ℝ) (hE : IsUnit sys.E)
    (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    (genObsGramian sys).map Complex.ofReal =
      infiniteFreqObsGramian sys.toComplex.E sys.toComplex.A sys.toComplex.C := by
  have hHurw := isHurwitzPencil_toComplex sys hE hH
  have hmap : sys.toComplex.Aᴴ * (genObsGramian sys).map Complex.ofReal * sys.toComplex.E +
      sys.toComplex.Eᴴ * (genObsGramian sys).map Complex.ofReal * sys.toComplex.A +
      sys.toComplex.Cᴴ * sys.toComplex.C = 0 := by
    have hm := congrArg (Matrix.map · Complex.ofReal) (genObsGramian_lyap sys hE hH)
    ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun hm i) j
  exact eq_of_isHurwitzPencil_obsLyap hHurw hmap
    (infiniteFreqObsGramian_lyap hHurw sys.toComplex.C)

/-- **Real $\mathcal{H}_2$-error squared-norm characterization via time-domain Lyapunov Gramians**:
for real Hurwitz descriptor realizations `sys` and `red` with matching feedthrough `sys.D = red.D`,
the squared $\mathcal{H}_2$-error norm along the imaginary axis equals the real Lyapunov traces
`(ξ.C * genCtrlGramian ξ * ξ.Cᵀ).trace` and `(ξ.Bᵀ * genObsGramian ξ * ξ.B).trace` of
`ξ := sys.errorRealization red`. -/
theorem h2NormSq_real_sub_transfer_eq_trace {n r p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℝ) (red : DescriptorRealization r p m ℝ)
    (hE_sys : IsUnit sys.E) (hH_sys : (sys.E⁻¹ * sys.A).IsHurwitzStable)
    (hE_red : IsUnit red.E) (hH_red : (red.E⁻¹ * red.A).IsHurwitzStable)
    (hD : sys.D = red.D) :
    let ξ := sys.errorRealization red
    h2NormSq (fun s ↦ sys.toComplex.transfer s - red.toComplex.transfer s) =
        (ξ.C * genCtrlGramian ξ * ξ.Cᵀ).trace ∧
      (ξ.C * genCtrlGramian ξ * ξ.Cᵀ).trace = (ξ.Bᵀ * genObsGramian ξ * ξ.B).trace := by
  intro ξ
  have hξ_E : IsUnit ξ.E := by
    rw [DescriptorRealization.errorRealization_E, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁,
      IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det _).mp hE_sys, (isUnit_iff_isUnit_det _).mp hE_red⟩
  have hξ_H : (ξ.E⁻¹ * ξ.A).IsHurwitzStable := by
    have hinv_blk : ξ.E⁻¹ = fromBlocks sys.E⁻¹ 0 0 red.E⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [DescriptorRealization.errorRealization_E, fromBlocks_multiply,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hE_sys),
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hE_red)]
      simp [fromBlocks_one]
    have hmul_blk : ξ.E⁻¹ * ξ.A = fromBlocks (sys.E⁻¹ * sys.A) 0 0 (red.E⁻¹ * red.A) := by
      rw [hinv_blk, DescriptorRealization.errorRealization_A, fromBlocks_multiply]
      simp
    rw [hmul_blk, Matrix.isHurwitzStable_iff]
    intro z hz
    have hcp : (fromBlocks (sys.E⁻¹ * sys.A) 0 0 (red.E⁻¹ * red.A)).charpoly =
        (sys.E⁻¹ * sys.A).charpoly * (red.E⁻¹ * red.A).charpoly :=
      Matrix.charpoly_fromBlocks_zero₁₂ _ _ _
    rw [hcp, map_mul, mul_eq_zero] at hz
    rcases hz with hz1 | hz2
    · exact Matrix.isHurwitzStable_iff.mp hH_sys z hz1
    · exact Matrix.isHurwitzStable_iff.mp hH_red z hz2
  have hP_lyap := genCtrlGramian_lyap ξ hξ_E hξ_H
  have hQ_lyap := genObsGramian_lyap ξ hξ_E hξ_H
  have htr_dual := trace_ctrl_eq_trace_obs_of_lyap hP_lyap hQ_lyap
  refine ⟨?_, htr_dual⟩
  have hDℂ : sys.toComplex.D = red.toComplex.D := by
    simp [DescriptorRealization.toComplex_D, hD]
  obtain ⟨_, hh2, _⟩ := h2NormSq_sub_transfer_eq_trace sys.toComplex red.toComplex
    (isHurwitzPencil_toComplex sys hE_sys hH_sys)
    (isHurwitzPencil_toComplex red hE_red hH_red) hDℂ
  have hξ_toC : sys.toComplex.errorRealization red.toComplex = ξ.toComplex := by
    ext i j
    · cases i <;> cases j <;> simp [ξ, DescriptorRealization.errorRealization_def, fromBlocks]
    · cases i <;> cases j <;> simp [ξ, DescriptorRealization.errorRealization_def, fromBlocks]
    · cases i <;> simp [ξ]
    · cases j <;> simp [ξ]
    · simp [ξ]
  rw [hh2, hξ_toC, ← genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian ξ hξ_E hξ_H]
  have hmat : ξ.toComplex.C * (genCtrlGramian ξ).map Complex.ofReal * ξ.toComplex.Cᴴ =
      (ξ.C * genCtrlGramian ξ * ξ.Cᵀ).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmat]
  simp [Matrix.trace, Matrix.diag]

/-- **Real $\mathcal{H}_2$-error norm square-root trace formula** (`main1.tex`, eq.
`eq:gensys:eerr`): for real Hurwitz descriptor realizations `sys` and `red` with `sys.D = red.D`,
$\|G - \hat G\|_{\mathcal{H}_2} = \sqrt{\mathrm{tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T})}
= \sqrt{\mathrm{tr}(B_\Xi^\mathsf{T} Q_\Xi B_\Xi)}$. -/
theorem h2Norm_real_sub_transfer_eq_sqrt_trace {n r p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℝ) (red : DescriptorRealization r p m ℝ)
    (hE_sys : IsUnit sys.E) (hH_sys : (sys.E⁻¹ * sys.A).IsHurwitzStable)
    (hE_red : IsUnit red.E) (hH_red : (red.E⁻¹ * red.A).IsHurwitzStable)
    (hD : sys.D = red.D) :
    let ξ := sys.errorRealization red
    h2Norm (fun s ↦ sys.toComplex.transfer s - red.toComplex.transfer s) =
        Real.sqrt (ξ.C * genCtrlGramian ξ * ξ.Cᵀ).trace ∧
      h2Norm (fun s ↦ sys.toComplex.transfer s - red.toComplex.transfer s) =
        Real.sqrt (ξ.Bᵀ * genObsGramian ξ * ξ.B).trace := by
  intro ξ
  obtain ⟨h1, h2⟩ :=
    h2NormSq_real_sub_transfer_eq_trace sys red hE_sys hH_sys hE_red hH_red hD
  exact ⟨by rw [h2Norm_def, h1], by rw [h2Norm_def, h1, h2]⟩

/-- **Hermitian controllability-Gramian block trace expansion** for frequency-limited error
Gramians $P_\Xi = \begin{bmatrix} P_\omega & M_\omega \\ M_\omega^\mathrm{H} & \hat P_\omega
\end{bmatrix}$. -/
theorem trace_errorRealization_herm_ctrl {n r p m R : Type*}
    [Fintype n] [Fintype r] [Fintype m] [DecidableEq r] [CommRing R] [StarRing R]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Pω : Matrix n n R) (Mω : Matrix n r R) (Phatω : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Pξ := fromBlocks Pω Mω Mωᴴ Phatω
    (ξ.C * Pξ * ξ.Cᴴ).trace =
      (sys.C * Pω * sys.Cᴴ).trace + (Chat * Phatω * Chatᴴ).trace -
        (sys.C * Mω * Chatᴴ).trace - (Chat * Mωᴴ * sys.Cᴴ).trace := by
  intro ξ Pξ
  have hprod : ξ.C * Pξ * ξ.Cᴴ =
      sys.C * Pω * sys.Cᴴ + Chat * Phatω * Chatᴴ -
        sys.C * Mω * Chatᴴ - Chat * Mωᴴ * sys.Cᴴ := by
    ext i j
    have hstep : (ξ.C * Pξ) i =
        Sum.elim ((sys.C * Pω - Chat * Mωᴴ) i) ((sys.C * Mω - Chat * Phatω) i) := by
      ext x; cases x <;> simp [ξ, Pξ, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg,
        Finset.sum_neg_distrib]
    rw [Matrix.mul_apply, hstep, Fintype.sum_sum_type]
    have hCinl : ∀ x, ξ.C j (Sum.inl x) = sys.C j x := fun _ ↦ rfl
    have hCinr : ∀ x, ξ.C j (Sum.inr x) = -Chat j x := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, conjTranspose_apply, hCinl, hCinr, star_neg,
      Matrix.sub_apply, Matrix.add_apply, sub_mul, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Matrix.mul_apply]
    ring
  rw [hprod, trace_sub, trace_sub, trace_add]

/-- **Hermitian observability-Gramian block trace expansion** for frequency-limited error Gramians
$Q_\Xi = \begin{bmatrix} Q_\omega & N_\omega \\ N_\omega^\mathrm{H} & \hat Q_\omega
\end{bmatrix}$. -/
theorem trace_errorRealization_herm_obs {n r p m R : Type*}
    [Fintype n] [Fintype r] [Fintype p] [DecidableEq r] [CommRing R] [StarRing R]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Qω : Matrix n n R) (Nω : Matrix n r R) (Qhatω : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Qξ := fromBlocks Qω Nω Nωᴴ Qhatω
    (ξ.Bᴴ * Qξ * ξ.B).trace =
      (sys.Bᴴ * Qω * sys.B).trace + (Bhatᴴ * Qhatω * Bhat).trace +
        (sys.Bᴴ * Nω * Bhat).trace + (Bhatᴴ * Nωᴴ * sys.B).trace := by
  intro ξ Qξ
  have hprod : ξ.Bᴴ * Qξ * ξ.B =
      sys.Bᴴ * Qω * sys.B + Bhatᴴ * Qhatω * Bhat +
        sys.Bᴴ * Nω * Bhat + Bhatᴴ * Nωᴴ * sys.B := by
    ext i j
    have hstep : (ξ.Bᴴ * Qξ) i =
        Sum.elim ((sys.Bᴴ * Qω + Bhatᴴ * Nωᴴ) i) ((sys.Bᴴ * Nω + Bhatᴴ * Qhatω) i) := by
      ext x; cases x <;> simp [ξ, Qξ, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [Matrix.mul_apply, hstep, Fintype.sum_sum_type]
    have hBinl : ∀ x, ξ.B (Sum.inl x) j = sys.B x j := fun _ ↦ rfl
    have hBinr : ∀ x, ξ.B (Sum.inr x) j = Bhat x j := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, hBinl, hBinr, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, Matrix.mul_apply]
    ring
  rw [hprod, trace_add, trace_add, trace_add]

end PlancherelAndTrace

end Papers.arxiv_2101_04566
