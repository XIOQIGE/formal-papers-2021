module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.EnsemblesStep

import Mathlib.Tactic.Ring

/-!
# End-to-End Section 2 Equivalences: ISTA and Spectral Estimation

Distributional trajectory equivalences for the two motivating applications from Section 2 of
`arXiv:2101.07464` (Yue M. Lu, "Householder Dice"), proved under standard Lean axioms:

* `ista_hdGaussian_equiv`: `K`-step ISTA (``, `Dynamics.istaStep`) on i.i.d.
  `Q_{ij} ~ N(0, 1/m)` matches the even-index subsequence of Gaussian Householder Dice
  (`hdGaussianTrajectory`) for `2 * K ≤ min m n`.
* `spectral_hdHaar_equiv`, `spectral_hdHaar_one_step_equiv`: `K`-step and single-step spectral
  estimation (`Dynamics.subsampledMatrix`, `Dynamics.subsampledOrtho`, ``,
  ``) match Haar orthogonal Householder Dice (`hdHaarTrajectory`) for `n ≤ m`
  and `2 * K ≤ m`.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix NNReal

/-! ### Section 2.1: End-to-end ISTA equivalence (``) -/

section ISTAApplication

/-- Scaled ISTA step function incorporating `(√m)⁻¹` so `hdGaussianTrajectory` simulates
`Q_{ij} ~ N(0, 1/m)` using standard `N(0, 1)` Gaussian step vectors. -/
def istaScaledStepFn (m n K : ℕ) (y : Fin m → ℝ) (lam tau : ℝ) :
    StepFn ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct :=
  fun t yMul win ↦ istaStepFn K y lam tau t ((Real.sqrt m)⁻¹ • yMul) win

/-- Extract the `(K + 1)`-step ISTA iterate sequence from the even indices `1 + 2 * k`. -/
def istaExtract (m n K : ℕ)
    (traj : TrajVec ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct)
    (k : Fin (K + 1)) : Fin n → ℝ :=
  castVec (istaDim_even_eq m n K k.1 (Nat.lt_succ_iff.mp k.isLt))
    (traj ⟨1 + 2 * k.1, by omega⟩)

private lemma applyMode_smul_real {m n : ℕ} (c : ℝ) (Q : Matrix (Fin m) (Fin n) ℝ)
    (md : AccessMode) (v : Fin (inDim m n md) → ℝ) :
    applyMode (c • Q) md v = c • applyMode Q md v := by
  cases md
  · let w : Fin n → ℝ := v
    change applyMode (c • Q) .direct w = c • applyMode Q .direct w
    rw [applyMode_direct, applyMode_direct, Matrix.smul_mulVec]; rfl
  · let w : Fin m → ℝ := v
    change applyMode (c • Q) .adjoint w = c • applyMode Q .adjoint w
    rw [applyMode_adjoint, applyMode_adjoint, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mulVec]; rfl

private lemma directTrajectory_smul_eq {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (c : ℝ)
    (Q : Matrix (Fin m) (Fin n) ℝ) (f : StepFn ℝ m n T d initMode mode finalMode)
    (xInit : InitVec ℝ m n T d initMode mode finalMode) :
    directTrajectory (c • Q) f xInit =
      directTrajectory Q (fun t yMul win ↦ f t (c • yMul) win) xInit := by
  suffices hk : ∀ k : ℕ, k ≤ T + d → ∀ i : Fin (T + d + 1), i.1 = k →
      directTrajectory (c • Q) f xInit i =
        directTrajectory Q (fun t yMul win ↦ f t (c • yMul) win) xInit i by
    ext i j; exact congrFun (hk i.1 (Nat.lt_succ_iff.mp i.isLt) i rfl) j
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkT i hi; by_cases hkd : k ≤ d
    · let j : Fin (d + 1) := ⟨k, by omega⟩
      have hj : i = ⟨j.1, by omega⟩ := Fin.ext (by simp [j, hi])
      rw [hj, directTrajectory_init, directTrajectory_init]
    · let t : Fin T := ⟨k - d - 1, by omega⟩
      have ht : i = ⟨d + t.1 + 1, by omega⟩ := Fin.ext (by simp [t, hi]; omega)
      rw [ht, directTrajectory_step, directTrajectory_step]
      have hxt : directTrajectory (c • Q) f xInit ⟨d + t.1, by omega⟩ =
          directTrajectory Q (fun t yMul win ↦ f t (c • yMul) win) xInit ⟨d + t.1, by omega⟩ :=
        ih (d + t.1) (by dsimp [t]; omega) (by omega) ⟨d + t.1, by omega⟩ rfl
      have hwin : (fun j : Fin (d + 1) ↦
            directTrajectory (c • Q) f xInit ⟨d + t.1 - j.1, by omega⟩) =
          fun j : Fin (d + 1) ↦ directTrajectory Q (fun t yMul win ↦ f t (c • yMul) win) xInit
            ⟨d + t.1 - j.1, by omega⟩ := by
        funext j; exact ih (d + t.1 - j.1) (by dsimp [t]; omega) (by omega) _ rfl
      rw [hxt, hwin, applyMode_smul_real]

private lemma map_smul_stdRealMatrixMeasure (m n : ℕ) :
    (stdRealMatrixMeasure m n).map (fun Q : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt m)⁻¹ • Q) =
      matMeasure (gaussianReal 0 (m : ℝ≥0)⁻¹) m n := by
  rw [stdRealMatrixMeasure_eq_matMeasure, matMeasure_def, matMeasure_def]
  have hcol : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun v : Fin n → ℝ ↦ (Real.sqrt m)⁻¹ • v) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (m : ℝ≥0)⁻¹ := by
    change (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun (v : Fin n → ℝ) j ↦ (Real.sqrt m)⁻¹ * v j) = _
    rw [Measure.pi_map_pi (f := fun _ x ↦ (Real.sqrt m)⁻¹ * x)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
    congr 1; funext _
    simp only [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; exact NNReal.eq (by simp [Real.sq_sqrt (Nat.cast_nonneg m)])
  change (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun (Q : Fin m → Fin n → ℝ) i ↦ (Real.sqrt m)⁻¹ • Q i) = _
  rw [Measure.pi_map_pi (f := fun _ v ↦ (Real.sqrt m)⁻¹ • v)
    fun _ ↦ (measurable_pi_iff.mpr fun j ↦
      measurable_const.mul (measurable_pi_apply j)).aemeasurable]
  congr 1; funext _; exact hcol

/-- **End-to-end ISTA equivalence** (Section 2.1, ``): for `2 * K ≤ min m n`,
running Algorithm 1 (`hdGaussianTrajectory`) on `gaussStepMeasure (gaussianReal 0 1) m n (2 * K)`
and projecting at the even indices `1 + 2 * k` yields the exact joint law of the `K`-step ISTA
trajectory `(x₀, x₁, ..., x_K)` under i.i.d. `Q_{ij} ~ N(0, 1/m)` and `x₀ ~ νₓ`. -/
theorem ista_hdGaussian_equiv {m n K : ℕ} (hm : 2 * K ≤ m) (hn : 2 * K ≤ n)
    (y : Fin m → ℝ) (lam tau : ℝ) (νₓ : Measure (Fin n → ℝ)) :
    ((νₓ.map (istaInitVec K)).prod
        (gaussStepMeasure (gaussianReal 0 1) m n (2 * K) (istaMode K))).map
        (fun p ↦ istaExtract m n K
          (hdGaussianTrajectory hm hn (istaScaledStepFn m n K y lam tau) p.1 p.2)) =
      (νₓ.prod (matMeasure (gaussianReal 0 (m : ℝ≥0)⁻¹) m n)).map
        (fun p (k : Fin (K + 1)) ↦ (istaStep p.2 y lam tau)^[k.1] p.1) := by
  have hsc_step : ∀ t : Fin (2 * K),
      Measurable (Function.uncurry (istaScaledStepFn m n K y lam tau t)) := fun t ↦ by
    have hcomp : Function.uncurry (istaScaledStepFn m n K y lam tau t) =
        Function.uncurry (istaStepFn K y lam tau t) ∘
          fun p ↦ ((Real.sqrt m)⁻¹ • p.1, p.2) := rfl
    rw [hcomp]
    have hsmul : Measurable fun p : (Fin (outDim m n (istaMode K t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n istaInitMode (istaMode K) .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦ ((Real.sqrt m)⁻¹ • p.1, p.2) :=
      (measurable_fst.const_smul (Real.sqrt m)⁻¹).prodMk measurable_snd
    exact (measurable_istaStepFn y lam tau t).comp hsmul
  have hgauss := thm_gaussian_real hm hn (νₓ.map (istaInitVec K))
    (istaScaledStepFn m n K y lam tau) hsc_step
  have hext : Measurable (istaExtract m n K) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_castVec _).comp (measurable_pi_apply _)
  have hhd : Measurable fun p : InitVec ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct ×
        GaussStepVecs ℝ m n (2 * K) (istaMode K) ↦
        hdGaussianTrajectory hm hn (istaScaledStepFn m n K y lam tau) p.1 p.2 :=
    measurable_hdGaussianTrajectory hm hn (istaScaledStepFn m n K y lam tau) hsc_step
  have hdir : Measurable fun p : InitVec ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct ×
        Matrix (Fin m) (Fin n) ℝ ↦
        directTrajectory p.2 (istaScaledStepFn m n K y lam tau) p.1 :=
    (measurable_directTrajectory (istaScaledStepFn m n K y lam tau) hsc_step).comp
      (measurable_snd.prodMk measurable_fst)
  have hinit_meas : Measurable (istaInitVec (m := m) (n := n) K) := measurable_istaInitVec K
  have hsc_meas : Measurable (fun Q : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt m)⁻¹ • Q) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul (measurable_matrix_entry i j)
  have hprod_map : (νₓ.map (istaInitVec (m := m) K)).prod (stdRealMatrixMeasure m n) =
      (νₓ.prod (stdRealMatrixMeasure m n)).map (Prod.map (istaInitVec (m := m) K) id) := by
    rw [← Measure.map_prod_map _ _ hinit_meas measurable_id, Measure.map_id]
  have hprod_sc : νₓ.prod (matMeasure (gaussianReal 0 (m : ℝ≥0)⁻¹) m n) =
      (νₓ.prod (stdRealMatrixMeasure m n)).map
        (Prod.map id fun Q : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt m)⁻¹ • Q) := by
    rw [← map_smul_stdRealMatrixMeasure m n,
      ← Measure.map_prod_map _ _ measurable_id hsc_meas, Measure.map_id]
  have hL_eq : (fun p : InitVec ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct ×
        GaussStepVecs ℝ m n (2 * K) (istaMode K) ↦
        istaExtract m n K (hdGaussianTrajectory hm hn (istaScaledStepFn m n K y lam tau) p.1 p.2)) =
      istaExtract m n K ∘ fun p ↦
        hdGaussianTrajectory hm hn (istaScaledStepFn m n K y lam tau) p.1 p.2 := rfl
  have hR_eq : (fun p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
        (fun k : Fin (K + 1) ↦ (istaStep p.2 y lam tau)^[k.1] p.1)) ∘
        (Prod.map id fun Q : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt m)⁻¹ • Q) =
      (istaExtract m n K ∘ fun p ↦
        directTrajectory p.2 (istaScaledStepFn m n K y lam tau) p.1) ∘
        Prod.map (istaInitVec K) id := by
    funext ⟨x₀, Q⟩ k
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, istaExtract]
    have hsc : istaScaledStepFn m n K y lam tau =
        fun t yMul win ↦ istaStepFn K y lam tau t ((Real.sqrt m)⁻¹ • yMul) win := rfl
    rw [hsc, ← directTrajectory_smul_eq (Real.sqrt m)⁻¹ Q (istaStepFn K y lam tau)
      (istaInitVec K x₀)]
    exact (ista_eq_directTrajectory ((Real.sqrt m)⁻¹ • Q) y lam tau x₀ K k.1
      (Nat.lt_succ_iff.mp k.isLt)).symm
  have hR_meas : Measurable fun p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
      (fun k : Fin (K + 1) ↦ (istaStep p.2 y lam tau)^[k.1] p.1) := by
    have hcomp : (fun p : (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
          (fun k : Fin (K + 1) ↦ (istaStep p.2 y lam tau)^[k.1] p.1)) =
        (istaExtract m n K ∘ fun p ↦ directTrajectory p.2 (istaStepFn K y lam tau) p.1) ∘
          Prod.map (istaInitVec K) id := by
      funext ⟨x₀, Q⟩ k
      exact (ista_eq_directTrajectory Q y lam tau x₀ K k.1
        (Nat.lt_succ_iff.mp k.isLt)).symm
    rw [hcomp]
    exact (hext.comp ((measurable_directTrajectory (istaStepFn K y lam tau)
      (measurable_istaStepFn y lam tau)).comp (measurable_snd.prodMk measurable_fst))).comp
      (hinit_meas.prodMap measurable_id)
  rw [hL_eq, ← Measure.map_map hext hhd, hgauss, Measure.map_map hext hdir, hprod_map,
    Measure.map_map (hext.comp hdir) (hinit_meas.prodMap measurable_id), ← hR_eq,
    ← Measure.map_map hR_meas (measurable_id.prodMap hsc_meas), ← hprod_sc]

end ISTAApplication

/-! ### Section 2.2: End-to-end spectral method equivalence (``) -/

section SpectralApplication

/-- `2 * K`-step alternating access modes `[.adjoint, .direct, ...]` for iterating
`D = (1 / m) A diag(y) Aᵀ` (``). -/
def spectralIterMode (K : ℕ) : Fin (2 * K) → AccessMode :=
  fun t ↦ if t.1 % 2 = 0 then .adjoint else .direct

/-- `2 * K`-step update map embedding `K` multiplications by `D` into `squareDirectTrajectory`. -/
def spectralIterStepFn (m n K : ℕ) (hnm : n ≤ m) (y : Fin m → ℝ) :
    Fin (2 * K) → (Fin m → ℝ) → (Fin 1 → Fin m → ℝ) → (Fin m → ℝ) := fun t yMul _ ↦
  if t.1 % 2 = 0 then Matrix.diagonal y *ᵥ yMul
  else ((1 : ℝ) / m) • padZeros m n (truncHead m n hnm yMul)

private lemma measurable_spectralIterStepFn {m n K : ℕ} (hnm : n ≤ m) (y : Fin m → ℝ) :
    ∀ t : Fin (2 * K), Measurable (Function.uncurry (spectralIterStepFn m n K hnm y t)) := by
  intro t
  by_cases ht : t.1 % 2 = 0
  · have hfun : Function.uncurry (spectralIterStepFn m n K hnm y t) =
        fun p ↦ Matrix.diagonal y *ᵥ p.1 := by
      funext p; dsimp only [Function.uncurry_def, spectralIterStepFn]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    rw [hfun]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    exact measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  · have hfun : Function.uncurry (spectralIterStepFn m n K hnm y t) =
        fun p ↦ ((1 : ℝ) / m) • padZeros m n (truncHead m n hnm p.1) := by
      funext p; dsimp only [Function.uncurry_def, spectralIterStepFn]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [hfun]
    exact ((measurable_padZeros m n).comp ((measurable_truncHead m n hnm).comp
      measurable_fst)).const_smul ((1 : ℝ) / m)

private lemma spectralIter_eq_squareDirectTrajectory {m n K : ℕ} (hnm : n ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    ∀ k : ℕ, (hk : k ≤ K) →
      squareDirectTrajectory (spectralIterMode K) Q (spectralIterStepFn m n K hnm y)
          (fun _ ↦ padZeros m n x₀) ⟨2 * k, by omega⟩ =
        padZeros m n ((subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ ·)^[k] x₀) := by
  intro k hk; induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    exact squareDirectTrajectory_init _ _ _ (fun _ : Fin 1 ↦ padZeros m n x₀) (0 : Fin 1)
  | succ k ih =>
    have hk_lt : k < K := hk
    have ihk := ih (Nat.le_of_lt hk_lt)
    rw [Function.iterate_succ_apply']
    let t0 : Fin (2 * K) := ⟨2 * k, by omega⟩
    let t1 : Fin (2 * K) := ⟨2 * k + 1, by omega⟩
    have ht0 : t0.1 % 2 = 0 := by dsimp [t0]; omega
    have ht1 : t1.1 % 2 ≠ 0 := by dsimp [t1]; omega
    have hmode0 : spectralIterMode K t0 = .adjoint := by simp [spectralIterMode, ht0]
    have hmode1 : spectralIterMode K t1 = .direct := by simp [spectralIterMode, ht1]
    have hstep0 : squareDirectTrajectory (spectralIterMode K) Q (spectralIterStepFn m n K hnm y)
        (fun _ ↦ padZeros m n x₀) ⟨2 * k + 1, by omega⟩ =
        Matrix.diagonal y *ᵥ
          (Qᵀ *ᵥ padZeros m n
            ((subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ ·)^[k] x₀)) := by
      have heq0 : (⟨2 * k + 1, by omega⟩ : Fin (2 * K + 0 + 1)) = ⟨0 + t0.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [t0]; omega)
      rw [heq0, squareDirectTrajectory_step]
      dsimp only [spectralIterStepFn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      congr 1
      have hidx0 : (⟨0 + t0.1, by omega⟩ : Fin (2 * K + 0 + 1)) = ⟨2 * k, by omega⟩ :=
        Fin.ext (by dsimp [t0]; omega)
      rw [hidx0, ihk, hmode0, squareApplyMode_adjoint_real]
    have heq1 : (⟨2 * (k + 1), by omega⟩ : Fin (2 * K + 0 + 1)) = ⟨0 + t1.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp [t1]; omega)
    rw [heq1, squareDirectTrajectory_step]
    dsimp only [spectralIterStepFn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1]
    have hidx1 : (⟨0 + t1.1, by omega⟩ : Fin (2 * K + 0 + 1)) = ⟨2 * k + 1, by omega⟩ :=
      Fin.ext (by dsimp [t1]; omega)
    rw [hidx1, hstep0, hmode1, squareApplyMode_direct, subsampledMatrix_mulVec_eq m n hnm Q y]
    ext i
    by_cases hi : (i : ℕ) < n
    · simp [hi]
    · simp [hi]

/-- **End-to-end spectral method equivalence** (Section 2.2, ``,
``): for `n ≤ m` and `2 * K ≤ m`, running Algorithm 2 (`hdHaarTrajectory`) over
`2 * K` alternating steps matches `K` iterations of `x ↦ D *ᵥ x` in joint distribution. -/
theorem spectral_hdHaar_equiv {m n K : ℕ} (hnm : n ≤ m) (hm : 2 * K ≤ m)
    (y : Fin m → ℝ) (νₓ : Measure (Fin n → ℝ)) [IsProbabilityMeasure νₓ] :
    ((νₓ.map (fun x (_ : Fin 1) ↦ padZeros m n x)).prod
        (haarStepMeasure (gaussianReal 0 1) m (2 * K))).map
        (fun p (k : Fin (K + 1)) ↦ truncHead m n hnm
          (hdHaarTrajectory hm (spectralIterMode K) (spectralIterStepFn m n K hnm y) p.1 p.2
            ⟨2 * k.1, by omega⟩)) =
      (νₓ.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ))).map
        (fun p (k : Fin (K + 1)) ↦
          (subsampledMatrix (subsampledOrtho m n hnm p.2.1) y *ᵥ ·)^[k.1] p.1) := by
  let padInit : (Fin n → ℝ) → (Fin 1 → Fin m → ℝ) := fun x _ ↦ padZeros m n x
  have hpad : Measurable padInit :=
    measurable_pi_iff.mpr fun _ ↦ measurable_padZeros m n
  have hν_prob : IsProbabilityMeasure (νₓ.map padInit) :=
    (Measure.isProbabilityMeasure_map_iff hpad.aemeasurable).mpr inferInstance
  have hhaar := thm_haar_real hm (spectralIterMode K) (spectralIterStepFn m n K hnm y)
    (measurable_spectralIterStepFn hnm y) (νₓ.map padInit)
  let extTraj : (Fin (2 * K + 0 + 1) → Fin m → ℝ) → (Fin (K + 1) → Fin n → ℝ) :=
    fun traj k ↦ truncHead m n hnm (traj ⟨2 * k.1, by omega⟩)
  have hext : Measurable extTraj := measurable_pi_iff.mpr fun k ↦
    (measurable_truncHead m n hnm).comp
      (measurable_pi_apply (⟨2 * k.1, by omega⟩ : Fin (2 * K + 0 + 1)))
  have hhd_meas : Measurable fun p : (Fin 1 → Fin m → ℝ) × HaarStepVecs ℝ m (2 * K) ↦
      hdHaarTrajectory hm (spectralIterMode K) (spectralIterStepFn m n K hnm y) p.1 p.2 :=
    measurable_hdHaarTrajectory hm (spectralIterMode K) (spectralIterStepFn m n K hnm y)
      (measurable_spectralIterStepFn hnm y)
  have hsq_meas : Measurable fun p : (Fin 1 → Fin m → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
      squareDirectTrajectory (spectralIterMode K) p.2.1 (spectralIterStepFn m n K hnm y) p.1 :=
    (measurable_squareDirectTrajectory (spectralIterMode K)
      (spectralIterStepFn m n K hnm y) (measurable_spectralIterStepFn hnm y)).comp
      ((measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst)
  have hprod_map : (νₓ.map padInit).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ)) =
      (νₓ.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ))).map
        (Prod.map padInit id) := by
    rw [← Measure.map_prod_map _ _ hpad measurable_id, Measure.map_id]
  have hR_eq : (extTraj ∘ fun p : (Fin 1 → Fin m → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
        squareDirectTrajectory (spectralIterMode K) p.2.1 (spectralIterStepFn m n K hnm y) p.1) ∘
        Prod.map padInit id =
      fun p : (Fin n → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
        fun k : Fin (K + 1) ↦
          (subsampledMatrix (subsampledOrtho m n hnm p.2.1) y *ᵥ ·)^[k.1] p.1 := by
    funext ⟨x₀, Q⟩ k
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, extTraj, padInit]
    rw [spectralIter_eq_squareDirectTrajectory hnm Q.1 y x₀ k.1 (Nat.lt_succ_iff.mp k.isLt),
      truncHead_padZeros]
  change ((νₓ.map padInit).prod (haarStepMeasure (gaussianReal 0 1) m (2 * K))).map
      (extTraj ∘ fun p ↦
        hdHaarTrajectory hm (spectralIterMode K) (spectralIterStepFn m n K hnm y) p.1 p.2) = _
  rw [← Measure.map_map hext hhd_meas, hhaar, Measure.map_map hext hsq_meas, hprod_map,
    Measure.map_map (hext.comp hsq_meas) (hpad.prodMap measurable_id), hR_eq]

/-- Single-step (`K = 1`) spectral equivalence (`2 ≤ m`, `n ≤ m`): projecting
`spectral_hdHaar_equiv` at `k = 1` matches `x ↦ subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ x`
in law. -/
theorem spectral_hdHaar_one_step_equiv {m n : ℕ} (hnm : n ≤ m) (hm2 : 2 ≤ m)
    (y : Fin m → ℝ) (νₓ : Measure (Fin n → ℝ)) [IsProbabilityMeasure νₓ] :
    ((νₓ.map (fun x (_ : Fin 1) ↦ padZeros m n x)).prod
        (haarStepMeasure (gaussianReal 0 1) m 2)).map
        (fun p ↦ truncHead m n hnm
          (hdHaarTrajectory hm2 (spectralIterMode 1) (spectralIterStepFn m n 1 hnm y) p.1 p.2
            ⟨2, by omega⟩)) =
      (νₓ.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ))).map
        (fun p ↦ subsampledMatrix (subsampledOrtho m n hnm p.2.1) y *ᵥ p.1) := by
  have heq := congrArg (Measure.map (fun (traj : Fin 2 → Fin n → ℝ) ↦ traj 1))
    (spectral_hdHaar_equiv hnm (K := 1) (by simpa using hm2) y νₓ)
  have hpad : Measurable (fun x (_ : Fin 1) ↦ padZeros m n x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_padZeros m n
  have hhd : Measurable fun p : (Fin 1 → Fin m → ℝ) × HaarStepVecs ℝ m 2 ↦
      fun k : Fin 2 ↦ truncHead m n hnm
        (hdHaarTrajectory hm2 (spectralIterMode 1)
          (spectralIterStepFn m n 1 hnm y) p.1 p.2 ⟨2 * k.1, by omega⟩) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_truncHead m n hnm).comp
      ((measurable_pi_apply (⟨2 * k.1, by omega⟩ : Fin (2 * 1 + 0 + 1))).comp
        (measurable_hdHaarTrajectory hm2 (spectralIterMode 1) (spectralIterStepFn m n 1 hnm y)
          (measurable_spectralIterStepFn (K := 1) hnm y)))
  have hdir : Measurable fun p : (Fin n → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
      fun k : Fin 2 ↦ (subsampledMatrix (subsampledOrtho m n hnm p.2.1) y *ᵥ ·)^[k.1] p.1 := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have hm1 : Measurable fun p : (Fin n → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
        subsampledMatrix (subsampledOrtho m n hnm p.2.1) y := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      simp only [subsampledMatrix_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, subsampledOrtho_apply, smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        (Finset.measurable_sum Finset.univ fun r _ ↦ ?_).mul
          ((measurable_matrix_entry (j.castLE hnm) l).comp
            (measurable_subtype_coe.comp measurable_snd)))
      by_cases hrl : r = l
      · subst hrl; simp only [ite_true]
        exact ((measurable_matrix_entry (i.castLE hnm) r).comp
          (measurable_subtype_coe.comp measurable_snd)).mul measurable_const
      · simp only [hrl, ite_false, mul_zero]; exact measurable_const
    fin_cases k
    · exact measurable_fst
    · refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Function.iterate_one, Matrix.mulVec,
        dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_matrix_entry i j).comp hm1).mul ((measurable_pi_apply j).comp measurable_fst)
  rw [Measure.map_map (measurable_pi_apply 1) hhd,
    Measure.map_map (measurable_pi_apply 1) hdir] at heq
  exact heq

end SpectralApplication

end Papers.arxiv_2101_07464
