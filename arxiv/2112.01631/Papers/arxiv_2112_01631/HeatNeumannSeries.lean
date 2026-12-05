module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.HeatNeumann

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Discrete Cosine Series and Uniqueness for the Semidiscrete Neumann Heat Problem

Formalization of the residue-series derivation, half-shifted discrete cosine orthogonality,
direct IBVP verification, and ODE uniqueness in §5.2.1 of Cisneros–Deconinck (`arXiv:2112.01631v1`)
for the centered semidiscrete heat equation with first-order Neumann boundary stencils.

## Main declarations

* `heatCosineCoeff`, `heatNeumannBoundaryCombo`, `heatNeumannSeries`, `heatNeumannSeriesSol`:
  discrete half-shifted Fourier cosine coefficients, boundary temporal transform combinations,
  classical discrete cosine series on `0 ≤ n ≤ N + 1`, and its ghost-node extension to `n = -1`
  and `n = N + 2`.
* `soln_heat_centered_N_eq_series`: residue theorem evaluation converting the shifted-contour
  SD-UTM representation `soln_heat_centered_N` into `heatNeumannSeries`.
* `sum_Icc_cos_half_mul_cos_half`, `sum_Icc_cos_half_mul_cos_half_scaled`,
  `cos_half_eigen_heatDispersion`, `cos_half_neg_one_eq_zero`, `cos_half_succ_succ_eq`:
  exact discrete orthogonality, Laplacian eigenvalue identity, and ghost-node symmetry identities
  for the half-shifted cosine modes `cos(π ℓ (n + 1/2) h / (L + h))`.
* `isHeatNeumannSol_heatNeumannSeriesSol`, `eq_heatNeumannSeries_of_isHeatNeumannSol`:
  direct verification that `heatNeumannSeriesSol` solves `IsHeatNeumannSol` for arbitrary data
  `N, φ, u₁, v₁`, and uniqueness on `0 ≤ n ≤ N + 1` over `[0, T]`.

## Source correspondence

* `main.tex:1319–1342` (`\eqref{FI_Neumann_res}`, `\eqref{class_soln_heat_centered_N}`):
  `heatCosineCoeff`, `heatNeumannBoundaryCombo`, `heatNeumannSeries`, `heatNeumannSeriesSol`,
  `soln_heat_centered_N_eq_series`, `sum_Icc_cos_half_mul_cos_half`,
  `isHeatNeumannSol_heatNeumannSeriesSol`, `eq_heatNeumannSeries_of_isHeatNeumannSol`.

Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma intCast_add_two_mul_eq {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) :
    (((N : ℤ) + 2 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) + (h : ℂ) :=
  mod_cast (by push_cast; linarith [hL_eq] : (((N : ℤ) + 2 : ℤ) : ℝ) * h = L + h)

private lemma hasDerivAt_ofReal_mul (W : ℂ) (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ W * ↑τ) W t := by
  simpa using (hasDerivAt_const t W).fun_mul (ofRealCLM.hasDerivAt (x := t))

private lemma sdFourier_Icc_zero_add_one (h : ℝ) (N : ℕ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h 0 ((N : ℤ) + 1) q k = (h : ℂ) * ∑ m ∈ Finset.Icc 0 (N + 1),
      exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m : ℤ) := by
  have h1 := sdFourier_Icc_zero_natCast h (N + 1) q k
  push_cast at h1; rw [h1]; congr 1
  exact Finset.sum_congr (by ext m; simp only [Finset.mem_range, Finset.mem_Icc]; omega)
    fun _ _ ↦ rfl

private lemma neumannE0_periodic (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) :
    exp (I * (k + 2 * (π : ℂ) / ↑h) * ↑n * ↑h) *
        exp (-heatDispersion h (k + 2 * (π : ℂ) / ↑h) * ↑T) =
      exp (I * k * ↑n * ↑h) * exp (-heatDispersion h k * ↑T) := by
  have hp := periodic_exp_I_mul_int h n k; dsimp only at hp
  rw [hp, heatDispersion_periodic h k]

private lemma exp_int_Lh_periodic {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) (c : ℤ) :
    Function.Periodic (fun k : ℂ ↦ exp ((c : ℂ) * I * k * ((L : ℂ) + (h : ℂ))))
      (2 * (π : ℂ) / ↑h) := fun k ↦ by
  have hrew (ζ : ℂ) : (c : ℂ) * I * ζ * ((L : ℂ) + ↑h) =
      I * ζ * ↑(c * ((N : ℤ) + 2)) * ↑h := by
    rw [← intCast_add_two_mul_eq hL_eq]; push_cast; ring
  simpa only [hrew] using periodic_exp_I_mul_int h (c * ((N : ℤ) + 2)) k

private lemma neumann_continuous_div_exp_sub_one {L y : ℝ} (hL : 0 < L) (hy : y ≠ 0)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) : Continuous fun x : ℝ ↦
      G ((x : ℂ) + ↑y * I) / (exp (2 * I * ((x : ℂ) + ↑y * I) * ↑L) - 1) :=
  (hG.continuous.comp (by fun_prop)).div (by fun_prop) fun _ ↦
    exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by simpa using hy)

/-! ### Classical Discrete Cosine Series, Orthogonality, and ODE Uniqueness -/

section SeriesAndUniqueness

/-- Discrete Fourier cosine coefficient
`b_ℓ = (2h / L) ∑_{m=0}^{N+1} cos(π ℓ (m + 1/2) h / (L + h)) φ_m`. -/
def heatCosineCoeff (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℤ) : ℂ :=
  (2 * (h : ℂ) / (L : ℂ)) * ∑ m ∈ Finset.Icc 0 (N + 1),
    (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) * φ (m : ℤ)

/-- Definitional formula for `heatCosineCoeff`. -/
theorem heatCosineCoeff_def (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) :
    heatCosineCoeff h L N φ = fun (ℓ : ℤ) ↦
      (2 * (h : ℂ) / (L : ℂ)) * ∑ m ∈ Finset.Icc 0 (N + 1),
        (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) * φ (m : ℤ) := by
  rfl

/-- Evaluation of `heatCosineCoeff`. -/
@[simp, grind =]
theorem heatCosineCoeff_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℤ) :
    heatCosineCoeff h L N φ ℓ = (2 * (h : ℂ) / (L : ℂ)) * ∑ m ∈ Finset.Icc 0 (N + 1),
      (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) * φ (m : ℤ) := by
  rfl

/-- Neumann boundary temporal transform combination
`H(W, T) = U^{(1)}(W, T) + (-1)^{ℓ + 1} V^{(1)}(W, T)`. -/
def heatNeumannBoundaryCombo (u₁ v₁ : ℝ → ℂ) (W : ℂ) (T : ℝ) (ℓ : ℕ) : ℂ :=
  timeTransform u₁ W 0 T + (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₁ W 0 T

/-- Definitional formula for `heatNeumannBoundaryCombo`. -/
theorem heatNeumannBoundaryCombo_def (u₁ v₁ : ℝ → ℂ) (W : ℂ) (T : ℝ) :
    heatNeumannBoundaryCombo u₁ v₁ W T = fun (ℓ : ℕ) ↦
      timeTransform u₁ W 0 T + (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₁ W 0 T := by
  rfl

/-- Evaluation of `heatNeumannBoundaryCombo`. -/
@[simp, grind =]
theorem heatNeumannBoundaryCombo_apply (u₁ v₁ : ℝ → ℂ) (W : ℂ) (T : ℝ) (ℓ : ℕ) :
    heatNeumannBoundaryCombo u₁ v₁ W T ℓ =
      timeTransform u₁ W 0 T + (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₁ W 0 T := by
  rfl

/-- Classical discrete cosine series for nodes `0 ≤ n ≤ N + 1` with `L = (N + 1) * h`. -/
def heatNeumannSeries (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
  let L : ℝ := ((N : ℝ) + 1) * h
  ((L : ℂ) / ((L : ℂ) + (h : ℂ))) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
    exp (-heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ) * (T : ℂ)) *
      (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
      (heatCosineCoeff h L N φ (ℓ : ℤ) - (2 / (L : ℂ)) *
        (Real.cos (π * (ℓ : ℝ) * h / (2 * (L + h))) : ℂ) *
        heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ)) T ℓ) +
  (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
  heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) T 0 / ((L : ℂ) + (h : ℂ))

/-- Definitional formula for `heatNeumannSeries`. -/
theorem heatNeumannSeries_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) :
    heatNeumannSeries h N φ u₁ v₁ n = fun (T : ℝ) ↦
  let L : ℝ := ((N : ℝ) + 1) * h
  ((L : ℂ) / ((L : ℂ) + (h : ℂ))) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
    exp (-heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ) * (T : ℂ)) *
      (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
      (heatCosineCoeff h L N φ (ℓ : ℤ) - (2 / (L : ℂ)) *
        (Real.cos (π * (ℓ : ℝ) * h / (2 * (L + h))) : ℂ) *
        heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ)) T ℓ) +
  (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
  heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) T 0 / ((L : ℂ) + (h : ℂ)) := by
  rfl

/-- Evaluation of `heatNeumannSeries`. -/
@[simp, grind =]
theorem heatNeumannSeries_apply (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : heatNeumannSeries h N φ u₁ v₁ n T =
  let L : ℝ := ((N : ℝ) + 1) * h
  ((L : ℂ) / ((L : ℂ) + (h : ℂ))) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
    exp (-heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ) * (T : ℂ)) *
      (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
      (heatCosineCoeff h L N φ (ℓ : ℤ) - (2 / (L : ℂ)) *
        (Real.cos (π * (ℓ : ℝ) * h / (2 * (L + h))) : ℂ) *
        heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h (π * (ℓ : ℝ) / (L + h) : ℝ)) T ℓ) +
  (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
  heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) T 0 / ((L : ℂ) + (h : ℂ)) := by
  rfl

/-- Ghost-node extension of `heatNeumannSeries` satisfying the Neumann stencils at `n = -1` and
`n = N + 2`. -/
def heatNeumannSeriesSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = -1 then heatNeumannSeries h N φ u₁ v₁ 0 t - (h : ℂ) * u₁ t
  else if n = (N : ℤ) + 2 then heatNeumannSeries h N φ u₁ v₁ ((N : ℤ) + 1) t + (h : ℂ) * v₁ t
  else heatNeumannSeries h N φ u₁ v₁ n t

/-- Definitional formula for `heatNeumannSeriesSol`. -/
theorem heatNeumannSeriesSol_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) :
    heatNeumannSeriesSol h N φ u₁ v₁ n = fun (t : ℝ) ↦
  if n = -1 then heatNeumannSeries h N φ u₁ v₁ 0 t - (h : ℂ) * u₁ t
  else if n = (N : ℤ) + 2 then heatNeumannSeries h N φ u₁ v₁ ((N : ℤ) + 1) t + (h : ℂ) * v₁ t
  else heatNeumannSeries h N φ u₁ v₁ n t := by
  rfl

/-- Evaluation of `heatNeumannSeriesSol`. -/
@[simp, grind =]
theorem heatNeumannSeriesSol_apply (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (t : ℝ) : heatNeumannSeriesSol h N φ u₁ v₁ n t =
  if n = -1 then heatNeumannSeries h N φ u₁ v₁ 0 t - (h : ℂ) * u₁ t
  else if n = (N : ℤ) + 2 then heatNeumannSeries h N φ u₁ v₁ ((N : ℤ) + 1) t + (h : ℂ) * v₁ t
  else heatNeumannSeries h N φ u₁ v₁ n t := by
  rfl

private lemma sum_Icc_neg_to_pos_with_zero (K : ℕ) (f : ℤ → ℂ) :
    ∑ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f ℓ = f 0 + ∑ ℓ ∈ Finset.Icc 1 K, (f ↑ℓ + f (-↑ℓ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) = insert ((K + 1 : ℕ) : ℤ)
      (insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ))) by ext; simp; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by ext; simp; omega,
      Finset.sum_insert (by simp)]; ring

/-- Residue evaluation converting `soln_heat_centered_N` into the classical discrete cosine
series `heatNeumannSeries`. -/
theorem soln_heat_centered_N_eq_series {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) (T : ℝ) :
    soln_heat_centered_N h L δ N φ u₁ v₁ n T = heatNeumannSeries h N φ u₁ v₁ n T := by
  let M : ℕ := N + 2; have hM : 0 < M := Nat.succ_pos (N + 1)
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hLp : 0 < L + h := by positivity
  have hLp' : (L : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
  have hMh : (M : ℂ) * (h : ℂ) = (L : ℂ) + (h : ℂ) := by
    simpa [M] using intCast_add_two_mul_eq hL_eq
  let E0 (k : ℂ) := exp (I * k * ↑n * ↑h) * exp (-heatDispersion h k * ↑T)
  let sF := sdFourier h 0 ((N : ℤ) + 1) φ; let G₀ k := E0 k * sF k
  let GA k := E0 k * (exp (I * k * ↑h) * sF (-k) + sF k)
  let GB k := E0 k * ((1 + exp (I * k * ↑h)) * (timeTransform u₁ (heatDispersion h k) 0 T -
    exp (I * k * (↑L + ↑h)) * timeTransform v₁ (heatDispersion h k) 0 T))
  let G k := GA k - GB k
  have hshift₀ := intervalIntegral_shift_im_eq_of_differentiable hh (F := G₀) (fun k ↦ by
    have h1 : sF (k + 2 * ↑π / ↑h) = sF k := periodic_sdFourier h 0 ((N : ℤ) + 1) φ k
    dsimp only [G₀, E0]; rw [neumannE0_periodic, h1])
    (by dsimp only [G₀, E0, sF]; fun_prop) 0 δ
  simp only [ofReal_zero, zero_mul, add_zero] at hshift₀
  have hG_diff : Differentiable ℂ G := by
    have := (differentiable_sdFourier h 0 ((N : ℤ) + 1) φ).comp differentiable_neg
    dsimp only [G, GA, GB, E0, sF]; fun_prop
  have hG_bd (s : ℤ) (hs : s = 1 ∨ s = -1) : G ((s : ℂ) * ↑π / ↑h) = 0 := by
    let ks : ℂ := (s : ℂ) * ↑π / ↑h
    have heks : exp (I * ks * ↑h) = -1 := by
      have hksh : I * ks * ↑h = (s : ℂ) * (↑π * I) := by dsimp only [ks]; field_simp [hh']
      rw [hksh]; rcases hs with rfl | rfl <;> simp [exp_pi_mul_I]
    have hexp_eq (m : ℤ) : exp (-I * (-ks) * ↑m * ↑h) = exp (-I * ks * ↑m * ↑h) := by
      have hdiff : -I * (-ks) * ↑m * ↑h = -I * ks * ↑m * ↑h + ↑(s * m) * (2 * (π : ℂ) * I) := by
        dsimp only [ks]; push_cast; field_simp [hh']; ring
      rw [hdiff, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hsF : sF (-ks) = sF ks := by
      dsimp only [sF]; simp only [sdFourier_apply]; congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hexp_eq m]
    dsimp only [G, GA, GB]; change E0 ks * (exp (I * ks * ↑h) * sF (-ks) + sF ks) -
      E0 ks * ((1 + exp (I * ks * ↑h)) * _) = 0
    rw [heks, hsF]; ring
  have hres := rect_div_exp_two_I_mul_sub_one_eq hh hδ hM hG_diff
    (by simpa using hG_bd (-1) (Or.inr rfl)) (by simpa using hG_bd 1 (Or.inl rfl)) fun k ↦ by
    have h1 : sF (k + 2 * ↑π / ↑h) = sF k := periodic_sdFourier h 0 ((N : ℤ) + 1) φ k
    have h3 : sF (-(k + 2 * ↑π / ↑h)) = sF (-k) := by
      rw [show -(k + 2 * (π : ℂ) / ↑h) = -k - 2 * ↑π / ↑h by ring]
      simpa only [sub_add_cancel] using
        (periodic_sdFourier h 0 ((N : ℤ) + 1) φ (-k - 2 * ↑π / ↑h)).symm
    have he1 : exp (I * (k + 2 * ↑π / ↑h) * ↑h) = exp (I * k * ↑h) := by
      simpa using periodic_exp_I_mul_int h 1 k
    have hLper := exp_int_Lh_periodic hL_eq 1 k; dsimp only at hLper
    simp only [Int.cast_one, one_mul] at hLper
    have hdp : exp (2 * I * (k + 2 * ↑π / ↑h) * ↑M * ↑h) = exp (2 * I * k * ↑M * ↑h) := by
      simpa only [Int.cast_natCast] using periodic_exp_two_I_mul_int h (M : ℤ) k
    dsimp only [G, GA, GB, E0]
    rw [neumannE0_periodic, h1, h3, he1, heatDispersion_periodic h k, hLper, hdp]
  have hMh' (z : ℂ) : 2 * I * z * ↑M * ↑h = 2 * I * z * (↑L + ↑h) := by
    rw [mul_assoc _ (M : ℂ), hMh]
  simp only [hMh', hMh, (by ext; simp [M]; omega : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) =
    Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))] at hres
  let kp (x : ℝ) : ℂ := ↑x + ↑δ * I; let km (x : ℝ) : ℂ := ↑x - ↑δ * I
  have hpt_pos (x : ℝ) : G₀ (kp x) - heatNeumannUpperIntegrand h L N φ u₁ v₁ n T (kp x) =
      -(G (kp x) / (exp (2 * I * kp x * (↑L + ↑h)) - 1)) := by
    have hden : exp (2 * I * kp x * (↑L + ↑h)) - 1 ≠ 0 := by
      rw [← ofReal_add]
      exact exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hLp (by simp [kp, hδ.ne'])
    rw [heatNeumannUpperIntegrand_apply]; dsimp only [G₀, G, GA, GB, E0, sF]
    generalize exp (2 * I * kp x * (↑L + ↑h)) = E at hden ⊢; field_simp [hden]; ring
  have hpt_neg (x : ℝ) : heatNeumannLowerIntegrand h L N φ u₁ v₁ n T (km x) =
      G (km x) / (exp (2 * I * km x * (↑L + ↑h)) - 1) := by
    have hden : exp (2 * I * km x * (↑L + ↑h)) - 1 ≠ 0 := by
      rw [← ofReal_add]
      exact exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hLp (by simp [km, hδ.ne'])
    rw [heatNeumannLowerIntegrand_apply]; dsimp only [G, GA, GB, E0, sF]
    generalize exp (2 * I * km x * (↑L + ↑h)) = E at hden ⊢; field_simp [hden]
  have hc_G₀ : Continuous fun x : ℝ ↦ G₀ (kp x) := (by dsimp only [G₀, E0, sF]; fun_prop :
    Differentiable ℂ G₀).continuous.comp (by dsimp only [kp]; fun_prop)
  have hc_U : Continuous fun x : ℝ ↦ heatNeumannUpperIntegrand h L N φ u₁ v₁ n T (kp x) :=
    (hc_G₀.add (neumann_continuous_div_exp_sub_one hLp hδ.ne' hG_diff)).congr fun x ↦ by
      have hp := hpt_pos x; dsimp only [Pi.add_apply, kp] at hp ⊢
      rw [ofReal_add]; linear_combination hp
  have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [soln_heat_centered_N_apply]; change (2 * (π : ℂ))⁻¹ * (∫ x in -(π / h)..π / h, G₀ ↑x) -
    (2 * (π : ℂ))⁻¹ * (∫ x in -(π / h)..π / h, heatNeumannUpperIntegrand h L N φ u₁ v₁ n T (kp x))
    + (2 * (π : ℂ))⁻¹ * (∫ x in -(π / h)..π / h,
    heatNeumannLowerIntegrand h L N φ u₁ v₁ n T (km x)) = _
  rw [hshift₀, ← mul_sub, ← intervalIntegral.integral_sub (hc_G₀.intervalIntegrable _ _)
    (hc_U.intervalIntegrable _ _), intervalIntegral.integral_congr (fun x _ ↦ hpt_pos x),
    intervalIntegral.integral_neg, intervalIntegral.integral_congr (fun x _ ↦ hpt_neg x),
    ← mul_add, neg_add_eq_sub, hres,
    sum_Icc_neg_to_pos_with_zero (N + 1) (fun ℓ : ℤ ↦ G ((π : ℂ) * ↑ℓ / (↑L + ↑h)))]
  simp only [Int.cast_zero, mul_zero, zero_div]
  have h0_val : (2 * (π : ℂ))⁻¹ * ((π : ℂ) / (↑L + ↑h) * G 0) =
      (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
      heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) T 0 / ((L : ℂ) + (h : ℂ)) := by
    have hE00 : E0 0 = 1 := by dsimp only [E0]; rw [heatDispersion_apply]; norm_num
    have hb0 : sF 0 = (L : ℂ) * heatCosineCoeff h L N φ 0 / 2 := by
      dsimp only [sF]; rw [sdFourier_Icc_zero_add_one, heatCosineCoeff_apply]
      simp only [mul_zero, zero_mul, exp_zero, one_mul, Int.cast_zero, zero_div, Real.cos_zero,
        ofReal_one]
      field_simp [hL']
    have hH0 : timeTransform u₁ (heatDispersion h 0) 0 T -
        timeTransform v₁ (heatDispersion h 0) 0 T =
        heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) T 0 := by
      rw [heatNeumannBoundaryCombo_apply]; norm_num; ring
    dsimp only [G, GA, GB]; rw [hE00]; simp only [neg_zero, mul_zero, zero_mul, exp_zero, one_mul,
      one_add_one_eq_two, hb0, hH0]; field_simp [hLp', hpi']; ring
  rw [mul_add, mul_add, h0_val, heatNeumannSeries_apply]; dsimp only; rw [hL_eq]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  suffices hsum : ∑ x ∈ Finset.Icc 1 (N + 1), (2 * (π : ℂ))⁻¹ * ((π : ℂ) / ((L : ℂ) + (h : ℂ)) *
      (G ((π : ℂ) * ↑(x : ℤ) / ((L : ℂ) + (h : ℂ))) +
        G ((π : ℂ) * ↑(-(x : ℤ)) / ((L : ℂ) + (h : ℂ))))) =
      ∑ ℓ ∈ Finset.Icc 1 (N + 1), (L : ℂ) / ((L : ℂ) + (h : ℂ)) *
        (exp (-heatDispersion h ↑(π * ↑ℓ / (L + h)) * ↑T) *
          ↑(Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h))) *
          (heatCosineCoeff h L N φ ↑ℓ - 2 / (L : ℂ) * ↑(Real.cos (π * ↑ℓ * h / (2 * (L + h)))) *
            heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h ↑(π * ↑ℓ / (L + h))) T ℓ)) by
    rw [hsum]; ring
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let kℓ : ℂ := ((π * ↑ℓ / (L + h) : ℝ) : ℂ)
  let c_n : ℂ := (Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h)) : ℂ)
  let c_h : ℂ := (Real.cos (π * ↑ℓ * h / (2 * (L + h))) : ℂ)
  let W := heatDispersion h kℓ
  have hkpos : (π : ℂ) * ↑(ℓ : ℤ) / (↑L + ↑h) = kℓ := by dsimp only [kℓ]; push_cast; ring
  have hkneg : (π : ℂ) * ↑(-(ℓ : ℤ)) / (↑L + ↑h) = -kℓ := by dsimp only [kℓ]; push_cast; ring
  have hexp_L : exp (I * kℓ * (↑L + ↑h)) = (-1 : ℂ) ^ ℓ := by
    rw [show I * kℓ * (↑L + ↑h) = ↑ℓ * (↑π * I) by dsimp only [kℓ]; push_cast; field_simp [hLp'],
      exp_nat_mul, exp_pi_mul_I]
  have hexp_Ln : exp (I * (-kℓ) * (↑L + ↑h)) = (-1 : ℂ) ^ ℓ := by
    rw [show I * (-kℓ) * (↑L + ↑h) = -(I * kℓ * (↑L + ↑h)) by ring, exp_neg, hexp_L]
    rcases neg_one_pow_eq_or ℂ ℓ with h | h <;> rw [h] <;> norm_num
  have hcos_id (a b : ℝ) : exp (I * kℓ * ↑(a + b) * ↑h) + exp (-I * kℓ * ↑(a + b) * ↑h) +
      (exp (I * kℓ * ↑(a - b) * ↑h) + exp (-I * kℓ * ↑(a - b) * ↑h)) =
      4 * (Real.cos (π * ↑ℓ * a * h / (L + h)) : ℂ) *
        (Real.cos (π * ↑ℓ * b * h / (L + h)) : ℂ) := by
    have hc (r : ℝ) : exp (I * kℓ * ↑r * ↑h) + exp (-I * kℓ * ↑r * ↑h) =
        2 * (Real.cos (π * ↑ℓ * r * h / (L + h)) : ℂ) := by
      rw [ofReal_cos, Complex.cos, show ((π * ↑ℓ * r * h / (L + h) : ℝ) : ℂ) * I =
          I * kℓ * ↑r * ↑h by dsimp only [kℓ]; push_cast; ring,
        show -((π * ↑ℓ * r * h / (L + h) : ℝ) : ℂ) * I = -I * kℓ * ↑r * ↑h by
          dsimp only [kℓ]; push_cast; ring]; ring
    rw [hc (a + b), hc (a - b), show π * ↑ℓ * (a + b) * h / (L + h) =
        π * ↑ℓ * a * h / (L + h) + π * ↑ℓ * b * h / (L + h) by ring,
      show π * ↑ℓ * (a - b) * h / (L + h) =
        π * ↑ℓ * a * h / (L + h) - π * ↑ℓ * b * h / (L + h) by ring,
      Real.cos_add, Real.cos_sub]; push_cast; ring
  have hGA : GA kℓ + GA (-kℓ) = 2 * (L : ℂ) * exp (-W * ↑T) * c_n *
      heatCosineCoeff h L N φ ↑ℓ := by
    have he (k : ℂ) (m : ℕ) : exp (I * k * ↑n * ↑h) * (exp (I * k * ↑h) * exp (-I * (-k) * ↑m * ↑h)
        + exp (-I * k * ↑m * ↑h)) = exp (I * k * ↑((n : ℝ) + (m : ℝ) + 1) * ↑h) +
        exp (I * k * ↑((n : ℝ) - (m : ℝ)) * ↑h) := by
      rw [mul_add, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> [push_cast; push_cast] <;> ring
    dsimp only [GA, E0, sF]; rw [heatDispersion_neg, neg_neg, sdFourier_Icc_zero_add_one,
      sdFourier_Icc_zero_add_one]
    have hfactor : exp (I * kℓ * ↑n * ↑h) * exp (-W * ↑T) *
          (exp (I * kℓ * ↑h) * (↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * (-kℓ) * ↑m * ↑h) * φ ↑m)
            + ↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * kℓ * ↑m * ↑h) * φ ↑m) +
        exp (I * (-kℓ) * ↑n * ↑h) * exp (-W * ↑T) *
          (exp (I * (-kℓ) * ↑h) * (↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * kℓ * ↑m * ↑h) * φ ↑m)
            + ↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * (-kℓ) * ↑m * ↑h) * φ ↑m) =
        exp (-W * ↑T) * ((h : ℂ) * ∑ m ∈ Finset.Icc 0 (N + 1),
          (exp (I * kℓ * ↑n * ↑h) * (exp (I * kℓ * ↑h) * exp (-I * (-kℓ) * ↑m * ↑h) +
              exp (-I * kℓ * ↑m * ↑h)) +
            exp (I * (-kℓ) * ↑n * ↑h) * (exp (I * (-kℓ) * ↑h) * exp (-I * kℓ * ↑m * ↑h) +
              exp (-I * (-kℓ) * ↑m * ↑h))) * φ ↑m) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    change exp (I * kℓ * ↑n * ↑h) * exp (-W * ↑T) * _ +
      exp (I * (-kℓ) * ↑n * ↑h) * exp (-W * ↑T) * _ = _
    rw [hfactor]
    have hsum_cos : ∑ m ∈ Finset.Icc 0 (N + 1),
        (exp (I * kℓ * ↑n * ↑h) * (exp (I * kℓ * ↑h) * exp (-I * (-kℓ) * ↑m * ↑h) +
            exp (-I * kℓ * ↑m * ↑h)) +
          exp (I * (-kℓ) * ↑n * ↑h) * (exp (I * (-kℓ) * ↑h) * exp (-I * kℓ * ↑m * ↑h) +
            exp (-I * (-kℓ) * ↑m * ↑h))) * φ ↑m =
        4 * c_n * ∑ m ∈ Finset.Icc 0 (N + 1),
          (Real.cos (π * ↑ℓ * (↑m + 1 / 2) * h / (L + h)) : ℂ) * φ ↑m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 := he kℓ m
      have h2 := he (-kℓ) m; rw [neg_neg] at h2
      rw [h1, h2, show I * (-kℓ) = -I * kℓ by ring]
      have h3 := hcos_id ((n : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2)
      rw [show (n : ℝ) + 1 / 2 + ((m : ℝ) + 1 / 2) = (n : ℝ) + ↑m + 1 by ring,
        show (n : ℝ) + 1 / 2 - ((m : ℝ) + 1 / 2) = (n : ℝ) - ↑m by ring] at h3
      dsimp only [c_n]; linear_combination φ ↑m * h3
    rw [hsum_cos, heatCosineCoeff_apply, Int.cast_natCast]
    generalize ∑ m ∈ Finset.Icc 0 (N + 1),
      (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) * φ ↑m = S
    field_simp [hL']; ring
  have hGB : GB kℓ + GB (-kℓ) = 4 * exp (-W * ↑T) * c_n * c_h *
      heatNeumannBoundaryCombo u₁ v₁ W T ℓ := by
    have hbc : timeTransform u₁ W 0 T - (-1 : ℂ) ^ ℓ * timeTransform v₁ W 0 T =
        heatNeumannBoundaryCombo u₁ v₁ W T ℓ := by
      rw [heatNeumannBoundaryCombo_apply, pow_succ]; ring
    have hcos_pair : exp (I * kℓ * ↑n * ↑h) * (1 + exp (I * kℓ * ↑h)) +
        exp (I * (-kℓ) * ↑n * ↑h) * (1 + exp (I * (-kℓ) * ↑h)) = 4 * c_n * c_h := by
      have he (k : ℂ) : exp (I * k * ↑n * ↑h) * (1 + exp (I * k * ↑h)) =
          exp (I * k * ↑n * ↑h) + exp (I * k * ↑((n : ℝ) + 1) * ↑h) := by
        rw [mul_add, mul_one, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
      rw [he kℓ, he (-kℓ), show I * (-kℓ) = -I * kℓ by ring]
      have h3 := hcos_id ((n : ℝ) + 1 / 2) (1 / 2)
      have hhalf : π * ↑ℓ * (1 / 2) * h / (L + h) = π * ↑ℓ * h / (2 * (L + h)) := by
        field_simp [hLp.ne']
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring,
        show (n : ℝ) + 1 / 2 - 1 / 2 = (n : ℝ) by ring, hhalf] at h3
      dsimp only [c_n, c_h]; linear_combination h3
    dsimp only [GB, E0]; rw [heatDispersion_neg, hexp_L, hexp_Ln]
    change exp (I * kℓ * ↑n * ↑h) * exp (-W * ↑T) * ((1 + exp (I * kℓ * ↑h)) * _) +
      exp (I * (-kℓ) * ↑n * ↑h) * exp (-W * ↑T) * ((1 + exp (I * (-kℓ) * ↑h)) * _) = _
    rw [hbc]
    linear_combination exp (-W * ↑T) * heatNeumannBoundaryCombo u₁ v₁ W T ℓ * hcos_pair
  rw [hkpos, hkneg]; dsimp only [G]
  rw [show (GA kℓ - GB kℓ) + (GA (-kℓ) - GB (-kℓ)) = (GA kℓ + GA (-kℓ)) - (GB kℓ + GB (-kℓ))
    by ring, hGA, hGB]
  dsimp only [W, c_n, c_h, kℓ]
  generalize heatDispersion h ↑(π * ↑ℓ / (L + h)) = W₀
  generalize (Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h)) : ℂ) = cn₀
  generalize (Real.cos (π * ↑ℓ * h / (2 * (L + h))) : ℂ) = ch₀
  field_simp [hLp', hL', hpi']; ring

private lemma sum_Icc_cos_pi_mul_div_succ (K : ℕ) {k : ℤ} (hk0 : k ≠ 0)
    (hk1 : -2 * ((K : ℤ) + 1) < k) (hk2 : k < 2 * ((K : ℤ) + 1)) :
    ∑ ℓ ∈ Finset.Icc 1 K, Real.cos (π * ↑ℓ * ↑k / ((K : ℝ) + 1)) =
      -(1 + (-1 : ℝ) ^ k) / 2 := by
  let M := K + 1; have hM_r : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  let ζ := exp (I * ↑π * ↑k / ↑M); let f := fun ℓ : ℕ ↦ Real.cos (π * ↑ℓ * ↑k / ↑M)
  have hζ_pow : ζ ^ (2 * M) = 1 := by
    dsimp only [ζ]; rw [← exp_nat_mul, show ((2 * M : ℕ) : ℂ) * (I * ↑π * ↑k / ↑M) =
      ↑k * (2 * ↑π * I) by push_cast; field_simp [hM_c], exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨j, hj⟩ := exp_eq_one_iff.mp h1
    have hk_int : k = 2 * ↑M * j := Int.cast_injective (α := ℂ) (by
      have hm := congrArg (· * ↑M / (↑π * I)) hj; push_cast
      field_simp [hM_c, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero] at hm ⊢
      linear_combination hm)
    exact hk0 (by rw [hk_int, (by nlinarith [show (M : ℤ) = ↑K + 1 from rfl] : j = 0), mul_zero])
  have hsum_re : ∑ ℓ ∈ Finset.range (2 * M), f ℓ = 0 := by
    have h0 := congrArg Complex.re ((mul_eq_zero.mp (by rw [geom_sum_mul ζ (2 * M), hζ_pow,
      sub_self])).resolve_right (sub_ne_zero.mpr hζ_ne))
    rw [re_sum, zero_re] at h0; rw [← h0]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only [ζ, f]; rw [← exp_nat_mul, show ↑ℓ * (I * ↑π * ↑k / ↑M) =
        ((π * ↑ℓ * ↑k / ↑M : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  rw [(by omega : 2 * M = M + M), Finset.sum_range_add] at hsum_re
  have hIcc : ∑ ℓ ∈ Finset.Icc 1 K, f ℓ = ∑ ℓ ∈ Finset.range K, f (ℓ + 1) := by
    rw [show Finset.Icc 1 K = Finset.Ico 1 (K + 1) from rfl, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [add_comm 1 ℓ]
  have hsplit1 : ∑ ℓ ∈ Finset.range M, f ℓ = 1 + ∑ ℓ ∈ Finset.Icc 1 K, f ℓ := by
    change ∑ ℓ ∈ Finset.range (K + 1), f ℓ = _
    rw [Finset.sum_range_succ', hIcc]; simp [f, add_comm]
  have hsplit2 : ∑ ℓ ∈ Finset.range M, f (M + ℓ) = (-1 : ℝ) ^ k + ∑ ℓ ∈ Finset.Icc 1 K, f ℓ := by
    change ∑ ℓ ∈ Finset.range (K + 1), f (M + ℓ) = _; rw [Finset.sum_range_succ']
    rw [show f (M + 0) = (-1 : ℝ) ^ k by rw [Nat.add_zero]; dsimp only [f]; rw [show π * (M : ℝ) *
        ↑k / ↑M = ↑k * π by field_simp [hM_r], Real.cos_int_mul_pi], add_comm, hIcc,
      ← Finset.sum_range_reflect (fun j ↦ f (j + 1)) K]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj; dsimp only [f]
    rw [show π * ↑(M + (j + 1)) * ↑k / ↑M = -(π * ↑(K - 1 - j + 1) * ↑k / ↑M) + ↑k * (2 * π) by
      rw [show M + (j + 1) = 2 * M - (K - 1 - j + 1) by dsimp only [M]; omega,
        Nat.cast_sub (by dsimp only [M]; omega)]; push_cast; field_simp [hM_r]; ring]
    simpa only [zsmul_eq_mul, Real.cos_neg] using (Real.cos_periodic.int_mul k)
      (-(π * ↑(K - 1 - j + 1) * ↑k / ↑M))
  rw [hsplit1, hsplit2] at hsum_re; dsimp only [f, M] at hsum_re; push_cast at hsum_re; linarith

/-- Exact discrete half-shift cosine orthogonality on `Finset.Icc 0 (N + 1)`:
`1 / (N + 2) + (2 / (N + 2)) ∑_{ℓ=1}^{N+1} cos(π ℓ (m + 1/2)/(N + 2)) cos(π ℓ (n + 1/2)/(N + 2)) =
if m = n then 1 else 0`. -/
theorem sum_Icc_cos_half_mul_cos_half (N : ℕ) {m n : ℕ} (hm : m ∈ Finset.Icc 0 (N + 1))
    (hn : n ∈ Finset.Icc 0 (N + 1)) :
    1 / ((N : ℝ) + 2) + (2 / ((N : ℝ) + 2)) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
      Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) / ((N : ℝ) + 2)) *
        Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) / ((N : ℝ) + 2)) =
      if m = n then 1 else 0 := by
  simp only [Finset.mem_Icc] at hm hn; let M : ℝ := (N : ℝ) + 2
  have hsum2 : 2 * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
      Real.cos (π * ↑ℓ * (↑m + 1 / 2) / M) * Real.cos (π * ↑ℓ * (↑n + 1 / 2) / M) =
      ∑ ℓ ∈ Finset.Icc 1 (N + 1), Real.cos (π * ↑ℓ * ↑((m : ℤ) - ↑n) / M) +
      ∑ ℓ ∈ Finset.Icc 1 (N + 1), Real.cos (π * ↑ℓ * ↑((m : ℤ) + ↑n + 1) / M) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show π * ↑ℓ * ↑((m : ℤ) - ↑n) / M = π * ↑ℓ * (↑m + 1 / 2) / M - π * ↑ℓ * (↑n + 1 / 2) / M
        by push_cast; ring,
      show π * ↑ℓ * ↑((m : ℤ) + ↑n + 1) / M =
        π * ↑ℓ * (↑m + 1 / 2) / M + π * ↑ℓ * (↑n + 1 / 2) / M by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring
  have hplus := sum_Icc_cos_pi_mul_div_succ (N + 1) (k := (m : ℤ) + ↑n + 1)
    (by omega) (by omega) (by omega)
  have hpow2 (z : ℤ) : (-1 : ℝ) ^ (2 * z) = 1 := by
    rw [zpow_mul]; norm_num
  have hM' : ((N + 1 : ℕ) : ℝ) + 1 = M := by dsimp only [M]; push_cast; ring
  rw [hM'] at hplus
  have htot : 1 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
      Real.cos (π * ↑ℓ * (↑m + 1 / 2) / M) * Real.cos (π * ↑ℓ * (↑n + 1 / 2) / M) =
      if m = n then M else 0 := by
    by_cases hmn : m = n
    · subst hmn; simp only [ite_true, hsum2, sub_self, Int.cast_zero, mul_zero, zero_div,
        Real.cos_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show N + 1 + 1 - 1 = N + 1 by omega]
      rw [hplus, show (m : ℤ) + ↑m + 1 = 2 * ↑m + 1 by ring, zpow_add₀ (by norm_num), hpow2 m]
      dsimp only [M]; norm_num; ring
    · simp only [hmn, ite_false, hsum2]
      have hminus := sum_Icc_cos_pi_mul_div_succ (N + 1) (k := (m : ℤ) - ↑n)
        (by omega) (by omega) (by omega)
      rw [hM'] at hminus
      have hpar : (-1 : ℝ) ^ ((m : ℤ) + ↑n + 1) = -((-1 : ℝ) ^ ((m : ℤ) - ↑n)) := by
        rw [show (m : ℤ) + ↑n + 1 = ((m : ℤ) - ↑n) + (2 * ↑n + 1) by ring,
          zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), hpow2 n]; norm_num
      rw [hminus, hplus, hpar]; ring
  have hM_ne : M ≠ 0 := by dsimp only [M]; positivity
  rw [show 1 / M + 2 / M * ∑ ℓ ∈ Finset.Icc 1 (N + 1), _ =
    (1 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N + 1), _) / M by ring, htot]
  split_ifs <;> simp [hM_ne]

/-- Scaled discrete half-shift cosine orthogonality on `Finset.Icc 0 (N + 1)` with step size
`h > 0` and interval length `L = (N + 1) * h`. -/
theorem sum_Icc_cos_half_mul_cos_half_scaled {h : ℝ} (hh : 0 < h) (N : ℕ) {m n : ℕ}
    (hm : m ∈ Finset.Icc 0 (N + 1)) (hn : n ∈ Finset.Icc 0 (N + 1)) :
    let L := ((N : ℝ) + 1) * h
    1 / ((L : ℂ) + (h : ℂ)) + (2 / ((L : ℂ) + (h : ℂ))) *
      ∑ ℓ ∈ Finset.Icc 1 (N + 1),
        (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
          (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) =
      (if m = n then 1 else 0) / (h : ℂ) := by
  intro L
  have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_Icc_cos_half_mul_cos_half N hm hn)
  have harg (ℓ k : ℕ) : π * (ℓ : ℝ) * ((k : ℝ) + 1 / 2) * h / (L + h) =
      π * ↑ℓ * (↑k + 1 / 2) / (↑N + 2) := by
    dsimp only [L]; field_simp [hh.ne']; ring
  have horth : 1 / ((N : ℂ) + 2) + (2 / ((N : ℂ) + 2)) *
      ∑ ℓ ∈ Finset.Icc 1 (N + 1),
        (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
          (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) =
      if m = n then 1 else 0 := by
    have hterm (ℓ : ℕ) :
        (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
          (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) =
        ((Real.cos (π * ↑ℓ * (↑m + 1 / 2) / (↑N + 2)) *
          Real.cos (π * ↑ℓ * (↑n + 1 / 2) / (↑N + 2)) : ℝ) : ℂ) := by
      rw [harg ℓ m, harg ℓ n, ofReal_mul]
    simp_rw [hterm, ← ofReal_sum]
    split_ifs at hcast ⊢ <;>
      simpa only [ofReal_one, ofReal_zero, ofReal_add, ofReal_mul, ofReal_div, ofReal_natCast,
        ofReal_ofNat] using hcast
  have h1 := congrArg (· / (h : ℂ)) horth
  generalize ∑ ℓ ∈ Finset.Icc 1 (N + 1),
    (Real.cos (π * (ℓ : ℝ) * ((m : ℝ) + 1 / 2) * h / (L + h)) : ℂ) *
      (Real.cos (π * (ℓ : ℝ) * ((n : ℝ) + 1 / 2) * h / (L + h)) : ℂ) = S at h1 ⊢
  have hLh_eq : (L : ℂ) + (h : ℂ) = ((N : ℂ) + 2) * (h : ℂ) := by
    dsimp only [L]; push_cast; ring
  rw [hLh_eq]
  field_simp [hh_ne, show (N : ℂ) + 2 ≠ 0 by exact_mod_cast (Nat.succ_pos (N + 1)).ne'] at h1 ⊢
  linear_combination h1

/-- Discrete Laplacian eigenvalue identity for the half-shifted cosine modes
`cos(π ℓ (n + 1/2) h / (L + h))` with `L = (N + 1) * h`. -/
theorem cos_half_eigen_heatDispersion (h : ℝ) (N ℓ : ℕ) (n : ℤ) :
    let L := ((N : ℝ) + 1) * h
    ((Real.cos (π * ↑ℓ * (↑(n + 1) + 1 / 2) * h / (L + h)) : ℂ) -
        2 * (Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h)) : ℂ) +
        (Real.cos (π * ↑ℓ * (↑(n - 1) + 1 / 2) * h / (L + h)) : ℂ)) / ↑h ^ 2 =
      -heatDispersion h (π * ↑ℓ / (L + h) : ℝ) *
        (Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h)) : ℂ) := by
  intro L; let θ : ℝ := π * ↑ℓ * h / (L + h)
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) (show
      Real.cos ((↑n + 1 / 2) * θ + θ) - 2 * Real.cos ((↑n + 1 / 2) * θ) +
        Real.cos ((↑n + 1 / 2) * θ - θ) =
        -(2 * (1 - Real.cos θ)) * Real.cos ((↑n + 1 / 2) * θ) by
      rw [Real.cos_add, Real.cos_sub]; ring)
  simp only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_neg] at hcast
  rw [show π * ↑ℓ * (↑(n + 1) + 1 / 2) * h / (L + h) = (↑n + 1 / 2) * θ + θ by
      dsimp only [θ]; push_cast; ring,
    show π * ↑ℓ * (↑n + 1 / 2) * h / (L + h) = (↑n + 1 / 2) * θ by dsimp only [θ]; ring,
    show π * ↑ℓ * (↑(n - 1) + 1 / 2) * h / (L + h) = (↑n + 1 / 2) * θ - θ by
      dsimp only [θ]; push_cast; ring,
    heatDispersion_ofReal_eq, show π * ↑ℓ / (L + h) * h = θ by dsimp only [θ]; ring, hcast]
  push_cast; ring

/-- Left homogeneous Neumann symmetry of the half-shifted cosine modes between `n = -1` and
`n = 0`. -/
theorem cos_half_neg_one_eq_zero (h : ℝ) (N ℓ : ℕ) :
    let L := ((N : ℝ) + 1) * h
    Real.cos (π * ↑ℓ * ((-1 : ℤ) + 1 / 2) * h / (L + h)) =
      Real.cos (π * ↑ℓ * ((0 : ℤ) + 1 / 2) * h / (L + h)) := by
  intro L; rw [show π * ↑ℓ * (((-1 : ℤ) : ℝ) + 1 / 2) * h / (L + h) =
    -(π * ↑ℓ * (((0 : ℤ) : ℝ) + 1 / 2) * h / (L + h)) by push_cast; ring, Real.cos_neg]

/-- Right homogeneous Neumann symmetry of the half-shifted cosine modes between `n = N + 2` and
`n = N + 1`. -/
theorem cos_half_succ_succ_eq {h : ℝ} (hh : h ≠ 0) (N ℓ : ℕ) :
    let L := ((N : ℝ) + 1) * h
    Real.cos (π * ↑ℓ * (↑((N : ℤ) + 2) + 1 / 2) * h / (L + h)) =
      Real.cos (π * ↑ℓ * (↑((N : ℤ) + 1) + 1 / 2) * h / (L + h)) := by
  intro L
  have h1 : π * ↑ℓ * (↑((N : ℤ) + 2) + 1 / 2) * h / (L + h) =
      (ℓ : ℝ) * π + π * ↑ℓ * h / (2 * (L + h)) := by
    dsimp only [L]; push_cast; field_simp [hh]; ring
  have h2 : π * ↑ℓ * (↑((N : ℤ) + 1) + 1 / 2) * h / (L + h) =
      (ℓ : ℝ) * π - π * ↑ℓ * h / (2 * (L + h)) := by
    dsimp only [L]; push_cast; field_simp [hh]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

/-- Direct PDE/IC/BC verification that `heatNeumannSeriesSol` solves `IsHeatNeumannSol`. -/
theorem isHeatNeumannSol_heatNeumannSeriesSol {h : ℝ} (hh : 0 < h) (N : ℕ) (φ : ℤ → ℂ)
    {u₁ v₁ : ℝ → ℂ} (hu₁ : Continuous u₁) (hv₁ : Continuous v₁) (T : ℝ) :
    IsHeatNeumannSol h N φ u₁ v₁ T (heatNeumannSeriesSol h N φ u₁ v₁) := by
  let L : ℝ := ((N : ℝ) + 1) * h
  have hL_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hLh_ne : (L : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < L + h by positivity).ne'
  let c : ℕ → ℤ → ℂ := fun ℓ m ↦ (Real.cos (π * ↑ℓ * (↑m + 1 / 2) * h / (L + h)) : ℂ)
  have hcos_orth_scaled {m n : ℕ} (hm : m ∈ Finset.Icc 0 (N + 1))
      (hn : n ∈ Finset.Icc 0 (N + 1)) :
      1 / ((L : ℂ) + (h : ℂ)) + (2 / ((L : ℂ) + (h : ℂ))) *
        ∑ ℓ ∈ Finset.Icc 1 (N + 1), c ℓ ↑m * c ℓ ↑n =
        (if m = n then 1 else 0) / (h : ℂ) := by
    simpa only [c, L, Int.cast_natCast] using sum_Icc_cos_half_mul_cos_half_scaled hh N hm hn
  have hcos_orth {m n : ℕ} (hm : m ∈ Finset.Icc 0 (N + 1)) (hn : n ∈ Finset.Icc 0 (N + 1)) :
      1 / ((N : ℂ) + 2) + (2 / ((N : ℂ) + 2)) * ∑ ℓ ∈ Finset.Icc 1 (N + 1), c ℓ ↑m * c ℓ ↑n =
        if m = n then 1 else 0 := by
    have h1 := congrArg (· * (h : ℂ)) (hcos_orth_scaled hm hn)
    have hLh_eq : (L : ℂ) + (h : ℂ) = ((N : ℂ) + 2) * (h : ℂ) := by
      dsimp only [L]; push_cast; ring
    rw [hLh_eq] at h1
    field_simp [hh_ne, show (N : ℂ) + 2 ≠ 0 by exact_mod_cast (Nat.succ_pos (N + 1)).ne'] at h1 ⊢
    linear_combination h1
  have hic (n : ℤ) (hn : n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1)) :
      heatNeumannSeriesSol h N φ u₁ v₁ n 0 = φ n := by
    simp only [Finset.mem_Icc] at hn
    have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1
    rw [heatNeumannSeriesSol_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun hN ↦ absurd hN (by omega)), heatNeumannSeries_apply]
    simp only [ofReal_zero, mul_zero, exp_zero, one_mul, heatNeumannBoundaryCombo_apply,
      timeTransform_apply, intervalIntegral.integral_same, add_zero, sub_zero, zero_div]
    have hb0 : (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) =
        (1 / ((N : ℂ) + 2)) * ∑ m ∈ Finset.Icc 0 (N + 1), φ ↑m := by
      rw [heatCosineCoeff_apply]
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, ofReal_one, one_mul]
      have hLh_eq : (L : ℂ) + (h : ℂ) = ((N : ℂ) + 2) * (h : ℂ) := by
        dsimp only [L]; push_cast; ring
      rw [hLh_eq]; field_simp [hL_ne, hh_ne]
    have hsum1 : ((L : ℂ) / ((L : ℂ) + (h : ℂ))) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
        (Real.cos (π * ↑ℓ * (↑n + 1 / 2) * h / (L + h)) : ℂ) * heatCosineCoeff h L N φ ↑ℓ =
        (2 / ((N : ℂ) + 2)) * ∑ ℓ ∈ Finset.Icc 1 (N + 1),
          ∑ m ∈ Finset.Icc 0 (N + 1), (c ℓ ↑m * c ℓ ↑n.toNat) * φ ↑m := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [heatCosineCoeff_apply, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hLh_eq : (L : ℂ) + (h : ℂ) = ((N : ℂ) + 2) * (h : ℂ) := by
        dsimp only [L]; push_cast; ring
      dsimp only [c]
      simp only [Int.cast_natCast, hn_eq, hLh_eq]; field_simp [hL_ne, hh_ne]
    rw [hb0, hsum1, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun m hm ↦ by
        rw [← Finset.sum_mul, ← mul_assoc, add_comm, ← add_mul, hcos_orth hm
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)],
      Finset.sum_eq_single_of_mem n.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun m _ hm ↦ by simp [hm])]
    simp [hn_eq]
  have hbc1 : ∀ t ∈ Icc (0 : ℝ) T,
      (heatNeumannSeriesSol h N φ u₁ v₁ 0 t - heatNeumannSeriesSol h N φ u₁ v₁ (-1) t) /
        (h : ℂ) = u₁ t := fun t _ ↦ by
    simp only [heatNeumannSeriesSol_apply, show (0 : ℤ) ≠ -1 by omega,
      show (0 : ℤ) ≠ (N : ℤ) + 2 by omega, ↓reduceIte, sub_sub_cancel]
    exact mul_div_cancel_left₀ _ hh_ne
  have hbc2 : ∀ t ∈ Icc (0 : ℝ) T, (heatNeumannSeriesSol h N φ u₁ v₁ ((N : ℤ) + 2) t -
      heatNeumannSeriesSol h N φ u₁ v₁ ((N : ℤ) + 1) t) / (h : ℂ) = v₁ t := fun t _ ↦ by
    simp only [heatNeumannSeriesSol_apply, show (N : ℤ) + 2 ≠ -1 by omega,
      show (N : ℤ) + 1 ≠ -1 by omega, show (N : ℤ) + 1 ≠ (N : ℤ) + 2 by omega, ↓reduceIte,
      add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ hh_ne
  rw [isHeatNeumannSol_iff]
  refine ⟨?_, hic, hbc1, hbc2⟩
  intro n hn t _; simp only [Finset.mem_Icc] at hn
  have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1
  rw [(funext fun τ ↦ by simp [heatNeumannSeriesSol_apply, show n ≠ -1 by omega,
    show n ≠ (N : ℤ) + 2 by omega] : heatNeumannSeriesSol h N φ u₁ v₁ n =
    heatNeumannSeries h N φ u₁ v₁ n)]
  let Wℓ : ℕ → ℂ := fun ℓ ↦ heatDispersion h (π * ↑ℓ / (L + h) : ℝ)
  have hc0 (ℓ : ℕ) : c ℓ 0 = (Real.cos (π * ↑ℓ * h / (2 * (L + h))) : ℂ) := by
    dsimp only [c]; congr 1; congr 1; push_cast; field_simp [show L + h ≠ 0 by positivity]; ring
  have hcN1 (ℓ : ℕ) : (-1 : ℂ) ^ ℓ * c ℓ 0 = c ℓ ((N : ℤ) + 1) := by
    rw [hc0 ℓ]; dsimp only [c]
    have harg : π * ↑ℓ * (↑((N : ℤ) + 1) + 1 / 2) * h / (L + h) =
        (ℓ : ℝ) * π - π * ↑ℓ * h / (2 * (L + h)) := by
      dsimp only [L]; push_cast; field_simp [hh.ne']; ring
    have hreal : (-1 : ℝ) ^ ℓ * Real.cos (π * ↑ℓ * h / (2 * (L + h))) =
        Real.cos (π * ↑ℓ * (↑((N : ℤ) + 1) + 1 / 2) * h / (L + h)) := by
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
    exact_mod_cast hreal
  let B := 2 / ((L : ℂ) + (h : ℂ))
  let A (ℓ : ℕ) (τ : ℝ) := ((L : ℂ) / ((L : ℂ) + (h : ℂ))) * heatCosineCoeff h L N φ ↑ℓ -
    B * c ℓ 0 * heatNeumannBoundaryCombo u₁ v₁ (Wℓ ℓ) τ ℓ
  let C₀ (τ : ℝ) := (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
    heatNeumannBoundaryCombo u₁ v₁ (heatDispersion h 0) τ 0 / ((L : ℂ) + (h : ℂ))
  have hser_eq (m : ℤ) (τ : ℝ) : heatNeumannSeries h N φ u₁ v₁ m τ =
      (∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑τ) * c ℓ m * A ℓ τ) + C₀ τ := by
    rw [heatNeumannSeries_apply]; dsimp only [C₀, A, B, Wℓ, L]
    rw [Finset.mul_sum, add_sub_assoc]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hc0 ℓ]; dsimp only [c, L]; field_simp [hL_ne, hLh_ne]
  have hderiv_each : ∀ ℓ ∈ Finset.Icc 1 (N + 1),
      HasDerivAt (fun τ : ℝ ↦ exp (-Wℓ ℓ * ↑τ) * c ℓ n * A ℓ τ)
        (-Wℓ ℓ * (exp (-Wℓ ℓ * ↑t) * c ℓ n * A ℓ t) - (B * c ℓ 0 * c ℓ n * u₁ t +
          B * c ℓ 0 * c ℓ n * ((-1 : ℂ) ^ (ℓ + 1) * v₁ t))) t :=
    fun ℓ _ ↦ (((((hasDerivAt_exp _).comp t (hasDerivAt_ofReal_mul (-Wℓ ℓ) t)).mul_const
      (((L : ℂ) / ((L : ℂ) + (h : ℂ))) * heatCosineCoeff h L N φ ↑ℓ)).sub
      (((hasDerivAt_exp_neg_mul_timeTransform (W := Wℓ ℓ) (T := t) hu₁).add
      ((hasDerivAt_exp_neg_mul_timeTransform (W := Wℓ ℓ) (T := t) hv₁).const_mul
      ((-1 : ℂ) ^ (ℓ + 1)))).const_mul (B * c ℓ 0))).const_mul (c ℓ n)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [Function.comp_apply, A, B, heatNeumannBoundaryCombo_apply, Pi.add_apply,
          Pi.sub_apply, neg_mul, pow_succ]; ring))
      |>.congr_deriv (by simp only [A, B, heatNeumannBoundaryCombo_apply]; ring)
  have hW0 : heatDispersion h 0 = 0 := by rw [heatDispersion_apply]; norm_num
  have hderiv_0 : HasDerivAt C₀ (-(1 / ((L : ℂ) + (h : ℂ)) * u₁ t) +
      1 / ((L : ℂ) + (h : ℂ)) * v₁ t) t := by
    have h0_eq : C₀ = fun τ : ℝ ↦
        (L : ℂ) * heatCosineCoeff h L N φ 0 / (2 * ((L : ℂ) + (h : ℂ))) -
          ((exp (-0 * ↑τ) * timeTransform u₁ 0 0 τ -
            exp (-0 * ↑τ) * timeTransform v₁ 0 0 τ) / ((L : ℂ) + (h : ℂ))) := funext fun τ ↦ by
      dsimp only [C₀]; rw [heatNeumannBoundaryCombo_apply, hW0]; norm_num; ring
    rw [h0_eq]
    have hd := (((hasDerivAt_exp_neg_mul_timeTransform (W := 0) (T := t) hu₁).sub
      (hasDerivAt_exp_neg_mul_timeTransform (W := 0) (T := t) hv₁)).div_const
      ((L : ℂ) + (h : ℂ))).const_sub ((L : ℂ) * heatCosineCoeff h L N φ 0 /
        (2 * ((L : ℂ) + (h : ℂ))))
    refine hd.congr_deriv ?_; simp only [neg_zero, zero_mul]; ring
  refine (((HasDerivAt.fun_sum hderiv_each).add hderiv_0).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp only [Pi.add_apply]; exact hser_eq n τ)).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hS_m1 : heatNeumannSeries h N φ u₁ v₁ (-1) t = heatNeumannSeries h N φ u₁ v₁ 0 t := by
    simp only [heatNeumannSeries_apply]; congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [cos_half_neg_one_eq_zero h N ℓ]
  have hS_N2 : heatNeumannSeries h N φ u₁ v₁ ((N : ℤ) + 2) t =
      heatNeumannSeries h N φ u₁ v₁ ((N : ℤ) + 1) t := by
    simp only [heatNeumannSeries_apply]; congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [cos_half_succ_succ_eq hh.ne' N ℓ]
  have hsol_decomp (m : ℤ) : heatNeumannSeriesSol h N φ u₁ v₁ m t =
      (if m = -1 then -((h : ℂ) * u₁ t) else 0) +
      (if m = (N : ℤ) + 2 then (h : ℂ) * v₁ t else 0) +
      heatNeumannSeries h N φ u₁ v₁ m t := by
    rw [heatNeumannSeriesSol_apply]
    by_cases hm1 : m = -1
    · subst hm1; simp only [↓reduceIte, show (-1 : ℤ) ≠ (N : ℤ) + 2 by omega, hS_m1]; ring
    · by_cases hmN2 : m = (N : ℤ) + 2
      · subst hmN2; simp only [hm1, ↓reduceIte, hS_N2]; ring
      · simp only [hm1, hmN2, ↓reduceIte]; ring
  have hbulk : ∑ ℓ ∈ Finset.Icc 1 (N + 1), -Wℓ ℓ * (exp (-Wℓ ℓ * ↑t) * c ℓ n * A ℓ t) =
      (heatNeumannSeries h N φ u₁ v₁ (n + 1) t - 2 * heatNeumannSeries h N φ u₁ v₁ n t +
        heatNeumannSeries h N φ u₁ v₁ (n - 1) t) / ↑h ^ 2 := by
    rw [hser_eq (n + 1) t, hser_eq n t, hser_eq (n - 1) t,
      show (∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ (n + 1) * A ℓ t + C₀ t) -
          2 * (∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ n * A ℓ t + C₀ t) +
          (∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ (n - 1) * A ℓ t + C₀ t) =
        ∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ (n + 1) * A ℓ t -
          2 * ∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ n * A ℓ t +
          ∑ ℓ ∈ Finset.Icc 1 (N + 1), exp (-Wℓ ℓ * ↑t) * c ℓ (n - 1) * A ℓ t by ring,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have heig := cos_half_eigen_heatDispersion h N ℓ n
    dsimp only [L] at heig; dsimp only [Wℓ, c, L]
    linear_combination exp (-Wℓ ℓ * ↑t) * A ℓ t * heig.symm
  have hbd_sum (m : ℕ) (hm : m ∈ Finset.Icc 0 (N + 1)) (v : ℂ) :
      1 / ((L : ℂ) + (h : ℂ)) * v + ∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ ↑m * c ℓ n * v =
        (if n = ↑m then v else 0) / (h : ℂ) := by
    have hsum : ∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ ↑m * c ℓ n * v =
        B * (∑ ℓ ∈ Finset.Icc 1 (N + 1), c ℓ ↑m * c ℓ ↑n.toNat) * v := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hn_eq]; ring
    rw [hsum, show 1 / ((L : ℂ) + (h : ℂ)) * v + B * (∑ ℓ ∈ Finset.Icc 1 (N + 1),
        c ℓ ↑m * c ℓ ↑n.toNat) * v = (1 / ((L : ℂ) + (h : ℂ)) + (2 / ((L : ℂ) + (h : ℂ))) *
        ∑ ℓ ∈ Finset.Icc 1 (N + 1), c ℓ ↑m * c ℓ ↑n.toNat) * v by dsimp only [B]; ring,
      hcos_orth_scaled hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    by_cases hmn : m = n.toNat
    · subst hmn; simp [hn_eq, div_eq_inv_mul]
    · simp [hmn, show n ≠ ↑m by omega]
  have hbd_u : 1 / ((L : ℂ) + (h : ℂ)) * u₁ t +
      ∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ 0 * c ℓ n * u₁ t =
      (if n - 1 = -1 then (h : ℂ) * u₁ t else 0) / ↑h ^ 2 := by
    have hu := hbd_sum 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (u₁ t)
    simp only [Nat.cast_zero] at hu; rw [hu]
    by_cases hn0 : n = 0
    · simp [hn0]; field_simp [hh_ne]
    · simp [hn0, show n - 1 ≠ -1 by omega]
  have hbd_v : 1 / ((L : ℂ) + (h : ℂ)) * v₁ t -
      ∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ 0 * c ℓ n * ((-1 : ℂ) ^ (ℓ + 1) * v₁ t) =
      (if n + 1 = (N : ℤ) + 2 then (h : ℂ) * v₁ t else 0) / ↑h ^ 2 := by
    have hv := hbd_sum (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (v₁ t)
    push_cast at hv
    have hsub : -∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ 0 * c ℓ n * ((-1 : ℂ) ^ (ℓ + 1) * v₁ t) =
        ∑ ℓ ∈ Finset.Icc 1 (N + 1), B * c ℓ ((N : ℤ) + 1) * c ℓ n * v₁ t := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← hcN1 ℓ, pow_succ]; ring
    rw [sub_eq_add_neg, hsub, hv]
    by_cases hnN : n = (N : ℤ) + 1
    · rw [hnN, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring]; simp; field_simp [hh_ne]
    · simp [hnN, show n + 1 ≠ (N : ℤ) + 2 by omega]
  rw [hsol_decomp (n + 1), hsol_decomp (n - 1)]
  simp only [show n + 1 ≠ -1 by omega, show n - 1 ≠ (N : ℤ) + 2 by omega, ↓reduceIte, zero_add,
    add_zero]
  rw [show (if n - 1 = -1 then -((h : ℂ) * u₁ t) else 0) =
    -(if n - 1 = -1 then (h : ℂ) * u₁ t else 0) by split_ifs <;> ring]
  linear_combination hbulk - hbd_u + hbd_v

/-- ODE uniqueness on `0 ≤ n ≤ N + 1` over `[0, T]` via `eq_zero_of_hasDerivAt_linear_ode`
on `Fin (N + 2)`. -/
theorem eq_heatNeumannSeries_of_isHeatNeumannSol {h : ℝ} (hh : 0 < h) (N : ℕ) (φ : ℤ → ℂ)
    {u₁ v₁ : ℝ → ℂ} (hu₁ : Continuous u₁) (hv₁ : Continuous v₁) (T : ℝ) {q : ℤ → ℝ → ℂ}
    (hq : IsHeatNeumannSol h N φ u₁ v₁ T q) :
    ∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T,
      q n t = heatNeumannSeries h N φ u₁ v₁ n t := by
  let q_ser := heatNeumannSeriesSol h N φ u₁ v₁
  have hser := isHeatNeumannSol_heatNeumannSeriesSol hh N φ hu₁ hv₁ T
  rw [isHeatNeumannSol_iff] at hq hser
  have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  let e (m : ℤ) (t : ℝ) := q m t - q_ser m t
  let A (i j : Fin (N + 2)) : ℂ :=
    ((if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) +
      (if (i : ℕ) = N + 1 ∧ j = i then (1 : ℂ) else 0) - 2 * (if j = i then (1 : ℂ) else 0) +
      (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) else 0) +
      (if (i : ℕ) = 0 ∧ j = i then (1 : ℂ) else 0)) / (h : ℂ) ^ 2
  have he_m1 (t : ℝ) (ht : t ∈ Icc 0 T) : e (-1) t = e 0 t := by
    have h1 := (div_eq_iff hh_ne).mp (hq.2.2.1 t ht)
    have h2 := (div_eq_iff hh_ne).mp (hser.2.2.1 t ht)
    dsimp only [e]; linear_combination h2 - h1
  have he_N2 (t : ℝ) (ht : t ∈ Icc 0 T) : e ((N : ℤ) + 2) t = e ((N : ℤ) + 1) t := by
    have h1 := (div_eq_iff hh_ne).mp (hq.2.2.2 t ht)
    have h2 := (div_eq_iff hh_ne).mp (hser.2.2.2 t ht)
    dsimp only [e]; linear_combination h1 - h2
  have hderiv (i : Fin (N + 2)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun τ ↦ e (i : ℤ) τ) (∑ j : Fin (N + 2), A i j * e (j : ℤ) t) t := by
    have hi_mem : (i : ℤ) ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ((hq.1 (i : ℤ) hi_mem t ht).sub (hser.1 (i : ℤ) hi_mem t ht)).congr_deriv ?_
    have hsucc : ∑ j : Fin (N + 2), ((if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) +
        (if (i : ℕ) = N + 1 ∧ j = i then (1 : ℂ) else 0)) * e (j : ℤ) t = e ((i : ℤ) + 1) t := by
      by_cases hiN : (i : ℕ) = N + 1
      · have hij (j : Fin (N + 2)) : (j : ℤ) ≠ (i : ℤ) + 1 := by
          have hjlt := j.isLt; omega
        simp only [hij, ↓reduceIte, zero_add]
        simp only [hiN, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        push_cast; rw [show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring, he_N2 t ht]
      · have hilt := i.isLt
        let j₀ : Fin (N + 2) := ⟨(i : ℕ) + 1, by omega⟩
        have hij (j : Fin (N + 2)) : ((j : ℤ) = (i : ℤ) + 1) ↔ j = j₀ := by
          rw [Fin.ext_iff]; dsimp only [j₀]; omega
        simp only [hij]
        simp only [hiN, false_and, ↓reduceIte, add_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        congr 1
    have hpred : ∑ j : Fin (N + 2), ((if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) else 0) +
        (if (i : ℕ) = 0 ∧ j = i then (1 : ℂ) else 0)) * e (j : ℤ) t = e ((i : ℤ) - 1) t := by
      by_cases hi0 : (i : ℕ) = 0
      · have hij (j : Fin (N + 2)) : (j : ℤ) ≠ (i : ℤ) - 1 := by omega
        simp only [hij, ↓reduceIte, zero_add]
        simp only [hi0, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        push_cast; exact (he_m1 t ht).symm
      · have hilt := i.isLt
        let j₀ : Fin (N + 2) := ⟨(i : ℕ) - 1, by omega⟩
        have hij (j : Fin (N + 2)) : ((j : ℤ) = (i : ℤ) - 1) ↔ j = j₀ := by
          rw [Fin.ext_iff]; dsimp only [j₀]; omega
        simp only [hij]
        simp only [hi0, false_and, ↓reduceIte, add_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        congr 1; dsimp only [j₀]; omega
    have hself : ∑ j : Fin (N + 2), (if j = i then (1 : ℂ) else 0) * e (j : ℤ) t =
        e (i : ℤ) t := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show ∑ j : Fin (N + 2), A i j * e (j : ℤ) t =
        (∑ j : Fin (N + 2), ((if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) +
          (if (i : ℕ) = N + 1 ∧ j = i then (1 : ℂ) else 0)) * e (j : ℤ) t -
          2 * ∑ j : Fin (N + 2), (if j = i then (1 : ℂ) else 0) * e (j : ℤ) t +
          ∑ j : Fin (N + 2), ((if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) else 0) +
            (if (i : ℕ) = 0 ∧ j = i then (1 : ℂ) else 0)) * e (j : ℤ) t) / (h : ℂ) ^ 2 by
      simp only [A, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [hsucc, hself, hpred]; dsimp only [e]; ring
  have he0 := eq_zero_of_hasDerivAt_linear_ode (e := fun i : Fin (N + 2) ↦ fun t ↦ e (i : ℤ) t)
    (fun i ↦ sub_eq_zero.mpr (by
      have hi_mem : (i : ℤ) ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [q_ser]; rw [hq.2.1 _ hi_mem, hser.2.1 _ hi_mem])) hderiv
  intro n hn t ht; simp only [Finset.mem_Icc] at hn
  let i : Fin (N + 2) := ⟨n.toNat, by omega⟩
  have hi_eq : (i : ℤ) = n := by dsimp only [i]; exact Int.toNat_of_nonneg hn.1
  have hni := sub_eq_zero.mp (he0 t ht i)
  rw [hi_eq] at hni; rwa [(by simp [q_ser, heatNeumannSeriesSol_apply, show n ≠ -1 by omega,
    show n ≠ (N : ℤ) + 2 by omega] : q_ser n t = heatNeumannSeries h N φ u₁ v₁ n t)] at hni

end SeriesAndUniqueness

end

end Papers.arxiv_2112_01631

end
