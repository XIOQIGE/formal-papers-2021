module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetry Preservation, Spectral ODE / Duhamel Reduction, and Odd-Solution Uniqueness

This module formalizes Section 3 (`\eqref{e31}`–`\eqref{e317}`) of Zhang, Xu, and Li for the
periodic nonlocal transport equation

`u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)` (`κ ≥ 0`, `0 < α ≤ 1`).

Starting from real-valued odd `H³` initial data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)`, we establish the
odd-reflection equivariance of `nonlocalTransportRHS`, derive the complex Fourier mode ODE system
(`\eqref{e39}`) for any local-in-time `H³` solution, reduce odd real-valued solutions (`u_{-n}(t) =
-u_n(t)`, `u_0(t) = 0`, `\eqref{e313}`) to the sine-series expansion (`\eqref{e314}`), the real
odd-amplitude ODE system (`\eqref{e316}`), and the Duhamel integral representation (`\eqref{e317}`),
and prove uniqueness of odd real-valued `H³` solutions via triangular induction on `\eqref{e317}`.

## Main declarations

* `Papers.arxiv_2108_11741.nonlocalTransportRHS_neg_reflect`: odd-reflection equivariance
  `RHS (-reflect u) = -reflect (RHS u)` underlying `\eqref{e313}`.
* `Papers.arxiv_2108_11741.u_coeff_zero_of_isOddProfile`,
  `Papers.arxiv_2108_11741.u_coeff_neg_natCast_of_isOddProfile`: odd mode symmetry
  `u_0(t) = 0` and `u_{-n}(t) = -u_n(t)` (`\eqref{e313}`).
* `Papers.arxiv_2108_11741.toContinuousMap_eq_tsum_sin_of_isOddProfile`: sine-series
  expansion `u(t, x) = ∑_{n=1}^∞ 2 i u_n(t) sin(n x)` (`\eqref{e314}`).
* `Papers.arxiv_2108_11741.complex_mode_ode_system`: complex Fourier mode ODEs (`\eqref{e39}`).
* `Papers.arxiv_2108_11741.modeAmp_hasDerivWithinAt`: real odd-amplitude ODE (`\eqref{e316}`).
* `Papers.arxiv_2108_11741.modeAmp_duhamel`: Duhamel integral formula (`\eqref{e317}`).
* `Papers.arxiv_2108_11741.odd_local_h3_solution_unique`: uniqueness of real-valued odd `H³`
  solutions via triangular induction on `\eqref{e317}`.

## Source correspondence

* `main.tex`:
  - `\eqref{e39}` (lines 248–254): `Papers.arxiv_2108_11741.complex_mode_ode_system`.
  - `\eqref{e313}` (lines 281–283): `Papers.arxiv_2108_11741.nonlocalTransportRHS_neg_reflect`,
    `Papers.arxiv_2108_11741.u_coeff_zero_of_isOddProfile`,
    `Papers.arxiv_2108_11741.u_coeff_neg_natCast_of_isOddProfile`.
  - `\eqref{e314}` (lines 285–287):
    `Papers.arxiv_2108_11741.toContinuousMap_eq_tsum_sin_of_isOddProfile`.
  - `\eqref{e316}` (lines 297–302): `Papers.arxiv_2108_11741.modeAmp_hasDerivWithinAt`.
  - `\eqref{e317}` (lines 304–306): `Papers.arxiv_2108_11741.modeAmp_duhamel`,
    `Papers.arxiv_2108_11741.odd_local_h3_solution_unique`.

## Formalization Notes

* Section 3 (line 280) invokes Theorem 2.1 for general `H³` uniqueness to deduce
  `u_{-n}(t) = -u_n(t)`. Because `\eqref{e13}` is Hadamard ill-posed on general `H³` data (see
  `README.md#formalization-notes`), we parameterize odd solutions directly by
  `∀ t ∈ Set.Ico 0 T, IsOddProfile (u t)` and prove uniqueness within the odd class via triangular
  induction on `\eqref{e317}` (`odd_local_h3_solution_unique`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

/-- Odd-reflection equivariance of `nonlocalTransportRHS`:
`RHS (-reflect u) = -reflect (RHS u)` (line 279 of `main.tex`). -/
theorem nonlocalTransportRHS_neg_reflect (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    nonlocalTransportRHS κ α hα hα1 (-reflect u) =
      -reflect (nonlocalTransportRHS κ α hα hα1 u) := by
  have h1 : derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (hilbertTransform (-reflect u)) =
      -reflect (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (hilbertTransform u)) := by
    rw [map_neg, ← reflect_hilbertTransform, reflect_derivative, neg_neg]
  have h2 : derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (-reflect u) =
      reflect (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) := by
    rw [map_neg, ← reflect_derivative]
  have h3 : fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) (-reflect u) =
      -reflect (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u) := by
    rw [map_neg, reflect_fracLaplacian]
  rw [nonlocalTransportRHS_def, nonlocalTransportRHS_def, h1, h2, h3, neg_mul, ← reflect_mul 2,
    smul_neg, sub_neg_eq_add, map_sub, neg_sub, map_smul]
  abel

/-- For an odd `H³` profile `u(t)`, the zero mode vanishes identically. -/
theorem u_coeff_zero_of_isOddProfile {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu_odd : ∀ t ∈ Set.Ico 0 T, IsOddProfile (u t)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    (u t).coeff 0 = 0 :=
  (hu_odd t ht).coeff_zero

/-- Odd coefficient symmetry `u_{-n}(t) = -u_n(t)` (`\eqref{e313}`). -/
theorem u_coeff_neg_natCast_of_isOddProfile {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu_odd : ∀ t ∈ Set.Ico 0 T, IsOddProfile (u t)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) (n : ℕ) :
    (u t).coeff (-(n : ℤ)) = -(u t).coeff n :=
  (isOddProfile_iff (u t)).1 (hu_odd t ht) n

/-- Sine-series expansion `u(t, x) = ∑_{n=1}^∞ 2 i u_n(t) sin(n x)` (`\eqref{e314}`). -/
theorem toContinuousMap_eq_tsum_sin_of_isOddProfile {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu_odd : ∀ t ∈ Set.Ico 0 T, IsOddProfile (u t)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) (u t) (x : AddCircle (2 * π)) =
      ∑' n : ℕ, 2 * Complex.I * (u t).coeff n * ((Real.sin ((n : ℕ) * x) : ℝ) : ℂ) := by
  rw [toContinuousMap_two_pi_eq_tsum_sin_of_isOddProfile (by norm_num : (1 / 2 : ℝ) < 3)
    (hu_odd t ht) x]
  refine tsum_congr fun n ↦ ?_
  norm_cast

/-- Differentiability of individual Fourier modes of a local-in-time `H³` solution. -/
private lemma hasDerivWithinAt_coeff_of_isLocalH3Solution {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) {t : ℝ} (ht : t ∈ Set.Ico 0 T) (k : ℤ) :
    HasDerivWithinAt (fun s ↦ (u s).coeff k)
      ((nonlocalTransportRHS κ α hα hα1 (u t)).coeff k) (Set.Ico 0 T) t := by
  let f : CircleSobolev 2 ℂ →L[ℝ] ℂ :=
    (coeffCLM k : CircleSobolev 2 ℂ →L[ℂ] ℂ).restrictScalars ℝ
  convert f.hasFDerivAt.comp_hasDerivWithinAt t (hu.2.2.2 t ht) using 1
  · ext s
    simp [f, coeffCLM_apply]
  · simp [f, coeffCLM_apply]

/-- Complex Fourier mode ODE system (`\eqref{e39}`) satisfied by every local-in-time `H³` solution
on `[0, T)`. -/
theorem complex_mode_ode_system {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) {t : ℝ} (ht : t ∈ Set.Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (fun s ↦ (u s).coeff n)
      (Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * (u t).coeff l * ((n - l : ℕ) : ℂ) * (u t).coeff (n - l : ℕ) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u t).coeff n) (Set.Ico 0 T) t ∧
    HasDerivWithinAt (fun s ↦ (u s).coeff 0) 0 (Set.Ico 0 T) t ∧
    HasDerivWithinAt (fun s ↦ (u s).coeff (-(n : ℤ)))
      (-Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * (u t).coeff (-(l : ℤ)) * ((n - l : ℕ) : ℂ) *
            (u t).coeff (-((n - l : ℕ) : ℤ)) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u t).coeff (-(n : ℤ))) (Set.Ico 0 T) t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [coeff_nonlocalTransportRHS_natCast] using
      hasDerivWithinAt_coeff_of_isLocalH3Solution hu ht n
  · simpa using hasDerivWithinAt_coeff_of_isLocalH3Solution hu ht 0
  · simpa [coeff_nonlocalTransportRHS_neg_natCast] using
      hasDerivWithinAt_coeff_of_isLocalH3Solution hu ht (-(n : ℤ))

/-- If `f : ℝ → ℂ` satisfies `f'(s) = -lam * f(s)` on `[0, t]` (`t ≥ 0`) and `f(0) = 0`, then
`f(t) = 0`. -/
private lemma linear_ode_zero_of_init_zero {t : ℝ} (ht : 0 ≤ t) (lam : ℂ) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (-lam * f s) (Set.Icc 0 t) s)
    (hf0 : f 0 = 0) : f t = 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ)) * f s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      hf_cont
  have hg_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt g 0 (Set.Icc 0 t) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Complex.exp (lam * (r : ℂ)))
        (Complex.exp (lam * (s : ℂ)) * lam) (Set.Icc 0 t) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ lam * (r : ℂ)) lam s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
      simpa [mul_comm] using hlin.cexp.hasDerivWithinAt
    convert hexp.mul (hf_deriv s hs) using 1
    ring
  have hftc : ∫ s in (0 : ℝ)..t, (0 : ℂ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont
      (fun s hs ↦ ((hg_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds (a := (0 : ℝ)) (b := t) hs.1 hs.2)).hasDerivWithinAt)
      (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hftc
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgt : g t = 0 := by linear_combination -hftc + hg0
  dsimp [g] at hgt
  exact (mul_eq_zero.1 hgt).resolve_left (Complex.exp_ne_zero _)

/-- Propagation of odd mode symmetry (`\eqref{e313}`, `main.tex:278–283`): any local-in-time `H³`
solution starting from `IsOddSineData A φ` satisfies `IsOddProfile (u t)` for all `t ∈ [0, T)`. -/
theorem isOddProfile_of_isLocalH3Solution {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ) :
    ∀ t ∈ Set.Ico 0 T, IsOddProfile (u t) := by
  have hcont_coeff : ∀ k : ℤ, ContinuousOn (fun s ↦ (u s).coeff k) (Set.Ico 0 T) := by
    intro k
    have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff k := by
      convert (coeffCLM k : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
      ext a
      simp [coeffCLM_apply]
    exact hc.comp_continuousOn hu.2.2.1
  have hzero : ∀ t ∈ Set.Ico 0 T, (u t).coeff 0 = 0 := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    refine linear_ode_zero_of_init_zero ht.1 0 ((hcont_coeff 0).mono hsub) (fun s hs ↦ ?_) ?_
    · simpa using ((complex_mode_ode_system hu (hsub hs) 0).2.1).mono hsub
    · rw [hu.2.1, hφ.coeff_zero]
  have hodd_nat : ∀ n : ℕ, ∀ t ∈ Set.Ico 0 T, (u t).coeff (-(n : ℤ)) + (u t).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hzero t ht]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        let lam : ℂ := (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ)
        refine linear_ode_zero_of_init_zero ht.1 lam
          (((hcont_coeff (-(n : ℤ))).add (hcont_coeff n)).mono hsub) (fun s hs ↦ ?_) ?_
        · have hsT : s ∈ Set.Ico 0 T := hsub hs
          have hd_neg := ((complex_mode_ode_system hu hsT n).2.2).mono hsub
          have hd_pos := ((complex_mode_ode_system hu hsT n).1).mono hsub
          have hsum_eq : ∑ l ∈ Finset.Ico 1 n,
              (l : ℂ) * (u s).coeff (-(l : ℤ)) * ((n - l : ℕ) : ℂ) *
                (u s).coeff (-((n - l : ℕ) : ℤ)) =
              ∑ l ∈ Finset.Ico 1 n,
                (l : ℂ) * (u s).coeff l * ((n - l : ℕ) : ℂ) * (u s).coeff (n - l : ℕ) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
            have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
            have hm_lt : n - l < n := by omega
            have h1 : (u s).coeff (-(l : ℤ)) = -(u s).coeff l :=
              eq_neg_of_add_eq_zero_left (ih l hl_lt s hsT)
            have h2 : (u s).coeff (-((n - l : ℕ) : ℤ)) = -(u s).coeff (n - l : ℕ) :=
              eq_neg_of_add_eq_zero_left (ih (n - l) hm_lt s hsT)
            rw [h1, h2]
            ring
          convert hd_neg.add hd_pos using 1
          rw [hsum_eq]
          dsimp [lam]
          ring
        · dsimp only [Pi.add_apply]
          rw [hu.2.1, IsOddSineData.coeff_neg_natCast hφ hn,
            ((isOddSineData_iff A φ).1 hφ).2.2 n hn]
          ring
  intro t ht
  rw [isOddProfile_iff]
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact eq_neg_of_add_eq_zero_left (hodd_nat n t ht)
  · rw [neg_neg]
    exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact hodd_nat n t ht)

/-- Propagation of real-valuedness (`\eqref{e315}`, `main.tex:288–291`): any local-in-time `H³`
solution starting from `IsOddSineData A φ` satisfies `IsRealProfile (u t)` for all `t ∈ [0, T)`. -/
theorem isRealProfile_of_isLocalH3Solution {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ) :
    ∀ t ∈ Set.Ico 0 T, IsRealProfile (u t) := by
  have hcont_coeff : ∀ k : ℤ, ContinuousOn (fun s ↦ (u s).coeff k) (Set.Ico 0 T) := by
    intro k
    have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff k := by
      convert (coeffCLM k : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
      ext a
      simp [coeffCLM_apply]
    exact hc.comp_continuousOn hu.2.2.1
  have hzero : ∀ t ∈ Set.Ico 0 T, (u t).coeff 0 = 0 :=
    fun t ht ↦ (isOddProfile_of_isLocalH3Solution hu hφ t ht).coeff_zero
  have hreal_nat : ∀ n : ℕ, ∀ t ∈ Set.Ico 0 T,
      (u t).coeff (-(n : ℤ)) - starRingEnd ℂ ((u t).coeff n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hzero t ht]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        let lam : ℂ := (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ)
        have hconj_cont : ContinuousOn (fun s ↦ starRingEnd ℂ ((u s).coeff n)) (Set.Icc 0 t) :=
          Complex.continuous_conj.comp_continuousOn ((hcont_coeff n).mono hsub)
        refine linear_ode_zero_of_init_zero ht.1 lam
          (((hcont_coeff (-(n : ℤ))).mono hsub).sub hconj_cont) (fun s hs ↦ ?_) ?_
        · have hsT : s ∈ Set.Ico 0 T := hsub hs
          have hd_neg := ((complex_mode_ode_system hu hsT n).2.2).mono hsub
          have hd_pos := ((complex_mode_ode_system hu hsT n).1).mono hsub
          have hd_conj : HasDerivWithinAt (fun r ↦ starRingEnd ℂ ((u r).coeff n))
              (starRingEnd ℂ
                (Complex.I * ∑ l ∈ Finset.Ico 1 n,
                    (l : ℂ) * (u s).coeff l * ((n - l : ℕ) : ℂ) * (u s).coeff (n - l : ℕ) -
                  (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u s).coeff n)) (Set.Icc 0 t) s :=
            Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt s hd_pos
          have hsum_eq : ∑ l ∈ Finset.Ico 1 n,
              (l : ℂ) * (u s).coeff (-(l : ℤ)) * ((n - l : ℕ) : ℂ) *
                (u s).coeff (-((n - l : ℕ) : ℤ)) =
              ∑ l ∈ Finset.Ico 1 n,
                (l : ℂ) * starRingEnd ℂ ((u s).coeff l) * ((n - l : ℕ) : ℂ) *
                  starRingEnd ℂ ((u s).coeff (n - l : ℕ)) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
            have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
            have hm_lt : n - l < n := by omega
            have h1 : (u s).coeff (-(l : ℤ)) = starRingEnd ℂ ((u s).coeff l) :=
              sub_eq_zero.1 (ih l hl_lt s hsT)
            have h2 : (u s).coeff (-((n - l : ℕ) : ℤ)) =
                starRingEnd ℂ ((u s).coeff (n - l : ℕ)) :=
              sub_eq_zero.1 (ih (n - l) hm_lt s hsT)
            rw [h1, h2]
          convert hd_neg.sub hd_conj using 1
          rw [hsum_eq]
          simp only [map_sub, map_mul, map_sum, map_natCast, Complex.conj_I, Complex.conj_ofReal]
          dsimp [lam]
          ring
        · dsimp only [Pi.sub_apply]
          rw [hu.2.1, IsOddSineData.coeff_neg_natCast hφ hn,
            ((isOddSineData_iff A φ).1 hφ).2.2 n hn]
          simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
          ring
  intro t ht
  rw [isRealProfile_iff]
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact sub_eq_zero.1 (hreal_nat n t ht)
  · rw [neg_neg, sub_eq_zero.1 (hreal_nat n t ht), starRingEnd_self_apply]

/-- Real odd-amplitude ODE (`\eqref{e316}`): for `w_n(t) = Re(i u_n(t))` (`n ≥ 1`),
`d/dt w_n(t) = ∑_{l=1}^{n-1} l w_l(t) (n - l) w_{n - l}(t) - κ n^α w_n(t)` on `[0, T)`. -/
theorem modeAmp_hasDerivWithinAt {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hu_real : ∀ t ∈ Set.Ico 0 T, IsRealProfile (u t))
    (hu_odd : ∀ t ∈ Set.Ico 0 T, IsOddProfile (u t))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (modeAmp u n)
      (∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * modeAmp u l t * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) t -
        κ * ((n : ℝ) ^ α) * modeAmp u n t) (Set.Ico 0 T) t := by
  have hcoeff_eq : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ico 0 T →
      (u s).coeff m = -Complex.I * ((modeAmp u m s : ℝ) : ℂ) := by
    intro m s hs
    have hre : Complex.I * (u s).coeff m = ((modeAmp u m s : ℝ) : ℂ) :=
      I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hu_real s hs) (hu_odd s hs) m
    calc (u s).coeff m = -(Complex.I * Complex.I) * (u s).coeff m := by simp
      _ = -Complex.I * (Complex.I * (u s).coeff m) := by ring
      _ = -Complex.I * ((modeAmp u m s : ℝ) : ℂ) := by rw [hre]
  have hd_u := (complex_mode_ode_system hu ht n).1
  have hd_iu : HasDerivWithinAt (fun s ↦ Complex.I * (u s).coeff n)
      (Complex.I * (Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * (u t).coeff l * ((n - l : ℕ) : ℂ) * (u t).coeff (n - l : ℕ) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u t).coeff n)) (Set.Ico 0 T) t :=
    hd_u.const_mul Complex.I
  have hd_w : HasDerivWithinAt (modeAmp u n)
      (Complex.I * (Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * (u t).coeff l * ((n - l : ℕ) : ℂ) * (u t).coeff (n - l : ℕ) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u t).coeff n)).re (Set.Ico 0 T) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd_iu
  convert hd_w using 1
  have hquad : Complex.I * (Complex.I * ∑ l ∈ Finset.Ico 1 n,
      (l : ℂ) * (u t).coeff l * ((n - l : ℕ) : ℂ) * (u t).coeff (n - l : ℕ)) =
      (((∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * modeAmp u l t * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) t : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hcoeff_eq l t ht, hcoeff_eq (n - l) t ht]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    calc Complex.I * (Complex.I * ((l : ℂ) * (-Complex.I * ↑(modeAmp u l t)) *
          ((n - l : ℕ) : ℂ) * (-Complex.I * ↑(modeAmp u (n - l) t))))
        = (Complex.I * Complex.I) * (Complex.I * Complex.I) *
            ((l : ℂ) * ↑(modeAmp u l t) * ((n - l : ℕ) : ℂ) * ↑(modeAmp u (n - l) t)) := by ring
      _ = (l : ℂ) * ↑(modeAmp u l t) * ((n - l : ℕ) : ℂ) * ↑(modeAmp u (n - l) t) := by simp
  have hdiss : Complex.I * ((κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (u t).coeff n) =
      ((κ * ((n : ℝ) ^ α) * modeAmp u n t : ℝ) : ℂ) := by
    rw [hcoeff_eq n t ht, Complex.ofReal_mul, Complex.ofReal_mul]
    calc Complex.I * ((κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * (-Complex.I * ↑(modeAmp u n t)))
        = (-(Complex.I * Complex.I)) * ((κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * ↑(modeAmp u n t)) := by
          ring
      _ = (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * ↑(modeAmp u n t) := by simp
  rw [mul_sub, hquad, hdiss, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- Duhamel integral representation (`\eqref{e317}`): for every `n ≥ 1` and `t ∈ [0, T)`,
`w_n(t) = (A_n / 2) e^{-n^α κ t} +`
`e^{-n^α κ t} ∫_0^t e^{n^α κ s} ∑_{l=1}^{n-1} l w_l(s) (n - l) w_{n - l}(s) ds`. -/
theorem modeAmp_duhamel {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    modeAmp u n t =
      (A n / 2) * Real.exp (-((n : ℝ) ^ α) * κ * t) +
        Real.exp (-((n : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (((n : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico 1 n,
                (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  let lam : ℝ := ((n : ℝ) ^ α) * κ
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * modeAmp u n s
  let rhs : ℝ → ℝ := fun s ↦ Real.exp (lam * s) *
    ∑ l ∈ Finset.Ico 1 n,
      (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hg_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt g (rhs s) (Set.Icc 0 t) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (lam * r))
        (Real.exp (lam * s) * lam) (Set.Icc 0 t) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ lam * r) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    have hw := (modeAmp_hasDerivWithinAt hu hu_real hu_odd n (hsub hs)).mono hsub
    convert hexp.mul hw using 1
    dsimp [rhs, lam]
    ring
  have hw_cont : ∀ m : ℕ, ContinuousOn (modeAmp u m) (Set.Icc 0 t) := by
    intro m
    have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ (Complex.I * a.coeff m).re := by
      have hcoeff : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff m := by
        convert (coeffCLM (m : ℤ) : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
        ext a
        simp [coeffCLM_apply]
      exact Complex.continuous_re.comp (continuous_const.mul hcoeff)
    exact hc.comp_continuousOn (hu.2.2.1.mono hsub)
  have hsum_cont : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ l ∈ S, ContinuousOn (f l) (Set.Icc 0 t)) →
      ContinuousOn (fun s ↦ ∑ l ∈ S, f l s) (Set.Icc 0 t) := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a S ha ihS =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
  have hrhs_cont : ContinuousOn rhs (Set.Icc 0 t) := by
    refine ContinuousOn.mul (by fun_prop) (hsum_cont _ _ fun l _ ↦ ?_)
    exact ((continuousOn_const.mul (hw_cont l)).mul continuousOn_const).mul (hw_cont (n - l))
  have hrhs_cont_uIcc : ContinuousOn rhs (Set.uIcc 0 t) := by
    rwa [Set.uIcc_of_le ht.1]
  have hrhs_int : IntervalIntegrable rhs volume 0 t :=
    hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (lam * s)).continuousOn.mul (hw_cont n)
  have hftc : ∫ s in (0 : ℝ)..t, rhs s = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hg_cont
      (fun s hs ↦ ((hg_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds (a := (0 : ℝ)) (b := t) hs.1 hs.2)).hasDerivWithinAt) hrhs_int
  have hg0 : g 0 = A n / 2 := by
    simp [g, modeAmp_zero_of_isOddSineData hu hφ hn]
  have hgt : modeAmp u n t = Real.exp (-lam * t) * g t := by
    dsimp [g]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -lam * t + lam * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hgt, show g t = g 0 + ∫ s in (0 : ℝ)..t, rhs s by linarith [hftc], hg0, mul_add]
  dsimp [rhs, lam]
  have hexp_eq : Real.exp (-((n : ℝ) ^ α * κ) * t) = Real.exp (-((n : ℝ) ^ α) * κ * t) := by
    congr 1
    ring
  rw [hexp_eq, mul_comm (Real.exp (-((n : ℝ) ^ α) * κ * t)) (A n / 2)]

/-- Uniqueness of local-in-time `H³` solutions starting from odd sine-series data:
if `u` and `v` are local-in-time `H³` solutions on `[0, T₁)` and `[0, T₂)` starting from the
same `IsOddSineData A φ`, then `u t = v t` for every `t ∈ [0, min T₁ T₂)`. -/
theorem odd_local_h3_solution_unique {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T₁ T₂ : ℝ} {u v : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T₁ u) (hv : IsLocalH3Solution κ α hα hα1 φ T₂ v)
    (hφ : IsOddSineData A φ) :
    ∀ t ∈ Set.Ico 0 (min T₁ T₂), u t = v t := by
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hv_real := isRealProfile_of_isLocalH3Solution hv hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  have hv_odd := isOddProfile_of_isLocalH3Solution hv hφ
  have hamp : ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ Set.Ico 0 (min T₁ T₂), modeAmp u n t = modeAmp v n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn t ht
      have ht₁ : t ∈ Set.Ico 0 T₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have ht₂ : t ∈ Set.Ico 0 T₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      rw [modeAmp_duhamel hu hφ hn ht₁, modeAmp_duhamel hv hφ hn ht₂]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs_min : s ∈ Set.Ico 0 (min T₁ T₂) := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_lt : n - l < n := by omega
      have hm_ge : 1 ≤ n - l := by omega
      rw [ih l hl_lt hl_ge s hs_min, ih (n - l) hm_lt hm_ge s hs_min]
  intro t ht
  have ht₁ : t ∈ Set.Ico 0 T₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht₂ : t ∈ Set.Ico 0 T₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  ext k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [(hu_odd t ht₁).coeff_zero, (hv_odd t ht₂).coeff_zero]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hre_u := I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hu_real t ht₁)
        (hu_odd t ht₁) n
      have hre_v := I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hv_real t ht₂)
        (hv_odd t ht₂) n
      have hm := hamp n hn t ht
      calc (u t).coeff n = -(Complex.I * Complex.I) * (u t).coeff n := by simp
        _ = -Complex.I * (Complex.I * (u t).coeff n) := by ring
        _ = -Complex.I * ((modeAmp u n t : ℝ) : ℂ) := by rw [hre_u]; rfl
        _ = -Complex.I * ((modeAmp v n t : ℝ) : ℂ) := by rw [hm]
        _ = -Complex.I * (Complex.I * (v t).coeff n) := by rw [hre_v]; rfl
        _ = -(Complex.I * Complex.I) * (v t).coeff n := by ring
        _ = (v t).coeff n := by simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [(hu_odd t ht₁).coeff_zero, (hv_odd t ht₂).coeff_zero]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rw [(isOddProfile_iff (u t)).1 (hu_odd t ht₁) n,
        (isOddProfile_iff (v t)).1 (hv_odd t ht₂) n]
      congr 1
      have hre_u := I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hu_real t ht₁)
        (hu_odd t ht₁) n
      have hre_v := I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hv_real t ht₂)
        (hv_odd t ht₂) n
      have hm := hamp n hn t ht
      calc (u t).coeff n = -(Complex.I * Complex.I) * (u t).coeff n := by simp
        _ = -Complex.I * (Complex.I * (u t).coeff n) := by ring
        _ = -Complex.I * ((modeAmp u n t : ℝ) : ℂ) := by rw [hre_u]; rfl
        _ = -Complex.I * ((modeAmp v n t : ℝ) : ℂ) := by rw [hm]
        _ = -Complex.I * (Complex.I * (v t).coeff n) := by rw [hre_v]; rfl
        _ = -(Complex.I * Complex.I) * (v t).coeff n := by ring
        _ = (v t).coeff n := by simp

end Papers.arxiv_2108_11741
