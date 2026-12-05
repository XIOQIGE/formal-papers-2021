module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmina Djordjevic, Sanja Konjik, Darko
   Mitrović, Andrej Novak, "Global Controllability for Quasilinear Non-negative Definite System
   of ODEs and SDEs", arXiv:2106.07585 (v1), https://arxiv.org/abs/2106.07585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07585.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Deterministic Quasilinear Control Identities and Existence/Uniqueness Refutations

This module formalizes the sound Section 3 deterministic ODE rescaling and variation-of-constants
identities from Djordjevic, Konjik, Mitrović, and Novak, *Global Controllability for Quasilinear
Non-negative Definite System of ODEs and SDEs* (`arXiv:2106.07585v1`), together with explicit
refutations of uniqueness and existence for the deterministic controllability theorem under
standing assumptions `(i)`, `(ii)`, and all variants of `(iii)'`, as well as a joint non-vacuity
witness on a non-scalar system.

## Main declarations

* `isDetOdeSolution_rescale_iff`, `isDetLinearOdeSolution_rescale_iff`: exact equivalence of
  quasilinear and frozen-linear ODE solutions under linear time rescaling `τ = K * t` for
  `K > 0`.
* `commuting_ode_sol_formula`: variation-of-constants integral identity using the forward
  integrating factor `NormedSpace.exp (t • A)` for a constant drift matrix `A`.
* `thm_main_T_uniqueness_refuted`: refutes uniqueness under all deterministic conditions `(i)`,
  `(ii)`, `(iii)'` (original, literal, and sign-corrected Gramians).
* `thm_main_T_existence_refuted`: refutes controllability existence under conditions `(i)`, `(ii)`,
  `(iii)'`, and its literal integrand form via a `2 × 2` diagonal drift and `1`-control
  counterexample.
* `thm_main_T_correctedGramian_existence_refuted`: refutes controllability existence even under
  the sign-corrected linear Gramian condition `DetConditionIIIPrimeCorrected` via a `1 × 1` smooth
  barrier system.
* `thm_main_T_nonvacuity`: exhibits a non-degenerate `2 × 1` system with `A ≠ 0` simultaneously
  satisfying `DetConditionI`, `DetConditionII`, `DetConditionIIIPrime`,
  `DetConditionIIIPrimeLiteral`, and `DetConditionIIIPrimeCorrected`.

## Source correspondence

* `JOTA-Rev-Arxiv.tex`, Section 3:
  - Linear time rescaling `\eqref{tilS1}`--`\eqref{tilS2}`:
    `isDetOdeSolution_rescale_iff`, `isDetLinearOdeSolution_rescale_iff`
  - Constant-drift variation-of-constants identity (cf. `\eqref{solll}`):
    `commuting_ode_sol_formula`
  - Theorem 3.1:
    `thm_main_T_uniqueness_refuted`, `thm_main_T_existence_refuted`,
    `thm_main_T_correctedGramian_existence_refuted`, `thm_main_T_nonvacuity`

## Formalization Notes

Theorem 3.1 (`\label{main-T}`, `JOTA-Rev-Arxiv.tex:469-472`) is false in both uniqueness and
existence under conditions `(i)`, `(ii)`, and `(iii)'` (in original, literal, and sign-corrected
linear-Gramian forms). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07585

open MeasureTheory Filter Set Finset
open scoped Matrix Topology

section RescalingAndDuhamel

/-- Equivalence of quasilinear deterministic ODE solutions on `[0, T]` and `[0, K * T]` under
the linear time change `τ = K * t` for `K > 0`. -/
theorem isDetOdeSolution_rescale_iff {d n : ℕ} {T K : ℝ} (hK : 0 < K)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetOdeSolution d n T A B y u ↔
      IsDetOdeSolution d n (K * T)
        (fun τ z ↦ (1 / K) • A (τ / K) z)
        (fun τ z ↦ (1 / K) • B (τ / K) z)
        (fun τ ↦ y (τ / K)) (fun τ ↦ u (τ / K)) := by
  let σ : ℝ → ℝ := fun τ ↦ τ / K
  let ρ : ℝ → ℝ := fun t ↦ K * t
  have hσ_maps : MapsTo σ (Icc 0 (K * T)) (Icc 0 T) := by
    intro τ ⟨h0, h1⟩
    exact ⟨div_nonneg h0 hK.le, (div_le_iff₀ hK).mpr (by linarith)⟩
  have hρ_maps : MapsTo ρ (Icc 0 T) (Icc 0 (K * T)) := by
    intro t ⟨h0, h1⟩
    exact ⟨mul_nonneg hK.le h0, mul_le_mul_of_nonneg_left h1 hK.le⟩
  have hy_eq : (fun t ↦ y (ρ t / K)) = y := funext fun t ↦ by
    dsimp [ρ]
    rw [mul_div_cancel_left₀ _ hK.ne']
  have hu_eq : (fun t ↦ u (ρ t / K)) = u := funext fun t ↦ by
    dsimp [ρ]
    rw [mul_div_cancel_left₀ _ hK.ne']
  have hσ_cont : ContinuousOn σ (Icc 0 (K * T)) :=
    (continuous_id.div_const K).continuousOn
  have hρ_cont : ContinuousOn ρ (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn
  have hσ_cd : ContDiffOn ℝ 1 σ (Icc 0 (K * T)) :=
    (contDiff_id.div_const K).contDiffOn
  have hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 T) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hσ_deriv : ∀ τ, HasDerivWithinAt σ (1 / K) (Icc 0 (K * T)) τ := fun τ ↦ by
    simpa [σ, one_div] using ((hasDerivAt_id τ).div_const K).hasDerivWithinAt
  have hρ_deriv : ∀ t, HasDerivWithinAt ρ K (Icc 0 T) t := fun t ↦ by
    simpa [ρ] using ((hasDerivAt_id t).const_mul K).hasDerivWithinAt
  rw [isDetOdeSolution_iff, isDetOdeSolution_iff]
  constructor
  · rintro ⟨hu, hy, hderiv⟩
    refine ⟨hu.comp hσ_cont hσ_maps, hy.comp hσ_cd hσ_maps, fun τ hτ ↦ ?_⟩
    have hcomp := (hderiv (σ τ) (hσ_maps hτ)).scomp τ (hσ_deriv τ) hσ_maps
    refine hcomp.congr_deriv ?_
    ext i
    have hlhs :
        ((1 / K) • WithLp.toLp 2 (-A (σ τ) (y (σ τ)) *ᵥ (y (σ τ)).ofLp +
            B (σ τ) (y (σ τ)) *ᵥ (u (σ τ)).ofLp)).ofLp i =
          (1 / K) * (-(A (τ / K) (y (τ / K)) *ᵥ (y (τ / K)).ofLp) i +
            (B (τ / K) (y (τ / K)) *ᵥ (u (τ / K)).ofLp) i) := by
      simp [σ, Matrix.neg_mulVec]; ring
    have hrhs :
        (WithLp.toLp 2 (-((1 / K) • A (τ / K) (y (τ / K))) *ᵥ (y (τ / K)).ofLp +
            ((1 / K) • B (τ / K) (y (τ / K))) *ᵥ (u (τ / K)).ofLp)).ofLp i =
          -((1 / K) * (A (τ / K) (y (τ / K)) *ᵥ (y (τ / K)).ofLp) i) +
            (1 / K) * (B (τ / K) (y (τ / K)) *ᵥ (u (τ / K)).ofLp) i := by
      simp [Matrix.neg_mulVec, Matrix.smul_mulVec]
    rw [hlhs, hrhs]
    ring
  · rintro ⟨hu_res, hy_res, hderiv⟩
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · rw [← hu_eq]
      exact hu_res.comp hρ_cont hρ_maps
    · rw [← hy_eq]
      exact hy_res.comp hρ_cd hρ_maps
    · have hcomp := (hderiv (ρ t) (hρ_maps ht)).scomp t (hρ_deriv t) hρ_maps
      have h_comp_eq : (fun t ↦ y (σ (ρ t))) = y := hy_eq
      change HasDerivWithinAt (fun t ↦ y (σ (ρ t))) _ (Icc 0 T) t at hcomp
      rw [h_comp_eq] at hcomp
      refine hcomp.congr_deriv ?_
      ext i
      have hlhs :
          (K • WithLp.toLp 2 (-((1 / K) • A (ρ t / K) (y (ρ t / K))) *ᵥ (y (ρ t / K)).ofLp +
              ((1 / K) • B (ρ t / K) (y (ρ t / K))) *ᵥ (u (ρ t / K)).ofLp)).ofLp i =
            K * (-((1 / K) * (A t (y t) *ᵥ (y t).ofLp) i) +
              (1 / K) * (B t (y t) *ᵥ (u t).ofLp) i) := by
        simp [ρ, mul_div_cancel_left₀ _ hK.ne', Matrix.neg_mulVec, Matrix.smul_mulVec]; ring
      have hrhs :
          (WithLp.toLp 2 (-A t (y t) *ᵥ (y t).ofLp + B t (y t) *ᵥ (u t).ofLp)).ofLp i =
            -(A t (y t) *ᵥ (y t).ofLp) i + (B t (y t) *ᵥ (u t).ofLp) i := by
        simp [Matrix.neg_mulVec]
      rw [hlhs, hrhs, one_div, mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]

/-- Equivalence of frozen-linear deterministic ODE solutions under the linear time change
`τ = K * t` for `K > 0`. -/
theorem isDetLinearOdeSolution_rescale_iff {d n : ℕ} {T K : ℝ} (hK : 0 < K)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetLinearOdeSolution d n T A B v y u ↔
      IsDetLinearOdeSolution d n (K * T)
        (fun τ _ ↦ (1 / K) • A (τ / K) (v (τ / K)))
        (fun τ _ ↦ (1 / K) • B (τ / K) (v (τ / K)))
        (fun τ ↦ v (τ / K)) (fun τ ↦ y (τ / K)) (fun τ ↦ u (τ / K)) := by
  rw [isDetLinearOdeSolution_iff, isDetLinearOdeSolution_iff]
  exact isDetOdeSolution_rescale_iff hK (fun t _ ↦ A t (v t)) (fun t _ ↦ B t (v t)) y u

private lemma hasDerivAt_exp_smul_matrix_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) i j)
      ((NormedSpace.exp (s • A) * A) i j) s := by
  let expPi : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp
  have h_comm : A * expPi (s • A) = expPi (s • A) * A :=
    ((Commute.refl A).smul_right s).exp_right.eq
  have h_tsum_pi : ∀ (M : Matrix (Fin d) (Fin d) ℝ),
      (∀ a b, Summable fun k : ℕ ↦ ((Nat.factorial k : ℚ)⁻¹ • M ^ k) a b) →
      ∀ r c, expPi M r c = ∑' k : ℕ, ((Nat.factorial k : ℚ)⁻¹ • M ^ k) r c := by
    intro M hsum_q r c
    have h_pi_tsum : expPi M = ∑' k : ℕ, (Nat.factorial k : ℚ)⁻¹ • M ^ k :=
      congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (Fin d) (Fin d) ℝ)) M
    have h_summable_pi : Summable (fun k : ℕ ↦ (Nat.factorial k : ℚ)⁻¹ • M ^ k) :=
      Pi.summable.mpr fun a ↦ Pi.summable.mpr (hsum_q a)
    let evalAdd : Matrix (Fin d) (Fin d) ℝ →+ ℝ :=
      { toFun := fun N ↦ N r c, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have h_cont : Continuous (evalAdd : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
      (continuous_apply c).comp
        (continuous_apply r : Continuous fun N : Matrix (Fin d) (Fin d) ℝ ↦ N r)
    have hmap := h_summable_pi.hasSum.map evalAdd h_cont
    rw [← h_pi_tsum] at hmap
    exact hmap.tsum_eq.symm
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedRing (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedAlgebra
  have h_dyson : HasDerivAt (TauCeti.dysonSeriesLeft (fun _ ↦ A))
      (A * TauCeti.dysonSeriesLeft (fun _ ↦ A) s) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft continuous_const s
  let entryCLM (r c : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        refine continuous_iff_continuousAt.2 fun M ↦
          Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun {N} hMN ↦ ?_⟩
        rw [Real.dist_eq]
        calc
          |N r c - M r c| = ‖(N - M) r c‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖N - M‖ := Matrix.norm_apply_le_linfty_opNorm (N - M) r c
          _ = dist N M := (dist_eq_norm N M).symm
          _ < ε := hMN }
  have h_entry_apply : ∀ r c N, entryCLM r c N = N r c := fun _ _ _ ↦ rfl
  have h_dyson_entry : HasDerivAt (fun t : ℝ ↦ TauCeti.dysonSeriesLeft (fun _ ↦ A) t i j)
      ((A * TauCeti.dysonSeriesLeft (fun _ ↦ A) s) i j) s :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt s h_dyson
  have h_eq : ∀ (r c : Fin d) (t : ℝ),
      TauCeti.dysonSeriesLeft (fun _ ↦ A) t r c = expPi (t • A) r c := by
    intro r c t
    let M : Matrix (Fin d) (Fin d) ℝ := t • A
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
    rw [← TauCeti.dysonSeriesLeft_const A t] at hs
    have hsum_entry : ∀ a b,
        HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • M ^ k) a b)
          (TauCeti.dysonSeriesLeft (fun _ ↦ A) t a b) := by
      intro a b
      have hm := hs.map (entryCLM a b) (entryCLM a b).continuous
      simpa only [Function.comp_def, h_entry_apply] using hm
    have hsum_q : ∀ a b,
        Summable (fun k : ℕ ↦ ((Nat.factorial k : ℚ)⁻¹ • M ^ k) a b) := by
      intro a b
      have hs_sum : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • M ^ k) a b) :=
        (hsum_entry a b).summable
      simpa [Rat.smul_def] using hs_sum
    rw [h_tsum_pi M hsum_q r c]
    have h_tsum_eq :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • M ^ k) r c) =
          ∑' k : ℕ, ((Nat.factorial k : ℚ)⁻¹ • M ^ k) r c :=
      tsum_congr fun k ↦ by simp [Rat.smul_def]
    rw [← h_tsum_eq, (hsum_entry r c).tsum_eq]
  have h1 := h_dyson_entry.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (h_eq i j t).symm)
  refine h1.congr_deriv ?_
  calc
    (A * TauCeti.dysonSeriesLeft (fun _ ↦ A) s) i j
        = ∑ k : Fin d, A i k * TauCeti.dysonSeriesLeft (fun _ ↦ A) s k j := by
      simp [Matrix.mul_apply]
    _ = ∑ k : Fin d, A i k * expPi (s • A) k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_eq k j s]
    _ = (A * expPi (s • A)) i j := by simp [Matrix.mul_apply]
    _ = (expPi (s • A) * A) i j := by rw [h_comm]

/-- Variation-of-constants integral identity for solutions of the constant-drift ODE
`y'(t) = -A y(t) + B(t, y(t)) u(t)` using the forward integrating factor
`NormedSpace.exp (t • A)`. -/
theorem commuting_ode_sol_formula {d n : ℕ} {T : ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDetOdeSolution d n T (fun _ _ ↦ A) B y u)
    (hB : ContinuousOn (fun t ↦ B t (y t)) (Set.Icc 0 T))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    NormedSpace.exp (t • A) *ᵥ (y t).ofLp - (y 0).ofLp =
      fun i ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp (s • A) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) i := by
  obtain ⟨hu_cont, hy_cd, hy_deriv⟩ := (isDetOdeSolution_iff d n T (fun _ _ ↦ A) B y u).mp hsol
  have hy_cont : ContinuousOn y (Icc 0 T) := hy_cd.continuousOn
  have hexp_entry_cont : ∀ i j, Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) :=
    fun i j ↦ continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_exp_smul_matrix_apply A i j s).continuousAt
  ext i
  rw [Pi.sub_apply]
  let F : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • A) *ᵥ (y s).ofLp) i
  have hF_0 : F 0 = (y 0).ofLp i := by
    simp [F, zero_smul, NormedSpace.exp_zero]
  have hF_t : F t = (NormedSpace.exp (t • A) *ᵥ (y t).ofLp) i := rfl
  rw [← hF_t, ← hF_0]
  have hy_coord_cont : ∀ j, ContinuousOn (fun s ↦ (y s).ofLp j) (Icc 0 T) := fun j ↦
    (EuclideanSpace.proj j).continuous.comp_continuousOn hy_cont
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    have h_sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    simp only [F, Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum univ fun j _ ↦ ?_
    exact ((hexp_entry_cont i j).continuousOn.mono h_sub).mul ((hy_coord_cont j).mono h_sub)
  have hF_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt F ((NormedSpace.exp (s • A) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) i) s := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hy_at : HasDerivAt y
        (WithLp.toLp 2 (-A *ᵥ (y s).ofLp + B s (y s) *ᵥ (u s).ofLp)) s :=
      (hy_deriv s hs_Icc).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hy_coord : ∀ j, HasDerivAt (fun r ↦ (y r).ofLp j)
        ((-A *ᵥ (y s).ofLp + B s (y s) *ᵥ (u s).ofLp) j) s := fun j ↦ by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hy_at
      exact h.congr_deriv (by simp)
    have h_term : ∀ j, HasDerivAt
        (fun r ↦ NormedSpace.exp (r • A) i j * (y r).ofLp j)
        ((NormedSpace.exp (s • A) * A) i j * (y s).ofLp j +
          NormedSpace.exp (s • A) i j *
            (-A *ᵥ (y s).ofLp + B s (y s) *ᵥ (u s).ofLp) j) s := fun j ↦
      (hasDerivAt_exp_smul_matrix_apply A i j s).mul (hy_coord j)
    have hsum := HasDerivAt.fun_sum (u := univ) (fun j _ ↦ h_term j)
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib, mul_add, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, mul_neg, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := univ) (t := univ)
      (f := fun j k ↦ NormedSpace.exp (s • A) i j * (A j k * (y s).ofLp k))]
    simp_rw [mul_assoc]
    abel
  have hint : IntervalIntegrable
      (fun s ↦ (NormedSpace.exp (s • A) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) i) volume 0 t := by
    have h_sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum univ fun j _ ↦ ?_
    refine ((hexp_entry_cont i j).continuousOn.mono h_sub).mul ?_
    refine continuousOn_finsetSum univ fun k _ ↦ ?_
    have hB_jk : ContinuousOn (fun s ↦ B s (y s) j k) (Icc 0 t) :=
      ((continuous_apply k).comp
        (continuous_apply j :
          Continuous fun M : Matrix (Fin d) (Fin n) ℝ ↦ M j)).comp_continuousOn
        (hB.mono h_sub)
    have hu_k : ContinuousOn (fun s ↦ (u s).ofLp k) (Icc 0 t) :=
      (EuclideanSpace.proj k).continuous.comp_continuousOn (hu_cont.mono h_sub)
    exact hB_jk.mul hu_k
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv hint).symm

end RescalingAndDuhamel

section MainTRefutations

/-- Refutes uniqueness in the deterministic controllability theorem under standing conditions
`(i)`, `(ii)`, and all three variants of `(iii)'` (`DetConditionIIIPrime`,
`DetConditionIIIPrimeLiteral`, and `DetConditionIIIPrimeCorrected`). -/
theorem thm_main_T_uniqueness_refuted :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (B : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 1))
      (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 1)),
      DetConditionI 1 A ∧ DetConditionII 1 1 B ∧
        DetConditionIIIPrime 1 1 1 A B ∧
        DetConditionIIIPrimeLiteral 1 1 1 A B ∧
        DetConditionIIIPrimeCorrected 1 1 1 A B ∧
        IsDetOdeSolution 1 1 1 A B y₁ u₁ ∧
        IsDetOdeSolution 1 1 1 A B y₂ u₂ ∧
        y₁ 0 = 0 ∧ y₂ 0 = 0 ∧ y₁ 1 = 0 ∧ y₂ 1 = 0 ∧ y₁ ≠ y₂ ∧ u₁ ≠ u₂ := by
  let A : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let y₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t * (1 - t)
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ 1 - 2 * t
  have hI : DetConditionI 1 A := by
    rw [detConditionI_iff]
    exact ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ Matrix.isSymm_zero,
      fun _ _ ↦ Matrix.PosSemidef.zero⟩
  have hII : DetConditionII 1 1 B := by
    rw [detConditionII_iff]
    refine ⟨fun _ _ ↦ contDiff_const, 1, fun _ _ i j ↦ ?_⟩
    fin_cases i; fin_cases j; simp [B]
  have hGram_id : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      (∀ i j, M i j = ∫ _ in (0 : ℝ)..1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) →
      IsUnit M := by
    intro M hM
    have hM1 : M = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [hM 0 0]
    rw [hM1]
    exact isUnit_one
  have h0_mat : (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ)) = 0 := by ext i j; rfl
  have hIII : DetConditionIIIPrime 1 1 1 A B := by
    rw [detConditionIIIPrime_iff]
    intro v _
    refine hGram_id _ fun i j ↦ ?_
    simp [A, B, h0_mat, NormedSpace.exp_zero]
  have hIII_lit : DetConditionIIIPrimeLiteral 1 1 1 A B := by
    rw [detConditionIIIPrimeLiteral_iff]
    intro v _
    refine hGram_id _ fun i j ↦ ?_
    simp [A, B, NormedSpace.exp_zero]
  have hIII_cor : DetConditionIIIPrimeCorrected 1 1 1 A B := by
    rw [detConditionIIIPrimeCorrected_iff]
    intro v _
    refine hGram_id _ fun i j ↦ ?_
    simp [A, B, h0_mat, NormedSpace.exp_zero]
  have hsol₁ : IsDetOdeSolution 1 1 1 A B y₁ u₁ := by
    rw [isDetOdeSolution_iff]
    refine ⟨continuousOn_const, contDiffOn_const, fun t _ ↦ ?_⟩
    simpa [A, B, y₁, u₁] using
      (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 1)))
  have hsol₂ : IsDetOdeSolution 1 1 1 A B y₂ u₂ := by
    rw [isDetOdeSolution_iff]
    let ones : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hy₂_eq : y₂ = fun t ↦ (t * (1 - t)) • ones := by
      ext t i
      simp [y₂, ones]
    refine ⟨?_, ?_, fun t _ ↦ ?_⟩
    · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦
          continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    · refine ContDiff.contDiffOn ?_
      rw [hy₂_eq]
      exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const
    · have hscalar : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 - 2 * t) t := by
        have h := (hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
        exact h.congr_deriv (by dsimp; ring)
      have hL : HasDerivAt y₂ ((1 - 2 * t) • ones) t := by
        rw [hy₂_eq]
        exact hscalar.smul_const ones
      convert hL.hasDerivWithinAt using 1
      ext i
      fin_cases i
      simp [A, B, y₂, u₂, ones]
  have hy₁_0 : y₁ 0 = 0 := rfl
  have hy₁_1 : y₁ 1 = 0 := rfl
  have hy₂_0 : y₂ 0 = 0 := by ext i; simp [y₂]
  have hy₂_1 : y₂ 1 = 0 := by ext i; simp [y₂]
  have hy_ne : y₁ ≠ y₂ := by
    intro h
    have hhalf := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 1) ↦ (f (1 / 2)).ofLp 0) h
    norm_num [y₁, y₂] at hhalf
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have h0 := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 1) ↦ (f 0).ofLp 0) h
    norm_num [u₁, u₂] at h0
  exact ⟨A, B, y₁, y₂, u₁, u₂, hI, hII, hIII, hIII_lit, hIII_cor, hsol₁, hsol₂,
    hy₁_0, hy₂_0, hy₁_1, hy₂_1, hy_ne, hu_ne⟩

private lemma detGramian_diag_isUnit {n : ℕ} (σ : ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin n) ℝ)
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Icc 0 1))
    (hB_ker : ∀ w : Fin 2 → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin n,
        w 0 * Real.exp (σ * t) * B t 0 j + w 1 * Real.exp (2 * σ * t) * B t 1 j = 0) →
      w = 0) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      ∫ t in (0 : ℝ)..1,
        ((Matrix.diagonal (fun r : Fin 2 ↦ Real.exp (σ * t * ((r : ℝ) + 1))) * B t) *
          (Matrix.diagonal (fun r : Fin 2 ↦ Real.exp (σ * t * ((r : ℝ) + 1))) * B t)ᵀ) i j
    IsUnit G := by
  intro G
  let M : ℝ → Matrix (Fin 2) (Fin n) ℝ := fun t ↦
    Matrix.diagonal (fun r : Fin 2 ↦ Real.exp (σ * t * ((r : ℝ) + 1))) * B t
  have hM_cont : ∀ r c, ContinuousOn (fun t ↦ M t r c) (Icc 0 1) := by
    intro r c
    have hdiag : ContinuousOn (fun t : ℝ ↦ Real.exp (σ * t * ((r : ℝ) + 1))) (Icc 0 1) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn
    have hprod := hdiag.mul (hB_cont r c)
    refine hprod.congr fun t _ ↦ ?_
    simp [M, Matrix.mul_apply, Matrix.diagonal_apply]
  have hG_symm : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hG_pos : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_symm fun w hw ↦ ?_
    simp only [star_trivial]
    let f : ℝ → ℝ := fun t ↦ ∑ j : Fin n, (∑ i : Fin 2, w i * M t i j) ^ 2
    have hf_cont : ContinuousOn f (Icc 0 1) := by
      refine continuousOn_finsetSum univ fun j _ ↦
        (continuousOn_finsetSum univ fun i _ ↦ continuousOn_const.mul (hM_cont i j)).pow 2
    have hMM_int : ∀ i k, IntervalIntegrable (fun t ↦ (M t * (M t)ᵀ) i k) volume 0 1 := by
      intro i k
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuousOn_finsetSum univ fun j _ ↦ (hM_cont i j).mul (hM_cont k j)
    have hquad : w ⬝ᵥ (G *ᵥ w) = ∫ t in (0 : ℝ)..1, f t := by
      have h_inner : ∀ i : Fin 2,
          w i * ∑ k : Fin 2, G i k * w k =
            ∫ t in (0 : ℝ)..1, ∑ k : Fin 2, w i * w k * (M t * (M t)ᵀ) i k := by
        intro i
        have h_term : ∀ k : Fin 2,
            w i * (G i k * w k) = ∫ t in (0 : ℝ)..1, w i * w k * (M t * (M t)ᵀ) i k := by
          intro k
          simp only [G, Matrix.of_apply, M]
          rw [intervalIntegral.integral_const_mul]
          ring
        simp_rw [Finset.mul_sum, h_term]
        rw [← intervalIntegral.integral_finsetSum]
        intro k _
        exact (hMM_int i k).const_mul (w i * w k)
      calc
        w ⬝ᵥ (G *ᵥ w) = ∑ i : Fin 2, w i * ∑ k : Fin 2, G i k * w k := by
          simp [dotProduct, Matrix.mulVec]
        _ = ∑ i : Fin 2, ∫ t in (0 : ℝ)..1, ∑ k : Fin 2, w i * w k * (M t * (M t)ᵀ) i k := by
          refine Finset.sum_congr rfl fun i _ ↦ h_inner i
        _ = ∫ t in (0 : ℝ)..1, ∑ i : Fin 2, ∑ k : Fin 2, w i * w k * (M t * (M t)ᵀ) i k := by
          rw [← intervalIntegral.integral_finsetSum]
          intro i _
          exact IntervalIntegrable.sum univ fun k _ ↦ (hMM_int i k).const_mul (w i * w k)
        _ = ∫ t in (0 : ℝ)..1, f t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [f, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    rw [hquad]
    by_contra! hle
    have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hzero : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < f t := lt_of_le_of_ne (hnonneg t ht) (Ne.symm hne)
      have hint_pos := intervalIntegral.integral_pos zero_lt_one hf_cont
        (fun s hs ↦ hnonneg s ⟨hs.1.le, hs.2⟩) ⟨t, ht, hpos⟩
      linarith
    have hw_zero : w = 0 := by
      refine hB_ker w fun t ht j ↦ ?_
      have hft := hzero t ht
      have hj_sq : (∑ i : Fin 2, w i * M t i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hft j (mem_univ j)
      have hj := eq_zero_of_pow_eq_zero hj_sq
      have h_eq_sum : ∑ i : Fin 2, w i * M t i j =
          w 0 * Real.exp (σ * t) * B t 0 j + w 1 * Real.exp (2 * σ * t) * B t 1 j := by
        have hM0 : M t 0 j = Real.exp (σ * t) * B t 0 j := by
          simp [M, Fin.sum_univ_two, Matrix.mul_apply]
        have hM1 : M t 1 j = Real.exp (2 * σ * t) * B t 1 j := by
          have h2 : σ * t * (1 + 1) = 2 * σ * t := by ring
          simp [M, Fin.sum_univ_two, Matrix.mul_apply, h2]
        rw [Fin.sum_univ_two, hM0, hM1]
        ring
      rwa [h_eq_sum] at hj
    exact hw hw_zero
  exact hG_pos.isUnit

/-- Refutes existence in the deterministic controllability theorem under standing conditions `(i)`,
`(ii)`, `DetConditionIIIPrime`, and `DetConditionIIIPrimeLiteral` via a smooth `2 × 1` system
with diagonal drift `diag(1, 2)` whose reachable states satisfy `e * y₀(1) + e² * y₁(1) = 0` from
the origin. -/
theorem thm_main_T_existence_refuted :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (B : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ),
      DetConditionI 2 A ∧ DetConditionII 2 1 B ∧
        DetConditionIIIPrime 2 1 1 A B ∧ DetConditionIIIPrimeLiteral 2 1 1 A B ∧
        ¬ IsDetExactlyControllable 2 1 1 A B := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
  let A : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ A₀
  let B : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun t _ ↦
    Matrix.of fun i _ ↦
      if i = 0 then -Real.smoothTransition (t + 1)
      else Real.smoothTransition (t + 1) * Real.exp (-t)
  have hI : DetConditionI 2 A := by
    rw [detConditionI_iff]
    refine ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ Matrix.isSymm_diagonal _, fun _ _ ↦ ?_⟩
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hII : DetConditionII 2 1 B := by
    rw [detConditionII_iff]
    refine ⟨?_, Real.exp 1, fun t _ i j ↦ ?_⟩
    · intro i j
      simp only [B, Matrix.of_apply]
      split_ifs
      · exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          (contDiff_fst.add contDiff_const)).neg
      · exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          (contDiff_fst.add contDiff_const)).mul
          (Real.contDiff_exp.comp contDiff_fst.neg)
    · have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by simp
      simp only [B, Matrix.of_apply]
      split_ifs
      · rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (Real.smoothTransition.le_one _).trans hexp1
      · by_cases ht : t + 1 ≤ 0
        · rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul, abs_zero]
          exact (Real.exp_pos 1).le
        · have ht_lt : -t < 1 := by linarith
          have hnn : 0 ≤ Real.smoothTransition (t + 1) * Real.exp (-t) :=
            mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le
          rw [abs_of_nonneg hnn]
          exact (mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.smoothTransition.le_one _)).trans (Real.exp_le_exp.mpr ht_lt.le)
  let B₀ : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
    Matrix.of fun i _ ↦ if i = 0 then -1 else Real.exp (-t)
  have hB₀_cont : ∀ i j, ContinuousOn (fun t ↦ B₀ t i j) (Icc 0 1) := by
    intro i j
    simp only [B₀, Matrix.of_apply]
    split_ifs
    · exact continuousOn_const
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hB₀_ker : ∀ w : Fin 2 → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 1,
        w 0 * Real.exp ((-1 : ℝ) * t) * B₀ t 0 j +
          w 1 * Real.exp (2 * (-1 : ℝ) * t) * B₀ t 1 j = 0) →
      w = 0 := by
    intro w hw
    have h0 := hw 0 ⟨le_rfl, zero_le_one⟩ 0
    have h1 := hw 1 ⟨zero_le_one, le_rfl⟩ 0
    simp only [B₀, Matrix.of_apply, mul_zero, neg_zero, Real.exp_zero, mul_one, ↓reduceIte,
      Fin.isValue, one_ne_zero] at h0 h1
    have hw1 : w 1 = w 0 := by linarith
    rw [hw1] at h1
    have hexp_mul : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by
      rw [← Real.exp_add]
      norm_num
    have hfac : w 0 * (Real.exp (-3) - Real.exp (-1)) = 0 := by
      calc
        w 0 * (Real.exp (-3) - Real.exp (-1))
            = w 0 * Real.exp (-1) * -1 + w 0 * Real.exp (-2) * Real.exp (-1) := by
          rw [← hexp_mul]; ring
        _ = 0 := by simpa using h1
    have hdiff_ne : Real.exp (-3) - Real.exp (-1) ≠ 0 := by
      have hlt : Real.exp (-3) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hw0 : w 0 = 0 := (mul_eq_zero.mp hfac).resolve_right hdiff_ne
    ext i
    fin_cases i <;> simp [hw1, hw0]
  have hunit_base := detGramian_diag_isUnit (-1) B₀ hB₀_cont hB₀_ker
  have h_exp_diag : ∀ t : ℝ,
      NormedSpace.exp ((-t) • A₀) =
        Matrix.diagonal fun r : Fin 2 ↦ Real.exp ((-1 : ℝ) * t * ((r : ℝ) + 1)) := by
    intro t
    have hsmul : (-t) • A₀ = Matrix.diagonal fun r : Fin 2 ↦ (-1 : ℝ) * t * ((r : ℝ) + 1) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [A₀]
      · simp [A₀, hrc]
    rw [hsmul, Matrix.exp_diagonal]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [Real.exp_eq_exp_ℝ]
    · simp [hrc]
  have h_int_A : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, -(A s (v s) r c)) = (-t) • A₀ := by
    intro v t
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [A, A₀]
    · simp [A, A₀, hrc]
  have h_B_eq : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ},
      0 ≤ t → B t (v t) = B₀ t := by
    intro v t ht
    have hst : Real.smoothTransition (t + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    ext i j
    fin_cases i <;> simp [B, B₀, hst]
  have hIII : DetConditionIIIPrime 2 1 1 A B := by
    rw [detConditionIIIPrime_iff]
    intro v _
    convert hunit_base using 1
    ext i j
    simp only [detGramian_apply, detGramianIntegrand_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [h_int_A v t, h_exp_diag t, h_B_eq v ht.1]
  have hIII_lit : DetConditionIIIPrimeLiteral 2 1 1 A B := by
    rw [detConditionIIIPrimeLiteral_iff]
    intro v _
    convert hunit_base using 1
    ext i j
    simp only [detGramianLiteral_apply, detGramianLiteralIntegrand_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show A t (v t) = A₀ from rfl, h_exp_diag t, h_B_eq v ht.1]
  have hnot : ¬ IsDetExactlyControllable 2 1 1 A B := by
    rw [isDetExactlyControllable_iff]
    intro hctrl
    let yT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    obtain ⟨y, u, hsol, hy0, hy1⟩ := hctrl 0 yT
    have hB_cont : ContinuousOn (fun t ↦ B t (y t)) (Icc 0 1) := by
      refine Continuous.continuousOn ?_
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [B, Matrix.of_apply]
      split_ifs
      · exact (Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)).neg
      · exact (Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)).mul
          (Real.continuous_exp.comp continuous_neg)
    have hduhamel := commuting_ode_sol_formula A₀ B hsol hB_cont 1
      ⟨zero_le_one, le_rfl⟩
    have h0_eq := congrFun hduhamel 0
    have h1_eq := congrFun hduhamel 1
    have hexp_pos_diag : ∀ s : ℝ,
        NormedSpace.exp (s • A₀) =
          Matrix.diagonal fun r : Fin 2 ↦ Real.exp (s * ((r : ℝ) + 1)) := by
      intro s
      have hs : s • A₀ = Matrix.diagonal fun r : Fin 2 ↦ s * ((r : ℝ) + 1) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc; simp [A₀]
        · simp [A₀, hrc]
      rw [hs, Matrix.exp_diagonal]
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [Real.exp_eq_exp_ℝ]
      · simp [hrc]
    have hlhs0 : (NormedSpace.exp ((1 : ℝ) • A₀) *ᵥ (y 1).ofLp - (y 0).ofLp) 0 =
        Real.exp 1 := by
      rw [hexp_pos_diag 1]
      simp [hy0, hy1, yT, Matrix.mulVec_diagonal]
    have hlhs1 : (NormedSpace.exp ((1 : ℝ) • A₀) *ᵥ (y 1).ofLp - (y 0).ofLp) 1 =
        Real.exp 2 := by
      rw [hexp_pos_diag 1]
      simp [hy0, hy1, yT, Matrix.mulVec_diagonal]
      norm_num
    obtain ⟨hu_cont, _, _⟩ := (isDetOdeSolution_iff 2 1 1 (fun _ _ ↦ A₀) B y u).mp hsol
    have hint_entry : ∀ i : Fin 2, IntervalIntegrable
        (fun s ↦ (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) i) volume 0 1 := by
      intro i
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      simp_rw [hexp_pos_diag, Matrix.mulVec_diagonal]
      have hdiag : ContinuousOn (fun s ↦ Real.exp (s * ((i : ℝ) + 1))) (Icc 0 1) :=
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
      have hsum : ContinuousOn (fun s ↦ (B s (y s) *ᵥ (u s).ofLp) i) (Icc 0 1) := by
        simp only [Matrix.mulVec, dotProduct]
        refine continuousOn_finsetSum univ fun j _ ↦ ?_
        have hB_ij : ContinuousOn (fun s ↦ B s (y s) i j) (Icc 0 1) :=
          ((continuous_apply j).comp
            (continuous_apply i :
              Continuous fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M i)).comp_continuousOn hB_cont
        have hu_j : ContinuousOn (fun s ↦ (u s).ofLp j) (Icc 0 1) :=
          (EuclideanSpace.proj j).continuous.comp_continuousOn hu_cont
        exact hB_ij.mul hu_j
      exact hdiag.mul hsum
    have hrhs_zero :
        (∫ s in (0 : ℝ)..1, (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 0) +
          (∫ s in (0 : ℝ)..1, (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 1) =
          0 := by
      rw [← intervalIntegral.integral_add (hint_entry 0) (hint_entry 1)]
      have h_integrand_zero : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 0 +
            (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 1 = 0 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hst : Real.smoothTransition (s + 1) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith [hs.1])
        have hstep :
            (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 0 +
              (NormedSpace.exp (s • A₀) *ᵥ (B s (y s) *ᵥ (u s).ofLp)) 1 =
              Real.exp s * -(u s).ofLp 0 +
                Real.exp (s * (1 + 1)) * (Real.exp (-s) * (u s).ofLp 0) := by
          simp_rw [hexp_pos_diag, Matrix.mulVec_diagonal]
          simp [Matrix.mulVec, dotProduct, B, hst]
        rw [hstep, show s * (1 + 1) = 2 * s by ring]
        have hexp_cancel : Real.exp (2 * s) * Real.exp (-s) = Real.exp s := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp s * -(u s).ofLp 0 +
              Real.exp (2 * s) * (Real.exp (-s) * (u s).ofLp 0)
              = -(Real.exp s * (u s).ofLp 0) +
                (Real.exp (2 * s) * Real.exp (-s)) * (u s).ofLp 0 := by ring
          _ = -(Real.exp s * (u s).ofLp 0) + Real.exp s * (u s).ofLp 0 := by rw [hexp_cancel]
          _ = 0 := by ring
      rw [intervalIntegral.integral_congr h_integrand_zero, intervalIntegral.integral_zero]
    have hsum_eq : Real.exp 1 + Real.exp 2 = 0 := by
      linarith [hlhs0 ▸ h0_eq, hlhs1 ▸ h1_eq, hrhs_zero]
    have hpos : 0 < Real.exp 1 + Real.exp 2 := add_pos (Real.exp_pos 1) (Real.exp_pos 2)
    linarith
  exact ⟨A, B, hI, hII, hIII, hIII_lit, hnot⟩

private lemma upper_barrier_contradiction {a b c K : ℝ} (hab : a ≤ b)
    (x g : ℝ → ℝ)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (g t) (Icc a b) t)
    (hxa : x a < c) (hxb : c ≤ x b)
    (hbound : ∀ t ∈ Icc a b, x t ≤ c → g t ≤ K * (c - x t)) : False := by
  let S : Set ℝ := Icc a b ∩ {t | c ≤ x t}
  have hx_cont : ContinuousOn x (Icc a b) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hS_closed : IsClosed S :=
    hx_cont.preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_Ici
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hb_mem : b ∈ S := ⟨⟨hab, le_rfl⟩, hxb⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS_compact.exists_isMinOn ⟨b, hb_mem⟩ continuousOn_id
  have hat₁ : a < t₁ := by
    have ha_le : a ≤ t₁ := ht₁_mem.1.1
    refine lt_of_le_of_ne ha_le fun h_eq ↦ ?_
    have hca : c ≤ x a := h_eq ▸ ht₁_mem.2
    linarith
  have hx_lt_on_Ico : ∀ t ∈ Ico a t₁, x t < c := by
    intro t ht
    by_contra! hct
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hct⟩
    have ht₁_le : t₁ ≤ t := ht₁_min ht_S
    linarith [ht.2]
  have hx_t₁_le : x t₁ ≤ c := by
    have h_nhds : Icc a b ∈ 𝓝[<] t₁ :=
      mem_of_superset (Ico_mem_nhdsLT hat₁)
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁_mem.1.2))
    have h_tend : Tendsto x (𝓝[<] t₁) (𝓝 (x t₁)) :=
      (hx_cont.continuousWithinAt ht₁_mem.1).mono_left (nhdsWithin_le_of_mem h_nhds)
    have h_ev : ∀ᶠ t in 𝓝[<] t₁, x t ≤ c :=
      eventually_of_mem (Ico_mem_nhdsLT hat₁) fun t ht ↦ (hx_lt_on_Ico t ht).le
    exact le_of_tendsto h_tend h_ev
  have hx_t₁_eq : x t₁ = c := le_antisymm hx_t₁_le ht₁_mem.2
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (K * t) * (c - x t)
  have hψ_deriv_Icc : ∀ t ∈ Icc a t₁,
      HasDerivWithinAt ψ (Real.exp (K * t) * (K * (c - x t) - g t)) (Icc a t₁) t := by
    intro t ht
    have ht_ab : t ∈ Icc a b := Icc_subset_Icc_right ht₁_mem.1.2 ht
    have hxt : HasDerivWithinAt x (g t) (Icc a t₁) t :=
      (hx t ht_ab).mono (Icc_subset_Icc_right ht₁_mem.1.2)
    have hexp_t :
        HasDerivWithinAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * t) * K) (Icc a t₁) t := by
      have hlin : HasDerivAt (fun r ↦ K * r) K t := by
        simpa using (hasDerivAt_id t).const_mul K
      exact ((Real.hasDerivAt_exp (K * t)).comp t hlin).hasDerivWithinAt
    have hsub_t : HasDerivWithinAt (fun r ↦ c - x r) (-g t) (Icc a t₁) t :=
      ((hasDerivWithinAt_const t (Icc a t₁) c).sub hxt).congr_deriv (by simp)
    refine (hexp_t.mul hsub_t).congr_deriv ?_
    ring
  have hψ_cont : ContinuousOn ψ (Icc a t₁) := fun t ht ↦ (hψ_deriv_Icc t ht).continuousWithinAt
  have hψ_mono : MonotoneOn ψ (Icc a t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t₁) hψ_cont
      (fun t ht ↦ (hψ_deriv_Icc t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht_Icc : t ∈ Icc a t₁ := interior_subset ht
    have ht_ab : t ∈ Icc a b := Icc_subset_Icc_right ht₁_mem.1.2 ht_Icc
    have hx_le_c : x t ≤ c := by
      rcases eq_or_lt_of_le ht_Icc.2 with rfl | hlt
      · exact hx_t₁_le
      · exact (hx_lt_on_Ico t ⟨ht_Icc.1, hlt⟩).le
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hbound t ht_ab hx_le_c))
  have hψ_le : ψ a ≤ ψ t₁ :=
    hψ_mono ⟨le_rfl, hat₁.le⟩ ⟨hat₁.le, le_rfl⟩ hat₁.le
  have hψ_a_pos : 0 < ψ a := mul_pos (Real.exp_pos _) (sub_pos.mpr hxa)
  have hψ_t₁_zero : ψ t₁ = 0 := by simp [ψ, hx_t₁_eq]
  linarith

/-- Refutes existence in the deterministic controllability theorem even under the sign-corrected
linear Gramian condition `DetConditionIIIPrimeCorrected`, via a `1 × 1` system with `A = 0` and
a smooth two-barrier control coefficient vanishing at `(t ≤ 2/3, y = 1/3)` and
`(t ≥ 1/3, y = 2/3)`. -/
theorem thm_main_T_correctedGramian_existence_refuted :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (B : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      DetConditionI 1 A ∧ DetConditionII 1 1 B ∧
        DetConditionIIIPrimeCorrected 1 1 1 A B ∧
        ¬ IsDetExactlyControllable 1 1 1 A B := by
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 2)
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - 3 * t)
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t y ↦
    (1 - Real.exp (-(α t ^ 2 + (y.ofLp 0 - 1 / 3) ^ 2))) *
      (1 - Real.exp (-(β t ^ 2 + (y.ofLp 0 - 2 / 3) ^ 2)))
  let A : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun t y ↦
    Matrix.of fun _ _ ↦ b t y
  have hI : DetConditionI 1 A := by
    rw [detConditionI_iff]
    exact ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ Matrix.isSymm_zero,
      fun _ _ ↦ Matrix.PosSemidef.zero⟩
  have hb_nonneg : ∀ t y, 0 ≤ b t y := by
    intro t y
    refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hb_le_one : ∀ t y, b t y ≤ 1 := by
    intro t y
    have h1 : 1 - Real.exp (-(α t ^ 2 + (y.ofLp 0 - 1 / 3) ^ 2)) ≤ 1 := by
      linarith [Real.exp_pos (-(α t ^ 2 + (y.ofLp 0 - 1 / 3) ^ 2))]
    have h2 : 1 - Real.exp (-(β t ^ 2 + (y.ofLp 0 - 2 / 3) ^ 2)) ≤ 1 := by
      linarith [Real.exp_pos (-(β t ^ 2 + (y.ofLp 0 - 2 / 3) ^ 2))]
    have h2_nn : 0 ≤ 1 - Real.exp (-(β t ^ 2 + (y.ofLp 0 - 2 / 3) ^ 2)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact (mul_le_of_le_one_left h2_nn h1).trans h2
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ b p.1 p.2) := by
    have hα : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ α p.1) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have hβ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ β p.1) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_fst))
    have hy0 : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_snd
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        1 - Real.exp (-(α p.1 ^ 2 + (p.2.ofLp 0 - 1 / 3) ^ 2))) :=
      contDiff_const.sub (Real.contDiff_exp.comp
        (((hα.pow 2).add ((hy0.sub contDiff_const).pow 2)).neg))
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        1 - Real.exp (-(β p.1 ^ 2 + (p.2.ofLp 0 - 2 / 3) ^ 2))) :=
      contDiff_const.sub (Real.contDiff_exp.comp
        (((hβ.pow 2).add ((hy0.sub contDiff_const).pow 2)).neg))
    exact hf1.mul hf2
  have hII : DetConditionII 1 1 B := by
    rw [detConditionII_iff]
    refine ⟨fun _ _ ↦ hb_cd, 1, fun t y _ _ ↦ ?_⟩
    simpa [B, abs_of_nonneg (hb_nonneg t y)] using hb_le_one t y
  have hIII_cor : DetConditionIIIPrimeCorrected 1 1 1 A B := by
    rw [detConditionIIIPrimeCorrected_iff]
    intro v hv
    by_contra hnot_unit
    have hdet_not : ¬ IsUnit (detGramianTrue 1 1 1 A B v).det :=
      mt (Matrix.isUnit_iff_isUnit_det _).mpr hnot_unit
    have h00_zero : detGramianTrue 1 1 1 A B v 0 0 = 0 := by
      have hdet_eq : (detGramianTrue 1 1 1 A B v).det = detGramianTrue 1 1 1 A B v 0 0 :=
        Matrix.det_fin_one _
      rwa [hdet_eq, isUnit_iff_ne_zero, not_not] at hdet_not
    have h0_mat : (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ)) = 0 := by ext i j; rfl
    have hint_zero : ∫ t in (0 : ℝ)..1, (b t (v t)) ^ 2 = 0 := by
      simpa [detGramianTrue_apply, detGramianTrueIntegrand_apply, A, B, h0_mat,
        NormedSpace.exp_zero, Matrix.mul_apply, sq] using h00_zero
    have hv0_cont : ContinuousOn (fun t ↦ (v t).ofLp 0) (Icc 0 1) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hv
    have hb_v_cont : ContinuousOn (fun t ↦ (b t (v t)) ^ 2) (Icc 0 1) := by
      have hb_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ b p.1 p.2) :=
        hb_cd.continuous
      exact (hb_cont.continuousOn.comp
        (continuousOn_id.prodMk hv) (fun _ _ ↦ mem_univ _)).pow 2
    have hb_zero_on : ∀ t ∈ Icc (0 : ℝ) 1, b t (v t) = 0 := by
      intro t ht
      by_contra hne
      have hsq_pos : 0 < (b t (v t)) ^ 2 := sq_pos_of_ne_zero hne
      have hpos := intervalIntegral.integral_pos zero_lt_one hb_v_cont
        (fun s _ ↦ sq_nonneg _) ⟨t, ht, hsq_pos⟩
      linarith
    have hv_left : ∀ t ∈ Ico (0 : ℝ) (1 / 3), (v t).ofLp 0 = 1 / 3 := by
      intro t ht
      have hβ_pos : 0 < β t := Real.smoothTransition.pos_of_pos (by linarith [ht.2])
      have hf2_pos : 0 < 1 - Real.exp (-(β t ^ 2 + ((v t).ofLp 0 - 2 / 3) ^ 2)) := by
        rw [sub_pos, Real.exp_lt_one_iff]
        have hpos : 0 < β t ^ 2 + ((v t).ofLp 0 - 2 / 3) ^ 2 := by positivity
        linarith
      have hprod_zero := hb_zero_on t ⟨ht.1, by linarith [ht.2]⟩
      have hf1_zero : 1 - Real.exp (-(α t ^ 2 + ((v t).ofLp 0 - 1 / 3) ^ 2)) = 0 :=
        (mul_eq_zero.mp hprod_zero).resolve_right hf2_pos.ne'
      have hexp_one : Real.exp (-(α t ^ 2 + ((v t).ofLp 0 - 1 / 3) ^ 2)) = 1 := by linarith
      have hsum_zero : α t ^ 2 + ((v t).ofLp 0 - 1 / 3) ^ 2 = 0 := by
        have h := Real.exp_injective (by simpa using hexp_one)
        linarith
      have hsq_zero : ((v t).ofLp 0 - 1 / 3) ^ 2 = 0 := by
        have h1 : 0 ≤ α t ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ((v t).ofLp 0 - 1 / 3) ^ 2 := sq_nonneg _
        linarith
      linarith [eq_zero_of_pow_eq_zero hsq_zero]
    have hv_right : ∀ t ∈ Ioc (2 / 3 : ℝ) 1, (v t).ofLp 0 = 2 / 3 := by
      intro t ht
      have hα_pos : 0 < α t := Real.smoothTransition.pos_of_pos (by linarith [ht.1])
      have hf1_pos : 0 < 1 - Real.exp (-(α t ^ 2 + ((v t).ofLp 0 - 1 / 3) ^ 2)) := by
        rw [sub_pos, Real.exp_lt_one_iff]
        have hpos : 0 < α t ^ 2 + ((v t).ofLp 0 - 1 / 3) ^ 2 := by positivity
        linarith
      have hprod_zero := hb_zero_on t ⟨by linarith [ht.1], ht.2⟩
      have hf2_zero : 1 - Real.exp (-(β t ^ 2 + ((v t).ofLp 0 - 2 / 3) ^ 2)) = 0 :=
        (mul_eq_zero.mp hprod_zero).resolve_left hf1_pos.ne'
      have hexp_one : Real.exp (-(β t ^ 2 + ((v t).ofLp 0 - 2 / 3) ^ 2)) = 1 := by linarith
      have hsum_zero : β t ^ 2 + ((v t).ofLp 0 - 2 / 3) ^ 2 = 0 := by
        have h := Real.exp_injective (by simpa using hexp_one)
        linarith
      have hsq_zero : ((v t).ofLp 0 - 2 / 3) ^ 2 = 0 := by
        have h1 : 0 ≤ β t ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ((v t).ofLp 0 - 2 / 3) ^ 2 := sq_nonneg _
        linarith
      linarith [eq_zero_of_pow_eq_zero hsq_zero]
    have hv_at_third : (v (1 / 3)).ofLp 0 = 1 / 3 := by
      have h_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 / 3 : ℝ) :=
        mem_of_superset (Ico_mem_nhdsLT (by norm_num)) (Ico_subset_Icc_self.trans
          (Icc_subset_Icc_right (by norm_num)))
      have h_tend : Tendsto (fun t ↦ (v t).ofLp 0) (𝓝[<] (1 / 3 : ℝ))
          (𝓝 ((v (1 / 3)).ofLp 0)) :=
        (hv0_cont.continuousWithinAt ⟨by norm_num, by norm_num⟩).mono_left
          (nhdsWithin_le_of_mem h_nhds)
      have h_ev : (fun t ↦ (v t).ofLp 0) =ᶠ[𝓝[<] (1 / 3 : ℝ)] fun _ ↦ (1 / 3 : ℝ) :=
        eventually_of_mem (Ico_mem_nhdsLT (by norm_num)) hv_left
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr' h_ev.symm)
    have hv_at_two_thirds : (v (2 / 3)).ofLp 0 = 2 / 3 := by
      have h_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[>] (2 / 3 : ℝ) :=
        mem_of_superset (Ioc_mem_nhdsGT (by norm_num)) (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left (by norm_num)))
      have h_tend : Tendsto (fun t ↦ (v t).ofLp 0) (𝓝[>] (2 / 3 : ℝ))
          (𝓝 ((v (2 / 3)).ofLp 0)) :=
        (hv0_cont.continuousWithinAt ⟨by norm_num, by norm_num⟩).mono_left
          (nhdsWithin_le_of_mem h_nhds)
      have h_ev : (fun t ↦ (v t).ofLp 0) =ᶠ[𝓝[>] (2 / 3 : ℝ)] fun _ ↦ (2 / 3 : ℝ) :=
        eventually_of_mem (Ioc_mem_nhdsGT (by norm_num)) hv_right
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr' h_ev.symm)
    have h_mid : (1 / 2 : ℝ) ∈ Icc ((v (1 / 3)).ofLp 0) ((v (2 / 3)).ofLp 0) := by
      rw [hv_at_third, hv_at_two_thirds]
      norm_num
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
      (hv0_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) h_mid
    dsimp only at ht₀_eq
    have hf1_mid : 0 < 1 - Real.exp (-(α t₀ ^ 2 + ((v t₀).ofLp 0 - 1 / 3) ^ 2)) := by
      rw [ht₀_eq, sub_pos, Real.exp_lt_one_iff]
      have hpos : 0 < α t₀ ^ 2 + (1 / 2 - 1 / 3 : ℝ) ^ 2 := by positivity
      linarith
    have hf2_mid : 0 < 1 - Real.exp (-(β t₀ ^ 2 + ((v t₀).ofLp 0 - 2 / 3) ^ 2)) := by
      rw [ht₀_eq, sub_pos, Real.exp_lt_one_iff]
      have hpos : 0 < β t₀ ^ 2 + (1 / 2 - 2 / 3 : ℝ) ^ 2 := by positivity
      linarith
    have hb_pos : 0 < b t₀ (v t₀) := mul_pos hf1_mid hf2_mid
    have hb_zero := hb_zero_on t₀ ⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩
    linarith
  have hnot : ¬ IsDetExactlyControllable 1 1 1 A B := by
    rw [isDetExactlyControllable_iff]
    intro hctrl
    let yT : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    obtain ⟨y, u, hsol, hy0, hy1⟩ := hctrl 0 yT
    obtain ⟨hu_cont, hy_cd, hy_deriv⟩ := (isDetOdeSolution_iff 1 1 1 A B y u).mp hsol
    let x : ℝ → ℝ := fun t ↦ (y t).ofLp 0
    let u₀ : ℝ → ℝ := fun t ↦ (u t).ofLp 0
    have hx_cont : ContinuousOn x (Icc 0 1) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hy_cd.continuousOn
    have hu₀_cont : ContinuousOn u₀ (Icc 0 1) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hu_cont
    have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hu₀_cont.abs
    obtain ⟨tR, htR_mem, htR_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hx_cont.abs
    let M : ℝ := max |u₀ tM| 0
    let R : ℝ := max |x tR| 1
    let K : ℝ := M * (R + 1) + 1
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hR_ge_one : 1 ≤ R := le_max_right _ _
    have hu_bound : ∀ t ∈ Icc (0 : ℝ) 1, |u₀ t| ≤ M := fun t ht ↦
      (htM_max ht).trans (le_max_left _ _)
    have hx_bound : ∀ t ∈ Icc (0 : ℝ) 1, |x t| ≤ R := fun t ht ↦
      (htR_max ht).trans (le_max_left _ _)
    have hx_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (b t (y t) * u₀ t) (Icc 0 1) t := by
      intro t ht
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt t
        (hy_deriv t ht)
      exact h1.congr_deriv (by simp [A, B, u₀, Matrix.mulVec, dotProduct])
    have hx_0 : x 0 = 0 := by simp [x, hy0]
    have hx_1 : x 1 = 1 := by simp [x, hy1, yT]
    have h1_sub_exp_le : ∀ r : ℝ, 0 ≤ r → 1 - Real.exp (-r) ≤ r := by
      intro r _
      linarith [Real.add_one_le_exp (-r)]
    have hx_two_thirds_lt : x (2 / 3) < 1 / 3 := by
      by_contra! hge
      refine upper_barrier_contradiction (c := 1 / 3) (K := K) (by norm_num : (0 : ℝ) ≤ 2 / 3) x
        (fun t ↦ b t (y t) * u₀ t)
        (fun t ht ↦ (hx_deriv t (Icc_subset_Icc_right (by norm_num) ht)).mono
          (Icc_subset_Icc_right (by norm_num)))
        (by linarith [hx_0]) hge fun t ht hx_le ↦ ?_
      have ht_01 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num) ht
      have hα_zero : α t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
      have hf1_le : 1 - Real.exp (-(α t ^ 2 + (x t - 1 / 3) ^ 2)) ≤ (1 / 3 - x t) ^ 2 := by
        rw [hα_zero, zero_pow two_ne_zero, zero_add]
        have hsq : (x t - 1 / 3) ^ 2 = (1 / 3 - x t) ^ 2 := by ring
        rw [hsq]
        exact h1_sub_exp_le _ (sq_nonneg _)
      have hf2_lt : 1 - Real.exp (-(β t ^ 2 + (x t - 2 / 3) ^ 2)) ≤ 1 := by
        linarith [Real.exp_pos (-(β t ^ 2 + (x t - 2 / 3) ^ 2))]
      have hf2_nn : 0 ≤ 1 - Real.exp (-(β t ^ 2 + (x t - 2 / 3) ^ 2)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      have hb_le_sq : b t (y t) ≤ (1 / 3 - x t) ^ 2 := by
        change (1 - Real.exp (-(α t ^ 2 + (x t - 1 / 3) ^ 2))) *
            (1 - Real.exp (-(β t ^ 2 + (x t - 2 / 3) ^ 2))) ≤ (1 / 3 - x t) ^ 2
        exact (mul_le_of_le_one_right
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
          hf2_lt).trans hf1_le
      have hdiff_nn : 0 ≤ 1 / 3 - x t := sub_nonneg.mpr hx_le
      have hdiff_le : 1 / 3 - x t ≤ R + 1 := by
        have hneg : -x t ≤ R := (neg_le_abs (x t)).trans (hx_bound t ht_01)
        linarith
      calc
        b t (y t) * u₀ t ≤ |b t (y t) * u₀ t| := le_abs_self _
        _ = b t (y t) * |u₀ t| := by rw [abs_mul, abs_of_nonneg (hb_nonneg t (y t))]
        _ ≤ (1 / 3 - x t) ^ 2 * M :=
          mul_le_mul hb_le_sq (hu_bound t ht_01) (abs_nonneg _) (sq_nonneg _)
        _ = M * ((1 / 3 - x t) * (1 / 3 - x t)) := by ring
        _ ≤ M * ((R + 1) * (1 / 3 - x t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_le hdiff_nn) hM_nonneg
        _ ≤ K * (1 / 3 - x t) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
          dsimp [K]
          linarith
    refine upper_barrier_contradiction (c := 2 / 3) (K := K) (by norm_num : (2 / 3 : ℝ) ≤ 1) x
      (fun t ↦ b t (y t) * u₀ t)
      (fun t ht ↦ (hx_deriv t (Icc_subset_Icc_left (by norm_num) ht)).mono
        (Icc_subset_Icc_left (by norm_num)))
      (by linarith) (by linarith [hx_1]) fun t ht hx_le ↦ ?_
    have ht_01 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num) ht
    have hβ_zero : β t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [ht.1])
    have hf2_le : 1 - Real.exp (-(β t ^ 2 + (x t - 2 / 3) ^ 2)) ≤ (2 / 3 - x t) ^ 2 := by
      rw [hβ_zero, zero_pow two_ne_zero, zero_add]
      have hsq : (x t - 2 / 3) ^ 2 = (2 / 3 - x t) ^ 2 := by ring
      rw [hsq]
      exact h1_sub_exp_le _ (sq_nonneg _)
    have hf1_lt : 1 - Real.exp (-(α t ^ 2 + (x t - 1 / 3) ^ 2)) ≤ 1 := by
      linarith [Real.exp_pos (-(α t ^ 2 + (x t - 1 / 3) ^ 2))]
    have hf1_nn : 0 ≤ 1 - Real.exp (-(α t ^ 2 + (x t - 1 / 3) ^ 2)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hb_le_sq : b t (y t) ≤ (2 / 3 - x t) ^ 2 := by
      change (1 - Real.exp (-(α t ^ 2 + (x t - 1 / 3) ^ 2))) *
          (1 - Real.exp (-(β t ^ 2 + (x t - 2 / 3) ^ 2))) ≤ (2 / 3 - x t) ^ 2
      exact (mul_le_of_le_one_left
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        hf1_lt).trans hf2_le
    have hdiff_nn : 0 ≤ 2 / 3 - x t := sub_nonneg.mpr hx_le
    have hdiff_le : 2 / 3 - x t ≤ R + 1 := by
      have hneg : -x t ≤ R := (neg_le_abs (x t)).trans (hx_bound t ht_01)
      linarith
    calc
      b t (y t) * u₀ t ≤ |b t (y t) * u₀ t| := le_abs_self _
      _ = b t (y t) * |u₀ t| := by rw [abs_mul, abs_of_nonneg (hb_nonneg t (y t))]
      _ ≤ (2 / 3 - x t) ^ 2 * M :=
        mul_le_mul hb_le_sq (hu_bound t ht_01) (abs_nonneg _) (sq_nonneg _)
      _ = M * ((2 / 3 - x t) * (2 / 3 - x t)) := by ring
      _ ≤ M * ((R + 1) * (2 / 3 - x t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_le hdiff_nn) hM_nonneg
      _ ≤ K * (2 / 3 - x t) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
        dsimp [K]
        linarith
  exact ⟨A, B, hI, hII, hIII_cor, hnot⟩

/-- Non-vacuity witness showing that all five deterministic standing hypotheses
(`DetConditionI`, `DetConditionII`, `DetConditionIIIPrime`, `DetConditionIIIPrimeLiteral`, and
`DetConditionIIIPrimeCorrected`) are jointly satisfied by a non-degenerate `2 × 1` system with
`A ≠ 0`. -/
theorem thm_main_T_nonvacuity :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (B : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ),
      A ≠ 0 ∧
        DetConditionI 2 A ∧ DetConditionII 2 1 B ∧
        DetConditionIIIPrime 2 1 1 A B ∧
        DetConditionIIIPrimeLiteral 2 1 1 A B ∧
        DetConditionIIIPrimeCorrected 2 1 1 A B := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
  let A : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ A₀
  let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let B : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ B₀
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ ↦
      f 0 0 0 0) h
    norm_num [A, A₀] at h00
  have hI : DetConditionI 2 A := by
    rw [detConditionI_iff]
    refine ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ Matrix.isSymm_diagonal _, fun _ _ ↦ ?_⟩
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hII : DetConditionII 2 1 B := by
    rw [detConditionII_iff]
    refine ⟨fun _ _ ↦ contDiff_const, 1, fun _ _ i j ↦ ?_⟩
    simp [B, B₀]
  have hB_const_ker : ∀ σ : ℝ, σ ≠ 0 → ∀ w : Fin 2 → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 1,
        w 0 * Real.exp (σ * t) * B₀ 0 j + w 1 * Real.exp (2 * σ * t) * B₀ 1 j = 0) →
      w = 0 := by
    intro σ hσ w hw
    have h0 := hw 0 ⟨le_rfl, zero_le_one⟩ 0
    have h1 := hw 1 ⟨zero_le_one, le_rfl⟩ 0
    simp only [B₀, Matrix.of_apply, mul_zero, Real.exp_zero, mul_one] at h0 h1
    have hw1 : w 1 = -w 0 := by linarith
    rw [hw1] at h1
    have hfac : w 0 * (Real.exp σ - Real.exp (2 * σ)) = 0 := by linarith
    have hne : Real.exp σ - Real.exp (2 * σ) ≠ 0 := by
      intro heq
      have h_eq : Real.exp σ = Real.exp (2 * σ) := sub_eq_zero.mp heq
      have h_arg := Real.exp_injective h_eq
      exact hσ (by linarith)
    have hw0 : w 0 = 0 := (mul_eq_zero.mp hfac).resolve_right hne
    ext i
    fin_cases i <;> simp [hw1, hw0]
  have h_exp_diag : ∀ (σ t : ℝ),
      NormedSpace.exp ((σ * t) • A₀) =
        Matrix.diagonal fun r : Fin 2 ↦ Real.exp (σ * t * ((r : ℝ) + 1)) := by
    intro σ t
    have hsmul : (σ * t) • A₀ = Matrix.diagonal fun r : Fin 2 ↦ σ * t * ((r : ℝ) + 1) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [A₀, mul_assoc]
      · simp [A₀, hrc]
    rw [hsmul, Matrix.exp_diagonal]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [Real.exp_eq_exp_ℝ]
    · simp [hrc]
  have h_int_A : ∀ (σ : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, σ * A s (v s) r c) = (σ * t) • A₀ := by
    intro σ v t
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [A, A₀, mul_assoc]
    · simp [A, A₀, hrc]
  have hunit_neg := detGramian_diag_isUnit (-1) (fun _ ↦ B₀) (fun _ _ ↦ continuousOn_const)
    (hB_const_ker (-1) (by norm_num))
  have hunit_pos := detGramian_diag_isUnit 1 (fun _ ↦ B₀) (fun _ _ ↦ continuousOn_const)
    (hB_const_ker 1 (by norm_num))
  have hIII : DetConditionIIIPrime 2 1 1 A B := by
    rw [detConditionIIIPrime_iff]
    intro v _
    convert hunit_neg using 1
    ext i j
    simp only [detGramian_apply, detGramianIntegrand_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h_neg : (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, -(A s (v s) r c)) = (-1 * t) • A₀ := by
      simpa using h_int_A (-1) v t
    rw [h_neg, h_exp_diag (-1) t]
  have hIII_lit : DetConditionIIIPrimeLiteral 2 1 1 A B := by
    rw [detConditionIIIPrimeLiteral_iff]
    intro v _
    convert hunit_neg using 1
    ext i j
    simp only [detGramianLiteral_apply, detGramianLiteralIntegrand_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsmul : (-t) • A t (v t) = (-1 * t) • A₀ := by
      simp [A]
    rw [hsmul, h_exp_diag (-1) t]
  have hIII_cor : DetConditionIIIPrimeCorrected 2 1 1 A B := by
    rw [detConditionIIIPrimeCorrected_iff]
    intro v _
    convert hunit_pos using 1
    ext i j
    simp only [detGramianTrue_apply, detGramianTrueIntegrand_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h_pos : (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, A s (v s) r c) = (1 * t) • A₀ := by
      simpa using h_int_A 1 v t
    rw [h_pos, h_exp_diag 1 t]
  exact ⟨A, B, hA_ne, hI, hII, hIII, hIII_lit, hIII_cor⟩

end MainTRefutations

end Papers.arxiv_2106_07585
