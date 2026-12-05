module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderConnectors
public import Papers.arxiv_2112_00073.CylinderFlows
public import Papers.arxiv_2112_00073.CylinderMonotonicity
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.ThetaConnectors
public import Papers.arxiv_2112_00073.ThetaHeteroclinic
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Negative-Winding `Θ`-Saddle Connectors and Canonical Selector `λ_N(E)`

This module completes Section 3.4 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073`:

1. **Negative winding numbers (`N ≤ -1`, Propositions 3.13–3.14 and Theorem 3.15)**:
   winding bounds `theta_winding_ge_zero_pos`, `theta_winding_ge_zero_neg`,
   `theta_winding_le_neg_pos`, `theta_winding_le_neg_neg`, and existence/uniqueness/bounds
   `exists_unique_theta_connector_neg`.
2. **Canonical eigenvalue selector `thetaConnectorLam` (`λ_N(E)`)**:
   uniform existence, uniqueness, characterization (`thetaConnectorLam_eq_iff`), repaired interval
   bounds (`1/2 - κ ≤ -λ_N` for `κ < 0, N ≥ 0`), and strict monotonicity `λ_{N+1}(E) < λ_N(E)`
   for all `N : ℤ`.

## Main declarations

* `theta_winding_ge_zero_pos`, `theta_winding_ge_zero_neg`,
  `theta_winding_le_neg_pos`, `theta_winding_le_neg_neg`, `exists_unique_theta_connector_neg`.
* `thetaConnectorLam`, `thetaConnectorLam_def`, `thetaConnectorLam_unique`,
  `thetaConnectorLam_isSaddlesConnector`, `thetaConnectorLam_eq_iff`,
  `thetaConnectorLam_bounds_nonneg`, `thetaConnectorLam_bounds_neg`,
  `thetaConnectorLam_lt_of_lt_N`, `thetaConnectorLam_succ_lt`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.4:
  Propositions `\label{neg wind num theta prop 1}` (Prop. 3.13),
  `\label{neg wind num theta prop 2}` (Prop. 3.14), and Theorem
  `\label{exist theta system saddle connectors thm for neg wind num}` (Thm. 3.15).
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma mem_thetaFlow_I (a E κ μ : ℝ) : μ ∈ (thetaFlow a E κ).I := by
  simp

private lemma sin_pi_add_eq (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [add_comm, Real.sin_add_pi]

private lemma cos_pi_add_eq (x : ℝ) : Real.cos (Real.pi + x) = -Real.cos x := by
  rw [add_comm, Real.cos_add_pi]

/-! ### 1. Negative Winding Numbers (`N ≤ -1`, Propositions 3.13–3.14 & Theorem 3.15) -/

/-- Lower winding bound for `κ > 0`: if `λ < 1/2 + κ - a`, then `w_{-λ} ≥ 0`. -/
theorem theta_winding_ge_zero_pos {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hlam : lam < 1 / 2 + κ - a) :
    0 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) := by
  have h := windingNumber_ge_succ_of_limUnder_lt_nPlus (a := a) (E := E) (κ := κ)
    ha hκ.ne' (-1) hlam fun l hl ↦ ?_
  · omega
  · have hlim_le := limUnder_le_of_linear_upper_barrier (a := a) (E := E) (κ := κ) (lam := l)
      (c := 0) (b := 1) (L_top := (0 : ℝ) + (1 : ℝ) * Real.pi) ha hκ.ne'
      (by
        rw [thetaSlope_pos a hκ]
        have h1 : 0 < 1 / 2 + κ := by linarith
        rw [div_lt_iff₀ h1]; linarith)
      (thetaSMinus_pos hκ (-l)).symm
      ((tendsto_const_nhds (x := (0 : ℝ))).add (tendsto_thetaOfTau_atTop.const_mul 1))
      (fun θ hθ ↦ ?_)
    · rw [thetaNPlus_pos hκ]
      push_cast
      linarith [Real.pi_pos]
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h1 : -2 * a * Real.cos θ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (Real.cos θ)]
      have h2 : 2 * a * E * Real.sin θ ^ 2 ≤ 2 * a := by
        have hle := mul_le_mul (mul_le_mul_of_nonneg_left hE.2 (by linarith : 0 ≤ 2 * a))
          (Real.sin_sq_le_one θ) (sq_nonneg _) (by linarith)
        linarith
      have hid : thetaFieldRHS a E κ l θ (0 + 1 * θ) - 1 * Real.sin θ =
          ((-2 * a * Real.cos θ ^ 2) + 2 * a * E * Real.sin θ ^ 2 - 2 * κ + 2 * l - 1) *
            Real.sin θ := by
        rw [thetaFieldRHS_def, zero_add, one_mul]; ring
      rw [← sub_neg, hid]
      exact mul_neg_of_neg_of_pos (by linarith) hsin_pos

/-- Lower winding bound for `κ < 0`: if `λ < 1/2 - κ - a`, then `w_{-λ} ≥ 0`. -/
theorem theta_winding_ge_zero_neg {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : κ < 0) (hlam : lam < 1 / 2 - κ - a) :
    0 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) := by
  have h := windingNumber_ge_succ_of_limUnder_lt_nPlus (a := a) (E := E) (κ := κ)
    ha hκ.ne (-1) hlam fun l hl ↦ ?_
  · omega
  · have hlim_le := limUnder_le_of_linear_upper_barrier (a := a) (E := E) (κ := κ) (lam := l)
      (c := Real.pi) (b := 1) (L_top := Real.pi + (1 : ℝ) * Real.pi) ha hκ.ne
      (by
        rw [thetaSlope_neg a hκ]
        have h1 : 0 < 1 / 2 - κ := by linarith
        rw [div_lt_iff₀ h1]; linarith)
      (thetaSMinus_neg hκ (-l)).symm
      ((tendsto_const_nhds (x := Real.pi)).add (tendsto_thetaOfTau_atTop.const_mul 1))
      (fun θ hθ ↦ ?_)
    · rw [thetaNPlus_neg hκ]
      push_cast
      linarith [Real.pi_pos]
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h1 : 2 * a * Real.cos θ ^ 2 ≤ 2 * a := by
        nlinarith [sq_nonneg (Real.cos θ), Real.cos_sq_le_one θ]
      have h2 : -2 * a * E * Real.sin θ ^ 2 ≤ 0 := by
        have hnn := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * a) hE.1) (sq_nonneg (Real.sin θ))
        linarith
      have hid : thetaFieldRHS a E κ l θ (Real.pi + 1 * θ) - 1 * Real.sin θ =
          (2 * a * Real.cos θ ^ 2 + (-2 * a * E * Real.sin θ ^ 2) + 2 * κ + 2 * l - 1) *
            Real.sin θ := by
        rw [thetaFieldRHS_def, one_mul, sin_pi_add_eq, cos_pi_add_eq]; ring
      rw [← sub_neg, hid]
      exact mul_neg_of_neg_of_pos (by linarith) hsin_pos

/-- Upper winding bound for `κ > 0` and `N ≤ -1`: if `λ > -(2N + 1)(1/2 + κ) + 2a`, then
`w_{-λ} ≤ N`. -/
theorem theta_winding_le_neg_pos {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) {N : ℤ} (hN : N ≤ -1)
    (hlam : -(2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a < lam) :
    windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) ≤ N := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne'
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne'
  rw [windingNumber_le_iff hreg hx heq hhet (mem_thetaFlow_I a E κ (-lam)) N]
  let k : ℕ := (-2 * N - 1).toNat
  have hk_real : (k : ℝ) = -(2 * (N : ℝ) + 1) := by
    have hk_int : ((-2 * N - 1).toNat : ℤ) = -2 * N - 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (k : ℝ) = ((-2 * N - 1 : ℤ) : ℝ) := by exact_mod_cast hk_int
    rw [h1]; push_cast; ring
  have hlam' : (k : ℝ) * (1 / 2 + κ) + 2 * a < lam := by rw [hk_real]; exact hlam
  have hlim_ge := limUnder_ge_of_linear_lower_barrier (a := a) (E := E) (κ := κ) (lam := lam)
    (c := 0) (b := (k : ℝ)) (L_top := (0 : ℝ) + (k : ℝ) * Real.pi) ha hκ.ne'
    (by
      rw [thetaSlope_pos a hκ]
      have h1 : 0 < 1 / 2 + κ := by linarith
      rw [lt_div_iff₀ h1]
      linarith)
    (thetaSMinus_pos hκ (-lam)).symm
    ((tendsto_const_nhds (x := (0 : ℝ))).add (tendsto_thetaOfTau_atTop.const_mul (k : ℝ)))
    (fun θ hθ ↦ ?_)
  · rw [thetaSPlus_pos hκ]
    have hL_eq : (0 : ℝ) + (k : ℝ) * Real.pi = -Real.pi - 2 * Real.pi * (N : ℝ) := by
      rw [hk_real]; ring
    linarith
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hosc := (abs_le.mp (abs_thetaFieldRHS_osc_le ha hE hθ ((k : ℝ) * θ))).1
    have hsin_k : |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
      simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le k θ
    have hκ_term : 2 * κ * Real.sin ((k : ℝ) * θ) ≤ 2 * κ * ((k : ℝ) * Real.sin θ) := by
      nlinarith [(abs_le.mp hsin_k).2]
    have hlam_term : ((k : ℝ) * (1 + 2 * κ) + 4 * a) * Real.sin θ < 2 * lam * Real.sin θ :=
      mul_lt_mul_of_pos_right (by linarith) hsin_pos
    rw [zero_add, thetaFieldRHS_def]
    linarith

/-- Upper winding bound for `κ < 0` and `N ≤ -1`: if `λ > -(2N + 1)(1/2 - κ) + 2a`, then
`w_{-λ} ≤ N`. -/
theorem theta_winding_le_neg_neg {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : κ < 0) {N : ℤ} (hN : N ≤ -1)
    (hlam : -(2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a < lam) :
    windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) ≤ N := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne
  rw [windingNumber_le_iff hreg hx heq hhet (mem_thetaFlow_I a E κ (-lam)) N]
  let k : ℕ := (-2 * N - 1).toNat
  have hk_real : (k : ℝ) = -(2 * (N : ℝ) + 1) := by
    have hk_int : ((-2 * N - 1).toNat : ℤ) = -2 * N - 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (k : ℝ) = ((-2 * N - 1 : ℤ) : ℝ) := by exact_mod_cast hk_int
    rw [h1]; push_cast; ring
  have hlam' : (k : ℝ) * (1 / 2 - κ) + 2 * a < lam := by rw [hk_real]; exact hlam
  have hlim_ge := limUnder_ge_of_linear_lower_barrier (a := a) (E := E) (κ := κ) (lam := lam)
    (c := Real.pi) (b := (k : ℝ)) (L_top := Real.pi + (k : ℝ) * Real.pi) ha hκ.ne
    (by
      rw [thetaSlope_neg a hκ]
      have h1 : 0 < 1 / 2 - κ := by linarith
      rw [lt_div_iff₀ h1]
      linarith)
    (thetaSMinus_neg hκ (-lam)).symm
    ((tendsto_const_nhds (x := Real.pi)).add (tendsto_thetaOfTau_atTop.const_mul (k : ℝ)))
    (fun θ hθ ↦ ?_)
  · rw [thetaSPlus_neg hκ]
    have hL_eq : Real.pi + (k : ℝ) * Real.pi = -2 * Real.pi * (N : ℝ) := by
      rw [hk_real]; ring
    linarith
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hosc := (abs_le.mp (abs_thetaFieldRHS_osc_le ha hE hθ (Real.pi + (k : ℝ) * θ))).1
    have hsin_k : |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
      simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le k θ
    have hκ_term : 2 * κ * Real.sin (Real.pi + (k : ℝ) * θ) ≤
        -2 * κ * ((k : ℝ) * Real.sin θ) := by
      rw [sin_pi_add_eq]
      nlinarith [(abs_le.mp hsin_k).2]
    have hlam_term : ((k : ℝ) * (1 - 2 * κ) + 4 * a) * Real.sin θ < 2 * lam * Real.sin θ :=
      mul_lt_mul_of_pos_right (by linarith) hsin_pos
    rw [thetaFieldRHS_def]
    linarith

/-- Existence, uniqueness, monotonicity, and spectral-interval bounds for `Θ`-saddle connectors
with negative winding number `N ≤ -1`. -/
theorem exists_unique_theta_connector_neg {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) :
    (∀ (N : ℤ), N ≤ -1 → ∃! lam_N : ℝ,
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam_N) N) ∧
    (∀ (N : ℤ), N ≤ -1 → ∀ {lam_N : ℝ},
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam_N) N →
      (0 < κ → (2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a ≤ -lam_N ∧
        -lam_N ≤ -1 / 2 - κ + a) ∧
      (κ < 0 → (2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a ≤ -lam_N ∧
        -lam_N ≤ -1 / 2 + κ + a)) ∧
    (∀ (N : ℤ), N ≤ -1 → ∀ {lam_N lam_succ : ℝ},
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam_N) N →
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam_succ) (N + 1) →
      lam_succ ≤ lam_N) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hflow := thetaFlow_hasRightwardFlow a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  have hex_eps : ∀ (N : ℤ), N ≤ -1 → ∀ (ε : ℝ), 0 < ε →
      ∃ lam_ε : ℝ,
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam_ε) N ∧
        (0 < κ → (2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a - ε ≤ -lam_ε ∧
          -lam_ε ≤ -1 / 2 - κ + a + ε) ∧
        (κ < 0 → (2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a - ε ≤ -lam_ε ∧
          -lam_ε ≤ -1 / 2 + κ + a + ε) := by
    intro N hN ε hε
    have hN_le : 2 * (N : ℝ) + 1 ≤ -1 := by
      have : (N : ℝ) ≤ -1 := by exact_mod_cast hN
      linarith
    rcases hκ.lt_or_gt with hneg | hpos
    · set muL : ℝ := (2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a - ε
      set muR : ℝ := -1 / 2 + κ + a + ε
      have hmu_lt : muL < muR := by
        dsimp [muL, muR]
        nlinarith
      have hwL :
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muL ≤ N := by
        have h1 := theta_winding_le_neg_neg (a := a) (E := E) (κ := κ) (lam := -muL) ha hE hneg hN
          (by dsimp [muL]; linarith)
        rwa [neg_neg] at h1
      have hwR : N + 1 ≤
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muR := by
        have h1 := theta_winding_ge_zero_neg (a := a) (E := E) (κ := κ) (lam := -muR) ha hE hneg
          (by dsimp [muR]; linarith)
        rw [neg_neg] at h1
        omega
      obtain ⟨μ, hμ_mem, hconn, _⟩ := prop_saddles_conn hreg hflow hx heq hmono hhet N
        (mem_thetaFlow_I a E κ muL) (mem_thetaFlow_I a E κ muR) hmu_lt hwL hwR
      refine ⟨-μ, by simpa using hconn, fun hp ↦ absurd hp (not_lt.mpr hneg.le), fun _ ↦ ?_⟩
      rw [neg_neg]
      exact ⟨hμ_mem.1, hμ_mem.2.le⟩
    · set muL : ℝ := (2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a - ε
      set muR : ℝ := -1 / 2 - κ + a + ε
      have hmu_lt : muL < muR := by
        dsimp [muL, muR]
        nlinarith
      have hwL :
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muL ≤ N := by
        have h1 := theta_winding_le_neg_pos (a := a) (E := E) (κ := κ) (lam := -muL) ha hE hpos hN
          (by dsimp [muL]; linarith)
        rwa [neg_neg] at h1
      have hwR : N + 1 ≤
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muR := by
        have h1 := theta_winding_ge_zero_pos (a := a) (E := E) (κ := κ) (lam := -muR) ha hE hpos
          (by dsimp [muR]; linarith)
        rw [neg_neg] at h1
        omega
      obtain ⟨μ, hμ_mem, hconn, _⟩ := prop_saddles_conn hreg hflow hx heq hmono hhet N
        (mem_thetaFlow_I a E κ muL) (mem_thetaFlow_I a E κ muR) hmu_lt hwL hwR
      refine ⟨-μ, by simpa using hconn, fun _ ↦ ?_, fun hn ↦ absurd hn (not_lt.mpr hpos.le)⟩
      rw [neg_neg]
      exact ⟨hμ_mem.1, hμ_mem.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    obtain ⟨lam₁, hconn₁, _, _⟩ := hex_eps N hN 1 one_pos
    exact ⟨lam₁, hconn₁, fun lam' hconn' ↦ unique_theta_saddle_connector hκ hconn' hconn₁⟩
  · intro N hN lam_N hconn
    refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun hneg ↦ ⟨?_, ?_⟩⟩
    · by_contra hnot
      obtain ⟨l, hc, hb, _⟩ :=
        hex_eps N hN (((2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a - -lam_N) / 2) (by linarith)
      linarith [(hb hpos).1, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, hb, _⟩ := hex_eps N hN ((-lam_N - (-1 / 2 - κ + a)) / 2) (by linarith)
      linarith [(hb hpos).2, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, _, hb⟩ :=
        hex_eps N hN (((2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a - -lam_N) / 2) (by linarith)
      linarith [(hb hneg).1, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, _, hb⟩ := hex_eps N hN ((-lam_N - (-1 / 2 + κ + a)) / 2) (by linarith)
      linarith [(hb hneg).2, unique_theta_saddle_connector hκ hconn hc]
  · intro N _ lam_N lam_succ hconnN hconnS
    have hwN := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lam_N)) hconnN
    have hwS := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lam_succ)) hconnS
    by_contra hnot
    have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
      (mem_thetaFlow_I a E κ (-lam_succ)) (mem_thetaFlow_I a E κ (-lam_N)) (by linarith)
    omega

/-! ### 2. Canonical Eigenvalue Selector `thetaConnectorLam` -/

/-- Canonical eigenvalue `λ_N(E)` of the unique `Θ`-system saddles connector with winding number
`N : ℤ`. -/
def thetaConnectorLam (a E κ : ℝ) (N : ℤ) : ℝ :=
  sInf {lam : ℝ |
    IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam) N}

lemma thetaConnectorLam_def (a E κ : ℝ) (N : ℤ) :
    thetaConnectorLam a E κ N =
      sInf {lam : ℝ | IsSaddlesConnector (thetaFlow a E κ) thetaOfTau
        (thetaSMinus κ) (thetaSPlus κ) (-lam) N} := by
  rfl

/-- Any `λ` admitting a `Θ`-system saddles connector of winding number `N` equals
`thetaConnectorLam a E κ N`. -/
theorem thetaConnectorLam_unique {a E κ lam : ℝ} (hκ : κ ≠ 0) {N : ℤ}
    (hconn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) N) :
    lam = thetaConnectorLam a E κ N := by
  rw [thetaConnectorLam_def]
  have hset : {lam' : ℝ |
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam') N} =
      {lam} := by
    ext lam'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h' ↦ unique_theta_saddle_connector hκ h' hconn, fun heq ↦ heq ▸ hconn⟩
  rw [hset, csInf_singleton]

/-- For `a > 0`, `E ∈ [0, 1]`, `κ ≠ 0`, and any `N : ℤ`, `thetaConnectorLam a E κ N` is a `Θ`-system
saddles connector of winding number `N`. -/
theorem thetaConnectorLam_isSaddlesConnector {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) (N : ℤ) :
    IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-thetaConnectorLam a E κ N) N := by
  by_cases hN : 0 ≤ N
  · lift N to ℕ using hN
    obtain ⟨lam, hconn, _⟩ := (exists_unique_theta_connector_nonneg ha hE hκ).1 N
    rwa [← thetaConnectorLam_unique hκ hconn]
  · obtain ⟨lam, hconn, _⟩ :=
      (exists_unique_theta_connector_neg ha hE hκ).1 N (by omega)
    rwa [← thetaConnectorLam_unique hκ hconn]

/-- Equivalence characterizing `thetaConnectorLam a E κ N` as the unique `Θ`-connector parameter
of winding number `N`. -/
theorem thetaConnectorLam_eq_iff {a E κ lam : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) (N : ℤ) :
    IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam) N ↔
      lam = thetaConnectorLam a E κ N := by
  refine ⟨fun hconn ↦ thetaConnectorLam_unique hκ hconn, ?_⟩
  rintro rfl
  exact thetaConnectorLam_isSaddlesConnector ha hE hκ N

/-- Spectral-interval bounds for `thetaConnectorLam a E κ N` when `N ≥ 0` (Theorem 3.12, with the
repaired bound `1/2 - κ ≤ -λ_N` for `κ < 0`). -/
theorem thetaConnectorLam_bounds_nonneg {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) {N : ℤ} (hN : 0 ≤ N) :
    (0 < κ → 1 / 2 + κ - a ≤ -thetaConnectorLam a E κ N ∧
      -thetaConnectorLam a E κ N ≤ (2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a) ∧
    (κ < 0 → 1 / 2 - κ ≤ -thetaConnectorLam a E κ N ∧
      -thetaConnectorLam a E κ N ≤ (2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a) := by
  lift N to ℕ using hN
  exact (exists_unique_theta_connector_nonneg ha hE hκ).2.1 N
    (thetaConnectorLam_isSaddlesConnector ha hE hκ N)

/-- Spectral-interval bounds for `thetaConnectorLam a E κ N` when `N ≤ -1` (Theorem 3.15). -/
theorem thetaConnectorLam_bounds_neg {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) {N : ℤ} (hN : N ≤ -1) :
    (0 < κ → (2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a ≤ -thetaConnectorLam a E κ N ∧
      -thetaConnectorLam a E κ N ≤ -1 / 2 - κ + a) ∧
    (κ < 0 → (2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a ≤ -thetaConnectorLam a E κ N ∧
      -thetaConnectorLam a E κ N ≤ -1 / 2 + κ + a) :=
  (exists_unique_theta_connector_neg ha hE hκ).2.1 N hN
    (thetaConnectorLam_isSaddlesConnector ha hE hκ N)

/-- Strict monotonicity in winding number: `λ_{N + 1}(E) < λ_N(E)` for every `N : ℤ`. -/
theorem thetaConnectorLam_succ_lt {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) (N : ℤ) :
    thetaConnectorLam a E κ (N + 1) < thetaConnectorLam a E κ N := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  set lN := thetaConnectorLam a E κ N
  set lS := thetaConnectorLam a E κ (N + 1)
  have hcN := thetaConnectorLam_isSaddlesConnector ha hE hκ N
  have hcS := thetaConnectorLam_isSaddlesConnector ha hE hκ (N + 1)
  have hle : lS ≤ lN := by
    have hwN := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lN)) hcN
    have hwS := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lS)) hcS
    by_contra hnot
    have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
      (mem_thetaFlow_I a E κ (-lS)) (mem_thetaFlow_I a E κ (-lN)) (by linarith)
    omega
  refine lt_of_le_of_ne hle fun heq_l ↦ ?_
  have htopN := (isSaddlesConnector_iff_tendsto_top hreg hx heq
    (mem_thetaFlow_I a E κ (-lN)) N).mp hcN
  have htopS := (isSaddlesConnector_iff_tendsto_top hreg hx heq
    (mem_thetaFlow_I a E κ (-lS)) (N + 1)).mp hcS
  change Tendsto (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lS))
    atTop (𝓝 (thetaSPlus κ (-lS) - 2 * Real.pi * ((N + 1 : ℤ) : ℝ))) at htopS
  rw [heq_l] at htopS
  have hlim_eq := tendsto_nhds_unique htopN htopS
  rw [thetaSPlus_def] at hlim_eq
  push_cast at hlim_eq
  linarith [Real.pi_pos]

/-- Strict antitone ordering `λ_{N₂}(E) < λ_{N₁}(E)` whenever `N₁ < N₂`. -/
theorem thetaConnectorLam_lt_of_lt_N {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) {N₁ N₂ : ℤ} (hlt : N₁ < N₂) :
    thetaConnectorLam a E κ N₂ < thetaConnectorLam a E κ N₁ := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le (by omega : N₁ + 1 ≤ N₂)
  induction k with
  | zero => simpa using thetaConnectorLam_succ_lt ha hE hκ N₁
  | succ k ih =>
    have hstep := thetaConnectorLam_succ_lt ha hE hκ (N₁ + 1 + (k : ℤ))
    have hprev := ih (by omega)
    have heq : N₁ + 1 + ((k + 1 : ℕ) : ℤ) = N₁ + 1 + (k : ℤ) + 1 := by push_cast; ring
    rw [heq]
    exact hstep.trans hprev

end

end Papers.arxiv_2112_00073
