module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.OddMultiQueue

/-!
# Odd-$N$ Amplitude Ratio, Large-$N$ Decay, and Closed-Form Linear Approximations

Formalizes the amplitude-ratio and large-$N$ decay remark together with the closed-form first-order
Taylor amplitude approximations of Section 3.2 (`deterministic_update_system.tex`, lines 1044–1123)
in Philip Doldo and Jamol Pender, *Queues with Updating Information: Finding the Amplitude of
Oscillations* (`arXiv:2104.13350v1`):

1. **Amplitude ratio and large-$N$ decay (`lines 1044–1046`)**:
   exact ratio $\frac{N+1}{N-1} \frac{U_1 - L_1}{2} = \frac{U_2 - L_2}{2}$, convergence of the
   ratio to $1$ as $N \to \infty$, $O(1/N)$ upper bounds on exact nonnegative solutions of
   `IsOddFourEqSystem`, and $N \to \infty$ decay to $0$.
2. **Derivative evaluation at $0$ and auxiliary display discrepancy (`line 1084`)**:
   `oddLogitGDeriv_zero` vs. `oddLogitGDerivZeroPaper` (`deriv_oddLogitG_zero_ne_paper`).
3. **Closed-form odd-$N$ linear approximations (``–``,
   lines 1057–1123)**:
   `oddLinearApproxDenom`, `oddLinearApproxL1`, `oddLinearApproxU1`, `oddLinearApproxAmp1`,
   `oddLinearApproxL2`, `oddLinearApproxU2`, `oddLinearApproxAmp2`, strict denominator positivity
   `oddLinearApproxDenom_pos`, unique solvability `oddLinearApproxL1_eq_iff` /
   `oddLinearApproxL1_solves`, explicit amplitude identities `oddLinearApproxAmp1_eq` and
   `oddLinearApproxAmp2_eq_mul_amp1`, and $N \to \infty$ decay.

## Main declarations

- Amplitude ratio and exact decay: `Papers.arxiv_2104_13350.odd_amplitude_ratio`,
  `Papers.arxiv_2104_13350.tendsto_odd_amplitude_ratio_atTop`,
  `Papers.arxiv_2104_13350.odd_amplitudes_le_div`,
  `Papers.arxiv_2104_13350.tendsto_odd_exact_amplitude_bounds_atTop`,
  `Papers.arxiv_2104_13350.tendsto_odd_exact_amplitudes_atTop`.
- Derivative at zero: `Papers.arxiv_2104_13350.oddLogitGDeriv_zero`,
  `Papers.arxiv_2104_13350.oddLogitGDerivZeroPaper`,
  `Papers.arxiv_2104_13350.deriv_oddLogitG_zero_ne_paper`.
- Linear amplitude approximations: `Papers.arxiv_2104_13350.oddLinearApproxDenom`,
  `Papers.arxiv_2104_13350.oddLinearApproxL1`,
  `Papers.arxiv_2104_13350.oddLinearApproxU1`,
  `Papers.arxiv_2104_13350.oddLinearApproxAmp1`,
  `Papers.arxiv_2104_13350.oddLinearApproxL2`,
  `Papers.arxiv_2104_13350.oddLinearApproxU2`,
  `Papers.arxiv_2104_13350.oddLinearApproxAmp2`,
  `Papers.arxiv_2104_13350.oddLinearApproxDenom_pos`,
  `Papers.arxiv_2104_13350.oddLinearApproxL1_eq_iff`,
  `Papers.arxiv_2104_13350.oddLinearApproxL1_solves`,
  `Papers.arxiv_2104_13350.oddLinearApproxAmp1_eq`,
  `Papers.arxiv_2104_13350.oddLinearApproxAmp2_eq_mul_amp1`,
  `Papers.arxiv_2104_13350.tendsto_oddLinearApproxAmp1_atTop`,
  `Papers.arxiv_2104_13350.tendsto_oddLinearApproxAmp2_atTop`.

## Source correspondence

`deterministic_update_system.tex`, Section 3.2 (lines 1044–1123):
- Amplitude ratio and $N \to \infty$ decay remark (lines 1044–1046).
- Closed-form odd-$N$ linear amplitude approximations
  (``–``, ``,
  ``, lines 1057–1123).

## Formalization Notes

At `deterministic_update_system.tex:1084`, the auxiliary display for $g'(0)$ prints numerator
factor $-2\theta(N+1)$ in place of the exact derivative factor $-4N\theta$; the theorem's symbolic
formulas in terms of $g$ and $g'$ hold verbatim using `deriv (oddLogitG N (lam / μ) θ)`. See
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-- From the odd-$N$ weighted conservation equations ($N > 1$), the minority-cluster amplitude
$(U_2 - L_2) / 2$ equals $\frac{N+1}{N-1}$ times $(U_1 - L_1) / 2$. -/
theorem odd_amplitude_ratio {N : ℕ} (hN : 1 < N) {ρ L₁ U₁ L₂ U₂ : ℝ}
    (hc1 : (((N : ℝ) + 1) / 2) * U₁ + (((N : ℝ) - 1) / 2) * L₂ = ρ)
    (hc2 : (((N : ℝ) + 1) / 2) * L₁ + (((N : ℝ) - 1) / 2) * U₂ = ρ) :
    (((N : ℝ) + 1) / ((N : ℝ) - 1)) * ((U₁ - L₁) / 2) = (U₂ - L₂) / 2 := by
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]
  field_simp [hNm1_ne]; linarith

private lemma tendsto_linear_nat_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun k : ℕ ↦ a * (k : ℝ) + b) atTop atTop :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha).atTop_add
    (tendsto_const_nhds (x := b))

/-- As $k \to \infty$, the odd-$N$ ($N = 2k + 3$) amplitude ratio $(N + 1) / (N - 1)$ converges
to $1$. -/
theorem tendsto_odd_amplitude_ratio_atTop :
    Tendsto (fun k : ℕ ↦ (((2 * k + 3 : ℕ) : ℝ) + 1) / (((2 * k + 3 : ℕ) : ℝ) - 1))
      atTop (𝓝 1) := by
  have hrew : (fun k : ℕ ↦ (((2 * k + 3 : ℕ) : ℝ) + 1) / (((2 * k + 3 : ℕ) : ℝ) - 1)) =
      fun k : ℕ ↦ 1 + 1 / (1 * (k : ℝ) + 1) := by
    ext k; push_cast
    have hk_ne : 1 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k_ne : 2 * (k : ℝ) + 3 - 1 ≠ 0 := by linarith
    field_simp [hk_ne, h2k_ne]; ring
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_linear_nat_atTop one_pos 1))

/-- Every nonnegative solution $(L_1, U_1, L_2, U_2)$ of `IsOddFourEqSystem` with $N \ge 3$,
$\mu \neq 0$, and $\Delta \neq 0$ satisfies $|(U_1 - L_1) / 2| \le \frac{\lambda/\mu}{N + 1}$ and
$|(U_2 - L_2) / 2| \le \frac{\lambda/\mu}{N - 1}$. -/
theorem odd_amplitudes_le_div {N : ℕ} (hN : 3 ≤ N) {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ}
    (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) (hL₁ : 0 ≤ L₁) (hU₁ : 0 ≤ U₁) (hL₂ : 0 ≤ L₂) (hU₂ : 0 ≤ U₂)
    (hsys : IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂) :
    |(U₁ - L₁) / 2| ≤ (lam / μ) / ((N : ℝ) + 1) ∧
      |(U₂ - L₂) / 2| ≤ (lam / μ) / ((N : ℝ) - 1) := by
  obtain ⟨hc1, hc2⟩ := hsys.weighted_sum (by omega) hμ hΔ
  have hN_ge : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp1 : 0 < (N : ℝ) + 1 := by linarith
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hU₁_ub : U₁ ≤ 2 * ((lam / μ) / ((N : ℝ) + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hNp1]; nlinarith
  have hL₁_ub : L₁ ≤ 2 * ((lam / μ) / ((N : ℝ) + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hNp1]; nlinarith
  have hL₂_ub : L₂ ≤ 2 * ((lam / μ) / ((N : ℝ) - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hNm1]; nlinarith
  have hU₂_ub : U₂ ≤ 2 * ((lam / μ) / ((N : ℝ) - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hNm1]; nlinarith
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Both $O(1/N)$ upper bounds $\frac{\lambda/\mu}{N + 1}$ and $\frac{\lambda/\mu}{N - 1}$ for
odd $N = 2k + 3$ converge to $0$ as $k \to \infty$. -/
theorem tendsto_odd_exact_amplitude_bounds_atTop (lam μ : ℝ) :
    Tendsto (fun k : ℕ ↦ (lam / μ) / (((2 * k + 3 : ℕ) : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (lam / μ) / (((2 * k + 3 : ℕ) : ℝ) - 1)) atTop (𝓝 0) :=
  ⟨tendsto_const_nhds.div_atTop ((tendsto_linear_nat_atTop two_pos 4).congr fun k ↦ by
      push_cast; ring),
    tendsto_const_nhds.div_atTop ((tendsto_linear_nat_atTop two_pos 2).congr fun k ↦ by
      push_cast; ring)⟩

/-- Along any sequence of nonnegative solutions of `IsOddFourEqSystem (2 * k + 3)` with
$\mu \neq 0$ and $\Delta_k \neq 0$, both cluster oscillation amplitudes converge to $0$. -/
theorem tendsto_odd_exact_amplitudes_atTop {lam μ θ : ℝ} (hμ : μ ≠ 0)
    {Δ L₁ U₁ L₂ U₂ : ℕ → ℝ} (hΔ : ∀ k, Δ k ≠ 0)
    (hL₁ : ∀ k, 0 ≤ L₁ k) (hU₁ : ∀ k, 0 ≤ U₁ k)
    (hL₂ : ∀ k, 0 ≤ L₂ k) (hU₂ : ∀ k, 0 ≤ U₂ k)
    (hsys : ∀ k, IsOddFourEqSystem (2 * k + 3) lam μ θ (Δ k) (L₁ k) (U₁ k) (L₂ k) (U₂ k)) :
    Tendsto (fun k : ℕ ↦ (U₁ k - L₁ k) / 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (U₂ k - L₂ k) / 2) atTop (𝓝 0) := by
  obtain ⟨hb1, hb2⟩ := tendsto_odd_exact_amplitude_bounds_atTop lam μ
  exact ⟨squeeze_zero_norm (fun k ↦ (odd_amplitudes_le_div (by omega) hμ (hΔ k)
      (hL₁ k) (hU₁ k) (hL₂ k) (hU₂ k) (hsys k)).1) hb1,
    squeeze_zero_norm (fun k ↦ (odd_amplitudes_le_div (by omega) hμ (hΔ k)
      (hL₁ k) (hU₁ k) (hL₂ k) (hU₂ k) (hsys k)).2) hb2⟩

/-- Evaluation of `oddLogitGDeriv` at $x = 0$ for $N > 1$. -/
theorem oddLogitGDeriv_zero {N : ℕ} (hN : 1 < N) (ρ θ : ℝ) :
    oddLogitGDeriv N ρ θ 0 =
      -4 * (N : ℝ) * θ * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) /
        (((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]
  rw [oddLogitGDeriv_def, show (2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (0 - ρ / (N : ℝ)) =
    -2 * ρ * θ / ((N : ℝ) - 1) by field_simp [hN_ne, hNm1_ne]; ring]

/-- Auxiliary expression printed in the source paper's display for $g'(0)$ with numerator factor
$-2\theta(N+1)$ in place of $-4N\theta$. -/
noncomputable def oddLogitGDerivZeroPaper (N : ℕ) (ρ θ : ℝ) : ℝ :=
  -2 * θ * ((N : ℝ) + 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) /
    (((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))) ^ 2

lemma oddLogitGDerivZeroPaper_def (N : ℕ) (ρ θ : ℝ) :
    oddLogitGDerivZeroPaper N ρ θ =
      -2 * θ * ((N : ℝ) + 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) /
        (((N : ℝ) + 1) + ((N : ℝ) - 1) *
          Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))) ^ 2 := by rfl

/-- For every $N \ge 3$ and $\theta \neq 0$, `deriv (oddLogitG N ρ θ) 0` differs strictly from
`oddLogitGDerivZeroPaper N ρ θ`. -/
theorem deriv_oddLogitG_zero_ne_paper {N : ℕ} (hN : 3 ≤ N) (ρ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    deriv (oddLogitG N ρ θ) 0 ≠ oddLogitGDerivZeroPaper N ρ θ := by
  have hN1 : 1 < N := by omega
  have hN_ge : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [deriv_oddLogitG hN1, oddLogitGDeriv_zero hN1, oddLogitGDerivZeroPaper_def]
  set E := Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))
  have hE_pos : 0 < E := Real.exp_pos _
  have hD_pos : 0 < ((N : ℝ) + 1) + ((N : ℝ) - 1) * E := by
    linarith [mul_pos (show 0 < (N : ℝ) - 1 by linarith) hE_pos]
  intro heq
  have hnum := (div_left_inj₀ (pow_ne_zero 2 hD_pos.ne')).mp heq
  have hfac : -2 * ((N : ℝ) - 1) * θ * E = 0 := by linear_combination hnum
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hθ) hE_pos.ne' hfac

/-- Denominator $1 - a^2 - ab g'(0) - g'(b g(0))(ab + b^2 g'(0))$ of the odd-$N$ linear
approximation for $L_1$. -/
noncomputable def oddLinearApproxDenom (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
  let g := oddLogitG N ρ θ; let g' := deriv g
  1 - a ^ 2 - a * b * g' 0 - g' (b * g 0) * (a * b + b ^ 2 * g' 0)

lemma oddLinearApproxDenom_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxDenom N lam μ θ Δ =
      let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
      let g := oddLogitG N ρ θ; let g' := deriv g
      1 - a ^ 2 - a * b * g' 0 - g' (b * g 0) * (a * b + b ^ 2 * g' 0) := by rfl

/-- First-order Taylor approximation $L_1^{(1)}$ for the majority-cluster lower queue length. -/
noncomputable def oddLinearApproxL1 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
  let g := oddLogitG N ρ θ
  (a * b * g 0 + b * g (b * g 0)) / oddLinearApproxDenom N lam μ θ Δ

lemma oddLinearApproxL1_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxL1 N lam μ θ Δ =
      let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
      let g := oddLogitG N ρ θ
      (a * b * g 0 + b * g (b * g 0)) / oddLinearApproxDenom N lam μ θ Δ := by rfl

/-- First-order Taylor approximation $U_1^{(1)} = a L_1^{(1)} + b g(L_1^{(1)})$ for the
majority-cluster upper queue length. -/
noncomputable def oddLinearApproxU1 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
  let L₁ := oddLinearApproxL1 N lam μ θ Δ
  a * L₁ + b * oddLogitG N ρ θ L₁

lemma oddLinearApproxU1_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxU1 N lam μ θ Δ =
      let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
      let L₁ := oddLinearApproxL1 N lam μ θ Δ
      a * L₁ + b * oddLogitG N ρ θ L₁ := by rfl

/-- First-order linear approximation $A_1^{(1)} = (U_1^{(1)} - L_1^{(1)}) / 2$ for the
majority-cluster oscillation amplitude. -/
noncomputable def oddLinearApproxAmp1 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  (oddLinearApproxU1 N lam μ θ Δ - oddLinearApproxL1 N lam μ θ Δ) / 2

lemma oddLinearApproxAmp1_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxAmp1 N lam μ θ Δ =
      (oddLinearApproxU1 N lam μ θ Δ - oddLinearApproxL1 N lam μ θ Δ) / 2 := by rfl

/-- First-order Taylor approximation $L_2^{(1)} = \frac{2\rho}{N - 1} - \frac{N + 1}{N - 1}
U_1^{(1)}$ for the minority-cluster lower queue length. -/
noncomputable def oddLinearApproxL2 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  2 * (lam / μ) / ((N : ℝ) - 1) -
    (((N : ℝ) + 1) / ((N : ℝ) - 1)) * oddLinearApproxU1 N lam μ θ Δ

lemma oddLinearApproxL2_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxL2 N lam μ θ Δ = 2 * (lam / μ) / ((N : ℝ) - 1) -
      (((N : ℝ) + 1) / ((N : ℝ) - 1)) * oddLinearApproxU1 N lam μ θ Δ := by rfl

/-- First-order Taylor approximation $U_2^{(1)} = \frac{2\rho}{N - 1} - \frac{N + 1}{N - 1}
L_1^{(1)}$ for the minority-cluster upper queue length. -/
noncomputable def oddLinearApproxU2 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  2 * (lam / μ) / ((N : ℝ) - 1) -
    (((N : ℝ) + 1) / ((N : ℝ) - 1)) * oddLinearApproxL1 N lam μ θ Δ

lemma oddLinearApproxU2_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxU2 N lam μ θ Δ = 2 * (lam / μ) / ((N : ℝ) - 1) -
      (((N : ℝ) + 1) / ((N : ℝ) - 1)) * oddLinearApproxL1 N lam μ θ Δ := by rfl

/-- First-order linear approximation $A_2^{(1)} = (U_2^{(1)} - L_2^{(1)}) / 2$ for the
minority-cluster oscillation amplitude. -/
noncomputable def oddLinearApproxAmp2 (N : ℕ) (lam μ θ Δ : ℝ) : ℝ :=
  (oddLinearApproxU2 N lam μ θ Δ - oddLinearApproxL2 N lam μ θ Δ) / 2

lemma oddLinearApproxAmp2_def (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxAmp2 N lam μ θ Δ =
      (oddLinearApproxU2 N lam μ θ Δ - oddLinearApproxL2 N lam μ θ Δ) / 2 := by rfl

private lemma oddLinearApproxDenom_factor (N : ℕ) (lam μ θ Δ : ℝ) :
    let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
    let g := oddLogitG N ρ θ; let p := -ρ * deriv g 0; let q := -ρ * deriv g (b * g 0)
    oddLinearApproxDenom N lam μ θ Δ = (1 - a) * ((1 - p * q) + a * (1 + p) * (1 + q)) := by
  dsimp only [oddLinearApproxDenom]; ring

private lemma neg_rho_mul_deriv_oddLogitG_bounds {N : ℕ} (hN : 3 ≤ N)
    {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    let z := 2 * ρ * θ / ((N : ℝ) - 1); let g := oddLogitG N ρ θ
    (0 ≤ -ρ * deriv g 0 ∧ -ρ * deriv g 0 ≤ 2 * z * Real.exp (-z)) ∧
      ∀ x : ℝ, 0 ≤ -ρ * deriv g x ∧ -ρ * deriv g x ≤ z / 2 := by
  have hN1 : 1 < N := by omega
  have hN_ge : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNm1_pos : 0 < (N : ℝ) - 1 := by linarith
  set z : ℝ := 2 * ρ * θ / ((N : ℝ) - 1)
  have hz_nn : 0 ≤ z := div_nonneg (by positivity) hNm1_pos.le
  have h4Nρθ : 4 * (N : ℝ) * ρ * θ = 2 * (N : ℝ) * ((N : ℝ) - 1) * z := by
    dsimp [z]; field_simp [hNm1_pos.ne']; ring
  have heq : ∀ x : ℝ, -ρ * deriv (oddLogitG N ρ θ) x =
      let E := Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))
      2 * (N : ℝ) * ((N : ℝ) - 1) * z * E / (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 := fun x ↦ by
    rw [deriv_oddLogitG hN1, oddLogitGDeriv_def, ← mul_div_assoc]
    set E := Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))
    congr 1; calc -ρ * (-4 * (N : ℝ) * θ * E)
      _ = (4 * (N : ℝ) * ρ * θ) * E := by ring
      _ = 2 * (N : ℝ) * ((N : ℝ) - 1) * z * E := by rw [h4Nρθ]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [heq 0]
    have harg : (2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (0 - ρ / (N : ℝ)) = -z := by
      have hN_ne : (N : ℝ) ≠ 0 := by linarith
      dsimp [z]; field_simp [hN_ne, hNm1_pos.ne']; ring
    dsimp only; rw [harg]
    set E := Real.exp (-z); have hE_pos : 0 < E := Real.exp_pos _
    have hden_pos : 0 < (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 := by positivity
    refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_iff₀ hden_pos).mpr ?_⟩
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 := by
      nlinarith [mul_pos hNm1_pos hE_pos]
    calc 2 * (N : ℝ) * ((N : ℝ) - 1) * z * E
      _ ≤ (2 * z * E) * ((N : ℝ) + 1) ^ 2 := by
          nlinarith [show (N : ℝ) * ((N : ℝ) - 1) ≤ ((N : ℝ) + 1) ^ 2 by nlinarith,
            show 0 ≤ 2 * z * E by positivity]
      _ ≤ 2 * z * E * (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  · rw [heq x]; dsimp only
    set E := Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))
    have hE_pos : 0 < E := Real.exp_pos _
    have hden_pos : 0 < (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 := by positivity
    refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_iff₀ hden_pos).mpr ?_⟩
    have hamgm : 4 * ((N : ℝ) + 1) * ((N : ℝ) - 1) * E ≤
        (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 := by
      nlinarith [sq_nonneg (((N : ℝ) + 1) - ((N : ℝ) - 1) * E)]
    calc 2 * (N : ℝ) * ((N : ℝ) - 1) * z * E
      _ ≤ (z / 2) * (4 * ((N : ℝ) + 1) * ((N : ℝ) - 1) * E) := by
          have : 0 ≤ ((N : ℝ) - 1) * z * E := by positivity
          nlinarith
      _ ≤ (z / 2) * (((N : ℝ) + 1) + ((N : ℝ) - 1) * E) ^ 2 :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)

/-- For $N \ge 3$, $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, and $\Delta > 0$, the denominator
`oddLinearApproxDenom N lam μ θ Δ` is strictly positive. -/
theorem oddLinearApproxDenom_pos {N : ℕ} (hN : 3 ≤ N) {lam μ θ Δ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    0 < oddLinearApproxDenom N lam μ θ Δ := by
  have hρ : 0 ≤ lam / μ := div_nonneg hlam hμ.le
  obtain ⟨⟨hp0, hp_ub⟩, hq_all⟩ := neg_rho_mul_deriv_oddLogitG_bounds hN hρ hθ
  set ρ := lam / μ; set a := Real.exp (-μ * Δ); set b := ρ * (1 - a)
  set g := oddLogitG N ρ θ; set z := 2 * ρ * θ / ((N : ℝ) - 1)
  obtain ⟨hq0, hq_ub⟩ := hq_all (b * g 0)
  set p := -ρ * deriv g 0; set q := -ρ * deriv g (b * g 0)
  rw [oddLinearApproxDenom_factor]
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hz_nn : 0 ≤ z := div_nonneg (by positivity)
    (by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN])
  have hsum4 := Real.sum_le_exp_of_nonneg hz_nn 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, div_one, pow_zero, pow_one, zero_add] at hsum4
  have hz2_lt_exp : z ^ 2 < Real.exp z := by
    have hpoly : z ^ 2 < 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
      nlinarith [sq_nonneg (2 * z - 3), mul_nonneg hz_nn (sq_nonneg (2 * z - 3))]
    linarith [show 1 + z + z ^ 2 / ((2 : ℕ) : ℝ) + z ^ 3 / ((6 : ℕ) : ℝ) ≤ Real.exp z by
      simpa [Nat.cast_ofNat] using hsum4]
  have hpq_lt1 : p * q < 1 := by
    calc p * q
      _ ≤ (2 * z * Real.exp (-z)) * (z / 2) := mul_le_mul hp_ub hq_ub hq0 (by positivity)
      _ = z ^ 2 * Real.exp (-z) := by ring
      _ < Real.exp z * Real.exp (-z) := mul_lt_mul_of_pos_right hz2_lt_exp (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact mul_pos (sub_pos.mpr ha_lt1) (by linarith [show 0 < a * (1 + p) * (1 + q) by positivity])

/-- Exact equivalence ($N \ge 3$, $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, $\Delta > 0$) between
`oddLinearApproxL1` and the first-order linearized majority-cluster fixed-point equation. -/
theorem oddLinearApproxL1_eq_iff {N : ℕ} (hN : 3 ≤ N) {lam μ θ Δ L₁ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
    let g := oddLogitG N ρ θ; let g' := deriv g
    L₁ = oddLinearApproxL1 N lam μ θ Δ ↔
      L₁ = a ^ 2 * L₁ + a * b * (g 0 + g' 0 * L₁) +
        b * (g (b * g 0) + g' (b * g 0) * (a + b * g' 0) * L₁) := by
  intro ρ a b g g'
  have hden_ne := (oddLinearApproxDenom_pos hN hlam hμ hθ hΔ).ne'
  have hdef : oddLinearApproxL1 N lam μ θ Δ =
      (a * b * g 0 + b * g (b * g 0)) / oddLinearApproxDenom N lam μ θ Δ := rfl
  rw [hdef, eq_div_iff hden_ne]
  dsimp only [oddLinearApproxDenom]
  constructor <;> intro h <;> linear_combination h

/-- For $N \ge 3$, $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, and $\Delta > 0$,
`oddLinearApproxL1` solves the first-order linearized majority-cluster fixed-point equation. -/
theorem oddLinearApproxL1_solves {N : ℕ} (hN : 3 ≤ N) {lam μ θ Δ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
    let g := oddLogitG N ρ θ; let g' := deriv g; let L₁ := oddLinearApproxL1 N lam μ θ Δ
    L₁ = a ^ 2 * L₁ + a * b * (g 0 + g' 0 * L₁) +
      b * (g (b * g 0) + g' (b * g 0) * (a + b * g' 0) * L₁) :=
  (oddLinearApproxL1_eq_iff hN hlam hμ hθ hΔ).mp rfl

/-- Explicit formula $A_1^{(1)} = \frac{(a - 1) L_1^{(1)} + b g(L_1^{(1)})}{2}$ for the odd-$N$
majority-cluster linear amplitude approximation. -/
theorem oddLinearApproxAmp1_eq (N : ℕ) (lam μ θ Δ : ℝ) :
    let ρ := lam / μ; let a := Real.exp (-μ * Δ); let b := ρ * (1 - Real.exp (-μ * Δ))
    let L₁ := oddLinearApproxL1 N lam μ θ Δ
    oddLinearApproxAmp1 N lam μ θ Δ = ((a - 1) * L₁ + b * oddLogitG N ρ θ L₁) / 2 := by
  rw [oddLinearApproxAmp1_def, oddLinearApproxU1_def]; ring

/-- Exact scaling relation $A_2^{(1)} = \frac{N + 1}{N - 1} A_1^{(1)}$ between the minority- and
majority-cluster linear amplitude approximations. -/
theorem oddLinearApproxAmp2_eq_mul_amp1 (N : ℕ) (lam μ θ Δ : ℝ) :
    oddLinearApproxAmp2 N lam μ θ Δ =
      (((N : ℝ) + 1) / ((N : ℝ) - 1)) * oddLinearApproxAmp1 N lam μ θ Δ := by
  rw [oddLinearApproxAmp2_def, oddLinearApproxL2_def, oddLinearApproxU2_def,
    oddLinearApproxAmp1_def]; ring

/-- For $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, and $\Delta_0 \le \Delta_k$ ($\Delta_0 > 0$),
the odd-$N$ ($N = 2k + 3$) majority-cluster linear amplitude approximation $A_1^{(1)}$ tends to
$0$ as $k \to \infty$. -/
theorem tendsto_oddLinearApproxAmp1_atTop {lam μ θ Δ₀ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ₀ : 0 < Δ₀) {Δ : ℕ → ℝ} (hΔ : ∀ k, Δ₀ ≤ Δ k) :
    Tendsto (fun k : ℕ ↦ oddLinearApproxAmp1 (2 * k + 3) lam μ θ (Δ k)) atTop (𝓝 0) := by
  set ρ : ℝ := lam / μ; have hρ : 0 ≤ ρ := div_nonneg hlam hμ.le
  set a₀ : ℝ := Real.exp (-μ * Δ₀); have ha₀_lt1 : a₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set z : ℕ → ℝ := fun k ↦ 2 * ρ * θ / (((2 * k + 3 : ℕ) : ℝ) - 1)
  have hz_small : ∀ᶠ k in atTop, z k < 1 / 2 :=
    (tendsto_const_nhds.div_atTop ((tendsto_linear_nat_atTop two_pos 2).congr fun k ↦ by
      push_cast; ring)).eventually (gt_mem_nhds (by positivity))
  set invN : ℕ → ℝ := fun k ↦ 1 / (((2 * k + 3 : ℕ) : ℝ) + 1)
  have hinvN_tendsto : Tendsto invN atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_linear_nat_atTop two_pos 4).congr fun k ↦ by
      push_cast; ring)
  set C : ℝ := (4 * ρ / ((3 / 4) * (1 - a₀)) + 2 * ρ) / 2
  have hbound : ∀ᶠ k in atTop,
      ‖oddLinearApproxAmp1 (2 * k + 3) lam μ θ (Δ k)‖ ≤ C * invN k := by
    filter_upwards [hz_small] with k hzk
    have hNk : 3 ≤ 2 * k + 3 := by omega
    have hNk1 : 1 < 2 * k + 3 := by omega
    set ak := Real.exp (-μ * Δ k); set bk := ρ * (1 - ak); set gk := oddLogitG (2 * k + 3) ρ θ
    have hak_pos : 0 < ak := Real.exp_pos _
    have hak_le_a₀ : ak ≤ a₀ := Real.exp_le_exp.mpr (by nlinarith [hΔ k])
    have hak_lt1 : ak < 1 := hak_le_a₀.trans_lt ha₀_lt1
    have hbk_nn : 0 ≤ bk := mul_nonneg hρ (by linarith)
    have hbk_le : bk ≤ ρ := by dsimp [bk]; nlinarith
    obtain ⟨⟨hp0, hp_ub⟩, hq_all⟩ := neg_rho_mul_deriv_oddLogitG_bounds hNk hρ hθ
    obtain ⟨hq0, hq_ub⟩ := hq_all (bk * gk 0)
    have hzk_nn : 0 ≤ z k := div_nonneg (by positivity)
      (by linarith [show (3 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) by exact_mod_cast hNk])
    have hp_le1 : -ρ * deriv gk 0 ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (show -z k ≤ 0 by linarith))
        (show 0 ≤ 2 * z k by positivity), hp_ub]
    have hpq_le : (-ρ * deriv gk 0) * (-ρ * deriv gk (bk * gk 0)) ≤ 1 / 4 := by
      nlinarith [mul_le_mul hp_le1 (show -ρ * deriv gk (bk * gk 0) ≤ 1 / 4 by linarith)
        hq0 zero_le_one]
    have hden_pos : 0 < (3 / 4) * (1 - a₀) := by linarith
    have hden_ge : (3 / 4) * (1 - a₀) ≤ oddLinearApproxDenom (2 * k + 3) lam μ θ (Δ k) := by
      rw [oddLinearApproxDenom_factor]
      change (3 / 4) * (1 - a₀) ≤
        (1 - ak) * ((1 - (-ρ * deriv gk 0) * (-ρ * deriv gk (bk * gk 0))) +
          ak * (1 + (-ρ * deriv gk 0)) * (1 + (-ρ * deriv gk (bk * gk 0))))
      have : 0 ≤ ak * (1 + (-ρ * deriv gk 0)) * (1 + (-ρ * deriv gk (bk * gk 0))) := by positivity
      nlinarith
    have hg_pos : ∀ x, 0 < gk x := fun x ↦ oddLogitG_pos hNk1 ρ θ x
    have hg_lt : ∀ x, gk x < 2 * invN k := fun x ↦ by
      dsimp [gk, invN]; rw [mul_one_div]; exact oddLogitG_lt_two_div hNk1 ρ θ x
    have hinvN_pos : 0 < invN k := by dsimp [invN]; positivity
    set L₁k := oddLinearApproxL1 (2 * k + 3) lam μ θ (Δ k)
    have hnum_le : ak * bk * gk 0 + bk * gk (bk * gk 0) ≤ 4 * ρ * invN k := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul hak_lt1.le hbk_le hbk_nn zero_le_one) (hg_pos 0).le
      have h2 := mul_le_mul_of_nonneg_left (hg_lt 0).le (show 0 ≤ 1 * ρ by positivity)
      have h3 := mul_le_mul hbk_le (hg_lt (bk * gk 0)).le (hg_pos (bk * gk 0)).le hρ
      linarith
    have hnum_nn : 0 ≤ ak * bk * gk 0 + bk * gk (bk * gk 0) :=
      add_nonneg (mul_nonneg (mul_nonneg hak_pos.le hbk_nn) (hg_pos 0).le)
        (mul_nonneg hbk_nn (hg_pos _).le)
    have hL₁_nn : 0 ≤ L₁k := div_nonneg hnum_nn (hden_pos.trans_le hden_ge).le
    have hL₁_le : L₁k ≤ (4 * ρ / ((3 / 4) * (1 - a₀))) * invN k := by
      dsimp [L₁k]; rw [oddLinearApproxL1_def, div_le_iff₀ (hden_pos.trans_le hden_ge)]
      calc ak * bk * gk 0 + bk * gk (bk * gk 0)
        _ ≤ 4 * ρ * invN k := hnum_le
        _ = (4 * ρ / ((3 / 4) * (1 - a₀))) * invN k * ((3 / 4) * (1 - a₀)) := by
            field_simp [hden_pos.ne']
        _ ≤ (4 * ρ / ((3 / 4) * (1 - a₀))) * invN k *
              oddLinearApproxDenom (2 * k + 3) lam μ θ (Δ k) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    rw [Real.norm_eq_abs, oddLinearApproxAmp1_eq]
    change |((ak - 1) * L₁k + bk * gk L₁k) / 2| ≤ C * invN k
    have ht1 : |(ak - 1) * L₁k| ≤ L₁k := by
      rw [abs_mul, abs_of_neg (by linarith), abs_of_nonneg hL₁_nn]; nlinarith
    have ht2 : |bk * gk L₁k| ≤ 2 * ρ * invN k := by
      rw [abs_of_nonneg (mul_nonneg hbk_nn (hg_pos L₁k).le)]
      linarith [mul_le_mul hbk_le (hg_lt L₁k).le (hg_pos L₁k).le hρ]
    have htri : |((ak - 1) * L₁k + bk * gk L₁k) / 2| ≤ (|(ak - 1) * L₁k| + |bk * gk L₁k|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
    dsimp [C]; linarith
  exact squeeze_zero_norm' hbound (by simpa using hinvN_tendsto.const_mul C)

/-- For $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$, and $\Delta_0 \le \Delta_k$ ($\Delta_0 > 0$),
the odd-$N$ ($N = 2k + 3$) minority-cluster linear amplitude approximation $A_2^{(1)}$ tends to
$0$ as $k \to \infty$. -/
theorem tendsto_oddLinearApproxAmp2_atTop {lam μ θ Δ₀ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ₀ : 0 < Δ₀) {Δ : ℕ → ℝ} (hΔ : ∀ k, Δ₀ ≤ Δ k) :
    Tendsto (fun k : ℕ ↦ oddLinearApproxAmp2 (2 * k + 3) lam μ θ (Δ k)) atTop (𝓝 0) := by
  simp_rw [oddLinearApproxAmp2_eq_mul_amp1]
  simpa using tendsto_odd_amplitude_ratio_atTop.mul
    (tendsto_oddLinearApproxAmp1_atTop hlam hμ hθ hΔ₀ hΔ)

end Papers.arxiv_2104_13350
