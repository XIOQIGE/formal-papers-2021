module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.MainTheorem
public import Papers.arxiv_2103_06699.SymmetricCorollaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Asymmetric Degenerate-First-Component Corollary and Concrete Witness

This module formalizes in Lean under standard Lean axioms Corollary 4.6 (`\label{cor-coeffnullo}`),
the sharpness of Equation `(4.21)` (`\label{eq-radicedia}`), and the genuinely asymmetric concrete
non-vacuity system witness from Section 4 (`main.tex:1157–1330`) of A. Boscaggin, W. Dambrosio,
and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
(`arXiv:2103.06699v1`). The symmetric Corollary 4.7 and symmetric concrete witnesses are re-exported
from `Papers.«arxiv-2103.06699».SymmetricCorollaries`.

## Main declarations

- `Papers.«arxiv-2103.06699».unbounded_solutions_of_zero_resonance_coeff` (Corollary 4.6,
  `\label{cor-coeffnullo}`): when `(a 0, a 1) ∈ resolubilitySet n`, `Φ₀ ≡ 0`, `φ_inf 0 ≠ 0`, and
  `p₁(t) = μ cos(r n t)` with `c_{r, 1} ≠ 0`, sufficiently large amplitudes `μ > μ*` admit
  infinite-measure sets `E_pos, E_neg` of future and past unbounded solutions.
- `Papers.«arxiv-2103.06699».coeffCi_vanishing_condition_sharp` (`\label{eq-radicedia}`): witness
  showing `(4.21)` requires `1 ≤ k` and `k + 1 < s` (`k = 1, s = 2` yields `c_{2,1} = -1/12 ≠ 0`),
  paired with vanishing when `1 ≤ k` and `k + 1 < s`.
- `Papers.«arxiv-2103.06699».exists_witness_cor_coeffnullo` (`main.tex:1200–1205`): genuinely
  asymmetric concrete coupled system satisfying all hypotheses of Corollary 4.6
  (`n = 1, s = 4 = 2k`).

## Source correspondence

- Corollary 4.6 (`\label{cor-coeffnullo}`, `\label{eq-immaginelambda1}`–`\label{eq-sceltap2}`):
  `unbounded_solutions_of_zero_resonance_coeff`.
- Equation (4.21) (`\label{eq-radicedia}`) and construction (`main.tex:1200–1205`):
  `coeffCi_vanishing_condition_sharp`, `exists_witness_cor_coeffnullo`.

## Formalization notes

- In Equation (4.21) (`\label{eq-radicedia}`), vanishing of `c_{s,1}` requires `1 ≤ k` and
  `k + 1 < s` rather than merely `s > k` (witnessed at `k = 1, s = 2` by
  `coeffCi_vanishing_condition_sharp`).
- In the proof of Corollary 4.6 (`main.tex:1317, 1325`, equations `(4.33)–(4.34)`), the factor
  `rn` is a typographical slip for `r` (compare `(4.29)` at `main.tex:1290`), and `main.tex:1288`
  reverses the sign of `∂₁ L₂` for `i = 1, 2`. The formalized proof computes the exact Jacobian from
  `deriv_scalarResonanceFun`, `planarJacobian_resonanceFun_diag`, and
  `planarJacobian_resonanceFun_offDiag`.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Corollary 4.6 (`\label{cor-coeffnullo}`) and asymmetric witness -/

private lemma periodic_mul_cos_nat {n r : ℕ} (μ : ℝ) :
    Function.Periodic (fun t : ℝ ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t)) (2 * Real.pi) :=
  fun t ↦ by
    dsimp only
    rw [show (r : ℝ) * (n : ℝ) * (t + 2 * Real.pi) =
      (r : ℝ) * (n : ℝ) * t + ((r * n : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]

private lemma deriv_scalarResonanceFun_cos {n r : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (hr : 0 < r) (μ θ : ℝ) :
    deriv (scalarResonanceFun n a b (fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t))) θ =
      (asymmetricGamma n a / 2) * Real.pi * μ * asymmetricCosineFourierCoeff n a b r *
        (r : ℝ) * Real.sin ((r : ℝ) * θ) := by
  have hfun :
      scalarResonanceFun n a b (fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t)) =
        fun u ↦ -(asymmetricGamma n a / 2) * Real.pi * μ *
          asymmetricCosineFourierCoeff n a b r * Real.cos ((r : ℝ) * u) :=
    funext (scalarResonanceFun_cos h hr μ)
  have harg : HasDerivAt (fun u : ℝ ↦ (r : ℝ) * u) (r : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (r : ℝ)
  have hcos := harg.cos.const_mul
    (-(asymmetricGamma n a / 2) * Real.pi * μ * asymmetricCosineFourierCoeff n a b r)
  rw [hfun, hcos.deriv]
  ring

private lemma deriv_eq_zero_of_all_zero {f : ℝ → ℝ} (hf : ∀ θ, f θ = 0) (θ : ℝ) :
    deriv f θ = 0 := by
  rw [show f = fun _ ↦ (0 : ℝ) from funext hf]
  simp

private lemma sin_arccos_ge_half_of_abs_le_half {q : ℝ} (hq : |q| ≤ 1 / 2) :
    1 / 2 ≤ Real.sin (Real.arccos q) := by
  rw [Real.sin_arccos]
  have hsq : q ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hq
    nlinarith
  have hle : (1 / 2 : ℝ) ^ 2 ≤ 1 - q ^ 2 := by linarith
  exact (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt hle)

/-- **Corollary 4.6** (`\label{cor-coeffnullo}`): Assume `IsResonantPair n (a i) (b i)`,
`(a 0, a 1) ∈ resolubilitySet n`, `0 < r` with `c_{r,1} ≠ 0`, `Φ₀ ≡ 0`, `φ_inf 0 ≠ 0`, and
`p₁(t) = μ cos(r n t)`. Then there exists `μ_star > 0` such that for all `μ > μ_star`, there exist
measurable sets `E_pos, E_neg ⊆ ℝ² × ℝ²` of infinite Lebesgue measure giving future (`t → +∞`) and
past (`t → -∞`) unbounded solutions respectively. -/
theorem unbounded_solutions_of_zero_resonance_coeff
    {n r : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    (hR : (a 0, a 1) ∈ resolubilitySet n)
    (hr_pos : 0 < r)
    (hcr : asymmetricCosineFourierCoeff n (a 1) (b 1) r ≠ 0)
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p₀ : ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (hp₀_cont : Continuous p₀)
    (hp₀_per : Function.Periodic p₀ (2 * Real.pi))
    (hΦ₀_zero : ∀ θ : ℝ, scalarResonanceFun n (a 0) (b 0) p₀ θ = 0)
    (hφ₀_ne : φ_inf 0 ≠ 0) :
    ∃ μ_star > 0, ∀ μ > μ_star,
      let p : Fin 2 → ℝ → ℝ :=
        fun i ↦ if i = 0 then p₀ else fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t)
      (∃ E_pos : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E_pos ∧ MeasureTheory.volume E_pos = ⊤ ∧
        ∀ z₀ ∈ E_pos, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
          ∀ i : Fin 2,
            Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
              Filter.atTop Filter.atTop) ∧
      (∃ E_neg : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E_neg ∧ MeasureTheory.volume E_neg = ⊤ ∧
        ∀ z₀ ∈ E_neg, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
          ∀ i : Fin 2,
            Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
              Filter.atBot Filter.atTop) := by
  obtain ⟨t₀, ⟨ht₀_mem, ht₀_eq⟩, _⟩ := exists_unique_asymmetricLambda_eq_alpha (h 0) hR
  let γ₀ : ℝ := asymmetricGamma n (a 0)
  let γ₁ : ℝ := asymmetricGamma n (a 1)
  have hγ₀_pos : 0 < γ₀ := asymmetricGamma_pos (h 0).n_pos (h 0).a_pos
  have hγ₁_pos : 0 < γ₁ := asymmetricGamma_pos (h 1).n_pos (h 1).a_pos
  let c : ℝ := asymmetricCosineFourierCoeff n (a 1) (b 1) r
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hcr
  let sigma1 : ℝ := asymmetricSigma n (a 0) (b 0) (a 1) t₀
  have hsigma1_neg : sigma1 < 0 :=
    asymmetricSigma_neg_on_Ioo (h 0) (h 1).sq_n_div_four_lt_a ht₀_mem
  let sigma2 : ℝ := asymmetricSigma n (a 1) (b 1) (a 0) t₀
  let num : ℝ :=
    2 * (n : ℝ) * φ_inf 1 *
      (asymmetricLambda n (a 1) (b 1) (a 0) t₀ - asymmetricAlpha (a 1) (b 1))
  let B_off : ℝ := γ₁ * |φ_inf 1 * sigma2|
  let μ_star : ℝ :=
    max (2 * |num| / (Real.pi * |c|) + 1)
      (4 * (2 * B_off + 1) / (γ₁ * Real.pi * |c| * (r : ℝ)))
  have hμ_star_pos : 0 < μ_star := by
    have h1 : 0 < 2 * |num| / (Real.pi * |c|) + 1 := by positivity
    exact h1.trans_le (le_max_left _ _)
  refine ⟨μ_star, hμ_star_pos, fun μ hμ ↦ ?_⟩
  intro p
  have hμ_pos : 0 < μ := hμ_star_pos.trans hμ
  have hμ_bound1 : 2 * |num| / (Real.pi * |c|) + 1 < μ :=
    lt_of_le_of_lt (le_max_left _ _) hμ
  have hμ_bound2 : 4 * (2 * B_off + 1) / (γ₁ * Real.pi * |c| * (r : ℝ)) < μ :=
    lt_of_le_of_lt (le_max_right _ _) hμ
  have hp_cont : ∀ i : Fin 2, Continuous (p i) := fun i ↦ by
    fin_cases i
    · exact hp₀_cont
    · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hp_per : ∀ i : Fin 2, Function.Periodic (p i) (2 * Real.pi) := fun i ↦ by
    fin_cases i
    · exact hp₀_per
    · exact periodic_mul_cos_nat μ
  let q : ℝ := num / (Real.pi * μ * c)
  have hq_abs_lt : |q| < 1 / 2 := by
    have hden_pos : 0 < Real.pi * |c| := mul_pos Real.pi_pos hc_abs_pos
    have h2num : 2 * |num| < Real.pi * |c| * μ := by
      have h1 : 2 * |num| / (Real.pi * |c|) < μ := by linarith
      have h2 := (div_lt_iff₀ hden_pos).mp h1
      linarith
    have hden2 : 0 < Real.pi * μ * |c| := by positivity
    have hq_abs_eq : |q| = |num| / (Real.pi * μ * |c|) := by
      have hden_abs : |Real.pi * μ * c| = Real.pi * μ * |c| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hμ_pos]
      dsimp only [q]
      rw [abs_div, hden_abs]
    rw [hq_abs_eq, div_lt_div_iff₀ hden2 zero_lt_two]
    nlinarith
  have hq_le : -1 ≤ q ∧ q ≤ 1 := by
    have := abs_le.mp hq_abs_lt.le
    exact ⟨by linarith, by linarith⟩
  let α : ℝ := Real.arccos q
  have hcos_α : Real.cos α = q := Real.cos_arccos hq_le.1 hq_le.2
  have hsin_α : 1 / 2 ≤ Real.sin α := sin_arccos_ge_half_of_abs_le_half hq_abs_lt.le
  have hr_cast_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hsetup : ∀ d s_sign : ℝ, (d = 1 ∨ d = -1) → (s_sign = 1 ∨ s_sign = -1) →
      let ω₁ : ℝ := s_sign * α / (r : ℝ)
      let ω₀ : ℝ := ω₁ + d * t₀
      let ω : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω₀, ω₁]
      let J := planarJacobian (resonanceFun n a b φ_inf p) ω
      resonanceFun n a b φ_inf p ω = 0 ∧
      J 0 0 = d * (γ₀ * φ_inf 0 * sigma1) ∧
      J 0 1 = -J 0 0 ∧
      |J 1 0| = B_off ∧
      J 1 1 = s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) - J 1 0 := by
    intro d s_sign hd hs ω₁ ω₀ ω J
    have hω01 : ω 0 - ω 1 = d * t₀ := by
      change ω₀ - ω₁ = d * t₀
      ring
    have hω10 : ω 1 - ω 0 = -(d * t₀) := by
      change ω₁ - ω₀ = -(d * t₀)
      ring
    have hLam0 :
        asymmetricLambda n (a 0) (b 0) (a 1) (ω 0 - ω 1) = asymmetricAlpha (a 0) (b 0) := by
      rw [hω01]
      rcases hd with rfl | rfl
      · simpa using ht₀_eq
      · rw [neg_one_mul, asymmetricLambda_even (h 0).n_pos]
        exact ht₀_eq
    have hLam1 :
        asymmetricLambda n (a 1) (b 1) (a 0) (ω 1 - ω 0) =
          asymmetricLambda n (a 1) (b 1) (a 0) t₀ := by
      rw [hω10]
      rcases hd with rfl | rfl
      · rw [one_mul, asymmetricLambda_even (h 1).n_pos]
      · rw [neg_one_mul, neg_neg]
    have hcos_ω1 : Real.cos ((r : ℝ) * ω 1) = q := by
      change Real.cos ((r : ℝ) * (s_sign * α / (r : ℝ))) = q
      rw [show (r : ℝ) * (s_sign * α / (r : ℝ)) = s_sign * α by field_simp [hr_cast_pos.ne']]
      rcases hs with rfl | rfl
      · simpa using hcos_α
      · rw [neg_one_mul, Real.cos_neg]; exact hcos_α
    have hsin_ω1 : Real.sin ((r : ℝ) * ω 1) = s_sign * Real.sin α := by
      change Real.sin ((r : ℝ) * (s_sign * α / (r : ℝ))) = s_sign * Real.sin α
      rw [show (r : ℝ) * (s_sign * α / (r : ℝ)) = s_sign * α by field_simp [hr_cast_pos.ne']]
      rcases hs with rfl | rfl
      · simp
      · simp [Real.sin_neg]
    have hL0 : resonanceFun n a b φ_inf p ω 0 = 0 := by
      rw [resonanceFun_apply]
      change scalarResonanceFun n (a 0) (b 0) p₀ (ω 0) +
          γ₀ * (n : ℝ) * φ_inf 0 *
            (asymmetricLambda n (a 0) (b 0) (a 1) (ω 0 - ω 1) - asymmetricAlpha (a 0) (b 0)) = 0
      rw [hΦ₀_zero (ω 0), hLam0, sub_self, mul_zero, add_zero]
    have hL1 : resonanceFun n a b φ_inf p ω 1 = 0 := by
      rw [resonanceFun_apply]
      have hp1 : p 1 = fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t) := rfl
      have h12 : (1 : Fin 2) + 1 = 0 := by decide
      rw [h12, hp1, scalarResonanceFun_cos (h 1) hr_pos μ (ω 1), hcos_ω1, hLam1]
      change -(γ₁ / 2) * Real.pi * μ * c * q +
          γ₁ * (n : ℝ) * φ_inf 1 *
            (asymmetricLambda n (a 1) (b 1) (a 0) t₀ - asymmetricAlpha (a 1) (b 1)) = 0
      have hc_ne : c ≠ 0 := hcr
      dsimp only [q, num]
      field_simp [Real.pi_pos.ne', hμ_pos.ne', hc_ne]
      ring
    have hL_zero : resonanceFun n a b φ_inf p ω = 0 := by
      ext i
      fin_cases i
      · exact hL0
      · exact hL1
    have hsigma1_eq : asymmetricSigma n (a 0) (b 0) (a 1) (ω 0 - ω 1) = d * sigma1 := by
      rw [hω01]
      rcases hd with rfl | rfl
      · simp [sigma1]
      · rw [neg_one_mul, asymmetricSigma_odd (h 0)]
        simp [sigma1]
    have hsigma2_eq : asymmetricSigma n (a 1) (b 1) (a 0) (ω 1 - ω 0) = -(d * sigma2) := by
      rw [hω10]
      rcases hd with rfl | rfl
      · rw [one_mul, asymmetricSigma_odd (h 1)]
        simp [sigma2]
      · rw [neg_one_mul, neg_neg]
        simp [sigma2]
    have hJ00 : J 0 0 = d * (γ₀ * φ_inf 0 * sigma1) := by
      dsimp [J]
      rw [planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 0]
      have hp0 : p 0 = p₀ := rfl
      have h01 : (0 : Fin 2) + 1 = 1 := by decide
      rw [h01, hp0, deriv_eq_zero_of_all_zero hΦ₀_zero, zero_add, hsigma1_eq]
      change γ₀ * φ_inf 0 * (d * sigma1) = d * (γ₀ * φ_inf 0 * sigma1)
      ring
    have hJ01 : J 0 1 = -J 0 0 := by
      dsimp [J]
      have h01 := planarJacobian_resonanceFun_offDiag h φ_inf hp_cont ω 0
      rw [show (0 : Fin 2) + 1 = 1 by decide] at h01
      have hd0 := planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 0
      rw [show (0 : Fin 2) + 1 = 1 by decide] at hd0
      have hp0 : p 0 = p₀ := rfl
      rw [hp0, deriv_eq_zero_of_all_zero hΦ₀_zero, zero_add] at hd0
      rw [h01, hd0]
    have hJ10 : J 1 0 = d * (γ₁ * φ_inf 1 * sigma2) := by
      dsimp [J]
      have h10 := planarJacobian_resonanceFun_offDiag h φ_inf hp_cont ω 1
      rw [show (1 : Fin 2) + 1 = 0 by decide] at h10
      rw [h10, hsigma2_eq]
      change -(γ₁ * φ_inf 1 * -(d * sigma2)) = d * (γ₁ * φ_inf 1 * sigma2)
      ring
    have hJ10_abs : |J 1 0| = B_off := by
      rw [hJ10, abs_mul]
      have hd_abs : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
      rw [hd_abs, one_mul, mul_assoc, abs_mul, abs_of_pos hγ₁_pos]
    have hJ11 :
        J 1 1 = s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) - J 1 0 := by
      have hJ10' :
          planarJacobian (resonanceFun n a b φ_inf p) ω 1 0 = d * (γ₁ * φ_inf 1 * sigma2) :=
        hJ10
      dsimp [J]
      rw [planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 1]
      have hp1 : p 1 = fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t) := rfl
      have h12 : (1 : Fin 2) + 1 = 0 := by decide
      rw [h12, hp1, deriv_scalarResonanceFun_cos (h 1) hr_pos μ (ω 1), hsin_ω1, hJ10', hsigma2_eq]
      change (γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * (s_sign * Real.sin α) +
          γ₁ * φ_inf 1 * -(d * sigma2) =
        s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) - d * (γ₁ * φ_inf 1 * sigma2)
      ring
    exact ⟨hL_zero, hJ00, hJ01, hJ10_abs, hJ11⟩
  have hbig : 2 * B_off + 1 < (γ₁ / 2) * Real.pi * μ * |c| * (r : ℝ) * Real.sin α := by
    have hden_pos : 0 < γ₁ * Real.pi * |c| * (r : ℝ) := by positivity
    have h1 : 4 * (2 * B_off + 1) < (γ₁ * Real.pi * |c| * (r : ℝ)) * μ := by
      have hdiv := (div_lt_iff₀ hden_pos).mp hμ_bound2
      linarith
    have h2 : 2 * B_off + 1 < (γ₁ / 2) * Real.pi * μ * |c| * (r : ℝ) * (1 / 2) := by
      linarith
    have h3 : (γ₁ / 2) * Real.pi * μ * |c| * (r : ℝ) * (1 / 2) ≤
        (γ₁ / 2) * Real.pi * μ * |c| * (r : ℝ) * Real.sin α := by
      gcongr
    exact lt_of_lt_of_le h2 h3
  refine ⟨?_, ?_⟩
  · -- Future (`t → +∞`, `IsDPlus`)
    let d : ℝ := if 0 < φ_inf 0 then 1 else -1
    let s_sign : ℝ := if 0 < c then -1 else 1
    have hd : d = 1 ∨ d = -1 := by dsimp [d]; split_ifs <;> [left; right] <;> rfl
    have hs : s_sign = 1 ∨ s_sign = -1 := by dsimp [s_sign]; split_ifs <;> [right; left] <;> rfl
    obtain ⟨hL_zero, hJ00, hJ01, hJ10_abs, hJ11⟩ := hsetup d s_sign hd hs
    have hd_phi0 : 0 < d * φ_inf 0 := by
      dsimp [d]
      split_ifs with h0
      · simpa using h0
      · have hlt : φ_inf 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hφ₀_ne
        linarith
    have hJ00_neg : planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 0 0 < 0 := by
      rw [hJ00, show d * (γ₀ * φ_inf 0 * sigma1) = γ₀ * (d * φ_inf 0) * sigma1 by ring]
      exact mul_neg_of_pos_of_neg (mul_pos hγ₀_pos hd_phi0) hsigma1_neg
    have hs_c : s_sign * c = -|c| := by
      dsimp [s_sign]
      split_ifs with hc
      · rw [abs_of_pos hc]; ring
      · have hlt : c < 0 := lt_of_le_of_ne (not_lt.mp hc) hcr
        rw [abs_of_neg hlt]; ring
    have hterm_lt : s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) <
        -(2 * B_off + 1) := by
      rw [show s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) =
        -((γ₁ / 2) * Real.pi * μ * (-(s_sign * c)) * (r : ℝ) * Real.sin α) by ring, hs_c, neg_neg]
      linarith
    have hJ11_lt : planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1 < -B_off := by
      rw [hJ11]
      have hsub : -planarJacobian (resonanceFun n a b φ_inf p)
          (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 0 ≤ B_off := by
        rw [← hJ10_abs]; exact neg_le_abs _
      linarith
    have hB_nn : 0 ≤ B_off := by positivity
    have hJ11_neg : planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1 < 0 := by
      linarith
    have hJ10_lt : |planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 0| <
        |planarJacobian (resonanceFun n a b φ_inf p)
          (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1| := by
      rw [hJ10_abs, abs_of_neg hJ11_neg]
      linarith
    have hdplus := isDPlus_of_offDiag_neg_diag hJ00_neg hJ11_neg hJ01 hJ10_lt
    exact unbounded_solutions_of_resonance_isDPlus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
      hL_zero hdplus
  · -- Past (`t → -∞`, `IsDMinus`)
    let d : ℝ := if 0 < φ_inf 0 then -1 else 1
    let s_sign : ℝ := if 0 < c then 1 else -1
    have hd : d = 1 ∨ d = -1 := by dsimp [d]; split_ifs <;> [right; left] <;> rfl
    have hs : s_sign = 1 ∨ s_sign = -1 := by dsimp [s_sign]; split_ifs <;> [left; right] <;> rfl
    obtain ⟨hL_zero, hJ00, hJ01, hJ10_abs, hJ11⟩ := hsetup d s_sign hd hs
    have hd_phi0 : d * φ_inf 0 < 0 := by
      dsimp [d]
      split_ifs with h0
      · linarith
      · have hlt : φ_inf 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hφ₀_ne
        linarith
    have hJ00_pos : 0 < planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 0 0 := by
      rw [hJ00, show d * (γ₀ * φ_inf 0 * sigma1) = γ₀ * (d * φ_inf 0) * sigma1 by ring]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hγ₀_pos hd_phi0) hsigma1_neg
    have hs_c : s_sign * c = |c| := by
      dsimp [s_sign]
      split_ifs with hc
      · rw [abs_of_pos hc]; ring
      · have hlt : c < 0 := lt_of_le_of_ne (not_lt.mp hc) hcr
        rw [abs_of_neg hlt]; ring
    have hterm_gt : 2 * B_off + 1 <
        s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) := by
      rw [show s_sign * ((γ₁ / 2) * Real.pi * μ * c * (r : ℝ) * Real.sin α) =
        (γ₁ / 2) * Real.pi * μ * (s_sign * c) * (r : ℝ) * Real.sin α by ring, hs_c]
      exact hbig
    have hJ11_gt : B_off < planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1 := by
      rw [hJ11]
      have hsub : planarJacobian (resonanceFun n a b φ_inf p)
          (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 0 ≤ B_off := by
        rw [← hJ10_abs]; exact le_abs_self _
      linarith
    have hB_nn : 0 ≤ B_off := by positivity
    have hJ11_pos : 0 < planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1 := by
      linarith
    have hJ10_lt : |planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 0| <
        |planarJacobian (resonanceFun n a b φ_inf p)
          (WithLp.toLp 2 ![s_sign * α / (r : ℝ) + d * t₀, s_sign * α / (r : ℝ)]) 1 1| := by
      rw [hJ10_abs, abs_of_pos hJ11_pos]
      exact hJ11_gt
    have hdminus := isDMinus_of_offDiag_neg_diag hJ00_pos hJ11_pos hJ01 hJ10_lt
    exact unbounded_solutions_of_resonance_isDMinus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
      hL_zero hdminus

private lemma lipschitz_const_mul_arctan (c : ℝ) :
    LocallyLipschitz (fun u : ℝ ↦ c * Real.arctan u) := by
  have hdiff : Differentiable ℝ (fun u : ℝ ↦ c * Real.arctan u) := fun u ↦
    ((Real.hasDerivAt_arctan u).const_mul c).differentiableAt
  have hbd : ∀ u : ℝ, ‖deriv (fun x : ℝ ↦ c * Real.arctan x) u‖₊ ≤ ‖c‖₊ := fun u ↦ by
    have hd : deriv (fun x : ℝ ↦ c * Real.arctan x) u = c * (1 + u ^ 2)⁻¹ :=
      ((Real.hasDerivAt_arctan' u).const_mul c).deriv
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, hd, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hinv_le : |(1 + u ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg u])
    calc
      |c| * |(1 + u ^ 2)⁻¹| ≤ |c| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg c)
      _ = |c| := mul_one _
  exact (lipschitzWith_of_nnNorm_deriv_le hdiff hbd).locallyLipschitz

private lemma bdd_and_lim_const_mul_arctan (c : ℝ) :
    (∃ M : ℝ, ∀ u : ℝ, |c * Real.arctan u| ≤ M) ∧
    (Filter.Tendsto (fun u : ℝ ↦ c * Real.arctan u) Filter.atTop (nhds (c * (Real.pi / 2))) ∧
      Filter.Tendsto (fun u : ℝ ↦ c * Real.arctan u) Filter.atBot
        (nhds (-(c * (Real.pi / 2))))) := by
  refine ⟨⟨|c| * (Real.pi / 2), fun u ↦ ?_⟩, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan u).le, (Real.arctan_lt_pi_div_two u).le⟩)
      (abs_nonneg c)
  · exact tendsto_const_nhds.mul (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  · rw [show -(c * (Real.pi / 2)) = c * -(Real.pi / 2) by ring]
    exact tendsto_const_nhds.mul (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)

/-- **Equation (4.21) (`\label{eq-radicedia}`) sharpness**: In `main.tex:1164`, condition
`√a₁ / n = s / (1 + 2k)` with `s > k` alone fails at `k = 1, s = 2` (`a₁ = 4 / 9, b₁ = 4, n = 1`),
where `c_{2,1} = -1 / 12 ≠ 0`; adding `k ≥ 1` and `s > k + 1` ensures `c_{s,1} = 0`. -/
theorem coeffCi_vanishing_condition_sharp :
    (IsResonantPair 1 (4 / 9) 4 ∧
      Real.sqrt (4 / 9) / ((1 : ℕ) : ℝ) = (2 : ℝ) / (1 + 2 * (1 : ℝ)) ∧
      1 < 2 ∧ asymmetricCosineFourierCoeff 1 (4 / 9) 4 2 ≠ 0) ∧
    (∀ {n k s : ℕ} {a b : ℝ}, IsResonantPair n a b → 1 ≤ k → k + 1 < s →
      Real.sqrt a / (n : ℝ) = (s : ℝ) / (1 + 2 * (k : ℝ)) →
      asymmetricCosineFourierCoeff n a b s = 0) := by
  obtain ⟨hp, _, _, hval, _⟩ := isResonantPair_counterexample_coeffCi
  refine ⟨⟨hp, ?_, by decide, ?_⟩, fun h hk hs hsqrt ↦
    asymmetricCosineFourierCoeff_eq_zero_of_sqrt_eq h hk hs hsqrt⟩
  · rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hval]; norm_num

/-- **Concrete asymmetric witness for Corollary 4.6** (`main.tex:1200–1205`): With `n = 1`, `k = 2`,
`s = 2k = 4`, `a₀ = 16 / 25 ≠ 16 / 9 = b₀`, `p₀(t) = cos(4t)`, and a genuinely asymmetric second
oscillator `(a₁, b₁)` (`a₁ < 1 < b₁`) chosen in the open neighborhood of `(a₀, 1)` inside
`resolubilitySet 1`, every hypothesis of Corollary 4.6 holds (`Φ₀ ≡ 0`, `c_{1,1} ≠ 0`,
`(a₀, a₁) ∈ resolubilitySet 1`), producing future and past unbounded solutions on
infinite-measure sets. -/
theorem exists_witness_cor_coeffnullo :
    ∃ (a b : Fin 2 → ℝ) (p₀ : ℝ → ℝ) (φ : Fin 2 → ℝ → ℝ),
      (∀ i, IsResonantPair 1 (a i) (b i)) ∧
      (∀ i, a i ≠ b i) ∧
      (a 0, a 1) ∈ resolubilitySet 1 ∧
      asymmetricCosineFourierCoeff 1 (a 1) (b 1) 1 ≠ 0 ∧
      Continuous p₀ ∧ Function.Periodic p₀ (2 * Real.pi) ∧
      (∀ θ : ℝ, scalarResonanceFun 1 (a 0) (b 0) p₀ θ = 0) ∧
      (∀ i, LocallyLipschitz (φ i)) ∧
      (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) ∧
      (∃ φ_inf : Fin 2 → ℝ, φ_inf 0 ≠ 0 ∧
        (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
          Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) ∧
        ∃ μ_star > 0, ∀ μ > μ_star,
          let p : Fin 2 → ℝ → ℝ :=
            fun i ↦ if i = 0 then p₀ else fun t ↦ μ * Real.cos ((1 : ℝ) * (1 : ℝ) * t)
          (∃ E_pos : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
            MeasurableSet E_pos ∧ MeasureTheory.volume E_pos = ⊤ ∧
            ∀ z₀ ∈ E_pos, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
              IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
              ∀ i : Fin 2,
                Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                  Filter.atTop Filter.atTop) ∧
          (∃ E_neg : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
            MeasurableSet E_neg ∧ MeasureTheory.volume E_neg = ⊤ ∧
            ∀ z₀ ∈ E_neg, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
              IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
              ∀ i : Fin 2,
                Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                  Filter.atBot Filter.atTop)) := by
  let a₀ : ℝ := 16 / 25
  let b₀ : ℝ := 16 / 9
  have ha₀_gt : (1 : ℝ) ^ 2 / 4 < a₀ := by dsimp [a₀]; norm_num
  have h₀ : IsResonantPair 1 a₀ b₀ := by
    refine isResonantPair_iff.mpr ⟨one_pos, by norm_num, by norm_num, ?_⟩
    rw [show a₀ = (4 / 5) ^ 2 by dsimp [a₀]; norm_num,
      show b₀ = (4 / 3) ^ 2 by dsimp [b₀]; norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hR_base : (a₀, ((1 : ℕ) : ℝ) ^ 2) ∈ resolubilitySet 1 :=
    mem_resolubilitySet_sq one_pos (by simpa using ha₀_gt)
  rw [Nat.cast_one, one_pow] at hR_base
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_resolubilitySet one_pos) (a₀, 1) hR_base
  have htend_a1 :
      Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + 1)) ^ 2) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hinv := h1.inv₀ one_ne_zero
      simp only [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hN_pos.ne']
    simpa [one_pow] using hdiv.pow 2
  have hev_ball : ∀ᶠ N : ℕ in Filter.atTop,
      ((N : ℝ) / ((N : ℝ) + 1)) ^ 2 ∈ Metric.ball (1 : ℝ) δ ∧ 2 ≤ N :=
    (Metric.tendsto_nhds.mp htend_a1 δ hδ_pos).and (Filter.eventually_ge_atTop 2)
  obtain ⟨N, hN_dist, hN_ge⟩ := hev_ball.exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  let a₁ : ℝ := ((N : ℝ) / ((N : ℝ) + 1)) ^ 2
  let b₁ : ℝ := resonantPartner 1 a₁
  have ha₁_gt : (1 : ℝ) ^ 2 / 4 < a₁ := by
    have hgt : 1 / 2 < (N : ℝ) / ((N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ zero_lt_two (by positivity)]
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 < a₁ := by
      dsimp [a₁]
      nlinarith
    linarith
  have h₁ : IsResonantPair 1 a₁ b₁ := isResonantPair_resonantPartner one_pos (by simpa using ha₁_gt)
  have hR_mem : (a₀, a₁) ∈ resolubilitySet 1 := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hN_dist
  have hsa1 : Real.sqrt a₁ = (N : ℝ) / ((N : ℝ) + 1) :=
    Real.sqrt_sq (by positivity)
  have ha₁_lt : a₁ < 1 := by
    have hlt : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp [a₁]
    nlinarith [div_nonneg hN_pos.le (by positivity : 0 ≤ (N : ℝ) + 1)]
  have hsb1 : Real.sqrt b₁ = (N : ℝ) / ((N : ℝ) - 1) := by
    have hinv := h₁.inv_sqrt_add
    rw [hsa1, Nat.cast_one, div_one] at hinv
    have hinv_b : 1 / Real.sqrt b₁ = ((N : ℝ) - 1) / (N : ℝ) := by
      have h1 : 1 / ((N : ℝ) / ((N : ℝ) + 1)) = ((N : ℝ) + 1) / (N : ℝ) := by
        rw [one_div, inv_div]
      rw [h1] at hinv
      linarith [show 2 - ((N : ℝ) + 1) / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by
        field_simp [hN_pos.ne']; ring]
    rw [show Real.sqrt b₁ = (1 / Real.sqrt b₁)⁻¹ by simp, hinv_b, inv_div]
  have hb₁_gt : 1 < b₁ := by
    have hgt : 1 < Real.sqrt b₁ := by
      rw [hsb1]
      exact (one_lt_div (by linarith)).mpr (by linarith)
    calc
      1 = 1 ^ 2 := by norm_num
      _ < (Real.sqrt b₁) ^ 2 := by nlinarith
      _ = b₁ := Real.sq_sqrt h₁.b_pos.le
  have hcr : asymmetricCosineFourierCoeff 1 a₁ b₁ 1 ≠ 0 := by
    rw [asymmetricCosineFourierCoeff_ne h₁ one_pos (by simpa using ha₁_lt.ne)
      (by simpa using hb₁_gt.ne')]
    have ha_sub : a₁ - (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by norm_num; linarith
    have hb_sub : b₁ - (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by norm_num; linarith
    have hba : b₁ - a₁ ≠ 0 := by linarith
    have hτ_pos : 0 < asymmetricPeriod 1 := asymmetricPeriod_pos one_pos
    have harg_lo : Real.pi / 2 < (1 : ℝ) * (1 : ℝ) * Real.pi / (2 * Real.sqrt a₁) := by
      rw [hsa1]
      have heq : (1 : ℝ) * (1 : ℝ) * Real.pi / (2 * ((N : ℝ) / ((N : ℝ) + 1))) =
          (((N : ℝ) + 1) / (2 * (N : ℝ))) * Real.pi := by
        field_simp [hN_pos.ne']
      rw [heq]
      have hr : 1 / 2 < ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
        rw [div_lt_div_iff₀ zero_lt_two (by positivity)]
        linarith
      nlinarith [Real.pi_pos]
    have harg_hi : (1 : ℝ) * (1 : ℝ) * Real.pi / (2 * Real.sqrt a₁) < Real.pi := by
      rw [hsa1]
      have heq : (1 : ℝ) * (1 : ℝ) * Real.pi / (2 * ((N : ℝ) / ((N : ℝ) + 1))) =
          (((N : ℝ) + 1) / (2 * (N : ℝ))) * Real.pi := by
        field_simp [hN_pos.ne']
      rw [heq]
      have hr : ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith [Real.pi_pos]
    have hcos_neg :
        Real.cos (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * Real.pi / (2 * Real.sqrt a₁)) < 0 := by
      simpa using Real.cos_neg_of_pi_div_two_lt_of_lt harg_lo (by linarith [Real.pi_pos])
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
      hτ_pos.ne') (div_ne_zero hba hb_sub)) (div_ne_zero h₁.sqrt_a_pos.ne' ha_sub))
      hcos_neg.ne
  let a : Fin 2 → ℝ := ![a₀, a₁]
  let b : Fin 2 → ℝ := ![b₀, b₁]
  let p₀ : ℝ → ℝ := fun t ↦ Real.cos ((4 : ℕ) * (1 : ℕ) * t)
  let φ : Fin 2 → ℝ → ℝ := fun _ ↦ Real.arctan
  have ha_pair : ∀ i, IsResonantPair 1 (a i) (b i) := fun i ↦ by
    fin_cases i
    · exact h₀
    · exact h₁
  have hab_ne : ∀ i, a i ≠ b i := fun i ↦ by
    fin_cases i
    · dsimp [a, b, a₀, b₀]; norm_num
    · dsimp [a, b]; linarith
  have hp₀_cont : Continuous p₀ :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hp₀_per : Function.Periodic p₀ (2 * Real.pi) := fun t ↦ by
    have hp₀_eq : ∀ s : ℝ, p₀ s = Real.cos (4 * s) := fun s ↦ by dsimp [p₀]; norm_num
    rw [hp₀_eq, hp₀_eq,
      show 4 * (t + 2 * Real.pi) = 4 * t + ((4 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hΦ₀_zero : ∀ θ : ℝ, scalarResonanceFun 1 (a 0) (b 0) p₀ θ = 0 := by
    have hsqrt : Real.sqrt (a 0) / ((1 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) / (1 + 2 * ((2 : ℕ) : ℝ)) := by
      dsimp [a, a₀]
      rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    exact fun θ ↦ scalarResonanceFun_cos_eq_zero_of_sqrt_eq (ha_pair 0) (by decide) (by decide)
      hsqrt θ
  have harctan_lip : LocallyLipschitz Real.arctan := by
    simpa only [one_mul] using lipschitz_const_mul_arctan 1
  have harctan_all := bdd_and_lim_const_mul_arctan 1
  simp only [one_mul] at harctan_all
  let φ_inf : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  have hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)) := fun _ ↦ harctan_all.2
  have hφ₀_ne : φ_inf 0 ≠ 0 := by dsimp [φ_inf]; positivity
  obtain ⟨μ_star, hμ_star, hcor⟩ := unbounded_solutions_of_zero_resonance_coeff
    ha_pair hR_mem one_pos hcr (fun _ ↦ harctan_lip) (fun _ ↦ harctan_all.1)
    hφ_lim hp₀_cont hp₀_per hΦ₀_zero hφ₀_ne
  refine ⟨a, b, p₀, φ, ha_pair, hab_ne, hR_mem, hcr, hp₀_cont, hp₀_per, hΦ₀_zero,
    fun _ ↦ harctan_lip, fun _ ↦ harctan_all.1, φ_inf, hφ₀_ne, hφ_lim, μ_star, hμ_star, ?_⟩
  intro μ hμ
  simpa using hcor μ hμ

end Papers.arxiv_2103_06699

end
