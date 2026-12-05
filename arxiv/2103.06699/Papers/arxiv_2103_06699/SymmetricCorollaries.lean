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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Degenerate-Component Corollaries and Concrete Witnesses

This module formalizes in Lean under standard Lean axioms Corollary 4.7 (`\label{cor-noJo}`,
`main.tex:1338–1475`, together with its index-swapped companion at `main.tex:1157`) and concrete
symmetric non-vacuity witnesses for Corollaries 4.3 and 4.7 from Section 4 of A. Boscaggin,
W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at
resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `Papers.«arxiv-2103.06699».symmetric_unbounded_solutions_of_first_fourierMode_zero` (Corollary
  4.7, `\label{cor-noJo}`): when `a_i = b_i = n²`, `fourierMode n p₀ = 0`, `φ_inf 0 ≠ 0`, and
  `|φ_inf 1| < (3 / 16) * ‖fourierMode n p₁‖`, there exist infinite-measure sets `E_pos, E_neg` of
  future and past unbounded solutions.
- `Papers.«arxiv-2103.06699».symmetric_unbounded_solutions_of_second_fourierMode_zero` (Corollary
  4.7, `\label{cor-noJo}`, `main.tex:1157`): index-swapped companion when `fourierMode n p₁ = 0`,
  `φ_inf 1 ≠ 0`, and `|φ_inf 0| < (3 / 16) * ‖fourierMode n p₀‖`.
- `Papers.«arxiv-2103.06699».exists_witness_cor_noJo`: concrete coupled symmetric linear system
  witnessing Corollary 4.7 with `n = 1`, `p₀(t) = cos(2t)`, `p₁(t) = cos t`, `φ₀ = arctan`,
  `φ₁ = (1 / 10) arctan`.
- `Papers.«arxiv-2103.06699».exists_witness_cor_piccolo`: concrete non-vacuity witness for
  Corollary 4.3 (`\label{cor-piccolo}`) with `n = 1`, `a = b = (1, 1)`, and `p = (cos, cos)`.

## Source correspondence

- Corollary 4.3 (`\label{cor-piccolo}`) non-vacuity witness: `exists_witness_cor_piccolo`.
- Corollary 4.7 (`\label{cor-noJo}`, `\label{eq-condp1}`, `\label{eq-condnoJo}`, `main.tex:1157`):
  `symmetric_unbounded_solutions_of_first_fourierMode_zero`, `exists_witness_cor_noJo`,
  `symmetric_unbounded_solutions_of_second_fourierMode_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Symmetric profile identities and Corollary 4.7 (`\label{cor-noJo}`) -/

private lemma deriv_eq_zero_of_all_zero_symm {f : ℝ → ℝ} (hf : ∀ θ, f θ = 0) (θ : ℝ) :
    deriv f θ = 0 := by
  rw [show f = fun _ ↦ (0 : ℝ) from funext hf]
  simp

private lemma asymmetricLambda_sq_self {n : ℕ} (hn : 0 < n) (t : ℝ) :
    asymmetricLambda n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t =
      (2 / (n : ℝ)) * Real.cos t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_eq : Real.pi / (2 * Real.sqrt ((n : ℝ) ^ 2)) = Real.pi / (2 * (n : ℝ)) := by
    rw [Real.sqrt_sq hn_pos.le]
  have hprim : ∀ x : ℝ,
      asymmetricCosinePrim n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) x = Real.sin ((n : ℝ) * x) / (n : ℝ) :=
    fun x ↦ by
      rw [asymmetricCosinePrim_def,
        intervalIntegral.integral_congr (g := fun s ↦ Real.cos ((n : ℝ) * s)) fun s _ ↦
          asymmetricCosine_symm_eq_cos hn s,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ Real.sin ((n : ℝ) * s) / (n : ℝ))
          (f' := fun s : ℝ ↦ Real.cos ((n : ℝ) * s)) (fun s _ ↦ by
            have ha : HasDerivAt (fun u : ℝ ↦ (n : ℝ) * u) (n : ℝ) s := by
              simpa using (hasDerivAt_id s).const_mul (n : ℝ)
            refine (ha.sin.div_const (n : ℝ)).congr_deriv ?_
            field_simp [hn_pos.ne'])
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp
  rw [asymmetricLambda_def, hc_eq, hprim, hprim,
    show (n : ℝ) * (t / (n : ℝ) + Real.pi / (2 * (n : ℝ))) = t + Real.pi / 2 by
      field_simp [hn_pos.ne'],
    show (n : ℝ) * (t / (n : ℝ) - Real.pi / (2 * (n : ℝ))) = t - Real.pi / 2 by
      field_simp [hn_pos.ne'],
    Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
  ring

private lemma asymmetricSigma_sq_self {n : ℕ} (hn : 0 < n) (t : ℝ) :
    asymmetricSigma n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t = -2 * Real.sin t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp := isResonantPair_sq_self hn
  rw [asymmetricSigma_eq_sub_asymmetricCosine hp, Real.sqrt_sq hn_pos.le,
    asymmetricCosine_symm_eq_cos hn, asymmetricCosine_symm_eq_cos hn,
    show (n : ℝ) * (t / (n : ℝ) + Real.pi / (2 * (n : ℝ))) = t + Real.pi / 2 by
      field_simp [hn_pos.ne'],
    show (n : ℝ) * (t / (n : ℝ) - Real.pi / (2 * (n : ℝ))) = t - Real.pi / 2 by
      field_simp [hn_pos.ne'],
    Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]
  ring

private lemma deriv_scalarResonanceFun_symm {n : ℕ} (hn : 0 < n)
    {p : ℝ → ℝ} (hp : Continuous p) :
    ∃ ψ : ℝ,
      (∀ θ : ℝ, scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p θ =
        -(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖ * Real.cos (θ + ψ)) ∧
      (∀ θ : ℝ, deriv (scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p) θ =
        (1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖ * Real.sin (θ + ψ)) := by
  obtain ⟨ψ, hψ⟩ := exists_phase_scalarResonanceFun_symm hn hp
  refine ⟨ψ, hψ, fun θ ↦ ?_⟩
  have hfun : scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p =
      fun u ↦ -(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖ * Real.cos (u + ψ) :=
    funext hψ
  have harg : HasDerivAt (fun u : ℝ ↦ u + ψ) 1 θ := (hasDerivAt_id θ).add_const ψ
  have hcos := harg.cos.const_mul (-(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖)
  rw [hfun, hcos.deriv]
  ring

/-- **Corollary 4.7** (`\label{cor-noJo}`): In the symmetric linear case `a_i = b_i = n²`, if
`fourierMode n (p 0) = 0`, `φ_inf 0 ≠ 0`, and `|φ_inf 1| < (3 / 16) * ‖fourierMode n (p 1)‖`, then
there exist measurable sets `E_pos, E_neg ⊆ ℝ² × ℝ²` of infinite Lebesgue measure giving future
(`t → +∞`) and past (`t → -∞`) unbounded solutions respectively. -/
theorem symmetric_unbounded_solutions_of_first_fourierMode_zero
    {n : ℕ} (hn : 0 < n)
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (hp0_zero : fourierMode n (p 0) = 0)
    (hφ₀_ne : φ_inf 0 ≠ 0)
    (hφ₁_lt : |φ_inf 1| < (3 / 16 : ℝ) * ‖fourierMode n (p 1)‖) :
    let a : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
    let b : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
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
  intro a b
  have h : ∀ i, IsResonantPair n (a i) (b i) := fun _ ↦ isResonantPair_sq_self hn
  have hP_pos : 0 < ‖fourierMode n (p 1)‖ := by linarith [abs_nonneg (φ_inf 1)]
  let α : ℝ := asymmetricGamma n ((n : ℝ) ^ 2)
  have hα_pos : 0 < α := asymmetricGamma_pos hn (by positivity)
  have hα_half : α / 2 = 1 / Real.sqrt (2 * (n : ℝ)) :=
    asymmetricGamma_sq_half_eq_inv_sqrt_two_mul hn
  have hΦ₀_zero : ∀ θ : ℝ, scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (p 0) θ = 0 :=
    (scalarResonanceFun_symm_eq_zero_iff_fourierMode_eq_zero hn (hp_cont 0)).mpr hp0_zero
  obtain ⟨ψ₂, hΦ₁_val, hΦ₁_deriv⟩ := deriv_scalarResonanceFun_symm hn (hp_cont 1)
  let P : ℝ := ‖fourierMode n (p 1)‖
  have hsetup : ∀ s σ_p : ℝ, (s = 1 ∨ s = -1) → (σ_p = 1 ∨ σ_p = -1) →
      let ω₁ : ℝ := -ψ₂ + σ_p * (Real.pi / 2)
      let ω₀ : ℝ := ω₁ - s * (Real.pi / 2)
      let ω : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω₀, ω₁]
      let J := planarJacobian (resonanceFun n a b φ_inf p) ω
      resonanceFun n a b φ_inf p ω = 0 ∧
      J 0 0 = α * (s * 2 * φ_inf 0) ∧
      J 0 1 = -J 0 0 ∧
      J 1 0 = α * (s * 2 * φ_inf 1) ∧
      J 1 1 = α * (σ_p * (P / 2) - s * 2 * φ_inf 1) := by
    intro s σ_p hs hσ ω₁ ω₀ ω J
    have hω01 : ω 0 - ω 1 = -(s * (Real.pi / 2)) := by
      change ω₀ - ω₁ = -(s * (Real.pi / 2))
      ring
    have hω10 : ω 1 - ω 0 = s * (Real.pi / 2) := by
      change ω₁ - ω₀ = s * (Real.pi / 2)
      ring
    have hcos_01 : Real.cos (ω 0 - ω 1) = 0 := by
      rw [hω01, Real.cos_neg]
      rcases hs with rfl | rfl
      · simp
      · simp
    have hcos_10 : Real.cos (ω 1 - ω 0) = 0 := by
      rw [hω10]
      rcases hs with rfl | rfl
      · simp
      · simp
    have hcos_1 : Real.cos (ω 1 + ψ₂) = 0 := by
      change Real.cos (-ψ₂ + σ_p * (Real.pi / 2) + ψ₂) = 0
      rw [show -ψ₂ + σ_p * (Real.pi / 2) + ψ₂ = σ_p * (Real.pi / 2) by ring]
      rcases hσ with rfl | rfl
      · simp
      · simp
    have hsin_01 : Real.sin (ω 0 - ω 1) = -s := by
      rw [hω01, Real.sin_neg]
      rcases hs with rfl | rfl
      · simp
      · simp
    have hsin_10 : Real.sin (ω 1 - ω 0) = s := by
      rw [hω10]
      rcases hs with rfl | rfl
      · simp
      · simp
    have hsin_1 : Real.sin (ω 1 + ψ₂) = σ_p := by
      change Real.sin (-ψ₂ + σ_p * (Real.pi / 2) + ψ₂) = σ_p
      rw [show -ψ₂ + σ_p * (Real.pi / 2) + ψ₂ = σ_p * (Real.pi / 2) by ring]
      rcases hσ with rfl | rfl
      · simp
      · simp
    have hL0 : resonanceFun n a b φ_inf p ω 0 = 0 := by
      rw [resonanceFun_apply]
      have h01 : (0 : Fin 2) + 1 = 1 := by decide
      rw [h01]
      change scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (p 0) (ω 0) +
          α * (n : ℝ) * φ_inf 0 *
            (asymmetricLambda n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (ω 0 - ω 1) -
              asymmetricAlpha ((n : ℝ) ^ 2) ((n : ℝ) ^ 2)) = 0
      rw [hΦ₀_zero (ω 0), asymmetricLambda_sq_self hn, asymmetricAlpha_self, hcos_01]
      ring
    have hL1 : resonanceFun n a b φ_inf p ω 1 = 0 := by
      rw [resonanceFun_apply]
      have h12 : (1 : Fin 2) + 1 = 0 := by decide
      rw [h12]
      change scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (p 1) (ω 1) +
          α * (n : ℝ) * φ_inf 1 *
            (asymmetricLambda n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (ω 1 - ω 0) -
              asymmetricAlpha ((n : ℝ) ^ 2) ((n : ℝ) ^ 2)) = 0
      rw [hΦ₁_val (ω 1), asymmetricLambda_sq_self hn, asymmetricAlpha_self, hcos_1, hcos_10]
      ring
    have hL_zero : resonanceFun n a b φ_inf p ω = 0 := by
      ext i
      fin_cases i
      · exact hL0
      · exact hL1
    have hJ00 : J 0 0 = α * (s * 2 * φ_inf 0) := by
      dsimp [J]
      rw [planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 0]
      have h01 : (0 : Fin 2) + 1 = 1 := by decide
      rw [h01]
      change deriv (scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (p 0)) (ω 0) +
          α * φ_inf 0 * asymmetricSigma n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (ω 0 - ω 1) =
        α * (s * 2 * φ_inf 0)
      rw [deriv_eq_zero_of_all_zero_symm hΦ₀_zero, asymmetricSigma_sq_self hn, hsin_01]
      ring
    have hJ01 : J 0 1 = -J 0 0 := by
      dsimp [J]
      have h01 := planarJacobian_resonanceFun_offDiag h φ_inf hp_cont ω 0
      rw [show (0 : Fin 2) + 1 = 1 by decide] at h01
      have hd0 := planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 0
      rw [show (0 : Fin 2) + 1 = 1 by decide] at hd0
      have hd0_z : deriv (scalarResonanceFun n (a 0) (b 0) (p 0)) (ω 0) = 0 :=
        deriv_eq_zero_of_all_zero_symm hΦ₀_zero (ω 0)
      rw [hd0_z, zero_add] at hd0
      rw [h01, hd0]
    have hJ10 : J 1 0 = α * (s * 2 * φ_inf 1) := by
      dsimp [J]
      have h10 := planarJacobian_resonanceFun_offDiag h φ_inf hp_cont ω 1
      rw [show (1 : Fin 2) + 1 = 0 by decide] at h10
      rw [h10]
      change -(α * φ_inf 1 *
          asymmetricSigma n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (ω 1 - ω 0)) =
        α * (s * 2 * φ_inf 1)
      rw [asymmetricSigma_sq_self hn, hsin_10]
      ring
    have hJ11 : J 1 1 = α * (σ_p * (P / 2) - s * 2 * φ_inf 1) := by
      dsimp [J]
      rw [planarJacobian_resonanceFun_diag h φ_inf hp_cont ω 1]
      have h12 : (1 : Fin 2) + 1 = 0 := by decide
      rw [h12]
      change deriv (scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (p 1)) (ω 1) +
          α * φ_inf 1 * asymmetricSigma n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (ω 1 - ω 0) =
        α * (σ_p * (P / 2) - s * 2 * φ_inf 1)
      rw [hΦ₁_deriv (ω 1), ← hα_half, asymmetricSigma_sq_self hn, hsin_1, hsin_10]
      dsimp [P]
      ring
    exact ⟨hL_zero, hJ00, hJ01, hJ10, hJ11⟩
  refine ⟨?_, ?_⟩
  · -- Future (`t → +∞`, `IsDPlus`)
    let s : ℝ := if 0 < φ_inf 0 then -1 else 1
    have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [right; left] <;> rfl
    have hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    obtain ⟨hL_zero, hJ00, hJ01, hJ10, hJ11⟩ := hsetup s (-1) hs hσ
    have hs_phi0 : s * φ_inf 0 < 0 := by
      dsimp [s]
      split_ifs with h0
      · linarith
      · have hlt : φ_inf 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hφ₀_ne
        linarith
    have hdplus : IsDPlus (planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![-ψ₂ + (-1 : ℝ) * (Real.pi / 2) - s * (Real.pi / 2),
          -ψ₂ + (-1 : ℝ) * (Real.pi / 2)])) :=
      isDPlus_of_symmetricCoupledEntries hα_pos hs hs_phi0 hP_pos hφ₁_lt hJ00 hJ01 hJ10
        (by simpa [neg_div] using hJ11)
    exact unbounded_solutions_of_resonance_isDPlus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
      hL_zero hdplus
  · -- Past (`t → -∞`, `IsDMinus`)
    let s : ℝ := if 0 < φ_inf 0 then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [left; right] <;> rfl
    have hσ : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    obtain ⟨hL_zero, hJ00, hJ01, hJ10, hJ11⟩ := hsetup s 1 hs hσ
    have hs_phi0 : 0 < s * φ_inf 0 := by
      dsimp [s]
      split_ifs with h0
      · simpa using h0
      · have hlt : φ_inf 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hφ₀_ne
        linarith
    have hdminus : IsDMinus (planarJacobian (resonanceFun n a b φ_inf p)
        (WithLp.toLp 2 ![-ψ₂ + (1 : ℝ) * (Real.pi / 2) - s * (Real.pi / 2),
          -ψ₂ + (1 : ℝ) * (Real.pi / 2)])) :=
      isDMinus_of_symmetricCoupledEntries hα_pos hs hs_phi0 hP_pos hφ₁_lt hJ00 hJ01 hJ10
        (by simpa using hJ11)
    exact unbounded_solutions_of_resonance_isDMinus h hφ_lip hφ_bdd hφ_lim hp_cont hp_per
      hL_zero hdminus

/-! ### 2. Index-swap symmetry and second-component Corollary 4.7 (`main.tex:1157`) -/

private def swapEuclideanFin2 :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ v (i + 1)
  invFun v := WithLp.toLp 2 fun i ↦ v (i + 1)
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' v w := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (i + 1))
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (i + 1))

private noncomputable def swapPhaseEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  swapEuclideanFin2.prodCongr swapEuclideanFin2

private lemma swapPhaseEquiv_invol (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    swapPhaseEquiv (swapPhaseEquiv z) = z := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

private lemma det_swapEuclideanFin2 :
    LinearMap.det (swapEuclideanFin2 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b
      (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 0 0 = 0 := by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, swapEuclideanFin2]
  have h11 : LinearMap.toMatrix b b
      (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 1 = 0 := by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, swapEuclideanFin2]
  have h01 : LinearMap.toMatrix b b
      (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, swapEuclideanFin2]
  have h10 : LinearMap.toMatrix b b
      (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 0 = 1 := by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, swapEuclideanFin2]
  rw [h00, h11, h01, h10]
  norm_num

private lemma volume_swapPhaseEquiv_image
    (s : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume (swapPhaseEquiv '' s) = MeasureTheory.volume s := by
  have hhaar : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  rw [MeasureTheory.Measure.addHaar_image_continuousLinearEquiv MeasureTheory.volume
    swapPhaseEquiv s]
  have hlin : (swapPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
      LinearMap.prodMap
        (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (swapEuclideanFin2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    ext z <;> simp [swapPhaseEquiv]
  have hdet : LinearMap.det (swapPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [hlin, LinearMap.det_prodMap, det_swapEuclideanFin2]
    norm_num
  change ENNReal.ofReal |LinearMap.det (swapPhaseEquiv :
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))| * MeasureTheory.volume s =
    MeasureTheory.volume s
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]

private lemma isCoupledAsymmetricOscillatorSol_swap
    {c : ℝ} {φ p : Fin 2 → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol (fun _ ↦ c) (fun _ ↦ c) φ p x) :
    IsCoupledAsymmetricOscillatorSol (fun _ ↦ c) (fun _ ↦ c)
      (fun i ↦ φ (i + 1)) (fun i ↦ p (i + 1)) (fun t ↦ swapEuclideanFin2 (x t)) := by
  rcases isCoupledAsymmetricOscillatorSol_iff.mp hx with ⟨hx_diff, hx_ode⟩
  have hderiv : deriv (fun t ↦ swapEuclideanFin2 (x t)) = fun t ↦ swapEuclideanFin2 (deriv x t) :=
    funext fun t ↦
      (swapEuclideanFin2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hx_diff t).hasDerivAt).deriv
  refine isCoupledAsymmetricOscillatorSol_iff.mpr
    ⟨swapEuclideanFin2.differentiable.comp hx_diff, fun t ↦ ?_⟩
  rw [hderiv]
  have hstep :=
    swapEuclideanFin2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx_ode t)
  refine hstep.congr_deriv ?_
  ext i
  fin_cases i <;> rfl

private lemma swapPhaseEquiv_blowup
    {c : ℝ} {φ p : Fin 2 → ℝ → ℝ} {l : Filter ℝ}
    {E' : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hE'_meas : MeasurableSet E') (hE'_vol : MeasureTheory.volume E' = ⊤)
    (hE'_blow : ∀ z' ∈ E', ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledAsymmetricOscillatorSol (fun _ ↦ c) (fun _ ↦ c)
        (fun i ↦ φ (i + 1)) (fun i ↦ p (i + 1)) y → (y 0, deriv y 0) = z' →
      ∀ i : Fin 2,
        Filter.Tendsto (fun t : ℝ ↦ |y t i| ^ 2 + |deriv y t i| ^ 2) l Filter.atTop) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
      ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsCoupledAsymmetricOscillatorSol (fun _ ↦ c) (fun _ ↦ c) φ p x → (x 0, deriv x 0) = z₀ →
        ∀ i : Fin 2,
          Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2) l Filter.atTop := by
  refine ⟨swapPhaseEquiv '' E',
    swapPhaseEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hE'_meas,
    (volume_swapPhaseEquiv_image E').trans hE'_vol, ?_⟩
  rintro z₀ ⟨z', hz', rfl⟩ x hx_sol hx0 i
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ swapEuclideanFin2 (x t)
  have hy_deriv : ∀ t : ℝ, deriv y t = swapEuclideanFin2 (deriv x t) := fun t ↦
    (swapEuclideanFin2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((isCoupledAsymmetricOscillatorSol_iff.mp hx_sol).1 t).hasDerivAt).deriv
  have hy0 : (y 0, deriv y 0) = z' := by
    have h0 : swapPhaseEquiv (x 0, deriv x 0) = z' := by
      simpa [swapPhaseEquiv_invol] using congrArg swapPhaseEquiv hx0
    rw [hy_deriv 0]
    simpa [y, swapPhaseEquiv] using h0
  have hy_blow :=
    hE'_blow z' hz' y (isCoupledAsymmetricOscillatorSol_swap hx_sol) hy0 (i + 1)
  refine hy_blow.congr fun t ↦ ?_
  have hy_val : y t (i + 1) = x t i := by fin_cases i <;> rfl
  have hyd_val : deriv y t (i + 1) = deriv x t i := by
    rw [hy_deriv t]
    fin_cases i <;> rfl
  rw [hy_val, hyd_val]

/-- **Corollary 4.7 (`\label{cor-noJo}`, `main.tex:1157`, second-component degenerate case)**:
In the symmetric linear case `a_i = b_i = n²`, if `fourierMode n (p 1) = 0`, `φ_inf 1 ≠ 0`, and
`|φ_inf 0| < (3 / 16) * ‖fourierMode n (p 0)‖`, then there exist measurable sets
`E_pos, E_neg ⊆ ℝ² × ℝ²` of infinite Lebesgue measure giving future (`t → +∞`) and past
(`t → -∞`) unbounded solutions respectively. -/
theorem symmetric_unbounded_solutions_of_second_fourierMode_zero
    {n : ℕ} (hn : 0 < n)
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (hp1_zero : fourierMode n (p 1) = 0)
    (hφ₁_ne : φ_inf 1 ≠ 0)
    (hφ₀_lt : |φ_inf 0| < (3 / 16 : ℝ) * ‖fourierMode n (p 0)‖) :
    let a : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
    let b : Fin 2 → ℝ := fun _ ↦ (n : ℝ) ^ 2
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
  intro a b
  obtain ⟨⟨E'_pos, hE'pos_meas, hE'pos_vol, hE'pos_blow⟩,
    ⟨E'_neg, hE'neg_meas, hE'neg_vol, hE'neg_blow⟩⟩ :=
    symmetric_unbounded_solutions_of_first_fourierMode_zero hn
      (fun i ↦ hφ_lip (i + 1)) (fun i ↦ hφ_bdd (i + 1)) (fun i ↦ hφ_lim (i + 1))
      (fun i ↦ hp_cont (i + 1)) (fun i ↦ hp_per (i + 1))
      hp1_zero hφ₁_ne hφ₀_lt
  exact ⟨swapPhaseEquiv_blowup hE'pos_meas hE'pos_vol hE'pos_blow,
    swapPhaseEquiv_blowup hE'neg_meas hE'neg_vol hE'neg_blow⟩

/-! ### 3. Concrete symmetric witnesses for Corollaries 4.7 and 4.3 -/

private lemma lipschitz_const_mul_arctan_symm (c : ℝ) :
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

private lemma bdd_and_lim_const_mul_arctan_symm (c : ℝ) :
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

private lemma complex_exp_I_mul_real (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma fourierMode_one_cos : fourierMode 1 Real.cos = (Real.pi : ℂ) := by
  rw [fourierMode_def]
  have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.cos t = Real.pi := by
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * x) / 4) (Real.cos t * Real.cos t) t :=
      fun t ↦ by
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        refine (((hasDerivAt_id t).div_const 2).add (h2.sin.div_const 4)).congr_deriv ?_
        rw [Real.cos_two_mul, sq]
        ring
    have hcont : Continuous fun t : ℝ ↦ Real.cos t * Real.cos t :=
      Real.continuous_cos.mul Real.continuous_cos
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable _ _)]
    rw [show 2 * (2 * Real.pi) = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      mul_zero, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    ring
  have hsin_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.sin t = 0 := by
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ -(Real.cos x * Real.cos x) / 2) (Real.cos t * Real.sin t) t :=
      fun t ↦ by
        refine ((((Real.hasDerivAt_cos t).mul
          (Real.hasDerivAt_cos t)).neg).div_const 2).congr_deriv ?_
        ring
    have hcont : Continuous fun t : ℝ ↦ Real.cos t * Real.sin t :=
      Real.continuous_cos.mul Real.continuous_sin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable _ _)]
    rw [Real.cos_two_pi, Real.cos_zero]
    ring
  have hexpand : ∀ t : ℝ,
      (Real.cos t : ℂ) * Complex.exp (Complex.I * ((1 : ℕ) : ℝ) * (t : ℂ)) =
        ((Real.cos t * Real.cos t : ℝ) : ℂ) +
          ((Real.cos t * Real.sin t : ℝ) : ℂ) * Complex.I := fun t ↦ by
    rw [Nat.cast_one, Complex.ofReal_one, mul_one, complex_exp_I_mul_real]
    push_cast
    ring
  have hc1 : IntervalIntegrable (fun t : ℝ ↦ ((Real.cos t * Real.cos t : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.mul Real.continuous_cos)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.cos t * Real.sin t : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_cos.mul Real.continuous_sin)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun t _ ↦ hexpand t,
    intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hcos_int, hsin_int]
  simp

/-- **Concrete symmetric witness for Corollary 4.7**: For `n = 1`, `a = b = (1, 1)`,
`p₀(t) = cos(2t)`, `p₁(t) = cos t`, `φ₀ = arctan`, and `φ₁ = (1 / 10) arctan`, we have
`fourierMode 1 p₀ = 0`, `‖fourierMode 1 p₁‖ = π`, `φ_inf 0 = π / 2 ≠ 0`, and
`|φ_inf 1| = π / 20 < (3 / 16) π`, witnessing both future and past unboundedness. -/
theorem exists_witness_cor_noJo :
    ∃ (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ),
      (∀ i, LocallyLipschitz (φ i)) ∧
      (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) ∧
      (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
        Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) ∧
      (∀ i, Continuous (p i)) ∧
      (∀ i, Function.Periodic (p i) (2 * Real.pi)) ∧
      fourierMode 1 (p 0) = 0 ∧
      φ_inf 0 ≠ 0 ∧
      |φ_inf 1| < (3 / 16 : ℝ) * ‖fourierMode 1 (p 1)‖ ∧
      (∃ E_pos : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E_pos ∧ MeasureTheory.volume E_pos = ⊤ ∧
        ∀ z₀ ∈ E_pos, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCoupledAsymmetricOscillatorSol (fun _ ↦ 1) (fun _ ↦ 1) φ p x →
          (x 0, deriv x 0) = z₀ →
          ∀ i : Fin 2,
            Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
              Filter.atTop Filter.atTop) ∧
      (∃ E_neg : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E_neg ∧ MeasureTheory.volume E_neg = ⊤ ∧
        ∀ z₀ ∈ E_neg, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCoupledAsymmetricOscillatorSol (fun _ ↦ 1) (fun _ ↦ 1) φ p x →
          (x 0, deriv x 0) = z₀ →
          ∀ i : Fin 2,
            Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
              Filter.atBot Filter.atTop) := by
  let φ : Fin 2 → ℝ → ℝ := ![Real.arctan, fun u ↦ (1 / 10 : ℝ) * Real.arctan u]
  let φ_inf : Fin 2 → ℝ := ![Real.pi / 2, (1 / 10 : ℝ) * (Real.pi / 2)]
  let p : Fin 2 → ℝ → ℝ := ![fun t ↦ Real.cos (2 * t), Real.cos]
  have hφ_lip : ∀ i, LocallyLipschitz (φ i) := fun i ↦ by
    fin_cases i
    · have h0 := lipschitz_const_mul_arctan_symm 1
      have hfun : (fun u : ℝ ↦ (1 : ℝ) * Real.arctan u) = Real.arctan := funext fun _ ↦ one_mul _
      rw [hfun] at h0
      simpa [φ] using h0
    · exact lipschitz_const_mul_arctan_symm (1 / 10)
  have h1 := bdd_and_lim_const_mul_arctan_symm 1
  simp only [one_mul] at h1
  have h2 := bdd_and_lim_const_mul_arctan_symm (1 / 10)
  have hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M := fun i ↦ by
    fin_cases i
    · exact h1.1
    · exact h2.1
  have hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)) := fun i ↦ by
    fin_cases i
    · exact h1.2
    · exact h2.2
  have hp_cont : ∀ i, Continuous (p i) := fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos
  have hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi) := fun i t ↦ by
    fin_cases i
    · dsimp [p]
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    · exact Real.cos_add_two_pi t
  have hp0_mode : fourierMode 1 (p 0) = 0 := by
    rw [fourierMode_def]
    have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * t) * Real.cos t = 0 := by
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun x : ℝ ↦ (Real.sin (3 * x) / 3 + Real.sin x) / 2)
            (Real.cos (2 * t) * Real.cos t) t := fun t ↦ by
        have h3 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
          simpa using (hasDerivAt_id t).const_mul 3
        refine (((h3.sin.div_const 3).add (Real.hasDerivAt_sin t)).div_const 2).congr_deriv ?_
        have h3t : Real.cos (3 * t) =
            Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t := by
          rw [show (3 * t : ℝ) = 2 * t + t by ring, Real.cos_add]
        have h1t : Real.cos t =
            Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * Real.sin t := by
          conv_lhs => rw [show (t : ℝ) = 2 * t - t by ring, Real.cos_sub]
        linarith [h3t, h1t]
      have hcont : Continuous fun t : ℝ ↦ Real.cos (2 * t) * Real.cos t :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul Real.continuous_cos
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      rw [show 3 * (2 * Real.pi) = 0 + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        mul_zero, Real.sin_add_nat_mul_two_pi, Real.sin_two_pi, Real.sin_zero]
      ring
    have hsin_int : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * t) * Real.sin t = 0 := by
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun x : ℝ ↦ (-Real.cos (3 * x) / 3 + Real.cos x) / 2)
            (Real.cos (2 * t) * Real.sin t) t := fun t ↦ by
        have h3 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
          simpa using (hasDerivAt_id t).const_mul 3
        refine ((((h3.cos.neg).div_const 3).add (Real.hasDerivAt_cos t)).div_const 2).congr_deriv ?_
        have h3t : Real.sin (3 * t) =
            Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t := by
          rw [show (3 * t : ℝ) = 2 * t + t by ring, Real.sin_add]
        have h1t : Real.sin t =
            Real.sin (2 * t) * Real.cos t - Real.cos (2 * t) * Real.sin t := by
          conv_lhs => rw [show (t : ℝ) = 2 * t - t by ring, Real.sin_sub]
        linarith [h3t, h1t]
      have hcont : Continuous fun t : ℝ ↦ Real.cos (2 * t) * Real.sin t :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul Real.continuous_sin
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      rw [show 3 * (2 * Real.pi) = 0 + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        mul_zero, Real.cos_add_nat_mul_two_pi, Real.cos_two_pi, Real.cos_zero]
      ring
    have hexpand : ∀ t : ℝ,
        (p 0 t : ℂ) * Complex.exp (Complex.I * ((1 : ℕ) : ℝ) * (t : ℂ)) =
          ((Real.cos (2 * t) * Real.cos t : ℝ) : ℂ) +
            ((Real.cos (2 * t) * Real.sin t : ℝ) : ℂ) * Complex.I := fun t ↦ by
      rw [Nat.cast_one, Complex.ofReal_one, mul_one, complex_exp_I_mul_real]
      dsimp [p]
      push_cast
      ring
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ ((Real.cos (2 * t) * Real.cos t : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          Real.continuous_cos)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable
        (fun t : ℝ ↦ ((Real.cos (2 * t) * Real.sin t : ℝ) : ℂ) * Complex.I)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          Real.continuous_sin)).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun t _ ↦ hexpand t,
      intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      hcos_int, hsin_int]
    simp
  have hp1_mode : fourierMode 1 (p 1) = (Real.pi : ℂ) := fourierMode_one_cos
  have hφ₀_ne : φ_inf 0 ≠ 0 := by dsimp [φ_inf]; positivity
  have hφ₁_lt : |φ_inf 1| < (3 / 16 : ℝ) * ‖fourierMode 1 (p 1)‖ := by
    rw [hp1_mode, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    dsimp [φ_inf]
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨hpos, hneg⟩ :=
    symmetric_unbounded_solutions_of_first_fourierMode_zero one_pos hφ_lip hφ_bdd hφ_lim
      hp_cont hp_per hp0_mode hφ₀_ne hφ₁_lt
  simp only [Nat.cast_one, one_pow] at hpos hneg
  exact ⟨φ, φ_inf, p, hφ_lip, hφ_bdd, hφ_lim, hp_cont, hp_per, hp0_mode, hφ₀_ne, hφ₁_lt,
    hpos, hneg⟩

/-- **Concrete non-vacuity witness for Corollary 4.3** (`\label{cor-piccolo}`): For `n = 1`,
`a = b = (1, 1)`, and `p = (cos, cos)`, each uncoupled scalar resonance function `Φ_i` admits a
simple zero with negative derivative (`fourierMode 1 cos = π ≠ 0`), so Corollary 4.3 yields
`φ_star > 0` below which all admissible couplings produce future unbounded solutions on an
infinite-measure set. -/
theorem exists_witness_cor_piccolo :
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 2 → ℝ → ℝ := fun _ ↦ Real.cos
    (∀ i, IsResonantPair 1 (a i) (b i)) ∧
    (∀ i, Continuous (p i)) ∧
    (∀ i, Function.Periodic (p i) (2 * Real.pi)) ∧
    (∃ ω_star : EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, scalarResonanceFun 1 (a i) (b i) (p i) (ω_star i) = 0) ∧
      (∀ i : Fin 2, deriv (scalarResonanceFun 1 (a i) (b i) (p i)) (ω_star i) < 0)) ∧
    (∃ φ_star > 0,
      ∀ (φ : Fin 2 → ℝ → ℝ) (φ_inf : Fin 2 → ℝ),
        (∀ i, LocallyLipschitz (φ i)) →
        (∀ i, ∃ M, ∀ u, |φ i u| ≤ M) →
        (∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
          Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i))) →
        (∀ i, |φ_inf i| < φ_star) →
        ∃ E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          MeasurableSet E ∧ MeasureTheory.volume E = ⊤ ∧
          ∀ z₀ ∈ E, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsCoupledAsymmetricOscillatorSol a b φ p x → (x 0, deriv x 0) = z₀ →
            ∀ i : Fin 2,
              Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
                Filter.atTop Filter.atTop) := by
  intro a b p
  have h : ∀ i, IsResonantPair 1 (a i) (b i) := fun _ ↦ by
    simpa [a, b] using isResonantPair_sq_self one_pos
  have hp_cont : ∀ i, Continuous (p i) := fun _ ↦ Real.continuous_cos
  have hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi) := fun _ ↦ Real.cos_add_two_pi
  have hp_mode : fourierMode 1 Real.cos ≠ 0 := by
    rw [fourierMode_one_cos]
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  obtain ⟨θ₀, hθ₀_z, hθ₀_d⟩ :=
    (exists_simple_zero_scalarResonanceFun_symm_iff one_pos Real.continuous_cos).mpr hp_mode
  rw [Nat.cast_one, one_pow] at hθ₀_z hθ₀_d
  let ω_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ θ₀
  have hΦ_zero : ∀ i : Fin 2, scalarResonanceFun 1 (a i) (b i) (p i) (ω_star i) = 0 :=
    fun _ ↦ hθ₀_z
  have hΦ_deriv : ∀ i : Fin 2, deriv (scalarResonanceFun 1 (a i) (b i) (p i)) (ω_star i) < 0 :=
    fun _ ↦ hθ₀_d
  exact ⟨h, hp_cont, hp_per, ⟨ω_star, hΦ_zero, hΦ_deriv⟩,
    small_coupling_unbounded_solutions_of_simple_zeros h hp_cont hp_per ω_star hΦ_zero hΦ_deriv⟩

end Papers.arxiv_2103_06699

end
