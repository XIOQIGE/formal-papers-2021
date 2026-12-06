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

public import Papers.arxiv_2108_11741.SpectralODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `L^∞` Maximum Principle and Refutation of `L²` Norm Divergence in Theorems 2.2–2.4

For the periodic fractional-dissipation nonlocal transport equation

`u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)` (`κ ≥ 0`, `0 < α ≤ 1`),

this module proves:

1. **Propagation of reality**: `isRealProfile_of_isLocalH3Solution_real` shows that every
   `IsLocalH3Solution` starting from any real-valued initial datum `IsRealProfile φ` remains
   real-valued on `[0, T)`.
2. **Córdoba--Córdoba pointwise maximum/minimum principle for `Λ^α`** (`0 < α ≤ 1`):
   `fracLaplacian_re_nonneg_of_isMax` and `fracLaplacian_re_nonpos_of_isMin` prove that at any
   global spatial maximum (resp. minimum) `x₀` of a real profile `u ∈ H³`, `(Λ^α u)(x₀) ≥ 0`
   (resp. `≤ 0`), proved via the periodic Poisson kernel identity, Fubini scaling for `0 < α < 1`,
   and dominated convergence as `α → 1⁻`.
3. **Uniform `L^∞` maximum principle and `L²` energy bound**:
   `norm_toContinuousMap_le_of_isLocalH3Solution` proves `‖u(t)‖_{L^∞} ≤ ‖φ‖_{L^∞}` for all
   `t ∈ [0, T)`, whence `intervalIntegral_norm_sq_le_of_isLocalH3Solution` yields the uniform `L²`
   bound `∫_{-π}^π |u(t, x)|^2 dx ≤ 2π ‖φ‖_{L^∞}^2`.
4. **Formal refutation of `‖u(t)‖_{L²} → ∞` (Theorems 2.2–2.4)**:
   `not_tendsto_l2_norm_sq_atTop_of_isLocalH3Solution` and
   `not_tendsto_l2_norm_sq_atTop_of_isOddSineData` establish under standard Lean axioms that no
   real-valued `IsLocalH3Solution` on `[0, T)` (`0 < T`) can satisfy `‖u(t)‖_{L²(-π, π]}^2 → ∞`
   as `t → T⁻`. Consequently, the finite maximal `H³` lifespan `T* < ∞` established in
   `InviscidBlowUp`, `ViscousBlowUp`, and `AnalyticOddBlowUp` is sharp: solutions lose `H³`
   regularity without diverging in `L²`.

## Main declarations

* `Papers.arxiv_2108_11741.isRealProfile_of_isLocalH3Solution_real`: reality propagation for
  arbitrary `IsRealProfile` initial data.
* `Papers.arxiv_2108_11741.fracLaplacian_re_nonneg_of_isMax`,
  `Papers.arxiv_2108_11741.fracLaplacian_re_nonpos_of_isMin`: Córdoba--Córdoba pointwise sign
  principles for `Λ^α` (`0 < α ≤ 1`).
* `Papers.arxiv_2108_11741.norm_toContinuousMap_le_of_isLocalH3Solution`: `L^∞` maximum principle
  `‖u(t)‖_{L^∞} ≤ ‖φ‖_{L^∞}`.
* `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_le_of_isLocalH3Solution`: uniform `L²(-π, π]`
  bound `∫_{-π}^π |u(t, x)|^2 dx ≤ 2π ‖φ‖_{L^∞}^2`.
* `Papers.arxiv_2108_11741.not_tendsto_l2_norm_sq_atTop_of_isLocalH3Solution`,
  `Papers.arxiv_2108_11741.not_tendsto_l2_norm_sq_atTop_of_isOddSineData`: refutations of the
  `‖u(t)‖_{L²} → ∞` claim in Theorems 2.2–2.4 of `main.tex`.

## Source correspondence

* `main.tex`:
  - Theorems 2.2–2.4 (`main.tex:175–196`): formally refutes the
    claimed conclusion `lim_{t → T*} ‖u(t, ·)‖_{L²} = ∞`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-! ### Part 1: Propagation of Reality for Arbitrary `IsRealProfile` Data -/

private lemma linear_ode_zero_of_init_zero_mp {t : ℝ} (ht : 0 ≤ t) (lam : ℂ) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (-lam * f s) (Set.Icc 0 t) s)
    (hf0 : f 0 = 0) : f t = 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ)) * f s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf_cont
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

/-- **Propagation of reality**: every `IsLocalH3Solution` starting from a real-valued `H³` initial
datum (`IsRealProfile φ`) remains real-valued (`IsRealProfile (u t)`) on `[0, T)`. -/
theorem isRealProfile_of_isLocalH3Solution_real {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsRealProfile φ) :
    ∀ t ∈ Set.Ico 0 T, IsRealProfile (u t) := by
  have hcont_coeff : ∀ k : ℤ, ContinuousOn (fun s ↦ (u s).coeff k) (Set.Ico 0 T) := by
    intro k
    have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff k := by
      convert (coeffCLM k : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
      ext a
      simp [coeffCLM_apply]
    exact hc.comp_continuousOn hu.2.2.1
  have hzero : ∀ t ∈ Set.Ico 0 T, (u t).coeff 0 = φ.coeff 0 := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hdiff : (u t).coeff 0 - φ.coeff 0 = 0 := by
      refine linear_ode_zero_of_init_zero_mp ht.1 0
        (((hcont_coeff 0).sub continuousOn_const).mono hsub) (fun s hs ↦ ?_) ?_
      · have hsT : s ∈ Set.Ico 0 T := hsub hs
        have hd0 := ((complex_mode_ode_system hu hsT 0).2.1).mono hsub
        simpa using hd0.sub (hasDerivWithinAt_const s (Set.Icc 0 t) (φ.coeff 0))
      · simp [hu.2.1]
    exact sub_eq_zero.1 hdiff
  have hreal_nat : ∀ n : ℕ, ∀ t ∈ Set.Ico 0 T,
      (u t).coeff (-(n : ℤ)) - starRingEnd ℂ ((u t).coeff n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, neg_zero]
        rw [hzero t ht]
        have h0 := (isRealProfile_iff φ).1 hφ 0
        simp only [neg_zero] at h0
        exact sub_eq_zero.2 h0
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        let lam : ℂ := (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ)
        have hconj_cont : ContinuousOn (fun s ↦ starRingEnd ℂ ((u s).coeff n)) (Set.Icc 0 t) :=
          Complex.continuous_conj.comp_continuousOn ((hcont_coeff n).mono hsub)
        refine linear_ode_zero_of_init_zero_mp ht.1 lam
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
            have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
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
          rw [hu.2.1]
          exact sub_eq_zero.2 ((isRealProfile_iff φ).1 hφ (n : ℤ))
  intro t ht
  rw [isRealProfile_iff]
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact sub_eq_zero.1 (hreal_nat n t ht)
  · rw [neg_neg, sub_eq_zero.1 (hreal_nat n t ht), starRingEnd_self_apply]

/-! ### Part 2: Periodic Poisson Kernel and Córdoba--Córdoba Positivity for `Λ^α` -/

private lemma norm_fourier_two_pi (n : ℤ) (y : AddCircle (2 * π)) :
    ‖fourier (T := 2 * π) n y‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma fourier_two_pi_add_arg (n : ℤ) (x y : AddCircle (2 * π)) :
    fourier (T := 2 * π) n (x + y) =
      fourier (T := 2 * π) n x * fourier (T := 2 * π) n y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

private lemma fourier_two_pi_neg_arg (n : ℤ) (y : AddCircle (2 * π)) :
    fourier (T := 2 * π) n (-y) = fourier (T := 2 * π) (-n) y := by
  rw [fourier_apply, fourier_apply, smul_neg, ← neg_smul]

private lemma fourier_two_pi_neg_index (n : ℤ) (y : AddCircle (2 * π)) :
    fourier (T := 2 * π) (-n) y = (fourier (T := 2 * π) n y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← fourier_add, neg_add_cancel, fourier_zero]

private lemma fourier_two_pi_natCast (n : ℕ) (y : AddCircle (2 * π)) :
    fourier (T := 2 * π) (n : ℤ) y = (fourier (T := 2 * π) 1 y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma fourier_two_pi_neg_natCast (n : ℕ) (y : AddCircle (2 * π)) :
    fourier (T := 2 * π) (-(n : ℤ)) y = ((fourier (T := 2 * π) 1 y)⁻¹) ^ n := by
  rw [fourier_two_pi_neg_index, fourier_two_pi_natCast, inv_pow]

private noncomputable def poissonKernel (r : ℝ) (y : AddCircle (2 * π)) : ℂ :=
  ∑' m : ℤ, ((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y

private lemma summable_norm_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℤ ↦ r ^ m.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨(summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by simp,
    (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by simp⟩

private lemma poissonKernel_eq_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : AddCircle (2 * π)) :
    poissonKernel r y =
      (((1 - r ^ 2) / ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := fourier (T := 2 * π) 1 y
  have hz_norm : ‖z‖ = 1 := norm_fourier_two_pi 1 y
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz_norm]; exact one_ne_zero)
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    rw [← fourier_neg, fourier_two_pi_neg_index]
  have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz_norm, mul_one]
    exact hr1
  have hrzinv_norm : ‖(r : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_inv, hz_norm, inv_one, mul_one]
    exact hr1
  have hpos_sum : HasSum (fun n : ℕ ↦ ((r ^ (n + 1) : ℝ) : ℂ) *
        fourier (T := 2 * π) ((n + 1 : ℕ) : ℤ) y)
      (((r : ℂ) * z) * (1 - (r : ℂ) * z)⁻¹) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one hrz_norm).mul_left ((r : ℂ) * z)
    refine hgeom.congr_fun fun n ↦ ?_
    rw [fourier_two_pi_natCast]
    push_cast [z]
    ring
  have hneg_sum : HasSum (fun n : ℕ ↦ ((r ^ (n + 1) : ℝ) : ℂ) *
        fourier (T := 2 * π) (-((n + 1 : ℕ) : ℤ)) y)
      (((r : ℂ) * z⁻¹) * (1 - (r : ℂ) * z⁻¹)⁻¹) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one hrzinv_norm).mul_left ((r : ℂ) * z⁻¹)
    refine hgeom.congr_fun fun n ↦ ?_
    rw [fourier_two_pi_neg_natCast]
    push_cast [z]
    ring
  have hsum_int : Summable fun m : ℤ ↦
      ((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y := by
    refine Summable.of_norm ?_
    refine (summable_norm_rpow_natAbs hr0 hr1).congr fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
      norm_fourier_two_pi, mul_one]
  have hpos_tsum : (∑' n : ℕ+, ((r ^ (n : ℕ) : ℝ) : ℂ) *
        fourier (T := 2 * π) (n : ℤ) y) =
      ∑' n : ℕ, ((r ^ (n + 1) : ℝ) : ℂ) *
        fourier (T := 2 * π) ((n + 1 : ℕ) : ℤ) y :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦
      ((r ^ (n : ℕ) : ℝ) : ℂ) * fourier (T := 2 * π) (n : ℤ) y)).symm
  have hneg_tsum : (∑' n : ℕ+, ((r ^ (n : ℕ) : ℝ) : ℂ) *
        fourier (T := 2 * π) (-(n : ℤ)) y) =
      ∑' n : ℕ, ((r ^ (n + 1) : ℝ) : ℂ) *
        fourier (T := 2 * π) (-((n + 1 : ℕ) : ℤ)) y :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦
      ((r ^ (n : ℕ) : ℝ) : ℂ) * fourier (T := 2 * π) (-(n : ℤ)) y)).symm
  have hsplit : poissonKernel r y =
      1 + (∑' n : ℕ, ((r ^ (n + 1) : ℝ) : ℂ) *
            fourier (T := 2 * π) ((n + 1 : ℕ) : ℤ) y) +
          (∑' n : ℕ, ((r ^ (n + 1) : ℝ) : ℂ) *
            fourier (T := 2 * π) (-((n + 1 : ℕ) : ℤ)) y) := by
    rw [poissonKernel, tsum_int_eq_zero_add_tsum_pnat hsum_int]
    simp only [Int.natAbs_zero, pow_zero, Complex.ofReal_one, fourier_zero,
      mul_one, Int.natAbs_natCast, Int.natAbs_neg]
    rw [hpos_tsum, hneg_tsum]
  rw [hsplit, hpos_sum.tsum_eq, hneg_sum.tsum_eq]
  have hne1 : 1 - (r : ℂ) * z ≠ 0 := sub_ne_zero.2 (by
    intro heq
    have : ‖(r : ℂ) * z‖ = 1 := by rw [← heq, norm_one]
    linarith [hrz_norm])
  have hne2 : 1 - (r : ℂ) * z⁻¹ ≠ 0 := sub_ne_zero.2 (by
    intro heq
    have : ‖(r : ℂ) * z⁻¹‖ = 1 := by rw [← heq, norm_one]
    linarith [hrzinv_norm])
  have hprod : (1 - (r : ℂ) * z) * (1 - (r : ℂ) * z⁻¹) =
      (‖1 - (r : ℂ) * z‖ : ℂ) ^ 2 := by
    have hstar : 1 - (r : ℂ) * z⁻¹ = starRingEnd ℂ (1 - (r : ℂ) * z) := by
      simp [map_sub, map_mul, Complex.conj_ofReal, hz_conj]
    rw [hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  push_cast
  change 1 + (r : ℂ) * z * (1 - (r : ℂ) * z)⁻¹ + (r : ℂ) * z⁻¹ * (1 - (r : ℂ) * z⁻¹)⁻¹ =
    (1 - (r : ℂ) ^ 2) / (‖1 - (r : ℂ) * z‖ : ℂ) ^ 2
  rw [← hprod, eq_div_iff (mul_ne_zero hne1 hne2)]
  have hbb : (1 - (r : ℂ) * z)⁻¹ * (1 - (r : ℂ) * z) = 1 := inv_mul_cancel₀ hne1
  have hdd : (1 - (r : ℂ) * z⁻¹)⁻¹ * (1 - (r : ℂ) * z⁻¹) = 1 := inv_mul_cancel₀ hne2
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
  linear_combination (r : ℂ) * z * (1 - (r : ℂ) * z⁻¹) * hbb +
    (r : ℂ) * z⁻¹ * (1 - (r : ℂ) * z) * hdd - (r : ℂ) ^ 2 * hzz

private lemma poissonKernel_re_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : AddCircle (2 * π)) :
    0 < (poissonKernel r y).re ∧ (poissonKernel r y).im = 0 := by
  rw [poissonKernel_eq_div hr0 hr1 y]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  refine div_pos (by nlinarith) ?_
  have hnorm_ge : 0 < ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ := by
    have h1 : 1 - r ≤ ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * fourier (T := 2 * π) 1 y)
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        norm_fourier_two_pi] using htri
    linarith
  exact sq_pos_of_pos hnorm_ge

private lemma integral_haar_poissonKernel_mul_fourier {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℤ) :
    ∫ y : AddCircle (2 * π), poissonKernel r y * fourier (T := 2 * π) (-n) y
        ∂AddCircle.haarAddCircle = (r ^ n.natAbs : ℝ) := by
  let f : ℤ → AddCircle (2 * π) → ℂ := fun m y ↦
    ((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y *
      fourier (T := 2 * π) (-n) y
  have hf_cont : ∀ m : ℤ, Continuous (f m) := fun m ↦
    (continuous_const.mul (map_continuous (fourier (T := 2 * π) m))).mul
      (map_continuous (fourier (T := 2 * π) (-n)))
  have hf_int : ∀ m : ℤ, Integrable (f m) AddCircle.haarAddCircle := fun m ↦
    (hf_cont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_sum : Summable fun m : ℤ ↦
      ∫ y : AddCircle (2 * π), ‖f m y‖ ∂AddCircle.haarAddCircle := by
    refine (summable_norm_rpow_natAbs hr0 hr1).congr fun m ↦ ?_
    have hconst : ∀ y : AddCircle (2 * π), ‖f m y‖ = r ^ m.natAbs := fun y ↦ by
      dsimp [f]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
      simp [Circle.norm_coe]
    simp_rw [hconst, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hswap := integral_tsum_of_summable_integral_norm hf_int hf_sum
  have hpoint : ∀ y : AddCircle (2 * π),
      ∑' m : ℤ, f m y = poissonKernel r y * fourier (T := 2 * π) (-n) y := fun y ↦ by
    have hs : Summable fun m : ℤ ↦ ((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y := by
      refine Summable.of_norm ((summable_norm_rpow_natAbs hr0 hr1).congr fun m ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
        norm_fourier_two_pi, mul_one]
    rw [poissonKernel, ← hs.tsum_mul_right]
  simp_rw [hpoint] at hswap
  rw [← hswap]
  have heval : ∀ m : ℤ, ∫ y : AddCircle (2 * π), f m y ∂AddCircle.haarAddCircle =
      if m = n then ((r ^ n.natAbs : ℝ) : ℂ) else 0 := by
    intro m
    have hrew : (fun y : AddCircle (2 * π) ↦ f m y) =
        fun y ↦ ((r ^ m.natAbs : ℝ) : ℂ) *
          (fourier (T := 2 * π) (-n) y * fourier (T := 2 * π) m y) := by
      ext y; dsimp [f]; ring
    rw [hrew, integral_const_mul]
    have hfc : ∫ y : AddCircle (2 * π),
        fourier (T := 2 * π) (-n) y * fourier (T := 2 * π) m y
        ∂AddCircle.haarAddCircle = (Pi.single m (1 : ℂ) : ℤ → ℂ) n := by
      have h := congr_fun (fourierCoeff_fourier (T := 2 * π) m) n
      simpa [fourierCoeff] using h
    rw [hfc]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hnm : n ≠ m := Ne.symm hmn
      simp only [Pi.single_apply, hmn, hnm, ↓reduceIte, mul_zero]
  simp_rw [heval, tsum_ite_eq]

private lemma poisson_diff_re_nonneg {u : CircleSobolev 3 ℂ}
    {x₀ : AddCircle (2 * π)}
    (hmax : ∀ y : AddCircle (2 * π),
      (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re ≤
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ (∑' n : ℤ, ((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
      fourier (T := 2 * π) n x₀ * u.coeff n).re := by
  let r : ℝ := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hnorm_coeff : Summable fun n : ℤ ↦ ‖u.coeff n‖ := summable_norm_coeff hs3 u
  let K : ℝ := ∑' m : ℤ, r ^ m.natAbs
  have hK0 : 0 ≤ K := tsum_nonneg fun _ ↦ pow_nonneg hr0 _
  have hK_bound : ∀ y : AddCircle (2 * π), ‖poissonKernel r y‖ ≤ K := fun y ↦ by
    have hnorm : Summable fun m : ℤ ↦
        ‖((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y‖ :=
      (summable_norm_rpow_natAbs hr0 hr1).congr fun m ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
          norm_fourier_two_pi, mul_one]
    calc ‖poissonKernel r y‖
        ≤ ∑' m : ℤ, ‖((r ^ m.natAbs : ℝ) : ℂ) * fourier (T := 2 * π) m y‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ = K := by
          refine tsum_congr fun m ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
            norm_fourier_two_pi, mul_one]
  let G : ℤ → AddCircle (2 * π) → ℂ := fun n y ↦
    poissonKernel r y * (fourier (T := 2 * π) n x₀ * u.coeff n) *
      (1 - fourier (T := 2 * π) (-n) y)
  have hP_cont : Continuous (poissonKernel r) := by
    have heq : poissonKernel r = fun y ↦
        (((1 - r ^ 2) / ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ ^ 2 : ℝ) : ℂ) :=
      funext (poissonKernel_eq_div hr0 hr1)
    rw [heq]
    refine Complex.continuous_ofReal.comp (Continuous.div continuous_const ?_ fun y ↦ ?_)
    · exact ((continuous_const.sub
        (continuous_const.mul (map_continuous (fourier (T := 2 * π) 1)))).norm).pow 2
    · have h1 : 1 - r ≤ ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * fourier (T := 2 * π) 1 y)
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_fourier_two_pi] using htri
      have hpos : 0 < ‖1 - (r : ℂ) * fourier (T := 2 * π) 1 y‖ := by linarith
      exact pow_ne_zero 2 hpos.ne'
  have hG_int : ∀ n : ℤ, Integrable (G n) AddCircle.haarAddCircle := fun n ↦ by
    have hc : Continuous (G n) :=
      (hP_cont.mul continuous_const).mul
        (continuous_const.sub (map_continuous (fourier (T := 2 * π) (-n))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG_sum : Summable fun n : ℤ ↦
      ∫ y : AddCircle (2 * π), ‖G n y‖ ∂AddCircle.haarAddCircle := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hnorm_coeff.mul_left (2 * K))
    have hle_y : ∀ y : AddCircle (2 * π), ‖G n y‖ ≤ 2 * K * ‖u.coeff n‖ := fun y ↦ by
      have hsub : ‖(1 : ℂ) - fourier (T := 2 * π) (-n) y‖ ≤ 2 := by
        calc ‖(1 : ℂ) - fourier (T := 2 * π) (-n) y‖
            ≤ ‖(1 : ℂ)‖ + ‖fourier (T := 2 * π) (-n) y‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_fourier_two_pi]; norm_num
      calc ‖G n y‖
          = ‖poissonKernel r y‖ * ‖fourier (T := 2 * π) n x₀ * u.coeff n‖ *
              ‖(1 : ℂ) - fourier (T := 2 * π) (-n) y‖ := by
            dsimp [G]; rw [norm_mul, norm_mul]
        _ ≤ K * (1 * ‖u.coeff n‖) * 2 := by
            refine mul_le_mul (mul_le_mul (hK_bound y) ?_ (norm_nonneg _) hK0) hsub
              (norm_nonneg _) (mul_nonneg hK0 (mul_nonneg zero_le_one (norm_nonneg _)))
            rw [norm_mul, norm_fourier_two_pi, one_mul]
        _ = 2 * K * ‖u.coeff n‖ := by ring
    calc ∫ y : AddCircle (2 * π), ‖G n y‖ ∂AddCircle.haarAddCircle
        ≤ ∫ _ : AddCircle (2 * π), 2 * K * ‖u.coeff n‖ ∂AddCircle.haarAddCircle :=
          integral_mono (hG_int n).norm (integrable_const _) hle_y
      _ = 2 * K * ‖u.coeff n‖ := by simp
  have htsum_eq := integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hpoint_G : ∀ y : AddCircle (2 * π), ∑' n : ℤ, G n y =
      poissonKernel r y * (toContinuousMap (2 * π) hs3 u x₀ -
        toContinuousMap (2 * π) hs3 u (x₀ - y)) := fun y ↦ by
    have hx₀ : toContinuousMap (2 * π) hs3 u x₀ =
        ∑' n : ℤ, fourier (T := 2 * π) n x₀ * u.coeff n := by
      simpa [smul_eq_mul] using toContinuousMap_apply (2 * π) hs3 u x₀
    have hxy : toContinuousMap (2 * π) hs3 u (x₀ - y) =
        ∑' n : ℤ, (fourier (T := 2 * π) n x₀ * u.coeff n) *
          fourier (T := 2 * π) (-n) y := by
      rw [toContinuousMap_apply]
      refine tsum_congr fun n ↦ ?_
      change fourier (T := 2 * π) n (x₀ - y) * u.coeff n =
        (fourier (T := 2 * π) n x₀ * u.coeff n) * fourier (T := 2 * π) (-n) y
      rw [sub_eq_add_neg, fourier_two_pi_add_arg, fourier_two_pi_neg_arg]
      ring
    have hs1 : Summable fun n : ℤ ↦ fourier (T := 2 * π) n x₀ * u.coeff n :=
      Summable.of_norm (hnorm_coeff.congr fun n ↦ by
        rw [norm_mul, norm_fourier_two_pi, one_mul])
    have hs2 : Summable fun n : ℤ ↦
        (fourier (T := 2 * π) n x₀ * u.coeff n) * fourier (T := 2 * π) (-n) y :=
      Summable.of_norm (hnorm_coeff.congr fun n ↦ by
        rw [norm_mul, norm_mul, norm_fourier_two_pi, norm_fourier_two_pi, one_mul, mul_one])
    rw [hx₀, hxy, ← hs1.tsum_sub hs2, ← Summable.tsum_mul_left (poissonKernel r y) (hs1.sub hs2)]
    refine tsum_congr fun _ ↦ ?_
    ring
  simp_rw [hpoint_G] at htsum_eq
  have hLHS_eq : ∑' n : ℤ, ∫ y : AddCircle (2 * π), G n y ∂AddCircle.haarAddCircle =
      ∑' n : ℤ, ((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
        fourier (T := 2 * π) n x₀ * u.coeff n := by
    refine tsum_congr fun n ↦ ?_
    have hG_split : (fun y : AddCircle (2 * π) ↦ G n y) =
        fun y ↦ (fourier (T := 2 * π) n x₀ * u.coeff n) *
          (poissonKernel r y - poissonKernel r y * fourier (T := 2 * π) (-n) y) := by
      ext y; dsimp [G]; ring
    have hP_int : Integrable (poissonKernel r) AddCircle.haarAddCircle :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPf_int : Integrable (fun y ↦ poissonKernel r y * fourier (T := 2 * π) (-n) y)
        AddCircle.haarAddCircle :=
      (hP_cont.mul (map_continuous (fourier (T := 2 * π) (-n)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hG_split, integral_const_mul, integral_sub hP_int hPf_int]
    have h0 : ∫ y : AddCircle (2 * π), poissonKernel r y ∂AddCircle.haarAddCircle = 1 := by
      simpa using integral_haar_poissonKernel_mul_fourier hr0 hr1 0
    have hn : ∫ y : AddCircle (2 * π), poissonKernel r y * fourier (T := 2 * π) (-n) y
        ∂AddCircle.haarAddCircle = (r ^ n.natAbs : ℝ) :=
      integral_haar_poissonKernel_mul_fourier hr0 hr1 n
    rw [h0, hn]
    have hr_pow : r ^ n.natAbs = Real.exp (-t * (n.natAbs : ℝ)) := by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hr_pow]
    push_cast
    ring
  let F : AddCircle (2 * π) → ℂ := fun y ↦
    poissonKernel r y * (toContinuousMap (2 * π) hs3 u x₀ -
      toContinuousMap (2 * π) hs3 u (x₀ - y))
  have hF_cont : Continuous F :=
    hP_cont.mul (continuous_const.sub
      ((toContinuousMap (2 * π) hs3 u).continuous.comp (continuous_const.sub continuous_id)))
  have hF_int : Integrable F AddCircle.haarAddCircle :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_nonneg : 0 ≤ (∫ y : AddCircle (2 * π), F y ∂AddCircle.haarAddCircle).re := by
    have hcomm := Complex.reCLM.integral_comp_comm hF_int
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine integral_nonneg fun y ↦ ?_
    have hP := poissonKernel_re_pos hr0 hr1 y
    have hdiff : 0 ≤ (toContinuousMap (2 * π) hs3 u x₀ -
        toContinuousMap (2 * π) hs3 u (x₀ - y)).re := by
      rw [Complex.sub_re, sub_nonneg]
      exact hmax (x₀ - y)
    change 0 ≤ (poissonKernel r y * (toContinuousMap (2 * π) hs3 u x₀ -
      toContinuousMap (2 * π) hs3 u (x₀ - y))).re
    rw [Complex.mul_re, hP.2, zero_mul, sub_zero]
    exact mul_nonneg hP.1.le hdiff
  rw [← htsum_eq, hLHS_eq] at hInt_nonneg
  exact hInt_nonneg

private lemma integrableOn_rpow_mul_one_sub_exp {α m : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hm : 0 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) * (1 - Real.exp (-t * m))) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-1 - α) * (1 - Real.exp (-t * m))) (Set.Ioi 0) :=
    ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.ne')
      ((continuous_const.sub (Real.continuous_exp.comp
        ((continuous_id.neg).mul continuous_const))).continuousOn)
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) * (1 - Real.exp (-t * m))) (Set.Ioc 0 1) := by
    have hdom_int : IntegrableOn (fun t : ℝ ↦ m * t ^ (-α)) (Set.Ioc 0 1) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
      exact hi.const_mul m
    refine hdom_int.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hexp_ge : 1 - t * m ≤ Real.exp (-t * m) := by
      have h := Real.add_one_le_exp (-t * m)
      linarith
    have hsub_nonneg : 0 ≤ 1 - Real.exp (-t * m) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      nlinarith
    have hnorm : ‖t ^ (-1 - α) * (1 - Real.exp (-t * m))‖ =
        t ^ (-1 - α) * (1 - Real.exp (-t * m)) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hsub_nonneg)]
    rw [hnorm]
    calc t ^ (-1 - α) * (1 - Real.exp (-t * m))
        ≤ t ^ (-1 - α) * (t * m) := by
          gcongr
          linarith
      _ = m * (t ^ (-1 - α) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = m * t ^ (-α) := by
          rw [← Real.rpow_add ht0]; ring_nf
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) * (1 - Real.exp (-t * m))) (Set.Ioi 1) := by
    have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom_int.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hsub_nonneg : 0 ≤ 1 - Real.exp (-t * m) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      nlinarith
    have hnorm : ‖t ^ (-1 - α) * (1 - Real.exp (-t * m))‖ =
        t ^ (-1 - α) * (1 - Real.exp (-t * m)) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hsub_nonneg)]
    rw [hnorm]
    calc t ^ (-1 - α) * (1 - Real.exp (-t * m))
        ≤ t ^ (-1 - α) * 1 := by
          gcongr
          linarith [Real.exp_pos (-t * m)]
      _ = t ^ (-1 - α) := mul_one _
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

private lemma integral_Ioi_rpow_mul_one_sub_exp_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-1 - α) * (1 - Real.exp (-t))
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    simpa [f] using integrableOn_rpow_mul_one_sub_exp hα hα1 zero_le_one
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  let c : ℝ := (2 : ℝ) ^ (-1 - α) * (1 - Real.exp (-1))
  have hc : 0 < c := by
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  have hmono_pt : ∀ t ∈ Set.Icc (1 : ℝ) 2, c ≤ f t := fun t ht ↦ by
    have hpow : (2 : ℝ) ^ (-1 - α) ≤ t ^ (-1 - α) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ht.1) ht.2 (by linarith)
    have hexp : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [ht.1])
    have h1 : 0 ≤ 1 - Real.exp (-1) := by rw [sub_nonneg, Real.exp_le_one_iff]; norm_num
    exact mul_le_mul hpow (by linarith) h1 (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one ht.1).le _)
  have hge_icc : c ≤ ∫ t in Set.Icc (1 : ℝ) 2, f t := by
    have h1 : ∫ _ in Set.Icc (1 : ℝ) 2, c = c := by
      simp
      norm_num
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc (1 : ℝ) 2) :=
      integrableOn_const (by simp)
    rw [← h1]
    exact setIntegral_mono_on hc_int (hf_int.mono_set hsub) measurableSet_Icc hmono_pt
  have hicc_le : ∫ t in Set.Icc (1 : ℝ) 2, f t ≤ ∫ t in Set.Ioi (0 : ℝ), f t := by
    refine setIntegral_mono_set hf_int ?_ (ae_of_all volume hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h1 : 0 ≤ 1 - Real.exp (-t) := by rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) h1
  exact lt_of_lt_of_le hc (hge_icc.trans hicc_le)

private lemma integral_Ioi_rpow_mul_one_sub_exp_scale {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ))) =
      (m : ℝ) ^ α * ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Real.zero_rpow hα.ne']
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
  let g : ℝ → ℝ := fun s ↦ s ^ (-1 - α) * (1 - Real.exp (-s))
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi g 0 hm
  rw [mul_zero] at hchg
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), g ((m : ℝ) * t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (m : ℝ) ^ (-1 - α) * (t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    dsimp [g]
    rw [Real.mul_rpow hm.le ht0.le, show -((m : ℝ) * t) = -t * (m : ℝ) by ring]
    ring
  rw [hcongr, integral_const_mul] at hchg
  have hpow_mul : (m : ℝ) ^ (1 + α) * (m : ℝ) ^ (-1 - α) = 1 := by
    rw [← Real.rpow_add hm]
    simp
  have hpow_inv : (m : ℝ) ^ (1 + α) * (m : ℝ)⁻¹ = (m : ℝ) ^ α := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm, show 1 + α + (-1 : ℝ) = α by ring]
  calc ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ)))
      = 1 * ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ))) :=
        (one_mul _).symm
    _ = ((m : ℝ) ^ (1 + α) * (m : ℝ) ^ (-1 - α)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ))) := by rw [hpow_mul]
    _ = (m : ℝ) ^ (1 + α) *
          ((m : ℝ) ^ (-1 - α) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t * (m : ℝ)))) := by ring
    _ = (m : ℝ) ^ (1 + α) * ((m : ℝ)⁻¹ • ∫ x in Set.Ioi (0 : ℝ), g x) := by rw [hchg]
    _ = ((m : ℝ) ^ (1 + α) * (m : ℝ)⁻¹) * ∫ x in Set.Ioi (0 : ℝ), g x := by
          rw [smul_eq_mul]; ring
    _ = (m : ℝ) ^ α * ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t)) := by
          rw [hpow_inv]

private lemma abs_coe_int_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma fracLaplacian_re_nonneg_of_isMax_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {u : CircleSobolev 3 ℂ} {x₀ : AddCircle (2 * π)}
    (hmax : ∀ y : AddCircle (2 * π),
      (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re ≤
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re) :
    0 ≤ (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2)
      (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u) x₀).re := by
  let cα : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 - α) * (1 - Real.exp (-t))
  have hcα : 0 < cα := integral_Ioi_rpow_mul_one_sub_exp_pos hα hα1
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have h2α : (2 : ℝ) + α ≤ 3 := by linarith
  have hfrac_sum : Summable fun n : ℤ ↦ (n.natAbs : ℝ) ^ α * ‖u.coeff n‖ := by
    have hs := summable_norm_coeff hs2 (fracLaplacian (2 * π) hα h2α u)
    refine hs.congr fun n ↦ ?_
    simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  let H : ℤ → ℝ → ℂ := fun n t ↦
    ((t ^ (-1 - α) : ℝ) : ℂ) * ((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
      fourier (T := 2 * π) n x₀ * u.coeff n
  have hH_int : ∀ n : ℤ, Integrable (H n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ))))
        (Set.Ioi 0) :=
      integrableOn_rpow_mul_one_sub_exp hα hα1 (Nat.cast_nonneg _)
    have hrew : (fun t : ℝ ↦ H n t) = fun t ↦
        (fourier (T := 2 * π) n x₀ * u.coeff n) *
          ((t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ))) : ℝ) : ℂ) := by
      ext t
      dsimp [H]
      rw [Complex.ofReal_mul]
      ring
    change Integrable (fun t : ℝ ↦ H n t) (volume.restrict (Set.Ioi 0))
    rw [hrew]
    exact (Complex.ofRealCLM.integrable_comp hint_real).const_mul _
  have hH_sum : Summable fun n : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖H n t‖ := by
    refine hfrac_sum.mul_left cα |>.congr fun n ↦ ?_
    have hrew : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖H n t‖ = ‖u.coeff n‖ * (t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hn0 : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg n.natAbs
      have h1 : 0 ≤ 1 - Real.exp (-t * (n.natAbs : ℝ)) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        nlinarith [ht0, hn0]
      dsimp [H]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_of_nonneg h1]
      simp only [Circle.norm_coe, mul_one]
      ring
    rw [integral_congr_ae hrew, integral_const_mul,
      integral_Ioi_rpow_mul_one_sub_exp_scale hα n.natAbs]
    ring
  have hHre_int : ∀ n : ℤ, Integrable (fun t : ℝ ↦ (H n t).re) (volume.restrict (Set.Ioi 0)) :=
    fun n ↦ Complex.reCLM.integrable_comp (hH_int n)
  have hHre_sum : Summable fun n : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖(H n t).re‖ := by
    refine hH_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine integral_mono (hHre_int n).norm (hH_int n).norm fun t ↦ ?_
    exact Complex.abs_re_le_norm _
  have hswap_re := integral_tsum_of_summable_integral_norm hHre_int hHre_sum
  have hLHS_nonneg : 0 ≤ ∑' n : ℤ, ∫ t in Set.Ioi (0 : ℝ), (H n t).re := by
    rw [hswap_re]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hnorm_coeff : Summable fun n : ℤ ↦ ‖u.coeff n‖ :=
      summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 3) u
    have hs_inner : Summable fun n : ℤ ↦
        ((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
          fourier (T := 2 * π) n x₀ * u.coeff n := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        hnorm_coeff)
      have h1 : ‖((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
        have hnn : 0 ≤ 1 - Real.exp (-t * (n.natAbs : ℝ)) := by
          have hn0 : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg n.natAbs
          rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [ht_pos, hn0]
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        linarith [Real.exp_pos (-t * (n.natAbs : ℝ))]
      calc ‖((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
              fourier (T := 2 * π) n x₀ * u.coeff n‖
          = ‖((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ)‖ *
              ‖fourier (T := 2 * π) n x₀‖ * ‖u.coeff n‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * 1 * ‖u.coeff n‖ := by gcongr; rw [norm_fourier_two_pi]
        _ = ‖u.coeff n‖ := by ring
    have hs_H : Summable fun n : ℤ ↦ H n t := by
      convert hs_inner.mul_left ((t ^ (-1 - α) : ℝ) : ℂ) using 1
      ext n; dsimp [H]; ring
    have hre_tsum : ∑' n : ℤ, (H n t).re = (∑' n : ℤ, H n t).re :=
      (Complex.reCLM.map_tsum hs_H).symm
    have hfactor : ∑' n : ℤ, H n t = ((t ^ (-1 - α) : ℝ) : ℂ) *
        ∑' n : ℤ, ((1 - Real.exp (-t * (n.natAbs : ℝ)) : ℝ) : ℂ) *
          fourier (T := 2 * π) n x₀ * u.coeff n := by
      rw [← hs_inner.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [H]
      ring
    rw [hre_tsum, hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (poisson_diff_re_nonneg hmax ht_pos)
  have hs_intH : Summable fun n : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), H n t :=
    hH_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  have hRHS_re : ∑' n : ℤ, ∫ t in Set.Ioi (0 : ℝ), (H n t).re =
      cα * (toContinuousMap (2 * π) hs2 (fracLaplacian (2 * π) hα h2α u) x₀).re := by
    have hre_sum : ∑' n : ℤ, ∫ t in Set.Ioi (0 : ℝ), (H n t).re =
        (∑' n : ℤ, ∫ t in Set.Ioi (0 : ℝ), H n t).re := by
      have hcomm_n : ∀ n : ℤ, ∫ t in Set.Ioi (0 : ℝ), (H n t).re =
          (∫ t in Set.Ioi (0 : ℝ), H n t).re := fun n ↦
        Complex.reCLM.integral_comp_comm (hH_int n)
      simp_rw [hcomm_n]
      exact (Complex.reCLM.map_tsum hs_intH).symm
    have hRHS_C : ∑' n : ℤ, ∫ t in Set.Ioi (0 : ℝ), H n t =
        (cα : ℂ) * toContinuousMap (2 * π) hs2 (fracLaplacian (2 * π) hα h2α u) x₀ := by
      rw [toContinuousMap_apply, ← Summable.tsum_mul_left (cα : ℂ)]
      · refine tsum_congr fun n ↦ ?_
        have hrew : (fun t : ℝ ↦ H n t) = fun t ↦
            (fourier (T := 2 * π) n x₀ * u.coeff n) *
              ((t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ))) : ℝ) : ℂ) := by
          ext t
          dsimp [H]
          rw [Complex.ofReal_mul]
          ring
        have hint_r := integrableOn_rpow_mul_one_sub_exp hα hα1 (Nat.cast_nonneg n.natAbs)
        have hofReal := Complex.ofRealCLM.integral_comp_comm hint_r
        change ∫ t in Set.Ioi (0 : ℝ),
            ((t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ))) : ℝ) : ℂ) =
          (((∫ t in Set.Ioi (0 : ℝ),
            t ^ (-1 - α) * (1 - Real.exp (-t * (n.natAbs : ℝ))) : ℝ)) : ℂ)
          at hofReal
        rw [hrew, integral_const_mul, hofReal,
          integral_Ioi_rpow_mul_one_sub_exp_scale hα n.natAbs]
        simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul,
          Complex.ofReal_mul]
        ring
      · refine Summable.of_norm (hfrac_sum.congr fun n ↦ ?_)
        simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul,
          norm_mul, norm_fourier_two_pi, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hre_sum, hRHS_C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hRHS_re] at hLHS_nonneg
  exact nonneg_of_mul_nonneg_right hLHS_nonneg hcα

/-- **Córdoba--Córdoba pointwise maximum principle** for `Λ^α` (`0 < α ≤ 1`): if `x₀`
maximizes `x ↦ (toContinuousMap (2 * π) hs3 u x).re` over `AddCircle (2 * π)`, then
`0 ≤ (toContinuousMap (2 * π) hs2 (fracLaplacian (2 * π) hα _ u) x₀).re`. -/
theorem fracLaplacian_re_nonneg_of_isMax {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {u : CircleSobolev 3 ℂ} {x₀ : AddCircle (2 * π)}
    (hmax : ∀ y : AddCircle (2 * π),
      (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re ≤
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re) :
    0 ≤ (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2)
      (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u) x₀).re := by
  rcases lt_or_eq_of_le hα1 with hlt | rfl
  · exact fracLaplacian_re_nonneg_of_isMax_lt_one hα hlt hmax
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have h1_sum : Summable fun n : ℤ ↦ (n.natAbs : ℝ) * ‖u.coeff n‖ := by
    have hs := summable_norm_coeff hs2 (fracLaplacian (2 * π) zero_lt_one (by norm_num) u)
    refine hs.congr fun n ↦ ?_
    simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  let f : ℝ → ℤ → ℂ := fun β n ↦
    (((n.natAbs : ℝ) ^ β : ℝ) : ℂ) * fourier (T := 2 * π) n x₀ * u.coeff n
  have hf_lim : ∀ n : ℤ, Tendsto (fun β : ℝ ↦ f β n) (𝓝[<] (1 : ℝ)) (𝓝 (f 1 n)) := by
    intro n
    have hc : ContinuousAt (fun β : ℝ ↦ (n.natAbs : ℝ) ^ β) 1 :=
      continuousAt_const.rpow continuousAt_id (Or.inr zero_lt_one)
    have hcC : ContinuousAt (fun β : ℝ ↦ f β n) 1 :=
      ((Complex.continuous_ofReal.continuousAt.comp hc).mul continuousAt_const).mul
        continuousAt_const
    exact hcC.tendsto.mono_left nhdsWithin_le_nhds
  have hf_bound : ∀ᶠ β in 𝓝[<] (1 : ℝ), ∀ n : ℤ, ‖f β n‖ ≤ (n.natAbs : ℝ) * ‖u.coeff n‖ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with β hβ n
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simp only [Circle.norm_coe, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow hβ.1.ne']
    have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 hn0
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hβ.2.le
  have htend := tendsto_tsum_of_dominated_convergence h1_sum hf_lim hf_bound
  have htend_re : Tendsto (fun β : ℝ ↦ (∑' n : ℤ, f β n).re) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n : ℤ, f 1 n).re) :=
    (Complex.continuous_re.tendsto _).comp htend
  have hnonneg_ev : ∀ᶠ β in 𝓝[<] (1 : ℝ), 0 ≤ (∑' n : ℤ, f β n).re := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with β hβ
    have h2β : (2 : ℝ) + β ≤ 3 := by linarith [hβ.2]
    have hres := fracLaplacian_re_nonneg_of_isMax_lt_one hβ.1 hβ.2 hmax
    have heq : toContinuousMap (2 * π) hs2
        (fracLaplacian (2 * π) hβ.1 h2β u) x₀ = ∑' n : ℤ, f β n := by
      rw [toContinuousMap_apply]
      refine tsum_congr fun n ↦ ?_
      simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul]
      dsimp [f]
      ring
    rwa [heq] at hres
  have hlim_ge : 0 ≤ (∑' n : ℤ, f 1 n).re := ge_of_tendsto htend_re hnonneg_ev
  have heq1 : toContinuousMap (2 * π) hs2
      (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + 1 ≤ 3) u) x₀ = ∑' n : ℤ, f 1 n := by
    rw [toContinuousMap_apply]
    refine tsum_congr fun n ↦ ?_
    simp only [coeff_fracLaplacian_two_pi, abs_coe_int_eq_natAbs, smul_eq_mul]
    dsimp [f]
    ring
  rwa [heq1]

/-- **Córdoba--Córdoba pointwise minimum principle** for `Λ^α` (`0 < α ≤ 1`): if `x₀`
minimizes `x ↦ (toContinuousMap (2 * π) hs3 u x).re` over `AddCircle (2 * π)`, then
`(toContinuousMap (2 * π) hs2 (fracLaplacian (2 * π) hα _ u) x₀).re ≤ 0`. -/
theorem fracLaplacian_re_nonpos_of_isMin {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {u : CircleSobolev 3 ℂ} {x₀ : AddCircle (2 * π)}
    (hmin : ∀ y : AddCircle (2 * π),
      (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re ≤
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re) :
    (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2)
      (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u) x₀).re ≤ 0 := by
  have hmax : ∀ y : AddCircle (2 * π),
      (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) (-u) y).re ≤
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) (-u) x₀).re := by
    intro y
    simp only [map_neg, ContinuousMap.neg_apply, Complex.neg_re, neg_le_neg_iff]
    exact hmin y
  have hpos := fracLaplacian_re_nonneg_of_isMax hα hα1 hmax
  simp only [map_neg, ContinuousMap.neg_apply, Complex.neg_re, Left.nonneg_neg_iff] at hpos
  exact hpos

/-! ### Part 3: Uniform `L^∞` Maximum Principle and `L²` Bound -/

private lemma derivative_eval_eq_zero_of_real_extremum {u : CircleSobolev 3 ℂ}
    (hu_real : IsRealProfile u) {x₀ : AddCircle (2 * π)}
    (hext : (∀ y : AddCircle (2 * π),
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re ≤
          (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re) ∨
      (∀ y : AddCircle (2 * π),
        (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u x₀).re ≤
          (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) u y).re)) :
    toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2)
      (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) x₀ = 0 := by
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  obtain ⟨r, rfl⟩ := Quotient.exists_rep x₀
  let g : ℝ → ℝ := fun s ↦ (toContinuousMap (2 * π) hs3 u (s : AddCircle (2 * π))).re
  have hd_c : HasDerivAt (fun s : ℝ ↦ toContinuousMap (2 * π) hs3 u (s : AddCircle (2 * π)))
      (toContinuousMap (2 * π) hs2 (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)
        (r : AddCircle (2 * π))) r :=
    hasDerivAt_toContinuousMap (2 * π) hs2 (by norm_num : (2 : ℝ) + 1 ≤ 3) u r
  have hd_r : HasDerivAt g
      (toContinuousMap (2 * π) hs2 (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)
        (r : AddCircle (2 * π))).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd_c
  have hre : (toContinuousMap (2 * π) hs2 (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)
      (r : AddCircle (2 * π))).re = 0 := by
    rcases hext with hmax | hmin
    · have hloc : IsLocalMax g r := Filter.Eventually.of_forall fun s ↦ hmax s
      exact hloc.hasDerivAt_eq_zero hd_r
    · have hloc : IsLocalMin g r := Filter.Eventually.of_forall fun s ↦ hmin s
      exact hloc.hasDerivAt_eq_zero hd_r
  have him : (toContinuousMap (2 * π) hs2 (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)
      (r : AddCircle (2 * π))).im = 0 :=
    (hu_real.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3)).im_toContinuousMap_eq_zero
      (2 * π) hs2 _
  exact Complex.ext hre him

private lemma slope_nonneg_of_isMax_left {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀t₁ : t₀ ≤ t₁)
    (hmax : ∀ s ∈ Set.Icc (0 : ℝ) t₁, f s ≤ f t₀) {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Set.Icc 0 t₁) t₀) : 0 ≤ f' := by
  have htend : Tendsto (slope f t₀) (𝓝[<] t₀) (𝓝 f') := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
    refine ht.mono_left (tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩)
    have hmem : Set.Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht₀
    filter_upwards [hmem] with s hs
    exact ⟨⟨hs.1.le, hs.2.le.trans ht₀t₁⟩, hs.2.ne⟩
  have hnn : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ slope f t₀ s := by
    have hmem : Set.Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht₀
    filter_upwards [hmem] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.2 (hmax s ⟨hs.1.le, hs.2.le.trans ht₀t₁⟩)) (sub_neg.2 hs.2).le
  exact ge_of_tendsto htend hnn

private lemma slope_nonpos_of_isMin_left {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀t₁ : t₀ ≤ t₁)
    (hmin : ∀ s ∈ Set.Icc (0 : ℝ) t₁, f t₀ ≤ f s) {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Set.Icc 0 t₁) t₀) : f' ≤ 0 := by
  have hmax : ∀ s ∈ Set.Icc (0 : ℝ) t₁, -f s ≤ -f t₀ := fun s hs ↦ neg_le_neg (hmin s hs)
  have hpos := slope_nonneg_of_isMax_left ht₀ ht₀t₁ hmax hd.neg
  linarith

/-- **`L^∞` maximum principle**: for every `κ ≥ 0`, `0 < α ≤ 1`, and every `IsLocalH3Solution`
starting from an arbitrary real-valued `H³` initial datum (`IsRealProfile φ`), the uniform norm on
`AddCircle (2 * π)` is non-increasing: `‖u(t, x)‖ ≤ ‖φ‖_{L^∞}` for all `t ∈ [0, T)` and
`x ∈ AddCircle (2 * π)`. -/
theorem norm_toContinuousMap_le_of_isLocalH3Solution {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsRealProfile φ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : AddCircle (2 * π)) :
    ‖toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ≤
      ‖toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) φ‖ := by
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have hu_real := isRealProfile_of_isLocalH3Solution_real hu hφ
  let M₀ : ℝ := ‖toContinuousMap (2 * π) hs3 φ‖
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.2.1]
    exact ContinuousMap.norm_coe_le_norm _ x
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  let U : ℝ × AddCircle (2 * π) → ℝ := fun p ↦
    (toContinuousMap (2 * π) hs3 (u p.1) p.2).re
  have hU_cont : ContinuousOn U (Set.Icc 0 t ×ˢ Set.univ) := by
    have hcont_map : ContinuousOn (fun s ↦ toContinuousMap (2 * π) hs3 (u s)) (Set.Icc 0 t) :=
      (toContinuousMap (2 * π) hs3).continuous.comp_continuousOn (hu.2.2.1.mono hsub)
    have hcont_pair : ContinuousOn (fun p : ℝ × AddCircle (2 * π) ↦
        (toContinuousMap (2 * π) hs3 (u p.1), p.2)) (Set.Icc 0 t ×ˢ Set.univ) :=
      (hcont_map.comp continuousOn_fst (fun _ hp ↦ (Set.mem_prod.1 hp).1)).prodMk continuousOn_snd
    exact Complex.continuous_re.comp_continuousOn
      (continuous_eval.comp_continuousOn hcont_pair)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set (AddCircle (2 * π)))) :=
    isCompact_Icc.prod isCompact_univ
  have hne : (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set (AddCircle (2 * π)))).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, ht.1⟩, Set.mem_univ 0⟩⟩
  have heval_deriv : ∀ t₀ ∈ Set.Icc (0 : ℝ) t, ∀ x₀ : AddCircle (2 * π),
      HasDerivWithinAt (fun s ↦ U (s, x₀))
        (toContinuousMap (2 * π) hs2 (nonlocalTransportRHS κ α hα hα1 (u t₀)) x₀).re
        (Set.Icc 0 t) t₀ := by
    intro t₀ ht₀ x₀
    let evalRe : CircleSobolev 2 ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp
        (((ContinuousMap.evalCLM ℂ x₀).restrictScalars ℝ).comp
          ((toContinuousMap (2 * π) hs2).restrictScalars ℝ))
    have hd := (evalRe.hasFDerivAt).comp_hasDerivWithinAt t₀
      ((hu.2.2.2 t₀ (hsub ht₀)).mono hsub)
    refine hd.congr (fun s _ ↦ ?_) ?_
    · simp [evalRe, U, toContinuousMap_inclusion (2 * π) hs2 (by norm_num : (2 : ℝ) ≤ 3)]
    · simp [evalRe, U, toContinuousMap_inclusion (2 * π) hs2 (by norm_num : (2 : ℝ) ≤ 3)]
  have hupper_eps : ∀ ε : ℝ, 0 < ε → U (t, x) ≤ M₀ + ε * t := by
    intro ε hε
    let V : ℝ × AddCircle (2 * π) → ℝ := fun p ↦ U p - ε * p.1
    have hV_cont : ContinuousOn V (Set.Icc 0 t ×ˢ Set.univ) :=
      hU_cont.sub (continuousOn_const.mul continuousOn_fst)
    obtain ⟨⟨t₀, x₀⟩, hp₀, hmax⟩ := hcomp.exists_isMaxOn hne hV_cont
    have ht₀_mem : t₀ ∈ Set.Icc 0 t := (Set.mem_prod.1 hp₀).1
    rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
    · have htx : (t, x) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
        ⟨⟨ht.1, le_rfl⟩, Set.mem_univ x⟩
      have hle : V (t, x) ≤ V (0, x₀) := hmax htx
      have hU0 : U (0, x₀) ≤ M₀ := by
        dsimp [U]
        rw [hu.2.1]
        exact (Complex.re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ x₀)
      dsimp [V] at hle
      linarith
    · exfalso
      have hx_max : ∀ y : AddCircle (2 * π), U (t₀, y) ≤ U (t₀, x₀) := fun y ↦ by
        have hy : (t₀, y) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
          ⟨ht₀_mem, Set.mem_univ y⟩
        have h := hmax hy
        dsimp [V] at h
        linarith
      have hdx₀ : toContinuousMap (2 * π) hs2
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (u t₀)) x₀ = 0 :=
        derivative_eval_eq_zero_of_real_extremum (hu_real t₀ (hsub ht₀_mem)) (Or.inl hx_max)
      have hfrac : 0 ≤ (toContinuousMap (2 * π) hs2
          (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) (u t₀)) x₀).re :=
        fracLaplacian_re_nonneg_of_isMax hα hα1 hx_max
      have hrhs_le : (toContinuousMap (2 * π) hs2
          (nonlocalTransportRHS κ α hα hα1 (u t₀)) x₀).re ≤ 0 := by
        rw [nonlocalTransportRHS_def, map_sub, map_smul, ContinuousMap.sub_apply,
          ContinuousMap.smul_apply, toContinuousMap_mul, ContinuousMap.mul_apply, hdx₀, mul_zero,
          zero_sub, Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact neg_nonpos.2 (mul_nonneg hκ hfrac)
      have hVd := (heval_deriv t₀ ht₀_mem x₀).sub
        ((hasDerivWithinAt_id t₀ (Set.Icc 0 t)).const_mul ε)
      have hV_nonneg := slope_nonneg_of_isMax_left ht₀_pos ht₀_mem.2 (fun s hs ↦ by
        have hs_mem : (s, x₀) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
          ⟨hs, Set.mem_univ x₀⟩
        exact hmax hs_mem) hVd
      linarith
  have hlower_eps : ∀ ε : ℝ, 0 < ε → -M₀ - ε * t ≤ U (t, x) := by
    intro ε hε
    let V : ℝ × AddCircle (2 * π) → ℝ := fun p ↦ U p + ε * p.1
    have hV_cont : ContinuousOn V (Set.Icc 0 t ×ˢ Set.univ) :=
      hU_cont.add (continuousOn_const.mul continuousOn_fst)
    obtain ⟨⟨t₀, x₀⟩, hp₀, hmin⟩ := hcomp.exists_isMinOn hne hV_cont
    have ht₀_mem : t₀ ∈ Set.Icc 0 t := (Set.mem_prod.1 hp₀).1
    rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
    · have htx : (t, x) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
        ⟨⟨ht.1, le_rfl⟩, Set.mem_univ x⟩
      have hle : V (0, x₀) ≤ V (t, x) := hmin htx
      have hU0 : -M₀ ≤ U (0, x₀) := by
        dsimp [U]
        rw [hu.2.1]
        have h1 : |(toContinuousMap (2 * π) hs3 φ x₀).re| ≤ M₀ :=
          (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ x₀)
        linarith [(abs_le.1 h1).1]
      dsimp [V] at hle
      linarith
    · exfalso
      have hx_min : ∀ y : AddCircle (2 * π), U (t₀, x₀) ≤ U (t₀, y) := fun y ↦ by
        have hy : (t₀, y) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
          ⟨ht₀_mem, Set.mem_univ y⟩
        have h := hmin hy
        dsimp [V] at h
        linarith
      have hdx₀ : toContinuousMap (2 * π) hs2
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (u t₀)) x₀ = 0 :=
        derivative_eval_eq_zero_of_real_extremum (hu_real t₀ (hsub ht₀_mem)) (Or.inr hx_min)
      have hfrac : (toContinuousMap (2 * π) hs2
          (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) (u t₀)) x₀).re ≤ 0 :=
        fracLaplacian_re_nonpos_of_isMin hα hα1 hx_min
      have hrhs_ge : 0 ≤ (toContinuousMap (2 * π) hs2
          (nonlocalTransportRHS κ α hα hα1 (u t₀)) x₀).re := by
        rw [nonlocalTransportRHS_def, map_sub, map_smul, ContinuousMap.sub_apply,
          ContinuousMap.smul_apply, toContinuousMap_mul, ContinuousMap.mul_apply, hdx₀, mul_zero,
          zero_sub, Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hκ hfrac)
      have hVd := (heval_deriv t₀ ht₀_mem x₀).add
        ((hasDerivWithinAt_id t₀ (Set.Icc 0 t)).const_mul ε)
      have hV_nonpos := slope_nonpos_of_isMin_left ht₀_pos ht₀_mem.2 (fun s hs ↦ by
        have hs_mem : (s, x₀) ∈ Set.Icc 0 t ×ˢ (Set.univ : Set (AddCircle (2 * π))) :=
          ⟨hs, Set.mem_univ x₀⟩
        exact hmin hs_mem) hVd
      linarith
  have hU_upper : U (t, x) ≤ M₀ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have he := hupper_eps (η / t) (div_pos hη ht_pos)
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at he
  have hU_lower : -M₀ ≤ U (t, x) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have he := hlower_eps (η / t) (div_pos hη ht_pos)
    rw [div_mul_cancel₀ _ ht_pos.ne'] at he
    linarith
  have him0 : (toContinuousMap (2 * π) hs3 (u t) x).im = 0 :=
    (hu_real t ht).im_toContinuousMap_eq_zero (2 * π) hs3 x
  have hnorm_eq : ‖toContinuousMap (2 * π) hs3 (u t) x‖ = |U (t, x)| := by
    have hz : toContinuousMap (2 * π) hs3 (u t) x = ((U (t, x) : ℝ) : ℂ) :=
      Complex.ext rfl him0
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact abs_le.2 ⟨hU_lower, hU_upper⟩

/-! ### Part 4: Uniform `L²` Energy Bound and Formal Refutation of `‖u(t)‖_{L²} → ∞` -/

/-- **Uniform `L²(-π, π]` energy bound**: for every `κ ≥ 0`, `0 < α ≤ 1`, and every
`IsLocalH3Solution` starting from any real-valued `H³` initial datum (`IsRealProfile φ`),
`∫ x in -π..π, ‖u(t, x)‖^2 dx ≤ 2 π ‖φ‖_{L^∞}^2` for every `t ∈ [0, T)`. -/
theorem intervalIntegral_norm_sq_le_of_isLocalH3Solution {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsRealProfile φ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 ≤
      2 * Real.pi * ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) φ‖ ^ 2 := by
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hle : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      ‖toContinuousMap (2 * Real.pi) hs3 (u t) x‖ ^ 2 ≤
        ‖toContinuousMap (2 * Real.pi) hs3 φ‖ ^ 2 := fun x _ ↦ by
    have hn := norm_toContinuousMap_le_of_isLocalH3Solution hκ hu hφ ht x
    gcongr
  have hcont : Continuous fun x : ℝ ↦
      ‖toContinuousMap (2 * Real.pi) hs3 (u t) x‖ ^ 2 :=
    ((toContinuousMap (2 * Real.pi) hs3 (u t)).continuous.comp continuous_quotient_mk').norm.pow 2
  calc ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs3 (u t) x‖ ^ 2
      ≤ ∫ _ in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs3 φ‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hcont.intervalIntegrable (-Real.pi) Real.pi)
          (continuous_const.intervalIntegrable (-Real.pi) Real.pi) hle
    _ = 2 * Real.pi * ‖toContinuousMap (2 * Real.pi) hs3 φ‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- **Formal refutation of `‖u(t)‖_{L²} → ∞` (Theorems 2.2–2.4)**: no `IsLocalH3Solution` on
`[0, T)` starting from a real-valued `H³` initial datum (`IsRealProfile φ`) can satisfy
`‖u(t)‖_{L²(-π, π]}^2 → ∞` as `t → T⁻`. -/
theorem not_tendsto_l2_norm_sq_atTop_of_isLocalH3Solution {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsRealProfile φ) :
    ¬ Tendsto (fun t ↦ ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2)
      (𝓝[<] T) atTop := by
  intro htend
  let B : ℝ := 2 * Real.pi *
    ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) φ‖ ^ 2
  have hmem1 : ∀ᶠ t in 𝓝[<] T,
      ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 ≤ B := by
    have hIoo : Set.Ioo (0 : ℝ) T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hu.1
    filter_upwards [hIoo] with t ht
    exact intervalIntegral_norm_sq_le_of_isLocalH3Solution hκ hu hφ ⟨ht.1.le, ht.2⟩
  have hmem2 : ∀ᶠ t in 𝓝[<] T, B + 1 ≤
      ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 :=
    htend (Filter.Ici_mem_atTop (B + 1))
  obtain ⟨t, ht1, ht2⟩ := (hmem1.and hmem2).exists
  linarith

/-- Specialization of `not_tendsto_l2_norm_sq_atTop_of_isLocalH3Solution` to arbitrary odd
sine-series initial data `IsOddSineData A φ`. -/
theorem not_tendsto_l2_norm_sq_atTop_of_isOddSineData {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ}
    {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ) :
    ¬ Tendsto (fun t ↦ ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2)
      (𝓝[<] T) atTop :=
  not_tendsto_l2_norm_sq_atTop_of_isLocalH3Solution hκ hu hφ.1

end Papers.arxiv_2108_11741
