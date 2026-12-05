module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.Defs
public import Papers.arxiv_2111_01433.FourierODE
public import Papers.arxiv_2111_01433.FourierSobolev

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Homogeneous Propagator on `H¹(ℝⁿ) × L²(ℝⁿ)`

Two-parameter linear propagator on `H¹(ℝⁿ) × L²(ℝⁿ)` for the strongly damped wave equation

`u_{tt} - Δu - (1 + t)^{-β} Δu_t = 0` (`t > 0`, `x ∈ ℝⁿ`).

## Main declarations

* `duhamelKernel`, `duhamelKernelVel`: Duhamel kernel `S(t, s)`
  and its velocity `∂_t S(t, s)`.
* `homFlow`, `homVel`, `linearPropagator`:
  two-parameter propagator on `H¹(ℝⁿ) × L²(ℝⁿ)`, Fourier action formulas
  (`fourier_homFlow_eq_of_nonneg`, `fourier_homVel_eq_of_nonneg`, `fourier_homFlow_zero`,
  `fourier_homVel_zero`, `fourier_duhamelKernel_eq_of_nonneg`,
  `fourier_duhamelKernelVel_eq_of_nonneg`), cocycle law (`linearPropagator_comp`,
  `homFlow_comp_duhamel`, `homVel_comp_duhamel`), joint continuity, and time differentiability
  (`hasDerivWithinAt_h1ValueL_homFlow`, `contDiffOn_h1ValueL_homFlow`).
* `Papers.arxiv_2111_01433.norm_sq_homVel_add_norm_sq_h1GradL_le`,
  `norm_h1ValueL_homFlow_le`, `norm_duhamelKernel_le`,
  `norm_duhamelKernelVel_le`, `homFlow_add_homVel_le`:
  sharp energy estimates and linear growth bounds on `H¹(ℝⁿ) × L²(ℝⁿ)`.

## Source correspondence

* Linear homogeneous problem and energy-space propagator (`\label{LHC}`, `\label{eq2.1}`,
  `\label{rmk2.1}`).
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace

namespace Papers.arxiv_2111_01433

variable {n : ℕ}

/-! ### Clamped time coordinates and Fourier multiplier builders -/

private def clampS (s : ℝ) : ℝ :=
  max s 0

private def clampT (t s : ℝ) : ℝ :=
  max t (max s 0)

private lemma clampS_nonneg (s : ℝ) : 0 ≤ clampS s :=
  le_max_right s 0

private lemma clampS_le_clampT (t s : ℝ) : clampS s ≤ clampT t s :=
  le_max_right t (max s 0)

private lemma clampS_eq_self {s : ℝ} (hs : 0 ≤ s) : clampS s = s :=
  max_eq_left hs

private lemma clampT_eq_self {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : clampT t s = t := by
  rw [clampT, max_eq_left hs, max_eq_left hst]

private lemma clampT_self (s : ℝ) : clampT s s = clampS s := by
  rw [clampT, clampS]
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs, max_eq_right hs]
  · rw [max_eq_left hs, max_self]

private lemma continuous_clampS : Continuous clampS :=
  continuous_id.max continuous_const

private lemma continuous_clampT : Continuous (fun p : ℝ × ℝ ↦ clampT p.1 p.2) :=
  continuous_fst.max (continuous_snd.max continuous_const)

private lemma radial_even (n : ℕ) (m : ℝ → ℝ) :
    (fun ξ : Space n ↦ m (2 * π * ‖-ξ‖)) =ᵐ[volume] fun ξ : Space n ↦ m (2 * π * ‖ξ‖) :=
  .of_forall fun ξ ↦ by simp only [norm_neg]

private lemma radial_memLp (n : ℕ) (m : ℝ → ℝ) (hm : Continuous m) {C : ℝ}
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) :
    MemLp (fun ξ : Space n ↦ m (2 * π * ‖ξ‖)) (⊤ : ℝ≥0∞) (volume : Measure (Space n)) :=
  memLp_radial_top hm hm_bound

private lemma realRadialMultiplier_eq_realEvenMultiplier {m : ℝ → ℝ} (hm : Continuous m)
    {C : ℝ} (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (f : L2Space n) :
    realRadialMultiplier n hm hm_bound f =
      realEvenMultiplier n (radial_memLp n m hm hm_bound) (radial_even n m) f := by
  apply toComplexL2_injective n
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_toComplexL2_realRadialMultiplier hm hm_bound f,
    fourier_toComplexL2_realEvenMultiplier (radial_memLp n m hm hm_bound) (radial_even n m) f] with
    ξ h1 h2
  exact h1.trans h2.symm

private lemma radial_ae_bound {m : ℝ → ℝ} {C : ℝ} (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) :
    ∀ᵐ ξ ∂(volume : Measure (Space n)), |m (2 * π * ‖ξ‖)| ≤ C :=
  .of_forall fun ξ ↦ hm_bound _ (mul_nonneg (by positivity) (norm_nonneg ξ))

private lemma radial_mul_ae_bound {m : ℝ → ℝ} {C : ℝ}
    (hm_bound : ∀ r : ℝ, 0 ≤ r → r * |m r| ≤ C) :
    ∀ᵐ ξ ∂(volume : Measure (Space n)), (2 * π * ‖ξ‖) * |m (2 * π * ‖ξ‖)| ≤ C :=
  .of_forall fun ξ ↦ hm_bound _ (mul_nonneg (by positivity) (norm_nonneg ξ))

private def h1OpOfRadialFun (n : ℕ) {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (u : H1Space n) : H1Space n :=
  (exists_h1_realEvenMultiplier (radial_memLp n m hm hm_bound) (radial_even n m) hC
    (radial_ae_bound hm_bound) u).choose

private lemma h1OpOfRadialFun_spec {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (u : H1Space n) :
    h1ValueL n (h1OpOfRadialFun n hm hC hm_bound u) =
      realEvenMultiplier n (radial_memLp n m hm hm_bound) (radial_even n m) (h1ValueL n u) ∧
      ‖h1GradL n (h1OpOfRadialFun n hm hC hm_bound u)‖ ≤ C * ‖h1GradL n u‖ :=
  (exists_h1_realEvenMultiplier (radial_memLp n m hm hm_bound) (radial_even n m) hC
    (radial_ae_bound hm_bound) u).choose_spec

private lemma h1OpOfRadialFun_add {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (u v : H1Space n) :
    h1OpOfRadialFun n hm hC hm_bound (u + v) =
      h1OpOfRadialFun n hm hC hm_bound u + h1OpOfRadialFun n hm hC hm_bound v := by
  apply h1ValueL_injective n
  rw [(h1OpOfRadialFun_spec hm hC hm_bound (u + v)).1, (h1ValueL n).map_add,
    (realEvenMultiplier n _ _).map_add, (h1ValueL n).map_add,
    (h1OpOfRadialFun_spec hm hC hm_bound u).1, (h1OpOfRadialFun_spec hm hC hm_bound v).1]

private lemma h1OpOfRadialFun_smul {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (c : ℝ) (u : H1Space n) :
    h1OpOfRadialFun n hm hC hm_bound (c • u) = c • h1OpOfRadialFun n hm hC hm_bound u := by
  apply h1ValueL_injective n
  rw [(h1OpOfRadialFun_spec hm hC hm_bound (c • u)).1, (h1ValueL n).map_smul,
    (realEvenMultiplier n _ _).map_smul, (h1ValueL n).map_smul,
    (h1OpOfRadialFun_spec hm hC hm_bound u).1]

private def h1OpOfRadialBound (n : ℕ) {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) : H1Space n →L[ℝ] H1Space n :=
  let L : H1Space n →ₗ[ℝ] H1Space n :=
    { toFun := h1OpOfRadialFun n hm hC hm_bound
      map_add' := h1OpOfRadialFun_add hm hC hm_bound
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]
        exact h1OpOfRadialFun_smul hm hC hm_bound c u }
  L.mkContinuous C fun u ↦ by
    have hval : ‖h1ValueL n (h1OpOfRadialFun n hm hC hm_bound u)‖ ≤ C * ‖h1ValueL n u‖ := by
      rw [(h1OpOfRadialFun_spec hm hC hm_bound u).1]
      exact norm_realEvenMultiplier_le (radial_memLp n m hm hm_bound) (radial_even n m) hC
        (radial_ae_bound hm_bound) (h1ValueL n u)
    have hgrad : ‖h1GradL n (h1OpOfRadialFun n hm hC hm_bound u)‖ ≤ C * ‖h1GradL n u‖ :=
      (h1OpOfRadialFun_spec hm hC hm_bound u).2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
    change ‖h1OpOfRadialFun n hm hC hm_bound u‖ ^ 2 ≤ (C * ‖u‖) ^ 2
    rw [norm_sq_h1Space (h1OpOfRadialFun n hm hC hm_bound u), mul_pow, norm_sq_h1Space u]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hval 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
    rw [mul_pow] at h1 h2
    linarith

private lemma h1ValueL_h1OpOfRadialBound {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (u : H1Space n) :
    h1ValueL n (h1OpOfRadialBound n hm hC hm_bound u) =
      realEvenMultiplier n (radial_memLp n m hm hm_bound) (radial_even n m) (h1ValueL n u) :=
  (h1OpOfRadialFun_spec hm hC hm_bound u).1

private def h1OpOfMulRadialFun (n : ℕ) {m : ℝ → ℝ} (hm : Continuous m) {C₀ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hm_bound₀ : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C₀)
    (hm_bound₁ : ∀ r : ℝ, 0 ≤ r → r * |m r| ≤ C₁) (f : L2Space n) : H1Space n :=
  (exists_h1_of_mul_realEvenMultiplier (radial_memLp n m hm hm_bound₀) (radial_even n m) hC₁
    (radial_mul_ae_bound hm_bound₁) f).choose

private lemma h1OpOfMulRadialFun_spec {m : ℝ → ℝ} (hm : Continuous m) {C₀ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hm_bound₀ : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C₀)
    (hm_bound₁ : ∀ r : ℝ, 0 ≤ r → r * |m r| ≤ C₁) (f : L2Space n) :
    h1ValueL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f) =
      realEvenMultiplier n (radial_memLp n m hm hm_bound₀) (radial_even n m) f ∧
      ‖h1GradL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f)‖ ≤ C₁ * ‖f‖ :=
  (exists_h1_of_mul_realEvenMultiplier (radial_memLp n m hm hm_bound₀) (radial_even n m) hC₁
    (radial_mul_ae_bound hm_bound₁) f).choose_spec

private def h1OpOfMulRadialBound (n : ℕ) {m : ℝ → ℝ} (hm : Continuous m) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hm_bound₀ : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C₀)
    (hm_bound₁ : ∀ r : ℝ, 0 ≤ r → r * |m r| ≤ C₁) : L2Space n →L[ℝ] H1Space n :=
  let hm_mem := radial_memLp n m hm hm_bound₀
  let hm_even := radial_even n m
  let L : L2Space n →ₗ[ℝ] H1Space n :=
    { toFun := h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁
      map_add' := fun f g ↦ by
        apply h1ValueL_injective n
        calc h1ValueL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ (f + g))
            = realEvenMultiplier n hm_mem hm_even (f + g) :=
                (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ (f + g)).1
          _ = realEvenMultiplier n hm_mem hm_even f +
                realEvenMultiplier n hm_mem hm_even g :=
                (realEvenMultiplier n hm_mem hm_even).map_add f g
          _ = h1ValueL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f +
                h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ g) := by
                rw [(h1ValueL n).map_add,
                  (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ f).1,
                  (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ g).1]
      map_smul' := fun c f ↦ by
        apply h1ValueL_injective n
        rw [RingHom.id_apply]
        calc h1ValueL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ (c • f))
            = realEvenMultiplier n hm_mem hm_even (c • f) :=
                (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ (c • f)).1
          _ = c • realEvenMultiplier n hm_mem hm_even f :=
                (realEvenMultiplier n hm_mem hm_even).map_smul c f
          _ = h1ValueL n (c • h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f) := by
                rw [(h1ValueL n).map_smul,
                  (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ f).1] }
  L.mkContinuous √(C₀ ^ 2 + C₁ ^ 2) fun f ↦ by
    have hval :
        ‖h1ValueL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f)‖ ≤ C₀ * ‖f‖ := by
      rw [(h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ f).1]
      exact norm_realEvenMultiplier_le hm_mem hm_even hC₀ (radial_ae_bound hm_bound₀) f
    have hgrad :
        ‖h1GradL n (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f)‖ ≤ C₁ * ‖f‖ :=
      (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ f).2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    change ‖h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f‖ ^ 2 ≤
      (√(C₀ ^ 2 + C₁ ^ 2) * ‖f‖) ^ 2
    rw [norm_sq_h1Space (h1OpOfMulRadialFun n hm hC₁ hm_bound₀ hm_bound₁ f), mul_pow,
      Real.sq_sqrt (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hval 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
    rw [mul_pow] at h1 h2
    linarith

private lemma h1ValueL_h1OpOfMulRadialBound {m : ℝ → ℝ} (hm : Continuous m) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hm_bound₀ : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C₀)
    (hm_bound₁ : ∀ r : ℝ, 0 ≤ r → r * |m r| ≤ C₁) (f : L2Space n) :
    h1ValueL n (h1OpOfMulRadialBound n hm hC₀ hC₁ hm_bound₀ hm_bound₁ f) =
      realEvenMultiplier n (radial_memLp n m hm hm_bound₀) (radial_even n m) f :=
  (h1OpOfMulRadialFun_spec hm hC₁ hm_bound₀ hm_bound₁ f).1

/-! ### Two-parameter propagator on `H¹(ℝⁿ) × L²(ℝⁿ)` -/

private lemma continuous_odeEntry00_freq (β t s : ℝ) :
    Continuous (fun r ↦ odeEntry00 β r t s) :=
  (continuous_odeEntry00_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (t, s)))

private lemma continuous_odeEntry01_freq (β t s : ℝ) :
    Continuous (fun r ↦ odeEntry01 β r t s) :=
  (continuous_odeEntry01_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (t, s)))

private lemma continuous_odeEntry10_freq (β t s : ℝ) :
    Continuous (fun r ↦ odeEntry10 β r t s) :=
  (continuous_odeEntry10_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (t, s)))

private lemma continuous_odeEntry11_freq (β t s : ℝ) :
    Continuous (fun r ↦ odeEntry11 β r t s) :=
  (continuous_odeEntry11_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (t, s)))

private lemma memLp_odeEntry00 (n : ℕ) (β t s : ℝ) :
    MemLp (fun ξ : Space n ↦ odeEntry00 β (2 * π * ‖ξ‖) (clampT t s) (clampS s))
      (⊤ : ℝ≥0∞) (volume : Measure (Space n)) :=
  radial_memLp n _ (continuous_odeEntry00_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry00_le_one β r (clampS_nonneg s) (clampS_le_clampT t s))

private lemma memLp_odeEntry01 (n : ℕ) (β t s : ℝ) :
    MemLp (fun ξ : Space n ↦ odeEntry01 β (2 * π * ‖ξ‖) (clampT t s) (clampS s))
      (⊤ : ℝ≥0∞) (volume : Measure (Space n)) :=
  radial_memLp n _ (continuous_odeEntry01_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry01_le_sub β r (clampS_nonneg s) (clampS_le_clampT t s))

private lemma memLp_odeEntry10 (n : ℕ) (β t s : ℝ) :
    MemLp (fun ξ : Space n ↦ odeEntry10 β (2 * π * ‖ξ‖) (clampT t s) (clampS s))
      (⊤ : ℝ≥0∞) (volume : Measure (Space n)) :=
  radial_memLp n _ (continuous_odeEntry10_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry10_le_max β r (clampS_nonneg s) (clampS_le_clampT t s))

private lemma memLp_odeEntry11 (n : ℕ) (β t s : ℝ) :
    MemLp (fun ξ : Space n ↦ odeEntry11 β (2 * π * ‖ξ‖) (clampT t s) (clampS s))
      (⊤ : ℝ≥0∞) (volume : Measure (Space n)) :=
  radial_memLp n _ (continuous_odeEntry11_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry11_le_one β r (clampS_nonneg s) (clampS_le_clampT t s))

private lemma even_odeEntry00 (n : ℕ) (β t s : ℝ) :
    (fun ξ : Space n ↦ odeEntry00 β (2 * π * ‖-ξ‖) (clampT t s) (clampS s)) =ᵐ[volume]
      fun ξ : Space n ↦ odeEntry00 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) :=
  radial_even n (fun r ↦ odeEntry00 β r (clampT t s) (clampS s))

private lemma even_odeEntry01 (n : ℕ) (β t s : ℝ) :
    (fun ξ : Space n ↦ odeEntry01 β (2 * π * ‖-ξ‖) (clampT t s) (clampS s)) =ᵐ[volume]
      fun ξ : Space n ↦ odeEntry01 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) :=
  radial_even n (fun r ↦ odeEntry01 β r (clampT t s) (clampS s))

private lemma even_odeEntry10 (n : ℕ) (β t s : ℝ) :
    (fun ξ : Space n ↦ odeEntry10 β (2 * π * ‖-ξ‖) (clampT t s) (clampS s)) =ᵐ[volume]
      fun ξ : Space n ↦ odeEntry10 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) :=
  radial_even n (fun r ↦ odeEntry10 β r (clampT t s) (clampS s))

private lemma even_odeEntry11 (n : ℕ) (β t s : ℝ) :
    (fun ξ : Space n ↦ odeEntry11 β (2 * π * ‖-ξ‖) (clampT t s) (clampS s)) =ᵐ[volume]
      fun ξ : Space n ↦ odeEntry11 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) :=
  radial_even n (fun r ↦ odeEntry11 β r (clampT t s) (clampS s))

private def linProp00 (n : ℕ) (β t s : ℝ) : H1Space n →L[ℝ] H1Space n :=
  h1OpOfRadialBound n (continuous_odeEntry00_freq β (clampT t s) (clampS s)) zero_le_one
    (fun r _ ↦ abs_odeEntry00_le_one β r (clampS_nonneg s) (clampS_le_clampT t s))

/-- Duhamel kernel `S(t, s) : L²(ℝⁿ) →L[ℝ] H¹(ℝⁿ)` solving `(u(s), u_t(s)) = (0, g)`
(extended continuously to all `t, s ∈ ℝ` via clamping `s' = max s 0`, `t' = max t s'`). -/
def duhamelKernel (n : ℕ) (β t s : ℝ) : L2Space n →L[ℝ] H1Space n :=
  h1OpOfMulRadialBound n (continuous_odeEntry01_freq β (clampT t s) (clampS s))
    (sub_nonneg.mpr (clampS_le_clampT t s)) zero_le_one
    (fun r _ ↦ abs_odeEntry01_le_sub β r (clampS_nonneg s) (clampS_le_clampT t s))
    (fun r hr ↦ by
      calc r * |odeEntry01 β r (clampT t s) (clampS s)|
          = |r| * |odeEntry01 β r (clampT t s) (clampS s)| := by rw [abs_of_nonneg hr]
        _ = |r * odeEntry01 β r (clampT t s) (clampS s)| := (abs_mul _ _).symm
        _ ≤ 1 := mul_abs_odeEntry01_le_one β r (clampS_nonneg s) (clampS_le_clampT t s))

private def linProp10 (n : ℕ) (β t s : ℝ) : H1Space n →L[ℝ] L2Space n :=
  (realRadialMultiplier n (continuous_odeEntry10_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry10_le_max β r (clampS_nonneg s) (clampS_le_clampT t s))).comp
    (h1ValueL n)

/-- Velocity component `∂_t S(t, s) : L²(ℝⁿ) →L[ℝ] L²(ℝⁿ)` of the Duhamel kernel. -/
def duhamelKernelVel (n : ℕ) (β t s : ℝ) : L2Space n →L[ℝ] L2Space n :=
  realRadialMultiplier n (continuous_odeEntry11_freq β (clampT t s) (clampS s))
    (fun r _ ↦ abs_odeEntry11_le_one β r (clampS_nonneg s) (clampS_le_clampT t s))

/-- First component `R(t, s) : H¹(ℝⁿ) × L²(ℝⁿ) →L[ℝ] H¹(ℝⁿ)` of the homogeneous propagator. -/
def homFlow (n : ℕ) (β t s : ℝ) : (H1Space n × L2Space n) →L[ℝ] H1Space n :=
  (linProp00 n β t s).comp (ContinuousLinearMap.fst ℝ (H1Space n) (L2Space n)) +
    (duhamelKernel n β t s).comp (ContinuousLinearMap.snd ℝ (H1Space n) (L2Space n))

/-- Velocity component `∂_t R(t, s) : H¹(ℝⁿ) × L²(ℝⁿ) →L[ℝ] L²(ℝⁿ)` of the homogeneous
propagator. -/
def homVel (n : ℕ) (β t s : ℝ) : (H1Space n × L2Space n) →L[ℝ] L2Space n :=
  (linProp10 n β t s).comp (ContinuousLinearMap.fst ℝ (H1Space n) (L2Space n)) +
    (duhamelKernelVel n β t s).comp (ContinuousLinearMap.snd ℝ (H1Space n) (L2Space n))

/-- Two-parameter linear propagator `(R(t, s), ∂_t R(t, s))` on `H¹(ℝⁿ) × L²(ℝⁿ)`. -/
def linearPropagator (n : ℕ) (β t s : ℝ) :
    (H1Space n × L2Space n) →L[ℝ] (H1Space n × L2Space n) :=
  (homFlow n β t s).prod (homVel n β t s)

theorem linearPropagator_apply_fst (n : ℕ) (β t s : ℝ) (v : H1Space n × L2Space n) :
    (linearPropagator n β t s v).1 = homFlow n β t s v := by
  rw [linearPropagator, ContinuousLinearMap.prod_apply]

theorem linearPropagator_apply_snd (n : ℕ) (β t s : ℝ) (v : H1Space n × L2Space n) :
    (linearPropagator n β t s v).2 = homVel n β t s v := by
  rw [linearPropagator, ContinuousLinearMap.prod_apply]

/-- `duhamelKernel` is the specialization of `homFlow` to data `(0, g)`. -/
theorem duhamelKernel_eq_homFlow (n : ℕ) (β t s : ℝ) (g : L2Space n) :
    duhamelKernel n β t s g = homFlow n β t s (0, g) := by
  simp [homFlow]

/-- `duhamelKernelVel` is the specialization of `homVel` to data `(0, g)`. -/
theorem duhamelKernelVel_eq_homVel (n : ℕ) (β t s : ℝ) (g : L2Space n) :
    duhamelKernelVel n β t s g = homVel n β t s (0, g) := by
  simp [homVel]

private lemma fourier_l2_add (F G : L2Spaceℂ n) :
    (𝓕 (F + G) : L2Spaceℂ n) = (𝓕 F : L2Spaceℂ n) + (𝓕 G : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ), (fourierCLM ℂ (L2Spaceℂ n)).map_add,
    fourierCLM_apply, fourierCLM_apply]

private lemma fourier_l2_sub (F G : L2Spaceℂ n) :
    (𝓕 (F - G) : L2Spaceℂ n) = (𝓕 F : L2Spaceℂ n) - (𝓕 G : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ), (fourierCLM ℂ (L2Spaceℂ n)).map_sub,
    fourierCLM_apply, fourierCLM_apply]

private lemma h1ValueL_linProp00 (β t s : ℝ) (u : H1Space n) :
    h1ValueL n (linProp00 n β t s u) =
      realEvenMultiplier n (memLp_odeEntry00 n β t s) (even_odeEntry00 n β t s) (h1ValueL n u) :=
  h1ValueL_h1OpOfRadialBound _ _ _ _

private lemma h1ValueL_duhamelKernel (β t s : ℝ) (g : L2Space n) :
    h1ValueL n (duhamelKernel n β t s g) =
      realEvenMultiplier n (memLp_odeEntry01 n β t s) (even_odeEntry01 n β t s) g :=
  h1ValueL_h1OpOfMulRadialBound _ _ _ _ _ _

private lemma h1ValueL_homFlow_eq (β t s : ℝ) (v : H1Space n × L2Space n) :
    h1ValueL n (homFlow n β t s v) =
      realEvenMultiplier n (memLp_odeEntry00 n β t s) (even_odeEntry00 n β t s)
        (h1ValueL n v.1) +
      realEvenMultiplier n (memLp_odeEntry01 n β t s) (even_odeEntry01 n β t s) v.2 := by
  change h1ValueL n (linProp00 n β t s v.1 + duhamelKernel n β t s v.2) = _
  rw [(h1ValueL n).map_add, h1ValueL_linProp00, h1ValueL_duhamelKernel]

private lemma homVel_eq (β t s : ℝ) (v : H1Space n × L2Space n) :
    homVel n β t s v =
      realEvenMultiplier n (memLp_odeEntry10 n β t s) (even_odeEntry10 n β t s)
        (h1ValueL n v.1) +
      realEvenMultiplier n (memLp_odeEntry11 n β t s) (even_odeEntry11 n β t s) v.2 := by
  change linProp10 n β t s v.1 + duhamelKernelVel n β t s v.2 = _
  simp only [linProp10, duhamelKernelVel, ContinuousLinearMap.comp_apply,
    realRadialMultiplier_eq_realEvenMultiplier]

private lemma fourier_sum_realEvenMultiplier (m₁ m₂ : ℝ → ℝ)
    (hm₁ : MemLp (fun ξ : Space n ↦ m₁ (2 * π * ‖ξ‖)) (⊤ : ℝ≥0∞) volume)
    (he₁ : (fun ξ : Space n ↦ m₁ (2 * π * ‖-ξ‖)) =ᵐ[volume] fun ξ ↦ m₁ (2 * π * ‖ξ‖))
    (hm₂ : MemLp (fun ξ : Space n ↦ m₂ (2 * π * ‖ξ‖)) (⊤ : ℝ≥0∞) volume)
    (he₂ : (fun ξ : Space n ↦ m₂ (2 * π * ‖-ξ‖)) =ᵐ[volume] fun ξ ↦ m₂ (2 * π * ‖ξ‖))
    (f₁ f₂ : L2Space n) :
    (⇑(𝓕 (toComplexL2 n (realEvenMultiplier n hm₁ he₁ f₁ +
        realEvenMultiplier n hm₂ he₂ f₂)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (m₁ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
        (m₂ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ := by
  have hF :
      (𝓕 (toComplexL2 n (realEvenMultiplier n hm₁ he₁ f₁ +
          realEvenMultiplier n hm₂ he₂ f₂)) : L2Spaceℂ n) =
        (𝓕 (toComplexL2 n (realEvenMultiplier n hm₁ he₁ f₁)) : L2Spaceℂ n) +
          (𝓕 (toComplexL2 n (realEvenMultiplier n hm₂ he₂ f₂)) : L2Spaceℂ n) := by
    rw [(toComplexL2 n).map_add, fourier_l2_add]
  filter_upwards [Lp.ext_iff.mp hF,
    Lp.coeFn_add
      (𝓕 (toComplexL2 n (realEvenMultiplier n hm₁ he₁ f₁)) : L2Spaceℂ n)
      (𝓕 (toComplexL2 n (realEvenMultiplier n hm₂ he₂ f₂)) : L2Spaceℂ n),
    fourier_toComplexL2_realEvenMultiplier hm₁ he₁ f₁,
    fourier_toComplexL2_realEvenMultiplier hm₂ he₂ f₂] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]

private lemma fourier_toComplexL2_h1ValueL_homFlow (β t s : ℝ) (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry00 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry01 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  rw [h1ValueL_homFlow_eq]
  exact fourier_sum_realEvenMultiplier (fun r ↦ odeEntry00 β r (clampT t s) (clampS s))
    (fun r ↦ odeEntry01 β r (clampT t s) (clampS s))
    (memLp_odeEntry00 n β t s) (even_odeEntry00 n β t s)
    (memLp_odeEntry01 n β t s) (even_odeEntry01 n β t s) (h1ValueL n v.1) v.2

private lemma fourier_toComplexL2_homVel (β t s : ℝ) (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry10 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry11 β (2 * π * ‖ξ‖) (clampT t s) (clampS s) : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  rw [homVel_eq]
  exact fourier_sum_realEvenMultiplier (fun r ↦ odeEntry10 β r (clampT t s) (clampS s))
    (fun r ↦ odeEntry11 β r (clampT t s) (clampS s))
    (memLp_odeEntry10 n β t s) (even_odeEntry10 n β t s)
    (memLp_odeEntry11 n β t s) (even_odeEntry11 n β t s) (h1ValueL n v.1) v.2

/-- Fourier-side representation of `homFlow n β t s v` for `0 ≤ s ≤ t`. -/
theorem fourier_homFlow_eq_of_nonneg (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry00 β (2 * π * ‖ξ‖) t s : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry01 β (2 * π * ‖ξ‖) t s : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_toComplexL2_h1ValueL_homFlow β t s v] with ξ hξ
  rw [hξ, clampS_eq_self hs, clampT_eq_self hs hst]

/-- Fourier-side representation of `homVel n β t s v` for `0 ≤ s ≤ t`. -/
theorem fourier_homVel_eq_of_nonneg (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry10 β (2 * π * ‖ξ‖) t s : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry11 β (2 * π * ‖ξ‖) t s : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_toComplexL2_homVel β t s v] with ξ hξ
  rw [hξ, clampS_eq_self hs, clampT_eq_self hs hst]

/-- Fourier-side representation of `homFlow n β t 0 v` for any `t : ℝ`. -/
theorem fourier_homFlow_zero (β t : ℝ) (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t 0 v))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry00 β (2 * π * ‖ξ‖) (max t 0) 0 : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry01 β (2 * π * ‖ξ‖) (max t 0) 0 : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_toComplexL2_h1ValueL_homFlow β t 0 v] with ξ hξ
  rw [hξ]
  simp only [clampT, clampS, max_self]

/-- Fourier-side representation of `homVel n β t 0 v` for any `t : ℝ`. -/
theorem fourier_homVel_zero (β t : ℝ) (v : H1Space n × L2Space n) :
    (⇑(𝓕 (toComplexL2 n (homVel n β t 0 v)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        (odeEntry10 β (2 * π * ‖ξ‖) (max t 0) 0 : ℂ) *
          (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
        (odeEntry11 β (2 * π * ‖ξ‖) (max t 0) 0 : ℂ) *
          (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_toComplexL2_homVel β t 0 v] with ξ hξ
  rw [hξ]
  simp only [clampT, clampS, max_self]

/-- Fourier-side representation of `duhamelKernel n β t s g` for `0 ≤ s ≤ t`. -/
theorem fourier_duhamelKernel_eq_of_nonneg (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) :
    (⇑(𝓕 (toComplexL2 n (h1ValueL n (duhamelKernel n β t s g))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (odeEntry01 β (2 * π * ‖ξ‖) t s : ℂ) * (𝓕 (toComplexL2 n g) : L2Spaceℂ n) ξ := by
  have h0 : (𝓕 (toComplexL2 n (h1ValueL n (0 : H1Space n))) : L2Spaceℂ n) = 0 := by
    rw [(h1ValueL n).map_zero, (toComplexL2 n).map_zero, ← fourierCLM_apply (R := ℂ), map_zero]
  filter_upwards [fourier_homFlow_eq_of_nonneg β hs hst (0, g),
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space n))] with ξ hξ hz
  have h1 : (𝓕 (toComplexL2 n (h1ValueL n (0 : H1Space n))) : L2Spaceℂ n) ξ = 0 := by
    rw [h0]; exact hz
  rw [duhamelKernel_eq_homFlow]
  simpa only [h1, mul_zero, zero_add] using hξ

/-- Fourier-side representation of `duhamelKernelVel n β t s g` for `0 ≤ s ≤ t`. -/
theorem fourier_duhamelKernelVel_eq_of_nonneg (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) :
    (⇑(𝓕 (toComplexL2 n (duhamelKernelVel n β t s g)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (odeEntry11 β (2 * π * ‖ξ‖) t s : ℂ) * (𝓕 (toComplexL2 n g) : L2Spaceℂ n) ξ := by
  have h0 : (𝓕 (toComplexL2 n (h1ValueL n (0 : H1Space n))) : L2Spaceℂ n) = 0 := by
    rw [(h1ValueL n).map_zero, (toComplexL2 n).map_zero, ← fourierCLM_apply (R := ℂ), map_zero]
  filter_upwards [fourier_homVel_eq_of_nonneg β hs hst (0, g),
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space n))] with ξ hξ hz
  have h1 : (𝓕 (toComplexL2 n (h1ValueL n (0 : H1Space n))) : L2Spaceℂ n) ξ = 0 := by
    rw [h0]; exact hz
  rw [duhamelKernelVel_eq_homVel]
  simpa only [h1, mul_zero, zero_add] using hξ

private lemma eq_of_fourier_toComplexL2_ae_eq {f g : L2Space n}
    (h : (⇑(𝓕 (toComplexL2 n f) : L2Spaceℂ n)) =ᵐ[volume]
      ⇑(𝓕 (toComplexL2 n g) : L2Spaceℂ n)) :
    f = g := by
  apply toComplexL2_injective n
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  exact Lp.ext h

theorem homFlow_self (n : ℕ) (β s : ℝ) (v : H1Space n × L2Space n) :
    homFlow n β s s v = v.1 := by
  apply h1ValueL_injective n
  apply eq_of_fourier_toComplexL2_ae_eq
  filter_upwards [fourier_toComplexL2_h1ValueL_homFlow β s s v] with ξ hξ
  rw [hξ, clampT_self, odeEntry00_self, odeEntry01_self]
  simp

theorem homVel_self (n : ℕ) (β s : ℝ) (v : H1Space n × L2Space n) :
    homVel n β s s v = v.2 := by
  apply eq_of_fourier_toComplexL2_ae_eq
  filter_upwards [fourier_toComplexL2_homVel β s s v] with ξ hξ
  rw [hξ, clampT_self, odeEntry10_self, odeEntry11_self]
  simp

theorem duhamelKernel_self (n : ℕ) (β s : ℝ) (g : L2Space n) :
    duhamelKernel n β s s g = 0 := by
  rw [duhamelKernel_eq_homFlow, homFlow_self]

@[simp]
theorem duhamelKernelVel_self (n : ℕ) (β s : ℝ) (g : L2Space n) :
    duhamelKernelVel n β s s g = g := by
  rw [duhamelKernelVel_eq_homVel, homVel_self]

theorem linearPropagator_self (n : ℕ) (β s : ℝ) (v : H1Space n × L2Space n) :
    linearPropagator n β s s v = v :=
  Prod.ext ((linearPropagator_apply_fst n β s s v).trans (homFlow_self n β s v))
    ((linearPropagator_apply_snd n β s s v).trans (homVel_self n β s v))

private lemma mat_mul_vec_eq {a₀₀ a₀₁ b₀₀ b₀₁ b₁₀ b₁₁ c₀₀ c₀₁ : ℝ} {z₁ z₂ : ℂ}
    (h0 : a₀₀ * b₀₀ + a₀₁ * b₁₀ = c₀₀) (h1 : a₀₀ * b₀₁ + a₀₁ * b₁₁ = c₀₁) :
    (a₀₀ : ℂ) * ((b₀₀ : ℂ) * z₁ + (b₀₁ : ℂ) * z₂) +
        (a₀₁ : ℂ) * ((b₁₀ : ℂ) * z₁ + (b₁₁ : ℂ) * z₂) =
      (c₀₀ : ℂ) * z₁ + (c₀₁ : ℂ) * z₂ := by
  rw [← h0, ← h1]; push_cast; ring

private lemma homFlow_comp (n : ℕ) (β : ℝ) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (v : H1Space n × L2Space n) :
    homFlow n β t r (homFlow n β r s v, homVel n β r s v) = homFlow n β t s v := by
  have hr : 0 ≤ r := hs.trans hsr
  have hst : s ≤ t := hsr.trans hrt
  apply h1ValueL_injective n
  apply eq_of_fourier_toComplexL2_ae_eq
  filter_upwards
    [fourier_homFlow_eq_of_nonneg β hr hrt (homFlow n β r s v, homVel n β r s v),
      fourier_homFlow_eq_of_nonneg β hs hsr v,
      fourier_homVel_eq_of_nonneg β hs hsr v,
      fourier_homFlow_eq_of_nonneg β hs hst v] with ξ h1 h2 h3 h4
  have hc1 := congrArg Prod.fst (odePropagator_comp_apply β (2 * π * ‖ξ‖) t r s (1, 0))
  have hc2 := congrArg Prod.fst (odePropagator_comp_apply β (2 * π * ‖ξ‖) t r s (0, 1))
  simp only [odePropagator_apply_fst, odePropagator_apply_snd, mul_one, mul_zero,
    add_zero, zero_add] at hc1 hc2
  have h123 := h1.trans (congrArg₂ (· + ·)
    (congrArg ((odeEntry00 β (2 * π * ‖ξ‖) t r : ℂ) * ·) h2)
    (congrArg ((odeEntry01 β (2 * π * ‖ξ‖) t r : ℂ) * ·) h3))
  exact h123.trans ((mat_mul_vec_eq hc1 hc2).trans h4.symm)

private lemma homVel_comp (n : ℕ) (β : ℝ) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (v : H1Space n × L2Space n) :
    homVel n β t r (homFlow n β r s v, homVel n β r s v) = homVel n β t s v := by
  have hr : 0 ≤ r := hs.trans hsr
  have hst : s ≤ t := hsr.trans hrt
  apply eq_of_fourier_toComplexL2_ae_eq
  filter_upwards
    [fourier_homVel_eq_of_nonneg β hr hrt (homFlow n β r s v, homVel n β r s v),
      fourier_homFlow_eq_of_nonneg β hs hsr v,
      fourier_homVel_eq_of_nonneg β hs hsr v,
      fourier_homVel_eq_of_nonneg β hs hst v] with ξ h1 h2 h3 h4
  have hc1 := congrArg Prod.snd (odePropagator_comp_apply β (2 * π * ‖ξ‖) t r s (1, 0))
  have hc2 := congrArg Prod.snd (odePropagator_comp_apply β (2 * π * ‖ξ‖) t r s (0, 1))
  simp only [odePropagator_apply_fst, odePropagator_apply_snd, mul_one, mul_zero,
    add_zero, zero_add] at hc1 hc2
  have h123 := h1.trans (congrArg₂ (· + ·)
    (congrArg ((odeEntry10 β (2 * π * ‖ξ‖) t r : ℂ) * ·) h2)
    (congrArg ((odeEntry11 β (2 * π * ‖ξ‖) t r : ℂ) * ·) h3))
  exact h123.trans ((mat_mul_vec_eq hc1 hc2).trans h4.symm)

/-- Cocycle law for the linear propagator on `0 ≤ s ≤ r ≤ t`. -/
theorem linearPropagator_comp (n : ℕ) (β : ℝ) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (v : H1Space n × L2Space n) :
    linearPropagator n β t r (linearPropagator n β r s v) = linearPropagator n β t s v := by
  have hlp : linearPropagator n β r s v = (homFlow n β r s v, homVel n β r s v) :=
    Prod.ext (linearPropagator_apply_fst n β r s v) (linearPropagator_apply_snd n β r s v)
  rw [hlp]
  exact Prod.ext
    ((linearPropagator_apply_fst n β t r _).trans
      ((homFlow_comp n β hs hsr hrt v).trans (linearPropagator_apply_fst n β t s v).symm))
    ((linearPropagator_apply_snd n β t r _).trans
      ((homVel_comp n β hs hsr hrt v).trans (linearPropagator_apply_snd n β t s v).symm))

/-- Cocycle compatibility for `homFlow` on `duhamelKernel`. -/
theorem homFlow_comp_duhamel (n : ℕ) (β : ℝ) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (g : L2Space n) :
    homFlow n β t r (duhamelKernel n β r s g, duhamelKernelVel n β r s g) =
      duhamelKernel n β t s g := by
  have h := congrArg Prod.fst (linearPropagator_comp n β hs hsr hrt (0, g))
  rw [linearPropagator_apply_fst, linearPropagator_apply_fst] at h
  have hlp : linearPropagator n β r s (0, g) =
      (duhamelKernel n β r s g, duhamelKernelVel n β r s g) :=
    Prod.ext ((linearPropagator_apply_fst n β r s (0, g)).trans
      (duhamelKernel_eq_homFlow n β r s g).symm)
      ((linearPropagator_apply_snd n β r s (0, g)).trans
        (duhamelKernelVel_eq_homVel n β r s g).symm)
  rw [hlp] at h
  exact h.trans (duhamelKernel_eq_homFlow n β t s g).symm

/-- Cocycle compatibility for `homVel` on `duhamelKernel`. -/
theorem homVel_comp_duhamel (n : ℕ) (β : ℝ) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (g : L2Space n) :
    homVel n β t r (duhamelKernel n β r s g, duhamelKernelVel n β r s g) =
      duhamelKernelVel n β t s g := by
  have h := congrArg Prod.snd (linearPropagator_comp n β hs hsr hrt (0, g))
  rw [linearPropagator_apply_snd, linearPropagator_apply_snd] at h
  have hlp : linearPropagator n β r s (0, g) =
      (duhamelKernel n β r s g, duhamelKernelVel n β r s g) :=
    Prod.ext ((linearPropagator_apply_fst n β r s (0, g)).trans
      (duhamelKernel_eq_homFlow n β r s g).symm)
      ((linearPropagator_apply_snd n β r s (0, g)).trans
        (duhamelKernelVel_eq_homVel n β r s g).symm)
  rw [hlp] at h
  exact h.trans (duhamelKernelVel_eq_homVel n β t s g).symm

/-! ### Joint continuity in `(t, s)` -/

private lemma nhds_prod_abs_le_one (p₀ : ℝ × ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.1 - p₀.1| ≤ 1 ∧ |p.2 - p₀.2| ≤ 1 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p.1 ∈ Icc (p₀.1 - 1) (p₀.1 + 1) :=
    continuousAt_fst.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p.2 ∈ Icc (p₀.2 - 1) (p₀.2 + 1) :=
    continuousAt_snd.eventually (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨abs_le.mpr ⟨by linarith [hp1.1], by linarith [hp1.2]⟩,
    abs_le.mpr ⟨by linarith [hp2.1], by linarith [hp2.2]⟩⟩

private lemma clampS_le_box {p p₀ : ℝ × ℝ} (hp : |p.2 - p₀.2| ≤ 1) :
    clampS p.2 ≤ max (|p₀.1| + 1) (max (|p₀.2| + 1) 0) :=
  max_le ((show p.2 ≤ |p₀.2| + 1 by linarith [le_abs_self p₀.2, (abs_le.mp hp).2]).trans
    (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_of_le_right (le_max_right _ _))

private lemma clampT_le_box {p p₀ : ℝ × ℝ} (hp1 : |p.1 - p₀.1| ≤ 1) (hp2 : |p.2 - p₀.2| ≤ 1) :
    clampT p.1 p.2 ≤ max (|p₀.1| + 1) (max (|p₀.2| + 1) 0) :=
  max_le ((show p.1 ≤ |p₀.1| + 1 by linarith [le_abs_self p₀.1, (abs_le.mp hp1).2]).trans
    (le_max_left _ _)) (clampS_le_box hp2)

private lemma rpow_le_max_one {x T β : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    (1 + x) ^ β ≤ max 1 ((1 + T) ^ β) := by
  rcases le_total 0 β with hβ | hβ
  · exact le_max_of_le_right (Real.rpow_le_rpow (by linarith) (by linarith) hβ)
  · exact le_max_of_le_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hβ)

private lemma continuous_vel_sum (n : ℕ) (β : ℝ) (f₁ f₂ : L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦
      realEvenMultiplier n (memLp_odeEntry10 n β p.1 p.2) (even_odeEntry10 n β p.1 p.2) f₁ +
      realEvenMultiplier n (memLp_odeEntry11 n β p.1 p.2) (even_odeEntry11 n β p.1 p.2) f₂) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let T₀ : ℝ := max (|p₀.1| + 1) (max (|p₀.2| + 1) 0)
  have hbound₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, ∀ᵐ ξ ∂(volume : Measure (Space n)),
      |odeEntry10 β (2 * π * ‖ξ‖) (clampT p.1 p.2) (clampS p.2)| ≤ max 1 ((1 + T₀) ^ β) := by
    filter_upwards [nhds_prod_abs_le_one p₀] with p ⟨hp1, hp2⟩
    refine .of_forall fun ξ ↦ (abs_odeEntry10_le_max β (2 * π * ‖ξ‖) (clampS_nonneg p.2)
      (clampS_le_clampT p.1 p.2)).trans (max_le
        (rpow_le_max_one (clampS_nonneg p.2) (clampS_le_box hp2))
        (rpow_le_max_one (by linarith [clampS_nonneg p.2, clampS_le_clampT p.1 p.2])
          (clampT_le_box hp1 hp2)))
  have htend₁ := tendsto_realEvenMultiplier_apply
    (fun p : ℝ × ℝ ↦ memLp_odeEntry10 n β p.1 p.2)
    (fun p : ℝ × ℝ ↦ even_odeEntry10 n β p.1 p.2)
    (memLp_odeEntry10 n β p₀.1 p₀.2) (even_odeEntry10 n β p₀.1 p₀.2)
    (le_max_of_le_left zero_le_one) hbound₁
    (.of_forall fun ξ ↦ ((continuous_odeEntry10_uncurry β).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
        (continuous_clampT.prodMk (continuous_clampS.comp continuous_snd)))).continuousAt) f₁
  have htend₂ := tendsto_realEvenMultiplier_apply
    (fun p : ℝ × ℝ ↦ memLp_odeEntry11 n β p.1 p.2)
    (fun p : ℝ × ℝ ↦ even_odeEntry11 n β p.1 p.2)
    (memLp_odeEntry11 n β p₀.1 p₀.2) (even_odeEntry11 n β p₀.1 p₀.2)
    zero_le_one (.of_forall fun p ↦ .of_forall fun ξ ↦
      abs_odeEntry11_le_one β (2 * π * ‖ξ‖) (clampS_nonneg p.2) (clampS_le_clampT p.1 p.2))
    (.of_forall fun ξ ↦ ((continuous_odeEntry11_uncurry β).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
        (continuous_clampT.prodMk (continuous_clampS.comp continuous_snd)))).continuousAt) f₂
  exact htend₁.add htend₂

private lemma continuous_flow_val_sum (n : ℕ) (β : ℝ) (f₁ f₂ : L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦
      realEvenMultiplier n (memLp_odeEntry00 n β p.1 p.2) (even_odeEntry00 n β p.1 p.2) f₁ +
      realEvenMultiplier n (memLp_odeEntry01 n β p.1 p.2) (even_odeEntry01 n β p.1 p.2) f₂) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let T₀ : ℝ := max (|p₀.1| + 1) (max (|p₀.2| + 1) 0)
  have ht0 := tendsto_realEvenMultiplier_apply
    (fun p : ℝ × ℝ ↦ memLp_odeEntry00 n β p.1 p.2)
    (fun p : ℝ × ℝ ↦ even_odeEntry00 n β p.1 p.2)
    (memLp_odeEntry00 n β p₀.1 p₀.2) (even_odeEntry00 n β p₀.1 p₀.2)
    zero_le_one (.of_forall fun p ↦ .of_forall fun ξ ↦
      abs_odeEntry00_le_one β (2 * π * ‖ξ‖) (clampS_nonneg p.2) (clampS_le_clampT p.1 p.2))
    (.of_forall fun ξ ↦ ((continuous_odeEntry00_uncurry β).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
        (continuous_clampT.prodMk (continuous_clampS.comp continuous_snd)))).continuousAt) f₁
  have hbound1 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, ∀ᵐ ξ ∂(volume : Measure (Space n)),
      |odeEntry01 β (2 * π * ‖ξ‖) (clampT p.1 p.2) (clampS p.2)| ≤ T₀ := by
    filter_upwards [nhds_prod_abs_le_one p₀] with p ⟨hp1, hp2⟩
    refine .of_forall fun ξ ↦ ?_
    have h_sub := abs_odeEntry01_le_sub β (2 * π * ‖ξ‖) (clampS_nonneg p.2)
      (clampS_le_clampT p.1 p.2)
    linarith [clampS_nonneg p.2, clampT_le_box hp1 hp2]
  have ht1 := tendsto_realEvenMultiplier_apply
    (fun p : ℝ × ℝ ↦ memLp_odeEntry01 n β p.1 p.2)
    (fun p : ℝ × ℝ ↦ even_odeEntry01 n β p.1 p.2)
    (memLp_odeEntry01 n β p₀.1 p₀.2) (even_odeEntry01 n β p₀.1 p₀.2)
    (le_max_of_le_right (le_max_right _ _)) hbound1
    (.of_forall fun ξ ↦ ((continuous_odeEntry01_uncurry β).comp
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
        (continuous_clampT.prodMk (continuous_clampS.comp continuous_snd)))).continuousAt) f₂
  exact ht0.add ht1

/-- Joint continuity of `(t, s) ↦ homVel n β t s v` in `L²(ℝⁿ)`. -/
theorem continuous_homVel_uncurry (n : ℕ) (β : ℝ) (v : H1Space n × L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦ homVel n β p.1 p.2 v) := by
  have heq : (fun p : ℝ × ℝ ↦ homVel n β p.1 p.2 v) = _ :=
    funext fun p ↦ homVel_eq β p.1 p.2 v
  rw [heq]
  exact continuous_vel_sum n β (h1ValueL n v.1) v.2

/-- Joint continuity of `(t, s) ↦ homFlow n β t s v` in `H¹(ℝⁿ)`. -/
theorem continuous_homFlow_uncurry (n : ℕ) (β : ℝ) (v : H1Space n × L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦ homFlow n β p.1 p.2 v) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hval_cont : Continuous (fun p : ℝ × ℝ ↦ h1ValueL n (homFlow n β p.1 p.2 v)) := by
    have heq : (fun p : ℝ × ℝ ↦ h1ValueL n (homFlow n β p.1 p.2 v)) = _ :=
      funext fun p ↦ h1ValueL_homFlow_eq β p.1 p.2 v
    rw [heq]
    exact continuous_flow_val_sum n β (h1ValueL n v.1) v.2
  have hval_sq :
      Tendsto (fun p : ℝ × ℝ ↦ ‖h1ValueL n (homFlow n β p.1 p.2 v -
          homFlow n β p₀.1 p₀.2 v)‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    simpa only [(h1ValueL n).map_sub, sub_self, norm_zero, zero_pow two_ne_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hval_cont.continuousAt.tendsto).pow 2)
  have hgrad_sq :
      Tendsto (fun p : ℝ × ℝ ↦ ‖h1GradL n (homFlow n β p.1 p.2 v -
          homFlow n β p₀.1 p₀.2 v)‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.2 fun seq hseq ↦ ?_
    have hint_eq : (fun k : ℕ ↦
        ‖h1GradL n (homFlow n β (seq k).1 (seq k).2 v - homFlow n β p₀.1 p₀.2 v)‖ ^ 2) =
        fun k ↦ ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
          ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
            homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ‖ ^ 2 :=
      funext fun k ↦ norm_h1GradL_sq_eq_integral_fourier _
    dsimp only [Function.comp_def]
    rw [hint_eq]
    let F : ℕ → Space n → ℝ := fun k ξ ↦ (2 * π * ‖ξ‖) ^ 2 *
      ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
        homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ‖ ^ 2
    let bound : Space n → ℝ := fun ξ ↦
      8 * ((2 * π * ‖ξ‖ * ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖) ^ 2 +
        ‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2)
    have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume :=
      ((memLp_mul_fourier_h1ValueL _).integrable_sq.congr
        (.of_forall fun ξ ↦ mul_pow _ _ 2)).aestronglyMeasurable
    have hbound_int : Integrable bound volume :=
      ((memLp_mul_fourier_h1ValueL v.1).integrable_sq.add
        ((Lp.memLp (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n)).integrable_norm_pow
          two_ne_zero)).const_mul 8
    have h_fourier_ae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ k : ℕ,
        (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
            homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ =
          ((odeEntry00 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
              odeEntry00 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2) : ℝ) : ℂ) *
            (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
          ((odeEntry01 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
              odeEntry01 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2) : ℝ) : ℂ) *
            (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ := by
      rw [ae_all_iff]; intro k
      have hsub1 :=
        (h1ValueL n).map_sub (homFlow n β (seq k).1 (seq k).2 v) (homFlow n β p₀.1 p₀.2 v)
      have hsub2 : toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
          homFlow n β p₀.1 p₀.2 v)) =
          toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v)) -
          toComplexL2 n (h1ValueL n (homFlow n β p₀.1 p₀.2 v)) :=
        (congrArg (toComplexL2 n) hsub1).trans ((toComplexL2 n).map_sub _ _)
      have hsub :
          (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
              homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) =
            (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v))) : L2Spaceℂ n) -
              (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) :=
        (congrArg (fun x : L2Spaceℂ n ↦ (𝓕 x : L2Spaceℂ n)) hsub2).trans (fourier_l2_sub _ _)
      filter_upwards [Lp.ext_iff.mp hsub,
        Lp.coeFn_sub
          (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v))) : L2Spaceℂ n)
          (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n),
        fourier_toComplexL2_h1ValueL_homFlow β (seq k).1 (seq k).2 v,
        fourier_toComplexL2_h1ValueL_homFlow β p₀.1 p₀.2 v] with ξ g1 g2 g3 g4
      have hsub_pt :
          (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
              homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ =
            (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v))) : L2Spaceℂ n) ξ -
              (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ :=
        g1.trans g2
      calc (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (seq k).1 (seq k).2 v -
              homFlow n β p₀.1 p₀.2 v))) : L2Spaceℂ n) ξ
          = _ := hsub_pt
        _ = _ := congrArg₂ (· - ·) g3 g4
        _ = _ := by push_cast; ring
    have hF_bound (k : ℕ) : ∀ᵐ ξ ∂(volume : Measure (Space n)), ‖F k ξ‖ ≤ bound ξ := by
      filter_upwards [h_fourier_ae] with ξ hξ
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp only [F, bound]; rw [hξ k]
      let r := 2 * π * ‖ξ‖
      let a := odeEntry00 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
        odeEntry00 β r (clampT p₀.1 p₀.2) (clampS p₀.2)
      let b := odeEntry01 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
        odeEntry01 β r (clampT p₀.1 p₀.2) (clampS p₀.2)
      let z₁ := (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ
      let z₂ := (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ
      have ha : |a| ≤ 2 := ((abs_sub _ _).trans (add_le_add
        (abs_odeEntry00_le_one β r (clampS_nonneg _) (clampS_le_clampT _ _))
        (abs_odeEntry00_le_one β r (clampS_nonneg _) (clampS_le_clampT _ _)))).trans_eq
        (by norm_num)
      have hb : r * |b| ≤ 2 := by
        have hr : 0 ≤ r := by positivity
        have h1 : |r * odeEntry01 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2)| ≤ 1 :=
          mul_abs_odeEntry01_le_one β r (clampS_nonneg _) (clampS_le_clampT _ _)
        have h2 : |r * odeEntry01 β r (clampT p₀.1 p₀.2) (clampS p₀.2)| ≤ 1 :=
          mul_abs_odeEntry01_le_one β r (clampS_nonneg _) (clampS_le_clampT _ _)
        calc r * |b|
            ≤ r * (|odeEntry01 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2)| +
                |odeEntry01 β r (clampT p₀.1 p₀.2) (clampS p₀.2)|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) hr
          _ = |r| * |odeEntry01 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2)| +
                |r| * |odeEntry01 β r (clampT p₀.1 p₀.2) (clampS p₀.2)| := by
              rw [mul_add, abs_of_nonneg hr]
          _ = |r * odeEntry01 β r (clampT (seq k).1 (seq k).2) (clampS (seq k).2)| +
                |r * odeEntry01 β r (clampT p₀.1 p₀.2) (clampS p₀.2)| :=
              congrArg₂ (· + ·) (abs_mul _ _).symm (abs_mul _ _).symm
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      have htri : ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ |a| * ‖z₁‖ + |b| * ‖z₂‖ :=
        (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      have hmul : r * ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ 2 * (r * ‖z₁‖) + 2 * ‖z₂‖ :=
        (mul_le_mul_of_nonneg_left htri (by positivity)).trans (by
          calc r * (|a| * ‖z₁‖ + |b| * ‖z₂‖) = |a| * (r * ‖z₁‖) + (r * |b|) * ‖z₂‖ := by ring
            _ ≤ 2 * (r * ‖z₁‖) + 2 * ‖z₂‖ := add_le_add
                (mul_le_mul_of_nonneg_right ha (by positivity))
                (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      have hsq : r ^ 2 * ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ^ 2 ≤ (2 * (r * ‖z₁‖) + 2 * ‖z₂‖) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmul 2
      nlinarith [sq_nonneg (2 * (r * ‖z₁‖) - 2 * ‖z₂‖)]
    have hF_lim : ∀ᵐ ξ ∂(volume : Measure (Space n)), Tendsto (fun k ↦ F k ξ) atTop (𝓝 0) := by
      filter_upwards [h_fourier_ae] with ξ hξ
      have hF_eq : (fun k ↦ F k ξ) = fun k ↦ (2 * π * ‖ξ‖) ^ 2 *
          ‖((odeEntry00 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
                odeEntry00 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2) : ℝ) : ℂ) *
              (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ +
            ((odeEntry01 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
                odeEntry01 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2) : ℝ) : ℂ) *
              (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2 :=
        funext fun k ↦ by dsimp only [F]; rw [hξ k]
      rw [hF_eq]
      have ha_lim : Tendsto (fun k ↦
          odeEntry00 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
            odeEntry00 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using ((((continuous_odeEntry00_uncurry β).comp
          ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
            (continuous_clampT.prodMk
              (continuous_clampS.comp continuous_snd)))).continuousAt.tendsto.comp
            hseq).sub_const (odeEntry00 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2)))
      have hb_lim : Tendsto (fun k ↦
          odeEntry01 β (2 * π * ‖ξ‖) (clampT (seq k).1 (seq k).2) (clampS (seq k).2) -
            odeEntry01 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using ((((continuous_odeEntry01_uncurry β).comp
          ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ 2 * π * ‖ξ‖).prodMk
            (continuous_clampT.prodMk
              (continuous_clampS.comp continuous_snd)))).continuousAt.tendsto.comp
            hseq).sub_const (odeEntry01 β (2 * π * ‖ξ‖) (clampT p₀.1 p₀.2) (clampS p₀.2)))
      have hsum_lim :=
        ((Complex.continuous_ofReal.tendsto 0).comp ha_lim |>.mul_const
            ((𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ)).add
          ((Complex.continuous_ofReal.tendsto 0).comp hb_lim |>.mul_const
            ((𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ))
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero, norm_zero,
        zero_pow two_ne_zero, mul_zero] using tendsto_const_nhds.mul ((hsum_lim.norm).pow 2)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have h_sq : Tendsto (fun p : ℝ × ℝ ↦ ‖homFlow n β p.1 p.2 v - homFlow n β p₀.1 p₀.2 v‖ ^ 2)
      (𝓝 p₀) (𝓝 0) := by
    simpa only [norm_sq_h1Space, add_zero] using hval_sq.add hgrad_sq
  have hnorm : Tendsto (fun p : ℝ × ℝ ↦ ‖homFlow n β p.1 p.2 v - homFlow n β p₀.1 p₀.2 v‖)
      (𝓝 p₀) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h_sq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact hnorm

/-- Joint continuity of `(t, s) ↦ linearPropagator n β t s v` on `H¹(ℝⁿ) × L²(ℝⁿ)`. -/
theorem continuous_linearPropagator_uncurry (n : ℕ) (β : ℝ) (v : H1Space n × L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦ linearPropagator n β p.1 p.2 v) :=
  (continuous_homFlow_uncurry n β v).prodMk (continuous_homVel_uncurry n β v)

/-- Joint continuity of `(t, s) ↦ duhamelKernel n β t s g` in `H¹(ℝⁿ)`. -/
theorem continuous_duhamelKernel_uncurry (n : ℕ) (β : ℝ) (g : L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦ duhamelKernel n β p.1 p.2 g) := by
  simpa only [duhamelKernel_eq_homFlow] using continuous_homFlow_uncurry n β (0, g)

/-- Joint continuity of `(t, s) ↦ duhamelKernelVel n β t s g` in `L²(ℝⁿ)`. -/
theorem continuous_duhamelKernelVel_uncurry (n : ℕ) (β : ℝ) (g : L2Space n) :
    Continuous (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 g) := by
  simpa only [duhamelKernelVel_eq_homVel] using continuous_homVel_uncurry n β (0, g)

/-! ### Time differentiability and sharp `H¹ × L²` energy estimates -/

private lemma fourier_l2_smul (c : ℝ) (F : L2Spaceℂ n) :
    (𝓕 (c • F) : L2Spaceℂ n) = c • (𝓕 F : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ)]
  exact (((fourierCLM ℂ (L2Spaceℂ n)).restrictScalars ℝ).map_smul c F).trans
    (congrArg (c • ·) (fourierCLM_apply (R := ℂ) (E := L2Spaceℂ n) F))

private lemma norm_sq_add_le_eight {c₁ c₂ B₁ B₂ : ℝ} {z₁ z₂ : ℂ}
    (hc₁ : |c₁| ≤ 2 * B₁) (hc₂ : |c₂| ≤ 2 * B₂) :
    ‖(c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂‖ ^ 2 ≤ 8 * ((B₁ * ‖z₁‖) ^ 2 + (B₂ * ‖z₂‖) ^ 2) := by
  have h1 : ‖(c₁ : ℂ) * z₁‖ ≤ 2 * (B₁ * ‖z₁‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _)
  have h2 : ‖(c₂ : ℂ) * z₂‖ ≤ 2 * (B₂ * ‖z₂‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₂ (norm_nonneg _)
  have htri : ‖(c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂‖ ≤ 2 * (B₁ * ‖z₁‖) + 2 * (B₂ * ‖z₂‖) :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsq : ‖(c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂‖ ^ 2 ≤ (2 * (B₁ * ‖z₁‖) + 2 * (B₂ * ‖z₂‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (2 * (B₁ * ‖z₁‖) - 2 * (B₂ * ‖z₂‖))]

private lemma abs_slope_sub_le {a b : ℝ → ℝ} {s t u B : ℝ}
    (hst : s ≤ t) (hu : u ∈ Icc s (t + 1)) (hne : u ≠ t)
    (ha : ∀ τ ∈ Icc s (t + 1), HasDerivAt a (b τ) τ)
    (hb : ∀ τ ∈ Icc s (t + 1), |b τ| ≤ B) :
    |(u - t)⁻¹ * (a u - a t) - b t| ≤ 2 * B := by
  have hdiff : |a u - a t| ≤ B * |u - t| :=
    (convex_Icc s (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ρ hρ ↦ (ha ρ hρ).hasDerivWithinAt)
      (fun ρ hρ ↦ by simpa only [Real.norm_eq_abs] using hb ρ hρ) ⟨hst, by linarith⟩ hu
  have hne' : |u - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hslope : |(u - t)⁻¹ * (a u - a t)| ≤ B := by
    rw [abs_mul, abs_inv]
    calc |u - t|⁻¹ * |a u - a t| ≤ |u - t|⁻¹ * (B * |u - t|) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = B := by field_simp [hne']
  calc |(u - t)⁻¹ * (a u - a t) - b t| ≤ |(u - t)⁻¹ * (a u - a t)| + |b t| := abs_sub _ _
    _ ≤ B + B := add_le_add hslope (hb t ⟨hst, by linarith⟩)
    _ = 2 * B := by ring

private lemma hasDerivWithinAt_l2_of_fourier {s t : ℝ} (hst : s ≤ t)
    {w : ℝ → L2Space n} {w' : L2Space n}
    (a₁ a₂ b₁ b₂ : ℝ → ℝ → ℝ) (f₁ f₂ : L2Space n) (B₁ B₂ : ℝ → ℝ)
    (hw : ∀ τ, s ≤ τ → (⇑(𝓕 (toComplexL2 n (w τ)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (a₁ τ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
        (a₂ τ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ)
    (hw' : (⇑(𝓕 (toComplexL2 n w') : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (b₁ t (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
        (b₂ t (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ)
    (ha₁ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc s (t + 1), HasDerivAt (fun ρ ↦ a₁ ρ r) (b₁ τ r) τ)
    (ha₂ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc s (t + 1), HasDerivAt (fun ρ ↦ a₂ ρ r) (b₂ τ r) τ)
    (hb₁ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc s (t + 1), |b₁ τ r| ≤ B₁ r)
    (hb₂ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc s (t + 1), |b₂ τ r| ≤ B₂ r)
    (hM₁ : MemLp (fun ξ : Space n ↦
      B₁ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n)))
    (hM₂ : MemLp (fun ξ : Space n ↦
      B₂ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n))) :
    HasDerivWithinAt w w' (Ici s) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  suffices h_sq : Tendsto (fun τ ↦ ‖slope w t τ - w'‖ ^ 2) (𝓝[Ici s \ {t}] t) (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h_sq
  refine tendsto_iff_seq_tendsto.2 fun seq hseq ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hseq.eventually eventually_mem_nhdsWithin).and
    ((tendsto_nhdsWithin_iff.mp hseq).1.eventually (Iio_mem_nhds (lt_add_one t))))
  rw [← tendsto_add_atTop_iff_nat K₀]
  let u : ℕ → ℝ := fun k ↦ seq (k + K₀)
  have hu_mem (k : ℕ) : u k ∈ Icc s (t + 1) :=
    ⟨(hK₀ (k + K₀) (Nat.le_add_left _ _)).1.1, (hK₀ (k + K₀) (Nat.le_add_left _ _)).2.le⟩
  have hu_ne (k : ℕ) : u k ≠ t := (hK₀ (k + K₀) (Nat.le_add_left _ _)).1.2
  have hu_tend : Tendsto u atTop (𝓝[{t}ᶜ] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨((tendsto_nhdsWithin_iff.mp hseq).1.comp (tendsto_add_atTop_nat K₀)),
      .of_forall fun k ↦ hu_ne k⟩
  have hint_eq : (fun k : ℕ ↦ ‖slope w t (u k) - w'‖ ^ 2) = fun k ↦
      ∫ ξ : Space n, ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2 :=
    funext fun k ↦ by
      rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  dsimp only [Function.comp_def]
  rw [hint_eq]
  let F : ℕ → Space n → ℝ := fun k ξ ↦
    ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2
  let bound : Space n → ℝ := fun ξ ↦ 8 *
    ((B₁ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ‖) ^ 2 +
      (B₂ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖) ^ 2)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume :=
    ((Lp.memLp _).integrable_norm_pow two_ne_zero).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (hM₁.integrable_sq.add hM₂.integrable_sq).const_mul 8
  have h_ae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ k : ℕ,
      (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ =
        (((u k - t)⁻¹ * (a₁ (u k) (2 * π * ‖ξ‖) - a₁ t (2 * π * ‖ξ‖)) -
            b₁ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
          (((u k - t)⁻¹ * (a₂ (u k) (2 * π * ‖ξ‖) - a₂ t (2 * π * ‖ξ‖)) -
            b₂ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ := by
    rw [ae_all_iff]; intro k
    have hL :
        (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) =
          (u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
            (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)) -
            (𝓕 (toComplexL2 n w') : L2Spaceℂ n) := by
      rw [slope_def_module, (toComplexL2 n).map_sub, (toComplexL2 n).map_smul,
        (toComplexL2 n).map_sub, fourier_l2_sub, fourier_l2_smul, fourier_l2_sub]
    filter_upwards [Lp.ext_iff.mp hL,
      Lp.coeFn_sub ((u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n))) (𝓕 (toComplexL2 n w') : L2Spaceℂ n),
      Lp.coeFn_smul (u k - t)⁻¹ ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)),
      Lp.coeFn_sub (𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n)
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n),
      hw (u k) (hu_mem k).1, hw t hst, hw'] with ξ g1 g2 g3 g4 g5 g6 g7
    rw [g1, g2, Pi.sub_apply, g3, Pi.smul_apply, g4, Pi.sub_apply, g5, g6, g7,
      Complex.real_smul]; push_cast; ring
  have hF_bound (k : ℕ) : ∀ᵐ ξ ∂(volume : Measure (Space n)), ‖F k ξ‖ ≤ bound ξ := by
    filter_upwards [h_ae] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [F, bound]; rw [hξ k]
    set r := 2 * π * ‖ξ‖
    have hr : 0 ≤ r := by positivity
    exact norm_sq_add_le_eight
      (abs_slope_sub_le hst (hu_mem k) (hu_ne k) (ha₁ r hr) (hb₁ r hr))
      (abs_slope_sub_le hst (hu_mem k) (hu_ne k) (ha₂ r hr) (hb₂ r hr))
  have hF_lim : ∀ᵐ ξ ∂(volume : Measure (Space n)), Tendsto (fun k ↦ F k ξ) atTop (𝓝 0) := by
    filter_upwards [h_ae] with ξ hξ
    have hFeq : (fun k ↦ F k ξ) = fun k ↦
        ‖(((u k - t)⁻¹ * (a₁ (u k) (2 * π * ‖ξ‖) - a₁ t (2 * π * ‖ξ‖)) -
              b₁ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
            (((u k - t)⁻¹ * (a₂ (u k) (2 * π * ‖ξ‖) - a₂ t (2 * π * ‖ξ‖)) -
              b₂ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖ ^ 2 :=
      funext fun k ↦ by dsimp only [F]; rw [hξ k]
    rw [hFeq]
    set r := 2 * π * ‖ξ‖
    have hr : 0 ≤ r := by positivity
    have hl₁ : Tendsto (fun k ↦ (u k - t)⁻¹ * (a₁ (u k) r - a₁ t r) - b₁ t r) atTop (𝓝 0) := by
      simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul, sub_self] using
        ((hasDerivAt_iff_tendsto_slope.mp
          (ha₁ r hr t ⟨hst, le_add_of_nonneg_right zero_le_one⟩)).comp hu_tend).sub_const
          (b₁ t r)
    have hl₂ : Tendsto (fun k ↦ (u k - t)⁻¹ * (a₂ (u k) r - a₂ t r) - b₂ t r) atTop (𝓝 0) := by
      simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul, sub_self] using
        ((hasDerivAt_iff_tendsto_slope.mp
          (ha₂ r hr t ⟨hst, le_add_of_nonneg_right zero_le_one⟩)).comp hu_tend).sub_const
          (b₂ t r)
    have hsum :=
      ((Complex.continuous_ofReal.tendsto 0).comp hl₁ |>.mul_const
          ((𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ)).add
        ((Complex.continuous_ofReal.tendsto 0).comp hl₂ |>.mul_const
          ((𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ))
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero, norm_zero,
        zero_pow two_ne_zero] using (hsum.norm).pow 2
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

/-- Time differentiability of `τ ↦ h1ValueL n (homFlow n β τ s v)` on `[s, ∞)` (`s ≥ 0`). -/
theorem hasDerivWithinAt_h1ValueL_homFlow (n : ℕ) (β : ℝ) (v : H1Space n × L2Space n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasDerivWithinAt (fun τ ↦ h1ValueL n (homFlow n β τ s v)) (homVel n β t s v) (Ici s) t := by
  refine hasDerivWithinAt_l2_of_fourier hst
    (fun τ r ↦ odeEntry00 β r τ s) (fun τ r ↦ odeEntry01 β r τ s)
    (fun τ r ↦ odeEntry10 β r τ s) (fun τ r ↦ odeEntry11 β r τ s)
    (h1ValueL n v.1) v.2 (fun r ↦ r) (fun _ ↦ 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    filter_upwards [fourier_toComplexL2_h1ValueL_homFlow β τ s v] with ξ hξ
    rw [hξ, clampS_eq_self hs, clampT_eq_self hs hτ]
  · filter_upwards [fourier_toComplexL2_homVel β t s v] with ξ hξ
    rw [hξ, clampS_eq_self hs, clampT_eq_self hs hst]
  · intro r _ τ _; exact hasDerivAt_odeEntry00 β r s τ
  · intro r _ τ _; exact hasDerivAt_odeEntry01 β r s τ
  · intro r hr τ hτ
    exact (abs_odeEntry10_le β r hs hτ.1).trans_eq (abs_of_nonneg hr)
  · intro r _ τ hτ
    exact abs_odeEntry11_le_one β r hs hτ.1
  · simpa only using memLp_mul_fourier_h1ValueL v.1
  · exact (Lp.memLp (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n)).norm.ae_eq
      (.of_forall fun ξ ↦ by simp only [one_mul])

/-- Time differentiability of `τ ↦ h1ValueL n (duhamelKernel n β τ s g)` on `[s, ∞)`
(`s ≥ 0`). -/
theorem hasDerivWithinAt_h1ValueL_duhamelKernel (n : ℕ) (β : ℝ) (g : L2Space n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasDerivWithinAt (fun τ ↦ h1ValueL n (duhamelKernel n β τ s g))
      (duhamelKernelVel n β t s g) (Ici s) t := by
  simpa only [duhamelKernel_eq_homFlow, duhamelKernelVel_eq_homVel] using
    hasDerivWithinAt_h1ValueL_homFlow n β (0, g) hs hst

/-- Sharp energy decay for the homogeneous propagator on `0 ≤ s ≤ t`:
`‖homVel(t, s)v‖² + ‖∇homFlow(t, s)v‖² ≤ ‖v₂‖² + ‖∇v₁‖²`. -/
theorem norm_sq_homVel_add_norm_sq_h1GradL_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (v : H1Space n × L2Space n) :
    ‖homVel n β t s v‖ ^ 2 + ‖h1GradL n (homFlow n β t s v)‖ ^ 2 ≤
      ‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2 := by
  have h1 : ‖homVel n β t s v‖ ^ 2 =
      ∫ ξ : Space n, ‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2 := by
    rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  have h2 : ‖h1GradL n (homFlow n β t s v)‖ ^ 2 =
      ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
        ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2 :=
    norm_h1GradL_sq_eq_integral_fourier _
  have h3 : ‖v.2‖ ^ 2 = ∫ ξ : Space n, ‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2 := by
    rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  have h4 : ‖h1GradL n v.1‖ ^ 2 =
      ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
        ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖ ^ 2 :=
    norm_h1GradL_sq_eq_integral_fourier _
  have hi1 : Integrable (fun ξ : Space n ↦
      ‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hi2 : Integrable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) ^ 2 *
      ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2) volume :=
    (memLp_mul_fourier_h1ValueL (homFlow n β t s v)).integrable_sq.congr
      (.of_forall fun ξ ↦ mul_pow _ _ 2)
  have hi3 : Integrable (fun ξ : Space n ↦ ‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hi4 : Integrable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) ^ 2 *
      ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖ ^ 2) volume :=
    (memLp_mul_fourier_h1ValueL v.1).integrable_sq.congr (.of_forall fun ξ ↦ mul_pow _ _ 2)
  have hmono :
      ∫ ξ : Space n, (‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2 +
          (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2) ≤
        ∫ ξ : Space n, (‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2 +
          (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖ ^ 2) := by
    refine integral_mono_ae (hi1.add hi2) (hi3.add hi4) ?_
    filter_upwards [fourier_homFlow_eq_of_nonneg β hs hst v,
      fourier_homVel_eq_of_nonneg β hs hst v] with ξ hflow hvel
    let r := 2 * π * ‖ξ‖
    let z₁ := (𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ
    let z₂ := (𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ
    have hre := energy_odePropagator_le β r hs hst (z₁.re, z₂.re)
    have him := energy_odePropagator_le β r hs hst (z₁.im, z₂.im)
    simp only [odePropagator_apply_fst, odePropagator_apply_snd] at hre him
    have hn1 : ‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2 =
        (odeEntry10 β r t s * z₁.re + odeEntry11 β r t s * z₂.re) ^ 2 +
          (odeEntry10 β r t s * z₁.im + odeEntry11 β r t s * z₂.im) ^ 2 := by
      refine (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hvel).trans ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, add_zero, sq]
      rfl
    have hn2 : ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2 =
        (odeEntry00 β r t s * z₁.re + odeEntry01 β r t s * z₂.re) ^ 2 +
          (odeEntry00 β r t s * z₁.im + odeEntry01 β r t s * z₂.im) ^ 2 := by
      refine (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hflow).trans ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, add_zero, sq]
      rfl
    have hz1 : ‖z₁‖ ^ 2 = z₁.re ^ 2 + z₁.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hz2 : ‖z₂‖ ^ 2 = z₂.re ^ 2 + z₂.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [hn1, hn2, hz1, hz2]
    calc (odeEntry10 β r t s * z₁.re + odeEntry11 β r t s * z₂.re) ^ 2 +
            (odeEntry10 β r t s * z₁.im + odeEntry11 β r t s * z₂.im) ^ 2 +
          r ^ 2 * ((odeEntry00 β r t s * z₁.re + odeEntry01 β r t s * z₂.re) ^ 2 +
            (odeEntry00 β r t s * z₁.im + odeEntry01 β r t s * z₂.im) ^ 2)
        = (r ^ 2 * (odeEntry00 β r t s * z₁.re + odeEntry01 β r t s * z₂.re) ^ 2 +
            (odeEntry10 β r t s * z₁.re + odeEntry11 β r t s * z₂.re) ^ 2) +
          (r ^ 2 * (odeEntry00 β r t s * z₁.im + odeEntry01 β r t s * z₂.im) ^ 2 +
            (odeEntry10 β r t s * z₁.im + odeEntry11 β r t s * z₂.im) ^ 2) := by ring
      _ ≤ (r ^ 2 * z₁.re ^ 2 + z₂.re ^ 2) + (r ^ 2 * z₁.im ^ 2 + z₂.im ^ 2) :=
          add_le_add hre him
      _ = z₂.re ^ 2 + z₂.im ^ 2 + r ^ 2 * (z₁.re ^ 2 + z₁.im ^ 2) := by ring
  calc ‖homVel n β t s v‖ ^ 2 + ‖h1GradL n (homFlow n β t s v)‖ ^ 2
      = (∫ ξ : Space n, ‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2) +
          ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2 :=
        congrArg₂ (· + ·) h1 h2
    _ = ∫ ξ : Space n, (‖(𝓕 (toComplexL2 n (homVel n β t s v)) : L2Spaceℂ n) ξ‖ ^ 2 +
          (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t s v))) : L2Spaceℂ n) ξ‖ ^ 2) :=
        (integral_add hi1 hi2).symm
    _ ≤ ∫ ξ : Space n, (‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2 +
          (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖ ^ 2) := hmono
    _ = (∫ ξ : Space n, ‖(𝓕 (toComplexL2 n v.2) : L2Spaceℂ n) ξ‖ ^ 2) +
          ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
            ‖(𝓕 (toComplexL2 n (h1ValueL n v.1)) : L2Spaceℂ n) ξ‖ ^ 2 :=
        integral_add hi3 hi4
    _ = ‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2 := (congrArg₂ (· + ·) h3 h4).symm

/-- Sharp `L²` growth estimate for `homFlow` on `0 ≤ s ≤ t`. -/
theorem norm_h1ValueL_homFlow_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (v : H1Space n × L2Space n) :
    ‖h1ValueL n (homFlow n β t s v)‖ ≤
      ‖h1ValueL n v.1‖ + (t - s) * √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) := by
  have hsub : ‖h1ValueL n (homFlow n β t s v) - h1ValueL n (homFlow n β s s v)‖ ≤
      √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) * ‖t - s‖ := by
    refine (convex_Ici s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hasDerivWithinAt_h1ValueL_homFlow n β v hs hτ) (fun τ hτ ↦ ?_)
      (le_refl s) hst
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq rfl
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (norm_sq_homVel_add_norm_sq_h1GradL_le n β hs hτ v)
  rw [homFlow_self, Real.norm_of_nonneg (sub_nonneg.mpr hst), mul_comm] at hsub
  calc ‖h1ValueL n (homFlow n β t s v)‖
      = ‖h1ValueL n v.1 + (h1ValueL n (homFlow n β t s v) - h1ValueL n v.1)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖h1ValueL n v.1‖ + ‖h1ValueL n (homFlow n β t s v) - h1ValueL n v.1‖ :=
        norm_add_le _ _
    _ ≤ ‖h1ValueL n v.1‖ + (t - s) * √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) := by
        linarith only [hsub]

/-- Gradient bound `‖∇(S(t, s)g)‖_{L²} ≤ ‖g‖_{L²}` for `0 ≤ s ≤ t`. -/
theorem norm_h1GradL_duhamelKernel_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) : ‖h1GradL n (duhamelKernel n β t s g)‖ ≤ ‖g‖ := by
  have h := norm_sq_homVel_add_norm_sq_h1GradL_le n β hs hst (0, g)
  have hrhs : ‖((0, g) : H1Space n × L2Space n).2‖ ^ 2 +
      ‖h1GradL n ((0, g) : H1Space n × L2Space n).1‖ ^ 2 = ‖g‖ ^ 2 := by simp
  have hsq : ‖h1GradL n (duhamelKernel n β t s g)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [duhamelKernel_eq_homFlow]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h.trans_eq hrhs)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Value bound `‖S(t, s)g‖_{L²} ≤ (t - s) ‖g‖_{L²}` for `0 ≤ s ≤ t`. -/
theorem norm_h1ValueL_duhamelKernel_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) : ‖h1ValueL n (duhamelKernel n β t s g)‖ ≤ (t - s) * ‖g‖ := by
  have h := norm_h1ValueL_homFlow_le n β hs hst (0, g)
  have h1 : ‖h1ValueL n (0 : H1Space n)‖ +
      (t - s) * √(‖((0, g) : H1Space n × L2Space n).2‖ ^ 2 +
        ‖h1GradL n ((0, g) : H1Space n × L2Space n).1‖ ^ 2) = (t - s) * ‖g‖ := by
    simp [Real.sqrt_sq (norm_nonneg g)]
  rw [duhamelKernel_eq_homFlow]
  exact h.trans_eq h1

/-- Full `H¹` bound `‖S(t, s)g‖_{H¹} ≤ √(1 + (t - s)²) ‖g‖_{L²}` for `0 ≤ s ≤ t`. -/
theorem norm_duhamelKernel_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) : ‖duhamelKernel n β t s g‖ ≤ √(1 + (t - s) ^ 2) * ‖g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_h1Space, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_h1ValueL_duhamelKernel_le n β hs hst g) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_h1GradL_duhamelKernel_le n β hs hst g) 2
  rw [mul_pow] at h1
  linarith only [h1, h2]

/-- Velocity bound `‖∂_t S(t, s)g‖_{L²} ≤ ‖g‖_{L²}` for `0 ≤ s ≤ t`. -/
theorem norm_duhamelKernelVel_le (n : ℕ) (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : L2Space n) : ‖duhamelKernelVel n β t s g‖ ≤ ‖g‖ := by
  have h := norm_sq_homVel_add_norm_sq_h1GradL_le n β hs hst (0, g)
  have hrhs : ‖((0, g) : H1Space n × L2Space n).2‖ ^ 2 +
      ‖h1GradL n ((0, g) : H1Space n × L2Space n).1‖ ^ 2 = ‖g‖ ^ 2 := by simp
  have hsq : ‖duhamelKernelVel n β t s g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [duhamelKernelVel_eq_homVel]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.trans_eq hrhs)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `C¹([s, ∞); L²(ℝⁿ))` regularity of `t ↦ h1ValueL n (homFlow n β t s v)` for `s ≥ 0`. -/
theorem contDiffOn_h1ValueL_homFlow (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (v : H1Space n × L2Space n) :
    ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (homFlow n β t s v)) (Ici s) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici s)]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_h1ValueL_homFlow n β v hs ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (fun t ↦ homVel n β t s v) (Ici s) :=
    ((continuous_homVel_uncurry n β v).comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hcont.congr fun t ht ↦
    (hasDerivWithinAt_h1ValueL_homFlow n β v hs ht).derivWithin (uniqueDiffOn_Ici s t ht)

/-- Linear growth bound on `[0, T]` (`T > 0`) for `(R(t, 0), ∂_t R(t, 0))` in `H¹ × L²`:
`‖homFlow n β t 0 v‖ + ‖homVel n β t 0 v‖ ≤ C * (1 + T) * ‖v‖`. -/
theorem homFlow_add_homVel_le (n : ℕ) (β : ℝ) :
    ∃ C > 0, ∀ (T : ℝ), 0 < T → ∀ t, 0 ≤ t → t ≤ T → ∀ v : H1Space n × L2Space n,
      ‖homFlow n β t 0 v‖ + ‖homVel n β t 0 v‖ ≤ C * (1 + T) * ‖v‖ := by
  refine ⟨5, by norm_num, fun T hT t ht0 htT v ↦ ?_⟩
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt h2pos
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hgrad0 : ‖h1GradL n v.1‖ ≤ ‖v‖ := (norm_h1GradL_le v.1).trans hv1
  have hsq1 : ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv2 2
  have hsq2' : ‖h1GradL n v.1‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad0 2
  have hE : ‖homVel n β t 0 v‖ ^ 2 + ‖h1GradL n (homFlow n β t 0 v)‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have h0 := norm_sq_homVel_add_norm_sq_h1GradL_le n β le_rfl ht0 v
    linarith only [h0, hsq1, hsq2']
  have hsqrtE : √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) ≤ √2 * ‖v‖ := by
    calc √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) ≤ √(2 * ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [hsq1, hsq2'])
      _ = √2 * ‖v‖ := by rw [Real.sqrt_mul h2pos, Real.sqrt_sq (norm_nonneg v)]
  have hvel : ‖homVel n β t 0 v‖ ≤ √2 * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hsq2]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans hE
  have hgrad : ‖h1GradL n (homFlow n β t 0 v)‖ ≤ √2 * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hsq2]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans hE
  have hval : ‖h1ValueL n (homFlow n β t 0 v)‖ ≤ √2 * (1 + T) * ‖v‖ := by
    have h1 := norm_h1ValueL_homFlow_le n β le_rfl ht0 v
    rw [sub_zero] at h1
    have hsqrt2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : ‖h1ValueL n v.1‖ ≤ √2 * ‖v‖ :=
      ((norm_h1ValueL_le v.1).trans hv1).trans (le_mul_of_one_le_left (norm_nonneg v) hsqrt2)
    have h4 : t * √(‖v.2‖ ^ 2 + ‖h1GradL n v.1‖ ^ 2) ≤ T * (√2 * ‖v‖) :=
      mul_le_mul htT hsqrtE (Real.sqrt_nonneg _) (by linarith)
    linarith only [h1, h3, h4]
  have h1T : √2 * ‖v‖ ≤ √2 * (1 + T) * ‖v‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + T by linarith) (Real.sqrt_nonneg 2))
      (norm_nonneg v)
  have hflow : ‖homFlow n β t 0 v‖ ≤ 2 * √2 * (1 + T) * ‖v‖ := by
    have hle := (norm_le_norm_h1ValueL_add_norm_h1GradL (homFlow n β t 0 v)).trans
      (add_le_add hval (hgrad.trans h1T))
    linarith only [hle]
  have hvelT : ‖homVel n β t 0 v‖ ≤ √2 * (1 + T) * ‖v‖ := hvel.trans h1T
  have h5 : 3 * √2 ≤ (5 : ℝ) :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mp (by rw [mul_pow, hsq2]; norm_num)
  have h6 : 3 * √2 * ((1 + T) * ‖v‖) ≤ 5 * ((1 + T) * ‖v‖) :=
    mul_le_mul_of_nonneg_right h5 (mul_nonneg (by linarith) (norm_nonneg v))
  linarith only [hflow, hvelT, h6]

end Papers.arxiv_2111_01433
