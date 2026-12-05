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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inviscid Finite-Time `L²` Singularity Formation (`κ = 0`)

This module formalizes Section 4.1 (`\eqref{e41}`–`\eqref{e44}`), Theorem 2.2,
and the Remark 2.5 general-exponent extension (`r ≥ 5`) of Zhang, Xu, and Li for the inviscid
periodic nonlocal transport equation

`u_t - (H u)_x u_x = 0` on `AddCircle (2 * π)` (`[-\pi, \pi]` with periodic boundary conditions),

starting from odd sine-series initial data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)` in `H³` with
`A_n ≥ 2 δ / n^5` (`δ > 0`) or `A_n ≥ 2 δ / n^r` (`r ≥ 5`). It also establishes
`no_isLocalH3Solution_kappa_zero_of_lower_bound`, showing that the `A_n ≥ 2 δ / n^5` lower bound
produces instantaneous blow-up at `κ = 0` (`w_{m+6}(t) ≥ (δ^7 t^6 / 720) m → ∞` for every `t > 0`).

## Main declarations

* `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_zero`: inductive mode lower bound
  `n w_n(t) ≥ (δ / n^4) (1/2 + δ t)^{n-1}` (`\eqref{e42}`) when `κ = 0`.
* `Papers.arxiv_2108_11741.modeAmp_nonneg_of_kappa_zero`: inductive mode nonnegativity
  `n w_n(t) ≥ 0` (`\eqref{e41}`) when `κ = 0`.
* `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_lower_bound_kappa_zero`: unnormalized
  `L²(-π, π]` Parseval lower bound (`\eqref{e44}`).
* `Papers.arxiv_2108_11741.blowup_kappa_zero`: finite-time `L²` blow-up (`T ≤ 1 / (2 δ)`,
  Theorem 2.2 `\label{th22}`).
* `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_zero_of_lower_bound`: instantaneous
  non-existence of `H³` solutions at `κ = 0` when `A_n ≥ 2 δ / n^5`.
* `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_zero_rpow`,
  `Papers.arxiv_2108_11741.blowup_kappa_zero_rpow`: Remark 2.5 general exponent `r ≥ 5`.

## Source correspondence

* `main.tex`:
  - Theorem 2.2 (`\label{th22}`, lines 175–182) & Section 4.1 (`\eqref{e41}`–`\eqref{e44}`,
    lines 312–352): `Papers.arxiv_2108_11741.modeAmp_nonneg_of_kappa_zero`,
    `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_zero`,
    `Papers.arxiv_2108_11741.intervalIntegral_norm_sq_lower_bound_kappa_zero`,
    `Papers.arxiv_2108_11741.blowup_kappa_zero`,
    `Papers.arxiv_2108_11741.no_isLocalH3Solution_kappa_zero_of_lower_bound`.
  - Remark 2.5 (line 199): `Papers.arxiv_2108_11741.modeAmp_lower_bound_kappa_zero_rpow`,
    `Papers.arxiv_2108_11741.blowup_kappa_zero_rpow`.

## Formalization Notes

* In `\eqref{e44}` (line 348), the Parseval identity for `u(x) = ∑_{n=1}^∞ 2 w_n sin(n x)` on
  `(-π, π]` carries the exact factor `4 π` (`4 π ∑_{n=1}^∞ w_n^2`) rather than `8 π`, since
  `∫_{-π}^π sin^2(n x) dx = π`.
* At `κ = 0`, the hypothesis `A_n ≥ 2 δ / n^5` (`δ > 0`) in Theorem 2.2 admits
  no local-in-time `H³` solution on any `[0, T)` with `T > 0`: iterating the `l = 1` Duhamel
  term six times gives `w_{m+6}(t) ≥ (δ^7 t^6 / 720) m → ∞` as `m → ∞` for every `t > 0`
  (`no_isLocalH3Solution_kappa_zero_of_lower_bound`), whereas finitely supported odd sine data such
  as `φ(x) = 2 sin x` admit a genuine `H³` solution on `[0, 1 / 16)` and blow up at `T ≤ 1 / 4`
  (`blowup_kappa_zero_sinOne` in `Papers/arxiv_2108_11741/LocalOddExistence.lean`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

/-- Continuity of `t ↦ modeAmp u m t` on `[0, T)`. -/
theorem continuousOn_modeAmp {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (m : ℕ) :
    ContinuousOn (modeAmp u m) (Set.Ico 0 T) := by
  have hc : Continuous fun a : CircleSobolev 3 ℂ ↦ (Complex.I * a.coeff m).re := by
    have hcoeff : Continuous fun a : CircleSobolev 3 ℂ ↦ a.coeff m := by
      convert (coeffCLM (m : ℤ) : CircleSobolev 3 ℂ →L[ℂ] ℂ).continuous using 1
      ext a
      simp [coeffCLM_apply]
    exact Complex.continuous_re.comp (continuous_const.mul hcoeff)
  exact hc.comp_continuousOn hu.2.2.1

/-- Elementary calculus inequality used in lines 338–339, 380–381, and 415–416:
`(1/2 + δ t)^{n - 1} ≤ 1 + δ (n - 1) ∫_0^t (1/2 + δ s)^{n - 2} ds` for `δ > 0`, `t ≥ 0`, `n ≥ 2`. -/
theorem one_add_integral_pow_ge {δ t : ℝ}
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 + δ * t) ^ (n - 1) ≤
      1 + δ * ((n - 1 : ℕ) : ℝ) *
        ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by
  let F : ℝ → ℝ := fun s ↦ (1 / 2 + δ * s) ^ (n - 1)
  let f : ℝ → ℝ := fun s ↦ ((n - 1 : ℕ) : ℝ) * δ * (1 / 2 + δ * s) ^ (n - 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (f s) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 / 2 + δ * r) δ s := by
      simpa using ((hasDerivAt_id s).const_mul δ).const_add (1 / 2 : ℝ)
    have hpow := hlin.pow (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hpow
    convert hpow using 1
    dsimp [f]
    ring
  have hf_int : IntervalIntegrable f volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hftc : ∫ s in (0 : ℝ)..t, f s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int
  have hF0 : F 0 ≤ 1 := by
    dsimp [F]
    rw [mul_zero, add_zero]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hint_eq : δ * ((n - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) =
      ∫ s in (0 : ℝ)..t, f s := by
    dsimp [f]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hint_eq, hftc]
  dsimp [F] at hF0 ⊢
  linarith

/-- Lower bound for the inverse-real-power convolution sum (`0 ≤ p`, `n ≥ 2`):
`((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ p) ≤`
`(n : ℝ) * ∑ l ∈ Finset.Ico 1 n, (1 / ((l : ℝ) ^ p)) * (1 / (((n - l : ℕ) : ℝ) ^ p))`. -/
theorem nat_mul_sum_inv_rpow_ge {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ p) ≤
      (n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
        (1 / ((l : ℝ) ^ p)) * (1 / (((n - l : ℕ) : ℝ) ^ p)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmem1 : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have hsingle : (1 / (((1 : ℕ) : ℝ) ^ p)) * (1 / (((n - 1 : ℕ) : ℝ) ^ p)) ≤
      ∑ l ∈ Finset.Ico 1 n, (1 / ((l : ℝ) ^ p)) * (1 / (((n - l : ℕ) : ℝ) ^ p)) :=
    Finset.single_le_sum (f := fun l : ℕ ↦ (1 / ((l : ℝ) ^ p)) * (1 / (((n - l : ℕ) : ℝ) ^ p)))
      (fun l _ ↦ by positivity) hmem1
  have hsub_pos : (0 : ℝ) < (((n - 1 : ℕ) : ℝ) ^ p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n - 1)) p
  have hsub_le : (((n - 1 : ℕ) : ℝ) ^ p) ≤ ((n : ℝ) ^ p) := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    exact Real.rpow_le_rpow (by positivity) hle hp
  have hinv_le : 1 / ((n : ℝ) ^ p) ≤ (1 / (((1 : ℕ) : ℝ) ^ p)) * (1 / (((n - 1 : ℕ) : ℝ) ^ p)) := by
    rw [Nat.cast_one, Real.one_rpow, div_one, one_mul]
    exact one_div_le_one_div_of_le hsub_pos hsub_le
  have hnum_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ p)
      ≤ (n : ℝ) / ((n : ℝ) ^ p) := div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hn0.le p)
    _ = (n : ℝ) * (1 / ((n : ℝ) ^ p)) := by ring
    _ ≤ (n : ℝ) * ((1 / (((1 : ℕ) : ℝ) ^ p)) * (1 / (((n - 1 : ℕ) : ℝ) ^ p))) :=
        mul_le_mul_of_nonneg_left hinv_le hn0.le
    _ ≤ (n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
          (1 / ((l : ℝ) ^ p)) * (1 / (((n - l : ℕ) : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_left hsingle hn0.le

/-- Lower bound for the inverse-fourth-power convolution sum (`n ≥ 2`). -/
theorem nat_mul_sum_inv_pow_four_ge {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 4) ≤
      (n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
        (1 / ((l : ℝ) ^ 4)) * (1 / (((n - l : ℕ) : ℝ) ^ 4)) := by
  have h := nat_mul_sum_inv_rpow_ge (p := (4 : ℝ)) (by norm_num) hn
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl] at h
  simp only [Real.rpow_natCast] at h
  exact h

/-- Summability of squared real odd Fourier amplitudes `∑' m : ℕ, (Re(i u_{m+1}(t)))^2` for any
real odd element `u(t) ∈ CircleSobolev 3 ℂ`. -/
theorem summable_modeAmp_sq_of_isReal_of_isOdd {u : CircleSobolev 3 ℂ}
    (hu_real : IsRealProfile u) (hu_odd : IsOddProfile u) :
    Summable fun m : ℕ ↦ ((Complex.I * u.coeff (((m + 1 : ℕ) : ℤ))).re) ^ 2 := by
  have hsum0 := (hasSum_norm_sq (inclusion (by norm_num : (0 : ℝ) ≤ 3) u)).summable
  have hZ : Summable fun k : ℤ ↦ ‖u.coeff k‖ ^ 2 := by
    refine hsum0.congr fun k ↦ ?_
    rw [mul_zero, weight_zero_left, one_mul, coeff_inclusion]
  have hnat : Summable fun n : ℕ ↦ ‖u.coeff n‖ ^ 2 :=
    hZ.comp_injective Nat.cast_injective
  refine ((summable_nat_add_iff 1).2 hnat).congr fun m ↦ ?_
  have hre : ‖u.coeff (((m + 1 : ℕ) : ℤ))‖ = ‖Complex.I * u.coeff (((m + 1 : ℕ) : ℤ))‖ := by
    simp
  rw [hre, I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile hu_real hu_odd]
  simp [Complex.norm_real]

/-- Divergence of `∑_{m < N} r^m / (m + 1)^p` as `N → ∞` whenever `1 < r` and `0 ≤ p`. -/
theorem exists_sum_rpow_div_rpow_gt {r p : ℝ} (hr : 1 < r) (_hp : 0 ≤ p) (B : ℝ) :
    ∃ N : ℕ, B < ∑ m ∈ Finset.range N, (r ^ m) / (((m + 1 : ℕ) : ℝ) ^ p) := by
  let k : ℕ := Nat.ceil p + 1
  have hk_gt : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  let η : ℝ := r - 1
  have hη : 0 < η := sub_pos.2 hr
  have hchoose_bound : ∀ m : ℕ, k ≤ m →
      (((m - (k - 1) : ℕ) : ℝ) ^ k) * η ^ k / ((Nat.factorial k : ℕ) : ℝ) ≤ r ^ m := by
    intro m hm
    have hbin : ((Nat.choose m k : ℕ) : ℝ) * η ^ k ≤ r ^ m := by
      have hdecomp : r = η + 1 := by dsimp [η]; ring
      rw [hdecomp, add_pow]
      have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hsingle := Finset.single_le_sum (f := fun i ↦ η ^ i * 1 ^ (m - i) * Nat.choose m i)
        (fun i _ ↦ by positivity) hmem
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle
    have hfact : (((m - (k - 1) : ℕ) : ℝ) ^ k) ≤
        ((Nat.choose m k : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
      have hpow_desc : (m - (k - 1)) ^ k ≤ m.descFactorial k := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (m - (k - 1)) ^ k = ∏ _ ∈ Finset.range k, (m - (k - 1)) := by simp
          _ ≤ ∏ i ∈ Finset.range k, (m - i) := by
              refine Finset.prod_le_prod fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              omega
      have hnat : (m - (k - 1)) ^ k ≤ Nat.choose m k * Nat.factorial k := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact hpow_desc
      exact_mod_cast hnat
    have hfact_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.factorial_pos k)
    rw [div_le_iff₀ hfact_pos]
    calc (((m - (k - 1) : ℕ) : ℝ) ^ k) * η ^ k
        ≤ (((Nat.choose m k : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ)) * η ^ k := by gcongr
      _ = (((Nat.choose m k : ℕ) : ℝ) * η ^ k) * ((Nat.factorial k : ℕ) : ℝ) := by ring
      _ ≤ r ^ m * ((Nat.factorial k : ℕ) : ℝ) := by gcongr
  let c : ℝ := η ^ k / (((Nat.factorial k : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1))
  have hc : 0 < c := div_pos (pow_pos hη k)
    (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos k)) (by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt ((max B 0) / c + (2 * k : ℕ))
  let M : ℕ := max (2 * k) K
  have hMk : k ≤ M := by omega
  have hM_ratio : ((M - (k - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ (k - 1)) ≤
      (((M - (k - 1) : ℕ) : ℝ) ^ k) / (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := by
    have hpos_den : (0 : ℝ) < (((M + 1 : ℕ) : ℝ) ^ (k - 1)) :=
      pow_pos (by exact_mod_cast Nat.succ_pos M) (k - 1)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    rw [div_le_div_iff₀ hpos2 hpos_den]
    have hle_m : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M - (k - 1) : ℕ) : ℝ) := by
      have : M + 1 ≤ 2 * (M - (k - 1)) := by omega
      exact_mod_cast this
    have hpow_k : (((M - (k - 1) : ℕ) : ℝ) ^ k) =
        ((M - (k - 1) : ℕ) : ℝ) * (((M - (k - 1) : ℕ) : ℝ) ^ (k - 1)) := by
      have hsucc : (k - 1) + 1 = k := by omega
      calc (((M - (k - 1) : ℕ) : ℝ) ^ k)
          = (((M - (k - 1) : ℕ) : ℝ) ^ ((k - 1) + 1)) := by rw [hsucc]
        _ = ((M - (k - 1) : ℕ) : ℝ) * (((M - (k - 1) : ℕ) : ℝ) ^ (k - 1)) := pow_succ' _ _
    calc ((M - (k - 1) : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ (k - 1))
        ≤ ((M - (k - 1) : ℕ) : ℝ) * ((2 * ((M - (k - 1) : ℕ) : ℝ)) ^ (k - 1)) := by gcongr
      _ = (((M - (k - 1) : ℕ) : ℝ) * (((M - (k - 1) : ℕ) : ℝ) ^ (k - 1))) *
            ((2 : ℝ) ^ (k - 1)) := by rw [mul_pow]; ring
      _ = (((M - (k - 1) : ℕ) : ℝ) ^ k) * ((2 : ℝ) ^ (k - 1)) := by rw [hpow_k]
  have hterm_M : B < (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ p) := by
    have hM1_ge : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have hpos_p : (0 : ℝ) < (((M + 1 : ℕ) : ℝ) ^ p) := Real.rpow_pos_of_pos (by linarith) p
    have hpos_k1 : (0 : ℝ) < (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := by positivity
    have hden_le : (((M + 1 : ℕ) : ℝ) ^ p) ≤ (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := by
      have hk1_ge : p ≤ ((k - 1 : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil p
        have heq : ((k - 1 : ℕ) : ℝ) = (Nat.ceil p : ℝ) := rfl
        linarith
      calc (((M + 1 : ℕ) : ℝ) ^ p) ≤ (((M + 1 : ℕ) : ℝ) ^ ((k - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hM1_ge hk1_ge
        _ = (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := Real.rpow_natCast _ _
    have h1 := hchoose_bound M hMk
    have h2 : c * ((M - (k - 1) : ℕ) : ℝ) ≤ (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := by
      calc c * ((M - (k - 1) : ℕ) : ℝ)
          = (η ^ k / ((Nat.factorial k : ℕ) : ℝ)) *
              (((M - (k - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ (k - 1))) := by
            dsimp [c]; ring
        _ ≤ (η ^ k / ((Nat.factorial k : ℕ) : ℝ)) *
              ((((M - (k - 1) : ℕ) : ℝ) ^ k) / (((M + 1 : ℕ) : ℝ) ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left hM_ratio (by positivity)
        _ = ((((M - (k - 1) : ℕ) : ℝ) ^ k) * η ^ k / ((Nat.factorial k : ℕ) : ℝ)) /
              (((M + 1 : ℕ) : ℝ) ^ (k - 1)) := by ring
        _ ≤ (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ (k - 1)) :=
            div_le_div_of_nonneg_right h1 hpos_k1.le
    have h3 : (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ (k - 1)) ≤ (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ p) :=
      div_le_div_of_nonneg_left (by positivity) hpos_p hden_le
    have hM_gt : (max B 0) / c < ((M - (k - 1) : ℕ) : ℝ) := by
      have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (2 * k) K
      have hsub_cast : ((M - (k - 1) : ℕ) : ℝ) = (M : ℝ) - ((k - 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      have hk_cast : ((k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - 1 ≤ 2 * k)
      linarith
    have hprod_gt : max B 0 < c * ((M - (k - 1) : ℕ) : ℝ) := by
      rwa [div_lt_iff₀ hc, mul_comm] at hM_gt
    exact lt_of_le_of_lt (le_max_left B 0) (lt_of_lt_of_le hprod_gt (h2.trans h3))
  refine ⟨M + 1, ?_⟩
  have hmemM : M ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_self M)
  have hsum_ge : (r ^ M) / (((M + 1 : ℕ) : ℝ) ^ p) ≤
      ∑ m ∈ Finset.range (M + 1), (r ^ m) / (((m + 1 : ℕ) : ℝ) ^ p) :=
    Finset.single_le_sum (f := fun m : ℕ ↦ (r ^ m) / (((m + 1 : ℕ) : ℝ) ^ p))
      (fun m _ ↦ by positivity) hmemM
  exact lt_of_lt_of_le hterm_M hsum_ge

/-- Divergence of `∑_{m < N} r^m / (m + 1)^{10}` as `N → ∞` whenever `1 < r`. -/
theorem exists_sum_rpow_div_pow_ten_gt {r : ℝ} (hr : 1 < r) (B : ℝ) :
    ∃ N : ℕ, B < ∑ m ∈ Finset.range N, (r ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) := by
  have h := exists_sum_rpow_div_rpow_gt (p := (10 : ℝ)) hr (by norm_num) B
  simpa only [show (10 : ℝ) = ((10 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using h

/-- General Remark 2.5 (`r ≥ 5`) inductive mode lower bound when `κ = 0`:
`n w_n(t) ≥ (δ / n^{r - 1}) (1/2 + δ t)^{n - 1}` for all `n ≥ 1` and `t ∈ [0, T)`. -/
theorem modeAmp_lower_bound_kappa_zero_rpow {α δ r : ℝ} (hδ : 0 < δ) (hr : 5 ≤ r)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t) ^ (n - 1) ≤ (n : ℝ) * modeAmp u n t := by
  have hr1 : 0 ≤ r - 1 := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    have hduh := modeAmp_duhamel hu hφ hn ht
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul] at hduh
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hA1 := hA 1 le_rfl
      simp only [Nat.cast_one, Real.one_rpow, div_one, Nat.sub_self, pow_zero, mul_one, one_mul,
        Finset.Ico_self, Finset.sum_empty, intervalIntegral.integral_zero, add_zero] at hduh hA1 ⊢
      linarith
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnr1_pos : (0 : ℝ) < ((n : ℝ) ^ (r - 1)) := Real.rpow_pos_of_pos hn0 (r - 1)
      have hAn := hA n hn
      have hinit_ge : δ / ((n : ℝ) ^ (r - 1)) ≤ (n : ℝ) * (A n / 2) := by
        have h1 : (n : ℝ) * (2 * δ / ((n : ℝ) ^ r)) ≤ (n : ℝ) * A n :=
          mul_le_mul_of_nonneg_left hAn hn0.le
        have hsplit : (n : ℝ) ^ r = ((n : ℝ) ^ (r - 1)) * (n : ℝ) := by
          have hr_eq : r = (r - 1) + 1 := by ring
          conv_lhs => rw [hr_eq, Real.rpow_add_one hn0.ne']
        have heq : (n : ℝ) * (2 * δ / ((n : ℝ) ^ r)) = 2 * (δ / ((n : ℝ) ^ (r - 1))) := by
          rw [hsplit]
          field_simp [hn0.ne', hnr1_pos.ne']
        linarith
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
            (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
            (1 / 2 + δ * s) ^ (n - 2) ≤
          ∑ l ∈ Finset.Ico 1 n,
            (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
        intro s hs
        have hsT : s ∈ Set.Ico 0 T := hsub hs
        have hbase_s : 0 ≤ 1 / 2 + δ * s := by nlinarith [hs.1]
        calc δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
              (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
              (1 / 2 + δ * s) ^ (n - 2)
            = ∑ l ∈ Finset.Ico 1 n,
                ((δ / ((l : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (l - 1)) *
                ((δ / (((n - l : ℕ) : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (n - l - 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
              have hexp : (l - 1) + (n - l - 1) = n - 2 := by omega
              rw [← hexp, pow_add]
              ring
          _ ≤ ∑ l ∈ Finset.Ico 1 n,
                ((l : ℝ) * modeAmp u l s) * (((n - l : ℕ) : ℝ) * modeAmp u (n - l) s) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
              have hm_ge : 1 ≤ n - l := by omega
              have hm_lt : n - l < n := by omega
              have h1 := ih l hl_lt hl_ge s hsT
              have h2 := ih (n - l) hm_lt hm_ge s hsT
              exact mul_le_mul h1 h2 (by positivity)
                ((by positivity :
                  0 ≤ (δ / ((l : ℝ) ^ (r - 1))) * (1 / 2 + δ * s) ^ (l - 1)).trans h1)
          _ = ∑ l ∈ Finset.Ico 1 n,
                (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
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
      have hrhs_cont : ContinuousOn (fun s ↦ ∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s) (Set.Icc 0 t) := by
        refine hsum_cont _ _ fun l _ ↦ ?_
        exact ((continuousOn_const.mul ((continuousOn_modeAmp hu l).mono hsub)).mul
          continuousOn_const).mul ((continuousOn_modeAmp hu (n - l)).mono hsub)
      have hrhs_cont_uIcc : ContinuousOn (fun s ↦ ∑ l ∈ Finset.Ico 1 n,
          (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s)
          (Set.uIcc 0 t) := by
        rwa [Set.uIcc_of_le ht.1]
      have hint_ge := intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable
          (by fun_prop : Continuous fun s : ℝ ↦
            δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
              (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
              (1 / 2 + δ * s) ^ (n - 2)) 0 t)
        (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const_mul] at hint_ge
      have hconv := nat_mul_sum_inv_rpow_ge hr1 hn2
      have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ pow_nonneg (by nlinarith [hs.1]) _
      have hcalc := one_add_integral_pow_ge (δ := δ) (t := t) hn2
      calc (δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t) ^ (n - 1)
          ≤ (δ / ((n : ℝ) ^ (r - 1))) * (1 + δ * ((n - 1 : ℕ) : ℝ) *
              ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2)) :=
            mul_le_mul_of_nonneg_left hcalc (div_nonneg hδ.le hnr1_pos.le)
        _ = δ / ((n : ℝ) ^ (r - 1)) + δ ^ 2 * (((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ (r - 1))) *
              ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by ring
        _ ≤ (n : ℝ) * (A n / 2) +
              δ ^ 2 * ((n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
                (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
              ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2) := by gcongr
        _ = (n : ℝ) * (A n / 2) +
              (n : ℝ) * (δ ^ 2 * (∑ l ∈ Finset.Ico 1 n,
                (1 / ((l : ℝ) ^ (r - 1))) * (1 / (((n - l : ℕ) : ℝ) ^ (r - 1)))) *
                ∫ s in (0 : ℝ)..t, (1 / 2 + δ * s) ^ (n - 2)) := by ring
        _ ≤ (n : ℝ) * (A n / 2) +
              (n : ℝ) * ∫ s in (0 : ℝ)..t, ∑ l ∈ Finset.Ico 1 n,
                (l : ℝ) * modeAmp u l s * ((n - l : ℕ) : ℝ) * modeAmp u (n - l) s := by gcongr
        _ = (n : ℝ) * modeAmp u n t := by rw [hduh]; ring

/-- Inductive mode lower bound (`\eqref{e42}`) when `κ = 0`:
`n w_n(t) ≥ (δ / n^4) (1/2 + δ t)^{n - 1}` for all `n ≥ 1` and `t ∈ [0, T)`. -/
theorem modeAmp_lower_bound_kappa_zero {α δ : ℝ} (hδ : 0 < δ) {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n) :
    ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T,
      (δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1) ≤ (n : ℝ) * modeAmp u n t := by
  have hAr : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ (5 : ℝ)) ≤ A n := by
    intro n hn
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact hA n hn
  have h := modeAmp_lower_bound_kappa_zero_rpow (r := (5 : ℝ)) hδ (by norm_num) hu hφ hAr
  intro n hn t ht
  have h1 := h n hn t ht
  have hr_eq : (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) := by norm_num
  rwa [hr_eq, Real.rpow_natCast] at h1

/-- Nonnegativity of `n w_n(t)` (`\eqref{e41}`) when `κ = 0`. -/
theorem modeAmp_nonneg_of_kappa_zero {α δ : ℝ} (hδ : 0 < δ) {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 ≤ (n : ℝ) * modeAmp u n t := by
  have hlb := modeAmp_lower_bound_kappa_zero hδ hu hφ hA n hn t ht
  have hbase : 0 ≤ 1 / 2 + δ * t := by nlinarith [ht.1]
  exact (by positivity : 0 ≤ (δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1)).trans hlb

/-- Unnormalized `L²(-π, π]` Parseval lower bound (`\eqref{e44}`) when `κ = 0`:
`4 π δ^2 ∑_{m=0}^{N-1} ((1/2 + δ t)^2)^m / (m + 1)^{10} ≤ ∫_{-π}^π |u(t, x)|^2 dx`. -/
theorem intervalIntegral_norm_sq_lower_bound_kappa_zero {α δ : ℝ} (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (N : ℕ) :
    4 * Real.pi * δ ^ 2 *
        ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) ≤
      ∫ x in -Real.pi..Real.pi,
        ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2 := by
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  have hpars := intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd
    (by norm_num : (1 / 2 : ℝ) < 3) (hu_real t ht) (hu_odd t ht)
  rw [hpars]
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t ht) (hu_odd t ht)
  have hpartial : ∑ m ∈ Finset.range N, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 ≤
      ∑' m : ℕ, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
    hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hterm : ∀ m : ℕ,
      δ ^ 2 * ((((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)) ≤
        ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 := by
    intro m
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlb := modeAmp_lower_bound_kappa_zero hδ hu hφ hA n hn t ht
    have hbase : 0 ≤ 1 / 2 + δ * t := by nlinarith [ht.1]
    have hsq : ((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ (n - 1)) ^ 2 ≤
        ((n : ℝ) * modeAmp u n t) ^ 2 := by
      gcongr
    have hsub : n - 1 = m := Nat.succ_sub_one m
    rw [hsub] at hsq
    have hdiv : (((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m) ^ 2) / ((n : ℝ) ^ 2) ≤
        modeAmp u n t ^ 2 := by
      rw [div_le_iff₀ (pow_pos hn0 2)]
      calc ((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m) ^ 2
          ≤ ((n : ℝ) * modeAmp u n t) ^ 2 := hsq
        _ = modeAmp u n t ^ 2 * ((n : ℝ) ^ 2) := by ring
    have heq : (((δ / ((n : ℝ) ^ 4)) * (1 / 2 + δ * t) ^ m) ^ 2) / ((n : ℝ) ^ 2) =
        δ ^ 2 * ((((1 / 2 + δ * t) ^ 2) ^ m) / ((n : ℝ) ^ 10)) := by
      have hpow_comm : ((1 / 2 + δ * t) ^ m) ^ 2 = ((1 / 2 + δ * t) ^ 2) ^ m :=
        pow_right_comm _ _ _
      rw [mul_pow, div_pow, hpow_comm]
      set X : ℝ := ((1 / 2 + δ * t) ^ 2) ^ m
      field_simp [hn0.ne']
    rw [heq] at hdiv
    exact hdiv
  calc 4 * Real.pi * δ ^ 2 *
        ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)
      = 4 * Real.pi * (δ ^ 2 *
          ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)) := by
        ring
    _ = 4 * Real.pi * ∑ m ∈ Finset.range N,
          δ ^ 2 * ((((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * Real.pi * ∑ m ∈ Finset.range N, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m) (by positivity)
    _ ≤ 4 * Real.pi * ∑' m : ℕ, ((Complex.I * (u t).coeff (m + 1)).re) ^ 2 :=
        mul_le_mul_of_nonneg_left hpartial (by positivity)

/-- Theorem 2.2 (`\label{th22}`, inviscid blow-up for `κ = 0`). -/
theorem blowup_kappa_zero {α δ : ℝ} (hδ : 0 < δ) {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n) :
    (∀ t : ℝ, 1 / (2 * δ) < t → ∀ B : ℝ,
      ∃ N : ℕ, B < 4 * Real.pi * δ ^ 2 *
        ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10)) ∧
    (∀ {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution 0 α hα hα1 φ T u →
      T ≤ 1 / (2 * δ) ∧
        ∀ t ∈ Set.Ico 0 T, ∀ N : ℕ,
          4 * Real.pi * δ ^ 2 *
              ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) ≤
            ∫ x in -Real.pi..Real.pi,
              ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t) x‖ ^ 2) := by
  have hdiv : ∀ t : ℝ, 1 / (2 * δ) < t → ∀ B : ℝ,
      ∃ N : ℕ, B < 4 * Real.pi * δ ^ 2 *
        ∑ m ∈ Finset.range N, (((1 / 2 + δ * t) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 10) := by
    intro t ht B
    have hgt1 : 1 < 1 / 2 + δ * t := by
      rw [div_lt_iff₀ (by positivity)] at ht
      linarith
    have hr : 1 < (1 / 2 + δ * t) ^ 2 := by nlinarith
    have hc : 0 < 4 * Real.pi * δ ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_sum_rpow_div_pow_ten_gt hr (B / (4 * Real.pi * δ ^ 2))
    refine ⟨N, ?_⟩
    rwa [div_lt_iff₀ hc, mul_comm] at hN
  refine ⟨hdiv, fun {T u} hu ↦ ⟨?_, fun t ht N ↦
    intervalIntegral_norm_sq_lower_bound_kappa_zero hδ hu hφ hA ht N⟩⟩
  by_contra hnot
  push Not at hnot
  let t₀ : ℝ := (1 / (2 * δ) + T) / 2
  have ht₀_gt : 1 / (2 * δ) < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith
  have ht₀_pos : 0 ≤ t₀ := (div_pos one_pos (by positivity)).le.trans ht₀_gt.le
  have ht₀_mem : t₀ ∈ Set.Ico 0 T := ⟨ht₀_pos, ht₀_lt⟩
  let I : ℝ := ∫ x in -Real.pi..Real.pi,
    ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t₀) x‖ ^ 2
  obtain ⟨N, hN⟩ := hdiv t₀ ht₀_gt I
  have hle := intervalIntegral_norm_sq_lower_bound_kappa_zero hδ hu hφ hA ht₀_mem N
  linarith

/-- Remark 2.5 (`r ≥ 5`) inviscid blow-up: for any `5 ≤ r`, `0 < δ`, `IsOddSineData A φ`, and
`A_n ≥ 2 δ / n^r`, any local-in-time `H³` solution at `κ = 0` satisfies `T ≤ 1 / (2 * δ)`. -/
theorem blowup_kappa_zero_rpow {α δ r : ℝ} (hδ : 0 < δ) (hr : 5 ≤ r)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u) :
    T ≤ 1 / (2 * δ) := by
  by_contra hnot
  push Not at hnot
  let t₀ : ℝ := (1 / (2 * δ) + T) / 2
  have ht₀_gt : 1 / (2 * δ) < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith
  have ht₀_pos : 0 ≤ t₀ := (div_pos one_pos (by positivity)).le.trans ht₀_gt.le
  have ht₀_mem : t₀ ∈ Set.Ico 0 T := ⟨ht₀_pos, ht₀_lt⟩
  have hgt1 : 1 < 1 / 2 + δ * t₀ := by
    rw [div_lt_iff₀ (by positivity)] at ht₀_gt
    linarith
  have hr_base : 1 < (1 / 2 + δ * t₀) ^ 2 := by nlinarith
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t₀ ht₀_mem) (hu_odd t₀ ht₀_mem)
  let S : ℝ := ∑' m : ℕ, ((Complex.I * (u t₀).coeff (m + 1)).re) ^ 2
  have hc : 0 < δ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_sum_rpow_div_rpow_gt (p := 2 * r) hr_base (by linarith) (S / δ ^ 2)
  have hS_lt : S < δ ^ 2 * ∑ m ∈ Finset.range N,
      (((1 / 2 + δ * t₀) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ (2 * r)) := by
    rwa [div_lt_iff₀ hc, mul_comm] at hN
  have hpartial := hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hsum_le : δ ^ 2 * ∑ m ∈ Finset.range N,
      (((1 / 2 + δ * t₀) ^ 2) ^ m) / (((m + 1 : ℕ) : ℝ) ^ (2 * r)) ≤
      ∑ m ∈ Finset.range N, ((Complex.I * (u t₀).coeff (m + 1)).re) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlb := modeAmp_lower_bound_kappa_zero_rpow hδ hr hu hφ hA n hn t₀ ht₀_mem
    have hbase : 0 ≤ 1 / 2 + δ * t₀ := by nlinarith [ht₀_mem.1]
    have hsq : ((δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t₀) ^ (n - 1)) ^ 2 ≤
        ((n : ℝ) * modeAmp u n t₀) ^ 2 := by
      gcongr
    have hsub : n - 1 = m := Nat.succ_sub_one m
    rw [hsub] at hsq
    have hdiv : (((δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t₀) ^ m) ^ 2) / ((n : ℝ) ^ 2) ≤
        modeAmp u n t₀ ^ 2 := by
      rw [div_le_iff₀ (pow_pos hn0 2)]
      calc ((δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t₀) ^ m) ^ 2
          ≤ ((n : ℝ) * modeAmp u n t₀) ^ 2 := hsq
        _ = modeAmp u n t₀ ^ 2 * ((n : ℝ) ^ 2) := by ring
    have heq : (((δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t₀) ^ m) ^ 2) / ((n : ℝ) ^ 2) =
        δ ^ 2 * ((((1 / 2 + δ * t₀) ^ 2) ^ m) / ((n : ℝ) ^ (2 * r))) := by
      have hpow_comm : ((1 / 2 + δ * t₀) ^ m) ^ 2 = ((1 / 2 + δ * t₀) ^ 2) ^ m :=
        pow_right_comm _ _ _
      have hrpow_sq : (((n : ℝ) ^ (r - 1)) ^ 2) * ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 * r) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (r - 1)) 2, ← Real.rpow_mul hn0.le,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]
        congr 1
        ring
      calc (((δ / ((n : ℝ) ^ (r - 1))) * (1 / 2 + δ * t₀) ^ m) ^ 2) / ((n : ℝ) ^ 2)
          = (δ ^ 2 * (((1 / 2 + δ * t₀) ^ 2) ^ m)) /
              ((((n : ℝ) ^ (r - 1)) ^ 2) * ((n : ℝ) ^ 2)) := by
            rw [mul_pow, div_pow, hpow_comm]
            ring
        _ = (δ ^ 2 * (((1 / 2 + δ * t₀) ^ 2) ^ m)) / ((n : ℝ) ^ (2 * r)) := by rw [hrpow_sq]
        _ = δ ^ 2 * ((((1 / 2 + δ * t₀) ^ 2) ^ m) / ((n : ℝ) ^ (2 * r))) := by ring
    rw [heq] at hdiv
    exact hdiv
  dsimp [S] at hS_lt
  push_cast at hpartial hsum_le hS_lt
  linarith

private lemma duhamel_l1_step {α δ C : ℝ} {k : ℕ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution 0 α hα hα1 φ T u)
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ s ∈ Set.Ico 0 T, C * s ^ k ≤ modeAmp u n s)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    δ * (n : ℝ) * C * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ≤ modeAmp u (n + 1) t := by
  have hduh := modeAmp_duhamel hu hφ (by omega : 1 ≤ n + 1) ht
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul] at hduh
  have hA_nonneg : 0 ≤ A (n + 1) / 2 := by
    have h1 := hA (n + 1) (by omega)
    have hpos : 0 ≤ 2 * δ / (((n + 1 : ℕ) : ℝ) ^ 5) := by positivity
    linarith
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      δ * (n : ℝ) * C * s ^ k ≤
        ∑ l ∈ Finset.Ico 1 (n + 1),
          (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s := by
    intro s hs
    have hsT : s ∈ Set.Ico 0 T := hsub hs
    have hmem1 : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun l : ℕ ↦ (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
      (fun l hl ↦ by
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hl_lt : l < n + 1 := (Finset.mem_Ico.1 hl).2
        have hm_ge : 1 ≤ n + 1 - l := by omega
        have h1 := modeAmp_nonneg_of_kappa_zero hδ hu hφ hA hl_ge hsT
        have h2 := modeAmp_nonneg_of_kappa_zero hδ hu hφ hA hm_ge hsT
        calc 0 ≤ ((l : ℝ) * modeAmp u l s) * (((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s) :=
              mul_nonneg h1 h2
          _ = (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s := by
              ring)
      hmem1
    have hw1 : δ ≤ modeAmp u 1 s := by
      have h1 := modeAmp_lower_bound_kappa_zero hδ hu hφ hA 1 le_rfl s hsT
      simpa using h1
    have hwn := hprev s hsT
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub1, Nat.cast_one, one_mul] at hsingle
    have hs0 := hs.1
    have hsingle' : modeAmp u 1 s * ((n : ℝ) * modeAmp u n s) ≤
        ∑ l ∈ Finset.Ico 1 (n + 1),
          (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s := by
      linarith
    calc δ * (n : ℝ) * C * s ^ k
        = δ * ((n : ℝ) * (C * s ^ k)) := by ring
      _ ≤ modeAmp u 1 s * ((n : ℝ) * modeAmp u n s) :=
          mul_le_mul hw1 (mul_le_mul_of_nonneg_left hwn (Nat.cast_nonneg n))
            (by positivity) (by linarith)
      _ ≤ ∑ l ∈ Finset.Ico 1 (n + 1),
            (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s := hsingle'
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
  have hrhs_cont : ContinuousOn (fun s ↦ ∑ l ∈ Finset.Ico 1 (n + 1),
      (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
      (Set.Icc 0 t) := by
    refine hsum_cont _ _ fun l _ ↦ ?_
    exact ((continuousOn_const.mul ((continuousOn_modeAmp hu l).mono hsub)).mul
      continuousOn_const).mul ((continuousOn_modeAmp hu (n + 1 - l)).mono hsub)
  have hrhs_cont_uIcc : ContinuousOn (fun s ↦ ∑ l ∈ Finset.Ico 1 (n + 1),
      (l : ℝ) * modeAmp u l s * ((n + 1 - l : ℕ) : ℝ) * modeAmp u (n + 1 - l) s)
      (Set.uIcc 0 t) := by
    rwa [Set.uIcc_of_le ht.1]
  have hint_ge := intervalIntegral.integral_mono_on ht.1
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun s : ℝ ↦ δ * (n : ℝ) * C * s ^ k) 0 t)
    (hrhs_cont_uIcc.intervalIntegrable (μ := MeasureTheory.volume)) hpt
  rw [intervalIntegral.integral_const_mul] at hint_ge
  have hint_eval : ∫ s in (0 : ℝ)..t, s ^ k = t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    let F : ℝ → ℝ := fun r ↦ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (r ^ k) r := by
      intro r _
      have hpow := ((hasDerivAt_id r).pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)
      simp only [id_eq, Nat.add_sub_cancel] at hpow
      refine hpow.congr_deriv ?_
      field_simp [hk1.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hF0 : F 0 = 0 := by simp [F]
    rw [hftc, hF0, sub_zero]
  rw [hint_eval] at hint_ge
  linarith

/-- Instantaneous blow-up / non-existence at `κ = 0` under `A_n ≥ 2 δ / n^5` (`δ > 0`):
iterating the `l = 1` Duhamel coupling six times yields `w_{m+6}(t) ≥ (δ^7 t^6 / 720) m → ∞` as
`m → ∞` for every `t > 0`, contradicting `u(t) ∈ CircleSobolev 3 ℂ`. -/
theorem no_isLocalH3Solution_kappa_zero_of_lower_bound {α δ : ℝ} (hδ : 0 < δ)
    {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ A n)
    {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ} :
    ¬ IsLocalH3Solution 0 α hα hα1 φ T u := by
  intro hu
  have hstep0 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ / ((m : ℝ) ^ 5)) * s ^ 0 ≤ modeAmp u m s := by
    intro m hm s hs
    have hduh := modeAmp_duhamel hu hφ hm hs
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul] at hduh
    have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..s, ∑ l ∈ Finset.Ico 1 m,
        (l : ℝ) * modeAmp u l r * ((m - l : ℕ) : ℝ) * modeAmp u (m - l) r := by
      refine intervalIntegral.integral_nonneg hs.1 fun r hr ↦ Finset.sum_nonneg fun l hl ↦ ?_
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hl_lt : l < m := (Finset.mem_Ico.1 hl).2
      have hm_ge : 1 ≤ m - l := by omega
      have hrT : r ∈ Set.Ico 0 T := ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩
      have h1 := modeAmp_nonneg_of_kappa_zero hδ hu hφ hA hl_ge hrT
      have h2 := modeAmp_nonneg_of_kappa_zero hδ hu hφ hA hm_ge hrT
      calc 0 ≤ ((l : ℝ) * modeAmp u l r) * (((m - l : ℕ) : ℝ) * modeAmp u (m - l) r) :=
            mul_nonneg h1 h2
        _ = (l : ℝ) * modeAmp u l r * ((m - l : ℕ) : ℝ) * modeAmp u (m - l) r := by ring
    have hAm := hA m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv : δ / ((m : ℝ) ^ 5) ≤ A m / 2 := by
      have h1 : 2 * (δ / ((m : ℝ) ^ 5)) = 2 * δ / ((m : ℝ) ^ 5) := by ring
      linarith
    simp only [pow_zero, mul_one]
    linarith
  have hstep1 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ ^ 2 / ((m : ℝ) ^ 4)) * s ^ 1 ≤ modeAmp u (m + 1) s := by
    intro m hm s hs
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA hm (hstep0 m hm) hs
    convert h using 1
    simp only [Nat.cast_one, zero_add, pow_one, div_one]
    field_simp [hm0.ne']
  have hstep2 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ ^ 3 / (2 * (m : ℝ) ^ 3)) * s ^ 2 ≤ modeAmp u (m + 2) s := by
    intro m hm s hs
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA (by omega : 1 ≤ m + 1) (hstep1 m hm) hs
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hs0 := hs.1
    calc (δ ^ 3 / (2 * (m : ℝ) ^ 3)) * s ^ 2
        = δ * (m : ℝ) * (δ ^ 2 / ((m : ℝ) ^ 4)) * (s ^ 2 / 2) := by
          field_simp [hm0.ne']
      _ ≤ δ * ((m + 1 : ℕ) : ℝ) * (δ ^ 2 / ((m : ℝ) ^ 4)) *
            (s ^ (1 + 1) / (((1 + 1 : ℕ) : ℝ))) := by
          have h2eq : (((1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
          rw [h2eq]
          gcongr
      _ ≤ modeAmp u (m + 2) s := h
  have hstep3 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ ^ 4 / (6 * (m : ℝ) ^ 2)) * s ^ 3 ≤ modeAmp u (m + 3) s := by
    intro m hm s hs
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA (by omega : 1 ≤ m + 2) (hstep2 m hm) hs
    have hm_le : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 2)
    have hs0 := hs.1
    calc (δ ^ 4 / (6 * (m : ℝ) ^ 2)) * s ^ 3
        = δ * (m : ℝ) * (δ ^ 3 / (2 * (m : ℝ) ^ 3)) * (s ^ 3 / 3) := by
          field_simp [hm0.ne']; ring
      _ ≤ δ * ((m + 2 : ℕ) : ℝ) * (δ ^ 3 / (2 * (m : ℝ) ^ 3)) *
            (s ^ (2 + 1) / (((2 + 1 : ℕ) : ℝ))) := by
          have h3eq : (((2 + 1 : ℕ) : ℝ)) = 3 := by norm_num
          rw [h3eq]
          gcongr
      _ ≤ modeAmp u (m + 3) s := h
  have hstep4 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ ^ 5 / (24 * (m : ℝ))) * s ^ 4 ≤ modeAmp u (m + 4) s := by
    intro m hm s hs
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA (by omega : 1 ≤ m + 3) (hstep3 m hm) hs
    have hm_le : (m : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 3)
    have hs0 := hs.1
    calc (δ ^ 5 / (24 * (m : ℝ))) * s ^ 4
        = δ * (m : ℝ) * (δ ^ 4 / (6 * (m : ℝ) ^ 2)) * (s ^ 4 / 4) := by
          field_simp [hm0.ne']; ring
      _ ≤ δ * ((m + 3 : ℕ) : ℝ) * (δ ^ 4 / (6 * (m : ℝ) ^ 2)) *
            (s ^ (3 + 1) / (((3 + 1 : ℕ) : ℝ))) := by
          have h4eq : (((3 + 1 : ℕ) : ℝ)) = 4 := by norm_num
          rw [h4eq]
          gcongr
      _ ≤ modeAmp u (m + 4) s := h
  have hstep5 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      (δ ^ 6 / 120) * s ^ 5 ≤ modeAmp u (m + 5) s := by
    intro m hm s hs
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA (by omega : 1 ≤ m + 4) (hstep4 m hm) hs
    have hm_le : (m : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 4)
    have hs0 := hs.1
    calc (δ ^ 6 / 120) * s ^ 5
        = δ * (m : ℝ) * (δ ^ 5 / (24 * (m : ℝ))) * (s ^ 5 / 5) := by
          field_simp [hm0.ne']; ring
      _ ≤ δ * ((m + 4 : ℕ) : ℝ) * (δ ^ 5 / (24 * (m : ℝ))) *
            (s ^ (4 + 1) / (((4 + 1 : ℕ) : ℝ))) := by
          have h5eq : (((4 + 1 : ℕ) : ℝ)) = 5 := by norm_num
          rw [h5eq]
          gcongr
      _ ≤ modeAmp u (m + 5) s := h
  have hstep6 : ∀ (m : ℕ), 1 ≤ m → ∀ s ∈ Set.Ico 0 T,
      ((δ ^ 7 * s ^ 6 / 720) * (m : ℝ)) ≤ modeAmp u (m + 6) s := by
    intro m hm s hs
    have h := duhamel_l1_step hδ (by positivity) hu hφ hA (by omega : 1 ≤ m + 5) (hstep5 m hm) hs
    have hm_le : (m : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 5)
    have hs0 := hs.1
    calc (δ ^ 7 * s ^ 6 / 720) * (m : ℝ)
        = δ * (m : ℝ) * (δ ^ 6 / 120) * (s ^ 6 / 6) := by ring
      _ ≤ δ * ((m + 5 : ℕ) : ℝ) * (δ ^ 6 / 120) *
            (s ^ (5 + 1) / (((5 + 1 : ℕ) : ℝ))) := by
          have h6eq : (((5 + 1 : ℕ) : ℝ)) = 6 := by norm_num
          rw [h6eq]
          gcongr
      _ ≤ modeAmp u (m + 6) s := h
  let t : ℝ := T / 2
  have ht_pos : 0 < t := half_pos hu.1
  have ht_mem : t ∈ Set.Ico 0 T := ⟨ht_pos.le, half_lt_self hu.1⟩
  have hu_real := isRealProfile_of_isLocalH3Solution hu hφ
  have hu_odd := isOddProfile_of_isLocalH3Solution hu hφ
  have hsumm := summable_modeAmp_sq_of_isReal_of_isOdd (hu_real t ht_mem) (hu_odd t ht_mem)
  let S : ℝ := ∑' j : ℕ, ((Complex.I * (u t).coeff (j + 1)).re) ^ 2
  let c : ℝ := δ ^ 7 * t ^ 6 / 720
  have hc : 0 < c := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (max S 0) / c + 1)
  let m : ℕ := max 1 K
  have hm1 : 1 ≤ m := le_max_left 1 K
  have hlb := hstep6 m hm1 t ht_mem
  have hm_gt : Real.sqrt (max S 0) < c * (m : ℝ) := by
    have hKm : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 K
    have h1 : Real.sqrt (max S 0) / c < (m : ℝ) := by linarith
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  have hsq_gt : S < (modeAmp u (m + 6) t) ^ 2 := by
    have hsq1 : max S 0 < (c * (m : ℝ)) ^ 2 := by
      calc max S 0 = Real.sqrt (max S 0) ^ 2 := (Real.sq_sqrt (le_max_right S 0)).symm
        _ < (c * (m : ℝ)) ^ 2 := by gcongr
    have hsq2 : (c * (m : ℝ)) ^ 2 ≤ (modeAmp u (m + 6) t) ^ 2 := by gcongr
    exact lt_of_le_of_lt (le_max_left S 0) (lt_of_lt_of_le hsq1 hsq2)
  have hterm_le : ((Complex.I * (u t).coeff (((m + 5) + 1 : ℕ) : ℤ)).re) ^ 2 ≤ S :=
    hsumm.le_tsum (m + 5) fun _ _ ↦ sq_nonneg _
  have heq_idx : ((m + 5) + 1 : ℕ) = m + 6 := by omega
  rw [heq_idx] at hterm_le
  change (modeAmp u (m + 6) t) ^ 2 ≤ S at hterm_le
  linarith

end Papers.arxiv_2108_11741
