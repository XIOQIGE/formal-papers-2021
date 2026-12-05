module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Barbara Ripani, Andrea Modenini, Roberto Garello, Gabriel
Maiolini Capez, Guido Montorsi, "On the use of PN Ranging with High-rate
Spectrally-efficient Modulations", arXiv:2104.14397 (v1),
https://arxiv.org/abs/2104.14397. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2104_14397.ShapingPulses
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# System Model and Receiver Cancellation for PN Ranging with PSK/APSK Modulations

This module formalizes the transmitter system model and the parallel closed-loop
receiver cancellation scheme for combined Pseudo-Noise (PN) ranging and filtered
Phase-Shift Keying / Amplitude Phase-Shift Keying (PSK/APSK) telemetry from
Sections 2 and 3 of `arXiv:2104.14397v1`:

* `telemetrySignal`: infinite baseband telemetry series
  $x_{\mathrm{TM}}(t) = \sum_{k \in \mathbb{Z}} a_k p(t - k T)$ (Equation (1)),
  with unconditional summability, uniform boundedness, and continuity for
  bounded symbol sequences and `srrcPulse` shaping ($\beta > 0$, $T > 0$).
* `rangingPhase` and `rangingSignal`: infinite ranging phase
  $\Phi_{\mathrm{RG}}(t) = m_{\mathrm{RG}} \sum_{k \in \mathbb{Z}} c_k h(t - k T_c)$
  (Equation (2), ``), locally finite single-chip reduction for
  `sinChipPulse`, continuity, and unit-modulus phasor
  $r_{\mathrm{RG}}(t) = e^{j \Phi_{\mathrm{RG}}(t)}$.
* `IsNonCommensurablePeriod`, `transmittedSignal`, and `receivedSignal`: CCSDS 2.4.22A
  period non-commensurability $T_c \ne n T$ ($n \in \mathbb{Z}^+$), transmitted signal
  $x_{\mathrm{TM}}(t) r_{\mathrm{RG}}(t)$ (Figure 1), and AWGN received signal
  $y(t) = x_{\mathrm{TM}}(t) r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) + w(t)$ (Equation (3)).
* `rangingCancellation` and `telemetryCancellation`: parallel closed-loop cancellation
  (Figure 2, Equations (4)–(5)) together with proper complex Gaussian phasor
  invariance via `TauCeti.Probability.properComplexGaussianMeasure` and covariance
  preservation of `telemetryCancelledNoise`.

## Source correspondence

* Section 2, Equation (1): `telemetrySignal`, `summable_telemetrySignal_srrc`,
  `norm_telemetrySignal_srrc_le`, `continuous_telemetrySignal_srrc`.
* Section 2, Equation (2) (``): `rangingPhase`, `rangingSignal`,
  `rangingPhase_sinChipPulse_eq`, `continuous_rangingPhase_sinChipPulse`,
  `IsNonCommensurablePeriod`.
* Section 2, Figure 1 (``) and Equation (3): `transmittedSignal`,
  `receivedSignal`.
* Section 3 (``), Figure 2 (``),
  Equation (4) (``): `rangingCancellation`,
  `rangingCancellation_eq_telemetry_add_noise`, `hasLaw_mul_star_rangingSignal`.
* Section 3, Equation (5) (``) and Footnote 1:
  `telemetryCancellation`, `telemetryCancelledNoise`, `telemetryCancellation_eq`,
  `integral_norm_sq_star_mul_eq`, `integral_rangingSignal_mul_norm_sq`,
  `integral_telemetryCancelledNoise_mul_star_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14397

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Topology Matrix ComplexOrder

/-! ### Baseband telemetry waveform and unconditional SRRC summability -/

/-- The complex baseband modulated telemetry waveform
$x_{\mathrm{TM}}(t) = \sum_{k \in \mathbb{Z}} a_k p(t - k T)$ with complex
symbol sequence `a : ℤ → ℂ`, real shaping pulse `p : ℝ → ℝ`, and symbol period `T`. -/
noncomputable def telemetrySignal (a : ℤ → ℂ) (p : ℝ → ℝ) (T t : ℝ) : ℂ :=
  ∑' k : ℤ, a k * (p (t - (k : ℝ) * T) : ℂ)

/-- Definitional expansion of `telemetrySignal`. -/
theorem telemetrySignal_def (a : ℤ → ℂ) (p : ℝ → ℝ) (T t : ℝ) :
    telemetrySignal a p T t = ∑' k : ℤ, a k * (p (t - (k : ℝ) * T) : ℂ) := by
  rw [telemetrySignal]

/-- Reduction of `telemetrySignal` to a finite sum when `a` vanishes outside `s : Finset ℤ`. -/
theorem telemetrySignal_eq_sum_of_support {s : Finset ℤ} {a : ℤ → ℂ} (p : ℝ → ℝ) (T t : ℝ)
    (hsupp : ∀ k, k ∉ s → a k = 0) :
    telemetrySignal a p T t = ∑ k ∈ s, a k * (p (t - (k : ℝ) * T) : ℂ) := by
  rw [telemetrySignal_def]
  apply tsum_eq_sum
  intro k hk
  simp [hsupp k hk]

@[simp, grind =]
theorem telemetrySignal_zero_symbols (p : ℝ → ℝ) (T t : ℝ) :
    telemetrySignal (fun _ ↦ 0) p T t = 0 := by
  simp [telemetrySignal]

/-- Shift covariance of `telemetrySignal`: translating time by $m T$ shifts the
symbol sequence by $m$. -/
theorem telemetrySignal_add_int_mul (a : ℤ → ℂ) (p : ℝ → ℝ) (T t : ℝ) (m : ℤ) :
    telemetrySignal a p T (t + (m : ℝ) * T) =
      telemetrySignal (fun k ↦ a (k + m)) p T t := by
  rw [telemetrySignal_def, telemetrySignal_def]
  refine ((Equiv.addRight m).tsum_eq
    (fun k ↦ a k * (p (t + (m : ℝ) * T - (k : ℝ) * T) : ℂ))).symm.trans ?_
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  have harg : t + (m : ℝ) * T - ((k : ℝ) + (m : ℝ)) * T = t - (k : ℝ) * T := by ring
  rw [harg]

private lemma summable_inv_one_add_int_sub_sq (u : ℝ) :
    Summable (fun k : ℤ ↦ (1 + (u - (k : ℝ)) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have htail : ∀ (s : ℝ), Summable (fun n : ℕ ↦ (1 + (s - (n : ℝ)) ^ 2)⁻¹) := by
    intro s
    set K : ℕ := 2 * (Nat.ceil |s| + 1)
    refine (summable_nat_add_iff K).mp ?_
    have hp : Summable (fun n : ℕ ↦ (4 : ℝ) * ((n + K : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      have hs' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + K : ℕ) : ℝ) ^ (2 : ℕ)) :=
        (summable_nat_add_iff K).mpr hs
      refine (hs'.mul_left 4).congr fun n ↦ ?_
      rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv, one_mul]
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    have hK_ge : (2 : ℝ) * (|s| + 1) ≤ (K : ℝ) := by
      have hceil : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil _
      dsimp [K]
      push_cast
      linarith
    have hn_ge : (2 : ℝ) * (|s| + 1) ≤ ((n + K : ℕ) : ℝ) := by
      have hle : (K : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K n
      linarith
    have hs_le : s ≤ ((n + K : ℕ) : ℝ) / 2 := by
      have : |s| ≤ ((n + K : ℕ) : ℝ) / 2 := by linarith
      exact le_trans (le_abs_self s) this
    have hdiff : ((n + K : ℕ) : ℝ) / 2 ≤ ((n + K : ℕ) : ℝ) - s := by linarith
    have hsq : (((n + K : ℕ) : ℝ) / 2) ^ 2 ≤ 1 + (s - ((n + K : ℕ) : ℝ)) ^ 2 := by
      have heq : (s - ((n + K : ℕ) : ℝ)) ^ 2 = (((n + K : ℕ) : ℝ) - s) ^ 2 := by ring
      rw [heq]
      have hpos : 0 ≤ ((n + K : ℕ) : ℝ) / 2 := by positivity
      nlinarith
    have hpos_lhs : (0 : ℝ) < (((n + K : ℕ) : ℝ) / 2) ^ 2 := by positivity
    calc (1 + (s - ((n + K : ℕ) : ℝ)) ^ 2)⁻¹
        ≤ ((((n + K : ℕ) : ℝ) / 2) ^ 2)⁻¹ :=
          inv_anti₀ hpos_lhs hsq
      _ = 4 * ((n + K : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow, inv_div]
          ring
  refine ⟨htail u, ?_⟩
  refine (htail (-u)).congr fun n ↦ ?_
  simp only [Int.cast_neg, Int.cast_natCast]
  congr 2
  ring

private lemma summable_inv_one_add_nat_sq :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) := by
  have h := summable_inv_one_add_int_sub_sq 0
  rw [summable_int_iff_summable_nat_and_neg] at h
  exact h.1.congr fun n ↦ by simp

private lemma tsum_inv_one_add_int_sub_sq_le (u : ℝ) :
    ∑' k : ℤ, (1 + (u - (k : ℝ)) ^ 2)⁻¹ ≤
      1 + 2 * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
  set m : ℤ := ⌊u⌋
  set r : ℝ := u - (m : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le u)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hreindex :
      (∑' k : ℤ, (1 + (u - (k : ℝ)) ^ 2)⁻¹) =
        ∑' k : ℤ, (1 + (r - (k : ℝ)) ^ 2)⁻¹ := by
    refine ((Equiv.addRight m).tsum_eq fun k ↦ (1 + (u - (k : ℝ)) ^ 2)⁻¹).symm.trans ?_
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add]
    have : u - ((k : ℝ) + (m : ℝ)) = r - (k : ℝ) := by dsimp [r]; ring
    rw [this]
  rw [hreindex]
  have hs0 : Summable (fun k : ℤ ↦ (1 + (r - (k : ℝ)) ^ 2)⁻¹) :=
    summable_inv_one_add_int_sub_sq r
  have hfin : ∀ s : Finset ℤ,
      ∑ k ∈ s, (1 + (r - (k : ℝ)) ^ 2)⁻¹ ≤
        1 + 2 * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
    intro s
    classical
    let s₀ := s.filter (fun k : ℤ ↦ k = 0)
    let spos := s.filter (fun k : ℤ ↦ 0 < k)
    let sneg := s.filter (fun k : ℤ ↦ k < 0)
    have hsplit : s = s₀ ∪ (spos ∪ sneg) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, s₀, spos, sneg]
      have htri : k = 0 ∨ 0 < k ∨ k < 0 := by omega
      tauto
    have hd1 : Disjoint s₀ (spos ∪ sneg) := by
      rw [Finset.disjoint_left]
      intro k hk hkn
      simp only [Finset.mem_union, Finset.mem_filter, s₀, spos, sneg] at hk hkn
      omega
    have hd2 : Disjoint spos sneg := by
      rw [Finset.disjoint_left]
      intro k hk hkn
      simp only [Finset.mem_filter, spos, sneg] at hk hkn
      omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have h0_le : ∑ k ∈ s₀, (1 + (r - (k : ℝ)) ^ 2)⁻¹ ≤ 1 := by
      by_cases h0 : (0 : ℤ) ∈ s
      · have hs0_eq : s₀ = {0} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_singleton, s₀]
          exact ⟨And.right, fun hk ↦ ⟨hk ▸ h0, hk⟩⟩
        rw [hs0_eq, Finset.sum_singleton]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (r - ((0 : ℤ) : ℝ))])
      · have hs0_eq : s₀ = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.notMem_empty, s₀, iff_false]
          rintro ⟨hk, rfl⟩; exact h0 hk
        rw [hs0_eq, Finset.sum_empty]
        exact zero_le_one
    have hpos_le : ∑ k ∈ spos, (1 + (r - (k : ℝ)) ^ 2)⁻¹ ≤
        ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
      let f : ℤ → ℕ := fun k ↦ (k - 1).toNat
      have hinj : Set.InjOn f spos := by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, spos] at ha hb
        dsimp [f] at hab
        omega
      calc ∑ k ∈ spos, (1 + (r - (k : ℝ)) ^ 2)⁻¹
          ≤ ∑ k ∈ spos, (1 + ((f k : ℕ) : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_filter, spos] at hk
            have hk1 : 1 ≤ k := hk.2
            have hfn : ((f k : ℕ) : ℝ) = (k : ℝ) - 1 := by
              dsimp [f]
              have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            rw [hfn]
            have hle : (k : ℝ) - 1 ≤ (k : ℝ) - r := by linarith
            have hnn : 0 ≤ (k : ℝ) - 1 := by exact_mod_cast Int.sub_nonneg.mpr hk1
            have hsq : ((k : ℝ) - 1) ^ 2 ≤ (r - (k : ℝ)) ^ 2 := by
              have heq : (r - (k : ℝ)) ^ 2 = ((k : ℝ) - r) ^ 2 := by ring
              rw [heq]; nlinarith
            exact inv_anti₀ (by positivity) (by linarith)
        _ = ∑ n ∈ spos.image f, (1 + (n : ℝ) ^ 2)⁻¹ :=
            (Finset.sum_image (f := fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) hinj).symm
        _ ≤ ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ :=
            summable_inv_one_add_nat_sq.sum_le_tsum (spos.image f) (fun _ _ ↦ by positivity)
    have hneg_le : ∑ k ∈ sneg, (1 + (r - (k : ℝ)) ^ 2)⁻¹ ≤
        ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
      let g : ℤ → ℕ := fun k ↦ (-k).toNat
      have hinj : Set.InjOn g sneg := by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, sneg] at ha hb
        dsimp [g] at hab
        omega
      calc ∑ k ∈ sneg, (1 + (r - (k : ℝ)) ^ 2)⁻¹
          ≤ ∑ k ∈ sneg, (1 + ((g k : ℕ) : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_filter, sneg] at hk
            have hgn : ((g k : ℕ) : ℝ) = -(k : ℝ) := by
              dsimp [g]
              have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            rw [hgn]
            have hnn : 0 ≤ -(k : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hk.2.le
            have hle : -(k : ℝ) ≤ r - (k : ℝ) := by linarith
            have hsq : (-(k : ℝ)) ^ 2 ≤ (r - (k : ℝ)) ^ 2 := by nlinarith
            exact inv_anti₀ (by positivity) (by linarith)
        _ = ∑ n ∈ sneg.image g, (1 + (n : ℝ) ^ 2)⁻¹ :=
            (Finset.sum_image (f := fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) hinj).symm
        _ ≤ ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ :=
            summable_inv_one_add_nat_sq.sum_le_tsum (sneg.image g) (fun _ _ ↦ by positivity)
    linarith
  exact hs0.tsum_le_of_sum_le hfin

private lemma norm_telemetry_srrc_term_le {a : ℤ → ℂ} {M β T C : ℝ}
    (hM0 : 0 ≤ M) (hT : 0 < T) (ha : ∀ k : ℤ, ‖a k‖ ≤ M)
    (hC : ∀ t : ℝ, |srrcPulse β T t| ≤ C / (1 + (t / T) ^ 2)) (t : ℝ) (k : ℤ) :
    ‖a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ)‖ ≤
      M * C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have harg : (t - (k : ℝ) * T) / T = t / T - (k : ℝ) := by field_simp [hT.ne']
  have hp : |srrcPulse β T (t - (k : ℝ) * T)| ≤ C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← harg]
    exact hC (t - (k : ℝ) * T)
  calc ‖a k‖ * |srrcPulse β T (t - (k : ℝ) * T)|
      ≤ M * (C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹) :=
        mul_le_mul (ha k) hp (abs_nonneg _) hM0
    _ = M * C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ := by ring

/-- Unconditional summability of the infinite telemetry series `telemetrySignal` for any
bounded complex symbol sequence `a : ℤ → ℂ` and `srrcPulse β T` ($\beta > 0$, $T > 0$). -/
theorem summable_telemetrySignal_srrc {a : ℤ → ℂ} {M β T : ℝ}
    (hβ : 0 < β) (hT : 0 < T) (ha : ∀ k : ℤ, ‖a k‖ ≤ M) (t : ℝ) :
    Summable (fun k : ℤ ↦ a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_abs_srrcPulse hβ hT
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (a 0)) (ha 0)
  have hdom : Summable (fun k : ℤ ↦ M * C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹) :=
    (summable_inv_one_add_int_sub_sq (t / T)).mul_left (M * C)
  exact Summable.of_norm_bounded hdom (norm_telemetry_srrc_term_le hM0 hT ha hC t)

/-- Uniform pointwise norm bound for an infinite SRRC-filtered telemetry waveform
`telemetrySignal a (srrcPulse β T) T t` when the symbols are uniformly bounded. -/
theorem exists_norm_telemetrySignal_srrc_le {a : ℤ → ℂ} {M β T : ℝ}
    (hβ : 0 < β) (hT : 0 < T) (ha : ∀ k : ℤ, ‖a k‖ ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖telemetrySignal a (srrcPulse β T) T t‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_abs_srrcPulse hβ hT
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (a 0)) (ha 0)
  set S : ℝ := 1 + 2 * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹
  have hS : 0 ≤ S := by positivity
  refine ⟨M * C * S, by positivity, fun t ↦ ?_⟩
  rw [telemetrySignal_def]
  have hs := summable_telemetrySignal_srrc hβ hT ha t
  have hdom : Summable (fun k : ℤ ↦ M * C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹) :=
    (summable_inv_one_add_int_sub_sq (t / T)).mul_left (M * C)
  calc ‖∑' k : ℤ, a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ)‖
      ≤ ∑' k : ℤ, ‖a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℤ, M * C * (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ :=
        hs.norm.tsum_le_tsum (norm_telemetry_srrc_term_le hM0 hT ha hC t) hdom
    _ = M * C * ∑' k : ℤ, (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ M * C * S := mul_le_mul_of_nonneg_left (tsum_inv_one_add_int_sub_sq_le (t / T))
        (by positivity)

/-- Global continuity of the infinite SRRC-filtered telemetry waveform
`telemetrySignal a (srrcPulse β T) T` for $\beta > 0$, $T > 0$, and uniformly bounded symbols. -/
theorem continuous_telemetrySignal_srrc {a : ℤ → ℂ} {M β T : ℝ}
    (hβ : 0 < β) (hT : 0 < T) (ha : ∀ k : ℤ, ‖a k‖ ≤ M) :
    Continuous (telemetrySignal a (srrcPulse β T) T) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_abs_srrcPulse hβ hT
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (a 0)) (ha 0)
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  have hR : 0 < R := by positivity
  set K₀ : ℕ := Nat.ceil (R / T) + 1
  let maj : ℤ → ℝ := fun k ↦
    if k.natAbs ≤ K₀ then M * C else M * C * (1 + ((k.natAbs : ℝ) - R / T) ^ 2)⁻¹
  have hmaj_nat : Summable (fun n : ℕ ↦
      if n ≤ K₀ then M * C else M * C * (1 + ((n : ℝ) - R / T) ^ 2)⁻¹) := by
    refine (summable_nat_add_iff (K₀ + 1)).mp ?_
    have hs0 : Summable (fun n : ℕ ↦ (1 + (R / T - (n : ℝ)) ^ 2)⁻¹) :=
      (summable_int_iff_summable_nat_and_neg.mp (summable_inv_one_add_int_sub_sq (R / T))).1
    have hs1 : Summable (fun n : ℕ ↦ M * C * (1 + ((n : ℝ) - R / T) ^ 2)⁻¹) :=
      (hs0.congr fun n ↦ by ring_nf).mul_left (M * C)
    refine ((summable_nat_add_iff (K₀ + 1)).mpr hs1).congr fun n ↦ ?_
    have hnot : ¬ (n + (K₀ + 1) ≤ K₀) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hmaj_sum : Summable maj := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hmaj_nat.congr fun n ↦ by simp [maj], hmaj_nat.congr fun n ↦ ?_⟩
    simp [maj]
  have hcont_on : ContinuousOn
      (fun t : ℝ ↦ ∑' k : ℤ, a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ))
      (Set.Icc (-R) R) := by
    refine continuousOn_tsum (fun k ↦ ?_) hmaj_sum (fun k t ht ↦ ?_)
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_srrcPulse hβ hT).comp (continuous_id.sub continuous_const)))).continuousOn
    · refine (norm_telemetry_srrc_term_le hM0 hT ha hC t k).trans ?_
      dsimp [maj]
      split_ifs with hk
      · have hden : (1 : ℝ) ≤ 1 + (t / T - (k : ℝ)) ^ 2 := by
          linarith [sq_nonneg (t / T - (k : ℝ))]
        have hinv : (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
        simpa using mul_le_mul_of_nonneg_left hinv (mul_nonneg hM0 hC0)
      · have hK_gt : K₀ < k.natAbs := Nat.lt_of_not_le hk
        have hceil : R / T ≤ (Nat.ceil (R / T) : ℝ) := Nat.le_ceil _
        have hKR : R / T ≤ (k.natAbs : ℝ) := by
          have : (Nat.ceil (R / T) : ℝ) ≤ (k.natAbs : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (R / T) ≤ k.natAbs)
          linarith
        have htR : |t / T| ≤ R / T := by
          rw [abs_div, abs_of_pos hT]
          exact div_le_div_of_nonneg_right (abs_le.mpr ht) hT.le
        have hdiff_nn : 0 ≤ (k.natAbs : ℝ) - R / T := sub_nonneg.mpr hKR
        have hnatabs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hle_abs : (k.natAbs : ℝ) - R / T ≤ |t / T - (k : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub (k : ℝ) (t / T)
          rw [abs_sub_comm (k : ℝ) (t / T), hnatabs] at htri
          linarith
        have hsq : ((k.natAbs : ℝ) - R / T) ^ 2 ≤ (t / T - (k : ℝ)) ^ 2 := by
          rw [← sq_abs (t / T - (k : ℝ))]
          nlinarith [abs_nonneg (t / T - (k : ℝ))]
        have hden_le : 1 + ((k.natAbs : ℝ) - R / T) ^ 2 ≤ 1 + (t / T - (k : ℝ)) ^ 2 := by
          linarith
        have hinv_le : (1 + (t / T - (k : ℝ)) ^ 2)⁻¹ ≤ (1 + ((k.natAbs : ℝ) - R / T) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hden_le
        exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hM0 hC0)
  have hmem : Set.Icc (-R) R ∈ 𝓝 t₀ := by
    refine mem_nhds_iff.mpr ⟨Set.Ioo (-R) R, Set.Ioo_subset_Icc_self, isOpen_Ioo, ?_⟩
    dsimp [R]
    constructor <;> linarith [neg_le_abs t₀, le_abs_self t₀]
  have hcat := hcont_on.continuousAt hmem
  have hfun : telemetrySignal a (srrcPulse β T) T =
      fun t ↦ ∑' k : ℤ, a k * (srrcPulse β T (t - (k : ℝ) * T) : ℂ) :=
    funext (telemetrySignal_def a (srrcPulse β T) T)
  simpa only [hfun] using hcat

/-! ### Ranging phase, transmitted signal, and AWGN received signal -/

/-- The ranging phase waveform
$\Phi_{\mathrm{RG}}(t) = m_{\mathrm{RG}} \sum_{k \in \mathbb{Z}} c_k h(t - k T_c)$
with ranging modulation index `m_RG`, chip sequence `c : ℤ → ℝ`, chip shaping
pulse `h : ℝ → ℝ`, and chip period `T_c`. -/
noncomputable def rangingPhase (m_RG : ℝ) (c : ℤ → ℝ) (h : ℝ → ℝ) (T_c t : ℝ) : ℝ :=
  m_RG * ∑' k : ℤ, c k * h (t - (k : ℝ) * T_c)

/-- Definitional expansion of `rangingPhase`. -/
theorem rangingPhase_def (m_RG : ℝ) (c : ℤ → ℝ) (h : ℝ → ℝ) (T_c t : ℝ) :
    rangingPhase m_RG c h T_c t = m_RG * ∑' k : ℤ, c k * h (t - (k : ℝ) * T_c) := by
  rw [rangingPhase]

@[simp, grind =]
theorem rangingPhase_zero_modIndex (c : ℤ → ℝ) (h : ℝ → ℝ) (T_c t : ℝ) :
    rangingPhase 0 c h T_c t = 0 := by
  simp [rangingPhase]

/-- Unique chip support lemma: for `T_c > 0`, `sinChipPulse T_c (t - k * T_c)` is
nonzero only at `k = ⌊t / T_c⌋`. -/
theorem eq_floor_of_sinChipPulse_ne_zero {T_c t : ℝ} (hT : 0 < T_c) {k : ℤ}
    (hk : sinChipPulse T_c (t - (k : ℝ) * T_c) ≠ 0) :
    k = ⌊t / T_c⌋ := by
  rw [sinChipPulse_eq_if_mem_Ioo] at hk
  have hmem : t - (k : ℝ) * T_c ∈ Set.Ioo 0 T_c := by
    by_contra hnot
    exact hk (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot))
  have hlt1 : (k : ℝ) < t / T_c := by
    rw [lt_div_iff₀ hT]
    linarith [hmem.1]
  have hlt2 : t / T_c < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hT]
    linarith [hmem.2]
  exact (Int.floor_eq_iff.mpr ⟨hlt1.le, hlt2⟩).symm

/-- Exact single-chip reduction of `rangingPhase` for the sinusoidal chip pulse:
$\Phi_{\mathrm{RG}}(t) = m_{\mathrm{RG}} c_{\lfloor t/T_c \rfloor}
h(t - \lfloor t/T_c \rfloor T_c)$. -/
theorem rangingPhase_sinChipPulse_eq {m_RG : ℝ} {c : ℤ → ℝ} {T_c : ℝ}
    (hT : 0 < T_c) (t : ℝ) :
    rangingPhase m_RG c (sinChipPulse T_c) T_c t =
      m_RG * (c ⌊t / T_c⌋ * sinChipPulse T_c (t - (⌊t / T_c⌋ : ℝ) * T_c)) := by
  rw [rangingPhase_def]
  congr 1
  rw [tsum_eq_single ⌊t / T_c⌋]
  intro k hk
  by_cases hs : sinChipPulse T_c (t - (k : ℝ) * T_c) = 0
  · simp [hs]
  · exact absurd (eq_floor_of_sinChipPulse_ne_zero hT hs) hk

/-- Pointwise bound $|\Phi_{\mathrm{RG}}(t)| \le m_{\mathrm{RG}}$ for binary/unit-bounded
chips $|c_k| \le 1$, sinusoidal chip shaping, $m_{\mathrm{RG}} \ge 0$, and $T_c > 0$. -/
theorem abs_rangingPhase_sinChipPulse_le {m_RG T_c : ℝ} {c : ℤ → ℝ}
    (hm : 0 ≤ m_RG) (hT : 0 < T_c) (hc : ∀ k, |c k| ≤ 1) (t : ℝ) :
    |rangingPhase m_RG c (sinChipPulse T_c) T_c t| ≤ m_RG := by
  rw [rangingPhase_sinChipPulse_eq hT, abs_mul, abs_mul, abs_of_nonneg hm]
  calc m_RG * (|c ⌊t / T_c⌋| * |sinChipPulse T_c (t - (⌊t / T_c⌋ : ℝ) * T_c)|)
      ≤ m_RG * (1 * 1) := by
        gcongr
        · exact hc _
        · exact abs_sinChipPulse_le_one _ _
    _ = m_RG := by ring

/-- Global continuity of `rangingPhase` with `sinChipPulse T_c` for any chip
sequence `c : ℤ → ℝ` and $T_c > 0$. -/
theorem continuous_rangingPhase_sinChipPulse (m_RG : ℝ) (c : ℤ → ℝ)
    {T_c : ℝ} (hT : 0 < T_c) :
    Continuous (rangingPhase m_RG c (sinChipPulse T_c) T_c) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  set K : ℕ := Nat.ceil (R / T_c) + 1
  let s : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hev : (fun t ↦ m_RG * ∑ k ∈ s, c k * sinChipPulse T_c (t - (k : ℝ) * T_c)) =ᶠ[𝓝 t₀]
      rangingPhase m_RG c (sinChipPulse T_c) T_c := by
    have hmem : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with t ht
    have htabs : |t| < R := by
      dsimp [R]
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_abs_self t₀, neg_le_abs t₀]
    rw [rangingPhase_def]
    congr 1
    symm
    apply tsum_eq_sum
    intro k hk
    by_cases hs : sinChipPulse T_c (t - (k : ℝ) * T_c) = 0
    · simp [hs]
    · exfalso
      have hkeq := eq_floor_of_sinChipPulse_ne_zero hT hs
      have hk_range : |(k : ℝ)| ≤ R / T_c + 1 := by
        have h1 : (k : ℝ) ≤ t / T_c := hkeq ▸ Int.floor_le (t / T_c)
        have h2 : t / T_c - 1 < (k : ℝ) := by
          have := hkeq ▸ Int.lt_floor_add_one (t / T_c)
          linarith
        have hdiv : |t / T_c| < R / T_c := by
          rw [abs_div, abs_of_pos hT]
          exact div_lt_div_of_pos_right htabs hT
        rw [abs_lt] at hdiv
        rw [abs_le]
        constructor <;> linarith
      have hk_int : -(K : ℤ) ≤ k ∧ k ≤ (K : ℤ) := by
        have hceil : R / T_c ≤ (Nat.ceil (R / T_c) : ℝ) := Nat.le_ceil _
        have hK_real : R / T_c + 1 ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
        have hle_abs : |(k : ℝ)| ≤ (K : ℝ) := le_trans hk_range hK_real
        rw [abs_le] at hle_abs
        exact ⟨by exact_mod_cast hle_abs.1, by exact_mod_cast hle_abs.2⟩
      exact hk (Finset.mem_Icc.mpr hk_int)
  have hc : Continuous (fun t ↦ m_RG * ∑ k ∈ s, c k * sinChipPulse T_c (t - (k : ℝ) * T_c)) :=
    continuous_const.mul (continuous_finsetSum s fun k _ ↦
      continuous_const.mul ((continuous_sinChipPulse hT).comp (continuous_id.sub continuous_const)))
  exact hc.continuousAt.congr hev

/-- The phase-modulated ranging waveform $r_{\mathrm{RG}}(t) = e^{j \Phi_{\mathrm{RG}}(t)}$. -/
noncomputable def rangingSignal (Φ_RG : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Φ_RG t : ℂ))

/-- Definitional expansion of `rangingSignal`. -/
theorem rangingSignal_def (Φ_RG : ℝ → ℝ) (t : ℝ) :
    rangingSignal Φ_RG t = Complex.exp (Complex.I * (Φ_RG t : ℂ)) := by
  rw [rangingSignal]

/-- The phase-modulated ranging waveform has unit modulus at every instant $t$. -/
@[simp, grind =]
theorem norm_rangingSignal (Φ_RG : ℝ → ℝ) (t : ℝ) :
    ‖rangingSignal Φ_RG t‖ = 1 := by
  rw [rangingSignal_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (Φ_RG t)

/-- The squared modulus of the phase-modulated ranging waveform is identically $1$. -/
theorem norm_sq_rangingSignal (Φ_RG : ℝ → ℝ) (t : ℝ) :
    ‖rangingSignal Φ_RG t‖ ^ 2 = 1 := by
  simp

/-- Multiplying the ranging signal by its complex conjugate yields residual phase
difference $e^{j(\Phi_{\mathrm{RG}}(t_1) - \Phi_{\mathrm{RG}}(t_2))}$. -/
theorem rangingSignal_mul_star (Φ_RG : ℝ → ℝ) (t₁ t₂ : ℝ) :
    rangingSignal Φ_RG t₁ * star (rangingSignal Φ_RG t₂) =
      Complex.exp (Complex.I * ((Φ_RG t₁ - Φ_RG t₂ : ℝ) : ℂ)) := by
  rw [rangingSignal_def, rangingSignal_def, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The ranging signal multiplied by its complex conjugate at the same time
instant equals $1$. -/
@[grind =]
theorem rangingSignal_mul_star_self (Φ_RG : ℝ → ℝ) (t : ℝ) :
    rangingSignal Φ_RG t * star (rangingSignal Φ_RG t) = 1 := by
  rw [rangingSignal_mul_star, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- The complex conjugate of the ranging signal multiplied by the ranging signal
at the same time instant equals $1$. -/
@[grind =]
theorem star_rangingSignal_mul_self (Φ_RG : ℝ → ℝ) (t : ℝ) :
    star (rangingSignal Φ_RG t) * rangingSignal Φ_RG t = 1 := by
  rw [mul_comm, rangingSignal_mul_star_self]

/-- The CCSDS recommendation 2.4.22A non-commensurability condition between the
ranging chip period $T_c$ and telemetry symbol period $T$: $T_c \neq n T$ for all
positive integers $n \in \mathbb{Z}^+$. -/
def IsNonCommensurablePeriod (T_c T : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → T_c ≠ (n : ℝ) * T

/-- Definitional expansion of `IsNonCommensurablePeriod`. -/
theorem isNonCommensurablePeriod_def (T_c T : ℝ) :
    IsNonCommensurablePeriod T_c T = (∀ n : ℕ, 0 < n → T_c ≠ (n : ℝ) * T) := by
  rw [IsNonCommensurablePeriod]

@[simp, grind =]
theorem isNonCommensurablePeriod_iff (T_c T : ℝ) :
    IsNonCommensurablePeriod T_c T ↔ ∀ n : ℕ, 0 < n → T_c ≠ (n : ℝ) * T :=
  Iff.rfl

/-- The transmitted baseband waveform $x_{\mathrm{TM}}(t) r_{\mathrm{RG}}(t)$
obtained by phase-modulating the telemetry signal with the PN ranging signal. -/
noncomputable def transmittedSignal (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (t : ℝ) : ℂ :=
  x_TM t * rangingSignal Φ_RG t

/-- Definitional expansion of `transmittedSignal`. -/
theorem transmittedSignal_def (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    transmittedSignal x_TM Φ_RG t = x_TM t * rangingSignal Φ_RG t := by
  rw [transmittedSignal]

/-- Phase modulation by the PN ranging signal preserves the pointwise envelope
norm of the telemetry waveform. -/
@[simp, grind =]
theorem norm_transmittedSignal (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    ‖transmittedSignal x_TM Φ_RG t‖ = ‖x_TM t‖ := by
  rw [transmittedSignal_def, norm_mul, norm_rangingSignal, mul_one]

/-- The received baseband signal
$y(t) = x_{\mathrm{TM}}(t) r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) + w(t)$
over an Additive White Gaussian Noise (AWGN) channel with ranging delay
$\tau_{\mathrm{RG}}$ and additive noise waveform $w$. -/
noncomputable def receivedSignal (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  x_TM t * rangingSignal Φ_RG (t - τ_RG) + w t

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (w : ℝ → ℂ) (t : ℝ) :
    receivedSignal x_TM Φ_RG τ_RG w t =
      x_TM t * rangingSignal Φ_RG (t - τ_RG) + w t := by
  rw [receivedSignal]

/-! ### Parallel closed-loop receiver cancellation and complex Gaussian invariance -/

/-- Receiver ranging cancellation output
$y(t) r_{\mathrm{RG}}^*(t - \hat{\tau}_{\mathrm{RG}})$ obtained by multiplying
the received signal by the complex conjugate of a locally generated ranging
replica at estimated delay $\hat{\tau}_{\mathrm{RG}}$. -/
noncomputable def rangingCancellation (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG τ_hat : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  receivedSignal x_TM Φ_RG τ_RG w t * star (rangingSignal Φ_RG (t - τ_hat))

/-- Definitional expansion of `rangingCancellation`. -/
theorem rangingCancellation_def (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG τ_hat : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    rangingCancellation x_TM Φ_RG τ_RG τ_hat w t =
      receivedSignal x_TM Φ_RG τ_RG w t * star (rangingSignal Φ_RG (t - τ_hat)) := by
  rw [rangingCancellation]

/-- General phase-error decomposition of the ranging cancellation output for an
arbitrary delay estimate $\hat{\tau}_{\mathrm{RG}}$. -/
theorem rangingCancellation_eq_exp_sub (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG τ_hat : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    rangingCancellation x_TM Φ_RG τ_RG τ_hat w t =
      x_TM t * Complex.exp (Complex.I * ((Φ_RG (t - τ_RG) - Φ_RG (t - τ_hat) : ℝ) : ℂ)) +
        w t * star (rangingSignal Φ_RG (t - τ_hat)) := by
  rw [rangingCancellation_def, receivedSignal_def, add_mul, mul_assoc,
    rangingSignal_mul_star]

/-- When the estimated ranging delay matches the true delay
($\hat{\tau}_{\mathrm{RG}} = \tau_{\mathrm{RG}}$), multiplying the received
signal by $r_{\mathrm{RG}}^*(t - \tau_{\mathrm{RG}})$ perfectly cancels the
ranging modulation and recovers the telemetry waveform plus phase-rotated noise:
$y(t) r_{\mathrm{RG}}^*(t - \tau_{\mathrm{RG}}) =
x_{\mathrm{TM}}(t) + w(t) r_{\mathrm{RG}}^*(t - \tau_{\mathrm{RG}})$. -/
theorem rangingCancellation_eq_telemetry_add_noise (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    receivedSignal x_TM Φ_RG τ_RG w t * star (rangingSignal Φ_RG (t - τ_RG)) =
      x_TM t + w t * star (rangingSignal Φ_RG (t - τ_RG)) := by
  rw [receivedSignal_def, add_mul, mul_assoc, rangingSignal_mul_star_self, mul_one]

@[simp, grind =]
theorem rangingCancellation_self (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    rangingCancellation x_TM Φ_RG τ_RG τ_RG w t =
      x_TM t + w t * star (rangingSignal Φ_RG (t - τ_RG)) :=
  rangingCancellation_eq_telemetry_add_noise x_TM Φ_RG τ_RG w t

/-- Multiplying a complex noise sample by the conjugate ranging phasor preserves
its Euclidean norm. -/
@[grind =]
theorem norm_mul_star_rangingSignal (z : ℂ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    ‖z * star (rangingSignal Φ_RG t)‖ = ‖z‖ := by
  rw [norm_mul, norm_star, norm_rangingSignal, mul_one]

/-- Multiplying a random noise variable $W(\omega)$ by the conjugate ranging
phasor $r_{\mathrm{RG}}^*(t)$ preserves its second moment
$\int \|W(\omega) r_{\mathrm{RG}}^*(t)\|^2 \, \mathrm{d}\mu(\omega) =
\int \|W(\omega)\|^2 \, \mathrm{d}\mu(\omega)$. -/
theorem integral_norm_sq_mul_star_rangingSignal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Ω → ℂ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    (∫ ω, ‖W ω * star (rangingSignal Φ_RG t)‖ ^ 2 ∂μ) = ∫ ω, ‖W ω‖ ^ 2 ∂μ := by
  simp only [norm_mul_star_rangingSignal]

/-- Proper complex Gaussian phasor invariance (Section 3, line 118): for any finite
collection of sampling instants `t : ι → ℝ`, if the AWGN vector
`(w ω (t i))` has centered white proper complex Gaussian law
`properComplexGaussianMeasure 0 (N_0 • 1)` with $N_0 \ge 0$, then multiplying
pointwise by the conjugate ranging phasor `star (rangingSignal Φ_RG (t i - τ_hat))`
preserves the exact centered white proper complex Gaussian law. -/
theorem hasLaw_mul_star_rangingSignal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {w : Ω → ℝ → ℂ} {Φ_RG : ℝ → ℝ} {τ_hat N_0 : ℝ} (hN : 0 ≤ N_0) (t : ι → ℝ)
    (hw : HasLaw (fun ω i ↦ w ω (t i))
      (properComplexGaussianMeasure 0 ((N_0 : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    HasLaw (fun ω i ↦ w ω (t i) * star (rangingSignal Φ_RG (t i - τ_hat)))
      (properComplexGaussianMeasure 0 ((N_0 : ℂ) • (1 : Matrix ι ι ℂ))) P := by
  let u : ι → ℂ := fun i ↦ star (rangingSignal Φ_RG (t i - τ_hat))
  let L : Matrix ι ι ℂ := Matrix.diagonal u
  have hC : ((N_0 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    rw [Complex.coe_smul]
    exact (Matrix.PosSemidef.one (R := ℂ)).smul hN
  have haff := hw.affine_properComplexGaussianMeasure hC L 0
  have hcov : L * ((N_0 : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ =
      (N_0 : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hu_sq : ∀ i, u i * (starRingEnd ℂ) (u i) = 1 := fun i ↦ by
      change star (rangingSignal Φ_RG (t i - τ_hat)) *
        star (star (rangingSignal Φ_RG (t i - τ_hat))) = 1
      rw [star_star, star_rangingSignal_mul_self]
    ext i j
    simp only [L, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [hu_sq i]
    · simp [hij]
  have hfun : (fun ω ↦ L *ᵥ (fun i ↦ w ω (t i)) + 0) =
      fun ω i ↦ w ω (t i) * star (rangingSignal Φ_RG (t i - τ_hat)) := by
    ext ω i
    simp [L, u, Matrix.mulVec_diagonal, mul_comm]
  rw [hfun, hcov, Matrix.mulVec_zero, add_zero] at haff
  exact haff

/-- The effective noise process $\mathcal{W}(t) = x_{\mathrm{TM}}^*(t) w(t)$
after telemetry cancellation. -/
def telemetryCancelledNoise (x_TM w : ℝ → ℂ) (t : ℝ) : ℂ :=
  star (x_TM t) * w t

/-- Definitional expansion of `telemetryCancelledNoise`. -/
theorem telemetryCancelledNoise_def (x_TM w : ℝ → ℂ) (t : ℝ) :
    telemetryCancelledNoise x_TM w t = star (x_TM t) * w t := by
  rw [telemetryCancelledNoise]

@[simp, grind =]
theorem norm_telemetryCancelledNoise (x_TM w : ℝ → ℂ) (t : ℝ) :
    ‖telemetryCancelledNoise x_TM w t‖ = ‖x_TM t‖ * ‖w t‖ := by
  rw [telemetryCancelledNoise_def, norm_mul, norm_star]

/-- Receiver telemetry cancellation output $y(t) x_{\mathrm{TM}}^*(t)$ obtained
by multiplying the received signal by the complex conjugate of the re-modulated
telemetry waveform. -/
noncomputable def telemetryCancellation (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  receivedSignal x_TM Φ_RG τ_RG w t * star (x_TM t)

/-- Definitional expansion of `telemetryCancellation`. -/
theorem telemetryCancellation_def (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (w : ℝ → ℂ) (t : ℝ) :
    telemetryCancellation x_TM Φ_RG τ_RG w t =
      receivedSignal x_TM Φ_RG τ_RG w t * star (x_TM t) := by
  rw [telemetryCancellation]

/-- Multiplying the received signal by $x_{\mathrm{TM}}^*(t)$ decomposes into
the ranging waveform scaled by the instantaneous telemetry power
$|x_{\mathrm{TM}}(t)|^2$ plus the effective noise
$\mathcal{W}(t) = x_{\mathrm{TM}}^*(t) w(t)$:
$y(t) x_{\mathrm{TM}}^*(t) =
r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) |x_{\mathrm{TM}}(t)|^2 + \mathcal{W}(t)$. -/
theorem telemetryCancellation_eq (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (w : ℝ → ℂ) (t : ℝ) :
    receivedSignal x_TM Φ_RG τ_RG w t * star (x_TM t) =
      rangingSignal Φ_RG (t - τ_RG) * ((‖x_TM t‖ ^ 2 : ℝ) : ℂ) +
        telemetryCancelledNoise x_TM w t := by
  rw [receivedSignal_def, telemetryCancelledNoise_def, add_mul]
  congr 1
  · calc
      x_TM t * rangingSignal Φ_RG (t - τ_RG) * star (x_TM t)
        = rangingSignal Φ_RG (t - τ_RG) * (x_TM t * star (x_TM t)) := by ring
      _ = rangingSignal Φ_RG (t - τ_RG) * ((‖x_TM t‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · ring

@[simp, grind =]
theorem telemetryCancellation_eq_rangingSignal_mul_norm_sq_add (x_TM : ℝ → ℂ)
    (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    telemetryCancellation x_TM Φ_RG τ_RG w t =
      rangingSignal Φ_RG (t - τ_RG) * ((‖x_TM t‖ ^ 2 : ℝ) : ℂ) +
        telemetryCancelledNoise x_TM w t :=
  telemetryCancellation_eq x_TM Φ_RG τ_RG w t

/-- When the telemetry variable $X$ and additive noise variable $W$ are independent
(`IndepFun X W μ`), unitary telemetry power
$\int \|X(\omega)\|^2 \, \mathrm{d}\mu(\omega) = 1$, and noise second moment
$\int \|W(\omega)\|^2 \, \mathrm{d}\mu(\omega) = N_0$, the effective cancelled-telemetry
noise $X^*(\omega) W(\omega)$ has second moment $N_0$. -/
theorem integral_norm_sq_star_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X W : Ω → ℂ) (N_0 : ℝ)
    (h_indep : IndepFun X W μ)
    (hXm : AEStronglyMeasurable X μ)
    (hWm : AEStronglyMeasurable W μ)
    (hX : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1)
    (hW : (∫ ω, ‖W ω‖ ^ 2 ∂μ) = N_0) :
    (∫ ω, ‖star (X ω) * W ω‖ ^ 2 ∂μ) = N_0 := by
  have hnorm : (fun ω ↦ ‖star (X ω) * W ω‖ ^ 2) = fun ω ↦ ‖X ω‖ ^ 2 * ‖W ω‖ ^ 2 := by
    ext ω
    rw [norm_mul, norm_star, mul_pow]
  have hsq_indep : IndepFun (fun ω ↦ ‖X ω‖ ^ 2) (fun ω ↦ ‖W ω‖ ^ 2) μ :=
    h_indep.comp (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop) (by fun_prop)
  have hXsq : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ 2) μ := hXm.norm.pow 2
  have hWsq : AEStronglyMeasurable (fun ω ↦ ‖W ω‖ ^ 2) μ := hWm.norm.pow 2
  have h_uncorr : (∫ ω, ‖X ω‖ ^ 2 * ‖W ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) * (∫ ω, ‖W ω‖ ^ 2 ∂μ) :=
    hsq_indep.integral_fun_mul_eq_mul_integral hXsq hWsq
  rw [hnorm, h_uncorr, hX, hW, one_mul]

/-- White-noise covariance preservation of $\mathcal{W}(t) = x_{\mathrm{TM}}^*(t) w(t)$
(Section 3, Equation (5) and Footnote 1): when telemetry $x_{\mathrm{TM}}$ and proper
complex white Gaussian noise $w$ are independent (`μ_s.prod μ_n`) with
unitary telemetry power $\mathbb{E}[\|x_{\mathrm{TM}}(t)\|^2] = 1$, the effective
cancelled-telemetry noise satisfies
$\mathbb{E}[\mathcal{W}(t_i) \mathcal{W}^*(t_j)] = N_0 \delta_{ij}$. -/
theorem integral_telemetryCancelledNoise_mul_star_eq
    {Ω_s Ω_n ι : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω_n]
    [Fintype ι] [DecidableEq ι]
    (μ_s : Measure Ω_s) (μ_n : Measure Ω_n)
    [SFinite μ_s] [SFinite μ_n]
    (x_TM : Ω_s → ℝ → ℂ) (w : Ω_n → ℝ → ℂ)
    {N_0 : ℝ} (hN : 0 ≤ N_0) (t : ι → ℝ)
    (hx_unit : ∀ i : ι, (∫ ω, ‖x_TM ω (t i)‖ ^ 2 ∂μ_s) = 1)
    (hw : HasLaw (fun ω i ↦ w ω (t i))
      (properComplexGaussianMeasure 0 ((N_0 : ℂ) • (1 : Matrix ι ι ℂ))) μ_n)
    (i j : ι) :
    (∫ p : Ω_s × Ω_n,
      telemetryCancelledNoise (x_TM p.1) (w p.2) (t i) *
        star (telemetryCancelledNoise (x_TM p.1) (w p.2) (t j)) ∂(μ_s.prod μ_n)) =
      if i = j then (N_0 : ℂ) else 0 := by
  have hfac : (fun p : Ω_s × Ω_n ↦
      telemetryCancelledNoise (x_TM p.1) (w p.2) (t i) *
        star (telemetryCancelledNoise (x_TM p.1) (w p.2) (t j))) =
      fun p ↦ (star (x_TM p.1 (t i)) * x_TM p.1 (t j)) *
        (w p.2 (t i) * star (w p.2 (t j))) := by
    ext p
    simp only [telemetryCancelledNoise_def, star_mul, star_star]
    ring
  have hw_cov :
      (∫ ω, w ω (t i) * star (w ω (t j)) ∂μ_n) = if i = j then (N_0 : ℂ) else 0 := by
    have hC : ((N_0 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      rw [Complex.coe_smul]
      exact (Matrix.PosSemidef.one (R := ℂ)).smul hN
    have hint : Integrable
        (fun z : ι → ℂ ↦ (z i - 0) * star (z j - 0))
        (properComplexGaussianMeasure 0 ((N_0 : ℂ) • (1 : Matrix ι ι ℂ))) :=
      integrable_mul_conj_sub_properComplexGaussianMeasure 0 _ i j
    have heq_law := hw.integral_comp hint.aestronglyMeasurable
    have hcov := integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j
    simp only [Function.comp_apply, Pi.zero_apply, sub_zero] at heq_law hcov
    rw [heq_law, hcov]
    by_cases hij : i = j <;> simp [hij]
  rw [hfac,
    integral_prod_mul (fun ω ↦ star (x_TM ω (t i)) * x_TM ω (t j))
      (fun ω ↦ w ω (t i) * star (w ω (t j))),
    hw_cov]
  by_cases hij : i = j
  · subst hij
    have hnorm : (fun ω ↦ star (x_TM ω (t i)) * x_TM ω (t i)) =
        fun ω ↦ ((‖x_TM ω (t i)‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hif : (if i = i then (N_0 : ℂ) else 0) = (N_0 : ℂ) :=
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    rw [hif, hnorm, integral_complex_ofReal, hx_unit i, Complex.ofReal_one, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]

/-- Under unitary average telemetry power $\mathbb{E}[\|X\|^2] = 1$, the expected
signal term $\mathbb{E}[r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) \|X\|^2]$ after
telemetry cancellation equals the true ranging phasor
$r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}})$. -/
theorem integral_rangingSignal_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) (Φ_RG : ℝ → ℝ) (τ_RG t : ℝ)
    (hX : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1) :
    (∫ ω, rangingSignal Φ_RG (t - τ_RG) * ((‖X ω‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      rangingSignal Φ_RG (t - τ_RG) := by
  rw [integral_const_mul, integral_complex_ofReal, hX, Complex.ofReal_one, mul_one]

end Papers.arxiv_2104_14397
