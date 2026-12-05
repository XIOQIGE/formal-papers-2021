module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.AnisotropicEmbedding
public import Papers.arxiv_2106_07188.SequenceDuality

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2106_07188.DiscreteSums
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Nikol'skii–Besov Classes, Upper Embedding `(68)`, and Dual Shell-Packet Lower Bound

This module defines the Nikol'skii–Besov class `S^{r̄}_{p̄, ᾱ, τ̄, θ̄} B` in the anisotropic
Lorentz–Zygmund space and its class best hyperbolic-cross trigonometric approximation
`E_n^{(γ̄')}(S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B)_{q̄, β̄, τ̄₂}`, proves the `L¹` dyadic Fourier
decomposition and upper embedding `(68)`, and establishes the dual shell-packet lower bound on
`UnitAddTorus (Fin m)` under standard Lean axioms. All dyadic discretization and anisotropic
Hardy–Littlewood–Paley–Nikol'skii embedding theorems from `AnisotropicEmbedding` are re-exported.

## Main declarations

* Nikol'skii–Besov class and class best approximation: `eNikolskiiBesovSeqNorm`,
  `eNikolskiiBesovSeqNorm_def`, `eNikolskiiBesovSeqNorm_zero`, `eNikolskiiBesovSeqNorm_const_smul`,
  `MemNikolskiiBesovClass`, `memNikolskiiBesovClass_iff`, `memNikolskiiBesovClass_iff_real`,
  `memNikolskiiBesovClass_zero`, `nikolskiiBesovClass`, `mem_nikolskiiBesovClass`,
  `eClassBestTrigApprox`, `eClassBestTrigApprox_def`, `classBestTrigApprox`,
  `classBestTrigApprox_def`, `eBestTrigApprox_le_eClassBestTrigApprox`,
  `exists_pos_smul_shellPacket_mem_nikolskiiBesovClass`.
* `L¹` dyadic Fourier decomposition and upper embedding `(68)`:
  `ae_enorm_sub_stepHypCrossSum_le_tsum`, `eClassBestTrigApprox_le_dualGap_mixedSeqNorm`.
* Dual shell-packet lower bound: `exists_shellPacket_lower_bound`.

## Source correspondence

Corresponds to the Nikol'skii–Besov class and class best-approximation definitions in the
Introduction (lines 192–210), the upper embedding `(68)` (lines 1151–1170), and the dyadic
shell-packet lower-bound mechanism (lines 1192–1288) of G. Akishev, `arXiv:2106.07188v2`
(`main.tex`).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2106_07188

/-! ### Part 1: Nikol'skii–Besov Class and Class Best Approximation -/

section NikolskiiBesovClass

private lemma enorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hr,
    ENNReal.ofReal_eq_coe_nnreal hr]

private lemma enorm_conj_complex (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, RCLike.nnNorm_conj]

private lemma prod_two_rpow_mul {m : ℕ} (s : Fin m → ℕ) (a₁ a₂ : Fin m → ℝ) :
    (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * a₁ j)) *
      (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * a₂ j)) =
      ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (a₁ j + a₂ j)) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← Real.rpow_add two_pos, ← mul_add]

private lemma prod_two_rpow_mul_log_rpow_mul {m : ℕ} (s : Fin m → ℕ) (a₁ a₂ b₁ b₂ : Fin m → ℝ) :
    (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * a₁ j) * ((s j : ℝ) + 1) ^ b₁ j) *
      (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * a₂ j) * ((s j : ℝ) + 1) ^ b₂ j) =
      ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (a₁ j + a₂ j)) * ((s j : ℝ) + 1) ^ (b₁ j + b₂ j) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add two_pos, ← Real.rpow_add (by positivity), ← mul_add]

private lemma integrable_of_continuous {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_shellPacket_sum {m : ℕ} (Λ : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ℂ) : Continuous (fun x ↦ ∑ s ∈ Λ, c s • shellPacket s x) := by
  fun_prop

private lemma hasCoordZeroMean_const_smul {m : ℕ} (c : ℂ) {f : UnitAddTorus (Fin m) → ℂ}
    (hf : HasCoordZeroMean f) : HasCoordZeroMean (c • f) := by
  rw [hasCoordZeroMean_def] at hf ⊢
  intro j; filter_upwards [hf j] with x hx
  simp only [Pi.smul_apply, integral_smul, hx, smul_zero]

private lemma mFourierCoeff_shellPacket_sum {m : ℕ} (Λ : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ℂ) (k : Fin m → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ∑ s ∈ Λ, c s • shellPacket s x) k =
      ∑ s ∈ Λ, if k ∈ dyadicShell s then c s else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum Λ fun s _ ↦
    integrable_of_continuous (show Continuous (fun x ↦
      UnitAddTorus.mFourier (-k) x • c s • shellPacket s x) by fun_prop)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (fun x ↦ c s • shellPacket s x) = c s • shellPacket s from rfl,
    UnitAddTorus.mFourierCoeff_smul, mFourierCoeff_shellPacket]
  split_ifs <;> simp

private lemma hasCoordZeroMean_shellPacket_sum {m : ℕ} (Λ : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ℂ) : HasCoordZeroMean (fun x ↦ ∑ s ∈ Λ, c s • shellPacket s x) := by
  refine (hasCoordZeroMean_iff_mFourierCoeff_eq_zero
    (integrable_of_continuous (continuous_shellPacket_sum Λ c))).2 fun k ⟨j, hkj⟩ ↦ ?_
  rw [mFourierCoeff_shellPacket_sum]
  exact Finset.sum_eq_zero fun s _ ↦ by
    simp [show k ∉ dyadicShell s from fun hk ↦ (one_le_and_ne_zero_of_mem_dyadicShell hk j).2 hkj]

private lemma dyadicBlock_zero {m : ℕ} (s : Fin m → ℕ) :
    dyadicBlock (0 : UnitAddTorus (Fin m) → ℂ) s = 0 := by
  ext x; simp [dyadicBlock_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

private lemma dyadicBlock_const_smul {m : ℕ} (c : ℂ) (f : UnitAddTorus (Fin m) → ℂ)
    (s : Fin m → ℕ) : dyadicBlock (c • f) s = c • dyadicBlock f s := by
  ext x
  simp only [dyadicBlock_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    UnitAddTorus.mFourierCoeff_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dyadicBlock_shellPacket_sum {m : ℕ} (Λ : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ℂ) (s' : Fin m → ℕ) :
    dyadicBlock (fun x ↦ ∑ s ∈ Λ, c s • shellPacket s x) s' =
      if s' ∈ Λ then c s' • shellPacket s' else 0 := by
  classical
  ext x; rw [dyadicBlock_def]; simp_rw [mFourierCoeff_shellPacket_sum]
  by_cases hs' : s' ∈ Λ
  · simp only [hs', ↓reduceIte, Pi.smul_apply, shellPacket_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single s' (fun s _ hne ↦ by
      simp [Finset.disjoint_left.1 (disjoint_dyadicShell hne.symm) hk]) (fun h ↦ absurd hs' h)]
    simp [hk]
  · simp only [hs', ↓reduceIte, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.sum_eq_zero fun s hs ↦ by
      have hne : s' ≠ s := fun h ↦ hs' (h ▸ hs)
      simp [Finset.disjoint_left.1 (disjoint_dyadicShell hne) hk], zero_smul]

/-- Weighted mixed-norm dyadic Besov seminorm
`‖{∏_j 2^(s_j r_j) ‖δ_{s̄}(f)‖*_{p̄, ᾱ, τ̄}}_{s̄}‖_{ℓ_{θ̄}}`. -/
@[expose] def eNikolskiiBesovSeqNorm {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) : ℝ≥0∞ :=
  eMixedSeqNorm θ (fun s ↦
    ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
      eAnisotropicLZNorm (dyadicBlock f s) p α τ)

/-- Definitional unfolding of `eNikolskiiBesovSeqNorm`. -/
theorem eNikolskiiBesovSeqNorm_def {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    eNikolskiiBesovSeqNorm f p α τ θ r =
      eMixedSeqNorm θ (fun s ↦
        ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
          eAnisotropicLZNorm (dyadicBlock f s) p α τ) := rfl

/-- Vanishing of `eNikolskiiBesovSeqNorm` at `0`. -/
@[simp] theorem eNikolskiiBesovSeqNorm_zero {m : ℕ} (p α : Fin m → ℝ) {τ : Fin m → ℝ}
    (hτ : ∀ j, 0 < τ j) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    eNikolskiiBesovSeqNorm (0 : UnitAddTorus (Fin m) → ℂ) p α τ θ r = 0 := by
  rw [eNikolskiiBesovSeqNorm_def]
  simp_rw [dyadicBlock_zero, eAnisotropicLZNorm_zero p α hτ, mul_zero]
  exact eMixedSeqNorm_zero' θ

/-- Homogeneity of `eNikolskiiBesovSeqNorm` under scalar multiplication. -/
theorem eNikolskiiBesovSeqNorm_const_smul {m : ℕ} (c : ℂ) (f : UnitAddTorus (Fin m) → ℂ)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    eNikolskiiBesovSeqNorm (c • f) p α τ θ r = ‖c‖ₑ * eNikolskiiBesovSeqNorm f p α τ θ r := by
  rw [eNikolskiiBesovSeqNorm_def, eNikolskiiBesovSeqNorm_def, ← eMixedSeqNorm_const_mul]
  refine congrArg (eMixedSeqNorm θ) (funext fun s ↦ ?_)
  rw [dyadicBlock_const_smul, eAnisotropicLZNorm_const_smul c _ hτ, mul_left_comm]

/-- Membership predicate for the Nikol'skii–Besov class `S^{r̄}_{p̄, ᾱ, τ̄, θ̄} B` in the
anisotropic Lorentz–Zygmund space (`arXiv:2106.07188v1`, Introduction, lines 192–204). -/
@[expose] def MemNikolskiiBesovClass {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) : Prop :=
  MemZeroMeanAnisotropicLZ f p α τ ∧
    eAnisotropicLZNorm f p α τ + eNikolskiiBesovSeqNorm f p α τ θ r ≤ 1

/-- Definitional characterization of `MemNikolskiiBesovClass`. -/
@[simp, grind =] theorem memNikolskiiBesovClass_iff {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    MemNikolskiiBesovClass f p α τ θ r ↔
      MemZeroMeanAnisotropicLZ f p α τ ∧
        eAnisotropicLZNorm f p α τ + eNikolskiiBesovSeqNorm f p α τ θ r ≤ 1 := Iff.rfl

/-- Real-valued characterization of `MemNikolskiiBesovClass`. -/
theorem memNikolskiiBesovClass_iff_real {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    MemNikolskiiBesovClass f p α τ θ r ↔
      MemZeroMeanAnisotropicLZ f p α τ ∧
      eNikolskiiBesovSeqNorm f p α τ θ r < ∞ ∧
      anisotropicLZNorm f p α τ + (eNikolskiiBesovSeqNorm f p α τ θ r).toReal ≤ 1 := by
  rw [memNikolskiiBesovClass_iff]
  constructor
  · rintro ⟨hzm, hle⟩
    have hf_lt : eAnisotropicLZNorm f p α τ < ∞ := ((memAnisotropicLZ_iff ..).1 hzm.1).2
    have hb_lt : eNikolskiiBesovSeqNorm f p α τ θ r < ∞ :=
      (le_add_self.trans hle).trans_lt ENNReal.one_lt_top
    refine ⟨hzm, hb_lt, ?_⟩
    rw [anisotropicLZNorm_def, ← ENNReal.toReal_add hf_lt.ne hb_lt.ne]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  · rintro ⟨hzm, hb_lt, hle⟩
    have hf_lt : eAnisotropicLZNorm f p α τ < ∞ := ((memAnisotropicLZ_iff ..).1 hzm.1).2
    refine ⟨hzm, ?_⟩
    rw [← ENNReal.ofReal_toReal hf_lt.ne, ← ENNReal.ofReal_toReal hb_lt.ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa only [anisotropicLZNorm_def] using hle)

/-- The zero function belongs to `S^{r̄}_{p̄, ᾱ, τ̄, θ̄} B`. -/
theorem memNikolskiiBesovClass_zero {m : ℕ} {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (θ : Fin m → ℝ≥0∞) (r : Fin m → ℝ) :
    MemNikolskiiBesovClass (0 : UnitAddTorus (Fin m) → ℂ) p α τ θ r := by
  rw [memNikolskiiBesovClass_iff, memZeroMeanAnisotropicLZ_iff]
  refine ⟨⟨MemAnisotropicLZ.zero hτ, HasCoordZeroMean.of_forall fun _ _ ↦ by simp⟩, ?_⟩
  simp [eAnisotropicLZNorm_zero p α hτ, eNikolskiiBesovSeqNorm_zero p α hτ]

/-- The Nikol'skii–Besov class `S^{r̄}_{p̄, ᾱ, τ̄, θ̄} B` as a set of functions on
`UnitAddTorus (Fin m)`. -/
@[expose] def nikolskiiBesovClass {m : ℕ} (p α τ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞)
    (r : Fin m → ℝ) : Set (UnitAddTorus (Fin m) → ℂ) :=
  {f | MemNikolskiiBesovClass f p α τ θ r}

/-- Membership characterization for `nikolskiiBesovClass`. -/
@[simp, grind =] theorem mem_nikolskiiBesovClass {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} {θ : Fin m → ℝ≥0∞} {r : Fin m → ℝ} :
    f ∈ nikolskiiBesovClass p α τ θ r ↔ MemNikolskiiBesovClass f p α τ θ r := Iff.rfl

/-- Extended best trigonometric approximation of the Nikol'skii–Besov class
`E_n^{(γ̄')}(S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B)_{q̄, β̄, τ̄₂}` (`arXiv:2106.07188v1`, lines 206–210). -/
@[expose] def eClassBestTrigApprox {m : ℕ} (γ' : Fin m → ℝ) (n : ℕ)
    (p α τ₁ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r q β τ₂ : Fin m → ℝ) : ℝ≥0∞ :=
  ⨆ (f : UnitAddTorus (Fin m) → ℂ) (_ : f ∈ nikolskiiBesovClass p α τ₁ θ r),
    eBestTrigApprox γ' n f q β τ₂

/-- Definitional unfolding of `eClassBestTrigApprox`. -/
theorem eClassBestTrigApprox_def {m : ℕ} (γ' : Fin m → ℝ) (n : ℕ)
    (p α τ₁ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r q β τ₂ : Fin m → ℝ) :
    eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ =
      ⨆ (f : UnitAddTorus (Fin m) → ℂ) (_ : f ∈ nikolskiiBesovClass p α τ₁ θ r),
        eBestTrigApprox γ' n f q β τ₂ := rfl

/-- Real-valued best trigonometric approximation of the Nikol'skii–Besov class. -/
@[expose] def classBestTrigApprox {m : ℕ} (γ' : Fin m → ℝ) (n : ℕ)
    (p α τ₁ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r q β τ₂ : Fin m → ℝ) : ℝ :=
  (eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂).toReal

/-- Definitional unfolding of `classBestTrigApprox`. -/
theorem classBestTrigApprox_def {m : ℕ} (γ' : Fin m → ℝ) (n : ℕ)
    (p α τ₁ : Fin m → ℝ) (θ : Fin m → ℝ≥0∞) (r q β τ₂ : Fin m → ℝ) :
    classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ =
      (eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂).toReal := rfl

/-- Any element of the Nikol'skii–Besov class bounds `eClassBestTrigApprox` from below. -/
theorem eBestTrigApprox_le_eClassBestTrigApprox {m : ℕ} {γ' : Fin m → ℝ} {n : ℕ}
    {p α τ₁ : Fin m → ℝ} {θ : Fin m → ℝ≥0∞} {r q β τ₂ : Fin m → ℝ}
    {f : UnitAddTorus (Fin m) → ℂ} (hf : f ∈ nikolskiiBesovClass p α τ₁ θ r) :
    eBestTrigApprox γ' n f q β τ₂ ≤ eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ :=
  le_iSup₂ (f := fun g (_ : g ∈ nikolskiiBesovClass p α τ₁ θ r) ↦
    eBestTrigApprox γ' n g q β τ₂) f hf

private lemma eSeqNorm1D_ite_eq_const' {θ : ℝ≥0∞} (hθ : 0 < θ) (k₀ : ℕ) (c : ℝ≥0∞) :
    eSeqNorm1D θ (fun k ↦ if k = k₀ then c else 0) = c := by
  rcases eq_or_ne θ ∞ with rfl | htop
  · rw [eSeqNorm1D_top]
    exact le_antisymm (iSup_le fun k ↦ by split_ifs <;> simp)
      (by simpa using le_iSup (fun k ↦ if k = k₀ then c else 0) k₀)
  · have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' htop, tsum_eq_single k₀ (fun k hk ↦ by
      simp [hk, ENNReal.zero_rpow_of_pos hp])]
    simp only [↓reduceIte, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma eMixedSeqNorm_ite_eq_const {m : ℕ} {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    (s₀ : Fin m → ℕ) (c : ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ if s = s₀ then c else 0) = c := by
  have hfac : (fun s : Fin m → ℕ ↦ if s = s₀ then c else 0) =
      fun s ↦ c * ∏ j : Fin m, if s j = s₀ j then (1 : ℝ≥0∞) else 0 := funext fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp
    · obtain ⟨j, hj⟩ : ∃ j, s j ≠ s₀ j := by contrapose! hs; exact funext hs
      have hp : (∏ i : Fin m, if s i = s₀ i then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [hs, hp]
  rw [hfac, eMixedSeqNorm_const_mul, eMixedSeqNorm_prod_fn θ (fun j k ↦ if k = s₀ j then 1 else 0)]
  simp_rw [eSeqNorm1D_ite_eq_const' (hθ _)]; simp

/-- Explicit Nikol'skii–Besov class membership for a single uniformly rescaled dyadic shell
packet `shellPacket s`. -/
theorem exists_pos_smul_shellPacket_mem_nikolskiiBesovClass {m : ℕ}
    {p τ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hτ : ∀ j, 1 < τ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (α : Fin m → ℝ) :
    ∃ c > 0, ∀ s : Fin m → ℕ, (∀ j, 1 ≤ s j) →
      ((c * ∏ j : Fin m,
          (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 - 1 / p j)) * ((s j : ℝ) + 1) ^ (-α j) : ℝ) : ℂ) •
        shellPacket s ∈ nikolskiiBesovClass p α τ θ r := by
  have hτ0 : ∀ j, 0 < τ j := fun j ↦ zero_lt_one.trans (hτ j)
  obtain ⟨Cpkt, hCpkt, hpkt⟩ := eAnisotropicLZNorm_shellPacket_le_asymp hp hτ α
  refine ⟨(2 * Cpkt)⁻¹, by positivity, fun s hs ↦ ?_⟩
  let a : ℝ := ∏ j : Fin m,
    (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 - 1 / p j)) * ((s j : ℝ) + 1) ^ (-α j)
  have ha0 : 0 ≤ a := Finset.prod_nonneg fun _ _ ↦ by positivity
  let coef : ℝ := (2 * Cpkt)⁻¹ * a
  have hcoef0 : 0 ≤ coef := mul_nonneg (by positivity) ha0
  let wp : ℝ := ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / p j)) * ((s j : ℝ) + 1) ^ α j
  let wr : ℝ := ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)
  have hzm : HasCoordZeroMean (((coef : ℝ) : ℂ) • shellPacket s) :=
    hasCoordZeroMean_const_smul _ (by
      simpa only [Finset.sum_singleton, one_smul] using
        hasCoordZeroMean_shellPacket_sum ({s} : Finset (Fin m → ℕ)) (fun _ ↦ (1 : ℂ)))
  have hcancel : wr * (a * wp) = 1 := by
    have h1 : a * wp = ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (-r j)) := by
      have h := prod_two_rpow_mul_log_rpow_mul s (fun j ↦ -(r j + 1 - 1 / p j))
        (fun j ↦ 1 - 1 / p j) (-α) α
      simp only [Pi.neg_apply, neg_add_cancel, Real.rpow_zero, mul_one,
        show ∀ j, -(r j + 1 - 1 / p j) + (1 - 1 / p j) = -r j from fun _ ↦ by ring] at h
      simpa only [a, wp, mul_neg, neg_mul] using h
    rw [h1, show wr * ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (-r j)) = _ from
      prod_two_rpow_mul s r (fun j ↦ -r j)]
    simp only [add_neg_cancel, mul_zero, Real.rpow_zero, Finset.prod_const_one]
  have hwr_ge1 : (1 : ℝ) ≤ wr := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg _) (hr j))
  have hnorm_prod : ENNReal.ofReal wr *
      eAnisotropicLZNorm (((coef : ℝ) : ℂ) • shellPacket s) p α τ ≤ ENNReal.ofReal (1 / 2) := by
    rw [eAnisotropicLZNorm_const_smul _ _ hτ0, enorm_ofReal_complex hcoef0]
    calc ENNReal.ofReal wr * (ENNReal.ofReal coef * eAnisotropicLZNorm (shellPacket s) p α τ)
        ≤ ENNReal.ofReal wr * (ENNReal.ofReal coef * ENNReal.ofReal (Cpkt * wp)) := by
          gcongr; exact hpkt s hs
      _ = ENNReal.ofReal ((2 * Cpkt)⁻¹ * Cpkt * (wr * (a * wp))) := by
          rw [← ENNReal.ofReal_mul hcoef0,
            ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
          congr 1; dsimp [coef]; ring
      _ = ENNReal.ofReal (1 / 2) := by rw [hcancel, mul_one]; congr 1; field_simp [hCpkt.ne']
  have hnorm1 : eAnisotropicLZNorm (((coef : ℝ) : ℂ) • shellPacket s) p α τ ≤
      ENNReal.ofReal (1 / 2) :=
    (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hwr_ge1)).trans hnorm_prod
  have hnorm2 : eNikolskiiBesovSeqNorm (((coef : ℝ) : ℂ) • shellPacket s) p α τ θ r ≤
      ENNReal.ofReal (1 / 2) := by
    rw [eNikolskiiBesovSeqNorm_def, show (fun s' ↦
        ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s' j : ℝ) * r j)) *
          eAnisotropicLZNorm (dyadicBlock (((coef : ℝ) : ℂ) • shellPacket s) s') p α τ) =
        fun s' ↦ if s' = s then ENNReal.ofReal wr *
          eAnisotropicLZNorm (((coef : ℝ) : ℂ) • shellPacket s) p α τ else 0 from
      funext fun s' ↦ by
        rw [dyadicBlock_const_smul, dyadicBlock_shellPacket]
        split_ifs with h
        · subst h; rfl
        · simp [eAnisotropicLZNorm_zero p α hτ0], eMixedSeqNorm_ite_eq_const hθ]
    exact hnorm_prod
  rw [mem_nikolskiiBesovClass, memNikolskiiBesovClass_iff, memZeroMeanAnisotropicLZ_iff,
    memAnisotropicLZ_iff]
  exact ⟨⟨⟨(continuous_const.smul (continuous_shellPacket s)).aestronglyMeasurable,
    hnorm1.trans_lt ENNReal.ofReal_lt_top⟩, hzm⟩, (add_le_add hnorm1 hnorm2).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)⟩

end NikolskiiBesovClass

/-! ### Part 2: `L¹` Dyadic Fourier Decomposition and Upper Embedding `(68)` -/

section UpperEmbedding

private lemma eMixedSeqNorm_one_eq_tsum {m : ℕ} (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm (fun _ : Fin m ↦ (1 : ℝ≥0∞)) a = ∑' s : Fin m → ℕ, a s := by
  induction m with
  | zero =>
    rw [eMixedSeqNorm_fin_zero, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg a (Subsingleton.elim _ _)
  | succ m ih =>
    rw [eMixedSeqNorm_succ, eSeqNorm1D_one]
    simp_rw [show Fin.init (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0∞)) = fun _ ↦ 1 from rfl, ih]
    let e : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ @Fin.snoc m (fun _ ↦ ℕ) p.1 p.2
        invFun := fun s ↦ (Fin.init s, s (Fin.last m))
        left_inv := fun p ↦ Prod.ext
          (@Fin.init_snoc m (fun _ ↦ ℕ) p.2 p.1) (@Fin.snoc_last m (fun _ ↦ ℕ) p.2 p.1)
        right_inv := fun s ↦ Fin.snoc_init_self s }
    rw [← e.tsum_eq, tsum_prod', tsum_comm]; rfl

private lemma tsum_two_rpow_neg_prod_lt_top {m : ℕ} {r : Fin m → ℝ} (hr : ∀ j, 0 < r j) :
    (∑' s : Fin m → ℕ, ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j))) < ∞ := by
  rw [← eMixedSeqNorm_one_eq_tsum, show (fun s : Fin m → ℕ ↦
      ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j))) =
      fun s ↦ ∏ j : Fin m, ENNReal.ofReal ((2 : ℝ) ^ (-(s j : ℝ) * r j)) from funext fun s ↦
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
    eMixedSeqNorm_prod_fn (fun _ ↦ 1) (fun j k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r j)))]
  refine ENNReal.prod_lt_top fun j _ ↦ ?_
  rw [eSeqNorm1D_one]
  have hsumj := summable_two_rpow_neg_mul_rpow (hr j) 0
  simp only [Real.rpow_zero, mul_one] at hsumj
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumj]
  exact ENNReal.ofReal_lt_top

private lemma eAnisotropicLZNorm_dyadicBlock_le_of_besov {m : ℕ}
    {p α τ₁ : Fin m → ℝ} {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) {r : Fin m → ℝ}
    {f : UnitAddTorus (Fin m) → ℂ} (hf_besov : eNikolskiiBesovSeqNorm f p α τ₁ θ r ≤ 1)
    (s : Fin m → ℕ) :
    eAnisotropicLZNorm (dyadicBlock f s) p α τ₁ ≤
      ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) := by
  rw [eNikolskiiBesovSeqNorm_def] at hf_besov
  have hle : ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
      eAnisotropicLZNorm (dyadicBlock f s) p α τ₁ ≤ 1 :=
    (le_eMixedSeqNorm_of_ne_zero (fun j ↦ (hθ j).ne') (fun s ↦
      ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
        eAnisotropicLZNorm (dyadicBlock f s) p α τ₁) s).trans hf_besov
  have hcancel : ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) *
      ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) = 1 := by
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    have h1 := prod_two_rpow_mul s (fun j ↦ -r j) r
    simp only [mul_neg, neg_add_cancel, mul_zero, Real.rpow_zero, Finset.prod_const_one] at h1
    have h1' : (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) *
        (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) = 1 := by simpa only [neg_mul] using h1
    rw [h1', ENNReal.ofReal_one]
  calc eAnisotropicLZNorm (dyadicBlock f s) p α τ₁
      = ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) *
          (ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
            eAnisotropicLZNorm (dyadicBlock f s) p α τ₁) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) * 1 := by gcongr
    _ = _ := mul_one _

private lemma tsum_lintegral_enorm_dyadicBlock_lt_top {m : ℕ}
    {p α τ₁ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hτ₁ : ∀ j, 1 < τ₁ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) {r : Fin m → ℝ} (hr : ∀ j, 0 < r j)
    {f : UnitAddTorus (Fin m) → ℂ} (hf_besov : eNikolskiiBesovSeqNorm f p α τ₁ θ r ≤ 1) :
    (∑' s : Fin m → ℕ, ∫⁻ x : UnitAddTorus (Fin m), ‖dyadicBlock f s x‖ₑ) < ∞ := by
  let p' : Fin m → ℝ := fun j ↦ p j / (p j - 1)
  let τ₁' : Fin m → ℝ := fun j ↦ τ₁ j / (τ₁ j - 1)
  let C₁ : ℝ≥0∞ := eAnisotropicLZNorm (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ)) p' (-α) τ₁'
  have hC₁_lt : C₁ < ∞ := eAnisotropicLZNorm_const_one_lt_top
    (fun j ↦ div_pos (zero_lt_one.trans (hp j)) (sub_pos.2 (hp j)))
    (fun j ↦ div_pos (zero_lt_one.trans (hτ₁ j)) (sub_pos.2 (hτ₁ j))) (-α)
  have hlint_bd : ∀ s : Fin m → ℕ,
      ∫⁻ x : UnitAddTorus (Fin m), ‖dyadicBlock f s x‖ₑ ≤
        C₁ * ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j)) := fun s ↦ by
    have hdu := lintegral_enorm_mul_le_eAnisotropicLZNorm_mul
      (continuous_dyadicBlock f s).aestronglyMeasurable
      (continuous_const : Continuous fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ)).aestronglyMeasurable
      hp hτ₁ α
    have h1 : ∫⁻ x : UnitAddTorus (Fin m), ‖dyadicBlock f s x‖ₑ =
        ∫⁻ x : UnitAddTorus (Fin m), ‖dyadicBlock f s x‖ₑ * ‖(1 : ℂ)‖ₑ :=
      lintegral_congr fun x ↦ by rw [eNorm_one, mul_one]
    exact (h1.trans_le hdu).trans ((mul_comm _ C₁).trans_le
      (mul_le_mul_right (eAnisotropicLZNorm_dyadicBlock_le_of_besov hθ hf_besov s) C₁))
  exact ((tsum_le_tsum hlint_bd).trans_eq ENNReal.tsum_mul_left).trans_lt
    (ENNReal.mul_lt_top hC₁_lt (tsum_two_rpow_neg_prod_lt_top hr))

/-- **`L¹` dyadic Fourier decomposition**: every function `f` in the Nikol'skii–Besov class
`S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B` admits a step-hyperbolic-cross trigonometric polynomial `P` whose
residual is dominated almost everywhere by the tail sum of dyadic blocks over
`hypCrossComplement n γ'`. -/
theorem ae_enorm_sub_stepHypCrossSum_le_tsum {m : ℕ}
    {p α τ₁ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hτ₁ : ∀ j, 1 < τ₁ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r γ' : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hγ' : ∀ j, 0 < γ' j)
    {f : UnitAddTorus (Fin m) → ℂ} (hf : f ∈ nikolskiiBesovClass p α τ₁ θ r) (n : ℕ) :
    ∃ P : UnitAddTorus (Fin m) → ℂ,
      IsTrigPolySupportedIn (stepHyperbolicCross γ' n) P ∧
      ∀ᵐ x : UnitAddTorus (Fin m),
        ‖f x - P x‖ₑ ≤
          ∑' s : Fin m → ℕ,
            Set.indicator (hypCrossComplement (n : ℝ) γ') (fun s ↦ ‖dyadicBlock f s x‖ₑ) s := by
  classical
  obtain ⟨⟨hf_lz, hf_zm⟩, hf_le1⟩ := (memNikolskiiBesovClass_iff ..).1 hf
  have hf_int : Integrable f volume := hf_lz.integrable hp hτ₁
  have htsum_lint_lt :=
    tsum_lintegral_enorm_dyadicBlock_lt_top hp hτ₁ hθ hr (le_add_self.trans hf_le1)
  have hae_tsum_lt : ∀ᵐ x : UnitAddTorus (Fin m), ∑' s : Fin m → ℕ, ‖dyadicBlock f s x‖ₑ < ∞ := by
    refine ae_lt_top (Measurable.tsum fun s ↦ (continuous_dyadicBlock f s).measurable.eNorm) ?_
    rwa [lintegral_tsum fun s ↦ (continuous_dyadicBlock f s).measurable.eNorm.aemeasurable,
      ← lt_top_iff_ne_top]
  have hae_summable : ∀ᵐ x : UnitAddTorus (Fin m),
      Summable (fun s : Fin m → ℕ ↦ dyadicBlock f s x) := by
    filter_upwards [hae_tsum_lt] with x hx
    have hnn : Summable (fun s : Fin m → ℕ ↦ (‖dyadicBlock f s x‖₊ : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.1 (by convert hx.ne using 1)
    exact Summable.of_norm (by simpa only [coe_nnNorm] using hnn)
  let g : UnitAddTorus (Fin m) → ℂ := fun x ↦ ∑' s : Fin m → ℕ, dyadicBlock f s x
  have hg_int : Integrable g volume := by
    refine ⟨(Measurable.tsum fun s ↦ (continuous_dyadicBlock f s).measurable).aestronglyMeasurable,
      ?_⟩
    calc ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ∑' s : Fin m → ℕ, ‖dyadicBlock f s x‖ₑ :=
          lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' s : Fin m → ℕ, ∫⁻ x, ‖dyadicBlock f s x‖ₑ :=
          lintegral_tsum fun s ↦ (continuous_dyadicBlock f s).measurable.eNorm.aemeasurable
      _ < ∞ := htsum_lint_lt
  have hcoeff_eq : ∀ k : Fin m → ℤ,
      UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := fun k ↦ by
    have hnorm_mf : ∀ x : UnitAddTorus (Fin m), ‖UnitAddTorus.mFourier (-k) x‖ₑ = 1 := fun x ↦ by
      have h1 : ‖UnitAddTorus.mFourier (-k) x‖ = 1 := by simp [UnitAddTorus.mFourier, norm_prod]
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]; exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq h1)
    have hne_top : (∑' s : Fin m → ℕ,
        ∫⁻ x : UnitAddTorus (Fin m), ‖UnitAddTorus.mFourier (-k) x • dyadicBlock f s x‖ₑ) ≠ ∞ := by
      simpa only [eNorm_smul, hnorm_mf, one_mul] using htsum_lint_lt.ne
    have hsmul_tsum : ∀ᵐ x : UnitAddTorus (Fin m),
        UnitAddTorus.mFourier (-k) x • g x =
          ∑' s : Fin m → ℕ, UnitAddTorus.mFourier (-k) x • dyadicBlock f s x := by
      filter_upwards [hae_summable] with x hx
      change UnitAddTorus.mFourier (-k) x * ∑' s, dyadicBlock f s x =
        ∑' s, UnitAddTorus.mFourier (-k) x * dyadicBlock f s x
      exact (hx.hasSum.mul_left _).tsum_eq.symm
    have hg_coeff : UnitAddTorus.mFourierCoeff g k =
        ∑' s : Fin m → ℕ, UnitAddTorus.mFourierCoeff (dyadicBlock f s) k := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hsmul_tsum,
        integral_tsum (fun s ↦ (show Continuous (fun x ↦
          UnitAddTorus.mFourier (-k) x • dyadicBlock f s x) by fun_prop).aestronglyMeasurable)
          hne_top]
      exact tsum_congr fun s ↦ (TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume _ k).symm
    rw [hg_coeff]; simp_rw [mFourierCoeff_dyadicBlock]
    by_cases hk0 : ∃ j : Fin m, k j = 0
    · rw [(hasCoordZeroMean_iff_mFourierCoeff_eq_zero hf_int).1 hf_zm k hk0]
      symm; refine (tsum_congr fun s ↦ ?_).trans tsum_zero
      rcases hk0 with ⟨j, hkj⟩
      simp [show k ∉ dyadicShell s from fun hmem ↦
        (one_le_and_ne_zero_of_mem_dyadicShell hmem j).2 hkj]
    · push Not at hk0
      simp_rw [mem_dyadicShell_iff_eq_uniqueShellIndex hk0]; rw [tsum_ite_eq]
  have hfg_ae : f =ᵐ[volume] g := ae_eq_of_forall_mFourierCoeff_eq hf_int hg_int hcoeff_eq
  let S : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun j : Fin m ↦ Finset.range (⌈(n : ℝ) / γ' j⌉₊ + 1)).filter
      fun s ↦ (∑ j : Fin m, (s j : ℝ) * γ' j) < (n : ℝ)
  have hmem_S : ∀ s : Fin m → ℕ, s ∈ S ↔ s ∉ hypCrossComplement (n : ℝ) γ' := fun s ↦ by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, mem_hypCrossComplement,
      not_le]
    refine ⟨And.right, fun hlt ↦ ⟨fun j ↦ ?_, hlt⟩⟩
    have hterm : (s j : ℝ) * γ' j ≤ ∑ i : Fin m, (s i : ℝ) * γ' i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ' i).le) (Finset.mem_univ j)
    have hnat : s j < ⌈(n : ℝ) / γ' j⌉₊ := by
      exact_mod_cast ((lt_div_iff₀ (hγ' j)).2 (hterm.trans_lt hlt)).trans_le (Nat.le_ceil _)
    omega
  let P : UnitAddTorus (Fin m) → ℂ := fun x ↦ ∑ s ∈ S, dyadicBlock f s x
  refine ⟨P, IsTrigPolySupportedIn.finset_sum S fun s hs ↦
    (isTrigPolySupportedIn_dyadicBlock f s).mono (subset_stepHyperbolicCross_of_lt
      (Finset.mem_filter.1 hs).2), ?_⟩
  filter_upwards [hfg_ae, hae_summable] with x hfx hsum_x
  have htail_sum :
      HasSum (fun s : Fin m → ℕ ↦
        Set.indicator (hypCrossComplement (n : ℝ) γ') (fun s ↦ dyadicBlock f s x) s)
        (f x - P x) := by
    have hfin : HasSum (fun s : Fin m → ℕ ↦ if s ∈ S then dyadicBlock f s x else 0) (P x) := by
      have h : HasSum (fun s : Fin m → ℕ ↦ if s ∈ S then dyadicBlock f s x else 0)
          (∑ s ∈ S, if s ∈ S then dyadicBlock f s x else 0) :=
        hasSum_sum_of_ne_finset_zero (s := S) fun s hs ↦ by simp [hs]
      rwa [show (∑ s ∈ S, if s ∈ S then dyadicBlock f s x else 0) = P x from
        Finset.sum_congr rfl fun s hs ↦ by simp [hs]] at h
    have hsub : HasSum (fun s : Fin m → ℕ ↦
        dyadicBlock f s x - if s ∈ S then dyadicBlock f s x else 0) (g x - P x) :=
      hsum_x.hasSum.sub hfin
    rw [← hfx] at hsub
    refine hsub.congr_fun fun s ↦ ?_
    by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ'
    · simp [hs, mt (hmem_S s).1 (not_not.2 hs)]
    · simp [hs, (hmem_S s).2 hs]
  rw [← htail_sum.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun s ↦ ?_)
  by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ' <;> simp [hs]

/-- **Upper embedding `(68)`**: bounds the Nikol'skii–Besov class best hyperbolic-cross
trigonometric approximation by the mixed-norm sequence norm over `hypCrossComplement n γ'` with
the dual-gap exponent `dualGapExponent (ofReal (τ₂ j)) (θ j)`. -/
theorem eClassBestTrigApprox_le_dualGap_mixedSeqNorm {m : ℕ}
    {p q τ₁ τ₂ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r γ' : Fin m → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j) (hγ' : ∀ j, 0 < γ' j)
    (α β : Fin m → ℝ) :
    ∃ C > 0, ∀ n : ℕ,
      eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        ENNReal.ofReal C *
          eMixedSeqNorm (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j))
            (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
              ENNReal.ofReal (∏ j : Fin m,
                (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) *
                ((s j : ℝ) + 1) ^ (β j - α j))) := by
  classical
  have hr0 : ∀ j, 0 < r j := fun j ↦
    (sub_pos.2 (one_div_lt_one_div_of_lt (zero_lt_one.trans (hp j)) (hpq j))).trans (hr j)
  have hτ₁0 : ∀ j, 0 < τ₁ j := fun j ↦ zero_lt_one.trans (hτ₁ j)
  obtain ⟨C, hC, hemb⟩ := eAnisotropicLZNorm_tsum_dyadic_le hp hpq hτ₁ hτ₂ α β
  refine ⟨C, hC, fun n ↦ ?_⟩
  let w : (Fin m → ℕ) → ℝ≥0∞ := Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
    ENNReal.ofReal (∏ j : Fin m,
      (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s j : ℝ) + 1) ^ (β j - α j))
  let ε₂ : Fin m → ℝ≥0∞ := fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)
  rw [eClassBestTrigApprox_def]
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨P, hP, hae⟩ := ae_enorm_sub_stepHypCrossSum_le_tsum hp hτ₁ hθ hr0 hγ' hf n
  let g : (Fin m → ℕ) → UnitAddTorus (Fin m) → ℂ :=
    fun s ↦ if s ∈ hypCrossComplement (n : ℝ) γ' then dyadicBlock f s else 0
  have hg_supp : ∀ s, IsTrigPolySupportedIn (freqBox s) (g s) := fun s ↦ by
    dsimp [g]; split_ifs
    · exact (isTrigPolySupportedIn_dyadicBlock f s).mono (dyadicShell_subset_freqBox s)
    · exact IsTrigPolySupportedIn.zero _
  have hae' : ∀ᵐ x : UnitAddTorus (Fin m), ‖(f - P) x‖ₑ ≤ ∑' s : Fin m → ℕ, ‖g s x‖ₑ := by
    filter_upwards [hae] with x hx
    refine hx.trans_eq (tsum_congr fun s ↦ ?_)
    dsimp only [g]; by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ' <;> simp [hs]
  have hsplit : (fun s : Fin m → ℕ ↦
      ENNReal.ofReal (∏ j : Fin m,
        (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) * ((s j : ℝ) + 1) ^ (β j - α j)) *
      eAnisotropicLZNorm (g s) p α τ₁) =
      fun s ↦ w s * (ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * r j)) *
        eAnisotropicLZNorm (dyadicBlock f s) p α τ₁) := funext fun s ↦ by
    by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ'
    · simp only [g, w, hs, ↓reduceIte, Set.indicator_of_mem hs, ← mul_assoc]
      congr 1; rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      congr 1; symm
      have h := prod_two_rpow_mul_log_rpow_mul s
        (fun j ↦ -(r j + 1 / q j - 1 / p j)) r (fun j ↦ β j - α j) 0
      simp only [Pi.zero_apply, Real.rpow_zero, mul_one, add_zero,
        show ∀ j, -(r j + 1 / q j - 1 / p j) + r j = 1 / p j - 1 / q j from fun _ ↦ by ring] at h
      simpa only [mul_neg, neg_mul] using h
    · simp only [g, w, hs, ↓reduceIte, Set.indicator_of_notMem hs, eAnisotropicLZNorm_zero p α hτ₁0,
        mul_zero, zero_mul]
  have hf_besov : eNikolskiiBesovSeqNorm f p α τ₁ θ r ≤ 1 :=
    le_add_self.trans ((memNikolskiiBesovClass_iff ..).1 hf).2
  have h1 := (eBestTrigApprox_le_of_isTrigPolySupportedIn f hP q β τ₂).trans
    (hemb g (f - P) hg_supp hae')
  rw [hsplit] at h1
  calc eBestTrigApprox γ' n f q β τ₂
      ≤ ENNReal.ofReal C * (eMixedSeqNorm ε₂ w * eNikolskiiBesovSeqNorm f p α τ₁ θ r) := by
        refine h1.trans (mul_le_mul_right ?_ _)
        rw [eNikolskiiBesovSeqNorm_def]
        exact eMixedSeqNorm_mul_le_dualGap
          (fun j ↦ ⟨ENNReal.ofReal_pos.2 (zero_lt_one.trans (hτ₂ j)), ENNReal.ofReal_lt_top⟩) hθ _ _
    _ ≤ ENNReal.ofReal C * (eMixedSeqNorm ε₂ w * 1) := by gcongr
    _ = ENNReal.ofReal C * eMixedSeqNorm ε₂ w := by rw [mul_one]

end UpperEmbedding

/-! ### Part 3: Dual Shell-Packet Lower Bound -/

section DualLowerBound

private lemma one_lt_conj_exp {x : ℝ} (hx : 1 < x) : 1 < x / (x - 1) := by
  rw [one_lt_div (sub_pos.2 hx)]; linarith

private lemma eMixedSeqNorm_indicator_finset_lt_top {m : ℕ} (θ : Fin m → ℝ≥0∞)
    (Λ : Finset (Fin m → ℕ)) {a : (Fin m → ℕ) → ℝ≥0∞} (ha : ∀ s ∈ Λ, a s < ∞) :
    eMixedSeqNorm θ (Set.indicator (Λ : Set _) a) < ∞ := by
  classical
  let N : ℕ := Λ.sup (fun s ↦ Finset.univ.sup s) + 1
  let B : ℝ≥0∞ := Λ.sup a
  have hB : B < ∞ := (Finset.sup_lt_iff ENNReal.zero_lt_top).2 ha
  have hle : ∀ s : Fin m → ℕ,
      Set.indicator (Λ : Set _) a s ≤ B * ∏ j : Fin m, if s j < N then (1 : ℝ≥0∞) else 0 :=
    fun s ↦ by
      by_cases hs : s ∈ Λ
      · rw [Set.indicator_of_mem hs, Finset.prod_eq_one fun j _ ↦ by
          have hlt : s j < N := Nat.lt_succ_of_le
            ((Finset.le_sup (f := s) (Finset.mem_univ j)).trans
              (Finset.le_sup (f := fun s ↦ Finset.univ.sup s) hs))
          simp [hlt], mul_one]
        exact Finset.le_sup hs
      · rw [Set.indicator_of_notMem hs]; exact zero_le
  have h1d_lt : ∀ j : Fin m,
      eSeqNorm1D (θ j) (fun k : ℕ ↦ if k < N then (1 : ℝ≥0∞) else 0) < ∞ := fun j ↦ by
    rcases eq_or_ne (θ j) 0 with h0 | h0
    · rw [h0, eSeqNorm1D_exponent_zero]; exact ENNReal.zero_lt_top
    rcases eq_or_ne (θ j) ∞ with htop | htop
    · rw [htop, eSeqNorm1D_top]
      exact (iSup_le fun k ↦ by split_ifs <;> simp).trans_lt ENNReal.one_lt_top
    · have hp : 0 < (θ j).toReal := ENNReal.toReal_pos h0 htop
      rw [eSeqNorm1D_eq_tsum_rpow h0 htop, tsum_eq_sum (s := Finset.range N)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk, ENNReal.zero_rpow_of_pos hp])]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.2 fun k _ ↦ by split_ifs <;> simp [ENNReal.zero_rpow_of_pos hp]).ne
  exact ((eMixedSeqNorm_mono hle).trans_eq (by
    rw [eMixedSeqNorm_const_mul,
      eMixedSeqNorm_prod_fn θ (fun _ k ↦ if k < N then (1 : ℝ≥0∞) else 0)])).trans_lt
    (ENNReal.mul_lt_top hB (ENNReal.prod_lt_top fun j _ ↦ h1d_lt j))

private lemma eSeqNorm1D_two_rpow_neg_lt_top {ε : ℝ≥0∞} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    eSeqNorm1D ε (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r))) < ∞ := by
  rcases eq_or_ne ε ∞ with rfl | htop
  · rw [eSeqNorm1D_top]
    refine (iSup_le fun k ↦ ENNReal.ofReal_le_one.2 ?_).trans_lt ENNReal.one_lt_top
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hr])).trans_eq (Real.rpow_zero 2)
  · have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    rw [eSeqNorm1D_eq_tsum_rpow hε.ne' htop]
    have hsum := summable_two_rpow_neg_mul_rpow (mul_pos hr hp) 0
    simp only [Real.rpow_zero, mul_one] at hsum
    have htsum_eq : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r)) ^ ε.toReal) =
        ENNReal.ofReal (∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * (r * ε.toReal))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul two_pos.le]
        congr 2; ring
    rw [htsum_eq]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

private lemma integral_mul_conj_shellPacket_sum {m : ℕ} {h : UnitAddTorus (Fin m) → ℂ}
    (hh : Continuous h) (Λ : Finset (Fin m → ℕ)) (b : (Fin m → ℕ) → ℝ) :
    ∫ x : UnitAddTorus (Fin m), h x * conj (∑ s ∈ Λ, (b s : ℂ) • shellPacket s x) =
      ∑ s ∈ Λ, (b s : ℂ) * ∑ k ∈ dyadicShell s, UnitAddTorus.mFourierCoeff h k := by
  have hconj : ∀ x : UnitAddTorus (Fin m),
      h x * conj (∑ s ∈ Λ, (b s : ℂ) • shellPacket s x) =
        ∑ s ∈ Λ, (b s : ℂ) * ∑ k ∈ dyadicShell s, UnitAddTorus.mFourier (-k) x • h x := fun x ↦ by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_eq_mul, map_mul, Complex.conj_ofReal, shellPacket_def, map_sum, mul_left_comm,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
  simp_rw [hconj]
  have hint1 : ∀ s ∈ Λ, Integrable (fun x : UnitAddTorus (Fin m) ↦
      (b s : ℂ) * ∑ k ∈ dyadicShell s, UnitAddTorus.mFourier (-k) x • h x) volume := fun s _ ↦
    integrable_of_continuous (continuous_const.mul
      (continuous_finsetSum _ fun k _ ↦ (UnitAddTorus.mFourier (-k)).continuous.smul hh))
  rw [integral_finsetSum Λ hint1]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hint2 : ∀ k ∈ dyadicShell s, Integrable (fun x : UnitAddTorus (Fin m) ↦
      UnitAddTorus.mFourier (-k) x • h x) volume := fun k _ ↦
    integrable_of_continuous ((UnitAddTorus.mFourier (-k)).continuous.smul hh)
  rw [integral_const_mul, integral_finsetSum (dyadicShell s) hint2]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
    (TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume h k).symm)

/-- **Dual shell-packet lower bound**: for any finite nonempty family `Λ` of positive dyadic
indices in the complement of the step hyperbolic cross `⟨s̄, γ̄'⟩ ≥ n`, the class best
trigonometric approximation `E_n^{(γ̄')}(S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B)_{q̄, β̄, τ̄₂}` is bounded below
by the ratio of the weighted `ℓ_{τ̄₂}` norm on `Λ` to the `ℓ_{θ̄}` indicator norm of `Λ`, with a
constant `c > 0` independent of `n` and `Λ`. -/
theorem exists_shellPacket_lower_bound {m : ℕ}
    {p q τ₁ τ₂ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin m → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    (γ' α β : Fin m → ℝ) :
    ∃ c > 0, ∀ (n : ℕ) (Λ : Finset (Fin m → ℕ)),
      Λ.Nonempty →
      (∀ s ∈ Λ, ∀ j, 1 ≤ s j) →
      (∀ s ∈ Λ, (n : ℝ) ≤ ∑ j, (s j : ℝ) * γ' j) →
      ENNReal.ofReal c * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
        (Set.indicator (Λ : Set _) fun s ↦
          ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) *
            ((s j : ℝ) + 1) ^ (β j - α j))) ≤
        eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ *
          eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) := by
  classical
  have hq : ∀ j, 1 < q j := fun j ↦ (hp j).trans (hpq j)
  have hτ₁0 : ∀ j, 0 < τ₁ j := fun j ↦ zero_lt_one.trans (hτ₁ j)
  have hτ₂0 : ∀ j, 0 < τ₂ j := fun j ↦ zero_lt_one.trans (hτ₂ j)
  have hr0 : ∀ j, 0 < r j := fun j ↦
    (sub_pos.2 (one_div_lt_one_div_of_lt (zero_lt_one.trans (hp j)) (hpq j))).trans (hr j)
  obtain ⟨Cpkt, hCpkt, hpkt⟩ := eAnisotropicLZNorm_shellPacket_le_asymp hp hτ₁ α
  obtain ⟨Cemb0, hCemb0, hemb0⟩ := eAnisotropicLZNorm_shellPacket_sum_le hp hτ₁ α
  let ε₁ : Fin m → ℝ≥0∞ := fun j ↦ dualGapExponent (ENNReal.ofReal (τ₁ j)) (θ j)
  let CserE : ℝ≥0∞ :=
    ∏ j : Fin m, eSeqNorm1D (ε₁ j) (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r j)))
  have hCser_lt : CserE < ∞ := ENNReal.prod_lt_top fun j _ ↦ eSeqNorm1D_two_rpow_neg_lt_top
    (dualGapExponent_pos (ENNReal.ofReal_pos.2 (hτ₁0 j)) ENNReal.ofReal_lt_top (hθ j)) (hr0 j)
  let Cemb : ℝ := Cemb0 * (CserE.toReal + 1)
  have hCemb : 0 < Cemb := mul_pos hCemb0 (by linarith [ENNReal.toReal_nonneg (a := CserE)])
  let Mconst : ℝ := Cpkt + Cemb
  have hMconst : 0 < Mconst := add_pos hCpkt hCemb
  let q' : Fin m → ℝ := fun j ↦ q j / (q j - 1)
  let τ₂' : Fin m → ℝ := fun j ↦ τ₂ j / (τ₂ j - 1)
  obtain ⟨Cdual, hCdual, hdual⟩ := eAnisotropicLZNorm_shellPacket_sum_le
    (fun j ↦ one_lt_conj_exp (hq j)) (fun j ↦ one_lt_conj_exp (hτ₂ j)) (-β)
  refine ⟨(Cdual * Mconst)⁻¹, by positivity, fun n Λ hΛ_ne hΛ_pos hΛ_comp ↦ ?_⟩
  let W : ℝ≥0∞ := eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1)
  have hW_ne0 : W ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hΛ_ne
    have h1 : (1 : ℝ≥0∞) ≤ W := by
      simpa only [Set.indicator_of_mem hs₀] using
        le_eMixedSeqNorm_of_ne_zero (fun j ↦ (hθ j).ne') (Set.indicator (Λ : Set _) fun _ ↦ 1) s₀
    exact (zero_lt_one.trans_le h1).ne'
  have hW_lt : W < ∞ := eMixedSeqNorm_indicator_finset_lt_top θ Λ fun _ _ ↦ ENNReal.one_lt_top
  let a : (Fin m → ℕ) → ℝ := fun s ↦
    ∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 - 1 / p j)) * ((s j : ℝ) + 1) ^ (-α j)
  let wp : (Fin m → ℕ) → ℝ := fun s ↦
    ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / p j)) * ((s j : ℝ) + 1) ^ α j
  have ha0 : ∀ s, 0 ≤ a s := fun s ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  let F : UnitAddTorus (Fin m) → ℂ := fun x ↦ ∑ s ∈ Λ, (a s : ℂ) • shellPacket s x
  have hF_cont : Continuous F := continuous_shellPacket_sum Λ (fun s ↦ (a s : ℂ))
  have ha_cancel : ∀ s : Fin m → ℕ, a s * wp s = ∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * r j) :=
    fun s ↦ by
      have h := prod_two_rpow_mul_log_rpow_mul s
        (fun j ↦ -(r j + 1 - 1 / p j)) (fun j ↦ 1 - 1 / p j) (-α) α
      simp only [Pi.neg_apply, neg_add_cancel, Real.rpow_zero, mul_one,
        show ∀ j, -(r j + 1 - 1 / p j) + (1 - 1 / p j) = -r j from fun _ ↦ by ring] at h
      simpa only [a, wp, neg_mul, mul_neg] using h
  have hF_besov : eNikolskiiBesovSeqNorm F p α τ₁ θ r ≤ ENNReal.ofReal Cpkt * W := by
    rw [eNikolskiiBesovSeqNorm_def, ← eMixedSeqNorm_const_mul]
    refine eMixedSeqNorm_mono fun s' ↦ ?_
    rw [dyadicBlock_shellPacket_sum]
    by_cases hs' : s' ∈ Λ
    · simp only [hs', ↓reduceIte, Set.indicator_of_mem hs', mul_one,
        eAnisotropicLZNorm_const_smul _ _ hτ₁0, enorm_ofReal_complex (ha0 s')]
      calc ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s' j : ℝ) * r j)) *
            (ENNReal.ofReal (a s') * eAnisotropicLZNorm (shellPacket s') p α τ₁)
          ≤ ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ ((s' j : ℝ) * r j)) *
              (ENNReal.ofReal (a s') * ENNReal.ofReal (Cpkt * wp s')) := by
            gcongr; exact hpkt s' (hΛ_pos s' hs')
        _ = ENNReal.ofReal Cpkt := by
            rw [← ENNReal.ofReal_mul (ha0 s'),
              ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
            congr 1
            have h1 := prod_two_rpow_mul s' r (fun j ↦ -r j)
            simp only [add_neg_cancel, mul_zero, Real.rpow_zero, Finset.prod_const_one,
              mul_neg] at h1
            have h2 := ha_cancel s'; simp only [neg_mul] at h2
            calc _ = Cpkt * ((∏ j : Fin m, (2 : ℝ) ^ ((s' j : ℝ) * r j)) * (a s' * wp s')) := by
                  ring
              _ = Cpkt := by rw [h2, h1, mul_one]
    · simp [hs', eAnisotropicLZNorm_zero p α hτ₁0]
  have hF_lz : eAnisotropicLZNorm F p α τ₁ ≤ ENNReal.ofReal Cemb * W := by
    have hrew : (Set.indicator (Λ : Set _) fun s ↦ ENNReal.ofReal (a s * wp s)) =
        fun s ↦ (∏ j : Fin m, ENNReal.ofReal ((2 : ℝ) ^ (-(s j : ℝ) * r j))) *
          Set.indicator (Λ : Set _) (fun _ ↦ 1) s := funext fun s ↦ by
      by_cases hs : s ∈ Λ
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_one, ha_cancel s,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
      · simp [hs]
    have hCser_le : CserE ≤ ENNReal.ofReal (CserE.toReal + 1) :=
      (ENNReal.ofReal_toReal hCser_lt.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hgap : eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₁ j)) (fun s ↦
        (∏ j : Fin m, ENNReal.ofReal ((2 : ℝ) ^ (-(s j : ℝ) * r j))) *
          Set.indicator (Λ : Set _) (fun _ ↦ 1) s) ≤ CserE * W := by
      refine (eMixedSeqNorm_mul_le_dualGap
        (fun j ↦ ⟨ENNReal.ofReal_pos.2 (hτ₁0 j), ENNReal.ofReal_lt_top⟩) hθ _ _).trans_eq ?_
      rw [eMixedSeqNorm_prod_fn ε₁ (fun j k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * r j)))]
    calc eAnisotropicLZNorm F p α τ₁
        ≤ ENNReal.ofReal Cemb0 * (CserE * W) :=
          (hemb0 Λ a hΛ_pos fun s _ ↦ ha0 s).trans (by rw [hrew]; exact mul_le_mul_right hgap _)
      _ ≤ ENNReal.ofReal Cemb0 * (ENNReal.ofReal (CserE.toReal + 1) * W) := by gcongr
      _ = ENNReal.ofReal Cemb * W := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCemb0.le]
  let Sscale : ℝ := Mconst * W.toReal
  have hSscale : 0 < Sscale := mul_pos hMconst (ENNReal.toReal_pos hW_ne0 hW_lt.ne)
  have hSscale_eq : ENNReal.ofReal Sscale = ENNReal.ofReal Mconst * W := by
    rw [ENNReal.ofReal_mul hMconst.le, ENNReal.ofReal_toReal hW_lt.ne]
  let Fnorm : UnitAddTorus (Fin m) → ℂ := ((Sscale⁻¹ : ℝ) : ℂ) • F
  have hFnorm_mem : Fnorm ∈ nikolskiiBesovClass p α τ₁ θ r := by
    have hsum_bd :
        eAnisotropicLZNorm Fnorm p α τ₁ + eNikolskiiBesovSeqNorm Fnorm p α τ₁ θ r ≤ 1 := by
      rw [eAnisotropicLZNorm_const_smul _ _ hτ₁0, eNikolskiiBesovSeqNorm_const_smul _ _ hτ₁0,
        enorm_ofReal_complex (by positivity), ENNReal.ofReal_inv_of_pos hSscale, hSscale_eq,
        ← mul_add]
      refine (mul_le_mul_right (add_le_add hF_lz hF_besov) _).trans_eq ?_
      rw [← add_mul, ← ENNReal.ofReal_add hCemb.le hCpkt.le, add_comm Cemb Cpkt]
      exact ENNReal.inv_mul_cancel (mul_ne_zero (ENNReal.ofReal_pos.2 hMconst).ne' hW_ne0)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_lt).ne
    rw [mem_nikolskiiBesovClass, memNikolskiiBesovClass_iff, memZeroMeanAnisotropicLZ_iff,
      memAnisotropicLZ_iff]
    exact ⟨⟨⟨(continuous_const.smul hF_cont).aestronglyMeasurable,
      (le_self_add.trans hsum_bd).trans_lt ENNReal.one_lt_top⟩,
      hasCoordZeroMean_const_smul _ (hasCoordZeroMean_shellPacket_sum Λ (fun s ↦ (a s : ℂ)))⟩,
      hsum_bd⟩
  let τ₂E : Fin m → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (τ₂ j)
  let u : (Fin m → ℕ) → ℝ≥0∞ := Set.indicator (Λ : Set _) fun s ↦
    ENNReal.ofReal (∏ j : Fin m,
      (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s j : ℝ) + 1) ^ (β j - α j))
  obtain ⟨v, hv_supp, hv_fin, hv_norm, hv_pair⟩ :=
    exists_dual_eMixedSeqNorm hτ₂ Λ (u := u) (fun s hs ↦ Set.indicator_of_notMem hs _)
      (fun s hs ↦ by dsimp [u]; rw [Set.indicator_of_mem hs]; exact ENNReal.ofReal_lt_top)
  let b : (Fin m → ℕ) → ℝ := fun s ↦
    (v s).toReal * ∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) / q j) * ((s j : ℝ) + 1) ^ (β j)
  have hb0 : ∀ s, 0 ≤ b s := fun s ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
  let G : UnitAddTorus (Fin m) → ℂ := fun x ↦ ∑ s ∈ Λ, (b s : ℂ) • shellPacket s x
  have hG_cont : Continuous G := continuous_shellPacket_sum Λ (fun s ↦ (b s : ℂ))
  have hG_norm : eAnisotropicLZNorm G q' (-β) τ₂' ≤ ENNReal.ofReal Cdual := by
    have hrewG : (Set.indicator (Λ : Set _) fun s ↦
        ENNReal.ofReal (b s * ∏ j : Fin m,
          (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q' j)) * ((s j : ℝ) + 1) ^ (-β) j)) = v :=
      funext fun s ↦ by
        by_cases hs : s ∈ Λ
        · rw [Set.indicator_of_mem hs, ← ENNReal.ofReal_toReal (hv_fin s hs).ne]
          congr 1; dsimp [b]; rw [mul_assoc]
          have hprod1 :
              (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) / q j) * ((s j : ℝ) + 1) ^ β j) *
                (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q' j)) *
                  ((s j : ℝ) + 1) ^ (-β j)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun j _ ↦ ?_
            have hexp : -(s j : ℝ) / q j + (s j : ℝ) * (1 - 1 / q' j) = 0 := by
              dsimp [q']; field_simp [(zero_lt_one.trans (hq j)).ne', (sub_pos.2 (hq j)).ne']; ring
            rw [mul_mul_mul_comm, ← Real.rpow_add two_pos, hexp, Real.rpow_zero,
              ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
          rw [hprod1, mul_one]
        · rw [Set.indicator_of_notMem hs, hv_supp s hs]
    exact ((hdual Λ b hΛ_pos fun s _ ↦ hb0 s).trans_eq (by rw [hrewG])).trans
      ((mul_le_mul_right hv_norm _).trans_eq (mul_one _))
  have hpair_F : ∫ x : UnitAddTorus (Fin m), F x * conj (G x) =
      ((∑ s ∈ Λ, (u s).toReal * (v s).toReal : ℝ) : ℂ) := by
    rw [integral_mul_conj_shellPacket_sum hF_cont Λ b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcoeff_F : ∀ k ∈ dyadicShell s, UnitAddTorus.mFourierCoeff F k = (a s : ℂ) := fun k hk ↦ by
      rw [mFourierCoeff_shellPacket_sum, Finset.sum_eq_single s (fun s' _ hne ↦ by
        simp [Finset.disjoint_left.1 (disjoint_dyadicShell hne.symm) hk]) (fun h ↦ absurd hs h)]
      simp [hk]
    rw [Finset.sum_congr rfl hcoeff_F, Finset.sum_const, nsmul_eq_mul,
      card_dyadicShell (hΛ_pos s hs)]
    push_cast
    rw [show (u s).toReal = ∏ j : Fin m,
        (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s j : ℝ) + 1) ^ (β j - α j) by
      dsimp [u]; rw [Set.indicator_of_mem hs,
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by positivity)]]
    have hreal_eq : b s * ((∏ j : Fin m, (2 : ℝ) ^ (s j)) * a s) =
        (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) *
          ((s j : ℝ) + 1) ^ (β j - α j)) * (v s).toReal := by
      dsimp [b, a]; rw [mul_assoc (v s).toReal, mul_comm (v s).toReal]
      congr 1; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (2 : ℝ) (s j), show (2 : ℝ) ^ (-(s j : ℝ) / q j) *
          ((s j : ℝ) + 1) ^ β j * ((2 : ℝ) ^ (s j : ℝ) *
            ((2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 - 1 / p j)) * ((s j : ℝ) + 1) ^ (-α j))) =
          ((2 : ℝ) ^ (-(s j : ℝ) / q j) * (2 : ℝ) ^ (s j : ℝ) *
            (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 - 1 / p j))) *
          (((s j : ℝ) + 1) ^ β j * ((s j : ℝ) + 1) ^ (-α j)) by ring,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add (by positivity)]
      congr 2; ring
    exact_mod_cast hreal_eq
  have hlower_F : ∀ P : UnitAddTorus (Fin m) → ℂ,
      IsTrigPolySupportedIn (stepHyperbolicCross γ' n) P →
      eMixedSeqNorm τ₂E u ≤
        ENNReal.ofReal Cdual * eAnisotropicLZNorm (F - P) q β τ₂ := fun P hP ↦ by
    have hG_conj : Continuous (fun x ↦ conj (G x)) := Complex.continuous_conj.comp hG_cont
    have hpair_P : ∫ x : UnitAddTorus (Fin m), P x * conj (G x) = 0 := by
      rw [integral_mul_conj_shellPacket_sum hP.continuous Λ b]
      refine Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.sum_eq_zero fun k hk ↦ hP.mFourierCoeff_eq_zero_of_not_mem
          (Set.disjoint_left.1 (disjoint_dyadicShell_stepHyperbolicCross (hΛ_comp s hs)) hk),
          mul_zero]
    have hint_sub : ∫ x : UnitAddTorus (Fin m), (F x - P x) * conj (G x) =
        ((∑ s ∈ Λ, (u s).toReal * (v s).toReal : ℝ) : ℂ) := by
      simp_rw [sub_mul]
      rw [integral_sub
        (integrable_of_continuous (hF_cont.mul hG_conj) : Integrable (fun x ↦ F x * conj (G x)) _)
        (integrable_of_continuous (hP.continuous.mul hG_conj) :
          Integrable (fun x ↦ P x * conj (G x)) _), hpair_F, hpair_P, sub_zero]
    have hlhs_eq : ‖∫ x : UnitAddTorus (Fin m), (F x - P x) * conj (G x)‖ₑ =
        eMixedSeqNorm τ₂E u := by
      have hnn : ∀ s ∈ Λ, 0 ≤ (u s).toReal * (v s).toReal := fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [hint_sub, enorm_ofReal_complex (Finset.sum_nonneg hnn),
        ENNReal.ofReal_sum_of_nonneg hnn, ← hv_pair]
      refine Finset.sum_congr rfl fun s hs ↦ by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by
            dsimp [u]; rw [Set.indicator_of_mem hs]; exact ENNReal.ofReal_ne_top),
          ENNReal.ofReal_toReal (hv_fin s hs).ne]
    calc eMixedSeqNorm τ₂E u
        = ‖∫ x : UnitAddTorus (Fin m), (F x - P x) * conj (G x)‖ₑ := hlhs_eq.symm
      _ ≤ ∫⁻ x : UnitAddTorus (Fin m), ‖(F - P) x‖ₑ * ‖G x‖ₑ :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq
            (lintegral_congr fun x ↦ by rw [eNorm_mul, enorm_conj_complex]; rfl)
      _ ≤ eAnisotropicLZNorm (F - P) q β τ₂ * eAnisotropicLZNorm G q' (-β) τ₂' :=
          lintegral_enorm_mul_le_eAnisotropicLZNorm_mul
            (hF_cont.sub hP.continuous).aestronglyMeasurable hG_cont.aestronglyMeasurable hq hτ₂ β
      _ ≤ ENNReal.ofReal Cdual * eAnisotropicLZNorm (F - P) q β τ₂ :=
          (mul_le_mul_right hG_norm _).trans_eq (mul_comm _ _)
  have hbest : ENNReal.ofReal (Cdual * Mconst)⁻¹ * eMixedSeqNorm τ₂E u / W ≤
      eBestTrigApprox γ' n Fnorm q β τ₂ := by
    rw [eBestTrigApprox_def]
    refine le_iInf₂ fun P hP ↦
      (ENNReal.div_le_iff_le_mul (Or.inl hW_ne0) (Or.inl hW_lt.ne)).2 ?_
    have hdiff : F - ((Sscale : ℝ) : ℂ) • P = ((Sscale : ℝ) : ℂ) • (Fnorm - P) := by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, Fnorm, smul_sub, smul_smul]
      rw [show ((Sscale : ℝ) : ℂ) * ((Sscale⁻¹ : ℝ) : ℂ) = 1 from by
        exact_mod_cast mul_inv_cancel₀ hSscale.ne', one_smul]
    have h1 := hlower_F (((Sscale : ℝ) : ℂ) • P) (hP.smul _)
    rw [hdiff, eAnisotropicLZNorm_const_smul _ _ hτ₂0, enorm_ofReal_complex hSscale.le,
      hSscale_eq] at h1
    have h2 : eMixedSeqNorm τ₂E u ≤
        ENNReal.ofReal (Cdual * Mconst) * (eAnisotropicLZNorm (Fnorm - P) q β τ₂ * W) :=
      h1.trans_eq (by rw [ENNReal.ofReal_mul hCdual.le]; ring)
    exact (mul_le_mul_right h2 _).trans_eq (by
      rw [← mul_assoc, ENNReal.ofReal_inv_of_pos (mul_pos hCdual hMconst),
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (mul_pos hCdual hMconst)).ne'
          ENNReal.ofReal_ne_top, one_mul])
  exact ((ENNReal.div_mul_cancel hW_ne0 hW_lt.ne).symm.trans_le
    (mul_le_mul_left hbest W)).trans
    (mul_le_mul_left (eBestTrigApprox_le_eClassBestTrigApprox hFnorm_mem) W)

end DualLowerBound

end Papers.arxiv_2106_07188
