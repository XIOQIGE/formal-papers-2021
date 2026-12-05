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

public import Papers.arxiv_2106_07188.MixedSequenceSpace
public import Papers.arxiv_2106_07188.NikolskiiInequality

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.arxiv_2106_07188.DiscreteSums

/-!
# Dyadic Discretization and Anisotropic Lorentz–Zygmund Embedding

This module establishes the dyadic discretization of the anisotropic Lorentz–Zygmund norm
`L*_{q̄, β̄, τ̄}(𝕋^m)` and the anisotropic Hardy–Littlewood–Paley–Nikol'skii dyadic embedding from
`L*_{p̄, ᾱ, τ̄₁}(𝕋^m)` into `L*_{q̄, β̄, τ̄₂}(𝕋^m)` via the multivariate Nikol'skii inequality and
the separable mixed-norm Schur test, under standard Lean axioms.

## Main declarations

* Dyadic discretization: `eLZProfileNorm1D_le_dyadic_eSeqNorm1D`,
  `eIteratedLZProfileNorm_le_dyadic_eMixedSeqNorm`, `eAnisotropicLZNorm_le_dyadic_eMixedSeqNorm`.
* Anisotropic dyadic embedding: `eAnisotropicLZNorm_tsum_dyadic_le`,
  `eAnisotropicLZNorm_shellPacket_le_asymp`, `eAnisotropicLZNorm_shellPacket_sum_le`.

## Source correspondence

Corresponds to the anisotropic Lorentz–Zygmund embedding mechanism underlying relation `(68)`
(Section 2, lines 1151–1170) of G. Akishev, `arXiv:2106.07188v2`
(`main.tex`).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2106_07188

/-! ### Part 1: Dyadic Discretization of `eIteratedLZProfileNorm` and `eAnisotropicLZNorm` -/

section DyadicDiscretization

private lemma two_rpow_neg_le_one {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ (-x) ≤ 1 := by
  calc (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.2 hx)
    _ = 1 := Real.rpow_zero 2

private lemma Ioc_zero_one_eq_iUnion_dyadic :
    Ioc (0 : ℝ) 1 = ⋃ k : ℕ, Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))) := by
  ext t
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨ht0, ht1⟩
    have hlog_nonpos : Real.logb 2 t ≤ 0 := Real.logb_nonpos one_lt_two ht0.le ht1
    set k : ℕ := ⌊-Real.logb 2 t⌋₊
    have hlo : (k : ℝ) ≤ -Real.logb 2 t := Nat.floor_le (neg_nonneg.2 hlog_nonpos)
    have hhi : -Real.logb 2 t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨k, ?_, ?_⟩
    · rw [← Real.rpow_logb two_pos one_lt_two.ne' ht0]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    · rw [← Real.rpow_logb two_pos one_lt_two.ne' ht0]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rintro ⟨k, hlt, hle⟩
    exact ⟨lt_trans (by positivity) hlt, hle.trans (two_rpow_neg_le_one (Nat.cast_nonneg k))⟩

private lemma lzWeight1D_le_on_dyadicShell (q β τ : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ)))) :
    lzWeight1D q β τ t ≤
      (max 1 ((2 : ℝ) ^ (β * τ)) * max ((2 : ℝ) ^ (-(τ / q - 1))) 1) *
        (((k : ℝ) + 1) ^ (β * τ) * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1))) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have ht1 : t ≤ 1 := ht.2.trans (two_rpow_neg_le_one (Nat.cast_nonneg k))
  have hlog_nonpos : Real.logb 2 t ≤ 0 := Real.logb_nonpos one_lt_two ht0.le ht1
  have hlog_hi : Real.logb 2 t ≤ -(k : ℝ) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 t) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [Real.rpow_logb two_pos one_lt_two.ne' ht0]; exact ht.2
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h1
  have hlog_lo : -((k : ℝ) + 1) < Real.logb 2 t := by
    have h1 : (2 : ℝ) ^ (-((k : ℝ) + 1)) < (2 : ℝ) ^ (Real.logb 2 t) := by
      rw [Real.rpow_logb two_pos one_lt_two.ne' ht0]; exact ht.1
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).1 h1
  have habs_eq : 1 + |Real.logb 2 t| = 1 - Real.logb 2 t := by
    rw [abs_of_nonpos hlog_nonpos, sub_eq_add_neg]
  have hlog_bd : (1 + |Real.logb 2 t|) ^ (β * τ) ≤
      max 1 ((2 : ℝ) ^ (β * τ)) * ((k : ℝ) + 1) ^ (β * τ) := by
    have hb := (rpow_bounds_of_Icc hk1 (by linarith : (k : ℝ) + 1 ≤ 1 + |Real.logb 2 t|)
      (by linarith : 1 + |Real.logb 2 t| ≤ 2 * ((k : ℝ) + 1)) (β * τ)).2
    rw [Real.mul_rpow two_pos.le hk1.le] at hb
    calc (1 + |Real.logb 2 t|) ^ (β * τ)
        ≤ max (1 * ((k : ℝ) + 1) ^ (β * τ))
            ((2 : ℝ) ^ (β * τ) * ((k : ℝ) + 1) ^ (β * τ)) := by simpa only [one_mul] using hb
      _ = max 1 ((2 : ℝ) ^ (β * τ)) * ((k : ℝ) + 1) ^ (β * τ) :=
          (max_mul_of_nonneg _ _ (by positivity)).symm
  have ht_bd : t ^ (τ / q - 1) ≤
      max ((2 : ℝ) ^ (-(τ / q - 1))) 1 * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) := by
    have hb := (rpow_bounds_of_Icc (by positivity) ht.1.le ht.2 (τ / q - 1)).2
    have hpow_lo : ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ (τ / q - 1) =
        (2 : ℝ) ^ (-(τ / q - 1)) * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) := by
      rw [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
    have hpow_hi : ((2 : ℝ) ^ (-(k : ℝ))) ^ (τ / q - 1) =
        1 * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) := by
      rw [← Real.rpow_mul two_pos.le, one_mul]
    rwa [hpow_lo, hpow_hi, ← max_mul_of_nonneg _ _ (by positivity)] at hb
  rw [lzWeight1D_def]
  calc (1 + |Real.logb 2 t|) ^ (β * τ) * t ^ (τ / q - 1)
      ≤ (max 1 ((2 : ℝ) ^ (β * τ)) * ((k : ℝ) + 1) ^ (β * τ)) *
          (max ((2 : ℝ) ^ (-(τ / q - 1))) 1 * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1))) :=
        mul_le_mul hlog_bd ht_bd (by positivity) (by positivity)
    _ = (max 1 ((2 : ℝ) ^ (β * τ)) * max ((2 : ℝ) ^ (-(τ / q - 1))) 1) *
          (((k : ℝ) + 1) ^ (β * τ) * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1))) := by ring

/-- Dyadic discretization upper bound for the univariate Lorentz–Zygmund profile norm on
antitone nonnegative functions on `(0, 1]`. -/
theorem eLZProfileNorm1D_le_dyadic_eSeqNorm1D (q β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∀ g : ℝ → ℝ≥0∞, AntitoneOn g (Ioc (0 : ℝ) 1) →
      eLZProfileNorm1D q β τ g ≤
        ENNReal.ofReal C * eSeqNorm1D (ENNReal.ofReal τ) (fun k : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
            g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) := by
  let M : ℝ := max 1 ((2 : ℝ) ^ (β * τ)) * max ((2 : ℝ) ^ (-(τ / q - 1))) 1
  have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨M ^ (1 / τ), Real.rpow_pos_of_pos hM _, fun g hg ↦ ?_⟩
  rw [eLZProfileNorm1D_def, eSeqNorm1D_ofReal_eq_tsum hτ]
  have hshell : ∀ k : ℕ,
      ∫⁻ t in Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
        g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t) ≤
      ENNReal.ofReal M *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
          g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) ^ τ := fun k ↦ by
    have hk_mem : (2 : ℝ) ^ (-((k : ℝ) + 1)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, two_rpow_neg_le_one (by positivity)⟩
    have hpt : ∀ t ∈ Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
        g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t) ≤
          g ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ τ *
            ENNReal.ofReal (M * (((k : ℝ) + 1) ^ (β * τ) *
              (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)))) := fun t ht ↦ by
      have ht_mem : t ∈ Ioc (0 : ℝ) 1 := by
        rw [Ioc_zero_one_eq_iUnion_dyadic]; exact mem_iUnion.2 ⟨k, ht⟩
      exact mul_le_mul' (ENNReal.rpow_le_rpow (hg hk_mem ht_mem ht.1.le) hτ.le)
        (ENNReal.ofReal_le_ofReal (lzWeight1D_le_on_dyadicShell q β τ k ht))
    calc ∫⁻ t in Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
            g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t)
        ≤ ∫⁻ _t in Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
            g ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ τ *
              ENNReal.ofReal (M * (((k : ℝ) + 1) ^ (β * τ) *
                (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)))) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = g ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ τ *
            ENNReal.ofReal (M * (((k : ℝ) + 1) ^ (β * τ) *
              (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)) - (2 : ℝ) ^ (-((k : ℝ) + 1))) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ g ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ τ *
            ENNReal.ofReal (M * (((k : ℝ) + 1) ^ (β * τ) *
              (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) := by
          gcongr; linarith [Real.rpow_pos_of_pos two_pos (-((k : ℝ) + 1))]
      _ = ENNReal.ofReal M *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
              g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) ^ τ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hτ.le, mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_comm (g _ ^ τ),
            ← mul_assoc (ENNReal.ofReal M), ← ENNReal.ofReal_mul hM.le]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_mul (by positivity)]
          have hpow : (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) * (2 : ℝ) ^ (-(k : ℝ)) =
              (2 : ℝ) ^ (-(k : ℝ) / q * τ) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc M * (((k : ℝ) + 1) ^ (β * τ) * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1))) *
                (2 : ℝ) ^ (-(k : ℝ))
              = M * (((2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) * (2 : ℝ) ^ (-(k : ℝ))) *
                  ((k : ℝ) + 1) ^ (β * τ)) := by ring
            _ = M * ((2 : ℝ) ^ (-(k : ℝ) / q * τ) * ((k : ℝ) + 1) ^ (β * τ)) := by rw [hpow]
  have htot :
      ∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t) ≤
        ENNReal.ofReal M * ∑' k : ℕ,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
            g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) ^ τ := by
    rw [Ioc_zero_one_eq_iUnion_dyadic]
    exact (lintegral_iUnion_le _ _).trans
      ((tsum_le_tsum hshell).trans_eq ENNReal.tsum_mul_left)
  calc (∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t)) ^ (1 / τ)
      ≤ (ENNReal.ofReal M * ∑' k : ℕ,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
            g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) ^ τ) ^ (1 / τ) :=
        ENNReal.rpow_le_rpow htot (by positivity)
    _ = ENNReal.ofReal (M ^ (1 / τ)) *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / q) * ((k : ℝ) + 1) ^ β) *
          g ((2 : ℝ) ^ (-((k : ℝ) + 1)))) ^ τ) ^ (1 / τ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hM]

/-- Dyadic discretization upper bound for the iterated anisotropic Lorentz–Zygmund profile norm
on coordinatewise antitone functions on `(0, 1]^m`. -/
theorem eIteratedLZProfileNorm_le_dyadic_eMixedSeqNorm {m : ℕ} (q β : Fin m → ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    ∃ C > 0, ∀ g : (Fin m → ℝ) → ℝ≥0∞,
      (∀ t₁ ∈ Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
       ∀ t₂ ∈ Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
       (∀ j, t₁ j ≤ t₂ j) → g t₂ ≤ g t₁) →
      eIteratedLZProfileNorm q β τ g ≤
        ENNReal.ofReal C * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) (fun k : Fin m → ℕ ↦
          ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
            g (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1)))) := by
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun g _ ↦ ?_⟩
    rw [eIteratedLZProfileNorm_zero_dim, eMixedSeqNorm_fin_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul]
    exact le_of_eq (congrArg g (Subsingleton.elim _ _))
  | succ m ih =>
    obtain ⟨Cinit, hCinit, hih⟩ :=
      ih (Fin.init q) (Fin.init β) (fun j ↦ hτ j.castSucc)
    obtain ⟨Clast, hClast, h1d⟩ :=
      eLZProfileNorm1D_le_dyadic_eSeqNorm1D (q (Fin.last m)) (β (Fin.last m)) (hτ (Fin.last m))
    refine ⟨Clast * Cinit, mul_pos hClast hCinit, fun g hg ↦ ?_⟩
    let G : ℝ → ℝ≥0∞ := fun tLast ↦
      eIteratedLZProfileNorm (Fin.init q) (Fin.init β) (Fin.init τ)
        fun tInit ↦ g (Fin.snoc tInit tLast)
    have hG_anti : AntitoneOn G (Ioc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ hle ↦
      eIteratedLZProfileNorm_mono _ _ (fun j ↦ (hτ j.castSucc).le) fun tInit htInit ↦
        hg (Fin.snoc tInit t₁)
          (fun j _ ↦ Fin.lastCases (by simpa using ht₁) (fun i ↦ by simpa using htInit i trivial) j)
          (Fin.snoc tInit t₂)
          (fun j _ ↦ Fin.lastCases (by simpa using ht₂) (fun i ↦ by simpa using htInit i trivial) j)
          (fun j ↦ Fin.lastCases (by simpa using hle) (fun i ↦ by simp) j)
    have hstep1 := h1d G hG_anti
    have hstep2 : ∀ kLast : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(kLast : ℝ) / q (Fin.last m)) *
          ((kLast : ℝ) + 1) ^ β (Fin.last m)) * G ((2 : ℝ) ^ (-((kLast : ℝ) + 1))) ≤
        ENNReal.ofReal Cinit * eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init τ j))
          (fun kInit ↦
            ENNReal.ofReal (∏ j : Fin (m + 1),
              (2 : ℝ) ^ (-((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) / q j) *
                (((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1) ^ β j) *
            g (fun j ↦ (2 : ℝ) ^
              (-(((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1)))) := fun kLast ↦ by
      have hkLast_mem : (2 : ℝ) ^ (-((kLast : ℝ) + 1)) ∈ Ioc (0 : ℝ) 1 :=
        ⟨by positivity, two_rpow_neg_le_one (by positivity)⟩
      have hslice_anti :
          ∀ t₁ ∈ Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
          ∀ t₂ ∈ Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
          (∀ j, t₁ j ≤ t₂ j) →
          g (Fin.snoc t₂ ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))) ≤
            g (Fin.snoc t₁ ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))) := fun t₁ ht₁ t₂ ht₂ hle ↦
        hg _ (fun j _ ↦ Fin.lastCases (by simpa using hkLast_mem)
            (fun i ↦ by simpa using ht₁ i trivial) j)
          _ (fun j _ ↦ Fin.lastCases (by simpa using hkLast_mem)
            (fun i ↦ by simpa using ht₂ i trivial) j)
          (fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using hle i) j)
      have hG_bd :=
        hih (fun tInit ↦ g (Fin.snoc tInit ((2 : ℝ) ^ (-((kLast : ℝ) + 1))))) hslice_anti
      set wLast : ℝ := (2 : ℝ) ^ (-(kLast : ℝ) / q (Fin.last m)) *
        ((kLast : ℝ) + 1) ^ β (Fin.last m)
      calc ENNReal.ofReal wLast * G ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))
          ≤ ENNReal.ofReal wLast * (ENNReal.ofReal Cinit *
              eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init τ j)) (fun kInit ↦
                ENNReal.ofReal (∏ j : Fin m,
                  (2 : ℝ) ^ (-(kInit j : ℝ) / Fin.init q j) *
                    ((kInit j : ℝ) + 1) ^ Fin.init β j) *
                g (Fin.snoc (fun j ↦ (2 : ℝ) ^ (-((kInit j : ℝ) + 1)))
                  ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))))) := mul_le_mul_right hG_bd _
        _ = ENNReal.ofReal Cinit *
              eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init τ j)) (fun kInit ↦
                ENNReal.ofReal wLast *
                  (ENNReal.ofReal (∏ j : Fin m,
                    (2 : ℝ) ^ (-(kInit j : ℝ) / Fin.init q j) *
                      ((kInit j : ℝ) + 1) ^ Fin.init β j) *
                  g (Fin.snoc (fun j ↦ (2 : ℝ) ^ (-((kInit j : ℝ) + 1)))
                    ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))))) := by
            rw [mul_left_comm, ← eMixedSeqNorm_const_mul]
        _ = ENNReal.ofReal Cinit * eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init τ j))
              (fun kInit ↦
                ENNReal.ofReal (∏ j : Fin (m + 1),
                  (2 : ℝ) ^ (-((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) / q j) *
                    (((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1) ^ β j) *
                g (fun j ↦ (2 : ℝ) ^
                  (-(((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1)))) := by
            congr 1; refine congrArg (eMixedSeqNorm _) (funext fun kInit ↦ ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            · congr 1
              rw [Fin.prod_univ_castSucc, mul_comm wLast]
              congr 1
              · refine Finset.prod_congr rfl fun j _ ↦ ?_
                simp only [Fin.snoc_castSucc, Fin.init]
              · simp [wLast]
            · congr 1; ext j
              refine Fin.lastCases ?_ ?_ j <;> simp
    rw [eIteratedLZProfileNorm_succ, eMixedSeqNorm_succ]
    calc eLZProfileNorm1D (q (Fin.last m)) (β (Fin.last m)) (τ (Fin.last m)) G
        ≤ ENNReal.ofReal Clast * eSeqNorm1D (ENNReal.ofReal (τ (Fin.last m)))
            (fun kLast ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(kLast : ℝ) / q (Fin.last m)) *
              ((kLast : ℝ) + 1) ^ β (Fin.last m)) * G ((2 : ℝ) ^ (-((kLast : ℝ) + 1)))) := hstep1
      _ ≤ ENNReal.ofReal Clast * eSeqNorm1D (ENNReal.ofReal (τ (Fin.last m)))
            (fun kLast ↦ ENNReal.ofReal Cinit *
              eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init τ j)) (fun kInit ↦
                ENNReal.ofReal (∏ j : Fin (m + 1),
                  (2 : ℝ) ^ (-((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) / q j) *
                    (((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1) ^ β j) *
                g (fun j ↦ (2 : ℝ) ^
                  (-(((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1))))) := by
          gcongr; exact eSeqNorm1D_mono hstep2
      _ = ENNReal.ofReal (Clast * Cinit) *
            eSeqNorm1D (ENNReal.ofReal (τ (Fin.last m))) (fun kLast ↦
              eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j)) (fun kInit ↦
                ENNReal.ofReal (∏ j : Fin (m + 1),
                  (2 : ℝ) ^ (-((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) / q j) *
                    (((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1) ^ β j) *
                g (fun j ↦ (2 : ℝ) ^
                  (-(((Fin.snoc (α := fun _ ↦ ℕ) kInit kLast j : ℕ) : ℝ) + 1))))) := by
          rw [eSeqNorm1D_const_mul, ← mul_assoc, ← ENNReal.ofReal_mul hClast.le]; rfl

/-- Dyadic discretization upper bound for `eAnisotropicLZNorm`. -/
theorem eAnisotropicLZNorm_le_dyadic_eMixedSeqNorm {m : ℕ} (q β : Fin m → ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    ∃ C > 0, ∀ f : UnitAddTorus (Fin m) → ℂ,
      eAnisotropicLZNorm f q β τ ≤
        ENNReal.ofReal C * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) (fun k : Fin m → ℕ ↦
          ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
            iteratedRearrangement (‖f ·‖ₑ) (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1)))) := by
  obtain ⟨C, hC, hbd⟩ := eIteratedLZProfileNorm_le_dyadic_eMixedSeqNorm q β hτ
  exact ⟨C, hC, fun f ↦ by
    rw [eAnisotropicLZNorm_def]
    exact hbd (iteratedRearrangement (‖f ·‖ₑ)) fun _ _ _ _ hle ↦
      iteratedRearrangement_antitone _ hle⟩

end DyadicDiscretization

/-! ### Part 2: Anisotropic Hardy–Littlewood–Paley–Nikol'skii Dyadic Embedding -/

section AnisotropicEmbedding

private lemma eIteratedMixedLpNorm_tsum_countable_le {m : ℕ} {ι : Type*} [Countable ι]
    {r : Fin m → ℝ} (hr : ∀ j, 1 ≤ r j) {F : ι → UnitAddTorus (Fin m) → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) :
    eIteratedMixedLpNorm r (fun x ↦ ∑' i, F i x) ≤ ∑' i, eIteratedMixedLpNorm r (F i) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let G : ℕ → UnitAddTorus (Fin m) → ℝ≥0∞ :=
    fun n x ↦ if h : ∃ i, e i = n then F h.choose x else 0
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦ by
    dsimp [G]; split_ifs with h
    · exact hF h.choose
    · exact measurable_const
  have hG_eq : ∀ i, G (e i) = F i := fun i ↦ by
    ext x; dsimp [G]
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte, he hex.choose_spec]
  have hG_zero : ∀ n, n ∉ Set.range e → G n = 0 := fun n hn ↦ by
    ext x; dsimp [G]
    have hnot : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ ↦ hn ⟨i, hi⟩
    simp only [hnot, ↓reduceDIte]
  have hfn_eq : (fun x ↦ ∑' i, F i x) = fun x ↦ ∑' n : ℕ, G n x := by
    ext x; symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1) (fun a b h ↦ Subtype.ext (he h)) ?_ ?_
    · intro n hn
      have hmem : n ∈ Set.range e := by
        by_contra hnot
        exact hn (by dsimp only; rw [hG_zero n hnot]; rfl)
      rcases hmem with ⟨i, rfl⟩
      refine ⟨⟨i, fun h0 ↦ hn (by dsimp only; rw [hG_eq i]; exact h0)⟩, rfl⟩
    · intro i; exact congrFun (hG_eq i.1) x
  have hr0 : ∀ j, 0 < r j := fun j ↦ zero_lt_one.trans_le (hr j)
  have hnorm_eq : ∑' n : ℕ, eIteratedMixedLpNorm r (G n) = ∑' i, eIteratedMixedLpNorm r (F i) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1) (fun a b h ↦ Subtype.ext (he h)) ?_ ?_
    · intro n hn
      have hmem : n ∈ Set.range e := by
        by_contra hnot
        exact hn (by dsimp only; rw [hG_zero n hnot, eIteratedMixedLpNorm_zero hr0])
      rcases hmem with ⟨i, rfl⟩
      refine ⟨⟨i, fun h0 ↦ hn (by dsimp only; rw [hG_eq i]; exact h0)⟩, rfl⟩
    · intro i; exact congrArg (eIteratedMixedLpNorm r) (hG_eq i.1)
  rw [hfn_eq, ← hnorm_eq]
  exact eIteratedMixedLpNorm_tsum_le hr hG_meas

private lemma eMixedSeqNorm_add_le {m : ℕ} {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 1 ≤ θ j)
    (a b : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ a s + b s) ≤ eMixedSeqNorm θ a + eMixedSeqNorm θ b := by
  let F : ℕ → (Fin m → ℕ) → ℝ≥0∞ := fun n ↦ match n with | 0 => a | 1 => b | _ + 2 => 0
  have hsum : (fun s ↦ ∑' n, F n s) = fun s ↦ a s + b s := funext fun s ↦ by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [F]
    · intro n hn
      rcases n with _ | _ | n
      · exact absurd (by simp) hn
      · exact absurd (by simp) hn
      · rfl
  have hrhs : ∑' n, eMixedSeqNorm θ (F n) = eMixedSeqNorm θ a + eMixedSeqNorm θ b := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [F]
    · intro n hn
      rcases n with _ | _ | n
      · exact absurd (by simp) hn
      · exact absurd (by simp) hn
      · exact eMixedSeqNorm_zero θ
  simpa only [hsum, hrhs] using eMixedSeqNorm_tsum_le hθ F

private lemma eMixedSeqNorm_finset_sum_le {m : ℕ} {ι : Type*} {θ : Fin m → ℝ≥0∞}
    (hθ : ∀ j, 1 ≤ θ j) (S : Finset ι) (F : ι → (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ ∑ i ∈ S, F i s) ≤ ∑ i ∈ S, eMixedSeqNorm θ (F i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [eMixedSeqNorm_zero']
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (eMixedSeqNorm_add_le hθ (F a) (fun s ↦ ∑ i ∈ S, F i s)).trans
      (add_le_add_right ih _)

private lemma div_add_one_rpow_le {k s : ℕ} (hsk : s ≤ k) (β : ℝ) :
    (((k : ℝ) + 1) / ((s : ℝ) + 1)) ^ β ≤ (((k - s : ℕ) : ℝ) + 1) ^ max β 0 := by
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hks : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hsk
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / ((s : ℝ) + 1) := (one_le_div hs1).2 (by linarith)
  have h2 : ((k : ℝ) + 1) / ((s : ℝ) + 1) ≤ ((k - s : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hs1, Nat.cast_sub hsk]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  rcases le_or_gt 0 β with hβ | hβ
  · rw [max_eq_left hβ]; exact Real.rpow_le_rpow (by positivity) h2 hβ
  · rw [max_eq_right hβ.le, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 hβ.le

private lemma schur_row_col_le_diff {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    let a : ℕ → ℝ≥0∞ := fun d ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δ) * ((d : ℝ) + 1) ^ r)
    (∑' d : ℕ, a d) < ∞ ∧
    (∀ k : ℕ, (∑' s : ℕ, if s ≤ k then a (k - s) else 0) ≤ ∑' d : ℕ, a d) ∧
    (∀ s : ℕ, (∑' k : ℕ, if s ≤ k then a (k - s) else 0) ≤ ∑' d : ℕ, a d) ∧
    (∀ k : ℕ, (∑' s : ℕ, if k < s then a (s - k) else 0) ≤ ∑' d : ℕ, a d) ∧
    (∀ s : ℕ, (∑' k : ℕ, if k < s then a (s - k) else 0) ≤ ∑' d : ℕ, a d) := by
  intro a
  have hsum : Summable fun d : ℕ ↦ (2 : ℝ) ^ (-(d : ℝ) * δ) * ((d : ℝ) + 1) ^ r :=
    summable_two_rpow_neg_mul_rpow hδ r
  have ha_lt : (∑' d : ℕ, a d) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hrow_le : ∀ k : ℕ, (∑' s : ℕ, if s ≤ k then a (k - s) else 0) ≤ ∑' d : ℕ, a d := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun s hs ↦ by
      rw [Finset.mem_range, not_lt] at hs; simp [show ¬ s ≤ k by omega])]
    calc ∑ s ∈ Finset.range (k + 1), (if s ≤ k then a (k - s) else 0)
        = ∑ s ∈ Finset.range (k + 1), a (k - s) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)]
      _ = ∑ d ∈ Finset.range (k + 1), a d := Finset.sum_range_reflect a (k + 1)
      _ ≤ ∑' d : ℕ, a d := sum_le_tsum _
  have hcol_le : ∀ s : ℕ, (∑' k : ℕ, if s ≤ k then a (k - s) else 0) ≤ ∑' d : ℕ, a d := fun s ↦ by
    refine le_of_eq ?_
    refine tsum_eq_tsum_of_ne_zero_bij (fun d ↦ s + d.1)
      (fun x y h ↦ Subtype.ext (Nat.add_left_cancel h)) ?_ ?_
    · intro k hk
      have hsk : s ≤ k := by by_contra h; exact hk (by simp [h])
      refine ⟨⟨k - s, fun h0 ↦ hk (by simp [hsk, h0])⟩, Nat.add_sub_of_le hsk⟩
    · intro d; simp
  refine ⟨ha_lt, hrow_le, hcol_le, fun k ↦ ?_, fun s ↦ ?_⟩
  · exact (tsum_le_tsum fun s ↦ by split_ifs <;> simp_all; omega).trans (hcol_le k)
  · exact (tsum_le_tsum fun k ↦ by split_ifs <;> simp_all; omega).trans (hrow_le s)

/-- **Anisotropic Hardy–Littlewood–Paley–Nikol'skii dyadic embedding**: bounds the anisotropic
Lorentz–Zygmund norm `L*_{q̄, β̄, τ̄₂}(𝕋^m)` of a function dominated a.e. by a dyadic sum of
frequency-localized trigonometric polynomials in terms of the mixed `ℓ_{τ̄₂}` norm of their
weighted `L*_{p̄, ᾱ, τ̄₁}(𝕋^m)` norms. -/
theorem eAnisotropicLZNorm_tsum_dyadic_le {m : ℕ}
    {p q τ₁ τ₂ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j) (α β : Fin m → ℝ) :
    ∃ C > 0, ∀ (g : (Fin m → ℕ) → UnitAddTorus (Fin m) → ℂ)
      (f : UnitAddTorus (Fin m) → ℂ),
      (∀ s, IsTrigPolySupportedIn (freqBox s) (g s)) →
      (∀ᵐ x, ‖f x‖ₑ ≤ ∑' s, ‖g s x‖ₑ) →
      eAnisotropicLZNorm f q β τ₂ ≤
        ENNReal.ofReal C * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) (fun s ↦
          ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
            ((s j : ℝ) + 1) ^ (β j - α j)) *
          eAnisotropicLZNorm (g s) p α τ₁) := by
  classical
  have hq : ∀ j, 1 < q j := fun j ↦ (hp j).trans (hpq j)
  have hp0 : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans (hp j)
  have hq0 : ∀ j, 0 < q j := fun j ↦ zero_lt_one.trans (hq j)
  let rHi : Fin m → ℝ := fun j ↦ 2 * q j
  let rLo : Fin m → ℝ := fun j ↦ 2 * p j * q j / (p j + q j)
  have hrHi_gt : ∀ j, p j < rHi j := fun j ↦ by dsimp [rHi]; linarith [hpq j, hq0 j]
  have hrLo_gt : ∀ j, p j < rLo j := fun j ↦ by
    dsimp [rLo]; rw [lt_div_iff₀ (add_pos (hp0 j) (hq0 j))]; nlinarith [hp0 j, hpq j]
  let rE : Finset (Fin m) → Fin m → ℝ := fun E j ↦ if j ∈ E then rHi j else rLo j
  have hrE_gt : ∀ E j, p j < rE E j := fun E j ↦ by
    dsimp [rE]; split_ifs
    · exact hrHi_gt j
    · exact hrLo_gt j
  have hrE1 : ∀ E j, 1 ≤ rE E j := fun E j ↦ ((hp j).trans (hrE_gt E j)).le
  have hrE0 : ∀ E j, 0 < rE E j := fun E j ↦ zero_lt_one.trans_le (hrE1 E j)
  obtain ⟨Cdisc, hCdisc, hdisc⟩ :=
    eAnisotropicLZNorm_le_dyadic_eMixedSeqNorm q β (fun j ↦ zero_lt_one.trans (hτ₂ j))
  choose Cnik hCnik hnik using
    fun E : Finset (Fin m) ↦ eIteratedMixedLpNorm_trigPoly_le_eAnisotropicLZNorm hp (hrE_gt E) hτ₁ α
  let δHi : Fin m → ℝ := fun j ↦ 1 / (2 * q j)
  let δLo : Fin m → ℝ := fun j ↦ (1 / p j - 1 / q j) / 2
  have hδHi : ∀ j, 0 < δHi j := fun j ↦ by dsimp [δHi]; have := hq0 j; positivity
  have hδLo : ∀ j, 0 < δLo j := fun j ↦
    div_pos (sub_pos.2 (one_div_lt_one_div_of_lt (hp0 j) (hpq j))) two_pos
  let K : Finset (Fin m) → Fin m → ℕ → ℕ → ℝ≥0∞ := fun E j k s ↦
    if j ∈ E then
      if s ≤ k then
        ENNReal.ofReal ((2 : ℝ) ^ (-((k - s : ℕ) : ℝ) * δHi j) *
          (((k - s : ℕ) : ℝ) + 1) ^ max (β j) 0)
      else 0
    else
      if k < s then
        ENNReal.ofReal ((2 : ℝ) ^ (-((s - k : ℕ) : ℝ) * δLo j) *
          (((s - k : ℕ) : ℝ) + 1) ^ max (-β j) 0)
      else 0
  let M : Finset (Fin m) → Fin m → ℝ≥0∞ := fun E j ↦
    if j ∈ E then
      ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δHi j) * ((d : ℝ) + 1) ^ max (β j) 0)
    else
      ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δLo j) * ((d : ℝ) + 1) ^ max (-β j) 0)
  have hM_lt : ∀ E j, M E j < ∞ := fun E j ↦ by
    dsimp [M]; split_ifs
    · exact (schur_row_col_le_diff (hδHi j) (max (β j) 0)).1
    · exact (schur_row_col_le_diff (hδLo j) (max (-β j) 0)).1
  have hK_row : ∀ E j k, ∑' s, K E j k s ≤ M E j := fun E j k ↦ by
    dsimp [K, M]; split_ifs
    · exact (schur_row_col_le_diff (hδHi j) (max (β j) 0)).2.1 k
    · exact (schur_row_col_le_diff (hδLo j) (max (-β j) 0)).2.2.2.1 k
  have hK_col : ∀ E j s, ∑' k, K E j k s ≤ M E j := fun E j s ↦ by
    dsimp [K, M]; split_ifs
    · exact (schur_row_col_le_diff (hδHi j) (max (β j) 0)).2.2.1 s
    · exact (schur_row_col_le_diff (hδLo j) (max (-β j) 0)).2.2.2.2 s
  let CE : Finset (Fin m) → ℝ := fun E ↦
    (∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E * (∏ j : Fin m, M E j).toReal
  have hCE_pos : ∀ E, 0 ≤ CE E := fun E ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hCnik E).le)
      ENNReal.toReal_nonneg
  have hCE_eq : ∀ E, ENNReal.ofReal (CE E) =
      ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
        ∏ j : Fin m, M E j := fun E ↦ by
    have hprod_ne : (∏ j : Fin m, M E j) ≠ ∞ := (ENNReal.prod_lt_top fun j _ ↦ hM_lt E j).ne
    rw [ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hCnik E).le),
      ENNReal.ofReal_toReal hprod_ne]
  let Ctot : ℝ := Cdisc * (1 + ∑ E : Finset (Fin m), CE E)
  have hCtot : 0 < Ctot := mul_pos hCdisc (by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Finset (Fin m))))
      fun E _ ↦ hCE_pos E])
  refine ⟨Ctot, hCtot, fun g f hg hf ↦ ?_⟩
  let u : (Fin m → ℕ) → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (∏ j : Fin m,
      (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) * ((s j : ℝ) + 1) ^ (β j - α j)) *
      eAnisotropicLZNorm (g s) p α τ₁
  have hpointwise : ∀ k : Fin m → ℕ,
      ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
        iteratedRearrangement (‖f ·‖ₑ) (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1))) ≤
      ∑ E : Finset (Fin m),
        ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
          ∑' s : Fin m → ℕ, (∏ j : Fin m, K E j (k j) (s j)) * u s := fun k ↦ by
    let P : Finset (Fin m) → (Fin m → ℕ) → Prop := fun E s ↦ ∀ j, j ∈ E ↔ s j ≤ k j
    let G : Finset (Fin m) → UnitAddTorus (Fin m) → ℝ≥0∞ :=
      fun E x ↦ ∑' s : Fin m → ℕ, if P E s then ‖g s x‖ₑ else 0
    have hG_meas : ∀ E, Measurable (G E) := fun E ↦
      Measurable.tsum fun s ↦ by
        by_cases hPs : P E s
        · simp only [hPs, ↓reduceIte]; exact (hg s).continuous.measurable.eNorm
        · simp only [hPs, ↓reduceIte]; exact measurable_const
    have hsum_G : ∀ x, ∑' s : Fin m → ℕ, ‖g s x‖ₑ = ∑ E : Finset (Fin m), G E x := fun x ↦ by
      calc ∑' s : Fin m → ℕ, ‖g s x‖ₑ
          = ∑' s : Fin m → ℕ, ∑' E : Finset (Fin m), if P E s then ‖g s x‖ₑ else 0 := by
            refine tsum_congr fun s ↦ ?_
            rw [tsum_fintype]
            let Es : Finset (Fin m) := Finset.univ.filter fun j ↦ s j ≤ k j
            have hP_iff : ∀ E : Finset (Fin m), P E s ↔ E = Es := fun E ↦ by
              simp only [P, Es, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
            simp_rw [hP_iff]; simp
        _ = ∑' E : Finset (Fin m), G E x := tsum_comm
        _ = ∑ E : Finset (Fin m), G E x := tsum_fintype _
    let Nsub : ℝ := ((Finset.univ : Finset (Finset (Fin m))).card : ℝ)
    have hcard : Nsub = (2 : ℝ) ^ (m : ℝ) := by
      dsimp [Nsub]
      rw [Fintype.card_finset, Fintype.card_fin]
      simp [Real.rpow_natCast]
    have hrearr :
        iteratedRearrangement (‖f ·‖ₑ) (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1))) ≤
          ∑ E : Finset (Fin m),
            iteratedRearrangement (G E) (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1)) / Nsub) := by
      have hle_ae : (‖f ·‖ₑ) ≤ᵐ[volume] fun x ↦ ∑ E : Finset (Fin m), G E x :=
        hf.mono fun x hx ↦ hx.trans_eq (hsum_G x)
      exact (iteratedRearrangement_mono_ae hle_ae _).trans
        (iteratedRearrangement_finset_sum_le Finset.univ G _ fun _ ↦ by positivity)
    refine (mul_le_mul_right hrearr _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun E _ ↦ ?_
    have ht_pos : ∀ j, 0 < (2 : ℝ) ^ (-((k j : ℝ) + 1)) / Nsub := fun j ↦ by
      rw [hcard]; positivity
    have hcheb := iteratedRearrangement_le_eIteratedMixedLpNorm (hrE0 E) (hG_meas E).aemeasurable
      ht_pos
    have hmink : eIteratedMixedLpNorm (rE E) (G E) ≤
        ∑' s : Fin m → ℕ, eIteratedMixedLpNorm (rE E) (fun x ↦ if P E s then ‖g s x‖ₑ else 0) :=
      eIteratedMixedLpNorm_tsum_countable_le (hrE1 E) fun s ↦ by
        by_cases hPs : P E s
        · simp only [hPs, ↓reduceIte]; exact (hg s).continuous.measurable.eNorm
        · simp only [hPs, ↓reduceIte]; exact measurable_const
    have hcheb_eq :
        (∏ j : Fin m, ENNReal.ofReal (((2 : ℝ) ^ (-((k j : ℝ) + 1)) / Nsub) ^ (-(1 / rE E j)))) =
        ENNReal.ofReal (∏ j : Fin m,
          (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hcard, ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [hcheb_eq] at hcheb
    have hterm : ∀ s : Fin m → ℕ,
        ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
          (ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
          eIteratedMixedLpNorm (rE E) (fun x ↦ if P E s then ‖g s x‖ₑ else 0)) ≤
        ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
          ((∏ j : Fin m, K E j (k j) (s j)) * u s) := fun s ↦ by
      by_cases hPs : P E s
      · simp only [hPs, ↓reduceIte]
        have hnik_s := hnik E s (g s) (hg s)
        have hK_eq : (∏ j : Fin m, K E j (k j) (s j)) =
            ENNReal.ofReal (∏ j : Fin m,
              if j ∈ E then
                (2 : ℝ) ^ (-((k j - s j : ℕ) : ℝ) * δHi j) *
                  (((k j - s j : ℕ) : ℝ) + 1) ^ max (β j) 0
              else
                (2 : ℝ) ^ (-((s j - k j : ℕ) : ℝ) * δLo j) *
                  (((s j - k j : ℕ) : ℝ) + 1) ^ max (-β j) 0) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by split_ifs <;> positivity]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp [K]
          by_cases hjE : j ∈ E
          · simp [hjE, (hPs j).1 hjE]
          · simp [hjE, Nat.lt_of_not_ge (mt (hPs j).2 hjE)]
        calc ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
              (ENNReal.ofReal (∏ j : Fin m,
                (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
              eIteratedMixedLpNorm (rE E) (fun x ↦ ‖g s x‖ₑ))
            ≤ ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
                (ENNReal.ofReal (∏ j : Fin m,
                  (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
                (ENNReal.ofReal (Cnik E * ∏ j : Fin m,
                  (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / rE E j)) * ((s j : ℝ) + 1) ^ (-α j)) *
                eAnisotropicLZNorm (g s) p α τ₁)) := by gcongr
          _ ≤ ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
                ((∏ j : Fin m, K E j (k j) (s j)) * u s) := by
              rw [hK_eq]; dsimp only [u]; simp_rw [← mul_assoc]
              refine mul_le_mul_left ?_ _
              rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
                ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
                  (Finset.prod_nonneg fun _ _ ↦ by positivity)),
                ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
                  (hCnik E).le),
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
                  (Finset.prod_nonneg fun _ _ ↦ by positivity) (hCnik E).le)
                  (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity))]
              refine ENNReal.ofReal_le_ofReal ?_
              have hlhs :
                  (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
                    (∏ j : Fin m,
                      (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
                    (Cnik E * ∏ j : Fin m,
                      (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / rE E j)) * ((s j : ℝ) + 1) ^ (-α j)) =
                  ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
                    ∏ j : Fin m,
                      ((2 : ℝ) ^ (-(k j : ℝ) / q j + (k j : ℝ) / rE E j +
                        (s j : ℝ) * (1 / p j - 1 / rE E j)) *
                        (((k j : ℝ) + 1) ^ β j * ((s j : ℝ) + 1) ^ (-α j))) := by
                rw [Finset.prod_mul_distrib (f := fun j ↦ (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j))]
                calc _ = ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
                      ((∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
                       (∏ j : Fin m, (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
                       (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / rE E j)) *
                         ((s j : ℝ) + 1) ^ (-α j))) := by ring
                  _ = _ := by
                      congr 1; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                      refine Finset.prod_congr rfl fun j _ ↦ ?_
                      rw [Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
              rw [hlhs, mul_assoc ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E)]
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hCnik E).le)
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
              have hq_ne : q j ≠ 0 := (hq0 j).ne'
              have hp_ne : p j ≠ 0 := (hp0 j).ne'
              have hpoly : ((k j : ℝ) + 1) ^ β j * ((s j : ℝ) + 1) ^ (-α j) =
                  (((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j *
                    ((s j : ℝ) + 1) ^ (β j - α j) := by
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← Real.rpow_neg (by positivity), mul_assoc, ← Real.rpow_add (by positivity)]
                congr 2; ring
              rw [hpoly]
              by_cases hjE : j ∈ E
              · have hsk : s j ≤ k j := (hPs j).1 hjE
                simp only [hjE, ↓reduceIte]
                have hexp : -(k j : ℝ) / q j + (k j : ℝ) / rE E j +
                    (s j : ℝ) * (1 / p j - 1 / rE E j) =
                    -((k j - s j : ℕ) : ℝ) * δHi j + (s j : ℝ) * (1 / p j - 1 / q j) := by
                  simp only [rE, hjE, ↓reduceIte, rHi, δHi, Nat.cast_sub hsk]
                  field_simp [hq_ne, hp_ne]; ring
                rw [hexp, Real.rpow_add two_pos]
                have hdiv := div_add_one_rpow_le hsk (β j)
                calc (2 : ℝ) ^ (-((k j - s j : ℕ) : ℝ) * δHi j) *
                      (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                      ((((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j *
                        ((s j : ℝ) + 1) ^ (β j - α j))
                    = ((2 : ℝ) ^ (-((k j - s j : ℕ) : ℝ) * δHi j) *
                        ((2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                          ((s j : ℝ) + 1) ^ (β j - α j))) *
                        (((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j := by ring
                  _ ≤ ((2 : ℝ) ^ (-((k j - s j : ℕ) : ℝ) * δHi j) *
                        ((2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                          ((s j : ℝ) + 1) ^ (β j - α j))) *
                        (((k j - s j : ℕ) : ℝ) + 1) ^ max (β j) 0 :=
                      mul_le_mul_of_nonneg_left hdiv (by positivity)
                  _ = _ := by ring
              · have hks : k j < s j := Nat.lt_of_not_ge (mt (hPs j).2 hjE)
                simp only [hjE, ↓reduceIte]
                have hpq_pos : p j + q j ≠ 0 := (add_pos (hp0 j) (hq0 j)).ne'
                have hexp : -(k j : ℝ) / q j + (k j : ℝ) / rE E j +
                    (s j : ℝ) * (1 / p j - 1 / rE E j) =
                    -((s j - k j : ℕ) : ℝ) * δLo j + (s j : ℝ) * (1 / p j - 1 / q j) := by
                  simp only [rE, hjE, ↓reduceIte, rLo, δLo, Nat.cast_sub hks.le]
                  field_simp [hq_ne, hp_ne, hpq_pos]; ring
                rw [hexp, Real.rpow_add two_pos]
                have hdiv : (((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j ≤
                    (((s j - k j : ℕ) : ℝ) + 1) ^ max (-β j) 0 := by
                  have hinv : (((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j =
                      (((s j : ℝ) + 1) / ((k j : ℝ) + 1)) ^ (-β j) := by
                    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
                  rw [hinv]; exact div_add_one_rpow_le hks.le (-β j)
                calc (2 : ℝ) ^ (-((s j - k j : ℕ) : ℝ) * δLo j) *
                      (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                      ((((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j *
                        ((s j : ℝ) + 1) ^ (β j - α j))
                    = ((2 : ℝ) ^ (-((s j - k j : ℕ) : ℝ) * δLo j) *
                        ((2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                          ((s j : ℝ) + 1) ^ (β j - α j))) *
                        (((k j : ℝ) + 1) / ((s j : ℝ) + 1)) ^ β j := by ring
                  _ ≤ ((2 : ℝ) ^ (-((s j - k j : ℕ) : ℝ) * δLo j) *
                        ((2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / q j)) *
                          ((s j : ℝ) + 1) ^ (β j - α j))) *
                        (((s j - k j : ℕ) : ℝ) + 1) ^ max (-β j) 0 :=
                      mul_le_mul_of_nonneg_left hdiv (by positivity)
                  _ = _ := by ring
      · simp only [hPs, ↓reduceIte]
        rw [show (fun _ : UnitAddTorus (Fin m) ↦ (0 : ℝ≥0∞)) = 0 from rfl,
          eIteratedMixedLpNorm_zero (hrE0 E), mul_zero, mul_zero]
        exact zero_le
    calc ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
          iteratedRearrangement (G E) _
        ≤ ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
            (ENNReal.ofReal (∏ j : Fin m,
              (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
            ∑' s : Fin m → ℕ, eIteratedMixedLpNorm (rE E)
              (fun x ↦ if P E s then ‖g s x‖ₑ else 0)) := by
          gcongr; exact hcheb.trans (mul_le_mul_right hmink _)
      _ = ∑' s : Fin m → ℕ,
            ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
              (ENNReal.ofReal (∏ j : Fin m,
                (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j) * (2 : ℝ) ^ ((k j : ℝ) / rE E j)) *
              eIteratedMixedLpNorm (rE E) (fun x ↦ if P E s then ‖g s x‖ₑ else 0)) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' s : Fin m → ℕ,
            ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
              ((∏ j : Fin m, K E j (k j) (s j)) * u s) := tsum_le_tsum hterm
      _ = ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
            ∑' s : Fin m → ℕ, (∏ j : Fin m, K E j (k j) (s j)) * u s := ENNReal.tsum_mul_left
  have hθ2_ge1 : ∀ j, 1 ≤ ENNReal.ofReal (τ₂ j) := fun j ↦ ENNReal.one_le_ofReal.2 (hτ₂ j).le
  calc eAnisotropicLZNorm f q β τ₂
      ≤ ENNReal.ofReal Cdisc * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) (fun k ↦
          ENNReal.ofReal (∏ j : Fin m, (2 : ℝ) ^ (-(k j : ℝ) / q j) * ((k j : ℝ) + 1) ^ β j) *
            iteratedRearrangement (‖f ·‖ₑ) (fun j ↦ (2 : ℝ) ^ (-((k j : ℝ) + 1)))) := hdisc f
    _ ≤ ENNReal.ofReal Cdisc * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) (fun k ↦
          ∑ E : Finset (Fin m),
            ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
              ∑' s : Fin m → ℕ, (∏ j : Fin m, K E j (k j) (s j)) * u s) := by
        gcongr; exact eMixedSeqNorm_mono hpointwise
    _ ≤ ENNReal.ofReal Cdisc * ∑ E : Finset (Fin m),
          eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) (fun k ↦
            ENNReal.ofReal ((∏ j : Fin m, (2 : ℝ) ^ (((m : ℝ) + 1) / rE E j)) * Cnik E) *
              ∑' s : Fin m → ℕ, (∏ j : Fin m, K E j (k j) (s j)) * u s) := by
        gcongr; exact eMixedSeqNorm_finset_sum_le hθ2_ge1 Finset.univ _
    _ ≤ ENNReal.ofReal Cdisc * ∑ E : Finset (Fin m),
          ENNReal.ofReal (CE E) * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) u := by
        gcongr with E
        rw [eMixedSeqNorm_const_mul, hCE_eq E, mul_assoc]
        gcongr
        exact eMixedSeqNorm_schurProd_le (fun j ↦ (hτ₂ j).le) (hK_row E) (hK_col E) u
    _ = ENNReal.ofReal (Cdisc * ∑ E : Finset (Fin m), CE E) *
          eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) u := by
        rw [← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_sum_of_nonneg fun E _ ↦ hCE_pos E,
          ← ENNReal.ofReal_mul hCdisc.le]
    _ ≤ ENNReal.ofReal Ctot * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) u := by
        gcongr; dsimp [Ctot]; nlinarith [hCdisc]

private lemma enorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hr,
    ENNReal.ofReal_eq_coe_nnreal hr]

private lemma eAnisotropicLZNorm_lt_top_of_continuous {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    (hf : Continuous f) {p τ : Fin m → ℝ} (hp : ∀ j, 0 < p j) (hτ : ∀ j, 0 < τ j)
    (α : Fin m → ℝ) : eAnisotropicLZNorm f p α τ < ∞ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hle : eAnisotropicLZNorm f p α τ ≤
      eAnisotropicLZNorm (((max M 0 : ℝ) : ℂ) • fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ))
        p α τ := by
    refine eAnisotropicLZNorm_mono_ae (ae_of_all _ fun x ↦ ?_) fun j ↦ (hτ j).le
    have hfx : ‖f x‖ₑ = ENNReal.ofReal ‖f x‖ := by
      rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hfx, Pi.smul_apply, smul_eq_mul, mul_one, enorm_ofReal_complex (le_max_right M 0)]
    exact ENNReal.ofReal_le_ofReal ((hM x (mem_univ x)).trans (le_max_left M 0))
  rw [eAnisotropicLZNorm_const_smul _ _ hτ] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top eNorm_lt_top (eAnisotropicLZNorm_const_one_lt_top hp hτ α))

/-- Extended-real upper asymptotic bound for the anisotropic Lorentz–Zygmund norm of a dyadic
shell packet `shellPacket s`. -/
theorem eAnisotropicLZNorm_shellPacket_le_asymp {m : ℕ} {p τ : Fin m → ℝ}
    (hp : ∀ j, 1 < p j) (hτ : ∀ j, 1 < τ j) (α : Fin m → ℝ) :
    ∃ C > 0, ∀ s : Fin m → ℕ, (∀ j, 1 ≤ s j) →
      eAnisotropicLZNorm (shellPacket s) p α τ ≤
        ENNReal.ofReal (C * ∏ j : Fin m,
          (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / p j)) * ((s j : ℝ) + 1) ^ α j) := by
  obtain ⟨_, _, C, hC, hbd⟩ := anisotropicLZNorm_shellPacket_asymp hp hτ α
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have hlt := eAnisotropicLZNorm_lt_top_of_continuous (continuous_shellPacket s)
    (fun j ↦ zero_lt_one.trans (hp j)) (fun j ↦ zero_lt_one.trans (hτ j)) α
  rw [← ENNReal.ofReal_toReal hlt.ne, ← anisotropicLZNorm_def]
  exact ENNReal.ofReal_le_ofReal (hbd s hs).2

/-- **Anisotropic shell-packet sum embedding**: bounds the anisotropic Lorentz–Zygmund norm of any
finite nonnegative linear combination of dyadic shell packets by a weighted mixed `ℓ_{τ̄}` norm of
its coefficients. -/
theorem eAnisotropicLZNorm_shellPacket_sum_le {m : ℕ} {q τ : Fin m → ℝ}
    (hq : ∀ j, 1 < q j) (hτ : ∀ j, 1 < τ j) (β : Fin m → ℝ) :
    ∃ C > 0, ∀ (Λ : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ℝ),
      (∀ s ∈ Λ, ∀ j, 1 ≤ s j) → (∀ s ∈ Λ, 0 ≤ c s) →
      eAnisotropicLZNorm (fun x ↦ ∑ s ∈ Λ, (c s : ℂ) • shellPacket s x) q β τ ≤
        ENNReal.ofReal C * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j))
          (Set.indicator (Λ : Set _) fun s ↦
            ENNReal.ofReal (c s * ∏ j : Fin m,
              (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q j)) * ((s j : ℝ) + 1) ^ β j)) := by
  classical
  let pMid : Fin m → ℝ := fun j ↦ (1 + q j) / 2
  have hpMid1 : ∀ j, 1 < pMid j := fun j ↦ by dsimp [pMid]; linarith [hq j]
  have hpMid_lt : ∀ j, pMid j < q j := fun j ↦ by dsimp [pMid]; linarith [hq j]
  obtain ⟨Cemb, hCemb, hemb⟩ :=
    eAnisotropicLZNorm_tsum_dyadic_le hpMid1 hpMid_lt (fun _ ↦ one_lt_two) hτ 0 β
  obtain ⟨Cpkt, hCpkt, hpkt⟩ :=
    eAnisotropicLZNorm_shellPacket_le_asymp hpMid1 (fun _ ↦ one_lt_two) 0
  refine ⟨Cemb * Cpkt, mul_pos hCemb hCpkt, fun Λ c hΛ_pos hc0 ↦ ?_⟩
  let F : UnitAddTorus (Fin m) → ℂ := fun x ↦ ∑ s ∈ Λ, (c s : ℂ) • shellPacket s x
  let g : (Fin m → ℕ) → UnitAddTorus (Fin m) → ℂ :=
    fun s ↦ if s ∈ Λ then (c s : ℂ) • shellPacket s else 0
  let w : (Fin m → ℕ) → ℝ≥0∞ := Set.indicator (Λ : Set _) fun s ↦
    ENNReal.ofReal (c s * ∏ j : Fin m,
      (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q j)) * ((s j : ℝ) + 1) ^ β j)
  have hg_supp : ∀ s, IsTrigPolySupportedIn (freqBox s) (g s) := fun s ↦ by
    dsimp [g]; split_ifs
    · have hsh : IsTrigPolySupportedIn (dyadicShell s : Set (Fin m → ℤ)) (shellPacket s) :=
        ⟨dyadicShell s, fun _ ↦ 1, Subset.rfl, fun x ↦ by simp [shellPacket_def]⟩
      exact (hsh.smul _).mono (dyadicShell_subset_freqBox s)
    · exact IsTrigPolySupportedIn.zero _
  have hF_ae : ∀ᵐ x : UnitAddTorus (Fin m), ‖F x‖ₑ ≤ ∑' s : Fin m → ℕ, ‖g s x‖ₑ :=
    ae_of_all _ fun x ↦ by
      calc ‖F x‖ₑ ≤ ∑ s ∈ Λ, ‖(c s : ℂ) • shellPacket s x‖ₑ := eNorm_sum_le _ _
        _ = ∑ s ∈ Λ, ‖g s x‖ₑ := Finset.sum_congr rfl fun s hs ↦ by simp [g, hs]
        _ = ∑' s, ‖g s x‖ₑ := (tsum_eq_sum fun s hs ↦ by simp [g, hs]).symm
  have hterm : ∀ s : Fin m → ℕ,
      ENNReal.ofReal (∏ j : Fin m,
        (2 : ℝ) ^ ((s j : ℝ) * (1 / pMid j - 1 / q j)) *
          ((s j : ℝ) + 1) ^ (β j - (0 : Fin m → ℝ) j)) *
        eAnisotropicLZNorm (g s) pMid 0 (fun _ ↦ 2) ≤ ENNReal.ofReal Cpkt * w s := fun s ↦ by
    by_cases hs : s ∈ Λ
    · rw [show w s = ENNReal.ofReal (c s * ∏ j : Fin m,
          (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q j)) * ((s j : ℝ) + 1) ^ β j) from
          Set.indicator_of_mem hs _,
        show g s = (c s : ℂ) • shellPacket s by simp [g, hs],
        eAnisotropicLZNorm_const_smul _ _ (fun _ ↦ two_pos), enorm_ofReal_complex (hc0 s hs)]
      calc ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ ((s j : ℝ) * (1 / pMid j - 1 / q j)) *
              ((s j : ℝ) + 1) ^ (β j - (0 : Fin m → ℝ) j)) *
            (ENNReal.ofReal (c s) * eAnisotropicLZNorm (shellPacket s) pMid 0 (fun _ ↦ 2))
          ≤ ENNReal.ofReal (∏ j : Fin m,
              (2 : ℝ) ^ ((s j : ℝ) * (1 / pMid j - 1 / q j)) *
                ((s j : ℝ) + 1) ^ (β j - (0 : Fin m → ℝ) j)) *
              (ENNReal.ofReal (c s) * ENNReal.ofReal (Cpkt * ∏ j : Fin m,
                (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / pMid j)) *
                  ((s j : ℝ) + 1) ^ (0 : Fin m → ℝ) j)) := by
            gcongr; exact hpkt s (hΛ_pos s hs)
        _ = ENNReal.ofReal Cpkt * ENNReal.ofReal (c s * ∏ j : Fin m,
              (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q j)) * ((s j : ℝ) + 1) ^ β j) := by
            rw [← ENNReal.ofReal_mul (hc0 s hs),
              ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
              ← ENNReal.ofReal_mul hCpkt.le]
            congr 1
            have hprod :
                (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 / pMid j - 1 / q j)) *
                  ((s j : ℝ) + 1) ^ β j) *
                (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / pMid j))) =
                ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / q j)) * ((s j : ℝ) + 1) ^ β j := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [mul_right_comm, ← Real.rpow_add two_pos]; congr 2; ring
            simp only [Pi.zero_apply, sub_zero, Real.rpow_zero, mul_one]
            linarith [congrArg (Cpkt * c s * ·) hprod]
    · simp [g, w, hs, eAnisotropicLZNorm_zero pMid 0 (fun _ ↦ two_pos)]
  calc eAnisotropicLZNorm F q β τ
      ≤ ENNReal.ofReal Cemb * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) (fun s ↦
          ENNReal.ofReal (∏ j : Fin m,
            (2 : ℝ) ^ ((s j : ℝ) * (1 / pMid j - 1 / q j)) *
              ((s j : ℝ) + 1) ^ (β j - (0 : Fin m → ℝ) j)) *
          eAnisotropicLZNorm (g s) pMid 0 (fun _ ↦ 2)) := hemb g F hg_supp hF_ae
    _ ≤ ENNReal.ofReal Cemb * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j))
          (fun s ↦ ENNReal.ofReal Cpkt * w s) := by gcongr; exact eMixedSeqNorm_mono hterm
    _ = ENNReal.ofReal (Cemb * Cpkt) * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) w := by
        rw [eMixedSeqNorm_const_mul, ← mul_assoc, ← ENNReal.ofReal_mul hCemb.le]

end AnisotropicEmbedding

end Papers.arxiv_2106_07188
