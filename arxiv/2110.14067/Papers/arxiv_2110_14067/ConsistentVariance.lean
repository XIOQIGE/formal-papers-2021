/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.ConsistentVarianceAutocov
public import Papers.arxiv_2110_14067.LagWindowPluginRate
public import Papers.arxiv_2110_14067.PluginVarianceEstimators

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Consistent Variance Estimation for AR($p$) Coefficients and Re-Exports

Establishes the uniform $O_p(1)$ and $O_p(T)$ square-sum bounds for empirical Yule–Walker AR($p$)
influence sequences (`isBigOProb_sup'_sum_sq_sampleARInfluence_sub`,
`isBigOProb_sup'_sum_sq_sampleARInfluence`) and proves Lemma 4(iii) (`consistentVariance_ar`) of
`arXiv:2110.14067`, while re-exporting `PluginVarianceEstimators`, `LagWindowPluginRate`, and
`ConsistentVarianceAutocov`.

## Main declarations

* `Papers.«arxiv-2110.14067».isBigOProb_sup'_sum_sq_sampleARInfluence_sub`: uniform $O_p(1)$
  deviation square-sum bound `\eqref{eq.zeta_minus_zeta}` (`Arxiv.tex:2033-2040`).
* `Papers.«arxiv-2110.14067».isBigOProb_sup'_sum_sq_sampleARInfluence`: uniform $O_p(T)$
  empirical influence square-sum bound (`Arxiv.tex:2285`).
* `Papers.«arxiv-2110.14067».consistentVariance_ar`: Lemma 4(iii) (`\eqref{eq.third}`,
  `Arxiv.tex:769-778`, proof `1996-2050`).

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\label{lemma.consistent_variance}` part (iii) (`\label{eq.third}`, `Arxiv.tex:769-778`, proof
  `1996-2050`), `\label{eq.zeta_minus_zeta}` (`Arxiv.tex:2033-2040`), and `Arxiv.tex:2285`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

private lemma arInfluence_sub_sq_le {p : ℕ} {bh bp : Fin (p + 1) → ℝ}
    {σh σ : Fin (p + 1) → ℝ} {u : Fin (p + 1) → ℝ} {MΔ Mσ B₀ : ℝ}
    (hB₀ : ∀ l, |bh l| ≤ B₀) (hΔ : ∀ l, |bh l - bp l| ≤ MΔ) (hMσ : ∀ l, |σh l - σ l| ≤ Mσ) :
    (∑ l : Fin (p + 1), bh l * (u l - (σh l - σ l)) - ∑ l : Fin (p + 1), bp l * u l) ^ 2 ≤
      2 * ((p : ℝ) + 1) * MΔ ^ 2 * ∑ l : Fin (p + 1), u l ^ 2 +
        2 * ((p : ℝ) + 1) ^ 2 * B₀ ^ 2 * Mσ ^ 2 := by
  have hsum : ∑ l : Fin (p + 1), bh l * (u l - (σh l - σ l)) - ∑ l : Fin (p + 1), bp l * u l =
      ∑ l : Fin (p + 1), (bh l - bp l) * u l - ∑ l : Fin (p + 1), bh l * (σh l - σ l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : (∑ l : Fin (p + 1), (bh l - bp l) * u l) ^ 2 ≤
      ((p : ℝ) + 1) * MΔ ^ 2 * ∑ l : Fin (p + 1), u l ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ bh l - bp l) u
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact (Finset.sum_le_sum (g := fun _ ↦ MΔ ^ 2) fun l _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ l) 2).trans_eq (by simp)
  have h2 : (∑ l : Fin (p + 1), bh l * (σh l - σ l)) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * B₀ ^ 2 * Mσ ^ 2 := by
    have habs : |∑ l : Fin (p + 1), bh l * (σh l - σ l)| ≤ ((p : ℝ) + 1) * (B₀ * Mσ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ B₀ * Mσ) fun l _ ↦ ?_).trans_eq ?_)
      · rw [abs_mul]
        exact mul_le_mul (hB₀ l) (hMσ l) (abs_nonneg _) ((abs_nonneg _).trans (hB₀ l))
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
  rw [hsum]
  nlinarith [sq_nonneg ((∑ l : Fin (p + 1), (bh l - bp l) * u l) +
    ∑ l : Fin (p + 1), bh l * (σh l - σ l))]

/-- Uniform $O_p(1)$ square-sum bound `\eqref{eq.zeta_minus_zeta}` (`Arxiv.tex:2033-2040`) for
the centered difference between empirical and population AR($p$) influence sequences. -/
theorem isBigOProb_sup'_sum_sq_sampleARInfluence_sub {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T)))
          fun j : Fin (p T) ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i -
              causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
                (arLinWeight (p T) (fun k ↦ autocovariance
                  (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i)
                i ω) ^ 2)
      (fun _ ↦ 1) := by
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hp_rpow : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cd * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  have hcard_p : ∃ Cs ≥ 0, ∀ᶠ T in atTop,
      ((Finset.univ : Finset (Fin (p T + 1))).card : ℝ) ≤ Cs * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp + 1, by linarith, hp_ev.mono fun T hT ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Real.rpow_zero, mul_one, Nat.cast_add,
        Nat.cast_one]; linarith⟩
  let gU : ∀ T, ℤ → Fin (p T + 1) → (ℕ → E) → ℝ := fun T i l ↦
    quadraticCombFunctional (g T) (μ T) (p T) (autocovSingleWeight (p T) l.1) i
  have hmrd_U : IsMediumRangeDependent μ gU (m / 2) (αX - 1) 0 := by
    simpa only [mul_zero] using isMediumRangeDependent_quadraticLinearComb
      (ι := fun T ↦ Fin (p T + 1)) hm hαX le_rfl hX p hp_rpow
      (fun T l ↦ autocovSingleWeight (p T) l.1) ⟨1, zero_le_one, Eventually.of_forall fun T l ↦
        (sum_sq_autocovSingleWeight_le_one (p T) l.1).trans_eq (one_pow 2).symm⟩
  let σ : ℕ → ℕ → ℝ := fun T k ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)
  let M_σ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun l : Fin (p T + 1) ↦ |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T l.1 - σ T l.1|
  have hMσ_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) M_σ
      (fun T ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [mul_zero, zero_div, add_zero, zero_sub] using
      isBigOProb_sup'_sampleAutocovLag_sub hm hαX le_rfl hX hstat p hp_rpow
  let bh : ∀ T, (ℤ → E) → Fin (p T + 1) → Fin (p T) → ℝ := fun T ω ↦
    arLinearizationCol (p T) (matrixMoorePenrose (toeplitzCovMatrix (p T)
      (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T)))
      (lagCovVec (p T) (sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T))
  let bp : ∀ T, Fin (p T + 1) → Fin (p T) → ℝ := fun T ↦
    arLinearizationCol (p T) (toeplitzCovMatrix (p T) (σ T))⁻¹ (lagCovVec (p T) (σ T))
  let M_Δ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun l : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh T ω l - bp T l)‖
  let B₀ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun l : Fin (p T + 1) ↦ ‖WithLp.toLp 2 (bh T ω l)‖
  have hMΔ_O := isBigOProb_sup'_norm_arLinearizationCol_sub hm hαX hc hX hstat p ⟨Cp, hCp, hp_ev⟩
    heig
  have hB₀_O := isBigOProb_sup'_norm_sample_arLinearizationCol hm hαX hc hX hstat p
    ⟨Cp, hCp, hp_ev⟩ heig
  let S_U : ∀ T, (ℤ → E) → ℝ := fun T ω ↦
    ∑ l : Fin (p T + 1), ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i l) i ω) ^ 2
  have hQ_U := isBigOProb_sup'_sum_sq_of_mrd hm hmrd_U (fun _ ↦ Finset.univ_nonempty) hcard_p
    (N := fun T ↦ T) (γN := 1) ⟨1, zero_le_one, Eventually.of_forall fun T ↦ by simp⟩
  simp only [mul_zero, zero_div, zero_add] at hQ_U
  have hSU_r : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) S_U (fun T ↦ (T : ℝ) ^ (1 : ℝ)) := by
    refine isBigOProb_of_le_eventually (isBigOProb_const_mul (Cp + 1) hQ_U)
      (hp_ev.mono fun T hpT ↦ Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin (p T + 1) ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i l) i ω) ^ 2 :=
      sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (mul_nonneg (by linarith) hnn)]
    calc S_U T ω ≤ ∑ _l : Fin (p T + 1), Finset.univ.sup' Finset.univ_nonempty fun r ↦
          ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i r) i ω) ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ Finset.le_sup' (f := fun r ↦
            ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i r) i ω) ^ 2)
            (Finset.mem_univ l)
      _ = ((p T : ℝ) + 1) * Finset.univ.sup' Finset.univ_nonempty fun r ↦
          ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i r) i ω) ^ 2 := by
          simp [Nat.cast_add, Nat.cast_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hnn
  have hT_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun (T : ℕ) _ ↦ (T : ℝ))
      (fun T ↦ (T : ℝ) ^ (1 : ℝ)) :=
    isBigOProb_of_const_bound one_pos
      (Eventually.of_forall fun _ _ ↦ by rw [Real.rpow_one, one_mul])
  have hMΔ2_O := isBigOProb_rpow_mul_rpow (e := -(1 : ℝ)) (le_of_eq (by ring)) hMΔ_O hMΔ_O
  have hterm1 := isBigOProb_const_mul (2 * (Cp + 1)) (isBigOProb_rpow_mul_rpow (e := (0 : ℝ))
    (le_of_eq (by ring)) hMΔ2_O hSU_r)
  have hMσ2_O := isBigOProb_rpow_mul_rpow (e := -(1 : ℝ)) (le_of_eq (by ring)) hMσ_O hMσ_O
  have hB₀2_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ B₀ T ω * B₀ T ω) (fun T ↦ (T : ℝ) ^ (0 : ℝ)) :=
    isBigOProb_mono (isBigOProb_mul hB₀_O hB₀_O)
      (Eventually.of_forall fun _ ↦ by rw [mul_one, Real.rpow_zero])
  have hBMσ2_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (B₀ T ω * B₀ T ω) * (M_σ T ω * M_σ T ω)) (fun T ↦ (T : ℝ) ^ (-(1 : ℝ))) :=
    isBigOProb_rpow_mul_rpow (e := -(1 : ℝ)) (le_of_eq (by ring)) hB₀2_O hMσ2_O
  have hterm2 := isBigOProb_const_mul (2 * (Cp + 1) ^ 2)
    (isBigOProb_rpow_mul_rpow (e := (0 : ℝ)) (le_of_eq (by ring)) hT_O hBMσ2_O)
  have htot := isBigOProb_mono (isBigOProb_add hterm1 hterm2)
    (Eventually.of_forall fun T ↦ by rw [Real.rpow_zero])
  refine isBigOProb_of_le_eventually htot (hp_ev.mono fun T hpT ↦ Eventually.of_forall fun ω ↦ ?_)
  have hne : (Finset.univ : Finset (Fin (p T))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T))
  have hSU_nn : 0 ≤ S_U T ω :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_of_nonneg (sup'_nonneg_of hne fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg _) hSU_nn))
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg T)
        (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))))]
  refine Finset.sup'_le hne _ fun j _ ↦ ?_
  have hB₀_l (l : Fin (p T + 1)) : |bh T ω l j| ≤ B₀ T ω :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (bh T ω l)) j :
      |bh T ω l j| ≤ ‖WithLp.toLp 2 (bh T ω l)‖).trans
      (Finset.le_sup' (f := fun r ↦ ‖WithLp.toLp 2 (bh T ω r)‖) (Finset.mem_univ l))
  have hΔ_l (l : Fin (p T + 1)) : |bh T ω l j - bp T l j| ≤ M_Δ T ω :=
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      PiLp.norm_apply_le (WithLp.toLp 2 (bh T ω l - bp T l)) j :
      |bh T ω l j - bp T l j| ≤ ‖WithLp.toLp 2 (bh T ω l - bp T l)‖).trans
      (Finset.le_sup' (f := fun r ↦ ‖WithLp.toLp 2 (bh T ω r - bp T r)‖) (Finset.mem_univ l))
  have hσ_l (l : Fin (p T + 1)) :
      |sampleAutocovLag (fun t ↦ causalProcess (g T t) t ω) T l.1 - σ T l.1| ≤ M_σ T ω :=
    Finset.le_sup' (f := fun r : Fin (p T + 1) ↦
      |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T r.1 - σ T r.1|) (Finset.mem_univ l)
  have hpt (i : ℤ) :
      (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i -
        causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
          (arLinWeight (p T) (σ T) j) i) i ω) ^ 2 ≤
      2 * ((p T : ℝ) + 1) * (M_Δ T ω) ^ 2 *
          ∑ l : Fin (p T + 1), (causalProcess (gU T i l) i ω) ^ 2 +
        2 * ((p T : ℝ) + 1) ^ 2 * (B₀ T ω) ^ 2 * (M_σ T ω) ^ 2 := by
    have har := causalProcess_quadraticCombFunctional_arLinWeight (p T) (σ T) j (hstat T)
      (hmean_all T 0 ()) i ω
    have hZ_eq : sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i =
        ∑ l : Fin (p T + 1), bh T ω l j * (causalProcess (gU T i l) i ω -
          (sampleAutocovLag (fun r ↦ causalProcess (g T r) r ω) T l.1 - σ T l.1)) := by
      rw [sampleARInfluence_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.lt_succ_iff.mp l.isLt)
        (hstat T) (hmean_all T 0 ()) i ω]
      dsimp only [bh, σ]; ring
    have hZ0_eq : causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
        (arLinWeight (p T) (σ T) j) i) i ω =
        ∑ l : Fin (p T + 1), bp T l j * causalProcess (gU T i l) i ω := by
      rw [har]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.lt_succ_iff.mp l.isLt)
        (hstat T) (hmean_all T 0 ()) i ω]
    rw [hZ_eq, hZ0_eq]
    exact arInfluence_sub_sq_le hB₀_l hΔ_l hσ_l
  refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  change 2 * ((p T : ℝ) + 1) * (M_Δ T ω) ^ 2 * S_U T ω +
      (T : ℝ) * (2 * ((p T : ℝ) + 1) ^ 2 * (B₀ T ω) ^ 2 * (M_σ T ω) ^ 2) ≤ _
  have h1 : 2 * ((p T : ℝ) + 1) * (M_Δ T ω) ^ 2 * S_U T ω ≤
      2 * (Cp + 1) * (M_Δ T ω * M_Δ T ω * S_U T ω) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 2 * ((p T : ℝ) + 1) ≤ 2 * (Cp + 1) by linarith) (mul_self_nonneg _))
      hSU_nn).trans_eq (by ring)
  have h2 : (T : ℝ) * (2 * ((p T : ℝ) + 1) ^ 2 * (B₀ T ω) ^ 2 * (M_σ T ω) ^ 2) ≤
      2 * (Cp + 1) ^ 2 * ((T : ℝ) * (B₀ T ω * B₀ T ω * (M_σ T ω * M_σ T ω))) := by
    have hp2 : ((p T : ℝ) + 1) ^ 2 ≤ (Cp + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hcore : 2 * ((p T : ℝ) + 1) ^ 2 * (B₀ T ω) ^ 2 * (M_σ T ω) ^ 2 ≤
        2 * (Cp + 1) ^ 2 * (B₀ T ω * B₀ T ω * (M_σ T ω * M_σ T ω)) := by
      rw [sq (B₀ T ω), sq (M_σ T ω), mul_assoc (2 * ((p T : ℝ) + 1) ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 zero_le_two)
        (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    exact (mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg T)).trans_eq (by ring)
  linarith

/-- Uniform $O_p(T)$ square-sum bound (`Arxiv.tex:2285`) for the empirical AR($p$) influence
sequence `sampleARInfluence`. -/
theorem isBigOProb_sup'_sum_sq_sampleARInfluence {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T)))
          fun j : Fin (p T) ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i) ^ 2)
      (fun T ↦ (T : ℝ)) := by
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hp_rpow : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cd * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  have hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop,
      ((Finset.univ : Finset (Fin (p T))).card : ℝ) ≤ Cs * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Real.rpow_zero, mul_one]; exact hT⟩
  let σ : ℕ → ℕ → ℝ := fun T k ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)
  have hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ, |σ T l| ≤ Cσ := hσ_ev.mono fun T hT l ↦
    (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))).trans (hT l)
  let gZ : ∀ T, ℤ → Fin (p T) → (ℕ → E) → ℝ := fun T i j ↦
    quadraticCombFunctional (g T) (μ T) (p T) (arLinWeight (p T) (σ T) j) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) 0 := by
    simpa only [mul_zero] using isMediumRangeDependent_quadraticLinearComb
      (ι := fun T ↦ Fin (p T)) hm hαX le_rfl hX p hp_rpow
      (fun T j ↦ arLinWeight (p T) (σ T) j)
      ⟨Real.sqrt (Cp + 1) * (c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt Cp * Cσ)), by positivity,
        (hp_ev.and (hσ_le.and heig)).mono fun T ⟨hpT, hσT, heigT⟩ j ↦
          (sum_sq_arLinWeight_le hc hCσ (fun k _ ↦ hσT k) heigT j).trans (by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (add_le_add_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
                (by positivity)) _) 2) (sq_nonneg _) (by positivity))⟩
  have hZ2 := isBigOProb_sup'_sum_sq_of_mrd hm hmrd_Z
    (fun T ↦ Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T))) hcard
    (N := fun T ↦ T) (γN := 1) ⟨1, zero_le_one, Eventually.of_forall fun T ↦ by simp⟩
  simp only [mul_zero, zero_div, zero_add, Real.rpow_one] at hZ2
  have hΔ := isBigOProb_mono (r₂ := fun T ↦ (T : ℝ))
    (isBigOProb_sup'_sum_sq_sampleARInfluence_sub hm hαX hc hX hstat p hp_pos ⟨Cp, hCp, hp_ev⟩
      heig)
    ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
      rw [abs_one, abs_of_nonneg (Nat.cast_nonneg T)]; exact_mod_cast hT1)
  refine isBigOProb_of_le_eventually (isBigOProb_const_mul 2 (isBigOProb_add hZ2 hΔ))
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
  have hne : (Finset.univ : Finset (Fin (p T))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp_pos T))
  have hnnZ : 0 ≤ Finset.univ.sup' hne fun j : Fin (p T) ↦
      ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2 :=
    sup'_nonneg_of hne fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnnΔ : 0 ≤ Finset.univ.sup' hne fun j : Fin (p T) ↦
      ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i -
          causalProcess (gZ T i j) i ω) ^ 2 :=
    sup'_nonneg_of hne fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_of_nonneg (sup'_nonneg_of hne fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    abs_of_nonneg (mul_nonneg zero_le_two (add_nonneg hnnZ hnnΔ))]
  refine Finset.sup'_le hne _ fun j _ ↦ ?_
  have hpt : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i) ^ 2 ≤
      2 * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2 +
      2 * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i -
          causalProcess (gZ T i j) i ω) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) j i -
        2 * causalProcess (gZ T i j) i ω)]
  have h1 := Finset.le_sup' (f := fun r : Fin (p T) ↦
    ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i r) i ω) ^ 2) (Finset.mem_univ j)
  have h2 := Finset.le_sup' (f := fun r : Fin (p T) ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    (sampleARInfluence (fun r ↦ causalProcess (g T r) r ω) T (p T) r i -
      causalProcess (gZ T i r) i ω) ^ 2) (Finset.mem_univ j)
  linarith

/-- **Lemma 4(iii)** (`\label{lemma.consistent_variance}`, `\eqref{eq.third}`): uniform
stochastic convergence rate `O_p(kernelBiasRate αX (k T) + k T * T^(-1/2))` of the plug-in
lag-window covariance estimator `sampleARVarEst` for fixed-order Yule–Walker AR($p$)
coefficients. -/
theorem consistentVariance_ar {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T)
      (fun k ↦ autocovariance (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦
        Finset.univ.sup' ⟨(⟨0, hp_pos T⟩, ⟨0, hp_pos T⟩), Finset.mem_univ _⟩
          fun q : Fin (p T) × Fin (p T) ↦
            |sampleARVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T (p T) q.1 q.2 -
              normalizedSumCovMatrix (Measure.infinitePi (μ T))
                (fun i (j : Fin (p T)) ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
                  (arLinWeight (p T) (fun k ↦ autocovariance
                    (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i) i)
                T q.1 q.2|)
      (fun T ↦ kernelBiasRate αX (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hp_rpow : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cd * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  have hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop,
      ((Finset.univ : Finset (Fin (p T))).card : ℝ) ≤ Cs * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Real.rpow_zero, mul_one]; exact hT⟩
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  have hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ, |σ T l| ≤ Cσ := hσ_ev.mono fun T hT l ↦
    (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))).trans (hT l)
  let gZ : ∀ T, ℤ → Fin (p T) → (ℕ → E) → ℝ := fun T i j ↦
    quadraticCombFunctional (g T) (μ T) (p T) (arLinWeight (p T) (σ T) j) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) 0 := by
    simpa only [mul_zero] using isMediumRangeDependent_quadraticLinearComb
      (ι := fun T ↦ Fin (p T)) hm hαX le_rfl hX p hp_rpow
      (fun T j ↦ arLinWeight (p T) (σ T) j)
      ⟨Real.sqrt (Cp + 1) * (c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt Cp * Cσ)), by positivity,
        (hp_ev.and (hσ_le.and heig)).mono fun T ⟨hpT, hσT, heigT⟩ j ↦
          (sum_sq_arLinWeight_le hc hCσ (fun k _ ↦ hσT k) heigT j).trans (by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (add_le_add_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ)
                (by positivity)) _) 2) (sq_nonneg _) (by positivity))⟩
  let Zh : ∀ T, ℤ → Fin (p T) → (ℤ → E) → ℝ := fun T i j ω ↦
    sampleARInfluence (fun t ↦ causalProcess (g T t) t ω) T (p T) j i
  have hZh_m (T : ℕ) (i : ℤ) (j : Fin (p T)) : Measurable (Zh T i j) :=
    measurable_sampleARInfluence (fun t ↦ measurable_causalProcess (hg_meas T t ()) t) T (p T) j i
  have hΔ_O := isBigOProb_mono (r₂ := fun T ↦ (T : ℝ) ^ (2 * (0 : ℝ)))
    (isBigOProb_sup'_sum_sq_sampleARInfluence_sub hm hαX hc hX hstat p hp_pos ⟨Cp, hCp, hp_ev⟩
      heig)
    (Eventually.of_forall fun T ↦ by rw [mul_zero, Real.rpow_zero])
  have hcov := isBigOProb_plugin_cov_of_sum_sq hK hk hm hmrd_Z hcard (fun _ j ↦ j.1 + 1)
    (M := fun T ↦ p T + 1) (γd := (0 : ℝ)) (γΔ := (0 : ℝ)) (e₂ := -(1 / 2 : ℝ))
    (fun _ j ↦ Nat.succ_le_of_lt (Nat.lt_succ_of_lt j.isLt))
    ⟨Cp + 1, by linarith, hp_ev.mono fun T hT ↦ by
      simp only [Nat.cast_add, Nat.cast_one, Real.rpow_zero, mul_one]; linarith⟩
    hZh_m (by norm_num) hΔ_O (by norm_num) (by norm_num) (by norm_num)
  refine isBigOProb_mono (isBigOProb_of_le_eventually hcov
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_))
    (Eventually.of_forall fun _ ↦ by rw [Real.rpow_zero, mul_one])
  rw [abs_of_nonneg (sup'_nonneg_of ⟨(⟨0, hp_pos T⟩, ⟨0, hp_pos T⟩), Finset.mem_univ _⟩
      fun _ _ ↦ abs_nonneg _),
    abs_of_nonneg (sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _)]
  simp only [sampleARVarEst_apply]
  refine Finset.sup'_le _ _ fun q _ ↦ ?_
  have heq : (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 2) T,
      ∑ i₂ ∈ Finset.Icc (q.2.1 + 2) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
        sampleARInfluence (fun i ↦ causalProcess (g T i) i ω) T (p T) q.1 (i₁ : ℤ) *
        sampleARInfluence (fun i ↦ causalProcess (g T i) i ω) T (p T) q.2 (i₂ : ℤ) -
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i j ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
          (arLinWeight (p T) (fun k ↦ autocovariance
            (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ)) j) i) i)
        T q.1 q.2 =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc ((q.1.1 + 1) + 1) T,
        ∑ i₂ ∈ Finset.Icc ((q.2.1 + 1) + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
          Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
        normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i s ↦ causalProcess (gZ T i s) i) T q.1 q.2 := by
    dsimp only [Zh, gZ, σ]
  rw [heq]
  exact Finset.le_sup' (f := fun r : Fin (p T) × Fin (p T) ↦
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc ((r.1.1 + 1) + 1) T,
        ∑ i₂ ∈ Finset.Icc ((r.2.1 + 1) + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) r.1 ω * Zh T (i₂ : ℤ) r.2 ω -
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i s ↦ causalProcess (gZ T i s) i) T r.1 r.2|) (Finset.mem_univ q)

end Papers.arxiv_2110_14067
