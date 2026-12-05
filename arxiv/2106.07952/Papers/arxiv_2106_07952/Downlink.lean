module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2106_07952.SystemModel

/-!
# Multi-UE Massive MIMO Downlink Transmission, Sum Rate, and UatF Effective SINR

Formalizes downlink data transmission, multi-stream and covariance-shaped sum rates, the
use-and-then-forget (UatF) signal-plus-effective-noise decomposition and exact second-moment
derivation of the effective SINR, and its reduction under maximum ratio transmission (MRT)
precoding for Mursia, Atzeni, Cottatellucci, and Gesbert (`arXiv:2106.07952v2`):

1. **Multi-stream downlink model and sum rate**: multi-stream receive signal `y_k`, scalar
   effective channel coupling `quadFormVec`, and nonnegativity of `multiStreamSumRate`.
2. **Covariance-shaped single-stream downlink model**: receive signal `shapedDownlinkSignal`,
   achievable sum rate `shapedSumRate`, nonnegativity, and exact specialization of
   `multiStreamSumRate` at `L_k = 1`.
3. **Use-and-then-forget decomposition and effective SINR**: decomposition
   `yBar_k = √ρ_BS 𝔼[gBar_k w_k] s_k + z_k'`, zero mean of `z_k'`, orthogonality
   `𝔼[z_k' star(s_k)] = 0` with the desired symbol, exact variance formula
   `𝔼[|z_k'|^2] = ρ_BS (Var[gBar_k w_k] + ∑_{j ≠ k} 𝔼[|gBar_k w_j|^2]) + σ_UE^2 ‖v_k‖^2`, and
   identity between the signal-to-effective-noise power ratio and `effectiveSINR`.
4. **MRT effective SINR**: pre-evaluation MRT effective SINR `mrtEffectiveSINR` and exact scaling
   reduction `effectiveSINR_mrt_eq` under `W = HBarHatᴴ / √(𝔼[‖HBar‖_F^2])`.

## Main declarations

- `Papers.arxiv_2106_07952.downlinkSignalMulti`,
  `Papers.arxiv_2106_07952.downlinkSignalMulti_eq_sum`,
  `Papers.arxiv_2106_07952.quadFormVec`, `Papers.arxiv_2106_07952.multiStreamSumRate`,
  `Papers.arxiv_2106_07952.multiStreamSumRate_nonneg`.
- `Papers.arxiv_2106_07952.shapedDownlinkSignal`, `Papers.arxiv_2106_07952.shapedSumRate`,
  `Papers.arxiv_2106_07952.shapedSumRate_nonneg`,
  `Papers.arxiv_2106_07952.multiStreamSumRate_one_eq_shapedSumRate`.
- `Papers.arxiv_2106_07952.uatfEffectiveNoise`,
  `Papers.arxiv_2106_07952.shapedDownlinkSignal_eq_mean_add_effNoise`,
  `Papers.arxiv_2106_07952.integral_uatfEffectiveNoise_eq_zero`,
  `Papers.arxiv_2106_07952.integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero`,
  `Papers.arxiv_2106_07952.integral_norm_uatfEffectiveNoise_sq`.
- `Papers.arxiv_2106_07952.effectiveSINR`, `Papers.arxiv_2106_07952.effectiveSINR_nonneg`,
  `Papers.arxiv_2106_07952.effectiveSINR_eq_signal_div_uatfEffectiveNoise`,
  `Papers.arxiv_2106_07952.mrtEffectiveSINR`, `Papers.arxiv_2106_07952.mrtEffectiveSINR_nonneg`,
  `Papers.arxiv_2106_07952.effectiveSINR_mrt_eq`.

## Source correspondence

`arXiv:2106.07952v2`:
- Section II.C (Eqs. (4)–(5)): `downlinkSignalMulti`, `downlinkSignalMulti_eq_sum`,
  `quadFormVec`, `multiStreamSumRate`, `multiStreamSumRate_nonneg`.
- Section III.B (Eqs. (10)–(11)): `shapedDownlinkSignal`, `shapedSumRate`,
  `shapedSumRate_nonneg`, `multiStreamSumRate_one_eq_shapedSumRate`.
- Section III.C (Eqs. (12)–(15) and UatF decomposition): `uatfEffectiveNoise`,
  `shapedDownlinkSignal_eq_mean_add_effNoise`, `integral_uatfEffectiveNoise_eq_zero`,
  `integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero`, `integral_norm_uatfEffectiveNoise_sq`,
  `effectiveSINR`, `effectiveSINR_eq_signal_div_uatfEffectiveNoise`, `mrtEffectiveSINR`,
  `effectiveSINR_mrt_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2106_07952

section DownlinkAndUatF

variable {M K N : ℕ}

/-- Multi-stream downlink receive signal
`y_k = √ρ_BS H_k W_k s_k + √ρ_BS ∑_{j ≠ k} H_k W_j s_j + z_k`. -/
noncomputable def downlinkSignalMulti {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (s : ∀ j : Fin K, Fin (L j) → ℂ) (ρBS : ℝ) (z : Fin K → Fin N → ℂ) (k : Fin K) : Fin N → ℂ :=
  ((Real.sqrt ρBS : ℝ) : ℂ) • ((H k * W k) *ᵥ s k) +
    ((Real.sqrt ρBS : ℝ) : ℂ) • (∑ j ∈ Finset.univ.erase k, (H k * W j) *ᵥ s j) + z k

theorem downlinkSignalMulti_def {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (s : ∀ j : Fin K, Fin (L j) → ℂ) (ρBS : ℝ) (z : Fin K → Fin N → ℂ) (k : Fin K) :
    downlinkSignalMulti H W s ρBS z k =
      ((Real.sqrt ρBS : ℝ) : ℂ) • ((H k * W k) *ᵥ s k) +
        ((Real.sqrt ρBS : ℝ) : ℂ) • (∑ j ∈ Finset.univ.erase k, (H k * W j) *ᵥ s j) + z k := by
  rfl

/-- Full-sum identity `y_k = √ρ_BS ∑_j H_k W_j s_j + z_k`. -/
theorem downlinkSignalMulti_eq_sum {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (s : ∀ j : Fin K, Fin (L j) → ℂ) (ρBS : ℝ) (z : Fin K → Fin N → ℂ) (k : Fin K) :
    downlinkSignalMulti H W s ρBS z k =
      ((Real.sqrt ρBS : ℝ) : ℂ) • (∑ j : Fin K, (H k * W j) *ᵥ s j) + z k := by
  rw [downlinkSignalMulti_def, ← smul_add,
    Finset.add_sum_erase Finset.univ (fun j ↦ (H k * W j) *ᵥ s j) (Finset.mem_univ k)]

/-- Scalar effective channel coupling `vᴴ H w = gBar w` between combiner `v`, channel `H`, and
precoder `w`. -/
def quadFormVec (v : EuclideanSpace ℂ (Fin N)) (H : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, effChannel v H m * w m

theorem quadFormVec_def (v : EuclideanSpace ℂ (Fin N)) (H : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) : quadFormVec v H w = ∑ m : Fin M, effChannel v H m * w m := by rfl

/-- Double-sum expansion `quadFormVec v H w = ∑ n, ∑ m, star (v n) * H n m * w m`. -/
theorem quadFormVec_eq_double_sum (v : EuclideanSpace ℂ (Fin N)) (H : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) : quadFormVec v H w = ∑ n : Fin N, ∑ m : Fin M, star (v n) * H n m * w m := by
  simp only [quadFormVec_def, effChannel_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Scalar homogeneity of `quadFormVec` in its right vector argument. -/
@[simp] theorem quadFormVec_smul_right (v : EuclideanSpace ℂ (Fin N))
    (H : Matrix (Fin N) (Fin M) ℂ) (c : ℂ) (w : Fin M → ℂ) :
    quadFormVec v H (c • w) = c * quadFormVec v H w := by
  simp only [quadFormVec_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Multi-stream downlink achievable sum rate `R` under perfect UE CSI. -/
noncomputable def multiStreamSumRate {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (V : ∀ k : Fin K, Fin (L k) → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ) : ℝ :=
  ∑ k : Fin K, ∑ l : Fin (L k),
    Real.logb 2 (1 +
      ‖quadFormVec (V k l) (H k) (fun m ↦ W k m l)‖ ^ 2 /
        ((∑ j : Fin K, ∑ s : Fin (L j),
            if (⟨j, s⟩ : Σ i, Fin (L i)) = ⟨k, l⟩ then (0 : ℝ)
            else ‖quadFormVec (V k l) (H k) (fun m ↦ W j m s)‖ ^ 2) +
          (1 / varrhoBS) * ‖V k l‖ ^ 2))

theorem multiStreamSumRate_def {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (V : ∀ k : Fin K, Fin (L k) → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ) :
    multiStreamSumRate H W V varrhoBS =
      ∑ k : Fin K, ∑ l : Fin (L k),
        Real.logb 2 (1 +
          ‖quadFormVec (V k l) (H k) (fun m ↦ W k m l)‖ ^ 2 /
            ((∑ j : Fin K, ∑ s : Fin (L j),
                if (⟨j, s⟩ : Σ i, Fin (L i)) = ⟨k, l⟩ then (0 : ℝ)
                else ‖quadFormVec (V k l) (H k) (fun m ↦ W j m s)‖ ^ 2) +
              (1 / varrhoBS) * ‖V k l‖ ^ 2)) := by rfl

/-- Nonnegativity of `multiStreamSumRate` for `0 ≤ varrhoBS`. -/
theorem multiStreamSumRate_nonneg {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : ∀ j : Fin K, Matrix (Fin M) (Fin (L j)) ℂ)
    (V : ∀ k : Fin K, Fin (L k) → EuclideanSpace ℂ (Fin N)) {varrhoBS : ℝ} (hvar : 0 ≤ varrhoBS) :
    0 ≤ multiStreamSumRate H W V varrhoBS := by
  rw [multiStreamSumRate_def]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ Real.logb_nonneg (by norm_num) ?_
  have hden : 0 ≤ (∑ j : Fin K, ∑ s : Fin (L j),
      if (⟨j, s⟩ : Σ i, Fin (L i)) = ⟨k, l⟩ then (0 : ℝ)
      else ‖quadFormVec (V k l) (H k) (fun m ↦ W j m s)‖ ^ 2) +
      (1 / varrhoBS) * ‖V k l‖ ^ 2 := by
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ ?_)
      (mul_nonneg (div_nonneg zero_le_one hvar) (sq_nonneg _))
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden)

/-- Covariance-shaped single-stream downlink receive signal
`yBar_k = √ρ_BS gBar_k w_k s_k + √ρ_BS ∑_{j ≠ k} gBar_k w_j s_j + v_kᴴ z_k`. -/
noncomputable def shapedDownlinkSignal (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin K → Fin M → ℂ)
    (s : Fin K → ℂ) (ρBS : ℝ) (z : Fin K → Fin N → ℂ) (k : Fin K) : ℂ :=
  ((Real.sqrt ρBS : ℝ) : ℂ) * quadFormVec (v k) (H k) (w k) * s k +
    ((Real.sqrt ρBS : ℝ) : ℂ) *
      (∑ j ∈ Finset.univ.erase k, quadFormVec (v k) (H k) (w j) * s j) +
    ∑ n : Fin N, star (v k n) * z k n

theorem shapedDownlinkSignal_def (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin K → Fin M → ℂ)
    (s : Fin K → ℂ) (ρBS : ℝ) (z : Fin K → Fin N → ℂ) (k : Fin K) :
    shapedDownlinkSignal H v w s ρBS z k =
      ((Real.sqrt ρBS : ℝ) : ℂ) * quadFormVec (v k) (H k) (w k) * s k +
        ((Real.sqrt ρBS : ℝ) : ℂ) *
          (∑ j ∈ Finset.univ.erase k, quadFormVec (v k) (H k) (w j) * s j) +
        ∑ n : Fin N, star (v k n) * z k n := by rfl

/-- Covariance-shaped single-stream downlink sum rate `RBar` under perfect UE CSI. -/
noncomputable def shapedSumRate (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin K → Fin M → ℂ) (varrhoBS : ℝ) : ℝ :=
  ∑ k : Fin K,
    Real.logb 2 (1 +
      ‖quadFormVec (v k) (H k) (w k)‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v k) (H k) (w j)‖ ^ 2) +
          (1 / varrhoBS) * ‖v k‖ ^ 2))

theorem shapedSumRate_def (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin K → Fin M → ℂ) (varrhoBS : ℝ) :
    shapedSumRate H v w varrhoBS =
      ∑ k : Fin K,
        Real.logb 2 (1 +
          ‖quadFormVec (v k) (H k) (w k)‖ ^ 2 /
            ((∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v k) (H k) (w j)‖ ^ 2) +
              (1 / varrhoBS) * ‖v k‖ ^ 2)) := by rfl

/-- Nonnegativity of `shapedSumRate` for `0 ≤ varrhoBS`. -/
theorem shapedSumRate_nonneg (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin K → Fin M → ℂ)
    {varrhoBS : ℝ} (hvar : 0 ≤ varrhoBS) : 0 ≤ shapedSumRate H v w varrhoBS := by
  rw [shapedSumRate_def]
  refine Finset.sum_nonneg fun k _ ↦ Real.logb_nonneg (by norm_num) ?_
  have hden : 0 ≤ (∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v k) (H k) (w j)‖ ^ 2) +
      (1 / varrhoBS) * ‖v k‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (div_nonneg zero_le_one hvar) (sq_nonneg _))
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden)

/-- Single-stream specialization (`L_k = 1`): `multiStreamSumRate` coincides with
`shapedSumRate`. -/
theorem multiStreamSumRate_one_eq_shapedSumRate
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (W : Fin K → Matrix (Fin M) (Fin 1) ℂ)
    (V : Fin K → Fin 1 → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ) :
    multiStreamSumRate H W V varrhoBS =
      shapedSumRate H (fun k ↦ V k 0) (fun j m ↦ W j m 0) varrhoBS := by
  simp only [multiStreamSumRate_def, shapedSumRate_def, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 4
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin K ↦
      if (⟨j, (0 : Fin 1)⟩ : Σ _ : Fin K, Fin 1) = ⟨k, 0⟩ then (0 : ℝ)
      else ‖quadFormVec (V k 0) (H k) (fun m ↦ W j m 0)‖ ^ 2)
    (Finset.mem_univ k)]
  have hk_self :
      (if (⟨k, (0 : Fin 1)⟩ : Σ _ : Fin K, Fin 1) = ⟨k, 0⟩ then (0 : ℝ)
        else ‖quadFormVec (V k 0) (H k) (fun m ↦ W k m 0)‖ ^ 2) = 0 := by simp
  rw [hk_self, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : (⟨j, (0 : Fin 1)⟩ : Σ _ : Fin K, Fin 1) ≠ ⟨k, 0⟩ := fun heq ↦
    (Finset.mem_erase.mp hj).1 (by injection heq)
  simp [hne]

/-- Use-and-then-forget (UatF) effective downlink noise
`z_k' = √ρ_BS (gBar_k w_k - 𝔼[gBar_k w_k]) s_k + √ρ_BS ∑_{j ≠ k} gBar_k w_j s_j + v_kᴴ z_k`. -/
noncomputable def uatfEffectiveNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) (ω : Ω) : ℂ :=
  let mean_gkk : ℂ := ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ
  ((Real.sqrt ρBS : ℝ) : ℂ) * (quadFormVec (v k) (H ω k) (w ω k) - mean_gkk) * s ω k +
    ((Real.sqrt ρBS : ℝ) : ℂ) *
      (∑ j ∈ Finset.univ.erase k, quadFormVec (v k) (H ω k) (w ω j) * s ω j) +
    ∑ n : Fin N, star (v k n) * z ω k n

theorem uatfEffectiveNoise_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) (ω : Ω) :
    uatfEffectiveNoise μ H v w s ρBS z k ω =
      ((Real.sqrt ρBS : ℝ) : ℂ) *
          (quadFormVec (v k) (H ω k) (w ω k) - ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ) *
          s ω k +
        ((Real.sqrt ρBS : ℝ) : ℂ) *
          (∑ j ∈ Finset.univ.erase k, quadFormVec (v k) (H ω k) (w ω j) * s ω j) +
        ∑ n : Fin N, star (v k n) * z ω k n := by rfl

/-- UatF signal-plus-effective-noise decomposition
`yBar_k = √ρ_BS 𝔼[gBar_k w_k] s_k + z_k'`. -/
theorem shapedDownlinkSignal_eq_mean_add_effNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) (ω : Ω) :
    shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k =
      ((Real.sqrt ρBS : ℝ) : ℂ) * (∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ) * s ω k +
        uatfEffectiveNoise μ H v w s ρBS z k ω := by
  simp only [shapedDownlinkSignal_def, uatfEffectiveNoise_def]; ring

private lemma measurable_quadFormVec_on_pair (v : EuclideanSpace ℂ (Fin N)) (k j : Fin K) :
    Measurable fun p : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) ↦
      quadFormVec v (p.1 k) (p.2 j) := by
  simp_rw [quadFormVec_eq_double_sum]
  refine Finset.measurable_sum Finset.univ fun n _ ↦ Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hH : Measurable fun p : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) ↦
      p.1 k n m :=
    (((measurable_pi_apply m).comp (measurable_pi_apply n)).comp
      (Matrix.ofMeasurableEquiv (Fin N) (Fin M) ℂ).symm.measurable).comp
      ((measurable_pi_apply k).comp measurable_fst)
  have hw : Measurable fun p : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) ↦
      p.2 j m := by fun_prop
  exact (measurable_const.mul hH).mul hw

private noncomputable def uatfCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (ρBS : ℝ) (k j : Fin K) (ω : Ω) : ℂ :=
  ((Real.sqrt ρBS : ℝ) : ℂ) *
    if j = k then quadFormVec (v k) (H ω k) (w ω k) - ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ
    else quadFormVec (v k) (H ω k) (w ω j)

private lemma uatfEffectiveNoise_eq_sum_uatfCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) (ω : Ω) :
    uatfEffectiveNoise μ H v w s ρBS z k ω =
      (∑ j : Fin K, uatfCoeff μ H v w ρBS k j ω * s ω j) +
        ∑ n : Fin N, star (v k n) * z ω k n := by
  rw [uatfEffectiveNoise_def, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ uatfCoeff μ H v w ρBS k j ω * s ω j) (Finset.mem_univ k)]
  simp only [uatfCoeff, ↓reduceIte, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1, mul_assoc]

private lemma memLp_uatfCoeff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ) (ρBS : ℝ) (k j : Fin K)
    (hg : ∀ i, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω i)) 2 μ) :
    MemLp (uatfCoeff μ H v w ρBS k j) 2 μ := by
  unfold uatfCoeff
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    exact ((hg k).sub (memLp_const _)).const_mul _
  · simp only [hjk, ↓reduceIte]
    exact (hg j).const_mul _

private lemma indepFun_uatfCoeff_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) (ρBS : ℝ) (k j : Fin K)
    {β : Type*} [MeasurableSpace β] {ψ : (Fin K → ℂ) → β} (hψ : Measurable ψ)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s μ) :
    IndepFun (uatfCoeff μ H v w ρBS k j) (fun ω ↦ ψ (s ω)) μ := by
  let mean_gkk : ℂ := ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ
  let φ : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) → ℂ := fun p ↦
    ((Real.sqrt ρBS : ℝ) : ℂ) *
      if j = k then quadFormVec (v k) (p.1 k) (p.2 k) - mean_gkk
      else quadFormVec (v k) (p.1 k) (p.2 j)
  have hφ : Measurable φ := by
    by_cases hjk : j = k
    · simp only [φ, hjk, ↓reduceIte]
      exact measurable_const.mul ((measurable_quadFormVec_on_pair (v k) k k).sub measurable_const)
    · simp only [φ, hjk, ↓reduceIte]
      exact measurable_const.mul (measurable_quadFormVec_on_pair (v k) k j)
  exact hIndep_s.comp hφ hψ

/-- Zero-mean property `𝔼[z_k'] = 0` of the UatF effective noise under zero-mean symbols `s`
independent of `(H, w)` and zero-mean receiver noise `z_k`. -/
theorem integral_uatfEffectiveNoise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ)
    (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s μ)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 μ)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 μ)
    (hz_int : ∀ n, Integrable (fun ω ↦ z ω k n) μ)
    (hs_mean : ∀ j, ∫ ω, s ω j ∂μ = 0) (hz_mean : ∀ n, ∫ ω, z ω k n ∂μ = 0) :
    ∫ ω, uatfEffectiveNoise μ H v w s ρBS z k ω ∂μ = 0 := by
  simp_rw [uatfEffectiveNoise_eq_sum_uatfCoeff]
  have hcs_int : ∀ j : Fin K, Integrable (fun ω ↦ uatfCoeff μ H v w ρBS k j ω * s ω j) μ :=
    fun j ↦ (indepFun_uatfCoeff_fun H v w s ρBS k j (measurable_pi_apply j) hIndep_s).integrable_mul
      ((memLp_uatfCoeff H v w ρBS k j hg_memLp).integrable one_le_two)
      ((hs_memLp j).integrable one_le_two)
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hcs_int j)
      (integrable_finsetSum Finset.univ fun n _ ↦ (hz_int n).const_mul _),
    integral_finsetSum Finset.univ fun j _ ↦ hcs_int j,
    integral_finsetSum Finset.univ fun n _ ↦ (hz_int n).const_mul _]
  have h1 : (∑ j : Fin K, ∫ ω, uatfCoeff μ H v w ρBS k j ω * s ω j ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(indepFun_uatfCoeff_fun H v w s ρBS k j (measurable_pi_apply j)
      hIndep_s).integral_fun_mul_eq_mul_integral
      ((memLp_uatfCoeff H v w ρBS k j hg_memLp).integrable one_le_two).aestronglyMeasurable
      ((hs_memLp j).integrable one_le_two).aestronglyMeasurable, hs_mean j, mul_zero]
  have h2 : (∑ n : Fin N, ∫ ω, star (v k n) * z ω k n ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_const_mul, hz_mean n, mul_zero]
  rw [h1, h2, add_zero]

/-- Orthogonality `𝔼[z_k' * star(s_k)] = 0` between the UatF effective noise `z_k'` and the
desired transmit symbol `s_k`. -/
theorem integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ)
    (s : Ω → Fin K → ℂ) (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s μ)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z μ)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 μ)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 μ)
    (hz_int : ∀ n, Integrable (fun ω ↦ z ω k n) μ)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂μ = if i = j then 1 else 0)
    (hz_mean : ∀ n, ∫ ω, z ω k n ∂μ = 0) :
    ∫ ω, uatfEffectiveNoise μ H v w s ρBS z k ω * star (s ω k) ∂μ = 0 := by
  have hexp : ∀ ω, uatfEffectiveNoise μ H v w s ρBS z k ω * star (s ω k) =
      (∑ j : Fin K, uatfCoeff μ H v w ρBS k j ω * (s ω j * star (s ω k))) +
        ∑ n : Fin N, star (v k n) * (star (s ω k) * z ω k n) := by
    intro ω
    rw [uatfEffectiveNoise_eq_sum_uatfCoeff, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hexp]
  have hss_int : ∀ j : Fin K, Integrable (fun ω ↦ s ω j * star (s ω k)) μ :=
    fun j ↦ (hs_memLp j).integrable_mul (hs_memLp k).star
  have hind_cs : ∀ j : Fin K,
      IndepFun (uatfCoeff μ H v w ρBS k j) (fun ω ↦ s ω j * star (s ω k)) μ := fun j ↦
    indepFun_uatfCoeff_fun H v w s ρBS k j (ψ := fun s₀ : Fin K → ℂ ↦ s₀ j * star (s₀ k))
      (by fun_prop) hIndep_s
  have hcs_int : ∀ j : Fin K,
      Integrable (fun ω ↦ uatfCoeff μ H v w ρBS k j ω * (s ω j * star (s ω k))) μ := fun j ↦
    (hind_cs j).integrable_mul ((memLp_uatfCoeff H v w ρBS k j hg_memLp).integrable one_le_two)
      (hss_int j)
  have hind_sz : ∀ n : Fin N, IndepFun (fun ω ↦ star (s ω k)) (fun ω ↦ z ω k n) μ := fun n ↦
    hIndep_z.comp
      (φ := fun q : ((Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ)) × (Fin K → ℂ) ↦
        star (q.2 k))
      (ψ := fun z₀ : Fin K → Fin N → ℂ ↦ z₀ k n) (by fun_prop) (by fun_prop)
  have hsz_int : ∀ n : Fin N, Integrable (fun ω ↦ star (s ω k) * z ω k n) μ := fun n ↦
    (hind_sz n).integrable_mul ((hs_memLp k).star.integrable one_le_two) (hz_int n)
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hcs_int j)
      (integrable_finsetSum Finset.univ fun n _ ↦ (hsz_int n).const_mul _),
    integral_finsetSum Finset.univ fun j _ ↦ hcs_int j,
    integral_finsetSum Finset.univ fun n _ ↦ (hsz_int n).const_mul _]
  have h1 : (∑ j : Fin K, ∫ ω, uatfCoeff μ H v w ρBS k j ω * (s ω j * star (s ω k)) ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(hind_cs j).integral_fun_mul_eq_mul_integral
      ((memLp_uatfCoeff H v w ρBS k j hg_memLp).integrable one_le_two).aestronglyMeasurable
      (hss_int j).aestronglyMeasurable, hs_cov j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [uatfCoeff, ↓reduceIte, mul_one, integral_const_mul]
      rw [integral_sub ((hg_memLp j).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    · simp [hjk]
  have h2 : (∑ n : Fin N, ∫ ω, star (v k n) * (star (s ω k) * z ω k n) ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_const_mul,
      (hind_sz n).integral_fun_mul_eq_mul_integral
        ((hs_memLp k).star.integrable one_le_two).aestronglyMeasurable
        (hz_int n).aestronglyMeasurable, hz_mean n, mul_zero, mul_zero]
  rw [h1, h2, add_zero]

/-- Exact variance `𝔼[‖z_k'‖^2] = ρ_BS (Var[gBar_k w_k] + ∑_{j ≠ k} 𝔼[‖gBar_k w_j‖^2]) +
σ_UE^2 ‖v_k‖^2` of the UatF effective noise. -/
theorem integral_norm_uatfEffectiveNoise_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ)
    (s : Ω → Fin K → ℂ) {ρBS : ℝ} (hρ : 0 ≤ ρBS) (σUE : ℝ) (z : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s μ)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z μ)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 μ)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 μ)
    (hz_memLp : ∀ n, MemLp (fun ω ↦ z ω k n) 2 μ)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂μ = if i = j then 1 else 0)
    (hz_mean : ∀ n, ∫ ω, z ω k n ∂μ = 0)
    (hz_cov : ∀ m n, ∫ ω, z ω k m * star (z ω k n) ∂μ =
      if m = n then ((σUE ^ 2 : ℝ) : ℂ) else 0) :
    ∫ ω, ‖uatfEffectiveNoise μ H v w s ρBS z k ω‖ ^ 2 ∂μ =
      ρBS * ((∫ ω, ‖quadFormVec (v k) (H ω k) (w ω k) -
            ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ‖ ^ 2 ∂μ) +
          ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (w ω j)‖ ^ 2 ∂μ) +
        σUE ^ 2 * ‖v k‖ ^ 2 := by
  let A : Ω → ℂ := fun ω ↦ ∑ j : Fin K, uatfCoeff μ H v w ρBS k j ω * s ω j
  let B : Ω → ℂ := fun ω ↦ ∑ n : Fin N, star (v k n) * z ω k n
  have hnorm_re : ∀ u : ℂ, ‖u‖ ^ 2 = (u * star u).re := fun u ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hAB_point : ∀ ω, ‖uatfEffectiveNoise μ H v w s ρBS z k ω‖ ^ 2 =
      (A ω * star (A ω)).re + (B ω * star (B ω)).re + ((A ω * star (B ω)).re +
        (B ω * star (A ω)).re) := by
    intro ω
    rw [uatfEffectiveNoise_eq_sum_uatfCoeff, hnorm_re]
    simp only [A, B, add_mul, mul_add, star_add, Complex.add_re]
    ring
  have hc_lp : ∀ j, MemLp (uatfCoeff μ H v w ρBS k j) 2 μ :=
    fun j ↦ memLp_uatfCoeff H v w ρBS k j hg_memLp
  have hcc_int : ∀ i j,
      Integrable (fun ω ↦ uatfCoeff μ H v w ρBS k i ω * star (uatfCoeff μ H v w ρBS k j ω)) μ :=
    fun i j ↦ (hc_lp i).integrable_mul (hc_lp j).star
  have hss_int : ∀ i j, Integrable (fun ω ↦ s ω i * star (s ω j)) μ :=
    fun i j ↦ (hs_memLp i).integrable_mul (hs_memLp j).star
  have hind_cc_ss : ∀ i j : Fin K,
      IndepFun (fun ω ↦ uatfCoeff μ H v w ρBS k i ω * star (uatfCoeff μ H v w ρBS k j ω))
        (fun ω ↦ s ω i * star (s ω j)) μ := by
    intro i j
    let mean_gkk : ℂ := ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ
    let φ1 : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) → ℂ := fun p ↦
      ((Real.sqrt ρBS : ℝ) : ℂ) *
        if i = k then quadFormVec (v k) (p.1 k) (p.2 k) - mean_gkk
        else quadFormVec (v k) (p.1 k) (p.2 i)
    let φ2 : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) → ℂ := fun p ↦
      ((Real.sqrt ρBS : ℝ) : ℂ) *
        if j = k then quadFormVec (v k) (p.1 k) (p.2 k) - mean_gkk
        else quadFormVec (v k) (p.1 k) (p.2 j)
    have hφ1 : Measurable φ1 := by
      by_cases hik : i = k <;> simp only [φ1, hik, ↓reduceIte]
      · exact measurable_const.mul ((measurable_quadFormVec_on_pair (v k) k k).sub measurable_const)
      · exact measurable_const.mul (measurable_quadFormVec_on_pair (v k) k i)
    have hφ2 : Measurable φ2 := by
      by_cases hjk : j = k <;> simp only [φ2, hjk, ↓reduceIte]
      · exact measurable_const.mul ((measurable_quadFormVec_on_pair (v k) k k).sub measurable_const)
      · exact measurable_const.mul (measurable_quadFormVec_on_pair (v k) k j)
    exact hIndep_s.comp (ψ := fun s₀ : Fin K → ℂ ↦ s₀ i * star (s₀ j))
      (hφ1.mul (continuous_star.measurable.comp hφ2)) (by fun_prop)
  have hAA_term_int : ∀ i j : Fin K, Integrable (fun ω ↦
      (uatfCoeff μ H v w ρBS k i ω * star (uatfCoeff μ H v w ρBS k j ω)) *
        (s ω i * star (s ω j))) μ :=
    fun i j ↦ (hind_cc_ss i j).integrable_mul (hcc_int i j) (hss_int i j)
  have hAA_eq : ∀ ω, A ω * star (A ω) = ∑ i : Fin K, ∑ j : Fin K,
      (uatfCoeff μ H v w ρBS k i ω * star (uatfCoeff μ H v w ρBS k j ω)) *
        (s ω i * star (s ω j)) := fun ω ↦ by
    simp only [A, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hAA_int : Integrable (fun ω ↦ A ω * star (A ω)) μ := by
    simp_rw [hAA_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hAA_term_int i j
  have hBB_eq : ∀ ω, B ω * star (B ω) = ∑ m : Fin N, ∑ n : Fin N,
      (star (v k m) * v k n) * (z ω k m * star (z ω k n)) := fun ω ↦ by
    simp only [B, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hzz_int : ∀ m n : Fin N, Integrable (fun ω ↦ z ω k m * star (z ω k n)) μ :=
    fun m n ↦ (hz_memLp m).integrable_mul (hz_memLp n).star
  have hBB_int : Integrable (fun ω ↦ B ω * star (B ω)) μ := by
    simp_rw [hBB_eq]
    exact integrable_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ (hzz_int m n).const_mul _
  have hA_int : Integrable A μ := integrable_finsetSum Finset.univ fun j _ ↦
    (indepFun_uatfCoeff_fun H v w s ρBS k j (measurable_pi_apply j) hIndep_s).integrable_mul
      ((hc_lp j).integrable one_le_two) ((hs_memLp j).integrable one_le_two)
  have hB_int : Integrable B μ := integrable_finsetSum Finset.univ fun n _ ↦
    ((hz_memLp n).integrable one_le_two).const_mul _
  have hBstar_int : Integrable (fun ω ↦ star (B ω)) μ := by
    simp only [B, star_sum, star_mul', star_star]
    exact integrable_finsetSum Finset.univ fun n _ ↦
      ((hz_memLp n).star.integrable one_le_two).const_mul _
  have hind_AB : IndepFun A (fun ω ↦ star (B ω)) μ := by
    let mean_gkk : ℂ := ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ
    have hφA : Measurable fun q : ((Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ)) ×
        (Fin K → ℂ) ↦ ∑ j : Fin K, (((Real.sqrt ρBS : ℝ) : ℂ) *
          if j = k then quadFormVec (v k) (q.1.1 k) (q.1.2 k) - mean_gkk
          else quadFormVec (v k) (q.1.1 k) (q.1.2 j)) * q.2 j := by
      refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_
        ((measurable_pi_apply j).comp measurable_snd)
      by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte]
      · exact measurable_const.mul
          (((measurable_quadFormVec_on_pair (v k) k k).comp measurable_fst).sub measurable_const)
      · exact measurable_const.mul ((measurable_quadFormVec_on_pair (v k) k j).comp measurable_fst)
    have hψB : Measurable fun z₀ : Fin K → Fin N → ℂ ↦
        star (∑ n : Fin N, star (v k n) * z₀ k n) := by
      fun_prop
    exact hIndep_z.comp hφA hψB
  have hAB_int : Integrable (fun ω ↦ A ω * star (B ω)) μ :=
    hind_AB.integrable_mul hA_int hBstar_int
  have hBA_eq : ∀ ω, (B ω * star (A ω)).re = (A ω * star (B ω)).re := fun ω ↦ by
    have hst : star (A ω * star (B ω)) = B ω * star (A ω) := by simp [mul_comm]
    rw [← hst, RCLike.star_def, Complex.conj_re]
  have hAB_zero : ∫ ω, A ω * star (B ω) ∂μ = 0 := by
    rw [hind_AB.integral_fun_mul_eq_mul_integral hA_int.aestronglyMeasurable
      hBstar_int.aestronglyMeasurable]
    have hB_zero : ∫ ω, star (B ω) ∂μ = 0 := by
      simp only [B, star_sum, star_mul', star_star]
      have hint_n : ∀ n : Fin N, Integrable (fun ω ↦ (v k).ofLp n * star (z ω k n)) μ :=
        fun n ↦ ((hz_memLp n).star.integrable one_le_two).const_mul ((v k).ofLp n)
      rw [integral_finsetSum Finset.univ fun n _ ↦ hint_n n]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_const_mul, RCLike.star_def, integral_conj, hz_mean n, map_zero, mul_zero]
    rw [hB_zero, mul_zero]
  have hAA_val : (∫ ω, A ω * star (A ω) ∂μ).re =
      ρBS * ((∫ ω, ‖quadFormVec (v k) (H ω k) (w ω k) -
            ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ‖ ^ 2 ∂μ) +
          ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (w ω j)‖ ^ 2 ∂μ) := by
    simp_rw [hAA_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hAA_term_int i j]
    have hsum : (∑ i : Fin K, ∫ ω, ∑ j : Fin K,
        (uatfCoeff μ H v w ρBS k i ω * star (uatfCoeff μ H v w ρBS k j ω)) *
          (s ω i * star (s ω j)) ∂μ) =
        ∑ i : Fin K, ∫ ω, uatfCoeff μ H v w ρBS k i ω *
          star (uatfCoeff μ H v w ρBS k i ω) ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hAA_term_int i j, Finset.sum_eq_single i]
      · rw [(hind_cc_ss i i).integral_fun_mul_eq_mul_integral (hcc_int i i).aestronglyMeasurable
          (hss_int i i).aestronglyMeasurable, hs_cov i i,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · intro j _ hji
        rw [(hind_cc_ss i j).integral_fun_mul_eq_mul_integral (hcc_int i j).aestronglyMeasurable
          (hss_int i j).aestronglyMeasurable, hs_cov i j,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, Complex.re_sum]
    have hre_each : ∀ i : Fin K, (∫ ω, uatfCoeff μ H v w ρBS k i ω *
        star (uatfCoeff μ H v w ρBS k i ω) ∂μ).re =
        ∫ ω, ‖uatfCoeff μ H v w ρBS k i ω‖ ^ 2 ∂μ := fun i ↦ by
      have hi := (Complex.reCLM.integral_comp_comm (hcc_int i i)).symm
      simpa [hnorm_re] using hi
    simp_rw [hre_each]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∫ ω, ‖uatfCoeff μ H v w ρBS k i ω‖ ^ 2 ∂μ)
      (Finset.mem_univ k), mul_add, Finset.mul_sum]
    have hsqrt_sq : ‖((Real.sqrt ρBS : ℝ) : ℂ)‖ ^ 2 = ρBS := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hρ]
    congr 1
    · rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [uatfCoeff, ↓reduceIte, norm_mul, mul_pow, hsqrt_sq]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [uatfCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1,
        norm_mul, mul_pow, hsqrt_sq]
  have hBB_val : (∫ ω, B ω * star (B ω) ∂μ).re = σUE ^ 2 * ‖v k‖ ^ 2 := by
    simp_rw [hBB_eq]
    rw [integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ (hzz_int m n).const_mul _]
    have hsum : (∑ m : Fin N, ∫ ω, ∑ n : Fin N,
        (star (v k m) * v k n) * (z ω k m * star (z ω k n)) ∂μ) =
        ∑ m : Fin N, (star (v k m) * v k m) * ((σUE ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun n _ ↦ (hzz_int m n).const_mul _,
        Finset.sum_eq_single m]
      · rw [integral_const_mul, hz_cov m m, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro n _ hnm
        rw [integral_const_mul, hz_cov m n, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnm,
          mul_zero]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hsum, Complex.re_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm (star (v k m)), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  simp_rw [hAB_point, hBA_eq]
  have hre_AA : Integrable (fun ω ↦ (A ω * star (A ω)).re) μ :=
    Complex.reCLM.integrable_comp hAA_int
  have hre_BB : Integrable (fun ω ↦ (B ω * star (B ω)).re) μ :=
    Complex.reCLM.integrable_comp hBB_int
  have hre_AB : Integrable (fun ω ↦ (A ω * star (B ω)).re) μ :=
    Complex.reCLM.integrable_comp hAB_int
  have h_re_int :
      (∫ ω, (A ω * star (A ω)).re + (B ω * star (B ω)).re +
          ((A ω * star (B ω)).re + (A ω * star (B ω)).re) ∂μ) =
        (∫ ω, (A ω * star (A ω)).re ∂μ) + (∫ ω, (B ω * star (B ω)).re ∂μ) +
          ((∫ ω, (A ω * star (B ω)).re ∂μ) + (∫ ω, (A ω * star (B ω)).re ∂μ)) := by
    have h1 := integral_add (hre_AA.add hre_BB) (hre_AB.add hre_AB)
    have h2 := integral_add hre_AA hre_BB
    have h3 := integral_add hre_AB hre_AB
    dsimp only [Pi.add_apply] at h1 h2 h3
    rw [h1, h2, h3]
  rw [h_re_int]
  have hiAA : ∫ ω, (A ω * star (A ω)).re ∂μ = (∫ ω, A ω * star (A ω) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hAA_int
  have hiBB : ∫ ω, (B ω * star (B ω)).re ∂μ = (∫ ω, B ω * star (B ω) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hBB_int
  have hiAB : ∫ ω, (A ω * star (B ω)).re ∂μ = 0 := by
    have h := Complex.reCLM.integral_comp_comm hAB_int
    simp only [Complex.reCLM_apply] at h
    rw [h, hAB_zero, Complex.zero_re]
  rw [hiAA, hiBB, hiAB, add_zero, add_zero, hAA_val, hBB_val]

/-- Use-and-then-forget (UatF) effective downlink SINR `γ_k`. -/
noncomputable def effectiveSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (varrhoBS : ℝ) (k : Fin K) : ℝ :=
  let gkk : Ω → ℂ := fun ω ↦ quadFormVec (v k) (H ω k) (w ω k)
  let mean_gkk : ℂ := ∫ ω, gkk ω ∂μ
  let var_gkk : ℝ := ∫ ω, ‖gkk ω - mean_gkk‖ ^ 2 ∂μ
  let interf : ℝ := ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (w ω j)‖ ^ 2 ∂μ
  ‖mean_gkk‖ ^ 2 / (var_gkk + interf + (1 / varrhoBS) * ‖v k‖ ^ 2)

theorem effectiveSINR_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (varrhoBS : ℝ) (k : Fin K) :
    effectiveSINR μ H v w varrhoBS k =
      let gkk : Ω → ℂ := fun ω ↦ quadFormVec (v k) (H ω k) (w ω k)
      let mean_gkk : ℂ := ∫ ω, gkk ω ∂μ
      let var_gkk : ℝ := ∫ ω, ‖gkk ω - mean_gkk‖ ^ 2 ∂μ
      let interf : ℝ :=
        ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (w ω j)‖ ^ 2 ∂μ
      ‖mean_gkk‖ ^ 2 / (var_gkk + interf + (1 / varrhoBS) * ‖v k‖ ^ 2) := by rfl

/-- `effectiveSINR` is nonnegative whenever `0 ≤ varrhoBS`. -/
theorem effectiveSINR_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) {varrhoBS : ℝ} (hvar : 0 ≤ varrhoBS) (k : Fin K) :
    0 ≤ effectiveSINR μ H v w varrhoBS k := by
  rw [effectiveSINR_def]; dsimp only
  refine div_nonneg (sq_nonneg _) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · exact mul_nonneg (div_nonneg zero_le_one hvar) (sq_nonneg _)

/-- Dividing the desired UatF signal power `𝔼[‖√ρ_BS 𝔼[gBar_k w_k] s_k‖^2]` by the effective
noise variance `𝔼[‖z_k'‖^2]` with `varrho_BS = ρ_BS / σ_UE^2` yields `effectiveSINR`. -/
theorem effectiveSINR_eq_signal_div_uatfEffectiveNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ)
    (s : Ω → Fin K → ℂ) {ρBS σUE : ℝ} (hρ : 0 < ρBS) (hσ : 0 < σUE)
    (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s μ)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z μ)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 μ)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 μ)
    (hz_memLp : ∀ n, MemLp (fun ω ↦ z ω k n) 2 μ)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂μ = if i = j then 1 else 0)
    (hz_mean : ∀ n, ∫ ω, z ω k n ∂μ = 0)
    (hz_cov : ∀ m n, ∫ ω, z ω k m * star (z ω k n) ∂μ =
      if m = n then ((σUE ^ 2 : ℝ) : ℂ) else 0) :
    (∫ ω, ‖((Real.sqrt ρBS : ℝ) : ℂ) *
          (∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ) * s ω k‖ ^ 2 ∂μ) /
        (∫ ω, ‖uatfEffectiveNoise μ H v w s ρBS z k ω‖ ^ 2 ∂μ) =
      effectiveSINR μ H v w (ρBS / σUE ^ 2) k := by
  have hsk_sq : ∫ ω, ‖s ω k‖ ^ 2 ∂μ = 1 := by
    have hss : Integrable (fun ω ↦ s ω k * star (s ω k)) μ :=
      (hs_memLp k).integrable_mul (hs_memLp k).star
    have hre := (Complex.reCLM.integral_comp_comm hss).symm
    simp only [Complex.reCLM_apply] at hre
    have hpt : ∀ ω, (s ω k * star (s ω k)).re = ‖s ω k‖ ^ 2 := fun ω ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hpt] at hre
    rw [← hre, hs_cov k k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.one_re]
  have hsig : (∫ ω, ‖((Real.sqrt ρBS : ℝ) : ℂ) *
        (∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ) * s ω k‖ ^ 2 ∂μ) =
      ρBS * ‖∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ‖ ^ 2 := by
    have hpt : ∀ ω, ‖((Real.sqrt ρBS : ℝ) : ℂ) *
        (∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ) * s ω k‖ ^ 2 =
        (ρBS * ‖∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂μ‖ ^ 2) * ‖s ω k‖ ^ 2 := fun ω ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt hρ.le]
    simp_rw [hpt, integral_const_mul, hsk_sq, mul_one]
  rw [hsig, integral_norm_uatfEffectiveNoise_sq H v w s hρ.le σUE z k hIndep_s hIndep_z
    hg_memLp hs_memLp hz_memLp hs_cov hz_mean hz_cov, effectiveSINR_def]
  dsimp only
  have hnoise_eq : σUE ^ 2 * ‖v k‖ ^ 2 = ρBS * ((1 / (ρBS / σUE ^ 2)) * ‖v k‖ ^ 2) := by
    have hρ_ne : ρBS ≠ 0 := hρ.ne'
    have hσ_ne : σUE ≠ 0 := hσ.ne'
    field_simp [hρ_ne, hσ_ne]
  rw [hnoise_eq, ← mul_add, mul_div_mul_left _ _ hρ.ne']

/-- MRT effective downlink SINR `γ_k` before closed-form Gaussian moment evaluation. -/
noncomputable def mrtEffectiveSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (gBarHatHerm : Ω → Fin K → Fin M → ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ) (k : Fin K) : ℝ :=
  let gkk : Ω → ℂ := fun ω ↦ quadFormVec (v k) (H ω k) (gBarHatHerm ω k)
  let mean_gkk : ℂ := ∫ ω, gkk ω ∂μ
  let var_gkk : ℝ := ∫ ω, ‖gkk ω - mean_gkk‖ ^ 2 ∂μ
  let interf : ℝ :=
    ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2 ∂μ
  let normHBarSq : ℝ := ∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ
  ‖mean_gkk‖ ^ 2 / (var_gkk + interf + (1 / varrhoBS) * ‖v k‖ ^ 2 * normHBarSq)

theorem mrtEffectiveSINR_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (gBarHatHerm : Ω → Fin K → Fin M → ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ) (k : Fin K) :
    mrtEffectiveSINR μ H gBarHatHerm v varrhoBS k =
      let gkk : Ω → ℂ := fun ω ↦ quadFormVec (v k) (H ω k) (gBarHatHerm ω k)
      let mean_gkk : ℂ := ∫ ω, gkk ω ∂μ
      let var_gkk : ℝ := ∫ ω, ‖gkk ω - mean_gkk‖ ^ 2 ∂μ
      let interf : ℝ :=
        ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2 ∂μ
      let normHBarSq : ℝ := ∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ
      ‖mean_gkk‖ ^ 2 / (var_gkk + interf + (1 / varrhoBS) * ‖v k‖ ^ 2 * normHBarSq) := by rfl

/-- `mrtEffectiveSINR` is nonnegative whenever `0 ≤ varrhoBS`. -/
theorem mrtEffectiveSINR_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (gBarHatHerm : Ω → Fin K → Fin M → ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) {varrhoBS : ℝ} (hvar : 0 ≤ varrhoBS) (k : Fin K) :
    0 ≤ mrtEffectiveSINR μ H gBarHatHerm v varrhoBS k := by
  rw [mrtEffectiveSINR_def]; dsimp only
  refine div_nonneg (sq_nonneg _) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · refine mul_nonneg (mul_nonneg (div_nonneg zero_le_one hvar) (sq_nonneg _)) ?_
    exact Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **MRT Effective SINR Identity**: under MRT precoding `W = gBarHatHerm / √(𝔼[‖HBar‖_F^2])`,
the UatF effective SINR `effectiveSINR` reduces identically to `mrtEffectiveSINR`. -/
theorem effectiveSINR_mrt_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (gBarHatHerm : Ω → Fin K → Fin M → ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (varrhoBS : ℝ)
    (hnorm : 0 < ∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ)
    (k : Fin K) :
    let normHBarSq : ℝ := ∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ
    let wMRT : Ω → Fin K → Fin M → ℂ :=
      fun ω j ↦ (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) • gBarHatHerm ω j
    effectiveSINR μ H v wMRT varrhoBS k = mrtEffectiveSINR μ H gBarHatHerm v varrhoBS k := by
  intro normHBarSq wMRT
  let c : ℝ := (Real.sqrt normHBarSq)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hnorm)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = normHBarSq⁻¹ := by rw [inv_pow, Real.sq_sqrt hnorm.le]
  have hq : ∀ ω j, quadFormVec (v k) (H ω k) (wMRT ω j) =
      (c : ℂ) * quadFormVec (v k) (H ω k) (gBarHatHerm ω j) := fun ω j ↦ by
    simp only [wMRT, quadFormVec_smul_right, c]
  have hmean : (∫ ω, quadFormVec (v k) (H ω k) (wMRT ω k) ∂μ) =
      (c : ℂ) * ∫ ω, quadFormVec (v k) (H ω k) (gBarHatHerm ω k) ∂μ := by
    simp_rw [hq, integral_const_mul]
  have hmean_norm : ‖∫ ω, quadFormVec (v k) (H ω k) (wMRT ω k) ∂μ‖ ^ 2 =
      c ^ 2 * ‖∫ ω, quadFormVec (v k) (H ω k) (gBarHatHerm ω k) ∂μ‖ ^ 2 := by
    rw [hmean, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hvar : (∫ ω, ‖quadFormVec (v k) (H ω k) (wMRT ω k) -
        ∫ ω', quadFormVec (v k) (H ω' k) (wMRT ω' k) ∂μ‖ ^ 2 ∂μ) =
      c ^ 2 * (∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω k) -
        ∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ‖ ^ 2 ∂μ) := by
    rw [hmean, ← integral_const_mul (c ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hq ω k, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hinterf : (∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (wMRT ω j)‖ ^ 2 ∂μ) =
      c ^ 2 * (∑ j ∈ Finset.univ.erase k,
        ∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2 ∂μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul (c ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hq ω j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hnoise : (1 / varrhoBS) * ‖v k‖ ^ 2 =
      c ^ 2 * ((1 / varrhoBS) * ‖v k‖ ^ 2 * normHBarSq) := by
    calc
      (1 / varrhoBS) * ‖v k‖ ^ 2
          = (1 / varrhoBS) * ‖v k‖ ^ 2 * (normHBarSq⁻¹ * normHBarSq) := by
            rw [inv_mul_cancel₀ hnorm.ne', mul_one]
      _ = normHBarSq⁻¹ * ((1 / varrhoBS) * ‖v k‖ ^ 2 * normHBarSq) := by ring
      _ = c ^ 2 * ((1 / varrhoBS) * ‖v k‖ ^ 2 * normHBarSq) := by rw [hc_sq]
  rw [effectiveSINR_def, mrtEffectiveSINR_def]
  dsimp only
  rw [hmean_norm, hvar, hinterf]
  nth_rw 1 [hnoise]
  rw [← mul_add, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne)]

end DownlinkAndUatF

end Papers.arxiv_2106_07952
