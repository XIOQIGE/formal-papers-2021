module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.ApproxRoutine
public import Papers.arxiv_2109_02494.QuadratureError

import Papers.arxiv_2109_02494.ExplicitDecay

/-!
# Sample Complexity and Qualitative Error Bound

Formalization of Section 4.2 (`sec:atgss`, `main.tex:1171-1251`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

- The qualitative error-bound predicate `IsQualitativeErrorBound` (instantiated both qualitatively
  for all $\sigma, \beta, r > 0$ via `lma_error_bound` and quantitatively via
  `prop_explicit_error_constants`).
- **Theorem 4.6** (`thm_qualitative`), **Corollary 4.7** (`cor_upper_growth_estimate`), and the
  core grid truncation bound `dualApproxSum_grid_error_le` reused by `SamplingAlgorithm`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Qualitative Error Bound & Sample-Complexity Growth (Section 4.2) -/

/-- Qualitative four-term error-bound specification for reconstructing $f_\omega(p + \omega)$ on
$p \in [-s, s]$, $\omega \in [0, r]$ from noisy spectrogram samples on
$\frac{\beta}{2}\{-N, \dots, N\} \times h\{-H, \dots, H\}$. -/
def IsQualitativeErrorBound (σ β r D a b : ℝ) : Prop :=
  0 < D ∧ 0 < a ∧ 0 < b ∧
    ∀ {s h C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ} {m N : ℕ} (H : ℕ),
      0 < s → 0 < h → (∀ n : ℤ, ‖c n‖ ≤ C₀) →
      HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
      N = Nat.ceil (2 / β * (s + r / 2)) + m →
      ∀ {p ω : ℝ}, p ∈ Set.Icc (-s) s → ω ∈ Set.Icc 0 r →
        ‖tensorProd f ω (p + ω) -
            dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω‖ ≤
          D * (C₀ ^ 2 * Real.exp (-a * m) +
            C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) +
            C₀ ^ 2 * Real.exp (-b * (H * h) ^ 2) +
            h * noiseOpNorm N H η)

theorem isQualitativeErrorBound_def (σ β r D a b : ℝ) :
    IsQualitativeErrorBound σ β r D a b =
      (0 < D ∧ 0 < a ∧ 0 < b ∧
        ∀ {s h C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ} {m N : ℕ} (H : ℕ),
          0 < s → 0 < h → (∀ n : ℤ, ‖c n‖ ≤ C₀) →
          HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
          N = Nat.ceil (2 / β * (s + r / 2)) + m →
          ∀ {p ω : ℝ}, p ∈ Set.Icc (-s) s → ω ∈ Set.Icc 0 r →
            ‖tensorProd f ω (p + ω) -
                dualApproxSum σ β h N H (noisySpectrogram σ β h f η) p ω‖ ≤
              D * (C₀ ^ 2 * Real.exp (-a * m) +
                C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) +
                C₀ ^ 2 * Real.exp (-b * (H * h) ^ 2) +
                h * noiseOpNorm N H η)) := by
  unfold IsQualitativeErrorBound; rfl

/-- General instantiation of `IsQualitativeErrorBound` for all $\sigma, \beta, r > 0$ from
`lma_error_bound` and `exists_exp_decay_fourierInv_tensorDualLambda`. -/
theorem exists_isQualitativeErrorBound {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) :
    ∃ D a b : ℝ, IsQualitativeErrorBound σ β r D a b := by
  obtain ⟨K, hK, ν, hν, hdecay⟩ := exists_exp_decay_fourierInv_tensorDualLambda hσ hβ
  let Φ_β : ℝ := (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
  let D1 : ℝ := 4 * Real.sqrt Real.pi * K * Real.exp (r ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) * Φ_β
  let D2 : ℝ := 2 * Real.sqrt Real.pi * K * Real.exp (r ^ 2 / (4 * σ ^ 2) + r / σ + 1) * σ *
    (2 + 4 / (ν * β)) * Φ_β
  let D3 : ℝ := Real.sqrt Real.pi * K * Real.exp (r ^ 2 / (4 * σ ^ 2)) * σ *
    (2 + 4 / (ν * β)) * Φ_β
  let D4 : ℝ := Real.sqrt 2 * K * Real.exp (r ^ 2 / (4 * σ ^ 2)) * (2 + 4 / (ν * β))
  let D : ℝ := max (max D1 D2) (max D3 D4)
  have hD1_pos : 0 < D1 := by dsimp only [D1, Φ_β]; positivity
  have hD_pos : 0 < D := lt_of_lt_of_le hD1_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨D, ν * β / 2, 2 * Real.pi ^ 2 * σ ^ 2, hD_pos, by positivity, by positivity, ?_⟩
  intro s h C₀ c f η m N H hs hh hc hf hN p ω hp hω
  have herr := lma_error_bound (η := η) hσ hβ hr hs hh hK hν hc hf hdecay H hN hp hω
  have hω_sq : ω ^ 2 / (4 * σ ^ 2) ≤ r ^ 2 / (4 * σ ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hω.1, abs_of_pos hr]; exact hω.2)
  have hω_lin : |ω| / σ ≤ r / σ := by
    rw [abs_of_nonneg hω.1]; exact div_le_div_of_nonneg_right hω.2 hσ.le
  have hexp_r : Real.exp (ω ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) :=
    Real.exp_le_exp.mpr hω_sq
  have hexp_r2 : Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) ≤
      Real.exp (r ^ 2 / (4 * σ ^ 2) + r / σ + 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden_pos : 0 < Real.exp (1 / (σ * h)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have h1 : 4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
      Φ_β * C₀ ^ 2 * Real.exp (-(ν * β / 2) * m) ≤
      D * (C₀ ^ 2 * Real.exp (-(ν * β / 2) * m)) := by
    have hc1 : 4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
        Φ_β ≤ D := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_r (by positivity)) (by positivity))
        (by dsimp only [Φ_β]; positivity)).trans ?_
      exact (le_max_left D1 D2).trans (le_max_left _ _)
    calc 4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
          Φ_β * C₀ ^ 2 * Real.exp (-(ν * β / 2) * m)
        = (4 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (σ / (ν * β)) *
            Φ_β) * (C₀ ^ 2 * Real.exp (-(ν * β / 2) * m)) := by ring
      _ ≤ D * (C₀ ^ 2 * Real.exp (-(ν * β / 2) * m)) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
  have h2 : 2 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ *
      (2 + 4 / (ν * β)) * Φ_β * C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) ≤
      D * (C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1))) := by
    have hc2 : 2 * Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2) + |ω| / σ + 1) * σ *
        (2 + 4 / (ν * β)) * Φ_β ≤ D := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_r2 (by positivity)) hσ.le)
        (by positivity)) (by dsimp only [Φ_β]; positivity)).trans ?_
      exact (le_max_right D1 D2).trans (le_max_left _ _)
    rw [mul_assoc _ (C₀ ^ 2) _]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  have h3 : Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
      (2 + 4 / (ν * β)) * Φ_β * C₀ ^ 2 * Real.exp (-2 * (Real.pi * H * h * σ) ^ 2) ≤
      D * (C₀ ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * (H * h) ^ 2)) := by
    have hc3 : Real.sqrt Real.pi * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * σ *
        (2 + 4 / (ν * β)) * Φ_β ≤ D := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_r (by positivity)) hσ.le)
        (by positivity)) (by dsimp only [Φ_β]; positivity)).trans ?_
      exact (le_max_left D3 D4).trans (le_max_right _ _)
    rw [show -2 * (Real.pi * (H : ℝ) * h * σ) ^ 2 = -(2 * Real.pi ^ 2 * σ ^ 2) * ((H : ℝ) * h) ^ 2
      by ring, mul_assoc _ (C₀ ^ 2) _]
    exact mul_le_mul_of_nonneg_right hc3 (by positivity)
  have h4 : Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
      (2 + 4 / (ν * β)) * h * noiseOpNorm N H η ≤ D * (h * noiseOpNorm N H η) := by
    have hc4 : Real.sqrt 2 * K * Real.exp (ω ^ 2 / (4 * σ ^ 2)) * (2 + 4 / (ν * β)) ≤ D := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_r (by positivity))
        (by positivity)).trans ?_
      exact (le_max_right D3 D4).trans (le_max_right _ _)
    rw [mul_assoc _ h]
    exact mul_le_mul_of_nonneg_right hc4 (mul_nonneg hh.le (noiseOpNorm_nonneg N H η))
  exact herr.trans (by linarith [h1, h2, h3, h4])

/-- Quantitative instantiation of `IsQualitativeErrorBound` under
$\frac{\beta}{4} \le \sigma \le \frac{\beta}{2} \le 1$ and $0 < r \le 2\sigma$ from
`prop_explicit_error_constants`. -/
theorem isQualitativeErrorBound_explicit {σ β r : ℝ} (hβ : 0 < β) (hσ_lo : β / 4 ≤ σ)
    (hσ_hi : σ ≤ β / 2) (hβ_hi : β / 2 ≤ 1) (hr : 0 < r) (hr_hi : r ≤ 2 * σ) :
    IsQualitativeErrorBound σ β r
      (40000 * (2 + 16 / β) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2)
      (β / 8) (2 * Real.pi ^ 2 * σ ^ 2) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  intro s h C₀ c f η m N H hs hh hc hf hN p ω hp hω
  exact prop_explicit_error_constants hβ hσ_lo hσ_hi hβ_hi hr hr_hi hs hh hc hf H hN hp hω

/-- If $f \in V_\beta^\infty(\varphi^\sigma)$ has coefficient sequence
$c \in \ell^\infty(\mathbb{Z})$ and vanishes nowhere on a nonempty set where
$|f(t_0)| \ge \gamma > 0$, then $0 < \sup_{n \in \mathbb{Z}} \|c_n\|$. -/
theorem iSup_norm_coeff_pos_of_norm_ge {σ β γ t₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hbdd : Memℓp c ⊤) (hsum : ∀ t : ℝ, HasSum (fun n : ℤ ↦ c n * gaussianPhi σ (t - β * n)) (f t))
    (hγ : 0 < γ) (hft : γ ≤ ‖f t₀‖) :
    0 < ⨆ n : ℤ, ‖c n‖ := by
  by_contra hle
  have h0_all : ∀ n : ℤ, c n = 0 := fun n ↦ by
    have hbd := hbdd.bddAbove
    have hn : ‖c n‖ ≤ 0 := (le_ciSup hbd n).trans (le_of_not_gt hle)
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have hf0 : f t₀ = 0 := by
    have hs := hsum t₀
    simp_rw [h0_all, zero_mul] at hs
    exact hs.unique hasSum_zero
  rw [hf0, norm_zero] at hft
  linarith

private lemma gaussianShiftSupBound {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K ≥ (1 : ℝ), ∀ {C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ},
      (∀ n : ℤ, ‖c n‖ ≤ C₀) → HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
      ∀ t : ℝ, ‖f t‖ ≤ K * C₀ := by
  have hφ_w : Gabor.MemWienerShiftSpace (gaussianPhi σ) :=
    Gabor.memWienerShiftSpace_of_exp_decay (continuous_gaussianPhi σ).aestronglyMeasurable
      zero_lt_one (Real.exp_pos (σ ^ 2 / 2)).le fun t ↦ by
        rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        have hsq : 0 ≤ (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
        have habs : |t| ^ 2 = t ^ 2 := sq_abs t
        have hdiff : σ ^ 2 / 2 + -1 * |t| - -(t ^ 2 / (2 * σ ^ 2)) =
            (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']; linarith
        linarith
  obtain ⟨Mφ, _, hMφ⟩ := hφ_w.summable_shift_scaled hβ
  refine ⟨max 1 Mφ, le_max_left _ _, ?_⟩
  intro C₀ c f hc hf t
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (c 0)).trans (hc 0)
  have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi σ (t + β * (k : ℝ))‖) ∘ Equiv.neg ℤ) =
      fun n : ℤ ↦ ‖gaussianPhi σ (t - β * (n : ℝ))‖ := by
    funext n; simp [Function.comp_apply, sub_eq_add_neg]
  have hs_n : Summable fun n : ℤ ↦ ‖gaussianPhi σ (t - β * (n : ℝ))‖ := by
    rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hMφ t).1
  have ht_eq : (∑' n : ℤ, ‖gaussianPhi σ (t - β * (n : ℝ))‖) =
      ∑' k : ℤ, ‖gaussianPhi σ (t + β * (k : ℝ))‖ := by
    rw [← hcomp]
    exact (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖gaussianPhi σ (t + β * (k : ℝ))‖)
  have hle_n : ∀ n : ℤ, ‖c n * gaussianPhi σ (t - β * n)‖ ≤
      C₀ * ‖gaussianPhi σ (t - β * n)‖ := fun n ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  have hs_lhs := (hs_n.mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n
  rw [← (hf.2 t).tsum_eq]
  refine (norm_tsum_le_tsum_norm hs_lhs).trans ?_
  refine ((hs_lhs.tsum_le_tsum hle_n (hs_n.mul_left C₀)).trans_eq tsum_mul_left).trans ?_
  rw [ht_eq]
  exact ((mul_le_mul_of_nonneg_left (hMφ t).2 hC₀).trans
    (mul_le_mul_of_nonneg_left (le_max_right 1 Mφ) hC₀)).trans_eq (mul_comm C₀ _)

private lemma shiftExpansion_meas_and_bdd {σ β C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hβ : 0 < β) (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f) :
    AEStronglyMeasurable f volume ∧ ∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M := by
  have hf_eq : f = fun t ↦ ∑' n : ℤ, c n * gaussianPhi σ (t - β * n) :=
    funext fun t ↦ (hf.2 t).tsum_eq.symm
  have hmeas_term : ∀ n : ℤ,
      AEStronglyMeasurable (fun t : ℝ ↦ c n * gaussianPhi σ (t - β * n)) volume := fun n ↦
    (continuous_const.mul ((continuous_gaussianPhi σ).comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f volume := by
    rw [hf_eq]; exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun s : Finset ℤ ↦ Finset.aestronglyMeasurable_sum s fun n _ ↦ hmeas_term n)
      (Eventually.of_forall fun t ↦ by
        simp only [Finset.sum_apply]; exact (hf.2 t).summable.hasSum)
  obtain ⟨K, _, hK⟩ := gaussianShiftSupBound hσ hβ
  exact ⟨hf_meas, K * C₀, hK hc hf⟩

theorem dualApproxSum_grid_error_le {σ β r s h D a b C₀ δ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    {η : ℤ → ℤ → ℝ} {N H : ℕ} (hσ : 0 < σ) (hs : 0 < s) (hh : 0 < h) (hC₀_pos : 0 < C₀)
    (hδ : 0 < δ) (hqual : IsQualitativeErrorBound σ β r D a b)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hh_inv : σ * Real.log (4 * D * C₀ ^ 2 / δ + 1) ≤ 1 / h)
    (hH : (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 / δ)) ≤ (H : ℝ))
    (hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N)
    (hN : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 / δ) ≤ (N : ℝ))
    (hη : noiseOpNorm N H η ≤ δ / (4 * h * D))
    {pt ω : ℝ} (hpt : pt ∈ Set.Icc (-s) s) (hω : ω ∈ Set.Icc 0 r) :
    ‖tensorProd f ω (pt + ω) - dualApproxSum σ β h N H (noisySpectrogram σ β h f η) pt ω‖ ≤ δ := by
  obtain ⟨hD, ha, hb, hbound⟩ := hqual
  set Q_arg : ℝ := 4 * D * C₀ ^ 2 / δ
  have hQ_pos : 0 < Q_arg := by dsimp only [Q_arg]; positivity
  set N₀ : ℕ := Nat.ceil (2 / β * (s + r / 2))
  let m : ℕ := N - N₀
  have hN_eq : N = N₀ + m := (Nat.add_sub_of_le hN_base).symm
  have hm_ge : (1 / a) * Real.log Q_arg ≤ (m : ℝ) := by
    have hm_cast : (m : ℝ) = (N : ℝ) - (N₀ : ℝ) := by
      have : (N : ℝ) = (N₀ : ℝ) + (m : ℝ) := by exact_mod_cast hN_eq
      linarith
    linarith
  have herr := hbound H (η := η) hs hh hc hf hN_eq hpt hω
  have hq_id : D * (C₀ ^ 2 * (1 / Q_arg)) = δ / 4 := by
    dsimp only [Q_arg]; field_simp [hD.ne', hC₀_pos.ne', hδ.ne']
  have ht1 : D * (C₀ ^ 2 * Real.exp (-a * m)) ≤ δ / 4 := by
    have hle : -a * (m : ℝ) ≤ -Real.log Q_arg := by
      have hm' := mul_le_mul_of_nonneg_left hm_ge ha.le
      rw [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at hm'; linarith
    have hexp : Real.exp (-a * m) ≤ 1 / Q_arg :=
      (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_neg, Real.exp_log hQ_pos, one_div])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (sq_nonneg C₀)) hD.le).trans_eq
      hq_id
  have ht2 : D * (C₀ ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1))) ≤ δ / 4 := by
    have hdiv : Real.log (Q_arg + 1) ≤ 1 / (σ * h) := by
      have h1 := div_le_div_of_nonneg_right hh_inv hσ.le
      rwa [mul_div_cancel_left₀ _ hσ.ne', div_div, mul_comm h σ] at h1
    have hexp_ge : Q_arg + 1 ≤ Real.exp (1 / (σ * h)) :=
      (Real.exp_log (by positivity : 0 < Q_arg + 1)).symm.trans_le (Real.exp_le_exp.mpr hdiv)
    have hinv_le : 1 / (Real.exp (1 / (σ * h)) - 1) ≤ 1 / Q_arg :=
      one_div_le_one_div_of_le hQ_pos (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg C₀))
      hD.le).trans_eq hq_id
  have ht3 : D * (C₀ ^ 2 * Real.exp (-b * (H * h) ^ 2)) ≤ δ / 4 := by
    have hsq_ge : (1 / b) * Real.log Q_arg ≤ ((H : ℝ) * h) ^ 2 := by
      rcases le_or_gt ((1 / b) * Real.log Q_arg) 0 with hnp | hpos
      · exact hnp.trans (sq_nonneg _)
      · have hHh_ge : Real.sqrt ((1 / b) * Real.log Q_arg) ≤ (H : ℝ) * h := by
          have hm := mul_le_mul_of_nonneg_right hH hh.le
          rw [show (1 / h * Real.sqrt ((1 / b) * Real.log Q_arg)) * h =
            Real.sqrt ((1 / b) * Real.log Q_arg) by field_simp [hh.ne']] at hm
          exact hm
        rw [← Real.sq_sqrt hpos.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hHh_ge 2
    have hle : -b * ((H : ℝ) * h) ^ 2 ≤ -Real.log Q_arg := by
      have hm := mul_le_mul_of_nonneg_left hsq_ge hb.le
      rw [← mul_assoc, mul_one_div_cancel hb.ne', one_mul] at hm; linarith
    have hexp : Real.exp (-b * (H * h) ^ 2) ≤ 1 / Q_arg :=
      (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_neg, Real.exp_log hQ_pos, one_div])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (sq_nonneg C₀)) hD.le).trans_eq
      hq_id
  have ht4 : D * (h * noiseOpNorm N H η) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hh.le) hD.le).trans_eq
      (by field_simp [hD.ne', hh.ne'])
  exact herr.trans (by linarith [ht1, ht2, ht3, ht4])

/-- Qualitative reconstruction bound in $V_\beta^\infty(\varphi^\sigma)$ from noisy spectrogram
samples on $X = \frac{\beta}{2}\{-N, \dots, N\} \times h\{-H, \dots, H\}$, where the $(J - 1)$
grid-scaling factor cancels against $\varepsilon / (J - 1)$. -/
theorem thm_qualitative {σ β r s h D a b C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ}
    {N H J : ℕ} {p : Fin J → ℝ} {γ ε : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hqual : IsQualitativeErrorBound σ β r D a b)
    (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀) (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hcondP : SatisfiesCondP f p γ)
    (hp0 : p ⟨0, by have := hcondP.1; omega⟩ = -s)
    (hpJ : p ⟨J - 1, by have := hcondP.1; omega⟩ = s)
    (hr_mesh : ∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r)
    (hε_pos : 0 < ε)
    (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
      (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)))
    (hh_inv : σ * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1) ≤ 1 / h)
    (hH : (1 / h) *
      Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε)) ≤ (H : ℝ))
    (hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N)
    (hN : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε) ≤ (N : ℝ))
    (hη : noiseOpNorm N H η ≤ ε / (4 * h * ((J - 1 : ℕ) : ℝ) * D)) :
    let samples := noisySpectrogram σ β h f η
    (∃ τ : ℂ, ‖τ‖ = 1 ∧
      linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
        32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)) ∧
    (⨅ τ : {z : ℂ // ‖z‖ = 1},
      linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H samples p t)) ≤
      32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
  intro samples
  obtain ⟨hJ2, hp_mono, hγ, hfp⟩ := hcondP
  have hJ1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
  have hJ1_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (iSup_norm_coeff_pos_of_norm_ge hf.1 hf.2 hγ (hfp ⟨0, by omega⟩)) (ciSup_le hc)
  have hf_bdd := (shiftExpansion_meas_and_bdd hσ hβ hc hf).2
  set δ : ℝ := ε / ((J - 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hε_pos hJ1_pos
  have hδ_le_ε : δ ≤ ε := div_le_self hε_pos.le hJ1_ge1
  have hQ_eq : 4 * D * C₀ ^ 2 / δ = 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε := by
    dsimp only [δ]; rw [div_div_eq_mul_div]
  have hη' : noiseOpNorm N H η ≤ δ / (4 * h * D) :=
    hη.trans_eq (by dsimp only [δ]; field_simp [hJ1_pos.ne', hh.ne', hqual.1.ne'])
  have hh_inv' : σ * Real.log (4 * D * C₀ ^ 2 / δ + 1) ≤ 1 / h := by rwa [hQ_eq]
  have hH' : (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 / δ)) ≤ (H : ℝ) := by
    rwa [hQ_eq]
  have hN' : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 / δ) ≤ (N : ℝ) := by rwa [hQ_eq]
  have hp_mem : ∀ j : Fin J, p j ∈ Set.Icc (-s) s := fun j ↦
    ⟨hp0 ▸ hp_mono.monotone (Nat.zero_le j.1),
      hpJ ▸ hp_mono.monotone (by omega : j.1 ≤ J - 1)⟩
  have hδ_half_γ2 : δ ≤ γ ^ 2 / 2 := by
    have hsqrt8_gt : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_two).mpr (by norm_num)
    exact hδ_le_ε.trans ((hε_hi.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two (by linarith)))
  have hE_δ : ∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩),
      approxErrorTerm σ β h N H samples f (p ⟨j, by omega⟩) ω ≤ δ := fun j hj ω hω ↦ by
    have herr0 := dualApproxSum_grid_error_le hσ hs hh hC₀_pos hδ_pos hqual hc hf
      hh_inv' hH' hN_base hN' hη' (hp_mem ⟨j, by omega⟩) ⟨le_rfl, hr.le⟩
    rw [add_zero] at herr0
    have hcj_pos : 0 < approxConstant σ β h N H samples (p ⟨j, by omega⟩) := by
      have h1 := approxConstant_ge_of_dualApproxSum_error hσ hβ h N H samples f
        (pj := p ⟨j, by omega⟩)
      have hγ_sq : γ ^ 2 ≤ ‖f (p ⟨j, by omega⟩)‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hγ, abs_of_nonneg (norm_nonneg _)]; exact hfp _)
      have : γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨j, by omega⟩) := by linarith
      exact lt_of_lt_of_le (by positivity) this
    rw [approxErrorTerm_eq_of_pos hσ hβ h N H samples f hcj_pos ω]
    exact dualApproxSum_grid_error_le hσ hs hh hC₀_pos hδ_pos hqual hc hf hh_inv' hH' hN_base hN'
      hη' (hp_mem ⟨j, by omega⟩) ⟨hω.1, hω.2.trans (hr_mesh j hj)⟩
  obtain ⟨_, _, _, ⟨τ, hτ_norm, hτ_bd⟩, hinf_bd⟩ :=
    thm_abstract_bound hf_bdd ⟨hJ2, hp_mono, hγ, hfp⟩ hp0 hpJ hδ_pos
      (hδ_le_ε.trans hε_hi) hE_δ
  have hcancel : 32 * ((J - 1 : ℕ) : ℝ) *
      (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (δ + δ ^ 2) ≤
      32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
    have hprod : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) ≤ ε + ε ^ 2 := by
      have heq : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) = ε + ε ^ 2 / ((J - 1 : ℕ) : ℝ) := by
        dsimp only [δ]; field_simp [hJ1_pos.ne']
      rw [heq]; linarith [div_le_self (sq_nonneg ε) hJ1_ge1]
    have hmax_le : max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5) ≥ 0 := by
      have : 0 < min γ (γ ^ 5) := lt_min hγ (pow_pos hγ 5); positivity
    nlinarith
  exact ⟨⟨τ, hτ_norm, hτ_bd.trans hcancel⟩, hinf_bd.trans hcancel⟩

private lemma exists_subpartition_of_biInfinite {p : ℤ → ℝ} {f : ℝ → ℂ} {r γ s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hp_mono : StrictMono p)
    (hp_top : Tendsto p atTop atTop) (hp_bot : Tendsto p atBot atBot)
    (hγ : 0 < γ) (hfp : ∀ k : ℤ, γ ≤ ‖f (p k)‖)
    (hmesh : ∀ k : ℤ, p (k + 1) - p k ≤ r) :
    ∃ (J : ℕ) (hJ : 2 ≤ J) (q : Fin J → ℝ),
      SatisfiesCondP f q γ ∧
      (∀ j : Fin J, q j ∈ Set.Icc (-(s + r)) (s + r)) ∧
      q ⟨0, by omega⟩ ≤ -s ∧ s ≤ q ⟨J - 1, by omega⟩ ∧
      (∀ (j : ℕ) (hj : j + 1 < J), q ⟨j + 1, hj⟩ - q ⟨j, by omega⟩ ≤ r) ∧
      ((J - 1 : ℕ) : ℝ) ≤ 4 * s / r + 5 := by
  obtain ⟨k_lo, hk_lo⟩ := (hp_bot.eventually_le_atBot (-s)).exists
  obtain ⟨k_hi, hk_hi⟩ := (hp_top.eventually_ge_atTop s).exists
  have hk_lt : k_lo < k_hi := by
    by_contra hge; linarith [hp_mono.monotone (le_of_not_gt hge)]
  let S_lo : Set ℕ := {m : ℕ | p (k_hi - (m : ℤ)) ≤ -s}
  have hS_lo_ne : S_lo.Nonempty :=
    ⟨(k_hi - k_lo).toNat, by change p (k_hi - ((k_hi - k_lo).toNat : ℤ)) ≤ -s
                             rwa [show k_hi - ((k_hi - k_lo).toNat : ℤ) = k_lo by omega]⟩
  let m0 : ℕ := Nat.find hS_lo_ne
  have hm0_spec : p (k_hi - (m0 : ℤ)) ≤ -s := Nat.find_spec hS_lo_ne
  have hm0_pos : 0 < m0 := by
    by_contra h0; have hz : m0 = 0 := by omega
    rw [hz, Nat.cast_zero, sub_zero] at hm0_spec; linarith
  let i0 : ℤ := k_hi - (m0 : ℤ)
  have hi0_succ_gt : -s < p (i0 + 1) := by
    have hnot : m0 - 1 ∉ S_lo := Nat.find_min hS_lo_ne (by omega)
    change ¬(p (k_hi - ((m0 - 1 : ℕ) : ℤ)) ≤ -s) at hnot
    rw [show k_hi - ((m0 - 1 : ℕ) : ℤ) = i0 + 1 by dsimp only [i0]; omega] at hnot
    exact lt_of_not_ge hnot
  have hi0_lo : -(s + r) ≤ p i0 := by linarith [hmesh i0]
  let S_hi : Set ℕ := {m : ℕ | s ≤ p (i0 + (m : ℤ))}
  have hS_hi_ne : S_hi.Nonempty :=
    ⟨m0, by change s ≤ p (i0 + (m0 : ℤ)); dsimp only [i0]; rwa [sub_add_cancel]⟩
  let m1 : ℕ := Nat.find hS_hi_ne
  have hm1_spec : s ≤ p (i0 + (m1 : ℤ)) := Nat.find_spec hS_hi_ne
  have hm1_pos : 0 < m1 := by
    by_contra h0; have hz : m1 = 0 := by omega
    rw [hz, Nat.cast_zero, add_zero] at hm1_spec; linarith
  let i1 : ℤ := i0 + (m1 : ℤ)
  have hi1_pred_lt : p (i1 - 1) < s := by
    have hnot : m1 - 1 ∉ S_hi := Nat.find_min hS_hi_ne (by omega)
    change ¬(s ≤ p (i0 + ((m1 - 1 : ℕ) : ℤ))) at hnot
    rw [show i0 + ((m1 - 1 : ℕ) : ℤ) = i1 - 1 by dsimp only [i1]; omega] at hnot
    exact lt_of_not_ge hnot
  have hi1_hi : p i1 ≤ s + r := by
    have hm := hmesh (i1 - 1); rw [show i1 - 1 + 1 = i1 by omega] at hm; linarith
  have hstep_ex : ∀ k : ℤ, k < i1 →
      ∃ d : ℕ, 1 ≤ d ∧ k + (d : ℤ) ≤ i1 ∧ p (k + (d : ℤ)) - p k ≤ r ∧
        (k + (d : ℤ) = i1 ∨ r < p (k + (d : ℤ) + 1) - p k) := fun k hk ↦ by
    by_cases hall : p i1 - p k ≤ r
    · refine ⟨(i1 - k).toNat, by omega, by omega, ?_, Or.inl (by omega)⟩
      rwa [show k + ((i1 - k).toNat : ℤ) = i1 by omega]
    · have hex : ∃ n : ℕ, r < p (k + 1 + (n : ℤ)) - p k :=
        ⟨(i1 - k - 1).toNat, by
          rw [show k + 1 + ((i1 - k - 1).toNat : ℤ) = i1 by omega]; exact lt_of_not_ge hall⟩
      let n0 : ℕ := Nat.find hex
      have hn0_spec : r < p (k + 1 + (n0 : ℤ)) - p k := Nat.find_spec hex
      have hn0_pos : 0 < n0 := by
        by_contra h0; have hz : n0 = 0 := by omega
        rw [hz, Nat.cast_zero, add_zero] at hn0_spec; linarith [hmesh k]
      have hmin := Nat.find_min hex (m := n0 - 1) (by omega)
      rw [show k + 1 + ((n0 - 1 : ℕ) : ℤ) = k + (n0 : ℤ) by omega] at hmin
      have hn0_lt : k + 1 + (n0 : ℤ) ≤ i1 := by
        by_contra hgt
        linarith [hp_mono.monotone (by omega : i1 ≤ k + (n0 : ℤ)), lt_of_not_ge hall,
          le_of_not_gt hmin]
      refine ⟨n0, hn0_pos, by omega, le_of_not_gt hmin, Or.inr ?_⟩
      rwa [show k + (n0 : ℤ) + 1 = k + 1 + (n0 : ℤ) by ring]
  let nxt : ℤ → ℤ := fun k ↦
    if hk : k < i1 then k + ((Classical.choose (hstep_ex k hk) : ℕ) : ℤ) else i1
  have hnxt_gt : ∀ k : ℤ, k < i1 → k < nxt k ∧ nxt k ≤ i1 ∧ p (nxt k) - p k ≤ r ∧
      (nxt k = i1 ∨ r < p (nxt k + 1) - p k) := fun k hk ↦ by
    dsimp only [nxt]; rw [dite_eq_left hk]
    obtain ⟨hd1, hle, hm, hor⟩ := Classical.choose_spec (hstep_ex k hk)
    exact ⟨by omega, hle, hm, hor⟩
  let seq : ℕ → ℤ := fun j ↦ nxt^[j] i0
  have hseq_reach : ∃ K : ℕ, 1 ≤ K ∧ seq K = i1 ∧ ∀ j < K, seq j < i1 := by
    have haux : ∀ n : ℕ, ∀ k : ℤ, k ≤ i1 → (i1 - k).toNat ≤ n → nxt^[n] k = i1 := by
      intro n
      induction n with
      | zero => intro k hk h0; simp only [Function.iterate_zero, id_eq]; omega
      | succ n ihn =>
        intro k hk hle
        rw [Function.iterate_succ_apply]
        by_cases hlt : k < i1
        · obtain ⟨hgt, hni1, _, _⟩ := hnxt_gt k hlt
          exact ihn (nxt k) hni1 (by omega)
        · have heq : k = i1 := by omega
          subst heq
          have hn_eq : nxt i1 = i1 := by dsimp only [nxt]; rw [dite_eq_right (lt_irrefl i1)]
          rw [hn_eq]; exact ihn i1 le_rfl (by rw [sub_self]; simp)
    let S_K : Set ℕ := {K : ℕ | seq K = i1}
    have hSK_ne : S_K.Nonempty := ⟨(i1 - i0).toNat, haux _ i0 (by dsimp only [i1]; omega) le_rfl⟩
    let K := Nat.find hSK_ne
    have hK_eq : seq K = i1 := Nat.find_spec hSK_ne
    have hK_pos : 1 ≤ K := by
      by_contra hK0; have hz : K = 0 := by omega
      rw [hz] at hK_eq; change i0 = i1 at hK_eq; dsimp only [i1] at hK_eq; omega
    have hle_all : ∀ l : ℕ, seq l ≤ i1 := by
      intro l
      induction l with
      | zero => change i0 ≤ i1; dsimp only [i1]; omega
      | succ l ihl =>
        rw [show seq (l + 1) = nxt (seq l) from Function.iterate_succ_apply' nxt l i0]
        by_cases hlt : seq l < i1
        · exact (hnxt_gt (seq l) hlt).2.1
        · have heq : seq l = i1 := by omega
          dsimp only [nxt]; rw [heq, dite_eq_right (lt_irrefl i1)]
    exact ⟨K, hK_pos, hK_eq, fun j hj ↦ lt_of_le_of_ne (hle_all j) (Nat.find_min hSK_ne hj)⟩
  obtain ⟨K, hK1, hseqK, hseq_lt⟩ := hseq_reach
  have hseq_step : ∀ j < K, seq (j + 1) = nxt (seq j) := fun j _ ↦
    Function.iterate_succ_apply' nxt j i0
  have hseq_strict : ∀ j < K, seq j < seq (j + 1) := fun j hj ↦ by
    rw [hseq_step j hj]; exact (hnxt_gt (seq j) (hseq_lt j hj)).1
  have hseq_mesh : ∀ j < K, p (seq (j + 1)) - p (seq j) ≤ r := fun j hj ↦ by
    rw [hseq_step j hj]; exact (hnxt_gt (seq j) (hseq_lt j hj)).2.2.1
  have hseq_two : ∀ j : ℕ, j + 2 ≤ K → r < p (seq (j + 2)) - p (seq j) := fun j hj2 ↦ by
    obtain ⟨_, _, _, hor⟩ := hnxt_gt (seq j) (hseq_lt j (by omega))
    rw [← hseq_step j (by omega)] at hor
    rcases hor with heq | hgt
    · exact absurd heq (hseq_lt (j + 1) (by omega)).ne
    · have hle_idx : seq (j + 1) + 1 ≤ seq (j + 2) := by
        have h1 := hseq_strict (j + 1) (by omega)
        rw [show j + 1 + 1 = j + 2 by ring] at h1
        omega
      linarith [hp_mono.monotone hle_idx]
  have hseq_mono : StrictMonoOn seq (Set.Iic K) := by
    intro a _ b hb hab
    have haux : ∀ d : ℕ, 1 ≤ d → a + d ≤ K → seq a < seq (a + d) := by
      intro d
      induction d with
      | zero => intro hd; omega
      | succ d ihd =>
        intro _ had
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simpa using hseq_strict a (by omega)
        · exact (ihd hd_pos (by omega)).trans
            (by rw [show a + (d + 1) = (a + d) + 1 by omega]; exact hseq_strict (a + d) (by omega))
    rw [show b = a + (b - a) by omega]
    exact haux (b - a) (by omega) (by dsimp [Set.Iic] at hb; omega)
  have hK_bound : (K : ℝ) ≤ 4 * s / r + 5 := by
    have hpair : ((K / 2 : ℕ) : ℝ) * r ≤ p (seq (2 * (K / 2))) - p (seq 0) := by
      have haux : ∀ m : ℕ, 2 * m ≤ K → (m : ℝ) * r ≤ p (seq (2 * m)) - p (seq 0) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hmK
          have h1 := ihm (by omega)
          have h2 := hseq_two (2 * m) (by ring_nf at hmK ⊢; omega)
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith
      exact haux (K / 2) (Nat.mul_div_le K 2)
    have hmono_end : p (seq (2 * (K / 2))) ≤ p (seq K) :=
      hp_mono.monotone (hseq_mono.monotoneOn (by dsimp [Set.Iic]; omega)
        (Set.mem_Iic.mpr le_rfl) (Nat.mul_div_le K 2))
    have hspan : p (seq (2 * (K / 2))) - p (seq 0) ≤ 2 * s + 2 * r := by
      change p (seq (2 * (K / 2))) - p i0 ≤ 2 * s + 2 * r
      linarith [hseqK ▸ hi1_hi, hi0_lo]
    have hdiv_le : ((K / 2 : ℕ) : ℝ) ≤ (2 * s + 2 * r) / r :=
      (le_div_iff₀ hr).mpr (hpair.trans hspan)
    have hK_le_div : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    have hsimp : 2 * ((2 * s + 2 * r) / r) + 1 = 4 * s / r + 5 := by field_simp [hr.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hdiv_le zero_le_two]
  let J : ℕ := K + 1
  let q : Fin J → ℝ := fun j ↦ p (seq j.1)
  have hq_mono : StrictMono q := fun j1 j2 hj ↦
    hp_mono (hseq_mono (by dsimp [Set.Iic]; omega) (by dsimp [Set.Iic]; omega) hj)
  refine ⟨J, by omega, q, ⟨by omega, hq_mono, hγ, fun j ↦ hfp (seq j.1)⟩, ?_, hm0_spec, ?_,
    fun j hj ↦ hseq_mesh j (by omega), by rw [show J - 1 = K by omega]; exact hK_bound⟩
  · intro j
    have h0 : p i0 ≤ q j :=
      hq_mono.monotone (Fin.le_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin J) ≤ j)
    have h1 : q j ≤ p i1 := by
      have h := hq_mono.monotone
        (Fin.le_def.mpr (by dsimp; omega) : j ≤ (⟨J - 1, by omega⟩ : Fin J))
      dsimp only [q] at h ⊢; rwa [show J - 1 = K by omega, hseqK] at h
    exact ⟨by linarith, by linarith⟩
  · dsimp only [q]; rw [show J - 1 = K by omega, hseqK]; exact hm1_spec

private lemma norm_approxPhase_le_one (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) :
    ‖approxPhase σ β h N H samples p j‖ ≤ 1 := by
  rw [approxPhase_def]
  split_ifs with hj
  · dsimp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h0 : ‖localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
        (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖ = 0
    · simp [h0]
    · rw [div_self h0]
  · simp

private lemma norm_approxPhasePrefix_le_one (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) :
    ‖approxPhasePrefix σ β h N H samples p j‖ ≤ 1 := by
  rw [approxPhasePrefix_def]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine (norm_mul_le _ _).trans ?_
    calc ‖∏ x ∈ Finset.range k, approxPhase σ β h N H samples p x‖ *
          ‖approxPhase σ β h N H samples p k‖
        ≤ 1 * ‖approxPhase σ β h N H samples p k‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = ‖approxPhase σ β h N H samples p k‖ := one_mul _
      _ ≤ 1 := norm_approxPhase_le_one σ β h N H samples p k

private lemma exists_mem_Ioc_of_gt_mem_Icc {J : ℕ} (hJ : 2 ≤ J) {q : Fin J → ℝ}
    (_hq_mono : StrictMono q) {t : ℝ} (ht_gt : q ⟨0, by omega⟩ < t)
    (ht_le : t ≤ q ⟨J - 1, by omega⟩) :
    ∃ (j : ℕ) (hj : j + 1 < J), t ∈ Set.Ioc (q ⟨j, by omega⟩) (q ⟨j + 1, hj⟩) := by
  have hex : ∃ k : ℕ, ∃ hk : k < J, t ≤ q ⟨k, hk⟩ := ⟨J - 1, by omega, ht_le⟩
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_lt : k < J := hk_spec.1
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    have hle : t ≤ q ⟨0, by omega⟩ := by
      have hq_eq : q ⟨k, hk_lt⟩ = q ⟨0, by omega⟩ := by congr 1; ext; omega
      exact hq_eq ▸ hk_spec.2
    linarith
  have hk_prev_lt : q ⟨k - 1, by omega⟩ < t := by
    by_contra hle
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    exact hmin ⟨by omega, not_lt.mp hle⟩
  have hle_k : t ≤ q ⟨(k - 1) + 1, by omega⟩ := by
    have hidx : (k - 1) + 1 = k := by omega
    have hq_eq : q ⟨k, hk_lt⟩ = q ⟨(k - 1) + 1, by omega⟩ := by congr 1; ext; exact hidx.symm
    exact hq_eq ▸ hk_spec.2
  exact ⟨k - 1, by omega, hk_prev_lt, hle_k⟩

private lemma grid_of_error_budget {σ β r D a b s C₀ γ ε_eff : ℝ}
    {c : ℤ → ℂ} {f : ℝ → ℂ} {p : ℤ → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    (hqual : IsQualitativeErrorBound σ β r D a b)
    (hs1 : 1 ≤ s) (hc : ∀ n : ℤ, ‖c n‖ ≤ C₀)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hp_mono : StrictMono p) (hp_top : Tendsto p atTop atTop) (hp_bot : Tendsto p atBot atBot)
    (hγ : 0 < γ) (hfp : ∀ k : ℤ, γ ≤ ‖f (p k)‖) (hmesh : ∀ k : ℤ, p (k + 1) - p k ≤ r)
    (hε_pos : 0 < ε_eff) (hε_γ2 : ε_eff ≤ γ ^ 2 / (2 * Real.sqrt 8))
    (hratio_ge : Real.exp 1 ≤ s * C₀ ^ 2 / ε_eff) :
    let D_prime : ℝ := 4 * D * (4 / r + 5)
    let L_const : ℝ := max 1 (Real.log (D_prime + 1))
    let A_N : ℝ := 2 * (2 / β * (1 + 3 * r / 2) + 2)
    let B_N : ℝ := 2 * (1 / a) * (1 + L_const) + 1
    let C_H : ℝ := 2 * σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) + 3
    ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ) (hJ : 2 ≤ J),
      0 < h ∧ SatisfiesCondP f q γ ∧
      (∀ j : Fin J, q j ∈ Set.Icc (-(s + r)) (s + r)) ∧
      q ⟨0, by omega⟩ ≤ -s ∧ s ≤ q ⟨J - 1, by omega⟩ ∧
      (∀ (j : ℕ) (hj : j + 1 < J), q ⟨j + 1, hj⟩ - q ⟨j, by omega⟩ ≤ r) ∧
      ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
        (max A_N B_N * C_H) * (Real.log (s * C₀ ^ 2 / ε_eff)) ^ (3 / 2 : ℝ) *
          (s + Real.log (s * C₀ ^ 2 / ε_eff)) ∧
      (∀ (j : ℕ) (hj : j + 1 < J),
        γ ^ 2 / 2 ≤ approxConstant σ β h N H
          (noisySpectrogram σ β h f (fun _ _ ↦ 0)) (q ⟨j, by omega⟩)) ∧
      (∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (q ⟨j + 1, hj⟩ - q ⟨j, by omega⟩),
        approxErrorTerm σ β h N H (noisySpectrogram σ β h f (fun _ _ ↦ 0)) f
          (q ⟨j, by omega⟩) ω ≤ ε_eff / ((J - 1 : ℕ) : ℝ)) := by
  have ⟨hD, ha, hb, _⟩ := hqual
  dsimp only
  let D_prime : ℝ := 4 * D * (4 / r + 5)
  let L_const : ℝ := max 1 (Real.log (D_prime + 1))
  let A_N : ℝ := 2 * (2 / β * (1 + 3 * r / 2) + 2)
  let B_N : ℝ := 2 * (1 / a) * (1 + L_const) + 1
  let C_H : ℝ := 2 * σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) + 3
  have hLc_ge1 : 1 ≤ L_const := le_max_left _ _
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (iSup_norm_coeff_pos_of_norm_ge hf.1 hf.2 hγ (hfp 0)) (ciSup_le hc)
  obtain ⟨J, hJ2, q, hcondP_q, hq_sub, hq0_le, hqJ_ge, hq_mesh, hJ_bd⟩ :=
    exists_subpartition_of_biInfinite hr hs hp_mono hp_top hp_bot hγ hfp hmesh
  set L : ℝ := Real.log (s * C₀ ^ 2 / ε_eff)
  have hL_ge1 : 1 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hratio_ge; rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  set Q_J : ℝ := 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε_eff
  have hJ1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
  have hJ1_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
  have hQJ_pos : 0 < Q_J := by dsimp only [Q_J]; positivity
  have hQJ_le : Q_J + 1 ≤ (D_prime + 1) * (s * C₀ ^ 2 / ε_eff) := by
    have hJ_s : ((J - 1 : ℕ) : ℝ) ≤ (4 / r + 5) * s := by
      have : (5 : ℝ) ≤ 5 * s := by linarith
      calc ((J - 1 : ℕ) : ℝ) ≤ 4 * s / r + 5 := hJ_bd
        _ ≤ 4 * s / r + 5 * s := by linarith
        _ = (4 / r + 5) * s := by ring
    have hQ1 : Q_J ≤ D_prime * (s * C₀ ^ 2 / ε_eff) := by
      dsimp only [Q_J, D_prime]
      calc 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε_eff
          ≤ 4 * D * C₀ ^ 2 * ((4 / r + 5) * s) / ε_eff := by gcongr
        _ = 4 * D * (4 / r + 5) * (s * C₀ ^ 2 / ε_eff) := by ring
    have hrat_ge1 : 1 ≤ s * C₀ ^ 2 / ε_eff :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hratio_ge
    linarith
  have hlog_QJ1 : Real.log (Q_J + 1) ≤ (1 + L_const) * L := by
    have h1 := Real.log_le_log (by positivity) hQJ_le
    rw [Real.log_mul (by dsimp only [D_prime]; positivity) (by positivity)] at h1
    have h2 : Real.log (D_prime + 1) ≤ L_const * L :=
      (le_max_right 1 _).trans (by nlinarith [hLc_ge1, hL_ge1])
    dsimp only [L] at h2; linarith
  have hlog_QJ : max 0 (Real.log Q_J) ≤ (1 + L_const) * L :=
    max_le (by positivity) ((Real.log_le_log hQJ_pos (by linarith)).trans hlog_QJ1)
  have hlog_QJ1_pos : 0 < Real.log (Q_J + 1) := Real.log_pos (by linarith)
  let h : ℝ := 1 / (σ * Real.log (Q_J + 1))
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_inv : 1 / h = σ * Real.log (Q_J + 1) := one_div_one_div _
  let H : ℕ := Nat.ceil ((1 / h) * Real.sqrt ((1 / b) * Real.log Q_J))
  let N : ℕ := Nat.ceil (2 / β * ((s + r) + r / 2)) + Nat.ceil (max 0 ((1 / a) * Real.log Q_J))
  set δ : ℝ := ε_eff / ((J - 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hε_pos hJ1_pos
  have hδ_le_ε : δ ≤ ε_eff := div_le_self hε_pos.le hJ1_ge1
  let h0_noise : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have h0_norm : noiseOpNorm N H h0_noise = 0 := by
    rw [noiseOpNorm_def]; simp only [h0_noise, abs_zero, Finset.sum_const_zero]
    exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ rfl
  have hQ_eq : 4 * D * C₀ ^ 2 / δ = Q_J := by dsimp only [δ, Q_J]; rw [div_div_eq_mul_div]
  have hs_sr : 0 < s + r := by positivity
  have hh_inv' : σ * Real.log (4 * D * C₀ ^ 2 / δ + 1) ≤ 1 / h := by rw [hQ_eq, hh_inv]
  have hH' : (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 / δ)) ≤ (H : ℝ) := by
    rw [hQ_eq]; exact Nat.le_ceil _
  have hN_base : Nat.ceil (2 / β * ((s + r) + r / 2)) ≤ N := Nat.le_add_right _ _
  have hN' : (Nat.ceil (2 / β * ((s + r) + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 / δ) ≤ (N : ℝ) := by
    rw [hQ_eq]; dsimp only [N]; push_cast
    linarith [le_max_right 0 ((1 / a) * Real.log Q_J),
      Nat.le_ceil (max 0 ((1 / a) * Real.log Q_J))]
  have hη' : noiseOpNorm N H h0_noise ≤ δ / (4 * h * D) := by rw [h0_norm]; positivity
  have hsqrt8_gt : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_two).mpr (by norm_num)
  have hδ_half_γ2 : δ ≤ γ ^ 2 / 2 := hδ_le_ε.trans (hε_γ2.trans
    (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two (by linarith)))
  have hcj_ge : ∀ (j : ℕ) (hj : j + 1 < J),
      γ ^ 2 / 2 ≤ approxConstant σ β h N H
        (noisySpectrogram σ β h f h0_noise) (q ⟨j, by omega⟩) := fun j hj ↦ by
    have herr0 := dualApproxSum_grid_error_le hσ hs_sr hh_pos hC₀_pos hδ_pos hqual hc hf
      hh_inv' hH' hN_base hN' hη' (hq_sub ⟨j, by omega⟩) ⟨le_rfl, hr.le⟩
    rw [add_zero] at herr0
    have h1 := approxConstant_ge_of_dualApproxSum_error hσ hβ h N H
      (noisySpectrogram σ β h f h0_noise) f (pj := q ⟨j, by omega⟩)
    have hγ_sq : γ ^ 2 ≤ ‖f (q ⟨j, by omega⟩)‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hγ, abs_of_nonneg (norm_nonneg _)]; exact hcondP_q.2.2.2 _)
    linarith
  have hE_δ : ∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (q ⟨j + 1, hj⟩ - q ⟨j, by omega⟩),
      approxErrorTerm σ β h N H (noisySpectrogram σ β h f h0_noise) f
        (q ⟨j, by omega⟩) ω ≤ δ := fun j hj ω hω ↦ by
    have hcj_pos : 0 < approxConstant σ β h N H
        (noisySpectrogram σ β h f h0_noise) (q ⟨j, by omega⟩) :=
      lt_of_lt_of_le (by positivity) (hcj_ge j hj)
    rw [approxErrorTerm_eq_of_pos hσ hβ h N H _ f hcj_pos ω]
    exact dualApproxSum_grid_error_le hσ hs_sr hh_pos hC₀_pos hδ_pos hqual hc hf
      hh_inv' hH' hN_base hN' hη' (hq_sub ⟨j, by omega⟩) ⟨hω.1, hω.2.trans (hq_mesh j hj)⟩
  have h2N1 : (2 * (N : ℝ) + 1) ≤ max A_N B_N * (s + L) := by
    have hceil1 : (Nat.ceil (2 / β * ((s + r) + r / 2)) : ℝ) ≤ 2 / β * (1 + 3 * r / 2) * s + 1 := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / β * ((s + r) + r / 2))).le
      have hsr : s + r + r / 2 ≤ (1 + 3 * r / 2) * s := by nlinarith only [hs1, hr]
      have h2 := mul_le_mul_of_nonneg_left hsr (by positivity : (0 : ℝ) ≤ 2 / β)
      linarith
    have hceil2 : (Nat.ceil (max 0 ((1 / a) * Real.log Q_J)) : ℝ) ≤
        (1 / a) * (1 + L_const) * L + 1 := by
      have h1 := (Nat.ceil_lt_add_one (le_max_left 0 ((1 / a) * Real.log Q_J))).le
      have hmax : max 0 ((1 / a) * Real.log Q_J) ≤ (1 / a) * (1 + L_const) * L := by
        rw [← mul_zero (1 / a), ← mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / a),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left hlog_QJ (by positivity)
      linarith
    have hN_le : (N : ℝ) ≤ 2 / β * (1 + 3 * r / 2) * s + (1 / a) * (1 + L_const) * L + 2 := by
      dsimp only [N]; push_cast; linarith
    have hAN_le : 2 * (2 / β * (1 + 3 * r / 2) * s + 2) ≤ A_N * s := by
      calc 2 * (2 / β * (1 + 3 * r / 2) * s + 2)
          ≤ 2 * (2 / β * (1 + 3 * r / 2) * s + 2 * s) := by linarith only [hs1]
        _ = A_N * s := by dsimp only [A_N]; ring
    have hBN_le : 2 * ((1 / a) * (1 + L_const) * L) + 1 ≤ B_N * L := by
      calc 2 * ((1 / a) * (1 + L_const) * L) + 1
          ≤ 2 * ((1 / a) * (1 + L_const) * L) + L := by linarith only [hL_ge1]
        _ = B_N * L := by dsimp only [B_N]; ring
    have h1 : 2 * (N : ℝ) + 1 ≤ A_N * s + B_N * L := by linarith only [hN_le, hAN_le, hBN_le]
    nlinarith only [le_max_left A_N B_N, le_max_right A_N B_N, hs.le, hL_pos.le, h1]
  have h2H1 : (2 * (H : ℝ) + 1) ≤ C_H * L ^ (3 / 2 : ℝ) := by
    have hceilH : (H : ℝ) ≤ (1 / h) * Real.sqrt ((1 / b) * Real.log Q_J) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsqrt_le : Real.sqrt ((1 / b) * Real.log Q_J) ≤
        Real.sqrt (1 / b) * Real.sqrt ((1 + L_const) * L) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        ((le_max_right 0 _).trans hlog_QJ) (by positivity))
    have hprod_le : (1 / h) * Real.sqrt ((1 / b) * Real.log Q_J) ≤
        σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
      have h1 : (1 / h) * Real.sqrt ((1 / b) * Real.log Q_J) ≤
          (σ * ((1 + L_const) * L)) * (Real.sqrt (1 / b) * Real.sqrt ((1 + L_const) * L)) := by
        rw [hh_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_QJ1 hσ.le) hsqrt_le
          (Real.sqrt_nonneg _) (by positivity)
      have hpow : ((1 + L_const) * L) * Real.sqrt ((1 + L_const) * L) =
          (1 + L_const) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num),
          show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.mul_rpow (by positivity) hL_pos.le]
      calc (1 / h) * Real.sqrt ((1 / b) * Real.log Q_J)
          ≤ (σ * ((1 + L_const) * L)) * (Real.sqrt (1 / b) * Real.sqrt ((1 + L_const) * L)) := h1
        _ = σ * Real.sqrt (1 / b) * (((1 + L_const) * L) * Real.sqrt ((1 + L_const) * L)) := by ring
        _ = σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
            rw [hpow]; ring
    have hL32 : (1 : ℝ) ≤ L ^ (3 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have h1 : 2 * (H : ℝ) + 1 ≤
        2 * (σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) + 3 := by
      have h2 := mul_le_mul_of_nonneg_left
        (hceilH.trans (add_le_add hprod_le le_rfl)) zero_le_two
      linarith only [h2]
    have h3 : (3 : ℝ) ≤ 3 * L ^ (3 / 2 : ℝ) := by linarith only [hL32]
    dsimp only [C_H]
    calc 2 * (H : ℝ) + 1
        ≤ 2 * (σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) +
            3 * L ^ (3 / 2 : ℝ) := by linarith only [h1, h3]
      _ = (2 * σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) + 3) * L ^ (3 / 2 : ℝ) := by
          ring
  refine ⟨J, N, H, h, q, hJ2, hh_pos, hcondP_q, hq_sub, hq0_le, hqJ_ge, hq_mesh, ?_, hcj_ge, hE_δ⟩
  calc ((2 * N + 1) * (2 * H + 1) : ℝ)
      ≤ (max A_N B_N * (s + L)) * (C_H * L ^ (3 / 2 : ℝ)) :=
        mul_le_mul h2N1 h2H1 (by positivity) (by dsimp only [A_N, B_N]; positivity)
    _ = (max A_N B_N * C_H) * L ^ (3 / 2 : ℝ) * (s + L) := by ring

/-- Sample-complexity growth estimate on $[-s, s]$ in the noiseless regime ($\eta = 0$).
Given $\sigma, \beta, r > 0$, there exists $C_{\mathrm{growth}} > 0$ depending only on
$(\sigma, \beta, r)$ such that for every $f \in V_\beta^\infty(\varphi^\sigma)$ with
$\|c\|_\infty \le C_0$, every bi-infinite partition $(p_k)_{k \in \mathbb{Z}}$ covering
$\mathbb{R}$ with $|f(p_k)| \ge \gamma > 0$ and $\sup_k (p_{k+1} - p_k) \le r$, every
$s \ge 1$, and every $0 < \varepsilon \le \min\{\frac{\gamma^2}{2\sqrt{8}},
\frac{\gamma^3}{4\|f\|_{L^\infty[-s, s]}}\}$ with $e \le \frac{s C_0^2}{\varepsilon}$,
there exist a finite sub-partition $q : \mathrm{Fin}\,J \to \mathbb{R}$ and grid parameters
$(N, H, h)$ with total sample count
$$(2N + 1)(2H + 1) \le C_{\mathrm{growth}}
  \left(\log\frac{s C_0^2}{\varepsilon}\right)^{3/2}
  \left(s + \log\frac{s C_0^2}{\varepsilon}\right)$$
achieving the quotient-distance error bound
$32 \frac{\max\{1, \|f\|_{L^\infty[-s, s]}^2\}}{\min\{\gamma, \gamma^5\}}
(\varepsilon + \varepsilon^2)$ on $[-s, s]$. -/
theorem cor_upper_growth_estimate {σ β r D a b : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r)
    (hqual : IsQualitativeErrorBound σ β r D a b) :
    ∃ C_growth > 0,
      ∀ {s C₀ γ ε : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {p : ℤ → ℝ},
        1 ≤ s →
        (∀ n : ℤ, ‖c n‖ ≤ C₀) →
        HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
        StrictMono p → Tendsto p atTop atTop → Tendsto p atBot atBot →
        0 < γ → (∀ k : ℤ, γ ≤ ‖f (p k)‖) → (∀ k : ℤ, p (k + 1) - p k ≤ r) →
        0 < ε →
        ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
          (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
        Real.exp 1 ≤ s * C₀ ^ 2 / ε →
        ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
          2 ≤ J ∧ 0 < h ∧
          ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
            C_growth * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε)) ∧
          ∃ τ : ℂ, ‖τ‖ = 1 ∧
            linfNormOn (Set.Icc (-s) s)
              (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H
                (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t) ≤
              32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
                (ε + ε ^ 2) := by
  have ⟨hD, ha, hb, _⟩ := hqual
  obtain ⟨K, hK1, hK_bd⟩ := gaussianShiftSupBound hσ hβ
  let D_prime : ℝ := 4 * D * (4 / r + 5)
  let L_const : ℝ := max 1 (Real.log (D_prime + 1))
  let A_N : ℝ := 2 * (2 / β * (1 + 3 * r / 2) + 2)
  let B_N : ℝ := 2 * (1 / a) * (1 + L_const) + 1
  let C_H : ℝ := 2 * σ * Real.sqrt (1 / b) * (1 + L_const) ^ (3 / 2 : ℝ) + 3
  let C_grid : ℝ := max A_N B_N * C_H
  let K₀ : ℝ := 32 * K
  let C_k : ℝ := 2 * K ^ 2 * K₀ ^ 2
  let C_scale : ℝ := 3 + max 0 (Real.log C_k)
  have hC_grid_pos : 0 < C_grid := by dsimp only [C_grid, A_N, B_N, C_H]; positivity
  have hC_scale_ge3 : 3 ≤ C_scale := le_add_of_nonneg_right (le_max_left _ _)
  have hC_scale_ge1 : 1 ≤ C_scale := by linarith
  refine ⟨C_grid * C_scale ^ (5 / 2 : ℝ), by positivity, ?_⟩
  intro s C₀ γ ε c f p hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh hε_pos hε_hi hratio_ge
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hIcc_ne : (Set.Icc (-s) s).Nonempty := ⟨0, by linarith, by linarith⟩
  have hMf : ∀ t : ℝ, ‖f t‖ ≤ K * C₀ := hK_bd hc hf
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (iSup_norm_coeff_pos_of_norm_ge hf.1 hf.2 hγ (hfp 0)) (ciSup_le hc)
  have hb_I : BddAbove (Set.range fun t : Set.Icc (-s) s ↦ ‖f t.1‖) :=
    ⟨K * C₀, by rintro _ ⟨⟨t, _⟩, rfl⟩; exact hMf t⟩
  set M_I : ℝ := linfNormOn (Set.Icc (-s) s) f
  have hMI_nonneg : 0 ≤ M_I := linfNormOn_nonneg _ _
  have hG5_pos : 0 < min γ (γ ^ 5) := lt_min hγ (pow_pos hγ 5)
  have hL_ge1 : 1 ≤ Real.log (s * C₀ ^ 2 / ε) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hratio_ge; rwa [Real.log_exp] at h1
  have hL_pos : 0 < Real.log (s * C₀ ^ 2 / ε) := lt_of_lt_of_le zero_lt_one hL_ge1
  set R : ℝ := s * C₀ ^ 2 / ε
  have hR_ge_e : Real.exp 1 ≤ R := hratio_ge
  have hR_ge1 : 1 ≤ R := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans
    hR_ge_e
  have hK₀_ge32 : 32 ≤ K₀ := by dsimp only [K₀]; linarith
  have hC_k_ge : 4 * K ≤ C_k := by
    have hK_pos : 0 < K := by linarith only [hK1]
    have hK_le_K2 : K ≤ K ^ 2 := by nlinarith only [hK1, hK_pos]
    have hK_le_K3 : K ≤ K ^ 3 := by nlinarith only [hK1, hK_le_K2]
    dsimp only [C_k, K₀]
    nlinarith only [hK1, hK_le_K3]
  by_cases hε_case : ε ≤ K₀ * max 1 C₀
  · set M : ℝ := K * C₀
    have hM_pos : 0 < M := mul_pos (by linarith only [hK1]) hC₀_pos
    set t_target : ℝ := (ε + ε ^ 2) / max 1 (M ^ 2)
    have ht_target_pos : 0 < t_target := by positivity
    set t_bnd : ℝ := min (t_target / 2) (Real.sqrt (t_target / 2))
    have ht_bnd_pos : 0 < t_bnd := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
    set ε' : ℝ := min ε (min (γ ^ 3 / (4 * M)) t_bnd)
    have hε'_pos : 0 < ε' := lt_min hε_pos (lt_min (by positivity) ht_bnd_pos)
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_γ2 : ε' ≤ γ ^ 2 / (2 * Real.sqrt 8) :=
      hε'_le_ε.trans (hε_hi.trans (min_le_left _ _))
    have hratio' : Real.exp 1 ≤ s * C₀ ^ 2 / ε' :=
      hratio_ge.trans (div_le_div_of_nonneg_left (by positivity) hε'_pos hε'_le_ε)
    obtain ⟨J, N, H, h, q, hJ2, hh_pos, hcondP_q, hq_sub, hq0_le, hqJ_ge, hq_mesh, hcount',
        hcj_ge, hE_δ⟩ :=
      grid_of_error_budget hσ hβ hr hqual hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh
        hε'_pos hε'_γ2 hratio'
    set Iq := Set.Icc (q ⟨0, by omega⟩) (q ⟨J - 1, by omega⟩)
    have hIq_ne : Iq.Nonempty := ⟨q ⟨0, by omega⟩, le_rfl, hcondP_q.2.1.monotone (Nat.zero_le _)⟩
    have hNf_le : linfNormOn Iq f ≤ M := linfNormOn_le hIq_ne fun t _ ↦ hMf t
    have hNf_pos : 0 < linfNormOn Iq f :=
      lt_of_lt_of_le hγ ((hcondP_q.2.2.2 ⟨0, by omega⟩).trans
        (norm_le_linfNormOn ⟨M, by rintro _ ⟨⟨t, _⟩, rfl⟩; exact hMf t⟩
          ⟨le_rfl, hcondP_q.2.1.monotone (Nat.zero_le _)⟩))
    have h4Nf_le : 4 * linfNormOn Iq f ≤ 4 * M := by linarith only [hNf_le]
    have hε'_Iq : ε' ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * linfNormOn Iq f)) :=
      le_min hε'_γ2 ((min_le_right _ _ |>.trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_left (pow_nonneg hγ.le 3) (by positivity) h4Nf_le))
    have hJ1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
    have hJ1_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
    set δ : ℝ := ε' / ((J - 1 : ℕ) : ℝ)
    have hδ_pos : 0 < δ := div_pos hε'_pos hJ1_pos
    have hδ_le_ε' : δ ≤ ε' := div_le_self hε'_pos.le hJ1_ge1
    obtain ⟨_, _, _, ⟨τ, hτ_norm, _, hτ_pt⟩, _⟩ :=
      thm_abstract_bound_interval ⟨M, hMf⟩ hcondP_q hδ_pos (hδ_le_ε'.trans hε'_Iq) hE_δ
    have ht_bnd_sq : t_bnd + t_bnd ^ 2 ≤ t_target := by
      have h1 : t_bnd ≤ t_target / 2 := min_le_left _ _
      have h2 : t_bnd ≤ Real.sqrt (t_target / 2) := min_le_right _ _
      have hsq : t_bnd ^ 2 ≤ t_target / 2 := by
        calc t_bnd ^ 2 ≤ (Real.sqrt (t_target / 2)) ^ 2 :=
              pow_le_pow_left₀ ht_bnd_pos.le h2 2
          _ = t_target / 2 := Real.sq_sqrt (by positivity)
      linarith only [h1, hsq]
    have hε'_sum : ε' + ε' ^ 2 ≤ t_target := by
      have hle : ε' ≤ t_bnd := (min_le_right _ _).trans (min_le_right _ _)
      have hsq : ε' ^ 2 ≤ t_bnd ^ 2 := pow_le_pow_left₀ hε'_pos.le hle 2
      linarith only [hle, hsq, ht_bnd_sq]
    have hIcc_err : linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H
          (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t) ≤
        32 * (max 1 (M_I ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
      refine (linfNormOn_le hIcc_ne fun t ht ↦
        hτ_pt t ⟨hq0_le.trans ht.1, ht.2.trans hqJ_ge⟩).trans ?_
      have hprod : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) ≤ ε' + ε' ^ 2 := by
        have heq : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) = ε' + ε' ^ 2 / ((J - 1 : ℕ) : ℝ) := by
          dsimp only [δ]; field_simp [hJ1_pos.ne']
        have hdiv_le := div_le_self (sq_nonneg ε') hJ1_ge1
        linarith only [heq, hdiv_le]
      have hmax_Iq : max 1 (linfNormOn Iq f ^ 2) ≤ max 1 (M ^ 2) :=
        max_le_max_left 1 (pow_le_pow_left₀ (linfNormOn_nonneg _ _) hNf_le 2)
      have hprod_bound : max 1 (linfNormOn Iq f ^ 2) * (((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2)) ≤
          max 1 (M_I ^ 2) * (ε + ε ^ 2) := by
        calc max 1 (linfNormOn Iq f ^ 2) * (((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2))
            ≤ max 1 (M ^ 2) * (ε' + ε' ^ 2) :=
              mul_le_mul hmax_Iq hprod (by positivity) (by positivity)
          _ ≤ max 1 (M ^ 2) * t_target :=
              mul_le_mul_of_nonneg_left hε'_sum (by positivity)
          _ = ε + ε ^ 2 := by
              dsimp only [t_target]
              field_simp [(lt_of_lt_of_le zero_lt_one (le_max_left 1 (M ^ 2))).ne']
          _ ≤ max 1 (M_I ^ 2) * (ε + ε ^ 2) :=
              le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
      calc 32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn Iq f ^ 2) / min γ (γ ^ 5)) * (δ + δ ^ 2)
          = (32 / min γ (γ ^ 5)) *
              (max 1 (linfNormOn Iq f ^ 2) * (((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2))) := by ring
        _ ≤ (32 / min γ (γ ^ 5)) * (max 1 (M_I ^ 2) * (ε + ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_bound (by positivity)
        _ = 32 * (max 1 (M_I ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by ring
    have hmax1C₀_le : max 1 C₀ ≤ K₀ * R := by
      rcases le_or_gt C₀ 1 with hC1 | hC1
      · rw [max_eq_left hC1]; nlinarith only [hK₀_ge32, hR_ge1]
      · rw [max_eq_right hC1.le] at hε_case ⊢
        have h1 : C₀ * ε ≤ K₀ * (s * C₀ ^ 2) := by
          calc C₀ * ε ≤ C₀ * (K₀ * C₀) := mul_le_mul_of_nonneg_left hε_case hC₀_pos.le
            _ = K₀ * (1 * C₀ ^ 2) := by ring
            _ ≤ K₀ * (s * C₀ ^ 2) := by gcongr
        rw [← le_div_iff₀ hε_pos] at h1
        exact h1.trans_eq (by dsimp only [R]; ring)
    have hmax1C₀_sq_le : max 1 (C₀ ^ 2) ≤ K₀ ^ 2 * R ^ 2 := by
      have h1 : max 1 (C₀ ^ 2) = (max 1 C₀) ^ 2 := by
        rcases le_or_gt C₀ 1 with hC1 | hC1
        · rw [max_eq_left hC1, one_pow, max_eq_left (pow_le_one₀ hC₀_pos.le hC1)]
        · rw [max_eq_right hC1.le, max_eq_right (one_le_pow₀ hC1.le)]
      rw [h1]
      calc (max 1 C₀) ^ 2 ≤ (K₀ * R) ^ 2 := pow_le_pow_left₀ (by positivity) hmax1C₀_le 2
        _ = K₀ ^ 2 * R ^ 2 := by ring
    have hratio_ub : s * C₀ ^ 2 / ε' ≤ C_k * R ^ 3 := by
      have h1_le_R2 : 1 ≤ R ^ 2 := one_le_pow₀ hR_ge1
      have h1_le_R3 : 1 ≤ R ^ 3 := one_le_pow₀ hR_ge1
      rcases le_total ε (min (γ ^ 3 / (4 * M)) t_bnd) with hbr | hbr
      · have heq : ε' = ε := min_eq_left hbr
        rw [heq]
        have hR_le : R ≤ R ^ 3 := by nlinarith only [hR_ge1, h1_le_R2]
        have hCk_ge1 : 1 ≤ C_k := by linarith only [hC_k_ge, hK1]
        calc s * C₀ ^ 2 / ε = R := rfl
          _ ≤ 1 * R ^ 3 := by linarith only [hR_le]
          _ ≤ C_k * R ^ 3 := mul_le_mul_of_nonneg_right hCk_ge1 (by positivity)
      · have heq1 : ε' = min (γ ^ 3 / (4 * M)) t_bnd := min_eq_right hbr
        rcases le_total (γ ^ 3 / (4 * M)) t_bnd with hbr2 | hbr2
        · have heq : ε' = γ ^ 3 / (4 * M) := heq1.trans (min_eq_left hbr2)
          rw [heq]
          have h2rt8 : (1 : ℝ) ≤ 2 * Real.sqrt 8 := by
            have hlt : (1 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
            linarith only [hlt]
          have hε_γ2 : ε ≤ γ ^ 2 :=
            (hε_hi.trans (min_le_left _ _)).trans (div_le_self (sq_nonneg γ) h2rt8)
          have hsq : (s * C₀ ^ 2 / (γ ^ 3 / (4 * M))) ^ 2 ≤ (4 * K * R ^ 2) ^ 2 := by
            have hγ6 : ε ^ 3 ≤ γ ^ 6 := by
              calc ε ^ 3 ≤ (γ ^ 2) ^ 3 := pow_le_pow_left₀ hε_pos.le hε_γ2 3
                _ = γ ^ 6 := by ring
            have hs_le_s3 : s ^ 2 ≤ s ^ 3 := by nlinarith only [hs1]
            have hstep : s ^ 2 * C₀ ^ 6 / γ ^ 6 ≤ s ^ 3 * C₀ ^ 6 / ε ^ 3 := by
              calc s ^ 2 * C₀ ^ 6 / γ ^ 6
                  ≤ s ^ 3 * C₀ ^ 6 / γ ^ 6 := by gcongr
                _ ≤ s ^ 3 * C₀ ^ 6 / ε ^ 3 :=
                    div_le_div_of_nonneg_left (by positivity) (pow_pos hε_pos 3) hγ6
            calc (s * C₀ ^ 2 / (γ ^ 3 / (4 * M))) ^ 2
                = 16 * K ^ 2 * (s ^ 2 * C₀ ^ 6 / γ ^ 6) := by dsimp only [M]; field_simp; norm_num
              _ ≤ 16 * K ^ 2 * (s ^ 3 * C₀ ^ 6 / ε ^ 3) :=
                  mul_le_mul_of_nonneg_left hstep (by positivity)
              _ = 16 * K ^ 2 * R ^ 3 := by dsimp only [R]; field_simp
              _ ≤ 16 * K ^ 2 * R ^ 4 := by
                  have hR34 : R ^ 3 ≤ R ^ 4 := by nlinarith only [hR_ge1, h1_le_R3]
                  exact mul_le_mul_of_nonneg_left hR34 (by positivity)
              _ = (4 * K * R ^ 2) ^ 2 := by ring
          have hlin : s * C₀ ^ 2 / (γ ^ 3 / (4 * M)) ≤ 4 * K * R ^ 2 :=
            (abs_le_of_sq_le_sq' hsq (by positivity)).2
          have hR23 : R ^ 2 ≤ R ^ 3 := by nlinarith only [hR_ge1, h1_le_R2]
          calc s * C₀ ^ 2 / (γ ^ 3 / (4 * M))
              ≤ 4 * K * R ^ 2 := hlin
            _ ≤ C_k * R ^ 2 := mul_le_mul_of_nonneg_right hC_k_ge (by positivity)
            _ ≤ C_k * R ^ 3 := mul_le_mul_of_nonneg_left hR23 (by positivity)
        · have heq2 : ε' = t_bnd := heq1.trans (min_eq_right hbr2)
          have hmax_M : max 1 (M ^ 2) ≤ K ^ 2 * max 1 (C₀ ^ 2) := by
            have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
            have h1_le_prod : 1 ≤ K ^ 2 * max 1 (C₀ ^ 2) :=
              (one_mul (1 : ℝ)).symm.le.trans
                (mul_le_mul hK2 (le_max_left 1 (C₀ ^ 2)) zero_le_one (by positivity))
            refine max_le h1_le_prod ?_
            dsimp only [M]
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          have hden2 : max 1 (M ^ 2) * 2 ≤ 2 * (K ^ 2 * max 1 (C₀ ^ 2)) := by
            linarith only [hmax_M]
          rcases le_total (t_target / 2) (Real.sqrt (t_target / 2)) with hbr3 | hbr3
          · have heq : ε' = t_target / 2 := heq2.trans (min_eq_left hbr3)
            rw [heq]
            have htt_lb : ε / (2 * K ^ 2 * max 1 (C₀ ^ 2)) ≤ t_target / 2 := by
              have hε_sum : ε ≤ ε + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
              dsimp only [t_target]
              rw [div_div]
              calc ε / (2 * K ^ 2 * max 1 (C₀ ^ 2))
                  = ε / (2 * (K ^ 2 * max 1 (C₀ ^ 2))) := by ring_nf
                _ ≤ (ε + ε ^ 2) / (2 * (K ^ 2 * max 1 (C₀ ^ 2))) :=
                    div_le_div_of_nonneg_right hε_sum (by positivity)
                _ ≤ (ε + ε ^ 2) / (max 1 (M ^ 2) * 2) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
            calc s * C₀ ^ 2 / (t_target / 2)
                ≤ s * C₀ ^ 2 / (ε / (2 * K ^ 2 * max 1 (C₀ ^ 2))) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) htt_lb
              _ = 2 * K ^ 2 * max 1 (C₀ ^ 2) * R := by dsimp only [R]; field_simp
              _ ≤ 2 * K ^ 2 * (K₀ ^ 2 * R ^ 2) * R := by gcongr
              _ = C_k * R ^ 3 := by dsimp only [C_k]; ring
          · have heq : ε' = Real.sqrt (t_target / 2) := heq2.trans (min_eq_right hbr3)
            rw [heq]
            have htt_sq : ε ^ 2 / (2 * K ^ 2 * max 1 (C₀ ^ 2)) ≤ t_target / 2 := by
              have hε_sum : ε ^ 2 ≤ ε + ε ^ 2 := le_add_of_nonneg_left hε_pos.le
              dsimp only [t_target]
              rw [div_div]
              calc ε ^ 2 / (2 * K ^ 2 * max 1 (C₀ ^ 2))
                  = ε ^ 2 / (2 * (K ^ 2 * max 1 (C₀ ^ 2))) := by ring_nf
                _ ≤ (ε + ε ^ 2) / (2 * (K ^ 2 * max 1 (C₀ ^ 2))) :=
                    div_le_div_of_nonneg_right hε_sum (by positivity)
                _ ≤ (ε + ε ^ 2) / (max 1 (M ^ 2) * 2) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
            have hrt_lb : ε / (Real.sqrt 2 * K * max 1 C₀) ≤ Real.sqrt (t_target / 2) := by
              have hmax_sq : (max 1 C₀) ^ 2 = max 1 (C₀ ^ 2) := by
                rcases le_or_gt C₀ 1 with hC1 | hC1
                · rw [max_eq_left hC1, one_pow, max_eq_left (pow_le_one₀ hC₀_pos.le hC1)]
                · rw [max_eq_right hC1.le, max_eq_right (one_le_pow₀ hC1.le)]
              have hsq : (ε / (Real.sqrt 2 * K * max 1 C₀)) ^ 2 =
                  ε ^ 2 / (2 * K ^ 2 * max 1 (C₀ ^ 2)) := by
                rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hmax_sq]
              exact (Real.le_sqrt (by positivity) (by positivity)).mpr (hsq ▸ htt_sq)
            have hR23 : R ^ 2 ≤ R ^ 3 := by nlinarith only [hR_ge1, h1_le_R2]
            have hrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
            calc s * C₀ ^ 2 / Real.sqrt (t_target / 2)
                ≤ s * C₀ ^ 2 / (ε / (Real.sqrt 2 * K * max 1 C₀)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hrt_lb
              _ = Real.sqrt 2 * K * max 1 C₀ * R := by
                  dsimp only [R]; field_simp [hε_pos.ne']
              _ ≤ Real.sqrt 2 * K * (K₀ * R) * R := by gcongr
              _ = Real.sqrt 2 * K * K₀ * R ^ 2 := by ring
              _ ≤ 2 * K ^ 2 * K₀ ^ 2 * R ^ 2 := by
                  have hK_le : K ≤ K ^ 2 := by nlinarith only [hK1]
                  have hK₀_le : K₀ ≤ K₀ ^ 2 := by nlinarith only [hK₀_ge32]
                  gcongr
              _ ≤ C_k * R ^ 3 := mul_le_mul_of_nonneg_left hR23 (by positivity)
    have hL'_le : Real.log (s * C₀ ^ 2 / ε') ≤ C_scale * Real.log (s * C₀ ^ 2 / ε) := by
      have hCk_pos : 0 < C_k := by dsimp only [C_k, K₀]; positivity
      have h1 : Real.log (s * C₀ ^ 2 / ε') ≤ Real.log (C_k * R ^ 3) :=
        Real.log_le_log (by positivity) hratio_ub
      rw [Real.log_mul hCk_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
      have h2 : Real.log C_k ≤ max 0 (Real.log C_k) * Real.log R :=
        (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hL_ge1)
      have h3 : (3 + max 0 (Real.log C_k)) * Real.log R =
          max 0 (Real.log C_k) * Real.log R + 3 * Real.log R := by ring
      dsimp only [C_scale, R] at h2 h3 ⊢
      linarith only [h1, h2, h3]
    have hL'_pos : 0 < Real.log (s * C₀ ^ 2 / ε') := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hratio'
      rw [Real.log_exp] at h1
      linarith only [h1]
    have hsL'_le : s + Real.log (s * C₀ ^ 2 / ε') ≤ C_scale * (s + Real.log (s * C₀ ^ 2 / ε)) := by
      nlinarith only [hC_scale_ge1, hs1, hL'_le]
    have hpow_le : (Real.log (s * C₀ ^ 2 / ε')) ^ (3 / 2 : ℝ) ≤
        C_scale ^ (3 / 2 : ℝ) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hL_pos.le]
      exact Real.rpow_le_rpow hL'_pos.le hL'_le (by norm_num)
    have hcount : ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
        (C_grid * C_scale ^ (5 / 2 : ℝ)) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
          (s + Real.log (s * C₀ ^ 2 / ε)) := by
      have hC_split : C_scale ^ (3 / 2 : ℝ) * C_scale = C_scale ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add_one (by positivity : C_scale ≠ 0)]
        congr 1; norm_num
      calc ((2 * N + 1) * (2 * H + 1) : ℝ)
          ≤ C_grid * (Real.log (s * C₀ ^ 2 / ε')) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε')) := hcount'
        _ ≤ C_grid * (C_scale ^ (3 / 2 : ℝ) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ)) *
              (C_scale * (s + Real.log (s * C₀ ^ 2 / ε))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_grid_pos.le) hsL'_le
              (by positivity) (by positivity)
        _ = (C_grid * (C_scale ^ (3 / 2 : ℝ) * C_scale)) *
              (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε)) := by ring
        _ = (C_grid * C_scale ^ (5 / 2 : ℝ)) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε)) := by rw [hC_split]
    exact ⟨J, N, H, h, q, hJ2, hh_pos, hcount, τ, hτ_norm, hIcc_err⟩
  · have hε_gt : K₀ * max 1 C₀ < ε := lt_of_not_ge hε_case
    have hε_γ2 : ε ≤ γ ^ 2 / (2 * Real.sqrt 8) := hε_hi.trans (min_le_left _ _)
    obtain ⟨J, N, H, h, q, hJ2, hh_pos, hcondP_q, hq_sub, hq0_le, hqJ_ge, hq_mesh, hcount',
        hcj_ge, hE_δ⟩ :=
      grid_of_error_budget hσ hβ hr hqual hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh
        hε_pos hε_γ2 hratio_ge
    have hC_scale_pow_ge1 : 1 ≤ C_scale ^ (5 / 2 : ℝ) := Real.one_le_rpow hC_scale_ge1 (by norm_num)
    have hcount : ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
        (C_grid * C_scale ^ (5 / 2 : ℝ)) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
          (s + Real.log (s * C₀ ^ 2 / ε)) := by
      refine hcount'.trans ?_
      have hnonneg : 0 ≤ (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
          (s + Real.log (s * C₀ ^ 2 / ε)) := by positivity
      calc C_grid * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
            (s + Real.log (s * C₀ ^ 2 / ε))
          = C_grid * ((Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε))) := by ring
        _ ≤ (C_grid * C_scale ^ (5 / 2 : ℝ)) * ((Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε))) := by
            gcongr; exact le_mul_of_one_le_right hC_grid_pos.le hC_scale_pow_ge1
        _ = (C_grid * C_scale ^ (5 / 2 : ℝ)) * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε)) := by ring
    have hJ1_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
    set δ : ℝ := ε / ((J - 1 : ℕ) : ℝ)
    have hδ_le_ε : δ ≤ ε := div_le_self hε_pos.le hJ1_ge1
    let samples := noisySpectrogram σ β h f (fun _ _ ↦ 0)
    have hlocal_bd : ∀ (j : ℕ) (hj : j + 1 < J) {t : ℝ},
        t ∈ Set.Icc (-s) s →
        t ∈ Set.Icc (q ⟨j, by omega⟩) (q ⟨j + 1, hj⟩) →
        ‖localReconstructive σ β h N H samples (q ⟨j, by omega⟩) (t - q ⟨j, by omega⟩)‖ ≤
          Real.sqrt 2 * M_I + Real.sqrt 2 * ε / γ := fun j hj t ht_Icc ht_q ↦ by
      set pj := q ⟨j, by omega⟩
      set ω := t - pj
      have hω_mem : ω ∈ Set.Icc 0 (q ⟨j + 1, hj⟩ - pj) :=
        ⟨sub_nonneg.mpr ht_q.1, sub_le_sub_right ht_q.2 pj⟩
      have hcj_pos : 0 < approxConstant σ β h N H samples pj :=
        lt_of_lt_of_le (by positivity) (hcj_ge j hj)
      have hsq_cj_pos : 0 < Real.sqrt (approxConstant σ β h N H samples pj) :=
        Real.sqrt_pos.mpr hcj_pos
      have hfpj_ge : γ ≤ ‖f pj‖ := hcondP_q.2.2.2 ⟨j, by omega⟩
      have hfpj_pos : 0 < ‖f pj‖ := lt_of_lt_of_le hγ hfpj_ge
      have hcj_ge_fpj : ‖f pj‖ ^ 2 / 2 ≤ approxConstant σ β h N H samples pj := by
        have h1 := approxConstant_ge_of_dualApproxSum_error hσ hβ h N H samples f (pj := pj)
        have h0_err := hE_δ j hj 0
          ⟨le_rfl, sub_nonneg.mpr (hcondP_q.2.1.monotone (Nat.le_succ j))⟩
        rw [approxErrorTerm_eq_of_pos hσ hβ h N H samples f hcj_pos 0, add_zero] at h0_err
        have hγ_sq : γ ^ 2 ≤ ‖f pj‖ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hγ, abs_of_nonneg (norm_nonneg _)]; exact hfpj_ge)
        have hlt2_8 : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_two).mpr (by norm_num)
        have hδ_half : δ ≤ ‖f pj‖ ^ 2 / 2 :=
          hδ_le_ε.trans ((hε_γ2.trans (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two
            (by linarith only [hlt2_8]))).trans (div_le_div_of_nonneg_right hγ_sq zero_le_two))
        have hnorm0 : ‖tensorProd f 0 pj - dualApproxSum σ β h N H samples pj 0‖ ≤ δ := h0_err
        linarith only [h1, hδ_half, hnorm0]
      have hsq_cj_ge : ‖f pj‖ / Real.sqrt 2 ≤ Real.sqrt (approxConstant σ β h N H samples pj) := by
        rw [Real.le_sqrt (by positivity) hcj_pos.le, div_pow, Real.sq_sqrt zero_le_two]
        exact hcj_ge_fpj
      have herr := hE_δ j hj ω hω_mem
      rw [approxErrorTerm_eq_of_pos hσ hβ h N H samples f hcj_pos ω] at herr
      rw [← sqrt_approxConstant_mul_star_localReconstructive hσ hβ h N H samples hcj_pos ω] at herr
      have hnorm_prod : ‖((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
          star (localReconstructive σ β h N H samples pj ω)‖ ≤
          ‖tensorProd f ω (pj + ω)‖ + δ := by
        have htri := norm_le_norm_add_norm_sub'
          (((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
            star (localReconstructive σ β h N H samples pj ω)) (tensorProd f ω (pj + ω))
        rw [norm_sub_rev] at htri
        linarith only [htri, herr]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_cj_pos.le, norm_star] at hnorm_prod
      have htp_eq : ‖tensorProd f ω (pj + ω)‖ = ‖f pj‖ * ‖f t‖ := by
        rw [tensorProd_apply, show pj + ω - ω = pj by ring, show pj + ω = t by ring,
          norm_mul, norm_star]
      rw [htp_eq] at hnorm_prod
      have hL_le : ‖localReconstructive σ β h N H samples pj ω‖ ≤
          (‖f pj‖ * ‖f t‖ + ε) / (‖f pj‖ / Real.sqrt 2) := by
        calc ‖localReconstructive σ β h N H samples pj ω‖
            ≤ (‖f pj‖ * ‖f t‖ + δ) / Real.sqrt (approxConstant σ β h N H samples pj) :=
              (le_div_iff₀' hsq_cj_pos).mpr hnorm_prod
          _ ≤ (‖f pj‖ * ‖f t‖ + ε) / Real.sqrt (approxConstant σ β h N H samples pj) :=
              div_le_div_of_nonneg_right (by linarith only [hδ_le_ε]) hsq_cj_pos.le
          _ ≤ (‖f pj‖ * ‖f t‖ + ε) / (‖f pj‖ / Real.sqrt 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_cj_ge
      have hft_le : ‖f t‖ ≤ M_I := norm_le_linfNormOn hb_I ht_Icc
      have hdiv_eq : (‖f pj‖ * ‖f t‖ + ε) / (‖f pj‖ / Real.sqrt 2) =
          Real.sqrt 2 * ‖f t‖ + Real.sqrt 2 * ε / ‖f pj‖ := by
        field_simp [hfpj_pos.ne']
      rw [hdiv_eq] at hL_le
      have h1 : Real.sqrt 2 * ‖f t‖ ≤ Real.sqrt 2 * M_I := by gcongr
      have h2 : Real.sqrt 2 * ε / ‖f pj‖ ≤ Real.sqrt 2 * ε / γ :=
        div_le_div_of_nonneg_left (by positivity) hγ hfpj_ge
      linarith only [hL_le, h1, h2]
    have hR_pt_bd : ∀ t ∈ Set.Icc (-s) s,
        ‖f t - 1 * numericalApproxRoutine σ β h N H samples q t‖ ≤
          (1 + Real.sqrt 2) * M_I + Real.sqrt 2 * ε / γ := fun t ht ↦ by
      have hft_le : ‖f t‖ ≤ M_I := norm_le_linfNormOn hb_I ht
      have ht_Iq : t ∈ Set.Icc (q ⟨0, by omega⟩) (q ⟨J - 1, by omega⟩) :=
        ⟨hq0_le.trans ht.1, ht.2.trans hqJ_ge⟩
      have hR_le : ‖numericalApproxRoutine σ β h N H samples q t‖ ≤
          Real.sqrt 2 * M_I + Real.sqrt 2 * ε / γ := by
        rcases eq_or_lt_of_le ht_Iq.1 with ht0 | ht0
        · rw [← ht0, numericalApproxRoutine_at_zero σ β h N H samples (by omega) q]
          have hj0 : 0 + 1 < J := by omega
          have h01 : (⟨0, by omega⟩ : Fin J) ≤ ⟨0 + 1, hj0⟩ := Fin.mk_le_mk.mpr (by omega)
          have hmem : q ⟨0, by omega⟩ ∈ Set.Icc (q ⟨0, by omega⟩) (q ⟨0 + 1, hj0⟩) :=
            ⟨le_rfl, hcondP_q.2.1.monotone h01⟩
          have ht_eq : t ∈ Set.Icc (-s) s := ht
          simpa only [← ht0, sub_self] using hlocal_bd 0 hj0 (ht0 ▸ ht_eq) hmem
        · obtain ⟨j, hj, ht_Ioc⟩ := exists_mem_Ioc_of_gt_mem_Icc hJ2 hcondP_q.2.1 ht0 ht_Iq.2
          rw [numericalApproxRoutine_eq_on_Ioc σ β h N H samples hcondP_q.2.1 hj ht_Ioc]
          refine (norm_mul_le _ _).trans ?_
          have hpre := norm_approxPhasePrefix_le_one σ β h N H samples q j
          have hloc := hlocal_bd j hj ht ⟨ht_Ioc.1.le, ht_Ioc.2⟩
          calc ‖approxPhasePrefix σ β h N H samples q j‖ *
                ‖localReconstructive σ β h N H samples (q ⟨j, by omega⟩)
                  (t - q ⟨j, by omega⟩)‖
              ≤ 1 * ‖localReconstructive σ β h N H samples (q ⟨j, by omega⟩)
                  (t - q ⟨j, by omega⟩)‖ :=
                mul_le_mul_of_nonneg_right hpre (norm_nonneg _)
            _ = ‖localReconstructive σ β h N H samples (q ⟨j, by omega⟩)
                  (t - q ⟨j, by omega⟩)‖ := one_mul _
            _ ≤ Real.sqrt 2 * M_I + Real.sqrt 2 * ε / γ := hloc
      rw [one_mul]
      calc ‖f t - numericalApproxRoutine σ β h N H samples q t‖
          ≤ ‖f t‖ + ‖numericalApproxRoutine σ β h N H samples q t‖ := norm_sub_le _ _
        _ ≤ M_I + (Real.sqrt 2 * M_I + Real.sqrt 2 * ε / γ) := add_le_add hft_le hR_le
        _ = (1 + Real.sqrt 2) * M_I + Real.sqrt 2 * ε / γ := by ring
    have hK_pos : 0 < K := by linarith only [hK1]
    have hε_gt_KC₀ : K₀ * C₀ < ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hε_gt
    have hγ_gt_1 : 1 < γ := by
      have h1 : 1 < 2 * Real.sqrt 8 * ε := by
        have hlt1 : (1 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
        have hε_gt_K₀ : K₀ < ε :=
          lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hε_gt
        nlinarith only [hlt1, hε_gt_K₀, hK₀_ge32]
      have h2 : 1 < γ ^ 2 := by
        have hle := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt 8)).mp hε_γ2
        linarith only [h1, hle]
      nlinarith only [hγ, h2]
    have hmin_γ : min γ (γ ^ 5) = γ :=
      min_eq_left (by simpa using pow_le_pow_right₀ hγ_gt_1.le (by decide : 1 ≤ 5))
    have hγ_le_KC₀ : γ ≤ K * C₀ := (hfp 0).trans (hMf (p 0))
    have h32γ_lt_ε : 32 * γ < ε := by
      dsimp only [K₀] at hε_gt_KC₀; linarith only [hγ_le_KC₀, hε_gt_KC₀]
    have hM_ge_MI : M_I ≤ max 1 (M_I ^ 2) := by
      rcases le_or_gt M_I 1 with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · exact (by nlinarith only [h1] : M_I ≤ M_I ^ 2).trans (le_max_right _ _)
    have hrt2_lt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    have hterm1 : (1 + Real.sqrt 2) * M_I ≤ 16 * (max 1 (M_I ^ 2) / γ) * (ε + ε ^ 2) := by
      have hratio_ge1 : 1 ≤ ε / γ := (one_le_div hγ).mpr (by linarith only [h32γ_lt_ε, hγ])
      have hε2_ge : ε ≤ ε + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      calc (1 + Real.sqrt 2) * M_I
          ≤ 3 * max 1 (M_I ^ 2) :=
            mul_le_mul (by linarith only [hrt2_lt2]) hM_ge_MI hMI_nonneg (by positivity)
        _ ≤ 16 * max 1 (M_I ^ 2) * (ε / γ) := by
            have hmax1 : 1 ≤ max 1 (M_I ^ 2) := le_max_left _ _
            nlinarith only [hratio_ge1, hmax1]
        _ = 16 * (max 1 (M_I ^ 2) / γ) * ε := by ring
        _ ≤ 16 * (max 1 (M_I ^ 2) / γ) * (ε + ε ^ 2) :=
            mul_le_mul_of_nonneg_left hε2_ge (by positivity)
    have hterm2 : Real.sqrt 2 * ε / γ ≤ 16 * (max 1 (M_I ^ 2) / γ) * (ε + ε ^ 2) := by
      have hε_sq : ε ≤ ε + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hmax1 : 1 ≤ max 1 (M_I ^ 2) := le_max_left _ _
      calc Real.sqrt 2 * ε / γ
          ≤ 2 * (ε / γ) := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hrt2_lt2 (by positivity)
        _ ≤ 16 * (1 / γ) * ε := by
            have heq : 16 * (1 / γ) * ε = 16 * (ε / γ) := by ring
            rw [heq]
            linarith only [div_pos hε_pos hγ]
        _ ≤ 16 * (max 1 (M_I ^ 2) / γ) * (ε + ε ^ 2) := by
            gcongr
    have hIcc_err : linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - 1 * numericalApproxRoutine σ β h N H samples q t) ≤
        32 * (max 1 (M_I ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
      rw [hmin_γ]
      refine linfNormOn_le hIcc_ne fun t ht ↦ (hR_pt_bd t ht).trans ?_
      linarith only [hterm1, hterm2]
    exact ⟨J, N, H, h, q, hJ2, hh_pos, hcount, ⟨1, norm_one, hIcc_err⟩⟩

end Papers.arxiv_2109_02494
end
