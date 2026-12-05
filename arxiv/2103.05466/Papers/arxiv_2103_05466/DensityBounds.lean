module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2103_05466.Dimensions
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lebesgue Density Lower and Upper Bounds (Section 3.3)

Lebesgue density lower bounds for mixed Hausdorff dimension and $L^p$ density upper bounds for
mixed packing and pre-packing dimensions (`arXiv:2103.05466v1`, Propositions 3.3 and 3.4) proved
under standard Lean axioms:

1. **Lebesgue density lower bounds**: `dim_div_one_sub_le_mixedHausdorffDim`,
   `one_sub_div_le_mixedHausdorffDim`, `dim_div_one_sub_le_mixedHausdorffDim_fin1`,
   `one_sub_div_le_mixedHausdorffDim_fin1`, and their Radon–Nikodym formulations
   `dim_div_one_sub_le_mixedHausdorffDim_of_ac`, `one_sub_div_le_mixedHausdorffDim_of_ac`,
   `dim_div_one_sub_le_mixedHausdorffDim_fin1_of_ac`,
   `one_sub_div_le_mixedHausdorffDim_fin1_of_ac`,
   `dim_div_one_sub_le_mixedHausdorffDim_of_pos_rnDeriv`,
   `one_sub_div_le_mixedHausdorffDim_of_pos_rnDeriv`,
   `dim_div_one_sub_le_mixedHausdorffDim_fin1_of_pos_rnDeriv`, and
   `one_sub_div_le_mixedHausdorffDim_fin1_of_pos_rnDeriv`.
2. **$L^p$ density upper bounds**: `mixedPackingPreDim_le_dim_mul_max_of_integrable_rpow`,
   `mixedPackingDim_le_dim_mul_max_of_integrable_rpow`, `mixedPackingDim_le_max_of_integrable_rpow`,
   `mixedPackingDim_le_dim_mul_max_of_memLp`, `mixedPackingDim_le_max_of_memLp`, and their
   Radon–Nikodym formulations `mixedPackingDim_le_dim_mul_max_of_memLp_rnDeriv` and
   `mixedPackingDim_le_max_of_memLp_rnDeriv`.

## Source correspondence

`main.tex` (`arXiv:2103.05466v1`) lines 686–801
(`\label{lowerboundbmunu}`, `\label{lowerboundBmunu}`, and Remark).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

section DensityBounds

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))

private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))

private lemma rpow_anti_of_le_one {u : ℝ≥0∞} {a b : ℝ} (hu : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [ENNReal.zero_rpow_of_neg ha]; exact le_top
    · rcases eq_or_lt_of_le hab with rfl | hb
      · exact le_rfl
      · simp [ENNReal.zero_rpow_of_pos hb]
    · simp [ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos (ha.trans_le hab)]
  · calc u ^ b = u ^ (a + (b - a)) := by rw [add_sub_cancel]
      _ = u ^ a * u ^ (b - a) := ENNReal.rpow_add a (b - a) hu0 (hu.trans_lt ENNReal.one_lt_top).ne
      _ ≤ u ^ a * 1 := mul_le_mul' le_rfl
          (by simpa using ENNReal.rpow_le_rpow hu (sub_nonneg.mpr hab))
      _ = u ^ a := mul_one _

private lemma finset_prod_rpow_sum_of_nonneg {k : ℕ} {u : ℝ≥0∞} (hutop : u ≠ ⊤) {f : Fin k → ℝ}
    (hf : ∀ j, 0 ≤ f j) : (∏ j : Fin k, u ^ f j) = u ^ (∑ j : Fin k, f j) := by
  classical
  rcases eq_or_ne u 0 with rfl | hu0
  · by_cases h0 : ∀ j, f j = 0
    · simp [h0]
    · push Not at h0; obtain ⟨j₀, hj₀⟩ := h0
      have hpos : 0 < f j₀ := lt_of_le_of_ne (hf j₀) hj₀.symm
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (ENNReal.zero_rpow_of_pos hpos),
        ENNReal.zero_rpow_of_pos (lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hf j)
          (Finset.mem_univ j₀)))]
  · suffices ∀ s : Finset (Fin k), (∏ j ∈ s, u ^ f j) = u ^ (∑ j ∈ s, f j) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hu0 hutop]

private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b := by
  induction a using EReal.rec with
  | bot => induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x => induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y => exact ⟨(x + y) / 2,
        EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hab]),
        EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hab])⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim

private lemma coe_le_ereal_of_forall_lt {x : EReal} {a : ℝ}
    (h : ∀ t : ℝ, t < a → (t : EReal) ≤ x) : (a : EReal) ≤ x := by
  by_contra hlt; push Not at hlt; obtain ⟨t, hxt, hta⟩ := exists_real_btwn_ereal hlt
  exact hxt.not_ge (h t (EReal.coe_lt_coe_iff.mp hta))

private lemma unitBallVol_pos (d : ℕ) : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
  div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))

private lemma volume_ball_eq_ofReal {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) : volume (ball x r) =
      ENNReal.ofReal ((√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]

private lemma ahlfors_ball_rpow_bounds {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsAhlforsMeasure ν α) :
    ∃ c₁ c₂ δ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₀ ∧
      ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → r < δ₀ → ∀ t : ℝ,
        ENNReal.ofReal (min (c₁ ^ t) (c₂ ^ t) * r ^ (α * t)) ≤ (ν (ball x r)) ^ t ∧
        (ν (ball x r)) ^ t ≤ ENNReal.ofReal (max (c₁ ^ t) (c₂ ^ t) * r ^ (α * t)) := by
  obtain ⟨hqa, c₁, hc₁, δ₂, hδ₂, hlow⟩ := hν
  obtain ⟨M, hM, δ₁, hδ₁, hball⟩ := hqa.exists_bound_ball
  have hc₂ : 0 < M * (2 : ℝ) ^ α := mul_pos hM (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨c₁, M * (2 : ℝ) ^ α, min (δ₁ / 2) δ₂, hc₁, hc₂, lt_min (half_pos hδ₁) hδ₂,
    fun x hx r hr hrδ t ↦ ?_⟩
  have hlo := hlow x hx r hr (hrδ.trans_le (min_le_right _ _))
  have hhi : ν (ball x r) ≤ ENNReal.ofReal (M * (2 : ℝ) ^ α * r ^ α) :=
    (hball x r hr (by linarith [hrδ.trans_le (min_le_left _ _)])).trans_eq (by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow zero_le_two hr.le,
        ← ENNReal.ofReal_mul hM.le, mul_assoc])
  have hpow : ∀ c : ℝ, 0 < c → (ENNReal.ofReal (c * r ^ α)) ^ t =
      ENNReal.ofReal (c ^ t * r ^ (α * t)) := fun c hc ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hc (Real.rpow_pos_of_pos hr _)),
      Real.mul_rpow hc.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg hr.le _))).trans ((hpow c₁ hc₁).symm.trans_le
        (ENNReal.rpow_le_rpow hlo ht)), (ENNReal.rpow_le_rpow hhi ht).trans
        ((hpow _ hc₂).trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.rpow_nonneg hr.le _))))⟩
  · exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg hr.le _))).trans ((hpow _ hc₂).symm.trans_le
        (rpow_le_rpow_of_nonpos ht.le hhi)), (rpow_le_rpow_of_nonpos ht.le hlo).trans
        ((hpow c₁ hc₁).trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.rpow_nonneg hr.le _))))⟩

private lemma ball_vol_le_one_bound [NeZero d] :
    let ω : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
    ∃ r₀ > (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r < r₀ →
      r ≤ 1 ∧ volume (ball x r) = ENNReal.ofReal (ω * r ^ d) ∧ volume (ball x r) ≤ 1 := by
  let ω := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hω := unitBallVol_pos d; have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨min 1 ((ω⁻¹) ^ (1 / (d : ℝ))),
    lt_min zero_lt_one (Real.rpow_pos_of_pos (inv_pos.mpr hω) _), fun x {r} hr hr₀ ↦ ?_⟩
  have hrpow : r ^ d ≤ ((ω⁻¹) ^ (1 / (d : ℝ))) ^ (d : ℝ) := (Real.rpow_natCast r d).symm ▸
    Real.rpow_le_rpow hr.le (hr₀.trans_le (min_le_right _ _)).le hd.le
  rw [← Real.rpow_mul (inv_nonneg.mpr hω.le), one_div_mul_cancel hd.ne', Real.rpow_one] at hrpow
  have hvol := volume_ball_eq_ofReal x hr.le
  exact ⟨(hr₀.trans_le (min_le_left _ _)).le, hvol, hvol ▸ ENNReal.ofReal_le_one.mpr
    ((mul_le_mul_of_nonneg_left hrpow hω.le).trans_eq (mul_inv_cancel₀ hω.ne'))⟩

/-! ### Lebesgue Density Lower Bounds (Proposition 3.3) -/

private lemma finset_prod_rpow_sum_of_ne_zero_ne_top {k : ℕ} {u : ℝ≥0∞} (hu0 : u ≠ 0)
    (hutop : u ≠ ⊤) (f : Fin k → ℝ) : (∏ j : Fin k, u ^ f j) = u ^ (∑ j : Fin k, f j) := by
  classical
  suffices ∀ s : Finset (Fin k), (∏ j ∈ s, u ^ f j) = u ^ (∑ j ∈ s, f j) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hu0 hutop]

private lemma volume_closedBall_eq_ofReal {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) : volume (closedBall x r) =
      ENNReal.ofReal ((√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]

private lemma volume_closedBall_half_eq {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x (r / 2)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (ball x r) := by
  rw [volume_closedBall_eq_ofReal x (by positivity), volume_ball_eq_ofReal x hr,
    ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) d)]
  congr 1; rw [show r / 2 = (1 / 2 : ℝ) * r by ring, mul_pow]; ring

private lemma exists_besicovitch_good_subset {d k : ℕ} [NeZero d]
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B) :
    ∃ (B' : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ), B' ⊆ B ∧ 0 < volume B' ∧
      ∀ x ∈ B', ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1)) * volume (ball x r) ≤ volume (B ∩ ball x r) ∧
        ∀ j : Fin k, μ j (ball x r) ≤ ENNReal.ofReal (m + 1 : ℝ) * volume (ball x r) := by
  classical
  let ω : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hω : 0 < ω := unitBallVol_pos d
  let B' : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    {x ∈ B | ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1)) * volume (ball x r) ≤ volume (B ∩ ball x r) ∧
      ∀ j : Fin k, μ j (ball x r) ≤ ENNReal.ofReal (m + 1 : ℝ) * volume (ball x r)}
  have h_dens : ∀ᵐ x ∂volume, x ∈ B →
      Tendsto (fun r ↦ volume (B ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 1) :=
    (ae_restrict_iff' hB_meas).mp (Besicovitch.ae_tendsto_measure_inter_div volume B)
  have h_rn : ∀ᵐ x ∂volume, ∀ j : Fin k,
      Tendsto (fun r ↦ μ j (closedBall x r) / volume (closedBall x r)) (𝓝[>] 0)
        (𝓝 ((μ j).rnDeriv volume x)) ∧ (μ j).rnDeriv volume x < ⊤ :=
    ae_all_iff.mpr fun j ↦ (Besicovitch.ae_tendsto_rnDeriv (μ j) volume).and
      (Measure.rnDeriv_lt_top (μ j) volume)
  have h_ae : ∀ᵐ x ∂volume, x ∈ B → ∃ m : ℕ, x ∈ B' m := by
    filter_upwards [h_dens, h_rn] with x hx_dens hx_rn hxB
    have h1_lt : ENNReal.ofReal (1 / 2 : ℝ) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
    obtain ⟨δ₀, hδ₀, hIoc₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      ((hx_dens hxB).eventually (Ioi_mem_nhds h1_lt))
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ₀
    let K : Fin k → ℕ := fun j ↦ Nat.ceil (((μ j).rnDeriv volume x).toReal + 1)
    have hK_lt : ∀ j : Fin k, (μ j).rnDeriv volume x < ENNReal.ofReal (K j : ℝ) := fun j ↦ by
      have hlt_top := (hx_rn j).2
      rw [← ENNReal.ofReal_toReal hlt_top.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact lt_of_lt_of_le (lt_add_one _) (Nat.le_ceil _)
    have hδ_ex : ∀ j : Fin k, ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
        μ j (closedBall x r) / volume (closedBall x r) < ENNReal.ofReal (K j : ℝ) := fun j ↦ by
      obtain ⟨δj, hδj, hIocj⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        ((hx_rn j).1.eventually (Iio_mem_nhds (hK_lt j)))
      exact ⟨δj, hδj, fun r hr hle ↦ hIocj ⟨hr, hle⟩⟩
    choose δ hδ_pos hδ_bd using hδ_ex
    have hN_ex : ∀ j : Fin k, ∃ N : ℕ, 1 / (N + 1 : ℝ) < δ j :=
      fun j ↦ exists_nat_one_div_lt (hδ_pos j)
    choose N hN_lt using hN_ex
    let m : ℕ := max N₀ (Finset.univ.sup fun j : Fin k ↦ max (N j) (K j))
    refine ⟨m, hxB, fun r hr hrm ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · have hs_pos : 0 < r / 2 := half_pos hr
      have hm_ge : (N₀ : ℝ) ≤ m := by exact_mod_cast le_max_left N₀ _
      have hs_le : r / 2 ≤ δ₀ := by
        have hinv : 1 / (m + 1 : ℝ) ≤ 1 / (N₀ + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hdiv_gt : ENNReal.ofReal (1 / 2 : ℝ) <
          volume (B ∩ closedBall x (r / 2)) / volume (closedBall x (r / 2)) :=
        hIoc₀ ⟨hs_pos, hs_le⟩
      have hvs_eq := volume_closedBall_eq_ofReal x hs_pos.le
      have hvs_pos : 0 < volume (closedBall x (r / 2)) := by
        rw [hvs_eq]; exact ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos hs_pos d))
      have hvs_top : volume (closedBall x (r / 2)) ≠ ⊤ := by
        rw [hvs_eq]; exact ENNReal.ofReal_ne_top
      have hmul_lt := (ENNReal.lt_div_iff_mul_lt (Or.inl hvs_pos.ne')
        (Or.inl hvs_top)).mp hdiv_gt
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1)) * volume (ball x r)
          = ENNReal.ofReal (1 / 2 : ℝ) *
              (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (ball x r)) := by
            rw [pow_succ', ENNReal.ofReal_mul (by norm_num), mul_assoc]
        _ = ENNReal.ofReal (1 / 2 : ℝ) * volume (closedBall x (r / 2)) := by
            rw [volume_closedBall_half_eq x hr.le]
        _ ≤ volume (B ∩ closedBall x (r / 2)) := hmul_lt.le
        _ ≤ volume (B ∩ ball x r) :=
            measure_mono (inter_subset_inter_right B (Metric.closedBall_subset_ball (by linarith)))
    · have hsup : max (N j) (K j) ≤ m := le_trans
        (Finset.le_sup (f := fun i : Fin k ↦ max (N i) (K i)) (Finset.mem_univ j))
        (le_max_right _ _)
      have hNj : (N j : ℝ) ≤ m := by exact_mod_cast (le_max_left (N j) (K j)).trans hsup
      have hKj : (K j : ℝ) ≤ (m + 1 : ℝ) := by
        have : K j ≤ m + 1 := ((le_max_right (N j) (K j)).trans hsup).trans (Nat.le_succ m)
        exact_mod_cast this
      have hr_le : r ≤ δ j := by
        have hinv : 1 / (m + 1 : ℝ) ≤ 1 / (N j + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith [hN_lt j]
      have hdiv_lt := hδ_bd j r hr hr_le
      have hvr_eq := volume_closedBall_eq_ofReal x hr.le
      have hvr_pos : 0 < volume (closedBall x r) := by
        rw [hvr_eq]; exact ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos hr d))
      have hvr_top : volume (closedBall x r) ≠ ⊤ := by
        rw [hvr_eq]; exact ENNReal.ofReal_ne_top
      have hmul_lt := (ENNReal.div_lt_iff (Or.inl hvr_pos.ne') (Or.inl hvr_top)).mp hdiv_lt
      calc μ j (ball x r) ≤ μ j (closedBall x r) := measure_mono Metric.ball_subset_closedBall
        _ ≤ ENNReal.ofReal (K j : ℝ) * volume (closedBall x r) := hmul_lt.le
        _ = ENNReal.ofReal (K j : ℝ) * volume (ball x r) := by
            rw [volume_closedBall_eq_ofReal x hr.le, volume_ball_eq_ofReal x hr.le]
        _ ≤ ENNReal.ofReal (m + 1 : ℝ) * volume (ball x r) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hKj) le_rfl
  have hnull : volume (B \ ⋃ m : ℕ, B' m) = 0 := by
    have h_eq : {x | ¬ (x ∈ B → ∃ m : ℕ, x ∈ B' m)} = B \ ⋃ m : ℕ, B' m := by
      ext x; simp [not_imp]
    rwa [ae_iff, h_eq] at h_ae
  by_contra hnone
  have h0 : ∀ m : ℕ, volume (B' m) = 0 := fun m ↦ by
    by_contra hm0; exact hnone ⟨B' m, m, fun _ hx ↦ hx.1, pos_iff_ne_zero.mpr hm0, fun _ hx ↦ hx.2⟩
  have hB0 : volume B = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono (show B ⊆ (B \ ⋃ m, B' m) ∪ ⋃ m, B' m from
      fun x hx ↦ if h : x ∈ ⋃ m, B' m then Or.inr h else Or.inl ⟨hx, h⟩)).trans ?_)
    rw [← zero_add (0 : ℝ≥0∞)]
    exact (measure_union_le _ _).trans (add_le_add hnull.le (measure_iUnion_null h0).le)
  exact hB_pos.ne' hB0

private lemma exists_mu_prod_lower_bound {d k : ℕ} [NeZero d]
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hμ_dens : ∀ j, μ j = volume.withDensity (g j))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B)
    (hγ : ∀ j, ∃ γ > (0 : ℝ), ∀ x ∈ B, ENNReal.ofReal γ ≤ g j x) (q : EuclideanSpace ℝ (Fin k)) :
    ∃ (B' : Set (EuclideanSpace ℝ (Fin d))) (C_μ δ₁ : ℝ),
      B' ⊆ B ∧ 0 < volume B' ∧ 0 < C_μ ∧ 0 < δ₁ ∧
      ∀ x ∈ B', ∀ r : ℝ, 0 < r → r < δ₁ →
        r ≤ 1 ∧ volume (ball x r) =
          ENNReal.ofReal ((√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) ∧
        volume (ball x r) ≤ 1 ∧
        ENNReal.ofReal C_μ * (volume (ball x r)) ^ (∑ j : Fin k, q.ofLp j) ≤
          ∏ j : Fin k, (μ j (ball x r)) ^ (q.ofLp j) := by
  classical
  choose γ hγ_pos hγ_le using hγ
  obtain ⟨B', m, hB'B, hB'_pos, hB'_bd⟩ := exists_besicovitch_good_subset μ hB_meas hB_pos
  obtain ⟨r₀, hr₀, hvol_bd⟩ := ball_vol_le_one_bound (d := d)
  let ω : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1); have hω : 0 < ω := unitBallVol_pos d
  let δ₁ : ℝ := min (1 / (m + 1 : ℝ)) r₀; have hδ₁ : 0 < δ₁ := lt_min (by positivity) hr₀
  let a : Fin k → ℝ := fun j ↦ γ j * (1 / 2 : ℝ) ^ (d + 1)
  have ha_pos : ∀ j, 0 < a j := fun j ↦ mul_pos (hγ_pos j) (by positivity)
  let b : ℝ := (m + 1 : ℝ); have hb_pos : 0 < b := by positivity
  let c : Fin k → ℝ := fun j ↦ if 0 ≤ q.ofLp j then (a j) ^ (q.ofLp j) else b ^ (q.ofLp j)
  have hc_pos : ∀ j, 0 < c j := fun j ↦ by
    dsimp [c]; split_ifs
    · exact Real.rpow_pos_of_pos (ha_pos j) _
    · exact Real.rpow_pos_of_pos hb_pos _
  let C_μ : ℝ := ∏ j : Fin k, c j
  refine ⟨B', C_μ, δ₁, hB'B, hB'_pos, Finset.prod_pos fun j _ ↦ hc_pos j, hδ₁,
    fun x hx r hr hrδ ↦ ?_⟩
  have hrm : r < 1 / (m + 1 : ℝ) := hrδ.trans_le (min_le_left _ _)
  have hrr₀ : r < r₀ := hrδ.trans_le (min_le_right _ _)
  obtain ⟨hB_vol, hμ_upp⟩ := hB'_bd x hx r hr hrm
  obtain ⟨hr1, hvol_eq, hvol_le1⟩ := hvol_bd x hr hrr₀
  let v : ℝ≥0∞ := volume (ball x r)
  have hv_pos : 0 < v := by
    dsimp [v]; rw [hvol_eq]; exact ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos hr d))
  have hv_top : v ≠ ⊤ := (hvol_le1.trans_lt ENNReal.one_lt_top).ne
  have hμ_low : ∀ j : Fin k, ENNReal.ofReal (a j) * v ≤ μ j (ball x r) := fun j ↦ calc
    ENNReal.ofReal (a j) * v
        = ENNReal.ofReal (γ j) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1)) * v) := by
          dsimp [a]; rw [ENNReal.ofReal_mul (hγ_pos j).le, mul_assoc]
    _ ≤ ENNReal.ofReal (γ j) * volume (B ∩ ball x r) := mul_le_mul' le_rfl hB_vol
    _ = ∫⁻ _ in B ∩ ball x r, ENNReal.ofReal (γ j) ∂volume :=
          (setLIntegral_const (B ∩ ball x r) (ENNReal.ofReal (γ j))).symm
    _ ≤ ∫⁻ y in B ∩ ball x r, g j y ∂volume :=
          setLIntegral_mono' (hB_meas.inter measurableSet_ball) fun y hy ↦ hγ_le j y hy.1
    _ ≤ ∫⁻ y in ball x r, g j y ∂volume := lintegral_mono_set inter_subset_right
    _ = μ j (ball x r) := by rw [← withDensity_apply (g j) measurableSet_ball, ← hμ_dens j]
  have hterm : ∀ j : Fin k,
      ENNReal.ofReal (c j) * v ^ (q.ofLp j) ≤ (μ j (ball x r)) ^ (q.ofLp j) := fun j ↦ by
    by_cases hqj : 0 ≤ q.ofLp j
    · have hcj : c j = (a j) ^ (q.ofLp j) := ite_eq_left_iff.mpr fun h ↦ (h hqj).elim
      rw [hcj, ← ENNReal.ofReal_rpow_of_pos (ha_pos j), ← ENNReal.mul_rpow_of_nonneg _ _ hqj]
      exact ENNReal.rpow_le_rpow (hμ_low j) hqj
    · have hqj_lt : q.ofLp j < 0 := lt_of_not_ge hqj
      have hcj : c j = b ^ (q.ofLp j) := ite_eq_right_iff.mpr fun h ↦ (hqj h).elim
      rw [hcj, ← ENNReal.ofReal_rpow_of_pos hb_pos,
        ← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hv_top]
      exact rpow_le_rpow_of_nonpos hqj_lt.le (hμ_upp j)
  refine ⟨hr1, hvol_eq, hvol_le1, ?_⟩
  calc ENNReal.ofReal C_μ * v ^ (∑ j : Fin k, q.ofLp j)
      = (∏ j : Fin k, ENNReal.ofReal (c j)) * (∏ j : Fin k, v ^ (q.ofLp j)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hc_pos j).le,
          finset_prod_rpow_sum_of_ne_zero_ne_top hv_pos.ne' hv_top]
    _ = ∏ j : Fin k, (ENNReal.ofReal (c j) * v ^ (q.ofLp j)) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ j : Fin k, (μ j (ball x r)) ^ (q.ofLp j) := Finset.prod_le_prod fun j _ ↦ hterm j

private lemma mixedHausdorffMeasure_ne_zero_of_prod_and_nu {d k : ℕ} [NeZero d]
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k))
    {α t C_μ C_ν δ : ℝ} (hCμ : 0 < C_μ) (hCν : 0 < C_ν) (hδ : 0 < δ)
    (hexp : (∑ j : Fin k, q.ofLp j) + α * t / d ≤ 1)
    {B' E : Set (EuclideanSpace ℝ (Fin d))} (hB'E : B' ⊆ E) (hB'_pos : 0 < volume B')
    (hmu : ∀ x ∈ B', ∀ r : ℝ, 0 < r → r < δ →
      volume (ball x r) =
        ENNReal.ofReal ((√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) ∧
      volume (ball x r) ≤ 1 ∧
      ENNReal.ofReal C_μ * (volume (ball x r)) ^ (∑ j : Fin k, q.ofLp j) ≤
        ∏ j : Fin k, (μ j (ball x r)) ^ (q.ofLp j))
    (hν_bd : ∀ x ∈ B', ∀ r : ℝ, 0 < r → r < δ →
      ENNReal.ofReal (C_ν * r ^ (α * t)) ≤ (ν (ball x r)) ^ t) :
    mixedHausdorffMeasure μ ν q t E ≠ 0 := by
  let ω : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1); have hω : 0 < ω := unitBallVol_pos d
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let C_ν' : ℝ := C_ν * ω⁻¹ ^ (α * t / d)
  have hCν' : 0 < C_ν' := mul_pos hCν (Real.rpow_pos_of_pos (inv_pos.mpr hω) _)
  let C_tot : ℝ := C_μ * C_ν'; have hCtot : 0 < C_tot := mul_pos hCμ hCν'
  have hball_wt : ∀ x ∈ B', ∀ r : ℝ, 0 < r → r < δ →
      ENNReal.ofReal C_tot * volume (ball x r) ≤ mixedBallWeight μ ν q t x r := by
    intro x hx r hr hrδ; obtain ⟨hvol_eq, hvol_le1, hprod_le⟩ := hmu x hx r hr hrδ
    let v : ℝ≥0∞ := volume (ball x r)
    have hv_pos : 0 < v := by
      dsimp [v]; rw [hvol_eq]; exact ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos hr d))
    have hv_top : v ≠ ⊤ := (hvol_le1.trans_lt ENNReal.one_lt_top).ne
    have hr_pow : r ^ (α * t) = ω⁻¹ ^ (α * t / d) * (ω * r ^ d) ^ (α * t / d) := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hω.le) (mul_nonneg hω.le (pow_nonneg hr.le d)),
        ← mul_assoc, inv_mul_cancel₀ hω.ne', one_mul, ← Real.rpow_natCast r d,
        ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hd.ne']
    have hν_le : ENNReal.ofReal C_ν' * v ^ (α * t / d) ≤ (ν (ball x r)) ^ t := by
      have hν_eq : ENNReal.ofReal C_ν' * v ^ (α * t / d) = ENNReal.ofReal (C_ν * r ^ (α * t)) := by
        dsimp [v, C_ν']; rw [hvol_eq, ENNReal.ofReal_rpow_of_pos (mul_pos hω (pow_pos hr d)),
          ← ENNReal.ofReal_mul (mul_nonneg hCν.le (Real.rpow_nonneg (inv_nonneg.mpr hω.le) _))]
        congr 1; rw [mul_assoc, ← hr_pow]
      exact hν_eq.trans_le (hν_bd x hx r hr hrδ)
    have hv_pow_le : v ≤ v ^ ((∑ j : Fin k, q.ofLp j) + α * t / d) := by
      conv_lhs => rw [← ENNReal.rpow_one v]
      exact rpow_anti_of_le_one hvol_le1 hexp
    rw [mixedBallWeight_def]
    calc ENNReal.ofReal C_tot * v
        ≤ ENNReal.ofReal C_tot * v ^ ((∑ j : Fin k, q.ofLp j) + α * t / d) :=
          mul_le_mul' le_rfl hv_pow_le
      _ = (ENNReal.ofReal C_μ * v ^ (∑ j : Fin k, q.ofLp j)) *
            (ENNReal.ofReal C_ν' * v ^ (α * t / d)) := by
          dsimp [C_tot]
          rw [ENNReal.ofReal_mul hCμ.le, ENNReal.rpow_add _ _ hv_pos.ne' hv_top]; ring
      _ ≤ (∏ j : Fin k, (μ j (ball x r)) ^ (q.ofLp j)) * (ν (ball x r)) ^ t :=
          mul_le_mul' hprod_le hν_le
  have hpre_ge : ENNReal.ofReal C_tot * volume B' ≤ mixedHausdorffPreAux μ ν q t δ B' := by
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
    have : Countable ↥S := S.to_countable
    have hcov : B' ⊆ ⋃ i : ↥S, ball (x i.1) (r i.1) := fun z hz ↦
      let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.2 hz); mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    have hvol_cov : volume B' ≤ ∑' i : ↥S, volume (ball (x i.1) (r i.1)) :=
      (measure_mono hcov).trans (measure_iUnion_le _)
    calc ENNReal.ofReal C_tot * volume B'
        ≤ ENNReal.ofReal C_tot * ∑' i : ↥S, volume (ball (x i.1) (r i.1)) :=
          mul_le_mul' le_rfl hvol_cov
      _ = ∑' i : ↥S, ENNReal.ofReal C_tot * volume (ball (x i.1) (r i.1)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i : ↥S, mixedBallWeight μ ν q t (x i.1) (r i.1) :=
          tsum_le_tsum fun i ↦ hball_wt (x i.1) (hc.1 i.1 i.2).1 (r i.1) (hc.1 i.1 i.2).2.1
            (by linarith [(hc.1 i.1 i.2).2.2])
  have hmeas_ge : ENNReal.ofReal C_tot * volume B' ≤ mixedHausdorffMeasure μ ν q t E :=
    hpre_ge.trans ((mixedHausdorffPreAux_le_mixedHausdorffPre μ ν q t hδ B').trans
      ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t B').trans
        (mixedHausdorffMeasure_mono μ ν q t hB'E)))
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hCtot).ne' hB'_pos.ne').trans_le hmeas_ge |>.ne'

/-- Lebesgue density lower bound for mixed Hausdorff dimension ($d$-scaled form). -/
theorem dim_div_one_sub_le_mixedHausdorffDim [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hμ_dens : ∀ j, μ j = volume.withDensity (g j)) (hsub : vectorSupport μ ⊆ ν.support)
    {E B : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ) (hBE : B ⊆ E)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B)
    (hγ : ∀ j, ∃ γ > (0 : ℝ), ∀ x ∈ B, ENNReal.ofReal γ ≤ g j x)
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E := by
  obtain ⟨B', C_μ, δ₁, hB'B, hB'_pos, hCμ_pos, hδ₁, hmu_bd⟩ :=
    exists_mu_prod_lower_bound μ hμ_dens hB_meas hB_pos hγ q
  have hα : 0 < α := hν.1.alpha_pos; have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rcases eq_or_lt_of_le hq_sum with hsq1 | hsq_lt
  · rw [show (d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α = 0 by rw [hsq1]; ring]
    refine coe_le_ereal_of_forall_lt fun t ht ↦ ?_
    obtain ⟨M, hM, δ₂, hδ₂, hball⟩ := hν.1.exists_bound_ball
    let C_ν : ℝ := (M * (2 : ℝ) ^ α) ^ t
    have hCν_pos : 0 < C_ν :=
      Real.rpow_pos_of_pos (mul_pos hM (Real.rpow_pos_of_pos zero_lt_two _)) _
    have hexp : (∑ j : Fin k, q.ofLp j) + α * t / d ≤ 1 := by
      have : α * t / d < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα ht) hd
      linarith
    refine le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ ν q hν.1
      (mixedHausdorffMeasure_ne_zero_of_prod_and_nu μ ν q hCμ_pos hCν_pos
        (lt_min hδ₁ (half_pos hδ₂)) hexp (hB'B.trans hBE) hB'_pos
        (fun x hx r hr hrδ ↦ (hmu_bd x hx r hr (hrδ.trans_le (min_le_left _ _))).2)
        fun x _ r hr hrδ ↦ ?_)
    have hhi : ν (ball x r) ≤ ENNReal.ofReal (M * (2 : ℝ) ^ α * r ^ α) :=
      (hball x r hr (by linarith [hrδ.trans_le (min_le_right _ _)])).trans_eq (by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow zero_le_two hr.le,
          ← ENNReal.ofReal_mul hM.le, mul_assoc])
    have hpow : (ENNReal.ofReal (M * (2 : ℝ) ^ α * r ^ α)) ^ t =
        ENNReal.ofReal (C_ν * r ^ (α * t)) := by
      dsimp [C_ν]
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hM (Real.rpow_pos_of_pos zero_lt_two _))
        (Real.rpow_pos_of_pos hr _)), Real.mul_rpow (by positivity)
        (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    exact hpow ▸ rpow_le_rpow_of_nonpos ht.le hhi
  · refine coe_le_ereal_of_forall_lt fun t ht ↦ ?_
    let bd : ℝ := (d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α
    have hbd_pos : 0 < bd := div_pos (mul_pos hd (sub_pos.mpr hsq_lt)) hα
    let t' : ℝ := max t (bd / 2)
    have ht_le : t ≤ t' := le_max_left _ _
    have ht'_pos : 0 < t' := lt_max_of_lt_right (half_pos hbd_pos)
    have ht'_lt : t' < bd := max_lt ht (half_lt_self hbd_pos)
    have hexp : (∑ j : Fin k, q.ofLp j) + α * t' / d ≤ 1 := by
      have h1 : α * t' < (d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) := by
        have h := (lt_div_iff₀ hα).mp ht'_lt; linarith
      have h2 : α * t' / d < 1 - ∑ j : Fin k, q.ofLp j := by rw [div_lt_iff₀ hd]; linarith
      linarith
    obtain ⟨c₁, hc₁, δ₂, hδ₂, hlow⟩ := hν.2
    let C_ν : ℝ := c₁ ^ t'; have hCν_pos : 0 < C_ν := Real.rpow_pos_of_pos hc₁ _
    refine (EReal.coe_le_coe_iff.mpr ht_le).trans
      (le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ ν q hν.1
        (mixedHausdorffMeasure_ne_zero_of_prod_and_nu μ ν q hCμ_pos hCν_pos
          (lt_min hδ₁ hδ₂) hexp (hB'B.trans hBE) hB'_pos
          (fun x hx r hr hrδ ↦ (hmu_bd x hx r hr (hrδ.trans_le (min_le_left _ _))).2)
          fun x hx r hr hrδ ↦ ?_))
    have hlo := hlow x (hsub (hE (hBE (hB'B hx)))) r hr (hrδ.trans_le (min_le_right _ _))
    have hpow : (ENNReal.ofReal (c₁ * r ^ α)) ^ t' = ENNReal.ofReal (C_ν * r ^ (α * t')) := by
      dsimp [C_ν]
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hr _)),
        Real.mul_rpow hc₁.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    exact hpow ▸ ENNReal.rpow_le_rpow hlo ht'_pos.le

/-- Lebesgue density lower bound for mixed Hausdorff dimension (source normalization). -/
theorem one_sub_div_le_mixedHausdorffDim [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hμ_dens : ∀ j, μ j = volume.withDensity (g j)) (hsub : vectorSupport μ ⊆ ν.support)
    {E B : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ) (hBE : B ⊆ E)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B)
    (hγ : ∀ j, ∃ γ > (0 : ℝ), ∀ x ∈ B, ENNReal.ofReal γ ≤ g j x)
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h1sub : 0 ≤ 1 - ∑ j : Fin k, q.ofLp j := sub_nonneg.mpr hq_sum
  have hle : (1 - ∑ j : Fin k, q.ofLp j) / α ≤ (d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h1sub hd1) hν.1.alpha_pos.le
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (dim_div_one_sub_le_mixedHausdorffDim μ ν hν hμ_dens hsub hE hBE hB_meas hB_pos hγ hq_sum)

/-- Single-component ($k = 1$) Lebesgue density lower bound for mixed Hausdorff dimension
($d$-scaled form). -/
theorem dim_div_one_sub_le_mixedHausdorffDim_fin1 [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg_dens : μ₁ 0 = volume.withDensity g) (hg_meas : AEMeasurable g volume)
    (hsub : (μ₁ 0).support ⊆ ν.support) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ (μ₁ 0).support) (hE_meas : MeasurableSet E) (hμ_pos : 0 < μ₁ 0 E)
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((d : ℝ) * (1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E := by
  let g' : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := hg_meas.mk g
  have hg'_meas : Measurable g' := hg_meas.measurable_mk
  have hg'_dens : μ₁ 0 = volume.withDensity g' :=
    hg_dens.trans (withDensity_congr_ae hg_meas.ae_eq_mk)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x ∈ E | ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ g' x}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ hE_meas.inter (hg'_meas measurableSet_Ici)
  have hex_pos : ∃ n : ℕ, 0 < volume (B n) := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ n : ℕ, volume (B n) = 0 := fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
    have hcov : {x ∈ E | 0 < g' x} ⊆ ⋃ n : ℕ, B n := fun x ⟨hxE, hxg⟩ ↦ by
      rcases eq_or_ne (g' x) ⊤ with htop | hne_top
      · exact mem_iUnion.mpr ⟨0, hxE, htop ▸ le_top⟩
      · have hx_pos : 0 < (g' x).toReal := ENNReal.toReal_pos hxg.ne' hne_top
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx_pos
        refine mem_iUnion.mpr ⟨n, hxE, ?_⟩
        rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal hn.le
    have hnull : volume {x ∈ E | 0 < g' x} = 0 :=
      measure_mono_null hcov (measure_iUnion_null h0)
    have hae0 : ∀ᵐ x ∂volume, x ∈ E → g' x = 0 := by
      have h_eq : {x | ¬ (x ∈ E → g' x = 0)} = {x ∈ E | 0 < g' x} := by
        ext x; simp [not_imp, pos_iff_ne_zero]
      rwa [ae_iff, h_eq]
    have h_zero : μ₁ 0 E = 0 := by
      rw [hg'_dens, withDensity_apply g' hE_meas]
      calc ∫⁻ x in E, g' x ∂volume
          = ∫⁻ _ in E, (0 : ℝ≥0∞) ∂volume :=
            lintegral_congr_ae ((ae_restrict_iff' hE_meas).mpr hae0)
        _ = 0 := lintegral_zero
    exact hμ_pos.ne' h_zero
  obtain ⟨n, hn_pos⟩ := hex_pos
  have hsup_eq : vectorSupport μ₁ = (μ₁ 0).support := by
    rw [vectorSupport_eq_iUnion]
    exact subset_antisymm (iUnion_subset fun j ↦ (Subsingleton.elim j 0) ▸ Subset.rfl)
      (subset_iUnion (fun j ↦ (μ₁ j).support) 0)
  have hμ_dens' : ∀ j : Fin 1, μ₁ j = volume.withDensity ((fun _ ↦ g') j) := fun j ↦
    (Subsingleton.elim j 0) ▸ hg'_dens
  have hγ : ∀ j : Fin 1, ∃ γ > (0 : ℝ), ∀ x ∈ B n, ENNReal.ofReal γ ≤ g' x := fun _ ↦
    ⟨1 / (n + 1 : ℝ), by positivity, fun _ hx ↦ hx.2⟩
  have hq_sum : (∑ j : Fin 1, q.ofLp j) ≤ 1 := by simpa [Fin.sum_univ_one] using hq_le
  simpa [Fin.sum_univ_one] using dim_div_one_sub_le_mixedHausdorffDim μ₁ ν hν hμ_dens'
    (hsup_eq ▸ hsub) (hsup_eq ▸ hE) (B := B n) (fun _ hx ↦ hx.1) (hB_meas n) hn_pos hγ hq_sum

/-- Single-component ($k = 1$) Lebesgue density lower bound for mixed Hausdorff dimension
(source normalization). -/
theorem one_sub_div_le_mixedHausdorffDim_fin1 [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg_dens : μ₁ 0 = volume.withDensity g) (hg_meas : AEMeasurable g volume)
    (hsub : (μ₁ 0).support ⊆ ν.support)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ (μ₁ 0).support)
    (hE_meas : MeasurableSet E) (hμ_pos : 0 < μ₁ 0 E)
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h1sub : 0 ≤ 1 - q.ofLp 0 := sub_nonneg.mpr hq_le
  have hle : (1 - q.ofLp 0) / α ≤ (d : ℝ) * (1 - q.ofLp 0) / α :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h1sub hd1) hν.1.alpha_pos.le
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (dim_div_one_sub_le_mixedHausdorffDim_fin1 ν μ₁ hν hg_dens hg_meas hsub hE hE_meas hμ_pos
      hq_le)

/-- Radon–Nikodym Lebesgue density lower bound for mixed Hausdorff dimension ($d$-scaled form). -/
theorem dim_div_one_sub_le_mixedHausdorffDim_of_ac [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    (hμ_ac : ∀ j, μ j ≪ volume) (hsub : vectorSupport μ ⊆ ν.support)
    {E B : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ) (hBE : B ⊆ E)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B)
    (hγ : ∀ j, ∃ γ > (0 : ℝ), ∀ x ∈ B, ENNReal.ofReal γ ≤ (μ j).rnDeriv volume x)
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E :=
  dim_div_one_sub_le_mixedHausdorffDim μ ν hν
    (fun j ↦ (Measure.withDensity_rnDeriv_eq (μ j) volume (hμ_ac j)).symm)
    hsub hE hBE hB_meas hB_pos hγ hq_sum

/-- Radon–Nikodym Lebesgue density lower bound for mixed Hausdorff dimension
(source normalization). -/
theorem one_sub_div_le_mixedHausdorffDim_of_ac [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    (hμ_ac : ∀ j, μ j ≪ volume) (hsub : vectorSupport μ ⊆ ν.support)
    {E B : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ) (hBE : B ⊆ E)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B)
    (hγ : ∀ j, ∃ γ > (0 : ℝ), ∀ x ∈ B, ENNReal.ofReal γ ≤ (μ j).rnDeriv volume x)
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E :=
  one_sub_div_le_mixedHausdorffDim μ ν hν
    (fun j ↦ (Measure.withDensity_rnDeriv_eq (μ j) volume (hμ_ac j)).symm)
    hsub hE hBE hB_meas hB_pos hγ hq_sum

/-- Single-component ($k = 1$) Radon–Nikodym Lebesgue density lower bound ($d$-scaled form). -/
theorem dim_div_one_sub_le_mixedHausdorffDim_fin1_of_ac [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α) (hμ_ac : μ₁ 0 ≪ volume)
    (hsub : (μ₁ 0).support ⊆ ν.support) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ (μ₁ 0).support) (hE_meas : MeasurableSet E) (hμ_pos : 0 < μ₁ 0 E)
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((d : ℝ) * (1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E :=
  dim_div_one_sub_le_mixedHausdorffDim_fin1 ν μ₁ hν
    (Measure.withDensity_rnDeriv_eq (μ₁ 0) volume hμ_ac).symm
    (Measure.measurable_rnDeriv (μ₁ 0) volume).aemeasurable
    hsub hE hE_meas hμ_pos hq_le

/-- Single-component ($k = 1$) Radon–Nikodym Lebesgue density lower bound
(source normalization). -/
theorem one_sub_div_le_mixedHausdorffDim_fin1_of_ac [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α) (hμ_ac : μ₁ 0 ≪ volume)
    (hsub : (μ₁ 0).support ⊆ ν.support) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ (μ₁ 0).support) (hE_meas : MeasurableSet E) (hμ_pos : 0 < μ₁ 0 E)
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E :=
  one_sub_div_le_mixedHausdorffDim_fin1 ν μ₁ hν
    (Measure.withDensity_rnDeriv_eq (μ₁ 0) volume hμ_ac).symm
    (Measure.measurable_rnDeriv (μ₁ 0) volume).aemeasurable
    hsub hE hE_meas hμ_pos hq_le

/-- Radon–Nikodym Lebesgue density lower bound for mixed Hausdorff dimension ($d$-scaled form)
from positive Lebesgue measure of `{x ∈ E | ∀ j, 0 < (μ j).rnDeriv volume x}`. -/
theorem dim_div_one_sub_le_mixedHausdorffDim_of_pos_rnDeriv [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    (hμ_ac : ∀ j, μ j ≪ volume) (hsub : vectorSupport μ ⊆ ν.support)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ)
    (hE_meas : MeasurableSet E)
    (hpos : 0 < volume {x ∈ E | ∀ j, 0 < (μ j).rnDeriv volume x})
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E := by
  classical
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x ∈ E | ∀ j : Fin k, ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ (μ j).rnDeriv volume x}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
    have hB_eq : B n = E ∩ ⋂ j : Fin k,
        (fun x ↦ (μ j).rnDeriv volume x) ⁻¹' Ici (ENNReal.ofReal (1 / (n + 1 : ℝ))) := by
      ext x; simp [B]
    rw [hB_eq]
    exact hE_meas.inter (MeasurableSet.iInter fun j ↦
      (Measure.measurable_rnDeriv (μ j) volume) measurableSet_Ici)
  have hex_pos : ∃ n : ℕ, 0 < volume (B n) := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ n : ℕ, volume (B n) = 0 := fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
    have hcov : {x ∈ E | ∀ j, 0 < (μ j).rnDeriv volume x} ⊆ ⋃ n : ℕ, B n := fun x ⟨hxE, hxp⟩ ↦ by
      have hex_j : ∀ j : Fin k, ∃ n : ℕ,
          ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ (μ j).rnDeriv volume x := fun j ↦ by
        rcases eq_or_ne ((μ j).rnDeriv volume x) ⊤ with htop | hne_top
        · exact ⟨0, htop ▸ le_top⟩
        · have htr_pos : 0 < ((μ j).rnDeriv volume x).toReal :=
            ENNReal.toReal_pos (hxp j).ne' hne_top
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt htr_pos
          refine ⟨n, ?_⟩
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal hn.le
      choose n hn using hex_j
      let m : ℕ := Finset.univ.sup n
      refine mem_iUnion.mpr ⟨m, hxE, fun j ↦ ?_⟩
      have hle_m : (n j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ j)
      have hdiv_le : (1 / (m + 1 : ℝ)) ≤ 1 / (n j + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (ENNReal.ofReal_le_ofReal hdiv_le).trans (hn j)
    exact hpos.ne' (measure_mono_null hcov (measure_iUnion_null h0))
  obtain ⟨n, hn_pos⟩ := hex_pos
  exact dim_div_one_sub_le_mixedHausdorffDim_of_ac μ ν hν hμ_ac hsub hE
    (B := B n) (fun _ hx ↦ hx.1) (hB_meas n) hn_pos
    (fun _ ↦ ⟨1 / (n + 1 : ℝ), by positivity, fun _ hx ↦ hx.2 _⟩) hq_sum

/-- Radon–Nikodym Lebesgue density lower bound for mixed Hausdorff dimension (source normalization)
from positive Lebesgue measure of `{x ∈ E | ∀ j, 0 < (μ j).rnDeriv volume x}`. -/
theorem one_sub_div_le_mixedHausdorffDim_of_pos_rnDeriv [NeZero d]
    [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hν : IsAhlforsMeasure ν α)
    (hμ_ac : ∀ j, μ j ≪ volume) (hsub : vectorSupport μ ⊆ ν.support)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ vectorSupport μ)
    (hE_meas : MeasurableSet E)
    (hpos : 0 < volume {x ∈ E | ∀ j, 0 < (μ j).rnDeriv volume x})
    {q : EuclideanSpace ℝ (Fin k)} (hq_sum : (∑ j : Fin k, q.ofLp j) ≤ 1) :
    (((1 - ∑ j : Fin k, q.ofLp j) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h1sub : 0 ≤ 1 - ∑ j : Fin k, q.ofLp j := sub_nonneg.mpr hq_sum
  have hle : (1 - ∑ j : Fin k, q.ofLp j) / α ≤ (d : ℝ) * (1 - ∑ j : Fin k, q.ofLp j) / α :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h1sub hd1) hν.1.alpha_pos.le
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (dim_div_one_sub_le_mixedHausdorffDim_of_pos_rnDeriv μ ν hν hμ_ac hsub hE hE_meas hpos hq_sum)

/-- Single-component ($k = 1$) Radon–Nikodym Lebesgue density lower bound ($d$-scaled form) from
positive Lebesgue measure of `{x ∈ E | 0 < (μ₁ 0).rnDeriv volume x}`. -/
theorem dim_div_one_sub_le_mixedHausdorffDim_fin1_of_pos_rnDeriv [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α) (hμ_ac : μ₁ 0 ≪ volume)
    (hsub : (μ₁ 0).support ⊆ ν.support) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ (μ₁ 0).support) (hE_meas : MeasurableSet E)
    (hpos : 0 < volume {x ∈ E | 0 < (μ₁ 0).rnDeriv volume x})
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((d : ℝ) * (1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E := by
  have hsup_eq : vectorSupport μ₁ = (μ₁ 0).support := by
    rw [vectorSupport_eq_iUnion]
    exact subset_antisymm (iUnion_subset fun j ↦ (Subsingleton.elim j 0) ▸ Subset.rfl)
      (subset_iUnion (fun j ↦ (μ₁ j).support) 0)
  have hpos' : 0 < volume {x ∈ E | ∀ j : Fin 1, 0 < (μ₁ j).rnDeriv volume x} := by
    simpa [Fin.forall_fin_one] using hpos
  have hq_sum : (∑ j : Fin 1, q.ofLp j) ≤ 1 := by simpa [Fin.sum_univ_one] using hq_le
  simpa [Fin.sum_univ_one] using dim_div_one_sub_le_mixedHausdorffDim_of_pos_rnDeriv μ₁ ν hν
    (fun j ↦ (Subsingleton.elim j 0) ▸ hμ_ac) (hsup_eq ▸ hsub) (hsup_eq ▸ hE) hE_meas hpos' hq_sum

/-- Single-component ($k = 1$) Radon–Nikodym Lebesgue density lower bound (source normalization)
from positive Lebesgue measure of `{x ∈ E | 0 < (μ₁ 0).rnDeriv volume x}`. -/
theorem one_sub_div_le_mixedHausdorffDim_fin1_of_pos_rnDeriv [NeZero d]
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    {α : ℝ} (hν : IsAhlforsMeasure ν α) (hμ_ac : μ₁ 0 ≪ volume)
    (hsub : (μ₁ 0).support ⊆ ν.support) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ (μ₁ 0).support) (hE_meas : MeasurableSet E)
    (hpos : 0 < volume {x ∈ E | 0 < (μ₁ 0).rnDeriv volume x})
    {q : EuclideanSpace ℝ (Fin 1)} (hq_le : q.ofLp 0 ≤ 1) :
    (((1 - q.ofLp 0) / α : ℝ) : EReal) ≤ mixedHausdorffDim μ₁ ν q E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h1sub : 0 ≤ 1 - q.ofLp 0 := sub_nonneg.mpr hq_le
  have hle : (1 - q.ofLp 0) / α ≤ (d : ℝ) * (1 - q.ofLp 0) / α :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h1sub hd1) hν.1.alpha_pos.le
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (dim_div_one_sub_le_mixedHausdorffDim_fin1_of_pos_rnDeriv ν μ₁ hν hμ_ac hsub hE hE_meas
      hpos hq_le)

/-! ### $L^p$ Density Upper Bounds (Proposition 3.4) -/

private lemma lintegral_rpow_le_ball_mul_lintegral {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict B))
    {r : ℝ} (hr : 1 < r) :
    (∫⁻ y in B, f y ∂volume) ^ r ≤ (volume B) ^ (r - 1) * ∫⁻ y in B, (f y) ^ r ∂volume := by
  have hpq := Real.HolderConjugate.conjExponent hr; have hr_pos : 0 < r := zero_lt_one.trans hr
  have h1 : (∫⁻ y in B, f y * (1 : ℝ≥0∞) ∂volume) ≤ (∫⁻ y in B, (f y) ^ r ∂volume) ^ (1 / r) *
      (∫⁻ _ in B, (1 : ℝ≥0∞) ^ r.conjExponent ∂volume) ^ (1 / r.conjExponent) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq hf aemeasurable_const
  simp only [mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at h1
  have h2 := (ENNReal.rpow_le_rpow h1 hr_pos.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
    one_mul] at h2
  have hexp : 1 / r.conjExponent * r = r - 1 := by
    have h := hpq.inv_add_inv_eq_one; field_simp [hr_pos.ne'] at h ⊢; linarith
  rwa [hexp, mul_comm] at h2

private lemma rpow_le_self_add_rpow {x s p : ℝ} (hx : 0 ≤ x) (hs1 : 1 ≤ s) (hsp : s ≤ p) :
    x ^ s ≤ x + x ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [(zero_lt_one.trans_le hs1).ne', Real.zero_rpow (zero_lt_one.trans_le (hs1.trans hsp)).ne']
  · rcases le_total x 1 with hx1 | hx1
    · exact ((Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hs1).trans_eq (Real.rpow_one x)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 hsp).trans (le_add_of_nonneg_left hx)

private lemma ball_vol_rpow_mul_nu_rpow_le {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α C_ν t ω : ℝ} (hω : 0 < ω) (hCν : 0 < C_ν)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hvol : volume (ball x r) = ENNReal.ofReal (ω * r ^ d))
    (hν : (ν (ball x r)) ^ t ≤ ENNReal.ofReal (C_ν * r ^ (α * t)))
    {e : ℝ} (hexp : 0 ≤ (d : ℝ) * e + α * t) :
    (volume (ball x r)) ^ e * (ν (ball x r)) ^ t ≤ ENNReal.ofReal (C_ν * ω ^ e) := by
  refine (mul_le_mul' le_rfl hν).trans ?_
  rw [hvol, ENNReal.ofReal_rpow_of_pos (mul_pos hω (pow_pos hr d)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hω.le (pow_nonneg hr.le d), ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
  calc ω ^ e * r ^ ((d : ℝ) * e) * (C_ν * r ^ (α * t))
      = (C_ν * ω ^ e) * r ^ ((d : ℝ) * e + α * t) := by rw [Real.rpow_add hr]; ring
    _ ≤ (C_ν * ω ^ e) * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hr.le hr1 hexp)
          (mul_nonneg hCν.le (Real.rpow_nonneg hω.le _))
    _ = C_ν * ω ^ e := mul_one _

private lemma integrable_rpow_of_memLp {d : ℕ} {p : ℝ} (hp : 0 < p)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal p) volume) : Integrable (fun x ↦ (g x) ^ p) volume := by
  simpa [Real.norm_of_nonneg (hg_nn _), ENNReal.toReal_ofReal hp.le] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Pre-packing dimension upper bound for $L^p$ Lebesgue densities ($d$-scaled form). -/
theorem mixedPackingPreDim_le_dim_mul_max_of_integrable_rpow [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ j x, 0 ≤ g j x)
    (hμ_dens : ∀ j, μ j = volume.withDensity (fun x ↦ ENNReal.ofReal (g j x)))
    (hg_int : ∀ j, Integrable (fun x ↦ (g j x) ^ p) volume)
    (hsub : vectorSupport μ ⊆ ν.support) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingPreDim μ ν q (jointSupport μ ν) ≤ (((d : ℝ) * max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) := by
  refine le_of_not_gt fun hlt ↦ ?_; obtain ⟨t, hbt, htd⟩ := exists_real_btwn_ereal hlt
  have ht : (d : ℝ) * max ((k : ℝ) - ∑ j, q.ofLp j) (-(∑ j, q.ofLp j) * (p - 1) / p) / α < t :=
    EReal.coe_lt_coe_iff.mp hbt
  refine htd.not_ge (mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν q hν.1 ?_)
  let s_q := ∑ j : Fin k, q.ofLp j; have hp_pos : 0 < p := zero_lt_one.trans hp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos k)
  have hsq_ge1 : 1 ≤ s_q := hk1.trans (by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hq j)
  have hα := hν.1.alpha_pos; have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 := (div_lt_iff₀ hα).mp ht
  have ht1 : (d : ℝ) * (1 - s_q) < α * t := by
    linarith [mul_le_mul_of_nonneg_left ((sub_le_sub_right hk1 s_q).trans
      (le_max_left ((k : ℝ) - s_q) (-s_q * (p - 1) / p))) hd.le]
  have ht2 : (d : ℝ) * (-(s_q * (p - 1) / p)) < α * t := by
    have h2 : -(s_q * (p - 1) / p) ≤ max ((k : ℝ) - s_q) (-s_q * (p - 1) / p) :=
      (by ring : -(s_q * (p - 1) / p) = -s_q * (p - 1) / p) ▸ le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left h2 hd.le]
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin k, g j x
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ Finset.sum_nonneg fun j _ ↦ hg_nn j x
  have hg_meas : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal (g j x)) volume := fun j ↦
    (((hg_int j).aemeasurable.pow_const (1 / p)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Real.rpow_mul (hg_nn j x), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one])).ennreal_ofReal
  have hG_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (G x)) volume :=
    (by ext x; simp [G, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hg_nn j x)] :
      (fun x ↦ ∑ j : Fin k, ENNReal.ofReal (g j x)) = fun x ↦ ENNReal.ofReal (G x)) ▸
      Finset.aemeasurable_fun_sum _ fun j _ ↦ hg_meas j
  let I_tot := ∫⁻ x, ENNReal.ofReal (G x) ∂volume
  have hI_lt : I_tot < ⊤ := by
    have hsum_eq : I_tot = ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (g j x) ∂volume := by
      dsimp [I_tot]; simp_rw [G, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hg_nn j _)]
      exact lintegral_finsetSum' _ fun j _ ↦ hg_meas j
    have h1j : ∀ j : Fin k, (∫⁻ x, ENNReal.ofReal (g j x) ∂volume) = 1 := fun j ↦ by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ_dens j]
      exact measure_univ
    rw [hsum_eq]; simp [h1j]
  let J_tot := ∫⁻ x, ENNReal.ofReal ((G x) ^ p) ∂volume
  have hJ_lt : J_tot < ⊤ := by
    have hbd : ∀ x, ENNReal.ofReal ((G x) ^ p) ≤
        ENNReal.ofReal ((k : ℝ) ^ p) * ∑ j : Fin k, ENNReal.ofReal ((g j x) ^ p) := fun x ↦ by
      have hG_le : G x ≤ (k : ℝ) * (∑ j : Fin k, (g j x) ^ p) ^ (1 / p) :=
        calc ∑ j : Fin k, g j x ≤ ∑ _ : Fin k, (∑ i : Fin k, (g i x) ^ p) ^ (1 / p) :=
              Finset.sum_le_sum fun j _ ↦ by
                have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hg_nn j x) p)
                  (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hg_nn i x) p)
                    (Finset.mem_univ j)) (by positivity : 0 ≤ 1 / p)
                rwa [← Real.rpow_mul (hg_nn j x), mul_one_div_cancel hp_pos.ne',
                  Real.rpow_one] at h1
          _ = (k : ℝ) * (∑ i : Fin k, (g i x) ^ p) ^ (1 / p) := by simp
      have hGp := Real.rpow_le_rpow (hG_nn x) hG_le hp_pos.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (hg_nn i x) p) _), ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (hg_nn i x) p), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hGp
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg (hg_nn j x) p),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hGp
    refine (lintegral_mono hbd).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun j _ ↦ (hg_int j).aemeasurable.ennreal_ofReal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun j _ ↦ by
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn j _) p)] using
        (hg_int j).lintegral_lt_top)
  obtain ⟨c₁, c₂, δ₀, hc₁, hc₂, hδ₀, hν_bd⟩ := ahlfors_ball_rpow_bounds hν
  let ω := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1); have hω := unitBallVol_pos d
  obtain ⟨r₀, hr₀, hvol_bd⟩ := ball_vol_le_one_bound (d := d)
  let δ := min δ₀ r₀; have hδ := lt_min hδ₀ hr₀; let C_ν := max (c₁ ^ t) (c₂ ^ t)
  have hCν_pos : 0 < C_ν := lt_max_of_lt_left (Real.rpow_pos_of_pos hc₁ _)
  let C_tot := ENNReal.ofReal (C_ν * max (ω ^ (s_q * (p - 1) / p)) (ω ^ (s_q - 1)))
  let B_bound := C_tot * (if p ≤ s_q then J_tot ^ (s_q / p - 1) * J_tot else I_tot + J_tot)
  rw [mixedPackingPre_def]
  refine (iInf₂_le δ hδ).trans_lt (lt_of_le_of_lt (b := B_bound)
    (iSup₂_le fun S x ↦ iSup₂_le fun r hpck ↦ ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
  · have hB_wt : ∀ i : ↥S, mixedBallWeight μ ν q t (x i.1) (r i.1) ≤ C_tot *
        (if p ≤ s_q then J_tot ^ (s_q / p - 1) *
            ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal ((G y) ^ p) ∂volume
          else (∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal (G y) ∂volume) +
            ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal ((G y) ^ p) ∂volume) := fun i ↦ by
      obtain ⟨hx_mem, hr_pos, hrδ⟩ := hpck.1 i.1 i.2
      obtain ⟨hr1, hvol_eq, _⟩ :=
        hvol_bd (x i.1) hr_pos (by linarith [hrδ.trans_le (min_le_right _ _)])
      have hν_le := (hν_bd (x i.1) (union_subset hsub Subset.rfl hx_mem) (r i.1) hr_pos
        (by linarith [hrδ.trans_le (min_le_left _ _)]) t).2
      let I_i := ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal (G y) ∂volume
      have hI_le : I_i ≤ I_tot := setLIntegral_le_lintegral _ _
      have hprod_le : (∏ j : Fin k, (μ j (ball (x i.1) (r i.1))) ^ (q.ofLp j)) ≤ I_i ^ s_q := by
        rw [← finset_prod_rpow_sum_of_nonneg (hI_le.trans_lt hI_lt).ne
          (fun j ↦ zero_le_one.trans (hq j))]
        refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (zero_le_one.trans (hq j))
        rw [hμ_dens j, withDensity_apply _ measurableSet_ball]
        exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (fun m _ ↦ hg_nn m y) (Finset.mem_univ j))
      rw [mixedBallWeight_def]; by_cases hps : p ≤ s_q
      · simp only [hps, ↓reduceIte]
        let J_i := ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal ((G y) ^ p) ∂volume
        have hJ_le : J_i ≤ J_tot := setLIntegral_le_lintegral _ _
        have hI_rpow : I_i ^ p ≤ (volume (ball (x i.1) (r i.1))) ^ (p - 1) * J_i :=
          (lintegral_rpow_le_ball_mul_lintegral (ball (x i.1) (r i.1)) hG_meas.restrict
            hp).trans_eq (congrArg _ (lintegral_congr fun y ↦ ENNReal.ofReal_rpow_of_nonneg
            (hG_nn y) hp_pos.le))
        have hI_sq : I_i ^ s_q ≤ (volume (ball (x i.1) (r i.1))) ^ (s_q * (p - 1) / p) *
            (J_tot ^ (s_q / p - 1) * J_i) := by
          have h1 := (ENNReal.rpow_le_rpow hI_rpow (by positivity : 0 ≤ s_q / p)).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne',
            show (p - 1) * (s_q / p) = s_q * (p - 1) / p by ring] at h1
          refine h1.trans (mul_le_mul' le_rfl ?_)
          rcases eq_or_ne J_i 0 with hJ0 | hJne0
          · simp [hJ0, ENNReal.zero_rpow_of_pos (div_pos (hp_pos.trans_le hps) hp_pos)]
          · calc J_i ^ (s_q / p) = J_i ^ ((s_q / p - 1) + 1) := by ring_nf
              _ = J_i ^ (s_q / p - 1) * J_i := by
                  rw [ENNReal.rpow_add _ _ hJne0 (hJ_le.trans_lt hJ_lt).ne, ENNReal.rpow_one]
              _ ≤ J_tot ^ (s_q / p - 1) * J_i := mul_le_mul' (ENNReal.rpow_le_rpow hJ_le
                  (sub_nonneg.mpr ((one_le_div hp_pos).mpr hps))) le_rfl
        have hvr_le : (volume (ball (x i.1) (r i.1))) ^ (s_q * (p - 1) / p) *
            (ν (ball (x i.1) (r i.1))) ^ t ≤ C_tot := (ball_vol_rpow_mul_nu_rpow_le hω hCν_pos
          hr_pos hr1 hvol_eq hν_le (by nlinarith : 0 ≤ (d : ℝ) * (s_q * (p - 1) / p) + α * t)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_max_left (ω ^ (s_q * (p - 1) / p)) (ω ^ (s_q - 1))) hCν_pos.le))
        calc (∏ j : Fin k, (μ j (ball (x i.1) (r i.1))) ^ (q.ofLp j)) *
                (ν (ball (x i.1) (r i.1))) ^ t
            ≤ ((volume (ball (x i.1) (r i.1))) ^ (s_q * (p - 1) / p) *
                (J_tot ^ (s_q / p - 1) * J_i)) * (ν (ball (x i.1) (r i.1))) ^ t :=
                mul_le_mul' (hprod_le.trans hI_sq) le_rfl
          _ = ((volume (ball (x i.1) (r i.1))) ^ (s_q * (p - 1) / p) *
                (ν (ball (x i.1) (r i.1))) ^ t) * (J_tot ^ (s_q / p - 1) * J_i) := by ring
          _ ≤ C_tot * (J_tot ^ (s_q / p - 1) * J_i) := mul_le_mul' hvr_le le_rfl
      · simp only [hps, ↓reduceIte]; push Not at hps
        have hI_sq : I_i ^ s_q ≤ (volume (ball (x i.1) (r i.1))) ^ (s_q - 1) *
            (I_i + ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal ((G y) ^ p) ∂volume) := by
          rcases eq_or_lt_of_le hsq_ge1 with h1 | hgt1
          · rw [← h1, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]; exact le_self_add
          · refine (lintegral_rpow_le_ball_mul_lintegral (ball (x i.1) (r i.1))
              hG_meas.restrict hgt1).trans (mul_le_mul' le_rfl ?_)
            rw [← lintegral_add_left' hG_meas.restrict]; refine lintegral_mono fun y ↦ ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (hG_nn y) (zero_le_one.trans hsq_ge1),
              ← ENNReal.ofReal_add (hG_nn y) (Real.rpow_nonneg (hG_nn y) p)]
            exact ENNReal.ofReal_le_ofReal (rpow_le_self_add_rpow (hG_nn y) hsq_ge1 hps.le)
        have hvr_le : (volume (ball (x i.1) (r i.1))) ^ (s_q - 1) * (ν (ball (x i.1) (r i.1))) ^ t ≤
            C_tot := (ball_vol_rpow_mul_nu_rpow_le hω hCν_pos hr_pos hr1 hvol_eq hν_le
          (by linarith : 0 ≤ (d : ℝ) * (s_q - 1) + α * t)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_max_right (ω ^ (s_q * (p - 1) / p)) (ω ^ (s_q - 1))) hCν_pos.le))
        calc (∏ j : Fin k, (μ j (ball (x i.1) (r i.1))) ^ (q.ofLp j)) *
                (ν (ball (x i.1) (r i.1))) ^ t
            ≤ ((volume (ball (x i.1) (r i.1))) ^ (s_q - 1) * _) * (ν (ball (x i.1) (r i.1))) ^ t :=
                mul_le_mul' (hprod_le.trans hI_sq) le_rfl
          _ = ((volume (ball (x i.1) (r i.1))) ^ (s_q - 1) *
                (ν (ball (x i.1) (r i.1))) ^ t) * _ := by ring
          _ ≤ C_tot * _ := mul_le_mul' hvr_le le_rfl
    have hdisj_sub : Pairwise (Disjoint on fun i : ↥S ↦ ball (x i.1) (r i.1)) :=
      fun i j hij ↦ hpck.2 i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
    have hsum_I : (∑' i : ↥S, ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal (G y) ∂volume) ≤
        I_tot := (lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj_sub _).symm.trans_le
      (setLIntegral_le_lintegral _ _)
    have hsum_J : (∑' i : ↥S, ∫⁻ y in ball (x i.1) (r i.1), ENNReal.ofReal ((G y) ^ p) ∂volume) ≤
        J_tot := (lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj_sub _).symm.trans_le
      (setLIntegral_le_lintegral _ _)
    refine (tsum_le_tsum hB_wt).trans ((ENNReal.tsum_mul_left).symm ▸ mul_le_mul' le_rfl ?_)
    split_ifs
    · exact (ENNReal.tsum_mul_left).symm ▸ mul_le_mul' le_rfl hsum_J
    · rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      exact add_le_add hsum_I hsum_J
  · split_ifs
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr
        ((one_le_div hp_pos).mpr (by assumption))) hJ_lt.ne) hJ_lt
    · exact ENNReal.add_lt_top.mpr ⟨hI_lt, hJ_lt⟩

/-- Packing dimension upper bound for $L^p$ Lebesgue densities ($d$-scaled form). -/
theorem mixedPackingDim_le_dim_mul_max_of_integrable_rpow [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ j x, 0 ≤ g j x)
    (hμ_dens : ∀ j, μ j = volume.withDensity (fun x ↦ ENNReal.ofReal (g j x)))
    (hg_int : ∀ j, Integrable (fun x ↦ (g j x) ^ p) volume)
    (hsub : vectorSupport μ ⊆ ν.support) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ (((d : ℝ) * max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) :=
  (mixedPackingDim_le_mixedPackingPreDim μ ν q _).trans
    (mixedPackingPreDim_le_dim_mul_max_of_integrable_rpow μ ν hp hν hg_nn hμ_dens hg_int hsub hq)

/-- Dimension-free packing dimension upper bound for $L^p$ Lebesgue densities ($1 \le d$). -/
theorem mixedPackingDim_le_max_of_integrable_rpow [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ j x, 0 ≤ g j x)
    (hμ_dens : ∀ j, μ j = volume.withDensity (fun x ↦ ENNReal.ofReal (g j x)))
    (hg_int : ∀ j, Integrable (fun x ↦ (g j x) ^ p) volume)
    (hsub : vectorSupport μ ⊆ ν.support) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ ((max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) := by
  have hk_le : (k : ℝ) ≤ ∑ j : Fin k, q.ofLp j := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hq j
  have hsq_pos : 0 ≤ ∑ j : Fin k, q.ofLp j := Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hq j)
  have hmax_nonpos : max ((k : ℝ) - ∑ j, q.ofLp j) (-(∑ j, q.ofLp j) * (p - 1) / p) ≤ 0 := max_le
    (sub_nonpos.mpr hk_le) (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hsq_pos) (sub_nonneg.mpr hp.le)) (zero_lt_one.trans hp).le)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  exact (mixedPackingDim_le_dim_mul_max_of_integrable_rpow μ ν hp hν hg_nn hμ_dens hg_int hsub
    hq).trans (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (by nlinarith)
      hν.1.alpha_pos.le))

/-- `MemLp` packing dimension upper bound for $L^p$ Lebesgue densities ($d$-scaled form). -/
theorem mixedPackingDim_le_dim_mul_max_of_memLp [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ j x, 0 ≤ g j x)
    (hμ_dens : ∀ j, μ j = volume.withDensity (fun x ↦ ENNReal.ofReal (g j x)))
    (hg_memLp : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume) (hsub : vectorSupport μ ⊆ ν.support)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ (((d : ℝ) * max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) :=
  mixedPackingDim_le_dim_mul_max_of_integrable_rpow μ ν hp hν hg_nn hμ_dens
    (fun j ↦ integrable_rpow_of_memLp (zero_lt_one.trans hp) (hg_nn j) (hg_memLp j)) hsub hq

/-- Dimension-free `MemLp` packing dimension upper bound for $L^p$ densities ($1 \le d$). -/
theorem mixedPackingDim_le_max_of_memLp [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    {g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ j x, 0 ≤ g j x)
    (hμ_dens : ∀ j, μ j = volume.withDensity (fun x ↦ ENNReal.ofReal (g j x)))
    (hg_memLp : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume) (hsub : vectorSupport μ ⊆ ν.support)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ ((max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) :=
  mixedPackingDim_le_max_of_integrable_rpow μ ν hp hν hg_nn hμ_dens
    (fun j ↦ integrable_rpow_of_memLp (zero_lt_one.trans hp) (hg_nn j) (hg_memLp j)) hsub hq

/-- Radon–Nikodym `MemLp` packing dimension upper bound ($d$-scaled form). -/
theorem mixedPackingDim_le_dim_mul_max_of_memLp_rnDeriv [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ_ac : ∀ j, μ j ≪ volume)
    (hg_memLp : ∀ j, MemLp (fun x ↦ ((μ j).rnDeriv volume x).toReal) (ENNReal.ofReal p) volume)
    (hsub : vectorSupport μ ⊆ ν.support)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ (((d : ℝ) * max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) :=
  mixedPackingDim_le_dim_mul_max_of_memLp μ ν hp hν (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun j ↦ (Measure.withDensity_rnDeriv_eq (μ j) volume (hμ_ac j)).symm.trans
      (withDensity_congr_ae ((Measure.rnDeriv_lt_top (μ j) volume).mono fun _ hx ↦
        (ENNReal.ofReal_toReal_eq_iff.mpr hx.ne).symm)))
    hg_memLp hsub hq

/-- Dimension-free Radon–Nikodym `MemLp` packing dimension upper bound ($1 \le d$). -/
theorem mixedPackingDim_le_max_of_memLp_rnDeriv [NeZero d] [NeZero k]
    {α p : ℝ} (hp : 1 < p) (hν : IsAhlforsMeasure ν α) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ_ac : ∀ j, μ j ≪ volume)
    (hg_memLp : ∀ j, MemLp (fun x ↦ ((μ j).rnDeriv volume x).toReal) (ENNReal.ofReal p) volume)
    (hsub : vectorSupport μ ⊆ ν.support)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ ((max ((k : ℝ) - ∑ j : Fin k, q.ofLp j)
      (-(∑ j : Fin k, q.ofLp j) * (p - 1) / p) / α : ℝ) : EReal) :=
  mixedPackingDim_le_max_of_memLp μ ν hp hν (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun j ↦ (Measure.withDensity_rnDeriv_eq (μ j) volume (hμ_ac j)).symm.trans
      (withDensity_congr_ae ((Measure.rnDeriv_lt_top (μ j) volume).mono fun _ hx ↦
        (ENNReal.ofReal_toReal_eq_iff.mpr hx.ne).symm)))
    hg_memLp hsub hq

end DensityBounds
end Papers.arxiv_2103_05466
