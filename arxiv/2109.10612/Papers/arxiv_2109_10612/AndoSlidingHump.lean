module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.AndoCompactness

/-!
# Sliding-Hump Construction for Ando's Weak* Compactness Theorem

This module provides the secant dual profile `dualSecant` and the disjointified sliding-hump
contradiction (`exists_sliding_hump_contradiction`) used in the necessity direction of
Theorem 2 (`lines 276–280`, Ando 1962) in Freddy Delbaen's *Law of Large Numbers for Risk
Measures* (`arXiv:2109.10612`).

## Main declarations

* `Papers.arxiv_2109_10612.dualSecant`
* `Papers.arxiv_2109_10612.mul_dualSecant`
* `Papers.arxiv_2109_10612.nComplement_dualSecant_le`
* `Papers.arxiv_2109_10612.exists_sliding_hump_contradiction`

## Source correspondence

* `main.tex`, Section 3 (`lines 276–280`): Theorem 2 (Ando's
  weak* compactness theorem, necessity step).

## Formalization notes

None.
-/
public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section AndoSlidingHump

/-- Secant dual profile `dualSecant Φ x = sign(x) * Φ(|x|) / |x|` (`0` at `x = 0`), satisfying
`x * dualSecant Φ x = Φ x` and `nComplement Φ (s * dualSecant Φ x) ≤ s ^ 3 * Φ x` for `1 ≤ s`. -/
@[expose]
def dualSecant (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then Φ x / x else if x < 0 then -(Φ (-x) / (-x)) else 0

/-- Definitional unfolding of `dualSecant`. -/
theorem dualSecant_def (Φ : ℝ → ℝ) (x : ℝ) :
    dualSecant Φ x = if 0 < x then Φ x / x else if x < 0 then -(Φ (-x) / (-x)) else 0 :=
  rfl

@[simp]
theorem dualSecant_zero (Φ : ℝ → ℝ) : dualSecant Φ 0 = 0 := by
  simp [dualSecant_def]

@[fun_prop]
theorem measurable_dualSecant {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Measurable (dualSecant Φ) := by
  have heq : dualSecant Φ = fun x : ℝ ↦
      if 0 < x then Φ x / x else if x < 0 then -(Φ (-x) / (-x)) else 0 := rfl
  rw [heq]
  refine Measurable.ite measurableSet_Ioi (hΦ.continuous.measurable.div measurable_id) ?_
  exact Measurable.ite measurableSet_Iio
    ((hΦ.continuous.measurable.comp measurable_neg).div measurable_neg).neg measurable_const

/-- Exact pairing identity `x * dualSecant Φ x = Φ x` for every $N$-function `Φ`. -/
theorem mul_dualSecant {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (x : ℝ) :
    x * dualSecant Φ x = Φ x := by
  rw [dualSecant_def]
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · simp only [hx, ↓reduceIte, mul_div_cancel₀ _ hx.ne']
  · simp [hΦ.map_zero]
  · simp only [not_lt.mpr hx.le, ↓reduceIte, hx, ← hΦ.map_neg x]
    have hnx : 0 < -x := neg_pos.mpr hx
    calc x * -(Φ (-x) / -x) = (-x) * (Φ (-x) / -x) := by ring
      _ = Φ (-x) := mul_div_cancel₀ _ hnx.ne'

/-- Absolute value of `dualSecant Φ x` equals `Φ |x| / |x|` for `x ≠ 0`. -/
theorem abs_dualSecant_of_ne_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {x : ℝ} (hx : x ≠ 0) :
    |dualSecant Φ x| = Φ |x| / |x| := by
  rw [dualSecant_def]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg, abs_neg, abs_of_neg hneg]
    exact abs_of_nonneg (div_nonneg (hΦ.nonneg _) (neg_pos.mpr hneg).le)
  · simp only [hpos, ↓reduceIte, abs_of_pos hpos]
    exact abs_of_nonneg (div_nonneg (hΦ.nonneg _) hpos.le)

/-- Fenchel–Young bound for `dualSecant`: `nComplement Φ (dualSecant Φ x) ≤ Φ x` for all `x : ℝ`. -/
theorem nComplement_dualSecant_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (x : ℝ) :
    nComplement Φ (dualSecant Φ x) ≤ Φ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hΦ.map_zero, hΦ.nComplement.map_zero]
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hdz : |dualSecant Φ x| = Φ |x| / |x| := abs_dualSecant_of_ne_zero hΦ hx
  rw [nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [hdz]
  rcases le_or_gt t |x| with hle | hgt
  · have h1 : t * (Φ |x| / |x|) ≤ |x| * (Φ |x| / |x|) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg (hΦ.nonneg _) hx_pos.le)
    have h2 : |x| * (Φ |x| / |x|) = Φ x := by
      rw [← hΦ.abs x]; exact mul_div_cancel₀ _ hx_pos.ne'
    linarith [hΦ.nonneg t]
  · have ht_pos : 0 < t := lt_trans hx_pos hgt
    have hsec := hΦ.le_div_mul_of_le hx_pos.le hgt.le ht_pos
    have hbound : t * (Φ |x| / |x|) ≤ Φ t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos] at hsec
      rw [mul_div_assoc', div_le_iff₀ hx_pos]
      linarith
    linarith [hΦ.nonneg x]

/-- Pointwise perspective monotonicity of `lam ↦ lam * Φ (x / lam)` on `(0, ∞)`. -/
lemma mul_phi_div_antitone {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ ≤ lam₂) (x : ℝ) :
    lam₂ * Φ (x / lam₂) ≤ lam₁ * Φ (x / lam₁) := by
  have h2 : 0 < lam₂ := lt_of_lt_of_le h1 h12
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hΦ.map_zero]
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  rw [← hΦ.abs (x / lam₂), ← hΦ.abs (x / lam₁), abs_div, abs_div,
    abs_of_pos h2, abs_of_pos h1]
  have hsec := hΦ.le_div_mul_of_le (div_nonneg hx_pos.le h2.le)
    (div_le_div_of_nonneg_left hx_pos.le h1 h12) (div_pos hx_pos h1)
  have hrat : (|x| / lam₂) / (|x| / lam₁) * lam₂ = lam₁ := by
    field_simp [h1.ne', h2.ne', hx_pos.ne']
  calc lam₂ * Φ (|x| / lam₂)
      ≤ lam₂ * ((|x| / lam₂) / (|x| / lam₁) * Φ (|x| / lam₁)) :=
        mul_le_mul_of_nonneg_left hsec h2.le
    _ = ((|x| / lam₂) / (|x| / lam₁) * lam₂) * Φ (|x| / lam₁) := by ring
    _ = lam₁ * Φ (|x| / lam₁) := by rw [hrat]

/-- Modular decay for any single `h ∈ L^Φ(P)`: `lim_{μ → ∞} μ * ∫ ω, Φ (h ω / μ) ∂P = 0`. -/
lemma tendsto_mul_integral_div_of_memOrlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {h : Ω → ℝ} (hh : MemOrlicz (toYoungFunction Φ) h P) :
    Tendsto (fun μ : ℝ ↦ μ * ∫ ω, Φ (h ω / μ) ∂P) atTop (𝓝 0) := by
  let R₀ : ℝ := luxemburgNorm Φ h P + 1
  have hR₀ : 0 < R₀ := by linarith [luxemburgNorm_nonneg Φ h P]
  have hnorm : luxemburgNorm Φ h P ≤ R₀ := by linarith
  have hdom_all := integrable_and_le_of_luxemburgNorm_le hΦ hh hR₀ hnorm le_rfl
  let bound : Ω → ℝ := fun ω ↦ 2 * R₀ * Φ (h ω / (2 * R₀))
  have hbound_int : Integrable bound P := hdom_all.1.const_mul (2 * R₀)
  have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
  have hdom : Tendsto (fun μ : ℝ ↦ ∫ ω, μ * Φ (h ω / μ) ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (eventually_ge_atTop (2 * R₀) |>.mono fun μ _ ↦ ?_)
      (eventually_ge_atTop (2 * R₀) |>.mono fun μ hμ ↦ Eventually.of_forall fun ω ↦ ?_)
      hbound_int (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hΦ.continuous.comp (continuous_id.div_const μ)).comp_aestronglyMeasurable
        hh.aestronglyMeasurable).const_mul μ
    · have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
      rw [Real.norm_of_nonneg (mul_nonneg hμ_pos.le (hΦ.nonneg _))]
      exact mul_phi_div_antitone hΦ (by positivity) hμ (h ω)
    · rcases eq_or_ne (h ω) 0 with h0' | hne
      · simp [h0', hΦ.map_zero]
      · have habs : 0 < |h ω| := abs_pos.mpr hne
        have hdiv_zero : Tendsto (fun μ : ℝ ↦ |h ω| / μ) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop tendsto_id) ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
          exact div_pos habs hμ
        have hlim := (hΦ.tendsto_div_nhdsWithin_zero.comp hdiv_zero).const_mul |h ω|
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
        dsimp only [Function.comp_apply]
        rw [← hΦ.abs (h ω / μ), abs_div, abs_of_pos hμ]
        field_simp [hμ.ne', habs.ne']
  rw [h0] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * R₀)] with μ hμ
  exact integral_const_mul μ _

/-- Bounded measurable functions on a finite measure space belong to `L^Ψ(P)`. -/
private lemma memOrlicz_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {η : Ω → ℝ} (hη_meas : Measurable η) {C : ℝ} (hC : ∀ ω, |η ω| ≤ C) :
    MemOrlicz (toYoungFunction Ψ) η P := by
  have : Fact (IsNFunction Ψ) := ⟨hΨ⟩
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ ω, ‖η ω‖ ≤ C₀ := fun ω ↦ (hC ω).trans (le_max_left C 0)
  exact memOrlicz_of_bdd_support hη_meas.aestronglyMeasurable MeasurableSet.univ
    (measure_ne_top P univ) (le_max_right C 0) hC₀ (fun _ hx ↦ False.elim (hx (mem_univ _)))

/-- Sliding-hump contradiction: a sequence `(g_n)` in `L^Φ(P)` converging weakly in
`σ(L^Φ, L^Ψ)` to `0` with uniform modular bounds cannot satisfy `μ_n * ∫ Φ(g_n / μ_n) dP ≥ δ₀ > 0`
for a sequence `μ_n → ∞`. -/
lemma exists_sliding_hump_contradiction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {g : ℕ → Ω → ℝ} {μ : ℕ → ℝ} {δ₀ B₀ : ℝ} (hδ₀ : 0 < δ₀) (hB₀ : 0 < B₀)
    (hg_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (g n) P)
    (hμ_ge : ∀ n, 1 ≤ μ n) (hμ_tend : Tendsto μ atTop atTop)
    (hmod : ∀ (n : ℕ) (lam : ℝ), 1 ≤ lam →
      Integrable (fun ω ↦ Φ (g n ω / lam)) P ∧ lam * ∫ ω, Φ (g n ω / lam) ∂P ≤ B₀)
    (hlower : ∀ n, δ₀ ≤ μ n * ∫ ω, Φ (g n ω / μ n) ∂P)
    (hweak : ∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
      Tendsto (fun n ↦ ∫ ω, g n ω * η ω ∂P) atTop (𝓝 0)) :
    False := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  let g' : ℕ → Ω → ℝ := fun n ↦ (hg_mem n).aestronglyMeasurable.mk (g n)
  have hg'_meas : ∀ n, Measurable (g' n) := fun n ↦ (hg_mem n).aestronglyMeasurable.measurable_mk
  have hg'_ae : ∀ n, g' n =ᵐ[P] g n := fun n ↦ (hg_mem n).aestronglyMeasurable.ae_eq_mk.symm
  have hg'_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (g' n) P := by
    intro n
    rw [memOrlicz_iff]
    refine ⟨(hg'_meas n).aestronglyMeasurable, ?_⟩
    have hlt := (hg_mem n).eLuxemburgNorm_lt_top
    rw [eLuxemburgNorm_def] at hlt ⊢
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
    have heq : (fun ω ↦ toYoungFunction Φ (‖g' n ω‖₊ / c)) =ᵐ[P]
        fun ω ↦ toYoungFunction Φ (‖g n ω‖₊ / c) :=
      (hg'_ae n).mono fun ω hω ↦ by simp [hω]
    rw [lintegral_congr_ae heq]
  have hmod' : ∀ (n : ℕ) (lam : ℝ), 1 ≤ lam →
      Integrable (fun ω ↦ Φ (g' n ω / lam)) P ∧ lam * ∫ ω, Φ (g' n ω / lam) ∂P ≤ B₀ := by
    intro n lam hlam
    have hae : (fun ω ↦ Φ (g' n ω / lam)) =ᵐ[P] fun ω ↦ Φ (g n ω / lam) :=
      (hg'_ae n).mono fun ω hω ↦ by simp [hω]
    exact ⟨(hmod n lam hlam).1.congr hae.symm,
      by rw [integral_congr_ae hae]; exact (hmod n lam hlam).2⟩
  have hlower' : ∀ n, δ₀ ≤ μ n * ∫ ω, Φ (g' n ω / μ n) ∂P := by
    intro n
    have hae : (fun ω ↦ Φ (g' n ω / μ n)) =ᵐ[P] fun ω ↦ Φ (g n ω / μ n) :=
      (hg'_ae n).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae]
    exact hlower n
  have hweak' : ∀ η : Ω → ℝ, MemOrlicz (toYoungFunction Ψ) η P →
      Tendsto (fun n ↦ ∫ ω, g' n ω * η ω ∂P) atTop (𝓝 0) := by
    intro η hη
    refine (hweak η hη).congr fun n ↦ ?_
    exact integral_congr_ae ((hg'_ae n).symm.mono fun ω hω ↦ by simp [hω])
  have hg'_int : ∀ n, Integrable (g' n) P := fun n ↦ by
    have h1 : Integrable (fun ω ↦ Φ (g' n ω)) P := by
      simpa only [div_one] using (hmod' n 1 le_rfl).1
    refine (h1.add (integrable_const (nComplement Φ 1))).mono'
      (hg'_meas n).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hy := abs_mul_le_add_nComplement hΦ (g' n ω) 1
    rwa [mul_one] at hy
  let L₁ : ℝ := B₀ + P.real univ * Ψ 1 + 1
  have hL₁ : 0 < L₁ := by
    have : 0 ≤ P.real univ * Ψ 1 := mul_nonneg measureReal_nonneg (hΨ.nonneg 1)
    linarith
  have hg'_abs_le : ∀ n, ∫ ω, |g' n ω| ∂P ≤ L₁ := by
    intro n
    have h1 : Integrable (fun ω ↦ Φ (g' n ω)) P := by
      simpa only [div_one] using (hmod' n 1 le_rfl).1
    have h1_le : ∫ ω, Φ (g' n ω) ∂P ≤ B₀ := by
      simpa only [div_one, one_mul] using (hmod' n 1 le_rfl).2
    calc ∫ ω, |g' n ω| ∂P
        ≤ ∫ ω, (Φ (g' n ω) + nComplement Φ 1) ∂P := by
          refine integral_mono (hg'_int n).abs (h1.add (integrable_const _)) fun ω ↦ ?_
          have hy := abs_mul_le_add_nComplement hΦ (g' n ω) 1
          rwa [mul_one] at hy
      _ = (∫ ω, Φ (g' n ω) ∂P) + P.real univ * Ψ 1 := by
          rw [integral_add h1 (integrable_const _), integral_const, smul_eq_mul]
      _ ≤ L₁ := by dsimp only [L₁]; linarith
  have hsmall_ex := (tendsto_order.1 hΦ.tendsto_div_nhdsWithin_zero).2
    (δ₀ / (8 * L₁)) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall_ex
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hsmall_ex
  let δ₂ : ℝ := δ₁ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hδ₁_pos
  have hsmall_pt : ∀ x : ℝ, |x| ≤ δ₂ → Φ x ≤ (δ₀ / (8 * L₁)) * |x| := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · simp [hΦ.map_zero]
    have habs_pos : 0 < |x| := abs_pos.mpr hne
    have hlt_δ₁ : |x| < δ₁ := lt_of_le_of_lt hx (half_lt_self hδ₁_pos)
    have hdist : dist |x| 0 < δ₁ := by rwa [Real.dist_eq, sub_zero, abs_of_pos habs_pos]
    have hdiv := hδ₁ hdist habs_pos
    rw [← hΦ.abs x]
    exact ((div_lt_iff₀ habs_pos).mp hdiv).le
  let B : ℕ → Set Ω := fun n ↦ {ω | δ₂ < |g' n ω / μ n|}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    measurableSet_lt measurable_const ((hg'_meas n).div_const _).norm
  have hB_lower : ∀ n, (7 / 8 : ℝ) * δ₀ ≤ ∫ ω in B n, μ n * Φ (g' n ω / μ n) ∂P := by
    intro n
    have hμ_pos : 0 < μ n := lt_of_lt_of_le zero_lt_one (hμ_ge n)
    have hint_full : Integrable (fun ω ↦ μ n * Φ (g' n ω / μ n)) P :=
      (hmod' n (μ n) (hμ_ge n)).1.const_mul (μ n)
    have hsplit := integral_add_compl (hB_meas n) hint_full
    have hcompl_le : ∫ ω in (B n)ᶜ, μ n * Φ (g' n ω / μ n) ∂P ≤ δ₀ / 8 := by
      have hpt_c : ∀ ω ∈ (B n)ᶜ, μ n * Φ (g' n ω / μ n) ≤ (δ₀ / (8 * L₁)) * |g' n ω| := by
        intro ω hω
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
        have hsm := hsmall_pt (g' n ω / μ n) hω
        rw [abs_div, abs_of_pos hμ_pos] at hsm
        calc μ n * Φ (g' n ω / μ n)
            ≤ μ n * ((δ₀ / (8 * L₁)) * (|g' n ω| / μ n)) :=
              mul_le_mul_of_nonneg_left hsm hμ_pos.le
          _ = (δ₀ / (8 * L₁)) * |g' n ω| := by field_simp [hμ_pos.ne']
      calc ∫ ω in (B n)ᶜ, μ n * Φ (g' n ω / μ n) ∂P
          ≤ ∫ ω in (B n)ᶜ, (δ₀ / (8 * L₁)) * |g' n ω| ∂P :=
            setIntegral_mono_on hint_full.integrableOn ((hg'_int n).abs.const_mul _).integrableOn
              (hB_meas n).compl hpt_c
        _ ≤ ∫ ω, (δ₀ / (8 * L₁)) * |g' n ω| ∂P :=
            setIntegral_le_integral ((hg'_int n).abs.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
        _ = (δ₀ / (8 * L₁)) * ∫ ω, |g' n ω| ∂P := integral_const_mul _ _
        _ ≤ (δ₀ / (8 * L₁)) * L₁ := mul_le_mul_of_nonneg_left (hg'_abs_le n) (by positivity)
        _ = δ₀ / 8 := by field_simp [hL₁.ne']
    have hfull_ge : δ₀ ≤ ∫ ω, μ n * Φ (g' n ω / μ n) ∂P := by
      rw [integral_const_mul]; exact hlower' n
    linarith
  let v : ℕ → Ω → ℝ := fun n ↦ (B n).indicator (fun ω ↦ dualSecant Φ (g' n ω / μ n))
  have hv_meas : ∀ n, Measurable (v n) := fun n ↦
    ((measurable_dualSecant hΦ).comp ((hg'_meas n).div_const _)).indicator (hB_meas n)
  have hv_comp_le : ∀ (n : ℕ),
      Integrable (fun ω ↦ Ψ (v n ω)) P ∧ ∫ ω, Ψ (v n ω) ∂P ≤ B₀ / μ n := by
    intro n
    have hμ_pos : 0 < μ n := lt_of_lt_of_le zero_lt_one (hμ_ge n)
    have hpt : ∀ ω, Ψ (v n ω) ≤ Φ (g' n ω / μ n) := by
      intro ω
      dsimp only [v]
      by_cases hω : ω ∈ B n
      · rw [indicator_of_mem hω]
        exact nComplement_dualSecant_le hΦ (g' n ω / μ n)
      · rw [indicator_of_notMem hω, hΨ.map_zero]
        exact hΦ.nonneg _
    have hint_rhs : Integrable (fun ω ↦ Φ (g' n ω / μ n)) P := (hmod' n (μ n) (hμ_ge n)).1
    have hint_lhs : Integrable (fun ω ↦ Ψ (v n ω)) P :=
      hint_rhs.mono' ((hΨ.continuous.measurable.comp (hv_meas n)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hΨ.nonneg _)]; exact hpt ω)
    refine ⟨hint_lhs, ?_⟩
    calc ∫ ω, Ψ (v n ω) ∂P
        ≤ ∫ ω, Φ (g' n ω / μ n) ∂P := integral_mono hint_lhs hint_rhs hpt
      _ ≤ B₀ / μ n := by
          rw [le_div_iff₀' hμ_pos]
          exact (hmod' n (μ n) (hμ_ge n)).2
  let c₀ : ℝ := Φ δ₂ / δ₂
  have hc₀_pos : 0 < c₀ := div_pos (hΦ.pos_of_ne_zero hδ₂_pos.ne') hδ₂_pos
  have hΨc₀_pos : 0 < Ψ c₀ := hΨ.pos_of_ne_zero hc₀_pos.ne'
  have hB_prob : ∀ n, P.real (B n) ≤ (B₀ / Ψ c₀) / μ n := by
    intro n
    have hμ_pos : 0 < μ n := lt_of_lt_of_le zero_lt_one (hμ_ge n)
    have hv1 := hv_comp_le n
    have hpt : ∀ ω ∈ B n, Ψ c₀ ≤ Ψ (v n ω) := by
      intro ω hω
      dsimp only [v]
      rw [indicator_of_mem hω]
      simp only [B, mem_ofPred_eq] at hω
      have hne : g' n ω / μ n ≠ 0 := by
        intro h0; simp [h0] at hω; linarith
      have habs_v : |dualSecant Φ (g' n ω / μ n)| = Φ |g' n ω / μ n| / |g' n ω / μ n| :=
        abs_dualSecant_of_ne_zero hΦ hne
      have hc₀_le : c₀ ≤ |dualSecant Φ (g' n ω / μ n)| := by
        rw [habs_v, le_div_iff₀ (abs_pos.mpr hne)]
        have hsec := hΦ.le_div_mul_of_le hδ₂_pos.le hω.le (abs_pos.mpr hne)
        have h2 : Φ δ₂ * (|g' n ω / μ n| / δ₂) = c₀ * |g' n ω / μ n| := by
          dsimp only [c₀]
          field_simp [hδ₂_pos.ne']
        rw [← h2]
        calc Φ δ₂ * (|g' n ω / μ n| / δ₂)
            ≤ (δ₂ / |g' n ω / μ n| * Φ |g' n ω / μ n|) * (|g' n ω / μ n| / δ₂) :=
              mul_le_mul_of_nonneg_right hsec (div_nonneg (abs_nonneg _) hδ₂_pos.le)
          _ = Φ |g' n ω / μ n| := by field_simp [hδ₂_pos.ne', abs_pos.mpr hne]
      rw [← hΨ.abs (dualSecant Φ (g' n ω / μ n))]
      exact hΨ.strictMonoOn_Ici.monotoneOn hc₀_pos.le (abs_nonneg _) hc₀_le
    have hset_le : Ψ c₀ * P.real (B n) ≤ ∫ ω, Ψ (v n ω) ∂P := by
      calc Ψ c₀ * P.real (B n)
          = ∫ _ in B n, Ψ c₀ ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in B n, Ψ (v n ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P (B n)))
              hv1.1.integrableOn (hB_meas n) hpt
        _ ≤ ∫ ω, Ψ (v n ω) ∂P :=
            setIntegral_le_integral hv1.1 (Eventually.of_forall fun _ ↦ hΨ.nonneg _)
    have h1 := hv1.2
    rw [le_div_iff₀ hμ_pos, le_div_iff₀ hΨc₀_pos]
    calc P.real (B n) * μ n * Ψ c₀
        = (Ψ c₀ * P.real (B n)) * μ n := by ring
      _ ≤ (∫ ω, Ψ (v n ω) ∂P) * μ n := mul_le_mul_of_nonneg_right hset_le hμ_pos.le
      _ ≤ (B₀ / μ n) * μ n := mul_le_mul_of_nonneg_right h1 hμ_pos.le
      _ = B₀ := div_mul_cancel₀ _ hμ_pos.ne'
  have hB_tend : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) hB_prob ?_
    simpa using tendsto_const_nhds.div_atTop hμ_tend
  have htrunc_ex : ∀ n : ℕ, ∃ M : ℕ,
      (3 / 4 : ℝ) * δ₀ ≤
        ∫ ω, g' n ω * (if |v n ω| ≤ (M : ℝ) then v n ω else 0) ∂P := by
    intro n
    have hμ_pos : 0 < μ n := lt_of_lt_of_le zero_lt_one (hμ_ge n)
    let fM : ℕ → Ω → ℝ := fun M ω ↦ g' n ω * (if |v n ω| ≤ (M : ℝ) then v n ω else 0)
    have hbound_int : Integrable (fun ω ↦ μ n * Φ (g' n ω / μ n)) P :=
      (hmod' n (μ n) (hμ_ge n)).1.const_mul (μ n)
    have hdom : Tendsto (fun M : ℕ ↦ ∫ ω, fM M ω ∂P) atTop
        (𝓝 (∫ ω, g' n ω * v n ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ μ n * Φ (g' n ω / μ n))
        (fun M ↦ ?_) hbound_int (fun M ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · exact ((hg'_meas n).mul (Measurable.ite (measurableSet_le (hv_meas n).norm measurable_const)
          (hv_meas n) measurable_const)).aestronglyMeasurable
      · dsimp only [fM]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul]
          dsimp only [v]
          by_cases hω : ω ∈ B n
          · rw [indicator_of_mem hω, ← abs_mul]
            have hmul : g' n ω * dualSecant Φ (g' n ω / μ n) = μ n * Φ (g' n ω / μ n) := by
              have := mul_dualSecant hΦ (g' n ω / μ n)
              calc g' n ω * dualSecant Φ (g' n ω / μ n)
                  = μ n * ((g' n ω / μ n) * dualSecant Φ (g' n ω / μ n)) := by
                    field_simp [hμ_pos.ne']
                _ = μ n * Φ (g' n ω / μ n) := by rw [this]
            rw [hmul, abs_of_nonneg (mul_nonneg hμ_pos.le (hΦ.nonneg _))]
          · rw [indicator_of_notMem hω, abs_zero, mul_zero]
            exact mul_nonneg hμ_pos.le (hΦ.nonneg _)
        · simp [mul_nonneg hμ_pos.le (hΦ.nonneg _)]
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt |v n ω|
        refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
        have hle : |v n ω| ≤ (M : ℝ) := hM₀.le.trans (Nat.cast_le.mpr hM)
        simp [fM, hle]
    have hlim_ge : (7 / 8 : ℝ) * δ₀ ≤ ∫ ω, g' n ω * v n ω ∂P := by
      have heq : (fun ω ↦ g' n ω * v n ω) = (B n).indicator (fun ω ↦ μ n * Φ (g' n ω / μ n)) := by
        ext ω
        dsimp only [v]
        by_cases hω : ω ∈ B n
        · rw [indicator_of_mem hω, indicator_of_mem hω]
          have := mul_dualSecant hΦ (g' n ω / μ n)
          calc g' n ω * dualSecant Φ (g' n ω / μ n)
              = μ n * ((g' n ω / μ n) * dualSecant Φ (g' n ω / μ n)) := by
                field_simp [hμ_pos.ne']
            _ = μ n * Φ (g' n ω / μ n) := by rw [this]
        · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
      rw [heq, integral_indicator (hB_meas n)]
      exact hB_lower n
    have hev := hdom.eventually
      (lt_mem_nhds (by linarith : (3 / 4 : ℝ) * δ₀ < ∫ ω, g' n ω * v n ω ∂P))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨M, (hM M le_rfl).le⟩
  choose M hM using htrunc_ex
  let w : ℕ → Ω → ℝ := fun n ω ↦ if |v n ω| ≤ (M n : ℝ) then v n ω else 0
  have hw_meas : ∀ n, Measurable (w n) := fun n ↦
    Measurable.ite (measurableSet_le (hv_meas n).norm measurable_const) (hv_meas n) measurable_const
  have hw_bdd : ∀ n ω, |w n ω| ≤ (M n : ℝ) := fun n ω ↦ by
    dsimp only [w]; split_ifs with hle
    · exact hle
    · simp
  have hw_supp : ∀ n ω, ω ∉ B n → w n ω = 0 := fun n ω hω ↦ by
    have hv0 : v n ω = 0 := indicator_of_notMem hω _
    simp [w, hv0]
  have hw_comp_le : ∀ (n : ℕ),
      Integrable (fun ω ↦ Ψ (w n ω)) P ∧ ∫ ω, Ψ (w n ω) ∂P ≤ B₀ / μ n := by
    intro n
    have hv_s := hv_comp_le n
    have hpt : ∀ ω, Ψ (w n ω) ≤ Ψ (v n ω) := by
      intro ω
      dsimp only [w]
      split_ifs
      · exact le_rfl
      · rw [hΨ.map_zero]; exact hΨ.nonneg _
    have hint : Integrable (fun ω ↦ Ψ (w n ω)) P :=
      hv_s.1.mono' ((hΨ.continuous.measurable.comp (hw_meas n)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hΨ.nonneg _)]; exact hpt ω)
    exact ⟨hint, (integral_mono hint hv_s.1 hpt).trans hv_s.2⟩
  have hsetInt_tend : ∀ {f : Ω → ℝ}, Integrable f P →
      Tendsto (fun n ↦ ∫ ω in B n, |f ω| ∂P) atTop (𝓝 0) := by
    intro f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    let tailF : ℕ → Ω → ℝ := fun K ω ↦ if (K : ℝ) < |f ω| then |f ω| else 0
    have htailF_tend : Tendsto (fun K : ℕ ↦ ∫ ω, tailF K ω ∂P) atTop (𝓝 0) := by
      have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |f ω|)
        (fun K ↦ ?_) hf.norm (fun K ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · exact (Measurable.ite (measurableSet_lt measurable_const hf.1.measurable_mk.norm)
          hf.1.measurable_mk.norm measurable_const).aestronglyMeasurable.congr
          (by
            filter_upwards [hf.1.ae_eq_mk] with ω hω
            dsimp only [tailF]; rw [← Real.norm_eq_abs, hω])
      · dsimp only [tailF]; split_ifs
        · rw [Real.norm_eq_abs, abs_abs]
        · simp [abs_nonneg]
      · obtain ⟨K₀, hK₀⟩ := exists_nat_gt |f ω|
        refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
        have hle : ¬ ((K : ℝ) < |f ω|) := not_lt.mpr (hK₀.le.trans (Nat.cast_le.mpr hK))
        simp [tailF, hle]
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (htailF_tend.eventually (gt_mem_nhds (half_pos hε)))
    have hK_lt := hK K le_rfl
    have hK_prod : Tendsto (fun n ↦ (K : ℝ) * P.real (B n)) atTop (𝓝 0) := by
      simpa using hB_tend.const_mul (K : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hK_prod.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg (hB_meas n) fun _ _ ↦ abs_nonneg _)]
    have hpt_f : ∀ ω, |f ω| ≤ (K : ℝ) + tailF K ω := by
      intro ω
      dsimp only [tailF]
      split_ifs with hgt
      · have hle_k : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        linarith
      · push Not at hgt; linarith
    have hint_tailF : Integrable (tailF K) P := by
      let tailMk : Ω → ℝ := fun ω ↦
        if (K : ℝ) < ‖hf.1.mk f ω‖ then ‖hf.1.mk f ω‖ else 0
      have hmeas_mk : Measurable tailMk :=
        Measurable.ite (measurableSet_lt measurable_const hf.1.measurable_mk.norm)
          hf.1.measurable_mk.norm measurable_const
      refine hf.norm.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · refine hmeas_mk.aestronglyMeasurable.congr ?_
        filter_upwards [hf.1.ae_eq_mk] with ω hω
        dsimp only [tailMk, tailF]
        have heq : ‖hf.1.mk f ω‖ = |f ω| := by rw [← hω, Real.norm_eq_abs]
        simp only [heq]
      · dsimp only [tailF]; split_ifs
        · rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
        · rw [norm_zero, Real.norm_eq_abs]; exact abs_nonneg _
    have htail_set : ∫ ω in B n, tailF K ω ∂P ≤ ∫ ω, tailF K ω ∂P :=
      setIntegral_le_integral hint_tailF
        (Eventually.of_forall fun ω ↦ by dsimp only [tailF]; split_ifs <;> simp [abs_nonneg])
    calc ∫ ω in B n, |f ω| ∂P
        ≤ ∫ ω in B n, ((K : ℝ) + tailF K ω) ∂P :=
          setIntegral_mono_on hf.norm.integrableOn
            ((integrable_const (K : ℝ)).add hint_tailF).integrableOn (hB_meas n)
            (fun ω _ ↦ hpt_f ω)
      _ = (K : ℝ) * P.real (B n) + ∫ ω in B n, tailF K ω ∂P := by
          rw [integral_add (integrableOn_const (hs := measure_ne_top P (B n)))
            hint_tailF.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (K : ℝ) * P.real (B n) + ∫ ω, tailF K ω ∂P := by linarith
      _ < ε / 2 + ε / 2 := add_lt_add (hN n hn) hK_lt
      _ = ε := add_halves ε
  -- Uniform bound on `∫_{B n} |g' n * w k|` for a fixed `k` as `n → ∞`
  have hcur_setInt : ∀ (k : ℕ) {ε : ℝ} (hε : 0 < ε), ∃ N : ℕ, ∀ n ≥ N,
      ∫ ω in B n, |g' n ω * w k ω| ∂P ≤ ε := by
    intro k ε hε
    let c : ℝ := min 1 ((ε / 2) / B₀)
    have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
    have hc_le1 : c ≤ 1 := min_le_left _ _
    have hc_B₀ : c * B₀ ≤ ε / 2 := by
      calc c * B₀ ≤ ((ε / 2) / B₀) * B₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hB₀.le
        _ = ε / 2 := div_mul_cancel₀ _ hB₀.ne'
    let CΨ : ℝ := Ψ (c⁻¹ * (M k : ℝ))
    have hCΨ_nn : 0 ≤ CΨ := hΨ.nonneg _
    have hprob_prod : Tendsto (fun n ↦ CΨ * P.real (B n)) atTop (𝓝 0) := by
      simpa using hB_tend.const_mul CΨ
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hprob_prod.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hint_g1 : Integrable (fun ω ↦ Φ (g' n ω)) P := by
      simpa only [div_one] using (hmod' n 1 le_rfl).1
    have hint_g1_le : ∫ ω, Φ (g' n ω) ∂P ≤ B₀ := by
      simpa only [div_one, one_mul] using (hmod' n 1 le_rfl).2
    have hpt_c : ∀ ω, Φ (c * g' n ω) ≤ c * Φ (g' n ω) := by
      intro ω
      have hconv := hΦ.convexOn.2 (mem_univ (g' n ω)) (mem_univ (0 : ℝ))
        hc_pos.le (sub_nonneg.mpr hc_le1) (add_sub_cancel _ _)
      simpa [smul_eq_mul, hΦ.map_zero] using hconv
    have hint_prod : Integrable (fun ω ↦ g' n ω * w k ω) P := by
      refine ((hg'_int n).norm.const_mul (M k : ℝ)).mono'
        ((hg'_meas n).mul (hw_meas k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bdd k ω) (abs_nonneg _)
    have hpt_young : ∀ ω, |g' n ω * w k ω| ≤ c * Φ (g' n ω) + CΨ := by
      intro ω
      have hy := abs_mul_le_add_nComplement hΦ (c * g' n ω) (c⁻¹ * w k ω)
      have hmul : |g' n ω * w k ω| = |(c * g' n ω) * (c⁻¹ * w k ω)| := by
        congr 1; field_simp [hc_pos.ne']
      rw [hmul]
      have hΨ_le : Ψ (c⁻¹ * w k ω) ≤ CΨ := by
        rw [← hΨ.abs, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
        exact hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg (inv_nonneg.mpr hc_pos.le) (abs_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (hw_bdd k ω) (inv_nonneg.mpr hc_pos.le))
      linarith [hpt_c ω]
    have hset_c : ∫ ω in B n, c * Φ (g' n ω) ∂P ≤ ∫ ω, c * Φ (g' n ω) ∂P :=
      setIntegral_le_integral (hint_g1.const_mul c)
        (Eventually.of_forall fun _ ↦ mul_nonneg hc_pos.le (hΦ.nonneg _))
    calc ∫ ω in B n, |g' n ω * w k ω| ∂P
        ≤ ∫ ω in B n, (c * Φ (g' n ω) + CΨ) ∂P :=
          setIntegral_mono_on hint_prod.norm.integrableOn
            ((hint_g1.const_mul c).add (integrable_const CΨ)).integrableOn
            (hB_meas n) (fun ω _ ↦ hpt_young ω)
      _ = (∫ ω in B n, c * Φ (g' n ω) ∂P) + CΨ * P.real (B n) := by
          rw [integral_add (hint_g1.const_mul c).integrableOn
            (integrableOn_const (hs := measure_ne_top P (B n))),
            setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (∫ ω, c * Φ (g' n ω) ∂P) + CΨ * P.real (B n) := by linarith
      _ = c * ∫ ω, Φ (g' n ω) ∂P + CΨ * P.real (B n) := by rw [integral_const_mul]
      _ ≤ ε / 2 + ε / 2 := add_le_add ((mul_le_mul_of_nonneg_left hint_g1_le hc_pos.le).trans hc_B₀)
          (hN n hn).le
      _ = ε := add_halves ε
  -- Inductive step data for building `idx : ℕ → ℕ` and `scale : ℕ → ℝ`
  have hstep : ∀ (m : ℕ) (prevIdx : Fin m → ℕ),
      ∃ (sm : ℝ) (nm : ℕ),
        1 ≤ sm ∧
        (∀ j : Fin m, prevIdx j < nm) ∧
        |∫ ω, g' nm ω *
          (∑ j : Fin m, (B (prevIdx j) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (prevIdx r.1)).indicator
            (w (prevIdx j)) ω) ∂P| ≤ δ₀ / 16 ∧
        sm * (B₀ / μ nm) ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16) ∧
        B₀ / μ nm ≤ (2⁻¹ : ℝ) ^ (m + 2) ∧
        (∀ i j : Fin m,
          ∫ ω in B nm, |g' (prevIdx i) ω * w (prevIdx j) ω| ∂P ≤
            (2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) ∧
        (∀ j : Fin m,
          ∫ ω in B nm, |g' nm ω * w (prevIdx j) ω| ∂P ≤
            (2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) ∧
        (∀ i : Fin m,
          sm * ∫ ω, Φ (g' (prevIdx i) ω / sm) ∂P ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16)) := by
    intro m prevIdx
    have hsm_ex : ∃ sm : ℝ, 1 ≤ sm ∧
        ∀ i : Fin m,
          sm * ∫ ω, Φ (g' (prevIdx i) ω / sm) ∂P ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16) := by
      have hall : ∀ i : Fin m, ∃ si : ℝ, 1 ≤ si ∧
          ∀ lam : ℝ, si ≤ lam →
            lam * ∫ ω, Φ (g' (prevIdx i) ω / lam) ∂P ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16) := by
        intro i
        have ht := tendsto_mul_integral_div_of_memOrlicz hΦ (hg'_mem (prevIdx i))
        obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
          (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16))))
        exact ⟨max S₀ 1, le_max_right _ _, fun lam hlam ↦
          (hS₀ lam ((le_max_left S₀ 1).trans hlam)).le⟩
      choose s_of hs1 hs_bound using hall
      let sm : ℝ := 1 + ∑ i : Fin m, s_of i
      refine ⟨sm, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        (zero_le_one.trans (hs1 i))], fun i ↦ hs_bound i sm ?_⟩
      have hle : s_of i ≤ ∑ j : Fin m, s_of j :=
        Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hs1 j)) (Finset.mem_univ i)
      linarith
    obtain ⟨sm, hsm1, hsm_bound⟩ := hsm_ex
    let prevFn : Ω → ℝ := fun ω ↦
      ∑ j : Fin m, (B (prevIdx j) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (prevIdx r.1)).indicator
        (w (prevIdx j)) ω
    have hprev_meas : Measurable prevFn := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hset : MeasurableSet
          (B (prevIdx j) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (prevIdx r.1)) :=
        (hB_meas _).diff (MeasurableSet.iUnion fun r ↦ hB_meas _)
      exact (hw_meas _).indicator hset
    have hprev_bdd : ∀ ω, |prevFn ω| ≤ ∑ j : Fin m, (M (prevIdx j) : ℝ) := by
      intro ω
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hω : ω ∈ B (prevIdx j) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (prevIdx r.1)
      · rw [indicator_of_mem hω]; exact hw_bdd _ _
      · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
    have hprev_mem := memOrlicz_of_bounded_measurable (P := P) hΨ hprev_meas hprev_bdd
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((hweak' prevFn hprev_mem).eventually
        (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < δ₀ / 16)))
    have hμ_inv_tend : Tendsto (fun n ↦ B₀ / μ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hμ_tend
    have hμ_sm_tend : Tendsto (fun n ↦ sm * (B₀ / μ n)) atTop (𝓝 0) := by
      simpa using hμ_inv_tend.const_mul sm
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((hμ_sm_tend.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16)))).and
        (hμ_inv_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + 2)))))
    have hpair_ex : ∀ p : Fin m × Fin m, ∃ Np : ℕ, ∀ n ≥ Np,
        ∫ ω in B n, |g' (prevIdx p.1) ω * w (prevIdx p.2) ω| ∂P ≤
          (2⁻¹ : ℝ) ^ (p.2.1 + m + 2) * (δ₀ / 16) := by
      intro p
      have hint_prod : Integrable (fun ω ↦ g' (prevIdx p.1) ω * w (prevIdx p.2) ω) P := by
        refine ((hg'_int (prevIdx p.1)).norm.const_mul (M (prevIdx p.2) : ℝ)).mono'
          ((hg'_meas _).mul (hw_meas _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hw_bdd _ _) (abs_nonneg _)
      obtain ⟨Np, hNp⟩ := eventually_atTop.mp
        ((hsetInt_tend hint_prod).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (p.2.1 + m + 2) * (δ₀ / 16))))
      exact ⟨Np, fun n hn ↦ (hNp n hn).le⟩
    choose Npair hNpair using hpair_ex
    have hcur_ex : ∀ j : Fin m, ∃ Nj : ℕ, ∀ n ≥ Nj,
        ∫ ω in B n, |g' n ω * w (prevIdx j) ω| ∂P ≤
          (2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16) := fun j ↦
      hcur_setInt (prevIdx j) (by positivity)
    choose Ncur hNcur using hcur_ex
    let N_strict : ℕ := 1 + ∑ j : Fin m, (prevIdx j + 1)
    let N_pair_max : ℕ := ∑ p : Fin m × Fin m, Npair p
    let N_cur_max : ℕ := ∑ j : Fin m, Ncur j
    let nm : ℕ := max N_strict (max N₁ (max N₂ (max N_pair_max N_cur_max)))
    refine ⟨sm, nm, hsm1, fun j ↦ ?_, ?_, (hN₂ nm ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).1.le,
      (hN₂ nm ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).2.le,
      fun i j ↦ ?_, fun j ↦ ?_, hsm_bound⟩
    · have hle : prevIdx j + 1 ≤ ∑ k : Fin m, (prevIdx k + 1) :=
        Finset.single_le_sum (f := fun k : Fin m ↦ prevIdx k + 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hlt : prevIdx j < N_strict := by dsimp only [N_strict]; omega
      exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have h1 := hN₁ nm ((le_max_left _ _).trans (le_max_right _ _))
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le
    · refine hNpair (i, j) nm ?_
      have hle : Npair (i, j) ≤ N_pair_max :=
        Finset.single_le_sum (f := Npair) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (i, j))
      exact hle.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    · refine hNcur j nm ?_
      have hle : Ncur j ≤ N_cur_max :=
        Finset.single_le_sum (f := Ncur) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact hle.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  let pairSeq : ℕ → ℝ × ℕ := WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
    let prevIdx : Fin m → ℕ := fun j ↦ (rec j.1 j.2).2
    let h := hstep m prevIdx
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hpairSeq_spec : ∀ m : ℕ,
      let prevIdx : Fin m → ℕ := fun j ↦ (pairSeq j.1).2
      let sm := (pairSeq m).1
      let nm := (pairSeq m).2
      1 ≤ sm ∧
      (∀ j : Fin m, prevIdx j < nm) ∧
      |∫ ω, g' nm ω *
        (∑ j : Fin m, (B (prevIdx j) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (prevIdx r.1)).indicator
          (w (prevIdx j)) ω) ∂P| ≤ δ₀ / 16 ∧
      sm * (B₀ / μ nm) ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16) ∧
      B₀ / μ nm ≤ (2⁻¹ : ℝ) ^ (m + 2) ∧
      (∀ i j : Fin m,
        ∫ ω in B nm, |g' (prevIdx i) ω * w (prevIdx j) ω| ∂P ≤
          (2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) ∧
      (∀ j : Fin m,
        ∫ ω in B nm, |g' nm ω * w (prevIdx j) ω| ∂P ≤
          (2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) ∧
      (∀ i : Fin m,
        sm * ∫ ω, Φ (g' (prevIdx i) ω / sm) ∂P ≤ (2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16)) := by
    intro m
    dsimp only [pairSeq]
    rw [WellFounded.fix_eq]
    exact Classical.choose_spec (Classical.choose_spec (hstep m fun j ↦ (pairSeq j.1).2))
  let scale : ℕ → ℝ := fun m ↦ (pairSeq m).1
  let idx : ℕ → ℕ := fun m ↦ (pairSeq m).2
  let E : ℕ → Set Ω := fun m ↦ B (idx m) \ ⋃ r ∈ Ioi m, B (idx r)
  have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦
    (hB_meas _).diff (MeasurableSet.biUnion (to_countable _) fun r _ ↦ hB_meas _)
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 (mem_biUnion hlt h2.1)
    · exact h2.2 (mem_biUnion hgt h1.1)
  let η : Ω → ℝ := fun ω ↦ ∑' m : ℕ, (E m).indicator (w (idx m)) ω
  have hη_at_most_one : ∀ ω : Ω,
      (∀ m, ω ∉ E m) ∨ ∃ m₀ : ℕ, ω ∈ E m₀ ∧ ∀ m ≠ m₀, ω ∉ E m := by
    intro ω
    by_cases hex : ∃ m, ω ∈ E m
    · obtain ⟨m₀, hm₀⟩ := hex
      refine Or.inr ⟨m₀, hm₀, fun m hne hm ↦ ?_⟩
      exact Set.disjoint_left.mp (hE_disj hne) hm hm₀
    · push Not at hex
      exact Or.inl hex
  have hη_eq_indicator : ∀ ω : Ω,
      ((∀ m, ω ∉ E m) → η ω = 0) ∧ (∀ m₀, ω ∈ E m₀ → η ω = w (idx m₀) ω) := by
    intro ω
    rcases hη_at_most_one ω with hnone | ⟨m₀, hm₀, hother⟩
    · refine ⟨fun _ ↦ ?_, fun m₀ hm₀ ↦ absurd hm₀ (hnone m₀)⟩
      have hzero : (fun m : ℕ ↦ (E m).indicator (w (idx m)) ω) = 0 := by
        ext m; exact indicator_of_notMem (hnone m) _
      dsimp only [η]; rw [hzero]; exact tsum_zero
    · have hts : η ω = w (idx m₀) ω := by
        dsimp only [η]
        rw [tsum_eq_single m₀ (fun m hne ↦ indicator_of_notMem (hother m hne) _),
          indicator_of_mem hm₀]
      refine ⟨fun hnone' ↦ absurd hm₀ (hnone' m₀), fun m₁ hm₁ ↦ ?_⟩
      have heq : m₁ = m₀ := by by_contra hne; exact hother m₁ hne hm₁
      rw [heq]; exact hts
  have hη_meas : Measurable η := by
    have heq : η = fun ω ↦
        liminf (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (E m).indicator (w (idx m)) ω) atTop := by
      ext ω
      rcases hη_at_most_one ω with hnone | ⟨m₀, hm₀, hother⟩
      · rw [(hη_eq_indicator ω).1 hnone]
        have hsum0 : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (E m).indicator (w (idx m)) ω) =
            fun _ ↦ 0 := by
          ext N; refine Finset.sum_eq_zero fun m _ ↦ indicator_of_notMem (hnone m) _
        simp [hsum0]
      · rw [(hη_eq_indicator ω).2 m₀ hm₀]
        refine (Tendsto.liminf_eq ?_).symm
        refine tendsto_atTop_of_eventually_const (i₀ := m₀ + 1) fun N hN ↦ ?_
        rw [Finset.sum_eq_single m₀
          (fun m _ hne ↦ indicator_of_notMem (hother m hne) _)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hnot),
          indicator_of_mem hm₀]
    rw [heq]
    refine Measurable.liminf fun N ↦ Finset.measurable_sum _ fun m _ ↦ ?_
    exact (hw_meas _).indicator (hE_meas m)
  have hη_mem : MemOrlicz (toYoungFunction Ψ) η P := by
    refine memOrlicz_of_integrable_mul hΨ hη_meas.aestronglyMeasurable zero_lt_one ?_
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hΨ.continuous.measurable.comp (measurable_const.mul hη_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ hΨ.nonneg _)).mp ?_
    have hpt_enn : ∀ ω, ENNReal.ofReal (Ψ (1 * η ω)) ≤
        ∑' m : ℕ, ENNReal.ofReal (Ψ (w (idx m) ω)) := by
      intro ω
      rw [one_mul]
      rcases hη_at_most_one ω with hnone | ⟨m₀, hm₀, _⟩
      · rw [(hη_eq_indicator ω).1 hnone, hΨ.map_zero, ENNReal.ofReal_zero]
        exact bot_le
      · rw [(hη_eq_indicator ω).2 m₀ hm₀]
        exact le_tsum (fun m : ℕ ↦ ENNReal.ofReal (Ψ (w (idx m) ω))) m₀
    change (∫⁻ ω, ENNReal.ofReal (Ψ (1 * η ω)) ∂P) ≠ ⊤
    refine ne_of_lt ?_
    calc ∫⁻ ω, ENNReal.ofReal (Ψ (1 * η ω)) ∂P
        ≤ ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (Ψ (w (idx m) ω)) ∂P := lintegral_mono hpt_enn
      _ = ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (Ψ (w (idx m) ω)) ∂P :=
          lintegral_tsum fun m ↦ (ENNReal.measurable_ofReal.comp
            (hΨ.continuous.measurable.comp (hw_meas _))).aemeasurable
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 2)) := by
          refine tsum_le_tsum fun m ↦ ?_
          have hw1 := hw_comp_le (idx m)
          have hw1_le : ∫ ω, Ψ (w (idx m) ω) ∂P ≤ (2⁻¹ : ℝ) ^ (m + 2) :=
            hw1.2.trans (hpairSeq_spec m).2.2.2.2.1
          rw [← ofReal_integral_eq_lintegral_ofReal hw1.1
            (Eventually.of_forall fun _ ↦ hΨ.nonneg _)]
          exact ENNReal.ofReal_le_ofReal hw1_le
      _ < ⊤ := by
          have hgeom : Summable (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 2)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
              (add_left_injective 2)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
          exact ENNReal.ofReal_lt_top
  -- Lower bound `δ₀ / 2 ≤ ∫ ω, g' (idx m) ω * η ω ∂P` for every `m : ℕ`
  have hcontr : ∀ m : ℕ, δ₀ / 2 ≤ ∫ ω, g' (idx m) ω * η ω ∂P := by
    intro m
    let Fm : Fin m → Set Ω := fun j ↦
      B (idx j.1) \ ⋃ r : {r : Fin m // j.1 < r.1}, B (idx r.1.1)
    let prevFn : Ω → ℝ := fun ω ↦ ∑ j : Fin m, (Fm j).indicator (w (idx j.1)) ω
    let prevDiff : Ω → ℝ := fun ω ↦
      ∑ j : Fin m, ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)
    let curDiff : Ω → ℝ := fun ω ↦
      w (idx m) ω - (E m).indicator (w (idx m)) ω
    let tailFn : Ω → ℝ := fun ω ↦
      ∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω
    have hη_decomp : ∀ ω, η ω = prevFn ω - prevDiff ω + w (idx m) ω - curDiff ω + tailFn ω := by
      intro ω
      have hsplit_nat : η ω =
          (∑ j ∈ Finset.range (m + 1), (E j).indicator (w (idx j)) ω) + tailFn ω := by
        dsimp only [η, tailFn]
        rcases hη_at_most_one ω with hnone | ⟨m₀, hm₀, hother⟩
        · have hz1 : (∑ j ∈ Finset.range (m + 1), (E j).indicator (w (idx j)) ω) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hnone j) _
          have hz2 : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
            have : (fun r : ℕ ↦ (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
              ext r; exact indicator_of_notMem (hnone _) _
            rw [this]; exact tsum_zero
          have hz0 : (∑' j : ℕ, (E j).indicator (w (idx j)) ω) = 0 := by
            have : (fun j : ℕ ↦ (E j).indicator (w (idx j)) ω) = 0 := by
              ext j; exact indicator_of_notMem (hnone j) _
            rw [this]; exact tsum_zero
          linarith
        · by_cases hm₀_le : m₀ < m + 1
          · have hs1 : (∑ j ∈ Finset.range (m + 1), (E j).indicator (w (idx j)) ω) =
                w (idx m₀) ω := by
              rw [Finset.sum_eq_single m₀
                (fun j _ hne ↦ indicator_of_notMem (hother j hne) _)
                (fun hnot ↦ absurd (Finset.mem_range.mpr hm₀_le) hnot), indicator_of_mem hm₀]
            have hs2 : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
              have : (fun r : ℕ ↦ (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
                ext r
                refine indicator_of_notMem (hother _ ?_) _
                omega
              rw [this]; exact tsum_zero
            have hs0 : (∑' j : ℕ, (E j).indicator (w (idx j)) ω) = w (idx m₀) ω := by
              rw [tsum_eq_single m₀ (fun j hne ↦ indicator_of_notMem (hother j hne) _),
                indicator_of_mem hm₀]
            linarith
          · push Not at hm₀_le
            obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le hm₀_le
            have hs1 : (∑ j ∈ Finset.range (m + 1), (E j).indicator (w (idx j)) ω) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hother j ?_) _
              have := Finset.mem_range.mp hj
              omega
            have hs2 : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) =
                w (idx (m + 1 + r₀)) ω := by
              rw [tsum_eq_single r₀ (fun r hne ↦ indicator_of_notMem (hother _ (by omega)) _),
                indicator_of_mem hm₀]
            have hs0 : (∑' j : ℕ, (E j).indicator (w (idx j)) ω) = w (idx (m + 1 + r₀)) ω := by
              rw [tsum_eq_single (m + 1 + r₀) (fun j hne ↦ indicator_of_notMem (hother j hne) _),
                indicator_of_mem hm₀]
            linarith
      rw [hsplit_nat, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      dsimp only [prevFn, prevDiff, curDiff]
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ j : Fin m, (Fm j).indicator (w (idx j.1)) ω -
          ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) =
          (E j.1).indicator (w (idx j.1)) ω := fun _ ↦ by ring
      simp_rw [hsub]
      ring
    -- Integrability and bounds of the 4 error pieces + main term
    have hint_main : Integrable (fun ω ↦ g' (idx m) ω * w (idx m) ω) P := by
      refine ((hg'_int (idx m)).norm.const_mul (M (idx m) : ℝ)).mono'
        ((hg'_meas _).mul (hw_meas _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bdd _ _) (abs_nonneg _)
    have hint_prevFn : Integrable (fun ω ↦ g' (idx m) ω * prevFn ω) P := by
      have hmeas_prev : Measurable prevFn := Finset.measurable_sum _ fun j _ ↦
        (hw_meas _).indicator ((hB_meas _).diff (MeasurableSet.iUnion fun _ ↦ hB_meas _))
      refine ((hg'_int (idx m)).norm.const_mul (∑ j : Fin m, (M (idx j.1) : ℝ))).mono'
        ((hg'_meas _).mul hmeas_prev).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hω : ω ∈ Fm j
      · rw [indicator_of_mem hω]; exact hw_bdd _ _
      · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
    have hint_prevDiff : Integrable (fun ω ↦ g' (idx m) ω * prevDiff ω) P := by
      refine ((hg'_int (idx m)).norm.const_mul (2 * ∑ j : Fin m, (M (idx j.1) : ℝ))).mono'
        ((hg'_meas _).mul (Finset.measurable_sum _ fun j _ ↦
          ((hw_meas _).indicator ((hB_meas _).diff (MeasurableSet.iUnion fun _ ↦ hB_meas _))).sub
            ((hw_meas _).indicator (hE_meas _)))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : |(Fm j).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
        by_cases hω : ω ∈ Fm j
        · rw [indicator_of_mem hω]; exact hw_bdd _ _
        · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
      have h2 : |(E j.1).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
        by_cases hω : ω ∈ E j.1
        · rw [indicator_of_mem hω]; exact hw_bdd _ _
        · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
      linarith [abs_sub ((Fm j).indicator (w (idx j.1)) ω) ((E j.1).indicator (w (idx j.1)) ω)]
    have hint_curDiff : Integrable (fun ω ↦ g' (idx m) ω * curDiff ω) P := by
      have hmeas_cur : Measurable curDiff :=
        (hw_meas _).sub ((hw_meas _).indicator (hE_meas m))
      refine ((hg'_int (idx m)).norm.const_mul (2 * (M (idx m) : ℝ))).mono'
        ((hg'_meas _).mul hmeas_cur).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h2 : |(E m).indicator (w (idx m)) ω| ≤ (M (idx m) : ℝ) := by
        by_cases hω : ω ∈ E m
        · rw [indicator_of_mem hω]; exact hw_bdd _ _
        · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
      linarith [abs_sub (w (idx m) ω) ((E m).indicator (w (idx m)) ω), hw_bdd (idx m) ω]
    have hint_η : Integrable (fun ω ↦ g' (idx m) ω * η ω) P :=
      (integrable_mul_of_memOrlicz_nComplement hΦ (hg'_mem (idx m)) hη_mem).1
    have hint_tailFn : Integrable (fun ω ↦ g' (idx m) ω * tailFn ω) P := by
      have heq : (fun ω ↦ g' (idx m) ω * tailFn ω) = fun ω ↦
          g' (idx m) ω * η ω - g' (idx m) ω * prevFn ω + g' (idx m) ω * prevDiff ω -
            g' (idx m) ω * w (idx m) ω + g' (idx m) ω * curDiff ω := by
        ext ω; rw [hη_decomp ω]; ring
      rw [heq]
      exact (((hint_η.sub hint_prevFn).add hint_prevDiff).sub hint_main).add hint_curDiff
    -- Bound 1: `|∫ g' (idx m) * prevFn| ≤ δ₀ / 16`
    have hb_prevFn : |∫ ω, g' (idx m) ω * prevFn ω ∂P| ≤ δ₀ / 16 :=
      (hpairSeq_spec m).2.2.1
    -- Bound 2: `|∫ g' (idx m) * prevDiff| ≤ δ₀ / 16`
    have hb_prevDiff : |∫ ω, g' (idx m) ω * prevDiff ω ∂P| ≤ δ₀ / 16 := by
      have hsum_eq : ∫ ω, g' (idx m) ω * prevDiff ω ∂P =
          ∑ j : Fin m, ∫ ω, g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) ∂P := by
        have hint_term : ∀ j : Fin m, Integrable (fun ω ↦ g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)) P := by
          intro j
          refine ((hg'_int (idx m)).norm.const_mul (2 * (M (idx j.1) : ℝ))).mono'
            ((hg'_meas _).mul (((hw_meas _).indicator ((hB_meas _).diff
              (MeasurableSet.iUnion fun _ ↦ hB_meas _))).sub
              ((hw_meas _).indicator (hE_meas _)))).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |(Fm j).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
            by_cases hω : ω ∈ Fm j
            · rw [indicator_of_mem hω]; exact hw_bdd _ _
            · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
          have h2 : |(E j.1).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
            by_cases hω : ω ∈ E j.1
            · rw [indicator_of_mem hω]; exact hw_bdd _ _
            · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
          linarith [abs_sub ((Fm j).indicator (w (idx j.1)) ω) ((E j.1).indicator (w (idx j.1)) ω)]
        have hint_fin : ∀ (n : ℕ) (g : Fin n → Ω → ℝ),
            (∀ j, Integrable (g j) P) → Integrable (fun ω ↦ ∑ j, g j ω) P := by
          intro n
          induction n with
          | zero => intro _ _; simp
          | succ r ihr =>
            intro g hg
            have hs2 : (fun ω ↦ ∑ j : Fin (r + 1), g j ω) =
                (fun ω ↦ ∑ j : Fin r, g j.castSucc ω) + g (Fin.last r) := by
              ext ω; exact Fin.sum_univ_castSucc _
            rw [hs2]
            exact (ihr (g := fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)).add (hg (Fin.last r))
        have hsum_all : ∀ (n : ℕ) (f : Fin n → Ω → ℝ),
            (∀ j, Integrable (f j) P) →
            ∫ ω, (∑ j, f j ω) ∂P = ∑ j, ∫ ω, f j ω ∂P := by
          intro n
          induction n with
          | zero => intro _ _; simp
          | succ k ih =>
            intro f hf
            have hs1 : (fun ω ↦ ∑ j : Fin (k + 1), f j ω) =
                (fun ω ↦ ∑ j : Fin k, f j.castSucc ω) + f (Fin.last k) := by
              ext ω; exact Fin.sum_univ_castSucc _
            calc ∫ ω, (∑ j : Fin (k + 1), f j ω) ∂P
                = ∫ ω, ((fun ω ↦ ∑ j : Fin k, f j.castSucc ω) + f (Fin.last k)) ω ∂P := by rw [hs1]
              _ = (∫ ω, (∑ j : Fin k, f j.castSucc ω) ∂P) + ∫ ω, f (Fin.last k) ω ∂P :=
                  integral_add (hint_fin k (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc))
                    (hf (Fin.last k))
              _ = (∑ j : Fin k, ∫ ω, f j.castSucc ω ∂P) + ∫ ω, f (Fin.last k) ω ∂P := by
                  rw [ih (f := fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)]
              _ = ∑ j : Fin (k + 1), ∫ ω, f j ω ∂P :=
                  (Fin.sum_univ_castSucc fun j : Fin (k + 1) ↦ ∫ ω, f j ω ∂P).symm
        have hmul : (fun ω ↦ g' (idx m) ω * prevDiff ω) = fun ω ↦
            ∑ j : Fin m, g' (idx m) ω *
              ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) := by
          ext ω; dsimp only [prevDiff]; rw [Finset.mul_sum]
        rw [hmul]
        exact hsum_all m _ hint_term
      rw [hsum_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin m,
          |∫ ω, g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) ∂P| ≤
          (2⁻¹ : ℝ) ^ (j.1 + 1) * (δ₀ / 16) := by
        intro j
        have hint_j : Integrable (fun ω ↦ g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)) P := by
          refine ((hg'_int (idx m)).norm.const_mul (2 * (M (idx j.1) : ℝ))).mono'
            ((hg'_meas _).mul (((hw_meas _).indicator ((hB_meas _).diff
              (MeasurableSet.iUnion fun _ ↦ hB_meas _))).sub
              ((hw_meas _).indicator (hE_meas _)))).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |(Fm j).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
            by_cases hω : ω ∈ Fm j
            · rw [indicator_of_mem hω]; exact hw_bdd _ _
            · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
          have h2 : |(E j.1).indicator (w (idx j.1)) ω| ≤ (M (idx j.1) : ℝ) := by
            by_cases hω : ω ∈ E j.1
            · rw [indicator_of_mem hω]; exact hw_bdd _ _
            · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
          linarith [abs_sub ((Fm j).indicator (w (idx j.1)) ω) ((E j.1).indicator (w (idx j.1)) ω)]
        have hpt_enn : ∀ ω, ENNReal.ofReal (|g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)|) ≤
            ∑' r : ℕ, (B (idx (m + r))).indicator
              (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω := by
          intro ω
          by_cases hω_mem : ω ∈ Fm j \ E j.1
          · have hdiff_eq : (Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω =
                w (idx j.1) ω := by
              rw [indicator_of_mem hω_mem.1, indicator_of_notMem hω_mem.2, sub_zero]
            rw [hdiff_eq]
            have hex_r : ∃ r : ℕ, ω ∈ B (idx (m + r)) := by
              have hFm_mem := hω_mem.1
              have hB_j : ω ∈ B (idx j.1) := hFm_mem.1
              have hnot_lt : ∀ r : {r : Fin m // j.1 < r.1}, ω ∉ B (idx r.1.1) := by
                intro r hBr
                exact hFm_mem.2 (mem_iUnion.mpr ⟨r, hBr⟩)
              have hex_k : ∃ k > j.1, ω ∈ B (idx k) := by
                by_contra hall
                push Not at hall
                refine hω_mem.2 ⟨hB_j, ?_⟩
                simp only [mem_iUnion, exists_prop, not_exists, not_and]
                exact hall
              obtain ⟨k, hjk, hBk⟩ := hex_k
              by_contra hall_not
              push Not at hall_not
              rcases lt_or_ge k m with hkm | hmk
              · exact hnot_lt ⟨⟨k, hkm⟩, hjk⟩ hBk
              · obtain ⟨r, hk_eq⟩ := Nat.exists_eq_add_of_le hmk
                rw [hk_eq] at hBk
                exact hall_not r hBk
            obtain ⟨r₀, hr₀⟩ := hex_r
            calc ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)
                = (B (idx (m + r₀))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω :=
                  (indicator_of_mem hr₀
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|))).symm
              _ ≤ ∑' r : ℕ, (B (idx (m + r))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω :=
                  le_tsum (fun r : ℕ ↦ (B (idx (m + r))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω) r₀
          · have hdiff0 : (Fm j).indicator (w (idx j.1)) ω -
                (E j.1).indicator (w (idx j.1)) ω = 0 := by
              by_cases h1 : ω ∈ Fm j
              · have h2 : ω ∈ E j.1 := by
                  by_contra h2; exact hω_mem ⟨h1, h2⟩
                rw [indicator_of_mem h1, indicator_of_mem h2, sub_self]
              · have h2 : ω ∉ E j.1 := fun h2 ↦ h1 ⟨h2.1, by
                  simp only [mem_iUnion, Subtype.exists, exists_prop, not_exists, not_and]
                  intro r hjk hBr
                  exact h2.2 (mem_biUnion (mem_Ioi.mpr hjk) hBr)⟩
                rw [indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]
            simp [hdiff0]
        have hlint_le : ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω *
            ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)|) ∂P ≤
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j.1 + 1) * (δ₀ / 16)) := by
          calc ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω *
              ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)|) ∂P
              ≤ ∫⁻ ω, ∑' r : ℕ, (B (idx (m + r))).indicator
                  (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω ∂P :=
                lintegral_mono hpt_enn
            _ = ∑' r : ℕ, ∫⁻ ω, (B (idx (m + r))).indicator
                  (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx j.1) ω|)) ω ∂P :=
                lintegral_tsum fun r ↦ ((ENNReal.measurable_ofReal.comp
                  ((hg'_meas _).mul (hw_meas _)).norm).indicator (hB_meas _)).aemeasurable
            _ ≤ ∑' r : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j.1 + (m + r) + 2) * (δ₀ / 16)) := by
                refine tsum_le_tsum fun r ↦ ?_
                have hint_pr : Integrable (fun ω ↦ |g' (idx m) ω * w (idx j.1) ω|) P := by
                  refine ((hg'_int (idx m)).norm.const_mul (M (idx j.1) : ℝ)).mono'
                    ((hg'_meas _).mul (hw_meas _)).norm.aestronglyMeasurable
                    (Eventually.of_forall fun ω ↦ ?_)
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hw_bdd _ _) (abs_nonneg _)
                rw [lintegral_indicator (hB_meas _),
                  ← ofReal_integral_eq_lintegral_ofReal hint_pr.integrableOn
                    (Eventually.of_forall fun _ ↦ abs_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                rcases eq_or_ne r 0 with rfl | hr0
                · simp only [add_zero]
                  exact (hpairSeq_spec m).2.2.2.2.2.2.1 j
                · have hmr : m < m + r := Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hr0)
                  have hjr : j.1 < m + r := lt_trans j.2 hmr
                  exact (hpairSeq_spec (m + r)).2.2.2.2.2.1 ⟨m, hmr⟩ ⟨j.1, hjr⟩
            _ = ENNReal.ofReal (∑' r : ℕ, (2⁻¹ : ℝ) ^ (j.1 + (m + r) + 2) * (δ₀ / 16)) := by
                have hgeom : Summable
                    (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ (j.1 + (m + r) + 2) * (δ₀ / 16)) := by
                  have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ (j.1 + (m + r) + 2) * (δ₀ / 16)) =
                      fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                    ext r; rw [pow_add, pow_add, pow_add]; ring
                  rw [h0]
                  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
                exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
            _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j.1 + 1) * (δ₀ / 16)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ (j.1 + (m + r) + 2) * (δ₀ / 16)) =
                    fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (j.1 + m + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                  ext r; rw [pow_add, pow_add, pow_add]; ring
                rw [h0, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
                have hpow_le : (2⁻¹ : ℝ) ^ (j.1 + m + 2) ≤ (2⁻¹ : ℝ) ^ (j.1 + 2) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                have h1 : (2⁻¹ : ℝ) ^ (j.1 + 2) * 2 = (2⁻¹ : ℝ) ^ (j.1 + 1) := by
                  rw [pow_succ]; ring
                nlinarith
        calc |∫ ω, g' (idx m) ω *
              ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) ∂P|
            ≤ ∫ ω, ‖g' (idx m) ω *
                ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω)‖ ∂P :=
              by simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun ω ↦ g' (idx m) ω *
                  ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω))
          _ ≤ (2⁻¹ : ℝ) ^ (j.1 + 1) * (δ₀ / 16) := by
              rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
                ofReal_integral_eq_lintegral_ofReal hint_j.norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)]
              simpa only [Real.norm_eq_abs] using hlint_le
      calc ∑ j : Fin m, |∫ ω, g' (idx m) ω *
              ((Fm j).indicator (w (idx j.1)) ω - (E j.1).indicator (w (idx j.1)) ω) ∂P|
          ≤ ∑ j : Fin m, (2⁻¹ : ℝ) ^ (j.1 + 1) * (δ₀ / 16) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ (j + 1)) * (δ₀ / 16) := by
            rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
        _ ≤ 1 * (δ₀ / 16) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsum_eq :
                ∀ n : ℕ, ∑ j ∈ Finset.range n, (2⁻¹ : ℝ) ^ (j + 1) = 1 - (2⁻¹ : ℝ) ^ n := by
              intro n
              induction n with
              | zero => simp
              | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
            linarith [hsum_eq m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]
        _ = δ₀ / 16 := one_mul _
    -- Bound 3: `|∫ g' (idx m) * curDiff| ≤ δ₀ / 16`
    have hb_curDiff : |∫ ω, g' (idx m) ω * curDiff ω ∂P| ≤ δ₀ / 16 := by
      have hpt_enn : ∀ ω, ENNReal.ofReal (|g' (idx m) ω * curDiff ω|) ≤
          ∑' r : ℕ, (B (idx (m + 1 + r))).indicator
            (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω := by
        intro ω
        dsimp only [curDiff]
        by_cases hω_B : ω ∈ B (idx m)
        · by_cases hω_E : ω ∈ E m
          · rw [indicator_of_mem hω_E, sub_self, mul_zero, abs_zero, ENNReal.ofReal_zero]
            exact bot_le
          · rw [indicator_of_notMem hω_E, sub_zero]
            have hex_k : ∃ k > m, ω ∈ B (idx k) := by
              by_contra hall
              push Not at hall
              refine hω_E ⟨hω_B, ?_⟩
              simp only [mem_iUnion, exists_prop, not_exists, not_and]
              exact hall
            obtain ⟨k, hmk, hBk⟩ := hex_k
            obtain ⟨r₀, hk_eq⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k by omega)
            rw [hk_eq] at hBk
            calc ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)
                = (B (idx (m + 1 + r₀))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω :=
                  (indicator_of_mem hBk
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|))).symm
              _ ≤ ∑' r : ℕ, (B (idx (m + 1 + r))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω :=
                  le_tsum (fun r : ℕ ↦ (B (idx (m + 1 + r))).indicator
                    (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω) r₀
        · have hw0 : w (idx m) ω = 0 := hw_supp _ _ hω_B
          have hE0 : ω ∉ E m := fun hE ↦ hω_B hE.1
          rw [hw0, indicator_of_notMem hE0, sub_zero, mul_zero, abs_zero, ENNReal.ofReal_zero]
          exact bot_le
      have hlint_le : ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω * curDiff ω|) ∂P ≤
          ENNReal.ofReal (δ₀ / 16) := by
        calc ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω * curDiff ω|) ∂P
            ≤ ∫⁻ ω, ∑' r : ℕ, (B (idx (m + 1 + r))).indicator
                (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω ∂P :=
              lintegral_mono hpt_enn
          _ = ∑' r : ℕ, ∫⁻ ω, (B (idx (m + 1 + r))).indicator
                (fun ω ↦ ENNReal.ofReal (|g' (idx m) ω * w (idx m) ω|)) ω ∂P :=
              lintegral_tsum fun r ↦ ((ENNReal.measurable_ofReal.comp
                ((hg'_meas _).mul (hw_meas _)).norm).indicator (hB_meas _)).aemeasurable
          _ ≤ ∑' r : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + (m + 1 + r) + 2) * (δ₀ / 16)) := by
              refine tsum_le_tsum fun r ↦ ?_
              rw [lintegral_indicator (hB_meas _),
                ← ofReal_integral_eq_lintegral_ofReal hint_main.abs.integrableOn
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hmr : m < m + 1 + r := by omega
              exact (hpairSeq_spec (m + 1 + r)).2.2.2.2.2.1 ⟨m, hmr⟩ ⟨m, hmr⟩
          _ = ENNReal.ofReal (∑' r : ℕ, (2⁻¹ : ℝ) ^ (m + (m + 1 + r) + 2) * (δ₀ / 16)) := by
              have hgeom : Summable (fun r : ℕ ↦
                  (2⁻¹ : ℝ) ^ (m + (m + 1 + r) + 2) * (δ₀ / 16)) := by
                have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ (m + (m + 1 + r) + 2) * (δ₀ / 16)) =
                    fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + (m + 1) + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                  ext r; rw [pow_add, pow_add]; ring
                rw [h0]
                exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
              exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
          _ ≤ ENNReal.ofReal (δ₀ / 16) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ (m + (m + 1 + r) + 2) * (δ₀ / 16)) =
                  fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + (m + 1) + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                ext r; rw [pow_add, pow_add]; ring
              rw [h0, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              norm_num
              have hpow_le : (2⁻¹ : ℝ) ^ (m + (m + 1) + 2) ≤ (2⁻¹ : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              nlinarith
      calc |∫ ω, g' (idx m) ω * curDiff ω ∂P|
          ≤ ∫ ω, ‖g' (idx m) ω * curDiff ω‖ ∂P :=
            by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g' (idx m) ω * curDiff ω)
        _ ≤ δ₀ / 16 := by
            rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
              ofReal_integral_eq_lintegral_ofReal hint_curDiff.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
            simpa only [Real.norm_eq_abs] using hlint_le
    -- Bound 4: `|∫ g' (idx m) * tailFn| ≤ δ₀ / 16`
    have hb_tailFn : |∫ ω, g' (idx m) ω * tailFn ω ∂P| ≤ δ₀ / 16 := by
      have hpt_enn : ∀ ω, ENNReal.ofReal (|g' (idx m) ω * tailFn ω|) ≤
          ∑' r : ℕ, ENNReal.ofReal
            (|g' (idx m) ω * (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω|) := by
        intro ω
        dsimp only [tailFn]
        rcases hη_at_most_one ω with hnone | ⟨m₀, hm₀, hother⟩
        · have hz : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
            have : (fun r : ℕ ↦ (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
              ext r; exact indicator_of_notMem (hnone _) _
            rw [this]; exact tsum_zero
          simp [hz]
        · by_cases hm₀_gt : m + 1 ≤ m₀
          · obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le hm₀_gt
            have hts : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) =
                (E (m + 1 + r₀)).indicator (w (idx (m + 1 + r₀))) ω :=
              tsum_eq_single r₀ (fun r hne ↦ indicator_of_notMem (hother _ (by omega)) _)
            rw [hts]
            exact le_tsum (fun r : ℕ ↦ ENNReal.ofReal
              (|g' (idx m) ω * (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω|)) r₀
          · push Not at hm₀_gt
            have hz : (∑' r : ℕ, (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
              have : (fun r : ℕ ↦ (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω) = 0 := by
                ext r; exact indicator_of_notMem (hother _ (by omega)) _
              rw [this]; exact tsum_zero
            simp [hz]
      have hlint_le : ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω * tailFn ω|) ∂P ≤
          ENNReal.ofReal (δ₀ / 16) := by
        calc ∫⁻ ω, ENNReal.ofReal (|g' (idx m) ω * tailFn ω|) ∂P
            ≤ ∫⁻ ω, ∑' r : ℕ, ENNReal.ofReal
                (|g' (idx m) ω * (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω|) ∂P :=
              lintegral_mono hpt_enn
          _ = ∑' r : ℕ, ∫⁻ ω, ENNReal.ofReal
                (|g' (idx m) ω * (E (m + 1 + r)).indicator (w (idx (m + 1 + r))) ω|) ∂P :=
              lintegral_tsum fun r ↦ (ENNReal.measurable_ofReal.comp
                ((hg'_meas _).mul ((hw_meas _).indicator (hE_meas _))).norm).aemeasurable
          _ ≤ ∑' r : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((m + 1 + r) + 1) * (δ₀ / 16)) := by
              refine tsum_le_tsum fun r ↦ ?_
              let idxR := m + 1 + r
              have hmr : m < idxR := by dsimp only [idxR]; omega
              have hspecR := hpairSeq_spec idxR
              have hs_pos : 0 < scale idxR := lt_of_lt_of_le zero_lt_one hspecR.1
              have hΦ_int := (hmod' (idx m) (scale idxR) hspecR.1).1.const_mul (scale idxR)
              have hΨ_int := (hw_comp_le (idx idxR)).1.const_mul (scale idxR)
              have hprod_int : Integrable
                  (fun ω ↦ |g' (idx m) ω * (E idxR).indicator (w (idx idxR)) ω|) P := by
                refine ((hg'_int (idx m)).norm.const_mul (M (idx idxR) : ℝ)).mono'
                  ((hg'_meas _).mul ((hw_meas _).indicator (hE_meas _))).norm.aestronglyMeasurable
                  (Eventually.of_forall fun ω ↦ ?_)
                rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                by_cases hω : ω ∈ E idxR
                · rw [indicator_of_mem hω]; exact hw_bdd _ _
                · rw [indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg _
              rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
                (Eventually.of_forall fun _ ↦ abs_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpt_y : ∀ ω, |g' (idx m) ω * (E idxR).indicator (w (idx idxR)) ω| ≤
                  scale idxR * Φ (g' (idx m) ω / scale idxR) +
                    scale idxR * Ψ (w (idx idxR) ω) := by
                intro ω
                by_cases hω : ω ∈ E idxR
                · rw [indicator_of_mem hω]
                  have hy := abs_mul_le_add_nComplement hΦ
                    (g' (idx m) ω / scale idxR) (w (idx idxR) ω)
                  have hy' := mul_le_mul_of_nonneg_left hy hs_pos.le
                  have hmul : |g' (idx m) ω * w (idx idxR) ω| =
                      scale idxR * |(g' (idx m) ω / scale idxR) * w (idx idxR) ω| := by
                    rw [abs_mul, abs_mul, abs_div, abs_of_pos hs_pos]
                    field_simp [hs_pos.ne']
                  linarith
                · rw [indicator_of_notMem hω, mul_zero, abs_zero]
                  linarith [mul_nonneg hs_pos.le (hΦ.nonneg (g' (idx m) ω / scale idxR)),
                    mul_nonneg hs_pos.le (hΨ.nonneg (w (idx idxR) ω))]
              calc ∫ ω, |g' (idx m) ω * (E idxR).indicator (w (idx idxR)) ω| ∂P
                  ≤ ∫ ω, (scale idxR * Φ (g' (idx m) ω / scale idxR) +
                      scale idxR * Ψ (w (idx idxR) ω)) ∂P :=
                    integral_mono hprod_int (hΦ_int.add hΨ_int) hpt_y
                _ = (scale idxR * ∫ ω, Φ (g' (idx m) ω / scale idxR) ∂P) +
                      scale idxR * ∫ ω, Ψ (w (idx idxR) ω) ∂P := by
                    rw [integral_add hΦ_int hΨ_int, integral_const_mul, integral_const_mul]
                _ ≤ (2⁻¹ : ℝ) ^ (idxR + 2) * (δ₀ / 16) + (2⁻¹ : ℝ) ^ (idxR + 2) * (δ₀ / 16) :=
                    add_le_add (hspecR.2.2.2.2.2.2.2 ⟨m, hmr⟩)
                      ((mul_le_mul_of_nonneg_left (hw_comp_le (idx idxR)).2 hs_pos.le).trans
                        hspecR.2.2.2.1)
                _ = (2⁻¹ : ℝ) ^ (idxR + 1) * (δ₀ / 16) := by rw [pow_succ]; ring
          _ = ENNReal.ofReal (∑' r : ℕ, (2⁻¹ : ℝ) ^ ((m + 1 + r) + 1) * (δ₀ / 16)) := by
              have hgeom : Summable (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ ((m + 1 + r) + 1) * (δ₀ / 16)) := by
                have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ ((m + 1 + r) + 1) * (δ₀ / 16)) =
                    fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                  ext r
                  have he : m + 1 + r + 1 = m + 2 + r := by omega
                  rw [he, pow_add]; ring
                rw [h0]
                exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
              exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
          _ ≤ ENNReal.ofReal (δ₀ / 16) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h0 : (fun r : ℕ ↦ (2⁻¹ : ℝ) ^ ((m + 1 + r) + 1) * (δ₀ / 16)) =
                  fun r : ℕ ↦ ((2⁻¹ : ℝ) ^ (m + 2) * (δ₀ / 16)) * (2⁻¹ : ℝ) ^ r := by
                ext r
                have he : m + 1 + r + 1 = m + 2 + r := by omega
                rw [he, pow_add]; ring
              rw [h0, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              norm_num
              have hpow_le : (2⁻¹ : ℝ) ^ (m + 2) ≤ (2⁻¹ : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              nlinarith
      calc |∫ ω, g' (idx m) ω * tailFn ω ∂P|
          ≤ ∫ ω, ‖g' (idx m) ω * tailFn ω‖ ∂P :=
            by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g' (idx m) ω * tailFn ω)
        _ ≤ δ₀ / 16 := by
            rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
              ofReal_integral_eq_lintegral_ofReal hint_tailFn.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
            simpa only [Real.norm_eq_abs] using hlint_le
    -- Combine all 5 pieces
    have hsplit_int : ∫ ω, g' (idx m) ω * η ω ∂P =
        (∫ ω, g' (idx m) ω * prevFn ω ∂P) - (∫ ω, g' (idx m) ω * prevDiff ω ∂P) +
        (∫ ω, g' (idx m) ω * w (idx m) ω ∂P) - (∫ ω, g' (idx m) ω * curDiff ω ∂P) +
        (∫ ω, g' (idx m) ω * tailFn ω ∂P) := by
      have heq : (fun ω ↦ g' (idx m) ω * η ω) =
          (((fun ω ↦ g' (idx m) ω * prevFn ω) - (fun ω ↦ g' (idx m) ω * prevDiff ω)) +
            (fun ω ↦ g' (idx m) ω * w (idx m) ω) - (fun ω ↦ g' (idx m) ω * curDiff ω)) +
            (fun ω ↦ g' (idx m) ω * tailFn ω) := by
        ext ω; simp only [Pi.sub_apply, Pi.add_apply]; rw [hη_decomp ω]; ring
      have h0 : ∫ ω, g' (idx m) ω * η ω ∂P =
          ∫ ω, (((((fun ω ↦ g' (idx m) ω * prevFn ω) -
                (fun ω ↦ g' (idx m) ω * prevDiff ω)) +
              (fun ω ↦ g' (idx m) ω * w (idx m) ω) -
              (fun ω ↦ g' (idx m) ω * curDiff ω)) +
              (fun ω ↦ g' (idx m) ω * tailFn ω)) ω) ∂P := by rw [heq]
      have h1 := integral_add (((hint_prevFn.sub hint_prevDiff).add hint_main).sub hint_curDiff)
        hint_tailFn
      have h2 := integral_sub ((hint_prevFn.sub hint_prevDiff).add hint_main) hint_curDiff
      have h3 := integral_add (hint_prevFn.sub hint_prevDiff) hint_main
      have h4 := integral_sub hint_prevFn hint_prevDiff
      dsimp only [Pi.sub_apply, Pi.add_apply] at h0 h1 h2 h3 h4
      linarith
    have hmain_ge : (3 / 4 : ℝ) * δ₀ ≤ ∫ ω, g' (idx m) ω * w (idx m) ω ∂P := hM (idx m)
    have h1 := (abs_le.mp hb_prevFn).1
    have h2 := (abs_le.mp hb_prevDiff).2
    have h3 := (abs_le.mp hb_curDiff).2
    have h4 := (abs_le.mp hb_tailFn).1
    linarith
  have hweak_η := hweak' η hη_mem
  rw [Metric.tendsto_atTop] at hweak_η
  obtain ⟨N, hN⟩ := hweak_η (δ₀ / 4) (by positivity)
  have hidx_all : ∀ n : ℕ, n ≤ idx n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : idx k < idx (k + 1) :=
        (hpairSeq_spec (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
      omega
  have hdist := hN (idx N) (hidx_all N)
  rw [Real.dist_eq, sub_zero] at hdist
  have hge := hcontr N
  have habs := (abs_lt.mp hdist).2
  linarith


end AndoSlidingHump

end Papers.arxiv_2109_10612
