module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Papers.arxiv_2107_11875.PicardIteration
public import Papers.arxiv_2107_11875.ProcessBanachScale

/-!
# Picard Limit Process, Scale Compatibility, and Uniqueness (Section 4)

This file formalizes Section 4 (Theorem 17) of
`arXiv:2107.11875v2`:
- Global existence of the Picard limit process `picardLimitProcess` in $Z_{\beta, T}^p$ for
  `2 ≤ p < q` and convergence of Picard iterates $\mathcal{T}^n(\xi) \to \xi_0$ from arbitrary
  `ξ ∈ Z_{a, T}^p` (`tendsto_picardIter_const_picardLimitProcess`,
  `tendsto_picardIter_picardLimitProcess`).
- Scale compatibility across `(a, b]` (`picardLimitProcess_embed_ae`), packaging the limit into
  `picardLimitScaleIntersection : ScaleIntersection (processBanachScale ℱ P T p X)`.
- Fixed-point property for $\mathcal{T}$ and `picardBanachMap`
  (`picardMap_picardLimitProcess_ae`, `picardBanachMap_picardLimitScaleIntersection`).
- Uniqueness in the scale intersection $\underline{Z}$ (`picardLimitProcess_unique`,
  `picardLimitScaleIntersection_unique`) and consistency across exponents `2 ≤ p₁ ≤ p₂ < q`
  (`picardLimitProcess_ae_eq_of_le`).

## Main declarations

- `Papers.arxiv_2107_11875.picardLipConst_nonneg`,
  `Papers.arxiv_2107_11875.integrable_norm_rpow_of_memLp`,
  `Papers.arxiv_2107_11875.isInProcessSpace_mono_exponent`,
  `Papers.arxiv_2107_11875.processNorm_le_ovsyannikovTerm_mul`.
- `Papers.arxiv_2107_11875.picardLimitProcess`,
  `Papers.arxiv_2107_11875.picardLimitProcess_mem_processSpace`,
  `Papers.arxiv_2107_11875.tendsto_picardIter_const_picardLimitProcess`,
  `Papers.arxiv_2107_11875.tendsto_picardIter_picardLimitProcess`,
  `Papers.arxiv_2107_11875.picardLimitProcess_embed_ae`,
  `Papers.arxiv_2107_11875.picardLimitScaleIntersection`,
  `Papers.arxiv_2107_11875.picardMap_picardLimitProcess_ae`,
  `Papers.arxiv_2107_11875.picardBanachMap_picardLimitScaleIntersection`,
  `Papers.arxiv_2107_11875.picardLimitProcess_unique`,
  `Papers.arxiv_2107_11875.picardLimitScaleIntersection_unique`,
  `Papers.arxiv_2107_11875.picardLimitProcess_ae_eq_of_le`.

## Source correspondence

- Section 4 (Theorem 17): `picardLimitProcess`,
  `tendsto_picardIter_picardLimitProcess`, `picardLimitProcess_embed_ae`,
  `picardLimitScaleIntersection`, `picardMap_picardLimitProcess_ae`,
  `picardBanachMap_picardLimitScaleIntersection`, `picardLimitProcess_unique`,
  `picardLimitScaleIntersection_unique`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

/-! ### Auxiliary Monotonicity and Norm Lemmas -/

section LimitHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem picardLipConst_nonneg {p L T : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 ≤ picardLipConst p L T := by
  rw [picardLipConst_def]
  have h1 : 0 ≤ p * (p - 1) / 2 := by nlinarith
  positivity

theorem integrable_norm_rpow_of_memLp {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {f : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma eLpNorm_toReal_eq_rpow_integral' {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {f : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal = (∫ ω, ‖f ω‖ ^ p ∂P) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hcongr : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ p) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_memLp hp hf)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

theorem isInProcessSpace_mono_exponent {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    {u : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p₂ E u) :
    IsInProcessSpace ℱ P T p₁ E u ∧ processNorm P T p₁ u ≤ processNorm P T p₂ u := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hp_le : ENNReal.ofReal p₁ ≤ ENNReal.ofReal p₂ := ENNReal.ofReal_le_ofReal hp₁₂
  have hu' := hu; rw [isInProcessSpace_def] at hu'
  have hmem₁ : ∀ t ≤ T, MemLp (u t) (ENNReal.ofReal p₁) P :=
    fun t ht ↦ (hu'.2.1 t ht).mono_exponent hp_le
  have hle_sup : ∀ y ∈ (fun t : ℝ≥0 ↦ (∫ ω, ‖u t ω‖ ^ p₁ ∂P) ^ (1 / p₁)) '' Set.Iic T,
      y ≤ processNorm P T p₂ u := by
    rintro _ ⟨t, ht, rfl⟩
    have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le (hu'.2.1 t ht).aestronglyMeasurable
    rw [measure_univ, ENNReal.one_rpow, mul_one] at hnorm
    dsimp only
    rw [← eLpNorm_toReal_eq_rpow_integral' hp₁ (hmem₁ t ht)]
    exact (ENNReal.toReal_mono (hu'.2.1 t ht).eLpNorm_ne_top hnorm).trans
      ((eLpNorm_toReal_eq_rpow_integral' hp₂ (hu'.2.1 t ht)).trans_le
        (rpow_integral_norm_rpow_le_processNorm hu ht))
  refine ⟨(isInProcessSpace_def _ _ _ _ _).mpr ⟨hu'.1, hmem₁, ⟨_, hle_sup⟩⟩, ?_⟩
  rw [processNorm_def]; exact csSup_le ((Set.nonempty_Iic (a := T)).image _) hle_sup

private lemma ovsyannikovTerm_rpow_eq {p q c eps : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (heps : 0 ≤ eps)
    (n : ℕ) :
    (((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) * (c / eps ^ (p / q)) ^ n) ^ (1 / p) =
      ovsyannikovTerm p (c ^ (1 / p)) eps (1 / q) n := by
  rw [ovsyannikovTerm_def, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (c ^ (1 / p)) n,
    ← Real.rpow_mul hc, ← Real.rpow_natCast (c / eps ^ (p / q)) n, ← Real.rpow_mul (by positivity),
    Real.div_rpow hc (Real.rpow_nonneg heps _), ← Real.rpow_mul heps]
  have he1 : (n : ℝ) * p / q * (1 / p) = 1 / q * (n : ℝ) := by field_simp [hp.ne']
  have he3 : p / q * ((n : ℝ) * (1 / p)) = 1 / q * (n : ℝ) := by field_simp [hp.ne']
  rw [he1, show 1 / p * (n : ℝ) = (n : ℝ) * (1 / p) by ring, he3]; ring

theorem processNorm_le_ovsyannikovTerm_mul {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {T : ℝ≥0} {p q c eps C : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (heps : 0 ≤ eps)
    (hC : 0 ≤ C) (n : ℕ) {u : ℝ≥0 → Ω → E}
    (hpow : processNorm P T p u ^ p ≤
      ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) * (c / eps ^ (p / q)) ^ n * C ^ p) :
    processNorm P T p u ≤ ovsyannikovTerm p (c ^ (1 / p)) eps (1 / q) n * C := by
  have h1p := Real.rpow_le_rpow
    (Real.rpow_nonneg (processNorm_nonneg P T p u) p) hpow (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (processNorm_nonneg P T p u), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hC p), ← Real.rpow_mul hC,
    mul_one_div_cancel hp.ne', Real.rpow_one, ovsyannikovTerm_rpow_eq hp hc heps n] at h1p
  exact h1p

theorem processNorm_sub_symm {E : Type*} [NormedAddCommGroup E]
    (P : Measure Ω) (T : ℝ≥0) (p : ℝ) (u v : ℝ≥0 → Ω → E) :
    processNorm P T p (fun s ω ↦ u s ω - v s ω) = processNorm P T p (fun s ω ↦ v s ω - u s ω) := by
  have hneg : (fun s ω ↦ u s ω - v s ω) = fun s ω ↦ -(v s ω - u s ω) := by ext s ω; abel
  rw [hneg, processNorm_neg]

theorem processNorm_sub_le_two {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u v w : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) (hw : IsInProcessSpace ℱ P T p E w) :
    processNorm P T p (fun s ω ↦ u s ω - w s ω) ≤
      processNorm P T p (fun s ω ↦ u s ω - v s ω) +
        processNorm P T p (fun s ω ↦ v s ω - w s ω) := by
  have hsplit : (fun s ω ↦ u s ω - w s ω) = fun s ω ↦ (u s ω - v s ω) + (v s ω - w s ω) := by
    ext s ω; abel
  rw [hsplit]; exact processNorm_add_le hp (hu.sub hp hv) (hv.sub hp hw)

theorem processNorm_sub_le_three {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u v w z : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) (hw : IsInProcessSpace ℱ P T p E w)
    (hz : IsInProcessSpace ℱ P T p E z) :
    processNorm P T p (fun s ω ↦ u s ω - z s ω) ≤
      processNorm P T p (fun s ω ↦ u s ω - v s ω) + processNorm P T p (fun s ω ↦ v s ω - w s ω) +
        processNorm P T p (fun s ω ↦ w s ω - z s ω) := by
  linarith [processNorm_sub_le_two hp hu hv hz, processNorm_sub_le_two hp hv hw hz]

theorem processNorm_sub_eq_zero_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {T : ℝ≥0} {p : ℝ} {u v : ℝ≥0 → Ω → E} {f : ℕ → ℝ}
    (hf0 : Tendsto f atTop (𝓝 0)) (hle : ∀ n, processNorm P T p (fun s ω ↦ u s ω - v s ω) ≤ f n) :
    processNorm P T p (fun s ω ↦ u s ω - v s ω) = 0 :=
  le_antisymm (ge_of_tendsto' hf0 hle) (processNorm_nonneg P T p _)

end LimitHelpers

/-! ### Section 4: Global Existence, Scale Compatibility, and Uniqueness -/

section MainEUTheorem

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}
  [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
  (hW : IsNormalCylindricalBrownian ℱ W P)
  (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ}
  {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
  {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
    NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
  (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
  (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
  (hab : a < b) (u₀ : X.space ⟨a, le_rfl, hab.le⟩)

/-- The global Picard limit process $\xi_0$ at scale level `β` (`a < β ≤ b`) in $Z_{\beta, T}^p$,
constructed as the `processNorm P T p`-limit of the Picard iterates $\mathcal{T}^n(u_0)$. -/
noncomputable def picardLimitProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) (p : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    (hab : a < b) (u₀ : X.space ⟨a, le_rfl, hab.le⟩)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) : ℝ≥0 → Ω → X.space β := by
  classical
  exact if h : ∃ u_lim : ℝ≥0 → Ω → X.space β, IsInProcessSpace ℱ P T p (X.space β) u_lim ∧
      Tendsto (fun n ↦ processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n (fun _ _ ↦ u₀) t ω - u_lim t ω))
        atTop (𝓝 0) then
    Classical.choose h else 0

include hW hf hB in
private lemma picardIter_const_mem (hp : 2 ≤ p) {β : Set.Icc a b} (hβ : a < (β : ℝ)) (n : ℕ) :
    IsInProcessSpace ℱ P T p (X.space β)
      (picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
        (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n (fun _ _ ↦ u₀)) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact picardIter_mem_processSpace hW e T hp hf hB u₀ le_rfl
    (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n
    (IsInProcessSpace.const ℱ T (by linarith) u₀)

include hW hf hB in
private lemma exists_picardIter_const_limit (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    ∃ u_lim : ℝ≥0 → Ω → X.space β, IsInProcessSpace ℱ P T p (X.space β) u_lim ∧
      Tendsto (fun n ↦ processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n (fun _ _ ↦ u₀) t ω - u_lim t ω))
        atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  let αStar : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  let ζ₀ : ℝ≥0 → Ω → X.space αStar := fun _ _ ↦ u₀
  let u_iter (k : ℕ) :=
    picardIter ℱ P W e T f B u₀ le_rfl (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) k ζ₀
  let α : Set.Icc a b := ⟨(a + (β : ℝ)) / 2, by constructor <;> linarith [β.2.2]⟩
  have hαStar : αStar < α := by change (αStar : ℝ) < (α : ℝ); dsimp only [αStar, α]; linarith
  have hαβ : α < β := by change (α : ℝ) < (β : ℝ); dsimp only [α]; linarith
  let C₀ : ℝ := processNorm P T p (fun s ω ↦
    X.embed hαStar.le (ζ₀ s ω) - picardMap ℱ P W e T f B u₀ hαStar.le hαStar ζ₀ s ω)
  have ht_nn : 0 ≤ (picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p) := Real.rpow_nonneg
    (mul_nonneg (picardLipConst_nonneg hp1 (le_trans hf.L_pos.le (le_max_left _ _)) T.2) T.2) _
  refine exists_tendsto_processNorm_of_cauchy hp1
    (picardIter_const_mem hW e T hf hB hab u₀ hp hβ) fun ε hε ↦ ?_
  have hC₀_nn : 0 ≤ C₀ := processNorm_nonneg P T p _
  have hδ_pos : 0 < ε / (C₀ + 1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := exists_forall_sum_Icc_ovsyannikovTerm_lt ht_nn hp0 (sub_pos.mpr hαβ) hpq hδ_pos
  have hle_ε : ∀ m n, N ≤ m → m ≤ n →
      processNorm P T p (fun t ω ↦ u_iter m t ω - u_iter n t ω) < ε := fun m n hm hmn ↦
    calc processNorm P T p _
        ≤ C₀ * ∑ k ∈ Finset.Icc m n, ovsyannikovTerm p
            ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p)) ((β : ℝ) - (α : ℝ)) (1 / q) k :=
          picardIter_norm_sub_le_sum_Icc hW e T hp hf hB u₀ le_rfl hαStar hαβ hmn
            (IsInProcessSpace.const ℱ T hp0 u₀)
      _ ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left (hN m hm n).le hC₀_nn
      _ < (C₀ + 1) * (ε / (C₀ + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ_pos
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hle_ε m n hm hmn
  · rw [processNorm_sub_symm]; exact hle_ε n m hn hnm

include hW hf hB in
private lemma picardLimitProcess_spec (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    IsInProcessSpace ℱ P T p (X.space β) (picardLimitProcess ℱ P W e T p f B hab u₀ hβ) ∧
      Tendsto (fun n ↦ processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n (fun _ _ ↦ u₀) t ω -
          picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω)) atTop (𝓝 0) := by
  have hex := exists_picardIter_const_limit hW e T hf hB hab u₀ hp hpq hβ
  rw [picardLimitProcess, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex

include hW hf hB in
/-- Membership of `picardLimitProcess` in the process space $Z_{\beta, T}^p$ (`2 ≤ p < q`). -/
theorem picardLimitProcess_mem_processSpace (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    IsInProcessSpace ℱ P T p (X.space β) (picardLimitProcess ℱ P W e T p f B hab u₀ hβ) :=
  (picardLimitProcess_spec hW e T hf hB hab u₀ hp hpq hβ).1

include hW hf hB in
/-- Convergence of the Picard iterates $\mathcal{T}^n(u_0)$ to `picardLimitProcess` in
$Z_{\beta, T}^p$ (`2 ≤ p < q`). -/
theorem tendsto_picardIter_const_picardLimitProcess (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    Tendsto (fun n ↦ processNorm P T p (fun t ω ↦
      picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
        (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n (fun _ _ ↦ u₀) t ω -
        picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω)) atTop (𝓝 0) :=
  (picardLimitProcess_spec hW e T hf hB hab u₀ hp hpq hβ).2

include hW hf hB in
/-- Convergence from an arbitrary initial process `ξ ∈ Z_{a, T}^p`: for any `ξ ∈ Z_{a, T}^p`
and any `β ∈ (a, b]`, $\lim_{n \to \infty} \mathcal{T}^n(\xi) = \xi_0$ in $Z_{\beta, T}^p$
(`2 ≤ p < q`). -/
theorem tendsto_picardIter_picardLimitProcess (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) {ξ : ℝ≥0 → Ω → X.space ⟨a, le_rfl, hab.le⟩}
    (hξ : IsInProcessSpace ℱ P T p (X.space ⟨a, le_rfl, hab.le⟩) ξ) :
    Tendsto (fun n ↦ processNorm P T p (fun t ω ↦
      picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
        (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ξ t ω -
        picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hq : 0 < q := hp0.trans hpq
  let αStar : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  let ζ₀ : ℝ≥0 → Ω → X.space αStar := fun _ _ ↦ u₀
  have hζ₀ := IsInProcessSpace.const (P := P) ℱ T hp0 u₀
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have ht_nn : 0 ≤ (picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p) :=
    Real.rpow_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2) _
  have hε_pos : 0 < (β : ℝ) - (αStar : ℝ) := sub_pos.mpr hβ
  have hterm0 := (tendsto_ovsyannikovTerm_zero_of_nonneg ht_nn hp0 hε_pos
    (one_div_nonneg.mpr hq.le) (one_div_lt_one_div_of_lt hp0 hpq)).mul_const
    (processNorm P T p (fun s ω ↦ ξ s ω - ζ₀ s ω))
  have hlim_sum : Tendsto (fun n ↦
      ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - (αStar : ℝ)) (1 / q) n *
        processNorm P T p (fun s ω ↦ ξ s ω - ζ₀ s ω) +
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : αStar ≤ _)
          (hβ : αStar < β) n (fun _ _ ↦ u₀) t ω -
          picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      hterm0.add (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hβ)
  dsimp only [ζ₀] at hlim_sum
  refine squeeze_zero (fun _ ↦ processNorm_nonneg P T p _) (fun n ↦ ?_) hlim_sum
  have htri := processNorm_sub_le_two hp1
    (picardIter_mem_processSpace hW e T hp hf hB u₀ (le_rfl : αStar ≤ _)
      (hβ : αStar < β) n hξ)
    (picardIter_const_mem hW e T hf hB hab u₀ hp hβ n)
    (picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hβ)
  have h1p := processNorm_le_ovsyannikovTerm_mul hp0
    (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2) hε_pos.le (processNorm_nonneg P T p _) n
    (picardIter_norm_sub_rpow_le hW e T hp hf hB u₀ (le_rfl : αStar ≤ _)
      (hβ : αStar < β) n hξ hζ₀)
  exact htri.trans (add_le_add_left h1p _)

include hW hf hB in
/-- **Scale compatibility of `picardLimitProcess`**: for `a < α ≤ β ≤ b`, embedding
`picardLimitProcess ... hα` into `X.space β` agrees almost everywhere at each `t ≤ T` with
`picardLimitProcess ... hβ`. -/
theorem picardLimitProcess_embed_ae (hp : 2 ≤ p) (hpq : p < q)
    {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α ≤ β) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, X.embed hαβ (picardLimitProcess ℱ P W e T p f B hab u₀ hα t ω) =
      picardLimitProcess ℱ P W e T p f B hab u₀ (lt_of_lt_of_le hα hαβ) t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  let hβ : a < (β : ℝ) := lt_of_lt_of_le hα hαβ
  let ξ_α := picardLimitProcess ℱ P W e T p f B hab u₀ hα
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_α := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hα
  have hξ_β := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hβ
  let ζ₀ : ℝ≥0 → Ω → X.space ⟨a, le_rfl, hab.le⟩ := fun _ _ ↦ u₀
  have hlim_add : Tendsto (fun n ↦
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) n ζ₀ t ω - ξ_α t ω) +
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀ t ω - ξ_β t ω)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hα).add
        (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hβ)
  refine (processNorm_sub_eq_zero_iff hp1 (hξ_α.embed_hilbert hαβ hp0) hξ_β).mp
    (processNorm_sub_eq_zero_of_tendsto hlim_add fun n ↦ ?_) t ht
  let u_nα := picardIter ℱ P W e T f B u₀ le_rfl
    (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) n ζ₀
  let u_nβ := picardIter ℱ P W e T f B u₀ le_rfl
    (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀
  have hu_nα := picardIter_const_mem hW e T hf hB hab u₀ hp hα n
  have hu_nβ := picardIter_const_mem hW e T hf hB hab u₀ hp hβ n
  have h1 : processNorm P T p (fun s ω ↦ X.embed hαβ (ξ_α s ω) - X.embed hαβ (u_nα s ω)) ≤
      processNorm P T p (fun r ω' ↦ u_nα r ω' - ξ_α r ω') := by
    rw [processNorm_sub_symm P T p (fun s ω ↦ X.embed hαβ (ξ_α s ω))
      (fun s ω ↦ X.embed hαβ (u_nα s ω))]
    let d : ℝ≥0 → Ω → X.toBanachScale.space α := fun s ω ↦ u_nα s ω - ξ_α s ω
    have hd : IsInProcessSpace ℱ P T p (X.toBanachScale.space α) d := hu_nα.sub hp1 hξ_α
    have heq : (fun s ω ↦ X.embed hαβ (u_nα s ω) - X.embed hαβ (ξ_α s ω)) =
        embedProcess X.toBanachScale hαβ d := by
      ext s ω; rw [embedProcess_def, X.toBanachScale_embed, ← map_sub]; rfl
    rw [heq]
    exact processNorm_embed_le (B := X.toBanachScale) hαβ hp0 hd
  have h2 :
      processNorm P T p (fun s ω ↦ X.embed hαβ (u_nα s ω) - u_nβ s ω) = 0 :=
    (processNorm_sub_eq_zero_iff hp1 (hu_nα.embed_hilbert hαβ hp0) hu_nβ).mpr fun s hs ↦
      picardIter_embed_ae hW e T hp hf hB u₀ le_rfl
        (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) hαβ n
        (IsInProcessSpace.const (P := P) ℱ T hp0 u₀) hs
  have htri3 := processNorm_sub_le_three hp1 (hξ_α.embed_hilbert hαβ hp0)
    (hu_nα.embed_hilbert hαβ hp0) hu_nβ hξ_β
  dsimp only [ζ₀, u_nα, u_nβ, ξ_α, ξ_β] at hlim_add h1 h2 htri3 ⊢
  linarith [htri3]

include hW hf hB in
/-- Scale-intersection element in $\underline{Z}_T^p$ packaging `picardLimitProcess` across all
`α ∈ (a, b]` as an element of
`ScaleIntersection (processBanachScale ℱ P T p (one_le_two.trans hp) X)`. -/
noncomputable def picardLimitScaleIntersection (hp : 2 ≤ p) (hpq : p < q)
    [IsProbabilityMeasure P] :
    ScaleIntersection (processBanachScale ℱ P T p (one_le_two.trans hp) X) :=
  ⟨fun α hα ↦ SeparationQuotient.mk ⟨picardLimitProcess ℱ P W e T p f B hab u₀ hα,
      picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hα⟩,
    fun {α β} hα _ hαβ ↦ by
      dsimp only
      rw [processBanachScale_embed]
      change embedProcessBanachCLM ℱ P T p (one_le_two.trans hp) (X.embed hαβ)
          (X.norm_embed_le hαβ) (SeparationQuotient.mk _) = SeparationQuotient.mk _
      rw [embedProcessBanachCLM_mk, ProcessBanachSpace.mk_eq_mk_iff]
      exact fun t ht ↦ picardLimitProcess_embed_ae hW e T hf hB hab u₀ hp hpq hα hαβ ht⟩

include hW hf hB in
/-- Fixed-point property in $Z_{\beta, T}^p$: for any `a < α < β ≤ b` and `t ≤ T`,
$\mathcal{T}(\xi_{0,\alpha})(t) = \xi_{0,\beta}(t)$ almost everywhere. -/
theorem picardMap_picardLimitProcess_ae (hp : 2 ≤ p) (hpq : p < q)
    {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, picardMap ℱ P W e T f B u₀ β.2.1 hαβ
        (picardLimitProcess ℱ P W e T p f B hab u₀ hα) t ω =
      picardLimitProcess ℱ P W e T p f B hab u₀ (lt_trans hα hαβ) t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  let hβ : a < (β : ℝ) := lt_trans hα hαβ
  let ξ_α := picardLimitProcess ℱ P W e T p f B hab u₀ hα
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_α := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hα
  have hξ_β := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hβ
  let ζ₀ : ℝ≥0 → Ω → X.space ⟨a, le_rfl, hab.le⟩ := fun _ _ ↦ u₀
  let C_lip : ℝ := (picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p) /
    ((β : ℝ) - (α : ℝ)) ^ (1 / q)
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hClip_nn : 0 ≤ C_lip := div_nonneg (Real.rpow_nonneg (mul_nonneg
    (picardLipConst_nonneg hp1 (le_trans hf.L_pos.le (le_max_left Lf LB)) T.2) T.2) _)
    (Real.rpow_nonneg hβα.le _)
  have h1_lim :=
    (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hα).const_mul C_lip
  have h2_lim :=
    (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hβ).comp
      (tendsto_add_atTop_nat 1)
  dsimp only [Function.comp_def] at h2_lim
  have hlim_sum : Tendsto (fun n ↦
      C_lip * processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) n ζ₀ t ω - ξ_α t ω) +
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) (n + 1) ζ₀ t ω - ξ_β t ω))
    atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using h1_lim.add h2_lim
  refine (processNorm_sub_eq_zero_iff hp1
    (picardMap_mem_processSpace hW e T hp hf hB u₀ β.2.1 hαβ hξ_α) hξ_β).mp
    (processNorm_sub_eq_zero_of_tendsto hlim_sum fun n ↦ ?_) t ht
  let u_nα := picardIter ℱ P W e T f B u₀ le_rfl
    (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) n ζ₀
  let u_n1β := picardIter ℱ P W e T f B u₀ le_rfl
    (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) (n + 1) ζ₀
  have hu_nα := picardIter_const_mem hW e T hf hB hab u₀ hp hα n
  have hu_n1β := picardIter_const_mem hW e T hf hB hab u₀ hp hβ (n + 1)
  have h1 : processNorm P T p (fun s ω ↦ picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω -
      picardMap ℱ P W e T f B u₀ β.2.1 hαβ u_nα s ω) ≤
      C_lip * processNorm P T p (fun s ω ↦ u_nα s ω - ξ_α s ω) := by
    rw [processNorm_sub_symm P T p
      (fun s ω ↦ picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω)
      (fun s ω ↦ picardMap ℱ P W e T f B u₀ β.2.1 hαβ u_nα s ω)]
    exact picardMap_norm_sub_le hW e T hp hf hB u₀ β.2.1 hαβ hu_nα hξ_α
  have h2 : processNorm P T p
      (fun s ω ↦ picardMap ℱ P W e T f B u₀ β.2.1 hαβ u_nα s ω - u_n1β s ω) = 0 :=
    (processNorm_sub_eq_zero_iff hp1
      (picardMap_mem_processSpace hW e T hp hf hB u₀ β.2.1 hαβ hu_nα) hu_n1β).mpr fun s hs ↦
      (picardIter_succ_right_ae hW e T hp hf hB u₀ le_rfl
        (hα : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < α) hαβ n
        (IsInProcessSpace.const (P := P) ℱ T hp0 u₀) hs).mono fun _ hω ↦ hω.symm
  linarith [processNorm_sub_le_three hp1
    (picardMap_mem_processSpace hW e T hp hf hB u₀ β.2.1 hαβ hξ_α)
    (picardMap_mem_processSpace hW e T hp hf hB u₀ β.2.1 hαβ hu_nα) hu_n1β hξ_β]

include hW hf hB in
/-- Fixed-point equation in `processBanachScale`: `picardBanachMap` maps the `α`-component of
`picardLimitScaleIntersection` to its `β`-component for every `a < α < β ≤ b`. -/
theorem picardBanachMap_picardLimitScaleIntersection (hp : 2 ≤ p) (hpq : p < q)
    [IsProbabilityMeasure P]
    {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) :
    picardBanachMap hW e T hp hf hB u₀ β.2.1 hαβ
        ((picardLimitScaleIntersection hW e T hf hB hab u₀ hp hpq).1 α hα) =
      (picardLimitScaleIntersection hW e T hf hB hab u₀ hp hpq).1 β (lt_trans hα hαβ) := by
  dsimp only [picardLimitScaleIntersection]
  rw [picardBanachMap_mk, ProcessBanachSpace.mk_eq_mk_iff]
  exact fun t ht ↦ picardMap_picardLimitProcess_ae hW e T hf hB hab u₀ hp hpq hα hαβ ht

include hW hf hB in
private lemma picardIter_fixed_point_ae (hp : 2 ≤ p)
    {η : ∀ β : Set.Icc a b, a < (β : ℝ) → ℝ≥0 → Ω → X.space β}
    (hη_mem : ∀ (β : Set.Icc a b) (hβ : a < (β : ℝ)),
      IsInProcessSpace ℱ P T p (X.space β) (η β hβ))
    (hη_embed : ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α ≤ β) {t : ℝ≥0},
      t ≤ T → ∀ᵐ ω ∂P, X.embed hαβ (η α hα t ω) = η β (lt_of_lt_of_le hα hαβ) t ω)
    (hη_fix : ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) {t : ℝ≥0},
      t ≤ T → ∀ᵐ ω ∂P, picardMap ℱ P W e T f B u₀ β.2.1 hαβ (η α hα) t ω =
        η β (lt_trans hα hαβ) t ω) (n : ℕ) :
    ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) {t : ℝ≥0},
      t ≤ T → ∀ᵐ ω ∂P,
        picardIter ℱ P W e T f B u₀ α.2.1 hαβ n (η α hα) t ω = η β (lt_trans hα hαβ) t ω := by
  induction n with
  | zero =>
    intro α β hα hαβ t ht
    simpa only [picardIter_zero] using hη_embed hα hαβ.le ht
  | succ m ih =>
    intro α β hα hαβ t ht
    have hαβ' : (α : ℝ) < (β : ℝ) := hαβ
    let δ : Set.Icc a b := ⟨((α : ℝ) + (β : ℝ)) / 2, by constructor <;> linarith [α.2.1, β.2.2]⟩
    have hαδ : α < δ := by change (α : ℝ) < (δ : ℝ); dsimp only [δ]; linarith
    have hδβ : δ < β := by change (δ : ℝ) < (β : ℝ); dsimp only [δ]; linarith
    filter_upwards [picardIter_succ_right_ae hW e T hp hf hB u₀ α.2.1 hαδ hδβ m (hη_mem α hα) ht,
      picardMap_embed_ae hW e T hp hf hB u₀ β.2.1 le_rfl hδβ
        (picardIter_mem_processSpace hW e T hp hf hB u₀ α.2.1 hαδ m (hη_mem α hα))
        (hη_mem δ (lt_trans hα hαδ))
        (fun s hs ↦ by
          have h := ih hα hαδ hs
          simpa only [X.embed_refl, ContinuousLinearMap.id_apply] using h) ht,
      hη_fix (lt_trans hα hαδ) hδβ ht] with ω h1 h2 h3
    exact h1.trans (h2.trans h3)

include hW hf hB in
/-- Uniqueness in the scale intersection $\underline{Z}$: any scale-compatible family `η` of
processes in $Z_{\beta, T}^p$ (`2 ≤ p < q`) solving the fixed-point equation
$\mathcal{T}(\eta_\alpha)(t) = \eta_\beta(t)$ a.e. agrees almost everywhere at every `t ≤ T`
with `picardLimitProcess`. -/
theorem picardLimitProcess_unique (hp : 2 ≤ p) (hpq : p < q)
    {η : ∀ β : Set.Icc a b, a < (β : ℝ) → ℝ≥0 → Ω → X.space β}
    (hη_mem : ∀ (β : Set.Icc a b) (hβ : a < (β : ℝ)),
      IsInProcessSpace ℱ P T p (X.space β) (η β hβ))
    (hη_embed : ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α ≤ β) {t : ℝ≥0},
      t ≤ T → ∀ᵐ ω ∂P, X.embed hαβ (η α hα t ω) = η β (lt_of_lt_of_le hα hαβ) t ω)
    (hη_fix : ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) {t : ℝ≥0},
      t ≤ T → ∀ᵐ ω ∂P, picardMap ℱ P W e T f B u₀ β.2.1 hαβ (η α hα) t ω =
        η β (lt_trans hα hαβ) t ω)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, η β hβ t ω = picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hq : 0 < q := hp0.trans hpq
  let α : Set.Icc a b := ⟨(a + (β : ℝ)) / 2, by constructor <;> linarith [β.2.2]⟩
  have hα : a < (α : ℝ) := by dsimp only [α]; linarith
  have hαβ : α < β := by change (α : ℝ) < (β : ℝ); dsimp only [α]; linarith
  let ζ₀ : ℝ≥0 → Ω → X.space ⟨a, le_rfl, hab.le⟩ := fun _ _ ↦ u₀
  let ζ_α : ℝ≥0 → Ω → X.space α := fun _ _ ↦ X.embed α.2.1 u₀
  have hζ₀ := IsInProcessSpace.const (P := P) ℱ T hp0 u₀
  have hζ_α := IsInProcessSpace.const (P := P) ℱ T hp0 (X.embed α.2.1 u₀)
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_β := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hβ
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have ht_nn : 0 ≤ (picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p) :=
    Real.rpow_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2) _
  have hε_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hterm0 := (tendsto_ovsyannikovTerm_zero_of_nonneg ht_nn hp0 hε_pos
    (one_div_nonneg.mpr hq.le) (one_div_lt_one_div_of_lt hp0 hpq)).mul_const
    (processNorm P T p (fun s ω ↦ η α hα s ω - ζ_α s ω))
  have hiter_eq : ∀ (n : ℕ) {γ : Set.Icc a b} (hαγ : α < γ) {s : ℝ≥0}, s ≤ T → ∀ᵐ ω ∂P,
      picardIter ℱ P W e T f B u₀ α.2.1 hαγ n ζ_α s ω =
        picardIter ℱ P W e T f B u₀ le_rfl (lt_of_le_of_lt α.2.1 hαγ) n ζ₀ s ω := by
    intro n; induction n with
    | zero =>
      intro γ hαγ s _
      exact Eventually.of_forall fun ω ↦ by
        simp only [picardIter_zero, ζ_α, ζ₀, ← ContinuousLinearMap.comp_apply, X.embed_comp]
    | succ m ih =>
      intro γ hαγ s hs
      have hαγ' : (α : ℝ) < (γ : ℝ) := hαγ
      let δ : Set.Icc a b := ⟨((α : ℝ) + (γ : ℝ)) / 2, by constructor <;> linarith [α.2.1, γ.2.2]⟩
      have hαδ : α < δ := by change (α : ℝ) < (δ : ℝ); dsimp only [δ]; linarith
      have hδγ : δ < γ := by change (δ : ℝ) < (γ : ℝ); dsimp only [δ]; linarith
      have hδ : a < (δ : ℝ) := lt_trans hα hαδ
      filter_upwards [picardIter_succ_right_ae hW e T hp hf hB u₀ α.2.1 hαδ hδγ m hζ_α hs,
        picardIter_succ_right_ae hW e T hp hf hB u₀ le_rfl
          (hδ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < δ) hδγ m hζ₀ hs,
        picardMap_embed_ae hW e T hp hf hB u₀ γ.2.1 le_rfl hδγ
          (picardIter_mem_processSpace hW e T hp hf hB u₀ α.2.1 hαδ m hζ_α)
          (picardIter_const_mem hW e T hf hB hab u₀ hp hδ m)
          (fun r hr ↦ by
            have h := ih hαδ hr
            simpa only [X.embed_refl, ContinuousLinearMap.id_apply] using h) hs]
          with ω h1 h2 h3
      exact h1.trans (h3.trans h2.symm)
  have hlim_sum : Tendsto (fun n ↦
      ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - (α : ℝ)) (1 / q) n *
        processNorm P T p (fun s ω ↦ η α hα s ω - ζ_α s ω) +
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀ t ω - ξ_β t ω)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      hterm0.add (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hβ)
  dsimp only [ζ_α] at hlim_sum
  refine (processNorm_sub_eq_zero_iff hp1 (hη_mem β hβ) hξ_β).mp
    (processNorm_sub_eq_zero_of_tendsto hlim_sum fun n ↦ ?_) t ht
  let u_nη := picardIter ℱ P W e T f B u₀ α.2.1 hαβ n (η α hα)
  let u_nζ := picardIter ℱ P W e T f B u₀ α.2.1 hαβ n ζ_α
  let u_n0 := picardIter ℱ P W e T f B u₀ le_rfl
    (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀
  have hu_nη := picardIter_mem_processSpace hW e T hp hf hB u₀ α.2.1 hαβ n (hη_mem α hα)
  have hu_nζ := picardIter_mem_processSpace hW e T hp hf hB u₀ α.2.1 hαβ n hζ_α
  have hu_n0 := picardIter_const_mem hW e T hf hB hab u₀ hp hβ n
  have h1 : processNorm P T p (fun s ω ↦ η β hβ s ω - u_nη s ω) = 0 :=
    (processNorm_sub_eq_zero_iff hp1 (hη_mem β hβ) hu_nη).mpr fun s hs ↦
      (picardIter_fixed_point_ae hW e T hf hB hab u₀ hp hη_mem hη_embed hη_fix n hα hαβ hs).mono
        fun _ hω ↦ hω.symm
  have h2 := processNorm_le_ovsyannikovTerm_mul hp0
    (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2) hε_pos.le (processNorm_nonneg P T p _) n
    (picardIter_norm_sub_rpow_le hW e T hp hf hB u₀ α.2.1 hαβ n (hη_mem α hα) hζ_α)
  have h3 : processNorm P T p (fun s ω ↦ u_nζ s ω - u_n0 s ω) = 0 :=
    (processNorm_sub_eq_zero_iff hp1 hu_nζ hu_n0).mpr fun s hs ↦ hiter_eq n hαβ hs
  calc processNorm P T p (fun s ω ↦ η β hβ s ω - ξ_β s ω)
      ≤ processNorm P T p (fun s ω ↦ η β hβ s ω - u_nη s ω) +
          processNorm P T p (fun s ω ↦ u_nη s ω - ξ_β s ω) :=
        processNorm_sub_le_two hp1 (hη_mem β hβ) hu_nη hξ_β
    _ = processNorm P T p (fun s ω ↦ u_nη s ω - ξ_β s ω) := by rw [h1, zero_add]
    _ ≤ processNorm P T p (fun s ω ↦ u_nη s ω - u_nζ s ω) +
          processNorm P T p (fun s ω ↦ u_nζ s ω - u_n0 s ω) +
          processNorm P T p (fun s ω ↦ u_n0 s ω - ξ_β s ω) :=
        processNorm_sub_le_three hp1 hu_nη hu_nζ hu_n0 hξ_β
    _ ≤ ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
          ((β : ℝ) - (α : ℝ)) (1 / q) n *
          processNorm P T p (fun s ω ↦ η α hα s ω - ζ_α s ω) +
          processNorm P T p (fun s ω ↦ u_n0 s ω - ξ_β s ω) := by
        rw [h3, add_zero]
        dsimp only [ζ_α]
        exact add_le_add_left h2 _

include hW hf hB in
/-- Uniqueness in `ScaleIntersection`: any fixed-point element
`y : ScaleIntersection (processBanachScale ℱ P T p (one_le_two.trans hp) X)` of `picardBanachMap`
equals `picardLimitScaleIntersection`. -/
theorem picardLimitScaleIntersection_unique (hp : 2 ≤ p) (hpq : p < q)
    [IsProbabilityMeasure P]
    (y : ScaleIntersection (processBanachScale ℱ P T p (one_le_two.trans hp) X))
    (hy : ∀ {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β),
      picardBanachMap hW e T hp hf hB u₀ β.2.1 hαβ (y.1 α hα) = y.1 β (lt_trans hα hαβ)) :
    y = picardLimitScaleIntersection hW e T hf hB hab u₀ hp hpq := by
  classical
  refine Subtype.ext (funext fun α ↦ funext fun hα ↦ ?_)
  let pick : ∀ (β : Set.Icc a b), a < (β : ℝ) →
      ProcessSpace ℱ P T p (one_le_two.trans hp) (X.space β) :=
    fun β hβ ↦ Classical.choose (SeparationQuotient.surjective_mk (y.1 β hβ))
  have hpick : ∀ (β : Set.Icc a b) (hβ : a < (β : ℝ)),
      SeparationQuotient.mk (pick β hβ) = y.1 β hβ :=
    fun β hβ ↦ Classical.choose_spec (SeparationQuotient.surjective_mk (y.1 β hβ))
  rw [← hpick α hα]; dsimp only [picardLimitScaleIntersection]
  refine (ProcessBanachSpace.mk_eq_mk_iff _ _).mpr fun t ht ↦
    picardLimitProcess_unique hW e T hf hB hab u₀ hp hpq
      (fun β hβ ↦ (pick β hβ).2) ?_ ?_ hα ht
  · intro α' β' hα' hα'β' s hs
    have hc := y.2 hα' (lt_of_lt_of_le hα' hα'β') hα'β'
    rw [← hpick α' hα', ← hpick β' (lt_of_lt_of_le hα' hα'β'), processBanachScale_embed] at hc
    change embedProcessBanachCLM ℱ P T p (one_le_two.trans hp) (X.embed hα'β')
        (X.norm_embed_le hα'β') (SeparationQuotient.mk (pick α' hα')) =
      SeparationQuotient.mk (pick β' (lt_of_lt_of_le hα' hα'β')) at hc
    rw [embedProcessBanachCLM_mk, ProcessBanachSpace.mk_eq_mk_iff] at hc
    exact hc s hs
  · intro α' β' hα' hα'β' s hs
    have hf' := hy hα' hα'β'
    rw [← hpick α' hα', ← hpick β' (lt_trans hα' hα'β'),
      picardBanachMap_mk, ProcessBanachSpace.mk_eq_mk_iff] at hf'
    exact hf' s hs

include hW hf hB in
/-- **Exponent consistency of `picardLimitProcess`**: for `2 ≤ p₁ ≤ p₂ < q`, `a < β ≤ b`, and
`t ≤ T`, the `p₂`-limit process and the `p₁`-limit process agree almost everywhere at time `t`. -/
theorem picardLimitProcess_ae_eq_of_le {p₁ p₂ : ℝ}
    (hp₁ : 2 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂q : p₂ < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, picardLimitProcess ℱ P W e T p₂ f B hab u₀ hβ t ω =
      picardLimitProcess ℱ P W e T p₁ f B hab u₀ hβ t ω := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp₁0, hp₁1⟩ : 0 < p₁ ∧ 1 ≤ p₁ := ⟨by linarith, by linarith⟩
  have hp₂ : 2 ≤ p₂ := le_trans hp₁ hp₁₂
  let ξ₂ := picardLimitProcess ℱ P W e T p₂ f B hab u₀ hβ
  let ξ₁ := picardLimitProcess ℱ P W e T p₁ f B hab u₀ hβ
  have hξ₂_mem := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp₂ hp₂q hβ
  have hξ₁_mem := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp₁
    (lt_of_le_of_lt hp₁₂ hp₂q) hβ
  have hξ₂_p₁ := (isInProcessSpace_mono_exponent hp₁0 hp₁₂ hξ₂_mem).1
  let ζ₀ : ℝ≥0 → Ω → X.space ⟨a, le_rfl, hab.le⟩ := fun _ _ ↦ u₀
  have hlim_sum : Tendsto (fun n ↦
      processNorm P T p₂ (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀ t ω - ξ₂ t ω) +
      processNorm P T p₁ (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (le_rfl : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) ≤ _)
          (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀ t ω - ξ₁ t ω)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp₂ hp₂q hβ).add
        (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp₁
          (lt_of_le_of_lt hp₁₂ hp₂q) hβ)
  refine (processNorm_sub_eq_zero_iff hp₁1 hξ₂_p₁ hξ₁_mem).mp
    (processNorm_sub_eq_zero_of_tendsto hlim_sum fun n ↦ ?_) t ht
  let u_n := picardIter ℱ P W e T f B u₀ le_rfl
    (hβ : (⟨a, le_rfl, hab.le⟩ : Set.Icc a b) < β) n ζ₀
  have hu_n₂ := picardIter_const_mem hW e T hf hB hab u₀ hp₂ hβ n
  have h1 : processNorm P T p₁ (fun s ω ↦ ξ₂ s ω - u_n s ω) ≤
      processNorm P T p₂ (fun s ω ↦ u_n s ω - ξ₂ s ω) := by
    rw [processNorm_sub_symm]
    exact (isInProcessSpace_mono_exponent hp₁0 hp₁₂ (hu_n₂.sub (by linarith) hξ₂_mem)).2
  linarith [processNorm_sub_le_two hp₁1 hξ₂_p₁
    (isInProcessSpace_mono_exponent hp₁0 hp₁₂ hu_n₂).1 hξ₁_mem]

end MainEUTheorem

end Papers.arxiv_2107_11875

end
