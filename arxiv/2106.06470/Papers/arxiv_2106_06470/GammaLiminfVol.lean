module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
import PaperLib.Analysis.Sobolev.IntervalFlatNorm
import PaperLib.Analysis.Sobolev.IntervalNegSobolev
import PaperLib.MeasureTheory.Measure.RadonDecomposition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_2106_06470.Compactness
import Papers.arxiv_2106_06470.GammaLiminfCutoff
import Papers.arxiv_2106_06470.GammaLiminfTrunc
import Papers.arxiv_2106_06470.GammaLiminfVolGrid
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Localized Volume and Cantor Lower Bound on the `Γ`-Lower Limit (`arXiv:2106.06470v2`)

Localized lower bound on the sequential `Γ`-lower limit `seqGammaLiminfOn` over arbitrary open
subsets `A ⊆ (a, b)` for the elastic, density, and Cantor energy terms under `K < ∞`
(Proposition `VPEP`, `main.tex:996–1143`), proved via truncated recovery (`GammaLiminfTrunc`),
piecewise-AC grid modification (`GammaLiminfVolGrid`), weak-`*` lower semicontinuity, and
subinterval cutoff localization (`GammaLiminfCutoff`). Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».volCantor_step1_le_seqGammaLiminf`: global Step 1 inequality with the
  `1 + 3 * maxJump a b u` prefactor (`eq. alstepoo`, `main.tex:1005–1104`).
- `Papers.«arxiv-2106.06470».volCantor_le_seqGammaLiminfOnENNReal`: `ℝ≥0∞`-valued localized volume
  and Cantor lower bound on `seqGammaLiminfOnENNReal` (Proposition `VPEP`, `main.tex:996–1143`).
- `Papers.«arxiv-2106.06470».volCantor_le_seqGammaLiminfOn`: `EReal`-valued localized volume and
  Cantor lower bound on `seqGammaLiminfOn`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Subsection
  `subsec: estimate from below volume part 1d`, Proposition `VPEP` (`main.tex:996–1143`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Measure, Cauchy–Schwarz, and energy-extraction helpers -/

private lemma setIntegral_abs_le_sqrt_mul_l2 {a b C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {ξ : ℝ → ℝ} (hξ : MemLp ξ 2 (volume.restrict (Ioo a b)))
    (hL2 : ∫ z in Ioo a b, ξ z ^ 2 ≤ C₀) {S : Set ℝ} (hS_sub : S ⊆ Ioo a b) :
    ∫ z in S, |ξ z| ≤ Real.sqrt C₀ * Real.sqrt (volume.real S) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hS_sub le_rfl)
  have hξS : MemLp ξ 2 (volume.restrict S) := hξ.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hξS1 : Integrable ξ (volume.restrict S) := hξS.integrable (by norm_num)
  have h_eLp : eLpNorm ξ 1 (volume.restrict S) ≤
      eLpNorm ξ 2 (volume.restrict S) * (volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ)) := by
    simpa [one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hξS.aestronglyMeasurable
  have h1_eq : (∫ z in S, |ξ z|) = (eLpNorm ξ 1 (volume.restrict S)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hξS1.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hξS1.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h2_le : (eLpNorm ξ 2 (volume.restrict S)).toReal ≤ Real.sqrt C₀ := by
    refine (Real.le_sqrt ENNReal.toReal_nonneg hC₀).mpr ?_
    rw [hξS.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, inv_eq_one_div,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (setIntegral_mono_set hξ.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hS_sub)).trans (by simpa only [Real.norm_eq_abs, sq_abs] using hL2)
  have hvol_eq : ((volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ))).toReal =
      Real.sqrt (volume.real S) := by
    have h12 : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, Measure.real, Real.sqrt_eq_rpow]
  rw [h1_eq, ← hvol_eq]
  have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top hξS.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top (volume.restrict S) univ))) h_eLp
  rw [ENNReal.toReal_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right h2_le ENNReal.toReal_nonneg)

private lemma bvCantorPart_radonNorm_le_bvSingularPart {a b : ℝ} (u : ℝ → ℝ) :
    (bvCantorPart a b u).radonNorm ≤ (bvSingularPart a b u).radonNorm := by
  have hms : bvJumpPart a b u ⟂ᵥ bvCantorPart a b u := by
    rw [bvJumpPart_def, bvCantorPart_def]
    exact (SignedMeasure.singularContinuousPart_mutuallySingular_atomicPart
      (derivSignedMeasure a b u) (lebesgueIoo a b)).symm
  rw [bvSingularPart_eq_jump_add_cantor, SignedMeasure.radonNorm_add_of_mutuallySingular hms]
  exact le_add_of_nonneg_left (SignedMeasure.radonNorm_nonneg _)

private lemma nullSingletonClass_bvCantorPart_totalVariation (a b : ℝ) (u : ℝ → ℝ) :
    NullSingletonClass (bvCantorPart a b u).totalVariation := by
  rw [← isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation, bvCantorPart_def,
    SignedMeasure.singularContinuousPart_def]
  exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _

private lemma approxEnergyOnENNReal_Ioo_eq_of_admissible {a b c₀ K ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hε : 0 < ε) {u : L1Ioo a b} {g : ℝ → ℝ} (hu : MemW11Ioo a b u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    approxEnergyOnENNReal a b c₀ K ε u (lebesgueDensityMeasure a b g) (Ioo a b) =
      ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
        ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) := by
  have hnn : 0 ≤ (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
      ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hε.le)
      (integral_nonneg fun x ↦ cohesiveF_nonneg hc₀
        (mul_nonneg hε.le (nonlocalAvg_nonneg _ _ _ _ x))))
  refine EReal.coe_ennreal_injective ?_
  rw [← approxEnergyOn_def, ← approxEnergy_def, approxEnergy_eq_of_admissible hc₀ hε hu hK hg hl2,
    EReal.coe_ennreal_ofReal, max_eq_left hnn]

private lemma ennreal_add_liminf_le_vol (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun n ↦ f n + g n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat,
    ENNReal.iSup_add]
  refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun m₂ ↦ ?_
  exact ((add_le_add (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_left m₁ m₂).trans hk))
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_right m₁ m₂).trans hk))).trans
      (le_iInf₂ fun k hk ↦ add_le_add (iInf₂_le k hk) (iInf₂_le k hk))).trans
        (le_iSup (fun n ↦ ⨅ k ≥ n, (f k + g k)) (max m₁ m₂))

private lemma finset_sum_seqGammaLiminfOnENNReal_le {a b c₀ K : ℝ} {ε : ℕ → ℝ}
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {T : Type*} (F : Finset T) (U : T → Set ℝ)
    (hopen : ∀ x ∈ F, IsOpen (U x)) (hdisj : (F : Set T).PairwiseDisjoint U) :
    ∑ x ∈ F, seqGammaLiminfOnENNReal a b c₀ K ε u γ (U x) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ (⋃ x ∈ F, U x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x₀ s hx₀ ih =>
    have hs_open : ∀ x ∈ s, IsOpen (U x) := fun x hx ↦ hopen x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert hx₀, Finset.set_biUnion_insert]
    exact (add_le_add le_rfl (ih hs_open
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert x₀ s))))).trans
      (seqGammaLiminfOnENNReal_superadditive (isOpen_biUnion hs_open).measurableSet
        (Set.disjoint_iUnion₂_right.mpr fun y hy ↦ hdisj (Finset.mem_insert_self x₀ s)
          (Finset.mem_insert_of_mem hy) (fun heq ↦ hx₀ (heq ▸ hy))))

private lemma exists_ae_subseq_liminf_bound {a b c₀ K : ℝ} {ε : ℕ → ℝ}
    {uSeq : ℕ → L1Ioo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} (hconv : TendstoL1Flat a b uSeq γSeq u γ)
    (hL : liminf (fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo a b)) atTop
      ≠ ⊤) :
    let E : ℕ → ℝ≥0∞ :=
      fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo a b)
    let L : ℝ≥0∞ := liminf E atTop
    let C₀ : ℝ := L.toReal + 1
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ 0 < C₀ ∧ Tendsto (E ∘ φ) atTop (𝓝 L) ∧
      (∀ k, E (φ k) ≤ ENNReal.ofReal C₀) ∧
      (∀ k, IsApproxAdmissible a b K (uSeq (φ k)) (γSeq (φ k))) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        Tendsto (fun k ↦ (uSeq (φ k) : ℝ → ℝ) x) atTop (𝓝 ((u : ℝ → ℝ) x))) ∧
      Tendsto (uSeq ∘ φ) atTop (𝓝 u) ∧
      Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq (φ k))) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
  intro E L C₀
  have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨idx, hidx_lim, hidx_top⟩ := exists_seq_tendsto_liminf (u := E) (f := atTop)
  obtain ⟨ψ, hψ_mono, hι_mono⟩ := strictMono_subseq_of_tendsto_atTop hidx_top
  let ι : ℕ → ℕ := idx ∘ ψ
  have hι_lim : Tendsto (E ∘ ι) atTop (𝓝 L) := hidx_lim.comp hψ_mono.tendsto_atTop
  have hL_lt : L < ENNReal.ofReal C₀ := by
    have hlt : ENNReal.ofReal L.toReal < ENNReal.ofReal C₀ :=
      (ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mpr (by dsimp [C₀]; linarith)
    rwa [ENNReal.ofReal_toReal hL] at hlt
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hι_lim).2 (ENNReal.ofReal C₀) hL_lt)
  let τ : ℕ → ℕ := fun k ↦ ι (k + k₀)
  have hτ_mono : StrictMono τ := hι_mono.comp (fun _ _ h ↦ by omega)
  have hu_τ_l1 : Tendsto (uSeq ∘ τ) atTop (𝓝 u) :=
    ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).1.comp hτ_mono.tendsto_atTop
  have hmeas : TendstoInMeasure (volume.restrict (Ioo a b))
      (fun k ↦ (uSeq (τ k) : ℝ → ℝ)) atTop (u : ℝ → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hu_τ_l1
  obtain ⟨χ, hχ_mono, hχ_ae⟩ := hmeas.exists_seq_tendsto_ae
  let φ : ℕ → ℕ := fun k ↦ τ (χ k)
  have hφ_mono : StrictMono φ := hτ_mono.comp hχ_mono
  have hφ_bd : ∀ k, E (φ k) ≤ ENNReal.ofReal C₀ :=
    fun k ↦ (hk₀ (χ k + k₀) (Nat.le_add_left k₀ (χ k))).le
  have hadm : ∀ k, IsApproxAdmissible a b K (uSeq (φ k)) (γSeq (φ k)) := fun k ↦
    by_contra fun hnot ↦ not_le_of_gt (ENNReal.ofReal_lt_top (r := C₀))
      (by simpa [E, approxEnergyOnENNReal_of_not_admissible hnot] using hφ_bd k)
  exact ⟨φ, hφ_mono, hC₀_pos, hι_lim.comp ((tendsto_add_atTop_nat k₀).comp hχ_mono.tendsto_atTop),
    hφ_bd, hadm, hχ_ae, ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).1.comp hφ_mono.tendsto_atTop,
    ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).2.comp hφ_mono.tendsto_atTop⟩

/-! ### 2. `L²` lower bound and Step 1 global estimate (`eq. alstepoo`) -/

private lemma l2_le_seqGammaLiminf {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ENNReal.ofReal (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo a b) := by
  rw [seqGammaLiminfOnENNReal_def]
  refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun hconv ↦ ?_
  let E : ℕ → ℝ≥0∞ := fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo a b)
  let L : ℝ≥0∞ := liminf E atTop
  change _ ≤ L
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  obtain ⟨φ, hφ_mono, -, hφ_lim, -, hadm, -, hu_l1, hγ_flat⟩ :=
    exists_ae_subseq_liminf_bound hconv hL
  choose g_φ hg_φ hγ_φ hl2_φ using fun k ↦ ((isApproxAdmissible_iff a b K _ _).mp (hadm k)).2.2
  have hw_φ (k : ℕ) : MemW11Ioo a b (uSeq (φ k)) :=
    ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm k)).1
  have hK_φ (k : ℕ) : MemLinftyLe a b K (uSeq (φ k)) :=
    ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm k)).2.1
  have hl2_lim := l2_deriv_sub_le_liminf hab hu hg hγ hl2 hw_φ hg_φ hγ_φ hl2_φ
    (tendsto_lq_of_tendsto_l1_memLinftyLe hK hK_φ hu_l1) hγ_flat
  refine hl2_lim.trans ?_
  dsimp only [L, E] at hφ_lim ⊢
  rw [← hφ_lim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hγ_φ k, approxEnergyOnENNReal_Ioo_eq_of_admissible hc₀ (hε_pos (φ k))
    (hw_φ k) (hK_φ k) (hg_φ k) (hl2_φ k)]
  refine ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ?_)
  exact mul_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le)
    (integral_nonneg fun x ↦ cohesiveF_nonneg hc₀
      (mul_nonneg (hε_pos (φ k)).le (nonlocalAvg_nonneg _ _ _ _ x)))

/-- Global preliminary lower bound with jump-amplitude prefactor `1 + 3 * maxJump a b u`
(`eq. alstepoo`, Proposition `VPEP` Step 1, `main.tex:1005–1104`). -/
theorem volCantor_step1_le_seqGammaLiminf {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
        c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) ≤
      ENNReal.ofReal (1 + 3 * maxJump a b u) *
        seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo a b) := by
  have hmJ_nn : 0 ≤ maxJump a b u := maxJump_nonneg a b u
  rcases eq_or_lt_of_le hc₀ with rfl | hc₀_pos
  · simp only [zero_mul, add_zero]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + 3 * maxJump a b u) := by
      simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ 1 + 3 * maxJump a b u)
    exact (l2_le_seqGammaLiminf hab le_rfl hε_pos hu hK hg hγ hl2).trans
      (le_mul_of_one_le_left bot_le h1)
  have hpref_ne0 : ENNReal.ofReal (1 + 3 * maxJump a b u) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [mul_comm (ENNReal.ofReal (1 + 3 * maxJump a b u)),
    ← ENNReal.div_le_iff hpref_ne0 ENNReal.ofReal_ne_top, seqGammaLiminfOnENNReal_def]
  refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun hconv ↦ ?_
  rw [ENNReal.div_le_iff hpref_ne0 ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal _)]
  let E : ℕ → ℝ≥0∞ := fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo a b)
  let L : ℝ≥0∞ := liminf E atTop
  change _ ≤ ENNReal.ofReal (1 + 3 * maxJump a b u) * L
  by_cases hL : L = ⊤
  · rw [hL, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']; exact le_top
  obtain ⟨φ, hφ_mono, hC₀_pos, hφ_lim, hφ_bd, hadm_φ, hu_ae_φ, hu_l1_φ, hγ_flat_φ⟩ :=
    exists_ae_subseq_liminf_bound hconv hL
  let C₀ : ℝ := L.toReal + 1
  have hε_lim_φ : Tendsto (ε ∘ φ) atTop (𝓝 0) := hε_lim.comp hφ_mono.tendsto_atTop
  obtain ⟨uBar, γBar, uBarRep, gBar, uR, huR_bv, huR_rlim, huR_ae, hadm_bar, hγBar_eq, hgBar_int,
      huBarRep_ae, huBarRep_ac, huBarRep_K, hE_bar_le, -, huBar_lq, -, huBar_linf, hγBar_flat⟩ :=
    exists_truncated_recovery_limsup_maxJump hab hc₀_pos.le (fun k ↦ hε_pos (φ k)) hε_lim_φ
      hu hK hg hγ hl2 hadm_φ hu_ae_φ hu_l1_φ hγ_flat_φ
  have hE_φ_bd : ∀ k, approxEnergy a b c₀ K (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) ≤ (C₀ : EReal) :=
    fun k ↦ by
      rw [approxEnergy_def, approxEnergyOn_def]
      simpa only [EReal.coe_ennreal_ofReal, max_eq_left hC₀_pos.le] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hφ_bd k)
  have hγBar_flat' : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γBar k)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := hγBar_flat ⟨C₀, hE_φ_bd⟩
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (huBarRep_K 0 a ⟨le_rfl, hab.le⟩)
  have hstep_η (η : ℝ) (hη : 0 < η) :
      ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) ≤
        ENNReal.ofReal (1 + 3 * (maxJump a b u + η)) * L := by
    obtain ⟨δ, hδ_pos, -, hδ_osc, -⟩ := exists_bv_oscillation_bound_Ioo hab hu huR_bv huR_rlim
      huR_ae (show 0 < η / 4 by positivity)
    have hev_linf := huBar_linf (η / 4) (by positivity)
    have hev_ε : ∀ᶠ k in atTop, 4 * ε (φ k) < min δ (b - a) :=
      (tendsto_const_nhds.mul hε_lim_φ).eventually (gt_mem_nhds
        (by simpa only [mul_zero] using lt_min hδ_pos (sub_pos.mpr hab)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_linf.and hev_ε)
    let sh : ℕ → ℕ := fun k ↦ k + N₀
    have hsh_atTop : Tendsto sh atTop atTop := tendsto_add_atTop_nat N₀
    have h4ε (k : ℕ) : 4 * ε (φ (sh k)) < b - a :=
      (hN₀ (sh k) (Nat.le_add_left N₀ k)).2.trans_le (min_le_right _ _)
    have hosc_bar (k : ℕ) : ∀ x₁ ∈ Ioo a b, ∀ x₂ ∈ Ioo a b, |x₁ - x₂| < 4 * ε (φ (sh k)) →
        |uBarRep (sh k) x₁ - uBarRep (sh k) x₂| ≤ 3 * (maxJump a b u + η) := by
      intro x₁ hx₁ x₂ hx₂ hdist
      have h_linf := (hN₀ (sh k) (Nat.le_add_left N₀ k)).1.2
      have h_uR := hδ_osc x₁ hx₁ x₂ hx₂ (hdist.trans ((hN₀ (sh k) (Nat.le_add_left N₀ k)).2.trans_le
        (min_le_left _ _)))
      have h1 : |uBarRep (sh k) x₁ - uBarRep (sh k) x₂| ≤
          |uBarRep (sh k) x₁ - uR x₁| + |uR x₁ - uBarRep (sh k) x₂| := abs_sub_le _ _ _
      have h2 : |uR x₁ - uBarRep (sh k) x₂| ≤
          |uR x₁ - uR x₂| + |uR x₂ - uBarRep (sh k) x₂| := abs_sub_le _ _ _
      rw [abs_sub_comm (uR x₂)] at h2
      linarith [h_linf x₁ hx₁, h_linf x₂ hx₂]
    let M : ℝ := 3 * (maxJump a b u + η)
    have hM_nn : 0 ≤ M := by positivity
    have hgrid_sel (k : ℕ) := exists_grid_selection_le_nonlocal hab hc₀_pos
      (hε_pos (φ (sh k))) (hgBar_int (sh k))
    choose x₀ hx₀_sub hx₀_bd using hgrid_sel
    let ε_k (k : ℕ) : ℝ := ε (φ (sh k))
    let G (k : ℕ) : Finset ℝ := gridPts a b (ε_k k) (x₀ k)
    let G' (k : ℕ) : Finset ℝ := smallGridPts a b (ε_k k) (x₀ k) (gBar (sh k))
    let U (k : ℕ) : Set ℝ := ⋃ y ∈ G' k, Ioo (y - ε_k k) (y + ε_k k)
    have hmod (k : ℕ) := exists_gridMod_step hab (hε_pos (φ (sh k))) (h4ε k) hK_nn hM_nn
      (huBarRep_ac (sh k)) (huBarRep_K (sh k)) (hgBar_int (sh k)) (hosc_bar k) (x₀ := x₀ k)
    choose vFun hv_bv hv_onU hv_K hv_ac hv_radon using hmod
    let gTilde (k : ℕ) : ℝ → ℝ := (U k).indicator (gBar (sh k))
    let γTilde (k : ℕ) : SignedMeasure (Ioo a b) :=
      bvSingularPart a b (vFun k) + lebesgueDensityMeasure a b (gTilde k)
    have hw_bar (k : ℕ) : MemW11Ioo a b (uBar (sh k)) :=
      ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm_bar (sh k))).1
    have hK_bar (k : ℕ) : MemLinftyLe a b K (uBar (sh k)) :=
      ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm_bar (sh k))).2.1
    have hl2_bar (k : ℕ) :
        MemLp (fun x ↦ bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) 2
          (volume.restrict (Ioo a b)) := by
      obtain ⟨-, -, g₀, hg₀, hγ₀, hl2₀⟩ :=
        (isApproxAdmissible_iff a b K (uBar (sh k)) (γBar (sh k))).mp (hadm_bar (sh k))
      have hgg₀ : g₀ =ᵐ[volume.restrict (Ioo a b)] gBar (sh k) :=
        ae_eq_of_lebesgueDensityMeasure_eq hg₀ (hgBar_int (sh k))
          (hγ₀.symm.trans (hγBar_eq (sh k)))
      exact hl2₀.ae_eq (hgg₀.mono fun x hx ↦ by dsimp only; rw [hx])
    have hE_bar_C₀ (k : ℕ) :
        approxEnergyOnENNReal a b c₀ K (ε_k k) (uBar (sh k)) (γBar (sh k)) (Ioo a b) ≤
          ENNReal.ofReal C₀ := by
      have he1 : approxEnergy a b c₀ K (ε_k k) (uBar (sh k)) (γBar (sh k)) ≤ (C₀ : EReal) :=
        (hE_bar_le (sh k)).trans (hE_φ_bd (sh k))
      rw [approxEnergy_def, approxEnergyOn_def] at he1
      refine EReal.coe_ennreal_le_coe_ennreal_iff.mp (he1.trans_eq ?_)
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC₀_pos.le]
    have hE_bar_real (k : ℕ) :
        (∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2) +
          (ε_k k)⁻¹ * ∫ x in Ioo a b,
            cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x) ≤ C₀ := by
      have he1 := hE_bar_C₀ k
      rw [hγBar_eq (sh k), approxEnergyOnENNReal_Ioo_eq_of_admissible hc₀_pos.le
        (hε_pos (φ (sh k))) (hw_bar k) (hK_bar k) (hgBar_int (sh k)) (hl2_bar k)] at he1
      exact (ENNReal.ofReal_le_ofReal_iff hC₀_pos.le).mp he1
    have hNL_nn (k : ℕ) : 0 ≤ (ε_k k)⁻¹ * ∫ x in Ioo a b,
        cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x) :=
      mul_nonneg (inv_nonneg.mpr (hε_pos (φ (sh k))).le) (integral_nonneg fun x ↦
        cohesiveF_nonneg hc₀ (mul_nonneg (hε_pos (φ (sh k))).le (nonlocalAvg_nonneg _ _ _ _ x)))
    have hL2_bd (k : ℕ) :
        ∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2 ≤ C₀ := by
      linarith [hE_bar_real k, hNL_nn k]
    have hcard_bd (k : ℕ) :
        (∫ t in U k, |gBar (sh k) t|) + 2 * ((G k \ G' k).card : ℝ) ≤
          c₀⁻¹ * ((ε_k k)⁻¹ * ∫ x in Ioo a b,
            cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x)) := by
      have hsel := hx₀_bd k
      rw [mul_inv, mul_assoc] at hsel
      exact hsel
    have hradon_tilde_bd (k : ℕ) :
        c₀ * (γTilde k).radonNorm ≤
          (1 + M) * ((ε_k k)⁻¹ * ∫ x in Ioo a b,
            cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x)) := by
      have hr1 := hv_radon k
      have hr2 := hcard_bd k
      have h_int_nn : 0 ≤ ∫ t in U k, |gBar (sh k) t| :=
        setIntegral_nonneg (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo)
          fun _ _ ↦ abs_nonneg _
      have h_card_nn : 0 ≤ 2 * ((G k \ G' k).card : ℝ) := by positivity
      have h1 : (γTilde k).radonNorm ≤
          (1 + M) * ((∫ t in U k, |gBar (sh k) t|) + 2 * ((G k \ G' k).card : ℝ)) := by
        calc (γTilde k).radonNorm ≤ M * (2 * ((G k \ G' k).card : ℝ)) +
              ∫ t in U k, |gBar (sh k) t| := hr1
          _ ≤ (1 + M) * ((∫ t in U k, |gBar (sh k) t|) + 2 * ((G k \ G' k).card : ℝ)) := by
              nlinarith
      have h2 := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 1 + M)
      rw [← mul_assoc, mul_comm (1 + M) c₀⁻¹, mul_assoc] at h2
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) hc₀_pos.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hc₀_pos.ne', one_mul])
    have hradon_unif (k : ℕ) : (γTilde k).radonNorm ≤ (1 + M) * C₀ / c₀ := by
      have hnl : (ε_k k)⁻¹ * ∫ x in Ioo a b,
          cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x) ≤ C₀ := by
        have hl2_nn : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith [hE_bar_real k]
      exact (le_div_iff₀' hc₀_pos).mpr
        ((hradon_tilde_bd k).trans (mul_le_mul_of_nonneg_left hnl (by positivity)))
    have hvol_U_bd (k : ℕ) :
        volume.real (Ioo a b \ U k) ≤ 2 * ε_k k * (C₀ / (2 * c₀) + 2) := by
      have hv1 := volume_real_sdiff_biUnion_Ioo_le hab (hε_pos (φ (sh k))) (hx₀_sub k)
      have h_int_nn : 0 ≤ ∫ t in U k, |gBar (sh k) t| :=
        setIntegral_nonneg (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo)
          fun _ _ ↦ abs_nonneg _
      have hnl : (ε_k k)⁻¹ * ∫ x in Ioo a b,
          cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x) ≤ C₀ := by
        have hl2_nn : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith [hE_bar_real k]
      have hcard_le : ((G k \ G' k).card : ℝ) ≤ C₀ / (2 * c₀) := by
        have h2c : 2 * ((G k \ G' k).card : ℝ) ≤ c₀⁻¹ * C₀ :=
          (le_add_of_nonneg_left h_int_nn).trans
            ((hcard_bd k).trans (mul_le_mul_of_nonneg_left hnl (inv_nonneg.mpr hc₀_pos.le)))
        rw [le_div_iff₀ (by positivity : 0 < 2 * c₀)]
        have h2 := mul_le_mul_of_nonneg_left h2c hc₀_pos.le
        rw [← mul_assoc c₀ c₀⁻¹ C₀, mul_inv_cancel₀ hc₀_pos.ne', one_mul] at h2
        linarith
      exact hv1.trans (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg zero_le_two (hε_pos _).le))
    have hvol_U_lim : Tendsto (fun k ↦ volume.real (Ioo a b \ U k)) atTop (𝓝 0) := by
      have h_up : Tendsto (fun k ↦ 2 * ε_k k * (C₀ / (2 * c₀) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (hε_lim_φ.comp hsh_atTop)).mul tendsto_const_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
        (fun _ ↦ measureReal_nonneg) hvol_U_bd
    have hflat_diff (k : ℕ) : flatNormIoo a b (γTilde k - γBar (sh k)) ≤
        Real.sqrt C₀ * Real.sqrt (volume.real (Ioo a b \ U k)) +
          2 * K * volume.real (Ioo a b \ U k) := by
      have hU_meas : MeasurableSet (U k) :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
      have hU_c_meas : MeasurableSet (Ioo a b \ U k) := measurableSet_Ioo.diff hU_meas
      have hg_tilde_int : IntegrableOn (gTilde k) (Ioo a b) volume :=
        (hgBar_int (sh k)).indicator hU_meas
      have huRep_memBV : MemBV volume (iooOpens a b) (uBarRep (sh k)) :=
        (bvDeriv_of_absolutelyContinuousOnInterval hab (huBarRep_ac (sh k))).1
      have h_d_rep : bvDeriv a b (uBarRep (sh k)) =
          lebesgueDensityMeasure a b (bvACDeriv a b (uBar (sh k))) := by
        rw [bvDeriv_congr_ae (huBarRep_ae (sh k)), bvDeriv_eq_add_singularPart,
          (hw_bar k).bvSingularPart_eq_zero, add_zero]
      have h_d_v : bvDeriv a b (vFun k) =
          lebesgueDensityMeasure a b ((U k).indicator (bvACDeriv a b (uBar (sh k)))) +
            bvSingularPart a b (vFun k) := by
        rw [bvDeriv_eq_add_singularPart]
        refine congrArg (· + bvSingularPart a b (vFun k)) (lebesgueDensityMeasure_congr_ae ?_)
        have h_deriv_ae := MemW11Ioo.deriv_ae_eq_bvACDeriv hab (huBarRep_ac (sh k))
          (huBarRep_ae (sh k))
        exact (hv_ac k).trans h_deriv_ae.indicator
      have h_ind_eq (f : ℝ → ℝ) :
          (fun x ↦ f x - (U k).indicator f x) =ᵐ[volume.restrict (Ioo a b)]
            (Ioo a b \ U k).indicator f :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          by_cases hxU : x ∈ U k <;> simp [hx, hxU]
      let ξ_rem : ℝ → ℝ := (Ioo a b \ U k).indicator
        (fun x ↦ gBar (sh k) x - bvACDeriv a b (uBar (sh k)) x)
      have hξ_rem_int : IntegrableOn ξ_rem (Ioo a b) volume :=
        ((hgBar_int (sh k)).sub (integrableOn_bvACDeriv a b _)).indicator hU_c_meas
      have hdecomp : γBar (sh k) - γTilde k =
          lebesgueDensityMeasure a b ξ_rem + bvDeriv a b (uBarRep (sh k) - vFun k) := by
        have hg_sub : lebesgueDensityMeasure a b (gBar (sh k)) -
            lebesgueDensityMeasure a b (gTilde k) =
            lebesgueDensityMeasure a b ((Ioo a b \ U k).indicator (gBar (sh k))) := by
          rw [← lebesgueDensityMeasure_sub (hgBar_int (sh k)) hg_tilde_int]
          exact lebesgueDensityMeasure_congr_ae (h_ind_eq (gBar (sh k)))
        have hu_sub : lebesgueDensityMeasure a b (bvACDeriv a b (uBar (sh k))) -
            lebesgueDensityMeasure a b ((U k).indicator (bvACDeriv a b (uBar (sh k)))) =
            lebesgueDensityMeasure a b
              ((Ioo a b \ U k).indicator (bvACDeriv a b (uBar (sh k)))) := by
          rw [← lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b _)
            ((integrableOn_bvACDeriv a b _).indicator hU_meas)]
          exact lebesgueDensityMeasure_congr_ae (h_ind_eq _)
        have hξ_sub : lebesgueDensityMeasure a b ξ_rem =
            lebesgueDensityMeasure a b ((Ioo a b \ U k).indicator (gBar (sh k))) -
              lebesgueDensityMeasure a b
                ((Ioo a b \ U k).indicator (bvACDeriv a b (uBar (sh k)))) := by
          rw [← lebesgueDensityMeasure_sub ((hgBar_int (sh k)).indicator hU_c_meas)
            ((integrableOn_bvACDeriv a b _).indicator hU_c_meas)]
          exact lebesgueDensityMeasure_congr_ae <| Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Ioo a b \ U k <;> simp [ξ_rem, hx]
        dsimp only [γTilde]
        rw [bvDeriv_sub huRep_memBV (hv_bv k), h_d_rep, h_d_v, hγBar_eq (sh k), hξ_sub]
        rw [← hu_sub, ← hg_sub]; abel
      rw [← flatNormIoo_neg, neg_sub, hdecomp]
      refine (flatNormIoo_add_le _ _).trans (add_le_add ?_ ?_)
      · have hfn1 : flatNormIoo a b (lebesgueDensityMeasure a b ξ_rem) ≤
            ∫ x in Ioo a b, |ξ_rem x| := by
          simpa only [lebesgueDensityMeasure_def, lebesgueIoo_def] using
            flatNormIoo_withDensityᵥ_le_integral_abs hξ_rem_int
        have hξ_eq : ∫ x in Ioo a b, |ξ_rem x| =
            ∫ x in Ioo a b \ U k, |bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x| := by
          have habs : (fun x ↦ |ξ_rem x|) =
              (Ioo a b \ U k).indicator
                (fun x ↦ |bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x|) := by
            ext x; by_cases hx : x ∈ Ioo a b \ U k <;> simp [ξ_rem, hx, abs_sub_comm]
          rw [habs, setIntegral_indicator hU_c_meas, inter_eq_right.mpr sdiff_subset]
        rw [hξ_eq] at hfn1
        exact hfn1.trans
          (setIntegral_abs_le_sqrt_mul_l2 hC₀_pos.le (hl2_bar k) (hL2_bd k) sdiff_subset)
      · have hfn2 : flatNormIoo a b (bvDeriv a b (uBarRep (sh k) - vFun k)) ≤
            ∫ x in Ioo a b, |(uBarRep (sh k) - vFun k) x| :=
          flatNormIoo_bvDeriv_le_integral_abs (huRep_memBV.sub (hv_bv k))
        have hdiff_ae : (fun x ↦ |(uBarRep (sh k) - vFun k) x|) =ᵐ[volume.restrict (Ioo a b)]
            (Ioo a b \ U k).indicator (fun x ↦ |(uBarRep (sh k) - vFun k) x|) :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
            by_cases hxU : x ∈ U k
            · simp [hxU, hv_onU k x hxU]
            · simp [hx, hxU]
        have hu_sub_v_int : IntegrableOn (fun x ↦ |(uBarRep (sh k) - vFun k) x|) (Ioo a b) volume :=
          (huRep_memBV.integrableOn.sub (hv_bv k).integrableOn).norm
        have hbound_int : ∫ x in Ioo a b \ U k, |(uBarRep (sh k) - vFun k) x| ≤
            2 * K * volume.real (Ioo a b \ U k) := by
          have hfin_c : volume (Ioo a b \ U k) ≠ ⊤ :=
            (measure_lt_top_of_subset sdiff_subset
              (by simp [Real.volume_Ioo] : volume (Ioo a b) < ⊤).ne).ne
          calc ∫ x in Ioo a b \ U k, |(uBarRep (sh k) - vFun k) x|
              ≤ ∫ _ in Ioo a b \ U k, (2 * K : ℝ) := by
                refine setIntegral_mono_on (hu_sub_v_int.mono_set sdiff_subset)
                  (integrableOn_const hfin_c) hU_c_meas fun x hx ↦ ?_
                have h1 := huBarRep_K (sh k) x (Ioo_subset_Icc_self hx.1)
                have h2 := hv_K k x hx.1
                exact (abs_sub _ _).trans (by linarith)
            _ = 2 * K * volume.real (Ioo a b \ U k) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [integral_congr_ae hdiff_ae, setIntegral_indicator hU_c_meas,
          inter_eq_right.mpr sdiff_subset] at hfn2
        exact hfn2.trans hbound_int
    have hflat_tilde : Tendsto (fun k ↦ flatNormIoo a b (γTilde k - γ)) atTop (𝓝 0) := by
      have h_rhs_lim : Tendsto (fun k ↦
          (Real.sqrt C₀ * Real.sqrt (volume.real (Ioo a b \ U k)) +
            2 * K * volume.real (Ioo a b \ U k)) + flatNormIoo a b (γBar (sh k) - γ))
          atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun k ↦ Real.sqrt (volume.real (Ioo a b \ U k))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hvol_U_lim
        have h1 : Tendsto (fun k ↦ Real.sqrt C₀ * Real.sqrt (volume.real (Ioo a b \ U k)) +
            2 * K * volume.real (Ioo a b \ U k)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hsqrt).add (tendsto_const_nhds.mul hvol_U_lim)
        have h2 : Tendsto (fun k ↦ flatNormIoo a b (γBar (sh k) - γ)) atTop (𝓝 0) :=
          tendsto_flatMeasureIoo_iff.mp (hγBar_flat'.comp hsh_atTop)
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
        (fun _ ↦ flatNormIoo_nonneg _) fun k ↦ ?_
      rw [show γTilde k - γ = (γTilde k - γBar (sh k)) + (γBar (sh k) - γ) by abel]
      exact (flatNormIoo_add_le _ _).trans (add_le_add (hflat_diff k) le_rfl)
    have hws_tilde : TendstoWeakStarIoo a b γTilde γ :=
      tendstoWeakStarIoo_of_tendsto_flatNormIoo hflat_tilde ⟨(1 + M) * C₀ / c₀, hradon_unif⟩
    have hradon_lsc := radonNorm_le_liminf_of_tendstoWeakStarIoo hws_tilde
    have hl2_lsc : ENNReal.ofReal (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) ≤
        liminf (fun k ↦ ENNReal.ofReal
          (∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2)) atTop :=
      l2_deriv_sub_le_liminf hab hu hg hγ hl2 hw_bar (fun k ↦ hgBar_int (sh k))
        (fun k ↦ hγBar_eq (sh k)) hl2_bar
        (fun q hq1 hqt ↦ (huBar_lq q hq1 hqt).comp hsh_atTop) (hγBar_flat'.comp hsh_atTop)
    have hradon_enn : ENNReal.ofReal (c₀ * (∫ x in Ioo a b, |g x|) +
          c₀ * (bvCantorPart a b u).radonNorm) ≤
        liminf (fun k ↦ ENNReal.ofReal (c₀ * (γTilde k).radonNorm)) atTop := by
      have h_le_radon : c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm ≤
          c₀ * γ.radonNorm := by
        rw [hγ, (bvSingularPart_add_lebesgueDensityMeasure_props u hg).2.2.2]
        nlinarith [bvCantorPart_radonNorm_le_bvSingularPart (a := a) (b := b) u]
      have h_c0_lim : ENNReal.ofReal (c₀ * γ.radonNorm) ≤
          liminf (fun k ↦ ENNReal.ofReal (c₀ * (γTilde k).radonNorm)) atTop := by
        have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (c₀ * r)) :=
          ENNReal.continuous_ofReal.comp (continuous_const_mul c₀)
        have hmono : Monotone (fun r : ℝ ↦ ENNReal.ofReal (c₀ * r)) :=
          fun r₁ r₂ hr ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hc₀_pos.le)
        have hbd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (γTilde k).radonNorm) :=
          isBoundedUnder_of ⟨0, fun k ↦ SignedMeasure.radonNorm_nonneg _⟩
        have hcb : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ (γTilde k).radonNorm) :=
          (isBoundedUnder_of ⟨(1 + M) * C₀ / c₀, hradon_unif⟩ :
            IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge
        exact (hmono hradon_lsc).trans_eq
          (Monotone.map_liminf_of_continuousAt hmono _ hcont.continuousAt hcb hbd)
      exact (ENNReal.ofReal_le_ofReal h_le_radon).trans h_c0_lim
    have hcomb : ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) ≤
        liminf (fun k ↦ ENNReal.ofReal (1 + M) * E (φ (sh k))) atTop := by
      rw [add_assoc, ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
        (add_nonneg (mul_nonneg hc₀_pos.le (integral_nonneg fun _ ↦ abs_nonneg _))
          (mul_nonneg hc₀_pos.le (SignedMeasure.radonNorm_nonneg _)))]
      refine (add_le_add hl2_lsc hradon_enn).trans
        ((ennreal_add_liminf_le_vol _ _).trans (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)))
      rw [← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg hc₀_pos.le (SignedMeasure.radonNorm_nonneg _))]
      have h_real_le : (∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2) +
          c₀ * (γTilde k).radonNorm ≤
          (1 + M) * ((∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2) +
            (ε_k k)⁻¹ * ∫ x in Ioo a b,
              cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x)) := by
        have hl2_nn : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        nlinarith [hradon_tilde_bd k]
      have hbar_le_e : ENNReal.ofReal (1 + M) * ENNReal.ofReal
          ((∫ x in Ioo a b, (bvACDeriv a b (uBar (sh k)) x - gBar (sh k) x) ^ 2) +
            (ε_k k)⁻¹ * ∫ x in Ioo a b,
              cohesiveF c₀ (ε_k k * nonlocalAvg a b (ε_k k) (gBar (sh k)) x)) ≤
          ENNReal.ofReal (1 + M) * E (φ (sh k)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [← approxEnergyOnENNReal_Ioo_eq_of_admissible hc₀_pos.le (hε_pos (φ (sh k)))
          (hw_bar k) (hK_bar k) (hgBar_int (sh k)) (hl2_bar k), ← hγBar_eq (sh k)]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (hE_bar_le (sh k))
      exact (ENNReal.ofReal_le_ofReal h_real_le).trans
        ((ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + M)).symm ▸ hbar_le_e)
    have hE_lim : Tendsto (fun k ↦ ENNReal.ofReal (1 + M) * E (φ (sh k))) atTop
        (𝓝 (ENNReal.ofReal (1 + M) * L)) :=
      ENNReal.Tendsto.const_mul (hφ_lim.comp hsh_atTop) (Or.inr ENNReal.ofReal_ne_top)
    rwa [hE_lim.liminf_eq] at hcomb
  have hlim_eta : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + 3 * (maxJump a b u + η)) * L)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 + 3 * maxJump a b u) * L)) := by
    have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + 3 * (maxJump a b u + η)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 + 3 * maxJump a b u))) := by
      have hcont : Continuous fun η : ℝ ↦ ENNReal.ofReal (1 + 3 * (maxJump a b u + η)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.mul_const h1 (Or.inr hL)
  exact ge_of_tendsto hlim_eta (eventually_nhdsWithin_of_forall fun η hη ↦ hstep_η η hη)

/-! ### 3. Step 2: Large-jump splitting, cutoff localization, and Proposition `VPEP` -/

private lemma exists_large_jump_finset {a b σBar : ℝ} (hab : a < b) (hσ : 0 < σBar)
    {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) :
    ∃ F : Finset ℝ, (∀ x ∈ F, x ∈ Ioo a b) ∧
      ∀ x ∈ approxJumpSet a b u, x ∉ F → |approxJump u x| ≤ σBar := by
  classical
  obtain ⟨-, hsum_abs, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  have hfin_sub : {x : approxJumpSet a b u | σBar < |approxJump u x.1|}.Finite := by
    have hev : ∀ᶠ x : approxJumpSet a b u in cofinite, |approxJump u x.1| < σBar :=
      hsum_abs.tendsto_cofinite_zero (Iio_mem_nhds hσ)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun x hx ↦ not_lt.mpr (le_of_lt hx)
  have hfin : {x : ℝ | x ∈ approxJumpSet a b u ∧ σBar < |approxJump u x|}.Finite := by
    refine (hfin_sub.image Subtype.val).subset fun x hx ↦ ?_
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  refine ⟨hfin.toFinset, fun x hx ↦ (hfin.mem_toFinset.mp hx).1.1, fun x hx hnot ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact hnot (hfin.mem_toFinset.mpr ⟨hx, hgt⟩)

private lemma exists_partition_avoiding_finset {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : ∀ x ∈ F, x ∈ Ioo a b) :
    ∃ (n : ℕ) (x : Fin (n + 2) → ℝ), StrictMono x ∧ x 0 = a ∧ x ⟨n + 1, Nat.lt_succ_self _⟩ = b ∧
      ∀ i : Fin (n + 1), ∀ y ∈ F, y ∉ Ioo (x i.castSucc) (x i.succ) := by
  let L : List ℝ := F.sort (· ≤ ·)
  let n : ℕ := L.length
  let x : Fin (n + 2) → ℝ := fun i ↦
    if hi0 : i.1 = 0 then a
    else if hin : i.1 = n + 1 then b
    else L[i.1 - 1]'(by have := i.2; omega)
  have hL_le : L.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := F.sort_nodup (· ≤ ·)
  have hL_mem : ∀ k (hk : k < n), L[k] ∈ F := fun k hk ↦
    (F.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hx_0 : x 0 = a := by simp [x]
  have hx_top : x ⟨n + 1, Nat.lt_succ_self _⟩ = b := by simp [x]
  have hx_mono : StrictMono x := by
    intro i j hij
    rcases eq_or_ne i.1 0 with hi0 | hi0 <;> rcases eq_or_ne j.1 (n + 1) with hj | hj
    · have hj0 : j.1 ≠ 0 := by omega
      dsimp only [x]; simp only [hi0, hj, ↓reduceDIte]; exact hab
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [x, hi0, hj, hj0, ↓reduceDIte]
      exact (hF _ (hL_mem (j.1 - 1) (by have := j.2; omega))).1
    · have hin : i.1 ≠ n + 1 := by omega
      simp only [x, hi0, hin, hj, ↓reduceDIte]
      exact (hF _ (hL_mem (i.1 - 1) (by have := i.2; omega))).2
    · have hin : i.1 ≠ n + 1 := by omega
      have hj0 : j.1 ≠ 0 := by omega
      simp only [x, hi0, hin, hj, hj0, ↓reduceDIte]
      have hlt_ij : i.1 - 1 < j.1 - 1 := by have : i.1 < j.1 := hij; omega
      have hle_ij : L[i.1 - 1] ≤ L[j.1 - 1] := List.pairwise_iff_getElem.mp hL_le
        (i.1 - 1) (j.1 - 1) (by have := i.2; omega) (by have := j.2; omega) hlt_ij
      have hne_ij : L[i.1 - 1] ≠ L[j.1 - 1] := fun heq ↦
        hlt_ij.ne (hL_nodup.getElem_inj_iff.mp heq)
      exact lt_of_le_of_ne hle_ij hne_ij
  have havoid : ∀ i : Fin (n + 1), ∀ y ∈ F, y ∉ Ioo (x i.castSucc) (x i.succ) := by
    intro i y hyF hyIoo
    have hyL : y ∈ L := (F.mem_sort (· ≤ ·)).mpr hyF
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hyL
    let j : Fin (n + 2) := ⟨k + 1, by omega⟩
    have hj0 : j.1 ≠ 0 := by simp [j]
    have hjn : j.1 ≠ n + 1 := by simp [j]; omega
    have hj_val : x j = y := by
      dsimp only [x]; simp only [hj0, hjn, ↓reduceDIte]; simpa [j] using hLk
    rcases le_or_gt j i.castSucc with hle | hgt
    · exact (hx_mono.monotone hle).not_gt (hj_val ▸ hyIoo.1)
    · have hle' : i.succ ≤ j := Nat.succ_le_of_lt hgt
      exact (hx_mono.monotone hle').not_gt (hj_val ▸ hyIoo.2)
  exact ⟨n, x, hx_mono, hx_0, hx_top, havoid⟩

private lemma intervalIntegral_fin_partition_sum :
    ∀ {n : ℕ} (x : Fin (n + 2) → ℝ) (φ : ℝ → ℝ),
      (∀ i : Fin (n + 1), IntervalIntegrable φ volume (x i.castSucc) (x i.succ)) →
      ∑ i : Fin (n + 1), ∫ z in x i.castSucc..x i.succ, φ z =
        ∫ z in x 0..x ⟨n + 1, Nat.lt_succ_self _⟩, φ z
  | 0, x, φ, _ => by simp
  | m + 1, x, φ, hint => by
    have ih_val := intervalIntegral_fin_partition_sum (fun i : Fin (m + 2) ↦ x i.castSucc) φ
      (fun i ↦ hint i.castSucc)
    have hadj : ∀ (k : ℕ) (hk : k ≤ m + 1),
        IntervalIntegrable φ volume (x 0) (x ⟨k, by omega⟩) := by
      intro k hk
      induction k with
      | zero => exact IntervalIntegrable.refl
      | succ k ihk => exact (ihk (by omega)).trans (hint ⟨k, by omega⟩)
    rw [Fin.sum_univ_castSucc]
    have hsum_cast : (∑ i : Fin (m + 1), ∫ z in x i.castSucc.castSucc..x i.castSucc.succ, φ z) =
        ∑ i : Fin (m + 1), ∫ z in x i.castSucc.castSucc..x i.succ.castSucc, φ z :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        rw [hidx]
    rw [hsum_cast, ih_val, show (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) from rfl]
    exact intervalIntegral.integral_add_adjacent_intervals (hadj (m + 1) le_rfl)
      (hint ⟨m + 1, Nat.lt_succ_self _⟩)

private lemma finite_partition_integrals {n : ℕ} {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo (x 0) (x ⟨n + 1, Nat.lt_succ_self _⟩)) volume) :
    ∑ i : Fin (n + 1), ∫ z in Ioo (x i.castSucc) (x i.succ), φ z =
      ∫ z in Ioo (x 0) (x ⟨n + 1, Nat.lt_succ_self _⟩), φ z := by
  have hx_le : x 0 ≤ x ⟨n + 1, Nat.lt_succ_self _⟩ := hx_mono.monotone (Fin.zero_le _)
  have hinterval : ∀ i : Fin (n + 1), ∫ z in Ioo (x i.castSucc) (x i.succ), φ z =
      ∫ z in x i.castSucc..x i.succ, φ z := fun i ↦ by
    rw [intervalIntegral.integral_of_le (hx_mono i.castSucc_lt_succ).le,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp_rw [hinterval]
  have hint_ii : ∀ i : Fin (n + 1), IntervalIntegrable φ volume (x i.castSucc) (x i.succ) := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_mono i.castSucc_lt_succ).le]
    exact (hφ.mono_set (Ioo_subset_Ioo (hx_mono.monotone (Fin.zero_le _))
      (hx_mono.monotone (Fin.le_last _)))).congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [intervalIntegral_fin_partition_sum x φ hint_ii,
    intervalIntegral.integral_of_le hx_le, setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma finite_partition_cantor_sum {a b : ℝ} (u : ℝ → ℝ) {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x) (hx0 : x 0 = a)
    (hxn : x ⟨n + 1, Nat.lt_succ_self _⟩ = b) :
    ∑ i : Fin (n + 1), (bvCantorPart a b u).totalVariation.real
        (((↑) : Ioo a b → ℝ) ⁻¹' Ioo (x i.castSucc) (x i.succ)) =
      (bvCantorPart a b u).radonNorm := by
  let μ := (bvCantorPart a b u).totalVariation
  have hnull := nullSingletonClass_bvCantorPart_totalVariation a b u
  let S : Fin (n + 1) → Set (Ioo a b) :=
    fun i ↦ ((↑) : Ioo a b → ℝ) ⁻¹' Ioo (x i.castSucc) (x i.succ)
  have hS_meas : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), MeasurableSet (S i) :=
    fun _ _ ↦ measurableSet_Ioo.preimage measurable_subtype_coe
  have hS_disj : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : x i.succ ≤ x j.castSucc := hx_mono.monotone (Nat.succ_le_of_lt hlt)
      exact hzi.2.not_ge (hle.trans hzj.1.le)
    · have hle : x j.succ ≤ x i.castSucc := hx_mono.monotone (Nat.succ_le_of_lt hgt)
      exact hzj.2.not_ge (hle.trans hzi.1.le)
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), μ (S i) ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top μ _
  rw [SignedMeasure.radonNorm_def, ← measureReal_biUnion_finset hS_disj hS_meas hfin]
  have h_ae_eq : (⋃ i : Fin (n + 1), S i : Set (Ioo a b)) =ᵐ[μ] (univ : Set (Ioo a b)) := by
    rw [ae_eq_set, sdiff_univ, measure_empty, eq_self, true_and]
    let B : Set (Ioo a b) := (((↑) : Ioo a b → ℝ) ⁻¹' Set.range x)
    have hB_zero : μ B = 0 :=
      ((Set.finite_range x).preimage Subtype.val_injective.injOn).countable.measure_zero μ
    refine measure_mono_null (fun z hz ↦ ?_) hB_zero
    have hnot : z ∉ ⋃ i : Fin (n + 1), S i := by
      rw [Set.mem_sdiff] at hz
      exact hz.2
    by_contra hzB
    have hlt_b : z.1 < x ⟨n + 1, Nat.lt_succ_self _⟩ := hxn.symm ▸ z.2.2
    have hgt_a : x 0 < z.1 := hx0.symm ▸ z.2.1
    let idx := Finset.univ.filter (fun k : Fin (n + 2) ↦ z.1 ≤ x k)
    have hidx_ne : idx.Nonempty := ⟨⟨n + 1, Nat.lt_succ_self _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_b.le⟩⟩
    let k := idx.min' hidx_ne
    have hk_mem := Finset.mem_filter.mp (idx.min'_mem hidx_ne)
    have hk_ne_0 : k ≠ 0 := fun hk0 ↦
      hgt_a.not_ge (hk0 ▸ hk_mem.2)
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk_ne_0 (Fin.ext h))
    let i : Fin (n + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
    have hi_succ : i.succ = k := Fin.ext (by simp [i]; omega)
    have hi_lt : x i.castSucc < z.1 := by
      by_contra hle; push Not at hle
      have hmem_i : i.castSucc ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmin := idx.min'_le i.castSucc hmem_i
      change (k : ℕ) ≤ i.1 at hmin
      simp [i] at hmin; omega
    have hzxk : z.1 < x i.succ := lt_of_le_of_ne (hi_succ ▸ hk_mem.2)
      fun heq ↦ hzB ⟨i.succ, heq.symm⟩
    exact hnot (mem_iUnion.mpr ⟨i, hi_lt, hzxk⟩)
  have h_univ_eq : (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), S i) =
      ⋃ i : Fin (n + 1), S i := by simp
  rw [h_univ_eq, measureReal_def, measure_congr h_ae_eq, ← measureReal_def]

private lemma volCantor_global_le_seqGammaLiminf {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
        c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo a b) := by
  let G : ℝ≥0∞ := seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo a b)
  change _ ≤ G
  by_cases hG : G = ⊤
  · rw [hG]; exact le_top
  have hstep_σ (σBar : ℝ) (hσ : 0 < σBar) :
      ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) ≤
        ENNReal.ofReal (1 + 3 * σBar) * G := by
    obtain ⟨F, hF_ioo, hF_bd⟩ := exists_large_jump_finset hab hσ hu
    obtain ⟨n, x, hx_mono, hx0, hxn, havoid⟩ := exists_partition_avoiding_finset hab F hF_ioo
    have hcell (i : Fin (n + 1)) :
        ENNReal.ofReal ((∫ z in Ioo (x i.castSucc) (x i.succ), (bvACDeriv a b u z - g z) ^ 2) +
            c₀ * (∫ z in Ioo (x i.castSucc) (x i.succ), |g z|) +
            c₀ * (bvCantorPart a b u).totalVariation.real
              (((↑) : Ioo a b → ℝ) ⁻¹' Ioo (x i.castSucc) (x i.succ))) ≤
          ENNReal.ofReal (1 + 3 * σBar) *
            seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo (x i.castSucc) (x i.succ)) := by
      let α := x i.castSucc
      let β := x i.succ
      have haα : a ≤ α := hx0 ▸ hx_mono.monotone (Fin.zero_le _)
      have hαβ : α < β := hx_mono i.castSucc_lt_succ
      have hβb : β ≤ b := hxn ▸ hx_mono.monotone (Fin.le_last _)
      let u_i := cutoffLp a b u α β
      let γ_i := cutoffMeasure a b γ α β
      let g_i := (Ioo α β).indicator g
      have hg_i_int : IntegrableOn g_i (Ioo a b) volume := hg.indicator measurableSet_Ioo
      obtain ⟨hu_i_bv, hu_i_K, hac_i, -, hγ_i_eq, hl2_i⟩ :=
        cutoff_memBV_and_admissible hab haα hαβ hβb hu hK hg hγ hl2
      obtain ⟨-, hcant_tv_i, hjset_i, hj_eq_i, -⟩ :=
        cutoff_bvCantorPart_and_approxJump hab haα hαβ hβb hu hK
      have hmJ_le : maxJump a b u_i ≤ σBar := by
        rw [maxJump_def]
        refine Real.sSup_le ?_ hσ.le
        rintro _ ⟨y, hy_set, rfl⟩
        rw [hjset_i] at hy_set
        dsimp only
        rw [hj_eq_i y hy_set.2]
        exact hF_bd y hy_set.1 (fun hyF ↦ havoid i y hyF hy_set.2)
      have h1_i := volCantor_step1_le_seqGammaLiminf hab hc₀ hε_pos hε_lim hu_i_bv hu_i_K
        hg_i_int hγ_i_eq hl2_i
      have heq_l2 : ∫ z in Ioo a b, (bvACDeriv a b u_i z - g_i z) ^ 2 =
          ∫ z in Ioo α β, (bvACDeriv a b u z - g z) ^ 2 := by
        have hcon : (fun z ↦ (bvACDeriv a b u_i z - g_i z) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
            (Ioo α β).indicator (fun z ↦ (bvACDeriv a b u z - g z) ^ 2) :=
          hac_i.mono fun z hz ↦ by
            dsimp only [g_i]; rw [hz]; by_cases hzI : z ∈ Ioo α β <;> simp [hzI]
        rw [integral_congr_ae hcon, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo haα hβb)]
      have heq_g : ∫ z in Ioo a b, |g_i z| = ∫ z in Ioo α β, |g z| := by
        have habs : (fun z ↦ |g_i z|) = (Ioo α β).indicator (fun z ↦ |g z|) := by
          ext z; by_cases hzI : z ∈ Ioo α β <;> simp [g_i, hzI]
        rw [habs, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo haα hβb)]
      have heq_cant : (bvCantorPart a b u_i).radonNorm =
          (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' Ioo α β) := by
        rw [SignedMeasure.radonNorm_def, hcant_tv_i, measureReal_restrict_apply_univ]
      have hcut_enn : seqGammaLiminfOnENNReal a b c₀ K ε u_i γ_i (Ioo a b) ≤
          seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo α β) := by
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, toEReal_seqGammaLiminfOnENNReal,
          toEReal_seqGammaLiminfOnENNReal, ← seqGammaLiminf_def]
        exact seqGammaLiminf_cutoff_le hab hc₀ haα hαβ hβb hε_pos hε_lim hu hK hg hγ hl2
      rw [heq_l2, heq_g, heq_cant] at h1_i
      have hpref : ENNReal.ofReal (1 + 3 * maxJump a b u_i) ≤ ENNReal.ofReal (1 + 3 * σBar) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact h1_i.trans (mul_le_mul' hpref hcut_enn)
    have hdisj : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
        (fun i ↦ Ioo (x i.castSucc) (x i.succ)) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hzi.2.not_ge ((hx_mono.monotone (Nat.succ_le_of_lt hlt)).trans hzj.1.le)
      · exact hzj.2.not_ge ((hx_mono.monotone (Nat.succ_le_of_lt hgt)).trans hzi.1.le)
    have hsub_ab : (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        Ioo (x i.castSucc) (x i.succ)) ⊆ Ioo a b :=
      iUnion₂_subset fun i _ ↦ Ioo_subset_Ioo (hx0 ▸ hx_mono.monotone (Fin.zero_le _))
        (hxn ▸ hx_mono.monotone (Fin.le_last _))
    have hsum_gam :
        (∑ i : Fin (n + 1), seqGammaLiminfOnENNReal a b c₀ K ε u γ
            (Ioo (x i.castSucc) (x i.succ))) ≤ G := by
      have h1 := @finset_sum_seqGammaLiminfOnENNReal_le a b c₀ K ε u γ (Fin (n + 1)) Finset.univ
        (fun i ↦ Ioo (x i.castSucc) (x i.succ)) (fun _ _ ↦ isOpen_Ioo) hdisj
      have h2 := @seqGammaLiminfOnENNReal_mono a b c₀ K ε u γ
        (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), Ioo (x i.castSucc) (x i.succ))
        (Ioo a b) hsub_ab
      exact h1.trans h2
    have hsum_lhs :
        ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
            c₀ * (∫ x in Ioo a b, |g x|) + c₀ * (bvCantorPart a b u).radonNorm) =
          ∑ i : Fin (n + 1), ENNReal.ofReal
            ((∫ z in Ioo (x i.castSucc) (x i.succ), (bvACDeriv a b u z - g z) ^ 2) +
              c₀ * (∫ z in Ioo (x i.castSucc) (x i.succ), |g z|) +
              c₀ * (bvCantorPart a b u).totalVariation.real
                (((↑) : Ioo a b → ℝ) ⁻¹' Ioo (x i.castSucc) (x i.succ))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ add_nonneg
        (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _)))
        (mul_nonneg hc₀ measureReal_nonneg)]
      refine congrArg ENNReal.ofReal ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hIoo_eq : Ioo (x 0) (x ⟨n + 1, Nat.lt_succ_self _⟩) = Ioo a b := by rw [hx0, hxn]
      have hl2_sq : IntegrableOn (fun z ↦ (bvACDeriv a b u z - g z) ^ 2)
          (Ioo (x 0) (x ⟨n + 1, Nat.lt_succ_self _⟩)) volume := by
        rw [hIoo_eq]; exact hl2.integrable_sq
      have hg_abs : IntegrableOn (fun z ↦ |g z|)
          (Ioo (x 0) (x ⟨n + 1, Nat.lt_succ_self _⟩)) volume := by
        rw [hIoo_eq]; exact hg.abs
      have hs1 := finite_partition_integrals hx_mono hl2_sq
      have hs2 := finite_partition_integrals hx_mono hg_abs
      have hs3 := finite_partition_cantor_sum u hx_mono hx0 hxn
      rw [hx0, hxn] at hs1 hs2
      rw [hs1, hs2, hs3]
    rw [hsum_lhs]
    exact (Finset.sum_le_sum fun i _ ↦ hcell i).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_gam bot_le)
  have hlim_σ : Tendsto (fun σBar : ℝ ↦ ENNReal.ofReal (1 + 3 * σBar) * G)
      (𝓝[>] 0) (𝓝 G) := by
    have h1 : Tendsto (fun σBar : ℝ ↦ ENNReal.ofReal (1 + 3 * σBar)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun σBar : ℝ ↦ ENNReal.ofReal (1 + 3 * σBar) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hG)
  exact ge_of_tendsto hlim_σ (eventually_nhdsWithin_of_forall fun σ hσ ↦ hstep_σ σ hσ)

/-- `ℝ≥0∞`-valued localized volume and Cantor lower bound on `seqGammaLiminfOnENNReal` over any
open subset `A ⊆ (a, b)` (`Proposition VPEP`, `main.tex:996–1143`). -/
theorem volCantor_le_seqGammaLiminfOnENNReal {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) :
    ENNReal.ofReal ((∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in A, |g x|) +
        c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A)) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ A := by
  let w : ℝ → ℝ := fun z ↦ (bvACDeriv a b u z - g z) ^ 2 + c₀ * |g z|
  have hw_int : IntegrableOn w (Ioo a b) volume := hl2.integrable_sq.add (hg.abs.const_mul c₀)
  let w_m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw_m_meas : Measurable fun z ↦ ENNReal.ofReal (w_m z) :=
    hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
  have hw_m_ae : w =ᵐ[volume.restrict (Ioo a b)] w_m := hw_int.aestronglyMeasurable.ae_eq_mk
  let μ_vol : Measure ℝ := (volume.restrict (Ioo a b)).withDensity fun z ↦ ENNReal.ofReal (w_m z)
  let μ_cant : Measure ℝ := ENNReal.ofReal c₀ •
    (bvCantorPart a b u).totalVariation.map ((↑) : Ioo a b → ℝ)
  let μ : Measure ℝ := μ_vol + μ_cant
  have hμ_eval : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo a b →
      μ S = ENNReal.ofReal ((∫ x in S, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in S, |g x|) +
        c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' S)) := by
    intro S hS_meas hS_sub
    have hvol_S : μ_vol S = ENNReal.ofReal
        ((∫ x in S, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in S, |g x|) := by
      dsimp only [μ_vol]
      rw [withDensity_apply _ hS_meas, Measure.restrict_restrict hS_meas,
        inter_eq_left.mpr hS_sub]
      have hae_S : w =ᵐ[volume.restrict S] w_m :=
        ae_restrict_of_ae_restrict_of_subset hS_sub hw_m_ae
      rw [← lintegral_congr_ae (hae_S.mono fun z hz ↦ congrArg ENNReal.ofReal hz),
        ← ofReal_integral_eq_lintegral_ofReal (hw_int.mono_set hS_sub)
          (Eventually.of_forall fun z ↦ add_nonneg (sq_nonneg _)
            (mul_nonneg hc₀ (abs_nonneg _)))]
      rw [integral_add (IntegrableOn.mono_set hl2.integrable_sq hS_sub)
          ((IntegrableOn.mono_set hg.abs hS_sub).const_mul c₀), integral_const_mul]
    have hcant_S : μ_cant S = ENNReal.ofReal
        (c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' S)) := by
      dsimp only [μ_cant]
      rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_subtype_coe hS_meas,
        ENNReal.ofReal_mul hc₀, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [add_apply, hvol_S, hcant_S, ← ENNReal.ofReal_add
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _)))
      (mul_nonneg hc₀ measureReal_nonneg)]
  have hIoo_bd : ∀ c d : ℝ, Ioo c d ⊆ Ioo a b →
      μ (Ioo c d) ≤ seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo c d) := by
    intro c d hcd_sub
    rcases le_or_gt d c with hdc | hcd
    · rw [Ioo_eq_empty_of_le hdc, measure_empty]; exact bot_le
    · have hca : a ≤ c := (Ioo_subset_Ioo_iff hcd).mp hcd_sub |>.1
      have hdb : d ≤ b := (Ioo_subset_Ioo_iff hcd).mp hcd_sub |>.2
      rw [hμ_eval (Ioo c d) measurableSet_Ioo hcd_sub]
      let u_I := cutoffLp a b u c d
      let γ_I := cutoffMeasure a b γ c d
      let g_I := (Ioo c d).indicator g
      have hg_I_int : IntegrableOn g_I (Ioo a b) volume := hg.indicator measurableSet_Ioo
      obtain ⟨hu_I_bv, hu_I_K, hac_I, -, hγ_I_eq, hl2_I⟩ :=
        cutoff_memBV_and_admissible hab hca hcd hdb hu hK hg hγ hl2
      obtain ⟨-, hcant_tv_I, -, -, -⟩ :=
        cutoff_bvCantorPart_and_approxJump hab hca hcd hdb hu hK
      have heq_l2 : ∫ z in Ioo a b, (bvACDeriv a b u_I z - g_I z) ^ 2 =
          ∫ z in Ioo c d, (bvACDeriv a b u z - g z) ^ 2 := by
        have hcon : (fun z ↦ (bvACDeriv a b u_I z - g_I z) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
            (Ioo c d).indicator (fun z ↦ (bvACDeriv a b u z - g z) ^ 2) :=
          hac_I.mono fun z hz ↦ by
            dsimp only [g_I]; rw [hz]; by_cases hzI : z ∈ Ioo c d <;> simp [hzI]
        rw [integral_congr_ae hcon, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr hcd_sub]
      have heq_g : ∫ z in Ioo a b, |g_I z| = ∫ z in Ioo c d, |g z| := by
        have habs : (fun z ↦ |g_I z|) = (Ioo c d).indicator (fun z ↦ |g z|) := by
          ext z; by_cases hzI : z ∈ Ioo c d <;> simp [g_I, hzI]
        rw [habs, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hcd_sub]
      have heq_cant : (bvCantorPart a b u_I).radonNorm =
          (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d) := by
        rw [SignedMeasure.radonNorm_def, hcant_tv_I, measureReal_restrict_apply_univ]
      have hglob := volCantor_global_le_seqGammaLiminf hab hc₀ hε_pos hε_lim hu_I_bv hu_I_K
        hg_I_int hγ_I_eq hl2_I
      have hcut_enn : seqGammaLiminfOnENNReal a b c₀ K ε u_I γ_I (Ioo a b) ≤
          seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo c d) := by
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, toEReal_seqGammaLiminfOnENNReal,
          toEReal_seqGammaLiminfOnENNReal, ← seqGammaLiminf_def]
        exact seqGammaLiminf_cutoff_le hab hc₀ hca hcd hdb hε_pos hε_lim hu hK hg hγ hl2
      rw [heq_l2, heq_g, heq_cant] at hglob
      exact hglob.trans hcut_enn
  have hres := measure_le_seqGammaLiminfOnENNReal_of_Ioo μ hIoo_bd hA_open hA_sub
  rwa [hμ_eval A hA_open.measurableSet hA_sub] at hres

/-- `EReal`-valued localized volume and Cantor lower bound on `seqGammaLiminfOn` over any open
subset `A ⊆ (a, b)` (`Proposition VPEP`, `main.tex:996–1143`). -/
theorem volCantor_le_seqGammaLiminfOn {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) :
    (((∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in A, |g x|) +
        c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A) : ℝ) : EReal) ≤
      seqGammaLiminfOn a b c₀ K ε u γ A := by
  have hnn : 0 ≤ (∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in A, |g x|) +
      c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A) :=
    add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _)))
      (mul_nonneg hc₀ measureReal_nonneg)
  rw [← toEReal_seqGammaLiminfOnENNReal]
  have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (volCantor_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim hu hK hg hγ hl2 hA_open hA_sub)
  rwa [EReal.coe_ennreal_ofReal, max_eq_left hnn] at h1

end Papers.arxiv_2106_06470
