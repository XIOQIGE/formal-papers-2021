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

public import Papers.arxiv_2106_06470.GammaConvergence
public import Papers.arxiv_2106_06470.UnrestrictedGamma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `Γ`-Convergence of Minimal Energies with Respect to `γ` (`arXiv:2106.06470v2`)

Establishes Section 7 (`main.tex:1554–1599`) and Corollary 2.8 (`\label{mainresult-K-infty}`,
`main.tex:523–525`): `Γ`-convergence of the minimal energies `Ẽ_ε(u) = inf_γ E_ε(u, γ)` to
`Ẽ(u) = inf_g E(u, D^s u + g ℒ¹)` with respect to the strong topology on `L¹(a, b)` when `K < ∞`
(both along `𝓝[>] 0` and sequentially along `ε_n → 0⁺`) and with respect to almost-everywhere
convergence on `L⁰((a, b); EReal)` when `K = ∞`, verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».minLimitEnergy_le_liminf`,
  `Papers.«arxiv-2106.06470».exists_recovery_seq_minApproxEnergy`,
  `Papers.«arxiv-2106.06470».tendstoGamma_minApproxEnergy`,
  `Papers.«arxiv-2106.06470».tendstoGammaFilter_nhdsGT_minApproxEnergy`: Corollary 2.8 and
  Section 7 for `K < ∞` (`main.tex:523–525, 1575–1599`).
- `Papers.«arxiv-2106.06470».optDensityKInfty`,
  `Papers.«arxiv-2106.06470».optMeasureKInfty`,
  `Papers.«arxiv-2106.06470».minLimitEnergyKInfty_eq_limitEnergyKInfty_optMeasure`,
  `Papers.«arxiv-2106.06470».minLimitEnergyKInfty_eq_iInf_measure`,
  `Papers.«arxiv-2106.06470».minLimitEnergyKInfty_eq_iInf_relaxed`: optimal-eigendeformation
  identities for `K = ∞` (showing in particular that minimizing over `γ` eliminates the
  finite-atomic discrepancy between `limitEnergyKInfty` and `limitEnergyKInftyRelaxed`).
- `Papers.«arxiv-2106.06470».minLimitEnergyKInfty_le_liminf`,
  `Papers.«arxiv-2106.06470».exists_recovery_seq_minApproxEnergyKInfty`,
  `Papers.«arxiv-2106.06470».gammaConvergence_minApproxEnergyKInfty`: Corollary 2.8 for `K = ∞`
  (`main.tex:523–525, 1557`).

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned`, Corollary `mainresult-K-infty`
  (`main.tex:523–525`); Section `sec: minimal energies 1d` (`main.tex:1554–1599`).

## Formalization notes

Minimizing over `γ` yields `⨅ γ, limitEnergyKInftyRelaxed = ⨅ γ, limitEnergyKInfty =
minLimitEnergyKInfty` (see `minLimitEnergyKInfty_eq_iInf_relaxed`).
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. `Γ`-convergence of minimal energies for `K < ∞` (Corollary 2.8 & Section 7) -/

/-- Sequential `Γ`-liminf inequality for minimal energies (`K < ∞`, `main.tex:1578–1593`):
for `a < b` and `0 < c₀`, along any positive sequence `ε_n → 0`, if `u_n → u` in `L¹(a, b)`, then
`Ẽ(u) ≤ liminf_{n → ∞} Ẽ_{ε_n}(u_n)`. -/
theorem minLimitEnergy_le_liminf {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uSeq : ℕ → L1Ioo a b} {u : L1Ioo a b} (hu_conv : Tendsto uSeq atTop (𝓝 u)) :
    minLimitEnergy a b c₀ K u ≤
      liminf (fun n ↦ minApproxEnergy a b c₀ K (ε n) (uSeq n)) atTop := by
  classical
  let fSeq : ℕ → EReal := fun n ↦ minApproxEnergy a b c₀ K (ε n) (uSeq n)
  have hf_nn (n : ℕ) : (0 : EReal) ≤ fSeq n := by
    dsimp only [fSeq]
    rw [minApproxEnergy_def]
    refine le_iInf fun _ ↦ ?_
    rw [approxEnergy_def, approxEnergyOn_def]
    exact EReal.coe_ennreal_nonneg _
  by_cases hlt_top : liminf fSeq atTop < ⊤
  · obtain ⟨r₀, ψ, -, hr₀_eq, hψ_mono, hψ_bd, hψ_tend⟩ :=
      exists_subseq_tendsto_liminf_ereal_nonneg hf_nn hlt_top
    change minLimitEnergy a b c₀ K u ≤ liminf fSeq atTop
    rw [hr₀_eq]
    let mVal : ℕ → ℝ := fun k ↦ (fSeq (ψ k)).toReal
    have hmVal_coe (k : ℕ) : (mVal k : EReal) = fSeq (ψ k) :=
      EReal.coe_toReal ((hψ_bd k).trans_lt (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe 0).trans_le (hf_nn (ψ k))).ne'
    have hmVal_le (k : ℕ) : mVal k ≤ r₀ + 1 :=
      EReal.coe_le_coe_iff.mp ((hmVal_coe k).trans_le (hψ_bd k))
    have hmVal_tend : Tendsto mVal atTop (𝓝 r₀) :=
      EReal.tendsto_coe.mp (by simpa only [hmVal_coe] using hψ_tend)
    have hex_γ (k : ℕ) : ∃ γ : SignedMeasure (Ioo a b),
        approxEnergy a b c₀ K (ε (ψ k)) (uSeq (ψ k)) γ ≤
          ((mVal k + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      have hlt : fSeq (ψ k) < ((mVal k + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        rw [← hmVal_coe k, EReal.coe_lt_coe_iff]
        exact lt_add_of_pos_right _ (by positivity)
      dsimp only [fSeq] at hlt
      rw [minApproxEnergy_def, iInf_lt_iff] at hlt
      exact ⟨hlt.choose, hlt.choose_spec.le⟩
    choose γSub hγSub using hex_γ
    have hγSub_bd (k : ℕ) :
        approxEnergy a b c₀ K (ε (ψ k)) (uSeq (ψ k)) (γSub k) ≤ ((r₀ + 2 : ℝ) : EReal) := by
      refine (hγSub k).trans (EReal.coe_le_coe_iff.mpr ?_)
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith [hmVal_le k]
    obtain ⟨φ, u', γ', -, hφ_mono, -, -, -, hu'_l1, -, -, hγ'_flat, -⟩ :=
      exists_subseq_compactness hab hc₀ (fun k ↦ hε_pos (ψ k))
        (hε_lim.comp hψ_mono.tendsto_atTop) (uSeq ∘ ψ) γSub hγSub_bd
    have hu'_eq : u' = u :=
      tendsto_nhds_unique hu'_l1 (hu_conv.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    rw [← hu'_eq]
    have hconv_pair : TendstoL1Flat a b (fun j ↦ uSeq (ψ (φ j))) (fun j ↦ γSub (φ j)) u' γ' :=
      ⟨hu'_l1, hγ'_flat⟩
    have hlim_low := limitEnergy_le_liminf_approxEnergy (K := K) hab hc₀
      (fun j ↦ hε_pos (ψ (φ j))) (hε_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop) hconv_pair
    have hupper_tend : Tendsto (fun j ↦
        ((mVal (φ j) + 1 / ((φ j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r₀ : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto r₀).comp ?_
      have ht := (hmVal_tend.comp hφ_mono.tendsto_atTop).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rwa [add_zero] at ht
    rw [minLimitEnergy_eq_iInf_measure]
    refine (iInf_le _ γ').trans (hlim_low.trans ?_)
    calc liminf (fun j ↦ approxEnergy a b c₀ K (ε (ψ (φ j)))
            (uSeq (ψ (φ j))) (γSub (φ j))) atTop
        ≤ limsup (fun j ↦ approxEnergy a b c₀ K (ε (ψ (φ j)))
            (uSeq (ψ (φ j))) (γSub (φ j))) atTop := Filter.liminf_le_limsup
      _ ≤ limsup (fun j ↦ ((mVal (φ j) + 1 / ((φ j : ℝ) + 1) : ℝ) : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun j ↦ hγSub (φ j))
      _ = (r₀ : EReal) := hupper_tend.limsup_eq
  · push Not at hlt_top
    change minLimitEnergy a b c₀ K u ≤ liminf fSeq atTop
    rw [top_le_iff.mp hlt_top]
    exact le_top

/-- Sequential `Γ`-limsup recovery sequence existence for minimal energies (`K < ∞`,
`main.tex:1595–1599`): for every `u ∈ L¹(a, b)` and every positive sequence `ε_n → 0`, there exists
`u_n → u` in `L¹(a, b)` with `limsup_{n → ∞} Ẽ_{ε_n}(u_n) ≤ Ẽ(u)`. -/
theorem exists_recovery_seq_minApproxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) :
    ∃ uSeq : ℕ → L1Ioo a b,
      Tendsto uSeq atTop (𝓝 u) ∧
      limsup (fun n ↦ minApproxEnergy a b c₀ K (ε n) (uSeq n)) atTop ≤
        minLimitEnergy a b c₀ K u := by
  obtain ⟨uSeq, γSeq, hconv, hsup⟩ :=
    exists_recovery_seq_approxEnergy (K := K) hab hc₀ hε_pos hε_lim u (optMeasure a b c₀ u)
  refine ⟨uSeq, hconv.1, ?_⟩
  rw [minLimitEnergy_eq_limitEnergy_optMeasure hc₀ u]
  exact (limsup_le_limsup (Eventually.of_forall fun n ↦
    by rw [minApproxEnergy_def]; exact iInf_le _ (γSeq n))).trans hsup

/-- Sequential `Γ`-convergence `TauCeti.TendstoGamma` of `minApproxEnergy a b c₀ K (ε n)` to
`minLimitEnergy a b c₀ K` on `L¹(a, b)` along any positive sequence `ε_n → 0`
(`Corollary mainresult-K-infty`, `main.tex:523–525`). -/
theorem tendstoGamma_minApproxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ minApproxEnergy a b c₀ K (ε n))
      (minLimitEnergy a b c₀ K) :=
  PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff.mp
    ⟨fun _ _ hu ↦ minLimitEnergy_le_liminf hab hc₀ hε_pos hε_lim hu,
      fun u ↦ exists_recovery_seq_minApproxEnergy hab hc₀.le hε_pos hε_lim u⟩

/-- Continuous-parameter `Γ`-liminf bound for `minApproxEnergy` along `𝓝[>] (0 : ℝ)` (`K < ∞`). -/
theorem hasGammaLiminf_nhdsGT_minApproxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf (𝓝[>] (0 : ℝ))
      (fun ε ↦ minApproxEnergy a b c₀ K ε) (minLimitEnergy a b c₀ K) := by
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLiminf_iff]
  intro u uFam hu_tend
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hLr, hrb⟩ := exists_between hlt
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), minApproxEnergy a b c₀ K ε (uFam ε) < r := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hLr.not_ge (Filter.le_liminf_of_le (by isBoundedDefault)
      (hnot.mono fun _ h ↦ not_lt.mp h))
  have hex (n : ℕ) : ∃ ε ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      minApproxEnergy a b c₀ K ε (uFam ε) < r :=
    (Filter.frequently_iff.mp hfreq) (Ioo_mem_nhdsGT (by positivity))
  choose εSeq hε_mem hε_lt using hex
  have hε_pos (n : ℕ) : 0 < εSeq n := (hε_mem n).1
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_mem n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_nhdsGT : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hlim_seq : liminf (fun n ↦ minApproxEnergy a b c₀ K (εSeq n) (uFam (εSeq n))) atTop ≤ r :=
    Filter.liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ (hε_lt n).le).frequently
  exact hrb.not_ge
    ((minLimitEnergy_le_liminf hab hc₀ hε_pos hε_lim (hu_tend.comp hε_nhdsGT)).trans hlim_seq)

/-- Continuous-parameter `Γ`-limsup bound for `minApproxEnergy` along `𝓝[>] (0 : ℝ)` (`K < ∞`). -/
theorem hasGammaLimsup_nhdsGT_minApproxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup (𝓝[>] (0 : ℝ))
      (fun ε ↦ minApproxEnergy a b c₀ K ε) (minLimitEnergy a b c₀ K) := by
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLimsup_iff]
  intro u
  obtain ⟨pFam, hp_tend, hp_sup⟩ :=
    (hasGammaLimsup_nhdsGT_approxEnergyProd (K := K) hab hc₀).exists_tendsto_limsup_le
      (u, FlatMeasureIoo.ofSignedMeasure (optMeasure a b c₀ u))
  refine ⟨fun ε ↦ (pFam ε).1, (continuous_fst.tendsto _).comp hp_tend, ?_⟩
  rw [minLimitEnergy_eq_limitEnergy_optMeasure hc₀ u]
  exact (limsup_le_limsup (Eventually.of_forall fun ε ↦
    by rw [minApproxEnergy_def]; exact iInf_le _ (pFam ε).2.toSignedMeasure)).trans hp_sup

/-- Continuous-parameter `Γ`-convergence of `minApproxEnergy a b c₀ K ε` toward
`minLimitEnergy a b c₀ K` along `𝓝[>] (0 : ℝ)` on `L¹(a, b)` (`Corollary mainresult-K-infty`,
`main.tex:523–525`). -/
theorem tendstoGammaFilter_nhdsGT_minApproxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ minApproxEnergy a b c₀ K ε) (minLimitEnergy a b c₀ K) :=
  ⟨hasGammaLiminf_nhdsGT_minApproxEnergy hab hc₀,
    hasGammaLimsup_nhdsGT_minApproxEnergy hab hc₀.le⟩

/-! ### 2. Optimal eigendeformation and `Γ`-convergence of minimal energies for `K = ∞` -/

/-- Optimal eigendeformation density `g*(x) = χ_{𝓕(u)}(x) gOpt c₀ ((finitePartFun u)'(x))` on
`(a, b)` for `u ∈ L⁰((a, b); EReal)` (`K = ∞`). -/
noncomputable def optDensityKInfty (a b c₀ : ℝ) (u : L0ERealIoo a b) (x : ℝ) : ℝ := by
  classical exact (finiteLocus a b u).indicator (optDensity a b c₀ (finitePartFun a b u)) x

/-- Optimal eigendeformation measure `γ^{\mathrm{opt}} = D^s (finitePartFun u) + g* ℒ¹` on `(a, b)`
for `u ∈ L⁰((a, b); EReal)` (`K = ∞`). -/
noncomputable def optMeasureKInfty (a b c₀ : ℝ) (u : L0ERealIoo a b) :
    SignedMeasure (Ioo a b) :=
  bvSingularPart a b (finitePartFun a b u) +
    lebesgueDensityMeasure a b (optDensityKInfty a b c₀ u)

private lemma integrableOn_optDensityKInfty {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀) (u : L0ERealIoo a b) :
    IntegrableOn (optDensityKInfty a b c₀ u) (Ioo a b) volume := by
  classical
  have heq : optDensityKInfty a b c₀ u =
      (finiteLocus a b u).indicator (optDensity a b c₀ (finitePartFun a b u)) := rfl
  rw [heq]
  exact (integrableOn_gOpt hc₀ (integrableOn_bvACDeriv a b (finitePartFun a b u))).indicator
    isOpen_finiteLocus.measurableSet

private lemma limitEnergyKInfty_optMeasure_le_relaxed {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergyKInfty a b c₀ u (optMeasureKInfty a b c₀ u) ≤
      limitEnergyKInftyRelaxed a b c₀ u γ := by
  classical
  by_cases hadm_rel : IsLimitAdmissibleKInftyRelaxed a b u γ
  · let F := finiteLocus a b u
    let w := finitePartFun a b u
    have hu' : IntegrableOn (bvACDeriv a b w) (Ioo a b) volume := integrableOn_bvACDeriv a b w
    have hg0 : IntegrableOn (optDensity a b c₀ w) (Ioo a b) volume := integrableOn_gOpt hc₀ hu'
    have hg_ind : IntegrableOn (optDensityKInfty a b c₀ u) (Ioo a b) volume :=
      integrableOn_optDensityKInfty hc₀ u
    have hF_fin : volume F < ⊤ :=
      (measure_mono (finiteLocus_subset_Ioo (u := u))).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hadm_opt : IsLimitAdmissibleKInfty a b u (optMeasureKInfty a b c₀ u) := by
      refine ⟨hadm_rel.1, optDensity a b c₀ w, hg0.mono_set finiteLocus_subset_Ioo, rfl, ?_⟩
      exact memLp_two_sub_gOpt hc₀ hF_fin
        (hu'.mono_set finiteLocus_subset_Ioo).aestronglyMeasurable
    rw [limitEnergyKInfty_of_admissible hadm_opt, limitEnergyKInftyRelaxed_of_admissible hadm_rel,
      EReal.coe_ennreal_le_coe_ennreal_iff, limitEnergyKInftyCoreENNReal_def,
      limitEnergyKInftyCoreENNReal_def]
    have hdens_opt : measureACDensity a b (optMeasureKInfty a b c₀ u)
        =ᵐ[volume.restrict F] optDensity a b c₀ w := by
      have hp := ae_restrict_of_ae_restrict_of_subset (finiteLocus_subset_Ioo (u := u))
        (bvSingularPart_add_lebesgueDensityMeasure_props w hg_ind).2.1
      filter_upwards [ae_restrict_mem isOpen_finiteLocus.measurableSet, hp] with x hxF hx
      dsimp only [optMeasureKInfty]
      rw [show finitePartFun a b u = w from rfl, hx]
      change F.indicator (optDensity a b c₀ w) x = _
      exact indicator_of_mem hxF _
    have hvol_le :
        (∫⁻ x in F, ENNReal.ofReal
            ((bvACDeriv a b w x - measureACDensity a b (optMeasureKInfty a b c₀ u) x) ^ 2)) +
          ENNReal.ofReal c₀ *
            (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b (optMeasureKInfty a b c₀ u) x|) ≤
        (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γ x) ^ 2)) +
          ENNReal.ofReal c₀ * (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ x|) := by
      have hl_sum (σ : SignedMeasure (Ioo a b)) :
          (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b σ x) ^ 2)) +
            ENNReal.ofReal c₀ * (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b σ x|) =
          ∫⁻ x in F, ENNReal.ofReal
            ((bvACDeriv a b w x - measureACDensity a b σ x) ^ 2 +
              c₀ * |measureACDensity a b σ x|) := by
        have h_int : IntegrableOn (measureACDensity a b σ) F volume :=
          (integrableOn_measureACDensity a b σ).mono_set finiteLocus_subset_Ioo
        have hm1 : AEMeasurable
            (fun x ↦ ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b σ x) ^ 2))
            (volume.restrict F) :=
          (((hu'.mono_set finiteLocus_subset_Ioo).aemeasurable.sub h_int.aemeasurable).pow_const
            2).ennreal_ofReal
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hm1]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_mul hc₀,
          ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hc₀ (abs_nonneg _))]
      rw [hl_sum, hl_sum]
      refine lintegral_mono_ae (hdens_opt.mono fun x hx ↦ ?_)
      rw [hx, optDensity_apply, sq_sub_gOpt_add_abs_gOpt hc₀]
      exact ENNReal.ofReal_le_ofReal (psi_le_sq_sub_add_abs hc₀ _ _)
    exact add_le_add_left (add_le_add_left hvol_le _) _
  · rw [limitEnergyKInftyRelaxed_of_not_admissible hadm_rel]
    exact le_top

/-- Identity `Ẽ(u) = E(u, γ^{\mathrm{opt}})` for `K = ∞` (`0 ≤ c₀`). -/
theorem minLimitEnergyKInfty_eq_limitEnergyKInfty_optMeasure {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (u : L0ERealIoo a b) :
    minLimitEnergyKInfty a b c₀ u =
      limitEnergyKInfty a b c₀ u (optMeasureKInfty a b c₀ u) := by
  by_cases hbv : MemBVInftyP a b u
  · let w := finitePartFun a b u
    have hg_ind : IntegrableOn (optDensityKInfty a b c₀ u) (Ioo a b) volume :=
      integrableOn_optDensityKInfty hc₀ u
    let gOptLp : L1Ioo a b :=
      (memLp_one_iff_integrable.mpr hg_ind).toLp (optDensityKInfty a b c₀ u)
    have hopt_eq : bvSingularPart a b w + lebesgueDensityMeasure a b gOptLp =
        optMeasureKInfty a b c₀ u :=
      congrArg (bvSingularPart a b w + ·)
        (lebesgueDensityMeasure_congr_ae (memLp_one_iff_integrable.mpr hg_ind).coeFn_toLp)
    rw [minLimitEnergyKInfty_def]
    refine le_antisymm (hopt_eq ▸ iInf_le _ gOptLp) (le_iInf fun _ ↦ ?_)
    exact (limitEnergyKInfty_optMeasure_le_relaxed hc₀ u _).trans (limitEnergyKInftyRelaxed_le u _)
  · have hnot : ∀ γ, ¬IsLimitAdmissibleKInfty a b u γ := fun _ h ↦ hbv h.1
    rw [limitEnergyKInfty_of_not_admissible (hnot _), minLimitEnergyKInfty_def]
    exact iInf_eq_top.mpr fun _ ↦ limitEnergyKInfty_of_not_admissible (hnot _)

/-- Identity `minLimitEnergyKInfty a b c₀ u = ⨅ γ, limitEnergyKInfty a b c₀ u γ` (`0 ≤ c₀`). -/
theorem minLimitEnergyKInfty_eq_iInf_measure {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (u : L0ERealIoo a b) :
    minLimitEnergyKInfty a b c₀ u =
      ⨅ γ : SignedMeasure (Ioo a b), limitEnergyKInfty a b c₀ u γ := by
  refine le_antisymm ?_ (by rw [minLimitEnergyKInfty_def]; exact le_iInf fun _ ↦ iInf_le _ _)
  rw [minLimitEnergyKInfty_eq_limitEnergyKInfty_optMeasure hc₀ u]
  exact le_iInf fun γ ↦
    (limitEnergyKInfty_optMeasure_le_relaxed hc₀ u γ).trans (limitEnergyKInftyRelaxed_le u γ)

/-- Identity `minLimitEnergyKInfty a b c₀ u = ⨅ γ, limitEnergyKInftyRelaxed a b c₀ u γ` (`0 ≤ c₀`),
confirming that minimizing over `γ` eliminates the finite-atomic relaxation discrepancy. -/
theorem minLimitEnergyKInfty_eq_iInf_relaxed {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (u : L0ERealIoo a b) :
    minLimitEnergyKInfty a b c₀ u =
      ⨅ γ : SignedMeasure (Ioo a b), limitEnergyKInftyRelaxed a b c₀ u γ := by
  refine le_antisymm ?_
    ((iInf_mono fun γ ↦ limitEnergyKInftyRelaxed_le u γ).trans_eq
      (minLimitEnergyKInfty_eq_iInf_measure hc₀ u).symm)
  rw [minLimitEnergyKInfty_eq_limitEnergyKInfty_optMeasure hc₀ u]
  exact le_iInf fun γ ↦ limitEnergyKInfty_optMeasure_le_relaxed hc₀ u γ

/-- Sequential `Γ`-liminf inequality for unrestricted minimal energies (`K = ∞`,
`Corollary mainresult-K-infty`, `main.tex:523–525`): for `a < b` and `0 < c₀`, along any positive
sequence `ε_n → 0`, if `u_n → u` a.e. on `(a, b)`, then
`Ẽ(u) ≤ liminf_{n → ∞} Ẽ_{ε_n}(u_n)`. -/
theorem minLimitEnergyKInfty_le_liminf {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uSeq : ℕ → L0ERealIoo a b} {u : L0ERealIoo a b}
    (hu_conv : TendstoAEL0 a b uSeq u) :
    minLimitEnergyKInfty a b c₀ u ≤
      liminf (fun n ↦ minApproxEnergyKInfty a b c₀ (ε n) (uSeq n)) atTop := by
  classical
  let fSeq : ℕ → EReal := fun n ↦ minApproxEnergyKInfty a b c₀ (ε n) (uSeq n)
  have hf_nn (n : ℕ) : (0 : EReal) ≤ fSeq n := by
    dsimp only [fSeq]
    rw [minApproxEnergyKInfty_def]
    refine le_iInf fun _ ↦ ?_
    rw [approxEnergyKInfty_def]
    exact EReal.coe_ennreal_nonneg _
  by_cases hlt_top : liminf fSeq atTop < ⊤
  · obtain ⟨r₀, ψ, -, hr₀_eq, hψ_mono, hψ_bd, hψ_tend⟩ :=
      exists_subseq_tendsto_liminf_ereal_nonneg hf_nn hlt_top
    change minLimitEnergyKInfty a b c₀ u ≤ liminf fSeq atTop
    rw [hr₀_eq]
    let mVal : ℕ → ℝ := fun k ↦ (fSeq (ψ k)).toReal
    have hmVal_coe (k : ℕ) : (mVal k : EReal) = fSeq (ψ k) :=
      EReal.coe_toReal ((hψ_bd k).trans_lt (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe 0).trans_le (hf_nn (ψ k))).ne'
    have hmVal_le (k : ℕ) : mVal k ≤ r₀ + 1 :=
      EReal.coe_le_coe_iff.mp ((hmVal_coe k).trans_le (hψ_bd k))
    have hmVal_tend : Tendsto mVal atTop (𝓝 r₀) :=
      EReal.tendsto_coe.mp (by simpa only [hmVal_coe] using hψ_tend)
    have hex_γ (k : ℕ) : ∃ γ : SignedMeasure (Ioo a b),
        approxEnergyKInfty a b c₀ (ε (ψ k)) (uSeq (ψ k)) γ ≤
          ((mVal k + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      have hlt : fSeq (ψ k) < ((mVal k + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        rw [← hmVal_coe k, EReal.coe_lt_coe_iff]
        exact lt_add_of_pos_right _ (by positivity)
      dsimp only [fSeq] at hlt
      rw [minApproxEnergyKInfty_def, iInf_lt_iff] at hlt
      exact ⟨hlt.choose, hlt.choose_spec.le⟩
    choose γSub hγSub using hex_γ
    have hγSub_bd (k : ℕ) :
        approxEnergyKInfty a b c₀ (ε (ψ k)) (uSeq (ψ k)) (γSub k) ≤ ((r₀ + 2 : ℝ) : EReal) := by
      refine (hγSub k).trans (EReal.coe_le_coe_iff.mpr ?_)
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith [hmVal_le k]
    obtain ⟨φ, u', -, γ', -, hφ_mono, -, -, hu'_ae, -, -, hloc', -⟩ :=
      exists_subseq_compactness_kInfty hab hc₀ (fun k ↦ hε_pos (ψ k))
        (hε_lim.comp hψ_mono.tendsto_atTop) (uSeq ∘ ψ) γSub hγSub_bd
    have hu'_eq : u' = u := by
      refine AEEqFun.ext ?_
      filter_upwards [hu'_ae, hu_conv] with x hx1 hx2
      exact tendsto_nhds_unique hx1 (hx2.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    rw [← hu'_eq]
    have hlim_low := limitEnergyKInftyRelaxed_le_liminf hab hc₀
      (fun j ↦ hε_pos (ψ (φ j))) (hε_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop) hloc'
    have hupper_tend : Tendsto (fun j ↦
        ((mVal (φ j) + 1 / ((φ j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r₀ : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto r₀).comp ?_
      have ht := (hmVal_tend.comp hφ_mono.tendsto_atTop).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rwa [add_zero] at ht
    rw [minLimitEnergyKInfty_eq_iInf_relaxed hc₀.le u']
    refine (iInf_le _ γ').trans (hlim_low.trans ?_)
    calc liminf (fun j ↦ approxEnergyKInfty a b c₀ (ε (ψ (φ j)))
            (uSeq (ψ (φ j))) (γSub (φ j))) atTop
        ≤ limsup (fun j ↦ approxEnergyKInfty a b c₀ (ε (ψ (φ j)))
            (uSeq (ψ (φ j))) (γSub (φ j))) atTop := Filter.liminf_le_limsup
      _ ≤ limsup (fun j ↦ ((mVal (φ j) + 1 / ((φ j : ℝ) + 1) : ℝ) : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun j ↦ hγSub (φ j))
      _ = (r₀ : EReal) := hupper_tend.limsup_eq
  · push Not at hlt_top
    change minLimitEnergyKInfty a b c₀ u ≤ liminf fSeq atTop
    rw [top_le_iff.mp hlt_top]
    exact le_top

/-- Sequential `Γ`-limsup recovery sequence existence for unrestricted minimal energies (`K = ∞`,
`Corollary mainresult-K-infty`, `main.tex:523–525`): for every `u ∈ L⁰((a, b); EReal)` and every
positive sequence `ε_n → 0`, there exists `u_n → u` a.e. on `(a, b)` with
`limsup_{n → ∞} Ẽ_{ε_n}(u_n) ≤ Ẽ(u)`. -/
theorem exists_recovery_seq_minApproxEnergyKInfty {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) :
    ∃ uSeq : ℕ → L0ERealIoo a b,
      TendstoAEL0 a b uSeq u ∧
      limsup (fun n ↦ minApproxEnergyKInfty a b c₀ (ε n) (uSeq n)) atTop ≤
        minLimitEnergyKInfty a b c₀ u := by
  obtain ⟨uSeq, γSeq, hconv, hsup⟩ :=
    exists_recovery_seq_kInfty hab hc₀ hε_pos hε_lim u (optMeasureKInfty a b c₀ u)
  refine ⟨uSeq, hconv.1, ?_⟩
  rw [minLimitEnergyKInfty_eq_limitEnergyKInfty_optMeasure hc₀ u]
  exact (limsup_le_limsup (Eventually.of_forall fun n ↦
    by rw [minApproxEnergyKInfty_def]; exact iInf_le _ (γSeq n))).trans hsup

/-- Complete statement of `Corollary mainresult-K-infty` (`main.tex:523–525`) for `K = ∞`: along
any positive sequence `ε_n → 0`, the minimal energies `{minApproxEnergyKInfty a b c₀ (ε n)}`
`Γ`-converge to `minLimitEnergyKInfty a b c₀` with respect to almost-everywhere convergence on
`L⁰((a, b); EReal)`. -/
theorem gammaConvergence_minApproxEnergyKInfty {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    (∀ ⦃u : L0ERealIoo a b⦄ ⦃uSeq : ℕ → L0ERealIoo a b⦄,
      TendstoAEL0 a b uSeq u →
      minLimitEnergyKInfty a b c₀ u ≤
        liminf (fun n ↦ minApproxEnergyKInfty a b c₀ (ε n) (uSeq n)) atTop) ∧
    (∀ u : L0ERealIoo a b,
      ∃ uSeq : ℕ → L0ERealIoo a b,
        TendstoAEL0 a b uSeq u ∧
        limsup (fun n ↦ minApproxEnergyKInfty a b c₀ (ε n) (uSeq n)) atTop ≤
          minLimitEnergyKInfty a b c₀ u) :=
  ⟨fun _ _ hu ↦ minLimitEnergyKInfty_le_liminf hab hc₀ hε_pos hε_lim hu,
    fun u ↦ exists_recovery_seq_minApproxEnergyKInfty hab hc₀.le hε_pos hε_lim u⟩

end Papers.arxiv_2106_06470
