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

public import Papers.arxiv_2106_06470.GammaLiminf
public import Papers.arxiv_2106_06470.GammaLimsup

import Papers.arxiv_2106_06470.Compactness

/-!
# Main `Γ`-Convergence Theorem for Bounded Displacements (`K < ∞`) (`arXiv:2106.06470v2`)

Main continuous-parameter (`𝓝[>] 0`) and sequential (`ε_n → 0⁺`) `Γ`-convergence theorems for the
two-field eigendamage functionals `{E_ε}_{ε > 0}` toward `E` under an a priori `L^∞` bound
`K < ∞`, both in `L¹(a, b) × 𝓜(a, b)` equipped with the flat topology (`Theorem mainresult`,
`main.tex:450–462`) and in `L¹(a, b) × W^{-1,q}(a, b)` for `1 < q < ∞` (`main.tex:464`), verified
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».tendstoGammaFilter_nhdsGT_approxEnergyProd`: continuous-parameter
  filter `Γ`-convergence `TendstoGammaFilter (𝓝[>] 0) (approxEnergyProd ...) (limitEnergyProd ...)`
  in `L¹(a, b) × 𝓜(a, b)` (`Theorem mainresult`, `main.tex:450–462`).
- `Papers.«arxiv-2106.06470».tendstoGamma_approxEnergyProd`: sequential `Γ`-convergence
  `TauCeti.TendstoGamma` along any positive sequence `ε_n → 0`.
- `Papers.«arxiv-2106.06470».limitEnergy_le_liminf_approxEnergy`,
  `Papers.«arxiv-2106.06470».exists_recovery_seq_approxEnergy`,
  `Papers.«arxiv-2106.06470».seqGammaLiminf_eq_limitEnergy`,
  `Papers.«arxiv-2106.06470».seqGammaLimsup_eq_limitEnergy`,
  `Papers.«arxiv-2106.06470».gammaConvergence_finiteK`: explicit `(i)` `liminf` and `(ii)` `limsup`
  recovery statements and exact sequential `Γ`-limit identities of Theorem 2.1.
- `Papers.«arxiv-2106.06470».approxEnergyNegSobolev`,
  `Papers.«arxiv-2106.06470».limitEnergyNegSobolev`,
  `Papers.«arxiv-2106.06470».tendstoGammaFilter_nhdsGT_approxEnergyNegSobolev`,
  `Papers.«arxiv-2106.06470».tendstoGamma_approxEnergyNegSobolev`: `Γ`-convergence of `{E_ε}` to
  `E` in `L¹(a, b) × W^{-1,q}(a, b)` for `1 < q < ∞` (`main.tex:464`).

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned`, Theorem `mainresult` (`main.tex:450–462`) and
  its `L¹(a, b) × W^{-1,q}(a, b)` consequence (`main.tex:464`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Theorem 2.1 (`mainresult`): `Γ`-convergence in `L¹(a, b) × 𝓜(a, b)` (`K < ∞`) -/

/-- Continuous-parameter `Γ`-convergence of `approxEnergyProd a b c₀ K ε` to
`limitEnergyProd a b c₀ K` along `𝓝[>] (0 : ℝ)` on `L¹(a, b) × 𝓜(a, b)` equipped with the strong
`L¹` topology and flat norm (`Theorem mainresult`, `main.tex:450–462`). -/
theorem tendstoGammaFilter_nhdsGT_approxEnergyProd {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyProd a b c₀ K ε) (limitEnergyProd a b c₀ K) :=
  ⟨hasGammaLiminf_nhdsGT_approxEnergyProd hab hc₀,
    hasGammaLimsup_nhdsGT_approxEnergyProd hab hc₀.le⟩

/-- Sequential `Γ`-liminf inequality (`Theorem mainresult (i)`, `main.tex:453–456`): along any
positive sequence `ε_n → 0`, if `u_n → u` in `L¹(a, b)` and `γ_n → γ` in the flat norm, then
`E(u, γ) ≤ liminf_{n → ∞} E_{ε_n}(u_n, γ_n)`. -/
theorem limitEnergy_le_liminf_approxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uSeq : ℕ → L1Ioo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (hconv : TendstoL1Flat a b uSeq γSeq u γ) :
    limitEnergy a b c₀ K u γ ≤
      liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop := by
  refine (limitEnergy_le_seqGammaLiminf hab hc₀ hε_pos hε_lim u γ).trans ?_
  rw [seqGammaLiminf_def, seqGammaLiminfOn_def]
  exact iInf_le_of_le uSeq (iInf_le_of_le γSeq (iInf_le _ hconv))

/-- Sequential `Γ`-convergence `TauCeti.TendstoGamma` of `approxEnergyProd a b c₀ K (ε n)` to
`limitEnergyProd a b c₀ K` on `L¹(a, b) × 𝓜(a, b)` along any positive sequence `ε_n → 0`
(`Theorem mainresult`, `main.tex:450–462`). -/
theorem tendstoGamma_approxEnergyProd {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ approxEnergyProd a b c₀ K (ε n))
      (limitEnergyProd a b c₀ K) := by
  have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hinf : PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf atTop
      (fun n ↦ approxEnergyProd a b c₀ K (ε n)) (limitEnergyProd a b c₀ K) := by
    rintro ⟨u, μ⟩ pSeq hp
    exact limitEnergy_le_liminf_approxEnergy hab hc₀ hε_pos hε_lim
      ⟨(continuous_fst.tendsto _).comp hp, (continuous_snd.tendsto _).comp hp⟩
  have hsup : PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup atTop
      (fun n ↦ approxEnergyProd a b c₀ K (ε n)) (limitEnergyProd a b c₀ K) :=
    (hasGammaLimsup_nhdsGT_approxEnergyProd hab hc₀.le).comp_tendsto hε_gt
  exact (PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff.mp ⟨hinf, hsup⟩)

/-- Sequential `Γ`-limsup recovery sequence existence (`Theorem mainresult (ii)`,
`main.tex:457–460`): for every `(u, γ) ∈ L¹(a, b) × 𝓜(a, b)` and every positive sequence
`ε_n → 0`, there exists `(u_n, γ_n)` converging to `(u, γ)` in `L¹(a, b) × 𝓜(a, b)` (flat norm)
with `limsup_{n → ∞} E_{ε_n}(u_n, γ_n) ≤ E(u, γ)`. -/
theorem exists_recovery_seq_approxEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    ∃ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
      TendstoL1Flat a b uSeq γSeq u γ ∧
      limsup (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop ≤
        limitEnergy a b c₀ K u γ := by
  have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  obtain ⟨pSeq, hp_tend, hp_sup⟩ :=
    ((hasGammaLimsup_nhdsGT_approxEnergyProd hab hc₀).comp_tendsto hε_gt).exists_tendsto_limsup_le
      (u, FlatMeasureIoo.ofSignedMeasure γ)
  exact ⟨fun n ↦ (pSeq n).1, fun n ↦ (pSeq n).2.toSignedMeasure,
    ⟨(continuous_fst.tendsto _).comp hp_tend, (continuous_snd.tendsto _).comp hp_tend⟩, hp_sup⟩

/-- Exact equality `E'(u, γ) = E(u, γ)` for the sequential `Γ`-lower limit (`K < ∞`, `0 < c₀`). -/
theorem seqGammaLiminf_eq_limitEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLiminf a b c₀ K ε u γ = limitEnergy a b c₀ K u γ := by
  refine le_antisymm ?_ (limitEnergy_le_seqGammaLiminf hab hc₀ hε_pos hε_lim u γ)
  rw [seqGammaLiminf_eq_gammaLiminf]
  refine (TauCeti.gammaLiminf_le_gammaLimsup _ _).trans ?_
  rw [← seqGammaLimsup_eq_gammaLimsup]
  exact seqGammaLimsup_le_limitEnergy hab hc₀.le hε_pos hε_lim u γ

/-- Exact equality `E''(u, γ) = E(u, γ)` for the sequential `Γ`-upper limit (`K < ∞`, `0 < c₀`). -/
theorem seqGammaLimsup_eq_limitEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsup a b c₀ K ε u γ = limitEnergy a b c₀ K u γ := by
  refine le_antisymm (seqGammaLimsup_le_limitEnergy hab hc₀.le hε_pos hε_lim u γ) ?_
  rw [← seqGammaLiminf_eq_limitEnergy hab hc₀ hε_pos hε_lim u γ,
    seqGammaLiminf_eq_gammaLiminf, seqGammaLimsup_eq_gammaLimsup]
  exact TauCeti.gammaLiminf_le_gammaLimsup _ _

/-- Complete statement of `Theorem mainresult` (`main.tex:450–462`) for `K < ∞` and `0 < c₀`:
along any positive sequence `ε_n → 0`, `{E_{ε_n}}` satisfies both `(i)` the `Γ`-liminf inequality
and `(ii)` existence of `Γ`-limsup recovery sequences in `L¹(a, b) × 𝓜(a, b)`, with
`seqGammaLiminf = seqGammaLimsup = limitEnergy`. -/
theorem gammaConvergence_finiteK {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    (∀ ⦃u : L1Ioo a b⦄ ⦃γ : SignedMeasure (Ioo a b)⦄
      ⦃uSeq : ℕ → L1Ioo a b⦄ ⦃γSeq : ℕ → SignedMeasure (Ioo a b)⦄,
      TendstoL1Flat a b uSeq γSeq u γ →
      limitEnergy a b c₀ K u γ ≤
        liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop) ∧
    (∀ (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)),
      ∃ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
        TendstoL1Flat a b uSeq γSeq u γ ∧
        limsup (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop ≤
          limitEnergy a b c₀ K u γ) ∧
    (∀ (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)),
      seqGammaLiminf a b c₀ K ε u γ = limitEnergy a b c₀ K u γ ∧
      seqGammaLimsup a b c₀ K ε u γ = limitEnergy a b c₀ K u γ) :=
  ⟨fun _ _ _ _ hconv ↦ limitEnergy_le_liminf_approxEnergy hab hc₀ hε_pos hε_lim hconv,
    fun u γ ↦ exists_recovery_seq_approxEnergy hab hc₀.le hε_pos hε_lim u γ,
    fun u γ ↦ ⟨seqGammaLiminf_eq_limitEnergy hab hc₀ hε_pos hε_lim u γ,
      seqGammaLimsup_eq_limitEnergy hab hc₀ hε_pos hε_lim u γ⟩⟩

/-! ### 2. Consequence in `L¹(a, b) × W^{-1,q}(a, b)` for `1 < q < ∞` (`main.tex:464`) -/

/-- Product-space wrapper for `approxEnergy` on `L1Ioo a b × NegSobolevMeasureIoo hab q'`. -/
noncomputable def approxEnergyNegSobolev {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] (c₀ K ε : ℝ)
    (p : L1Ioo a b × NegSobolevMeasureIoo hab q') : EReal :=
  approxEnergy a b c₀ K ε p.1 p.2.toSignedMeasure

/-- Product-space wrapper for `limitEnergy` on `L1Ioo a b × NegSobolevMeasureIoo hab q'`. -/
noncomputable def limitEnergyNegSobolev {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] (c₀ K : ℝ)
    (p : L1Ioo a b × NegSobolevMeasureIoo hab q') : EReal :=
  limitEnergy a b c₀ K p.1 p.2.toSignedMeasure

/-- Evaluation identity for `approxEnergyNegSobolev`. -/
@[simp] theorem approxEnergyNegSobolev_apply {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] (c₀ K ε : ℝ)
    (p : L1Ioo a b × NegSobolevMeasureIoo hab q') :
    approxEnergyNegSobolev hab q' c₀ K ε p = approxEnergy a b c₀ K ε p.1 p.2.toSignedMeasure := by
  rw [approxEnergyNegSobolev]

/-- Evaluation identity for `limitEnergyNegSobolev`. -/
@[simp] theorem limitEnergyNegSobolev_apply {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] (c₀ K : ℝ)
    (p : L1Ioo a b × NegSobolevMeasureIoo hab q') :
    limitEnergyNegSobolev hab q' c₀ K p = limitEnergy a b c₀ K p.1 p.2.toSignedMeasure := by
  rw [limitEnergyNegSobolev]

/-- Continuity of the canonical inclusion `NegSobolevMeasureIoo hab q' → FlatMeasureIoo a b`. -/
theorem continuous_flat_of_negSobolev {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] :
    Continuous (fun μ : NegSobolevMeasureIoo hab q' ↦
      FlatMeasureIoo.ofSignedMeasure μ.toSignedMeasure) := by
  let L : NegSobolevMeasureIoo hab q' →ₗ[ℝ] FlatMeasureIoo a b :=
    { toFun := fun μ ↦ FlatMeasureIoo.ofSignedMeasure μ.toSignedMeasure
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let C : ℝ := 2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal
  exact (L.mkContinuous C fun μ ↦
    flatNormIoo_le_const_mul_negSobolevNormIoo hab (Fact.out : q' < ⊤).ne μ.toSignedMeasure
    ).continuous

/-- Continuous-parameter `Γ`-liminf bound along `𝓝[>] (0 : ℝ)` in `L¹(a, b) × W^{-1,q}(a, b)`
(`main.tex:464`). -/
theorem hasGammaLiminf_nhdsGT_approxEnergyNegSobolev {a b c₀ K : ℝ} (hab : a < b)
    (q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyNegSobolev hab q' c₀ K ε)
      (limitEnergyNegSobolev hab q' c₀ K) := by
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLiminf_iff]
  rintro ⟨u, ν⟩ p hp
  have hflat : Tendsto (fun ε ↦
      ((p ε).1, FlatMeasureIoo.ofSignedMeasure (p ε).2.toSignedMeasure)) (𝓝[>] 0)
      (𝓝 (u, FlatMeasureIoo.ofSignedMeasure ν.toSignedMeasure)) :=
    ((continuous_fst.tendsto _).comp hp).prodMk_nhds
      (((continuous_flat_of_negSobolev hab q').tendsto _).comp ((continuous_snd.tendsto _).comp hp))
  exact (hasGammaLiminf_nhdsGT_approxEnergyProd hab hc₀).le_liminf hflat

/-- Continuous-parameter `Γ`-limsup bound along `𝓝[>] (0 : ℝ)` in `L¹(a, b) × W^{-1,q}(a, b)`
for `1 < q < ∞` (`[q.HolderConjugate q']`, `q ≠ ⊤`, `q' < ⊤`; `main.tex:464`), upgrading any
flat-topology recovery family via `Theorem com` (`exists_subseq_compactness`). -/
theorem hasGammaLimsup_nhdsGT_approxEnergyNegSobolev {a b c₀ K : ℝ} (hab : a < b)
    (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'] (hq_top : q ≠ ⊤)
    (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyNegSobolev hab q' c₀ K ε)
      (limitEnergyNegSobolev hab q' c₀ K) := by
  classical
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLimsup_iff]
  rintro ⟨u, ν⟩
  let γ : SignedMeasure (Ioo a b) := ν.toSignedMeasure
  by_cases hadm : IsLimitAdmissible a b K u γ
  · rcases (isLimitAdmissible_iff a b K u γ).mp hadm with ⟨hu, hK, g, hg, hγ, hl2⟩
    obtain ⟨qFam, hq_tend, hq_sup⟩ :=
      (hasGammaLimsup_nhdsGT_approxEnergyProd hab hc₀.le).exists_tendsto_limsup_le
        (u, FlatMeasureIoo.ofSignedMeasure γ)
    let pFam : ℝ → L1Ioo a b × NegSobolevMeasureIoo hab q' := fun ε ↦
      ((qFam ε).1, NegSobolevMeasureIoo.ofSignedMeasure (qFam ε).2.toSignedMeasure)
    have hE_fin : limitEnergy a b c₀ K u γ < ⊤ := by
      rw [hγ, limitEnergy_eq_of_admissible hc₀.le hu hK hg hl2]
      exact EReal.coe_lt_top _
    have hsup_lt_top :
        limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qFam ε)) (𝓝[>] (0 : ℝ)) < ⊤ :=
      lt_of_le_of_lt hq_sup hE_fin
    let C₀ : ℝ :=
      (limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qFam ε)) (𝓝[>] (0 : ℝ))).toReal + 1
    have hev_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        approxEnergy a b c₀ K ε (qFam ε).1 (qFam ε).2.toSignedMeasure ≤ (C₀ : EReal) := by
      have hlt : limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qFam ε)) (𝓝[>] (0 : ℝ)) <
          (C₀ : EReal) := by
        cases hval : limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qFam ε)) (𝓝[>] (0 : ℝ)) with
        | bot => exact EReal.bot_lt_coe C₀
        | coe r =>
          dsimp only [C₀]; rw [hval, EReal.toReal_coe]
          exact EReal.coe_lt_coe_iff.mpr (lt_add_one r)
        | top => rw [hval] at hsup_lt_top; exact (lt_irrefl ⊤ hsup_lt_top).elim
      exact (eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ h.le
    have hp2_tend : Tendsto (fun ε ↦ (pFam ε).2) (𝓝[>] (0 : ℝ)) (𝓝 ν) := by
      rw [Filter.tendsto_iff_seq_tendsto]
      intro εSeq hεSeq
      have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
        (tendsto_nhdsWithin_iff.mp hεSeq).1
      have hε_pos_ev : ∀ᶠ n in atTop, 0 < εSeq n :=
        (tendsto_nhdsWithin_iff.mp hεSeq).2
      have hbd_ev : ∀ᶠ n in atTop,
          approxEnergy a b c₀ K (εSeq n) (qFam (εSeq n)).1
            (qFam (εSeq n)).2.toSignedMeasure ≤ (C₀ : EReal) :=
        hev_bd.filter_mono hεSeq
      have hflat_seq : Tendsto (fun n ↦ (qFam (εSeq n)).2) atTop
          (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) :=
        ((continuous_snd.tendsto _).comp hq_tend).comp hεSeq
      by_contra hnot_tend
      rw [Metric.tendsto_atTop] at hnot_tend
      push Not at hnot_tend
      obtain ⟨r, hr_pos, hfreq_r⟩ := hnot_tend
      have hfreq : ∃ᶠ n in atTop, 0 < εSeq n ∧
          approxEnergy a b c₀ K (εSeq n) (qFam (εSeq n)).1
            (qFam (εSeq n)).2.toSignedMeasure ≤ (C₀ : EReal) ∧
          r ≤ dist ((pFam (εSeq n)).2) ν := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hε_pos_ev.and hbd_ev)
        obtain ⟨n, hn_ge, hn_r⟩ := hfreq_r (max N N₁)
        exact ⟨n, (le_max_left N N₁).trans hn_ge,
          (hN₁ n ((le_max_right N N₁).trans hn_ge)).1,
          (hN₁ n ((le_max_right N N₁).trans hn_ge)).2, hn_r⟩
      obtain ⟨ψ, hψ_mono, hψ_props⟩ := Filter.extraction_of_frequently_atTop hfreq
      obtain ⟨φ, -, γ', -, hφ_mono, -, -, -, -, -, hneg_sub, hflat_sub, -⟩ :=
        exists_subseq_compactness hab hc₀ (fun k ↦ (hψ_props k).1)
          (hε_lim.comp hψ_mono.tendsto_atTop)
          (fun k ↦ (qFam (εSeq (ψ k))).1)
          (fun k ↦ (qFam (εSeq (ψ k))).2.toSignedMeasure)
          (fun k ↦ (hψ_props k).2.1)
      have hγ'_eq : γ' = γ := congrArg FlatMeasureIoo.toSignedMeasure <|
        tendsto_nhds_unique hflat_sub
          (hflat_seq.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
      subst hγ'_eq
      have hneg_lim : Tendsto (fun j ↦ (pFam (εSeq (ψ (φ j)))).2) atTop (𝓝 ν) := by
        have hν_eq : NegSobolevMeasureIoo.ofSignedMeasure γ = ν := rfl
        simpa only [pFam, hν_eq] using hneg_sub q q' hq_top
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hneg_lim r hr_pos
      exact (hJ J le_rfl).not_ge (hψ_props (φ J)).2.2
    refine ⟨pFam, (((continuous_fst.tendsto _).comp hq_tend).prodMk_nhds hp2_tend), hq_sup⟩
  · refine ⟨fun _ ↦ (u, ν), tendsto_const_nhds, ?_⟩
    rw [limitEnergyNegSobolev_apply, limitEnergy_of_not_admissible hadm]
    exact le_top

/-- Continuous-parameter `Γ`-convergence of `approxEnergyNegSobolev hab q' c₀ K ε` to
`limitEnergyNegSobolev hab q' c₀ K` along `𝓝[>] (0 : ℝ)` in `L¹(a, b) × W^{-1,q}(a, b)` for
`1 < q < ∞` (`main.tex:464`). -/
theorem tendstoGammaFilter_nhdsGT_approxEnergyNegSobolev {a b c₀ K : ℝ} (hab : a < b)
    (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'] (hq_top : q ≠ ⊤)
    (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyNegSobolev hab q' c₀ K ε)
      (limitEnergyNegSobolev hab q' c₀ K) :=
  ⟨hasGammaLiminf_nhdsGT_approxEnergyNegSobolev hab q' hc₀,
    hasGammaLimsup_nhdsGT_approxEnergyNegSobolev hab q q' hq_top hc₀⟩

/-- Sequential `Γ`-convergence `TauCeti.TendstoGamma` of `approxEnergyNegSobolev` to
`limitEnergyNegSobolev` in `L¹(a, b) × W^{-1,q}(a, b)` (`1 < q < ∞`) along any positive sequence
`ε_n → 0` (`main.tex:464`). -/
theorem tendstoGamma_approxEnergyNegSobolev {a b c₀ K : ℝ} (hab : a < b)
    (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'] (hq_top : q ≠ ⊤)
    (hc₀ : 0 < c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ approxEnergyNegSobolev hab q' c₀ K (ε n))
      (limitEnergyNegSobolev hab q' c₀ K) := by
  have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hinf : PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf atTop
      (fun n ↦ approxEnergyNegSobolev hab q' c₀ K (ε n))
      (limitEnergyNegSobolev hab q' c₀ K) := by
    rintro ⟨u, ν⟩ pSeq hp
    have hflat_conv : TendstoL1Flat a b (fun n ↦ (pSeq n).1)
        (fun n ↦ (pSeq n).2.toSignedMeasure) u ν.toSignedMeasure :=
      ⟨(continuous_fst.tendsto _).comp hp,
        ((continuous_flat_of_negSobolev hab q').tendsto _).comp
          ((continuous_snd.tendsto _).comp hp)⟩
    exact limitEnergy_le_liminf_approxEnergy hab hc₀ hε_pos hε_lim hflat_conv
  have hsup : PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup atTop
      (fun n ↦ approxEnergyNegSobolev hab q' c₀ K (ε n))
      (limitEnergyNegSobolev hab q' c₀ K) :=
    (hasGammaLimsup_nhdsGT_approxEnergyNegSobolev hab q q' hq_top hc₀).comp_tendsto hε_gt
  exact PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff.mp ⟨hinf, hsup⟩

end Papers.arxiv_2106_06470
