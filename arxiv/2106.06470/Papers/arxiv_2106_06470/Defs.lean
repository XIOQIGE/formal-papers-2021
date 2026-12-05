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


public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2106_06470.GridSelection
public import Papers.arxiv_2106_06470.Spaces

import PaperLib.Analysis.BoundedVariation.BraidesLemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Variational Energies (`K < ∞`) and `Γ`-Lower Limit (`arXiv:2106.06470v2`)

Localized and global cohesive, approximate, limiting, and minimal energies for `K < ∞`
(`cohesiveEnergy`, `approxEnergyOn`, `approxEnergy`, `limitEnergyOn`, `limitEnergy`,
`optMeasure`, `minApproxEnergy`, `minLimitEnergy`), Remark `L2assumptions`, eq. `optgamma`,
and localized sequential `Γ`-lower limit properties (`seqGammaLiminfOn`, `seqGammaLiminf`,
`seqGammaLimsup`, Remark `remark_properties_lower_limit`).

## Main declarations

- `Papers.«arxiv-2106.06470».cohesiveEnergy`, `approxEnergyOn`, `approxEnergy`, `limitEnergyOn`,
  `limitEnergy`, `optDensity`, `optMeasure`, `minApproxEnergy`, `minLimitEnergy`.
- `Papers.«arxiv-2106.06470».isLimitAdmissible_iff_bvDeriv_sub_density`,
  `limitEnergy_optMeasure_eq_cohesiveEnergy`, `minLimitEnergy_eq_limitEnergy_optMeasure`.
- `Papers.«arxiv-2106.06470».TendstoL1Flat`, `seqGammaLiminfOn`, `seqGammaLiminf`,
  `seqGammaLimsup`, `seqGammaLiminf_eq_gammaLiminf`, `seqGammaLimsup_eq_gammaLimsup`,
  `seqGammaLiminfOn_mono`, `seqGammaLiminfOn_superadditive`, `measure_le_seqGammaLiminfOn_of_Ioo`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned` (lines 419–468, 511–522), Remark `L2assumptions`
  (lines 748–750), Section `sec: estimate from below 1d`, Remark `remark_properties_lower_limit`
  (lines 763–800), Section `sec: minimal energies 1d`, eq. `optgamma` (lines 1557–1560).

## Formalization notes

None.
-/

@[expose] public section
open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 3. Localized and global energies (`K < ∞`), `γ^{\mathrm{opt}}`, and minimal energies -/

/-- Measurability of `nonlocalAvg a b ε g` on `ℝ` when `g` is integrable on `(a, b)`. -/
theorem measurable_nonlocalAvg {a b ε : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    Measurable (nonlocalAvg a b ε g) := by
  let h : ℝ → ℝ := (Ioo a b).indicator (fun t ↦ |g t|)
  have hh_int : Integrable h volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg.norm
  let α : ℝ → ℝ := fun x ↦ max (x - ε) a
  let β : ℝ → ℝ := fun x ↦ max (α x) (min (x + ε) b)
  have hα_cont : Continuous α := (continuous_id.sub continuous_const).max continuous_const
  have hβ_cont : Continuous β :=
    hα_cont.max ((continuous_id.add continuous_const).min continuous_const)
  have hint_eq (x : ℝ) : ∫ t in nonlocalWindow a b ε x, |g t| = ∫ t in (α x)..(β x), h t := by
    rw [nonlocalWindow_eq_Ioo]; dsimp only [β]
    rcases lt_or_ge (α x) (min (x + ε) b) with hlt | hge
    · rw [max_eq_right hlt.le, intervalIntegral.integral_of_le hlt.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_mem : t ∈ Ioo a b :=
        ⟨(le_max_right (x - ε) a).trans_lt ht.1, ht.2.trans_le (min_le_right (x + ε) b)⟩
      exact (indicator_of_mem ht_mem (fun s ↦ |g s|)).symm
    · rw [max_eq_left hge, intervalIntegral.integral_same, Ioo_eq_empty_of_le hge,
        setIntegral_empty]
  have hprim : Continuous (fun y ↦ ∫ t in a..y, h t) :=
    hh_int.continuous_primitive a
  have hcont_int : Continuous (fun x ↦ ∫ t in nonlocalWindow a b ε x, |g t|) := by
    refine ((hprim.comp hβ_cont).sub (hprim.comp hα_cont)).congr fun x ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := α x) (c := β x)
      hh_int.intervalIntegrable hh_int.intervalIntegrable
    rw [hint_eq x]; change (∫ t in a..β x, h t) - (∫ t in a..α x, h t) = _; linarith
  have hcont_vol : Continuous (fun x ↦ volume.real (nonlocalWindow a b ε x)) := by
    simp only [volume_real_nonlocalWindow]
    exact (((continuous_id.add continuous_const).min continuous_const).sub hα_cont).max
      continuous_const
  exact hcont_vol.measurable.inv.mul hcont_int.measurable

private lemma integrableOn_cohesiveF_nonlocalAvg_of_nonneg {a b c₀ ε : ℝ}
    (hc₀ : 0 ≤ c₀) (hε : 0 ≤ ε) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    {A : Set ℝ} (hA : A ⊆ Ioo a b) :
    IntegrableOn (fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) A volume := by
  have hA_fin : volume A < ⊤ :=
    (measure_mono hA).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  refine Integrable.mono' (integrableOn_const (C := c₀) hA_fin.ne)
    ((continuous_cohesiveF c₀).measurable.comp
      (measurable_const.mul (measurable_nonlocalAvg hg))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (cohesiveF_nonneg hc₀ (mul_nonneg hε (nonlocalAvg_nonneg a b ε g x)))]
  exact cohesiveF_le_const hc₀ _

private lemma summable_cohesiveF_jump {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀) {u : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) :
    Summable (fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2)) := by
  rcases le_or_gt b a with hba | hab
  · have : IsEmpty (approxJumpSet a b u) :=
      ⟨fun ⟨x, hx⟩ ↦ by have h0 := hx.1; rwa [Ioo_eq_empty_of_le hba] at h0⟩
    exact summable_empty
  · obtain ⟨-, hsum, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
    exact Summable.of_nonneg_of_le (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
      (fun _ ↦ (cohesiveF_le_mul hc₀ _).trans_eq (by ring)) (hsum.mul_left (c₀ / 2))

private lemma lintegral_ofReal_congr_setIntegral {a b : ℝ} {f₁ f₂ : ℝ → ℝ} {A : Set ℝ}
    (hA : A ⊆ Ioo a b) (hae : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hf₂ : IntegrableOn f₂ A volume) (hnn : ∀ x, 0 ≤ f₂ x) :
    (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal (f₁ x)) = ENNReal.ofReal (∫ x in A, f₂ x) := by
  rw [inter_eq_left.mpr hA, lintegral_congr_ae
    ((ae_restrict_of_ae_restrict_of_subset hA hae).mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
    ← ofReal_integral_eq_lintegral_ofReal hf₂ (ae_of_all _ hnn)]

private lemma coe_ennreal_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (ENNReal.ofReal r : EReal) = r := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

/-- Finite real value of the one-field cohesive energy `F(u)` (`eq. GF1d`). -/
noncomputable def cohesiveEnergyReal (a b c₀ : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ x in Ioo a b, psi c₀ |bvACDeriv a b u x|) +
    2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
    c₀ * (bvCantorPart a b u).radonNorm
/-- Extended-real one-field cohesive energy `F(u)` on `L¹(a, b)` (`eq. GF1d`). -/
noncomputable def cohesiveEnergy (a b c₀ : ℝ) (u : L1Ioo a b) : EReal := by
  classical exact if MemBV volume (iooOpens a b) u then (cohesiveEnergyReal a b c₀ u : EReal) else ⊤
/-- Admissibility predicate for finite approximate energy `E_ε(u, γ)` (`K < ∞`). -/
def IsApproxAdmissible (a b K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) : Prop :=
  MemW11Ioo a b u ∧ MemLinftyLe a b K u ∧
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧ γ = lebesgueDensityMeasure a b g ∧
      MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))
/-- `ℝ≥0∞`-valued localized approximate energy `E_ε(u, γ, A)` (`K < ∞`). -/
noncomputable def approxEnergyOnENNReal (a b c₀ K ε : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if IsApproxAdmissible a b K u γ then
    let g := measureACDensity a b γ
    (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal ((bvACDeriv a b u x - g x) ^ 2)) + ENNReal.ofReal ε⁻¹ *
      ∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal (cohesiveF c₀ (ε * nonlocalAvg a b ε g x))
  else ⊤
/-- Localized approximate energy `E_ε(u, γ, A)` valued in `EReal` (`K < ∞`). -/
noncomputable def approxEnergyOn (a b c₀ K ε : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : EReal :=
  (approxEnergyOnENNReal a b c₀ K ε u γ A).toEReal
/-- `ℝ≥0∞`-valued global approximate energy `E_ε(u, γ)` on `(a, b)` (`K < ∞`). -/
noncomputable def approxEnergyENNReal (a b c₀ K ε : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : ℝ≥0∞ := approxEnergyOnENNReal a b c₀ K ε u γ (Ioo a b)
/-- Global approximate energy `E_ε(u, γ)` on `L¹(a, b) × 𝓜(a, b)` (`K < ∞`). -/
noncomputable def approxEnergy (a b c₀ K ε : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal := approxEnergyOn a b c₀ K ε u γ (Ioo a b)
/-- Admissibility predicate for finite limiting energy `E(u, γ)` (`K < ∞`). -/
def IsLimitAdmissible (a b K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) : Prop :=
  MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u ∧
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧
      γ = bvSingularPart a b u + lebesgueDensityMeasure a b g ∧
      MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))
/-- `ℝ≥0∞`-valued localized limiting energy `E(u, γ, A)` (`K < ∞`). -/
noncomputable def limitEnergyOnENNReal (a b c₀ K : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if IsLimitAdmissible a b K u γ then
    let g := measureACDensity a b γ
    (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal ((bvACDeriv a b u x - g x) ^ 2)) +
      ENNReal.ofReal c₀ * (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal |g x|) +
      2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))) +
      ENNReal.ofReal c₀ * (bvCantorPart a b u).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' A)
  else ⊤
/-- Localized limiting energy `E(u, γ, A)` valued in `EReal` (`K < ∞`). -/
noncomputable def limitEnergyOn (a b c₀ K : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : EReal :=
  (limitEnergyOnENNReal a b c₀ K u γ A).toEReal
/-- `ℝ≥0∞`-valued global limiting energy `E(u, γ)` (`K < ∞`). -/
noncomputable def limitEnergyENNReal (a b c₀ K : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : ℝ≥0∞ := limitEnergyOnENNReal a b c₀ K u γ (Ioo a b)
/-- Global limiting energy `E(u, γ)` on `L¹(a, b) × 𝓜(a, b)` (`K < ∞`). -/
noncomputable def limitEnergy (a b c₀ K : ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal := limitEnergyOn a b c₀ K u γ (Ioo a b)
/-- Optimal eigendeformation density `g*(x) = gOpt c₀ (u'(x))` (`eq. gammaaopt`). -/
noncomputable def optDensity (a b c₀ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  gOpt c₀ (bvACDeriv a b u x)
/-- Optimal eigendeformation measure `γ^{\mathrm{opt}} = D^s u + g* ℒ¹`. -/
noncomputable def optMeasure (a b c₀ : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  bvSingularPart a b u + lebesgueDensityMeasure a b (optDensity a b c₀ u)
/-- Constrained Lussardi–Vitali approximate energy `F_ε(u) = E_ε(u, u' ℒ¹)`. -/
noncomputable def constrainedApproxEnergy (a b c₀ K ε : ℝ) (u : L1Ioo a b) : EReal :=
  approxEnergy a b c₀ K ε u (lebesgueDensityMeasure a b (bvACDeriv a b u))
/-- Constrained Lussardi–Vitali limiting energy `E(u, Du)`. -/
noncomputable def constrainedLimitEnergy (a b c₀ K : ℝ) (u : L1Ioo a b) : EReal :=
  limitEnergy a b c₀ K u (bvDeriv a b u)
/-- Minimal approximate energy `Ẽ_ε(u) = inf_{γ ∈ 𝓜(a,b)} E_ε(u, γ)`
(`eq. def_minimal_energy_eps`). -/
noncomputable def minApproxEnergy (a b c₀ K ε : ℝ) (u : L1Ioo a b) : EReal :=
  ⨅ γ : SignedMeasure (Ioo a b), approxEnergy a b c₀ K ε u γ
/-- Minimal limiting energy `Ẽ(u) = inf_{g ∈ L¹(a,b)} E(u, D^s u + g ℒ¹)`
(`eq. def_minimal_energy_limit`). -/
noncomputable def minLimitEnergy (a b c₀ K : ℝ) (u : L1Ioo a b) : EReal :=
  ⨅ g : L1Ioo a b, limitEnergy a b c₀ K u (bvSingularPart a b u + lebesgueDensityMeasure a b g)

section EnergiesAPI
variable {a b c₀ K ε : ℝ}
/-- Unfolding identity for `cohesiveEnergyReal`. -/
theorem cohesiveEnergyReal_def (a b c₀ : ℝ) (u : ℝ → ℝ) :
    cohesiveEnergyReal a b c₀ u = (∫ x in Ioo a b, psi c₀ |bvACDeriv a b u x|) +
      2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
      c₀ * (bvCantorPart a b u).radonNorm := rfl
/-- Defining equivalence for `IsApproxAdmissible`. -/
theorem isApproxAdmissible_iff (a b K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    IsApproxAdmissible a b K u γ ↔ MemW11Ioo a b u ∧ MemLinftyLe a b K u ∧
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧ γ = lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)) := Iff.rfl
/-- Evaluation of `approxEnergyOnENNReal` on admissible pairs. -/
theorem approxEnergyOnENNReal_of_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : IsApproxAdmissible a b K u γ) (A : Set ℝ) :
    approxEnergyOnENNReal a b c₀ K ε u γ A =
      (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal ((bvACDeriv a b u x - measureACDensity a b γ x) ^ 2)) +
        ENNReal.ofReal ε⁻¹ * ∫⁻ x in A ∩ Ioo a b,
          ENNReal.ofReal (cohesiveF c₀ (ε * nonlocalAvg a b ε (measureACDensity a b γ) x)) := by
  classical rw [approxEnergyOnENNReal, ite_eq_left h]
/-- Evaluation of `approxEnergyOnENNReal` outside `IsApproxAdmissible`. -/
theorem approxEnergyOnENNReal_of_not_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsApproxAdmissible a b K u γ) (A : Set ℝ) :
    approxEnergyOnENNReal a b c₀ K ε u γ A = ⊤ := by
  classical rw [approxEnergyOnENNReal, ite_eq_right h]
/-- Unfolding identity for `approxEnergyOn`. -/
theorem approxEnergyOn_def (a b c₀ K ε : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b))
    (A : Set ℝ) :
    approxEnergyOn a b c₀ K ε u γ A = (approxEnergyOnENNReal a b c₀ K ε u γ A).toEReal := rfl
/-- Unfolding identity for `approxEnergyENNReal`. -/
theorem approxEnergyENNReal_def (a b c₀ K ε : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    approxEnergyENNReal a b c₀ K ε u γ = approxEnergyOnENNReal a b c₀ K ε u γ (Ioo a b) := rfl
/-- Unfolding identity for `approxEnergy`. -/
theorem approxEnergy_def (a b c₀ K ε : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    approxEnergy a b c₀ K ε u γ = approxEnergyOn a b c₀ K ε u γ (Ioo a b) := rfl
/-- Defining equivalence for `IsLimitAdmissible`. -/
theorem isLimitAdmissible_iff (a b K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    IsLimitAdmissible a b K u γ ↔ MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u ∧
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧
        γ = bvSingularPart a b u + lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)) := Iff.rfl
/-- Unfolding identity for `limitEnergyOn`. -/
theorem limitEnergyOn_def (a b c₀ K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b))
    (A : Set ℝ) :
    limitEnergyOn a b c₀ K u γ A = (limitEnergyOnENNReal a b c₀ K u γ A).toEReal := rfl
/-- Unfolding identity for `limitEnergyENNReal`. -/
theorem limitEnergyENNReal_def (a b c₀ K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergyENNReal a b c₀ K u γ = limitEnergyOnENNReal a b c₀ K u γ (Ioo a b) := rfl
/-- Unfolding identity for `limitEnergy`. -/
theorem limitEnergy_def (a b c₀ K : ℝ) (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergy a b c₀ K u γ = limitEnergyOn a b c₀ K u γ (Ioo a b) := rfl
/-- Evaluation identity for `optDensity`. -/
theorem optDensity_apply (a b c₀ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    optDensity a b c₀ u x = gOpt c₀ (bvACDeriv a b u x) := rfl
/-- Unfolding identity for `optMeasure`. -/
theorem optMeasure_def (a b c₀ : ℝ) (u : ℝ → ℝ) :
    optMeasure a b c₀ u = bvSingularPart a b u + lebesgueDensityMeasure a b (optDensity a b c₀ u) :=
  rfl
/-- Unfolding identity for `minApproxEnergy`. -/
theorem minApproxEnergy_def (a b c₀ K ε : ℝ) (u : L1Ioo a b) :
    minApproxEnergy a b c₀ K ε u = ⨅ γ : SignedMeasure (Ioo a b), approxEnergy a b c₀ K ε u γ :=
  rfl
/-- Unfolding identity for `minLimitEnergy`. -/
theorem minLimitEnergy_def (a b c₀ K : ℝ) (u : L1Ioo a b) :
    minLimitEnergy a b c₀ K u = ⨅ g : L1Ioo a b,
      limitEnergy a b c₀ K u (bvSingularPart a b u + lebesgueDensityMeasure a b g) := rfl

/-- Congruence of `cohesiveEnergyReal` under a.e. equality of `BV(a, b)` functions. -/
theorem cohesiveEnergyReal_congr_ae {u₁ u₂ : ℝ → ℝ} (hu₁ : MemBV volume (iooOpens a b) u₁)
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    cohesiveEnergyReal a b c₀ u₁ = cohesiveEnergyReal a b c₀ u₂ := by
  have htsum : (∑' x : approxJumpSet a b u₁, cohesiveF c₀ (|approxJump u₁ x.1| / 2)) =
      ∑' x : approxJumpSet a b u₂, cohesiveF c₀ (|approxJump u₂ x.1| / 2) := by
    rw [tsum_subtype (approxJumpSet a b u₁) (fun x ↦ cohesiveF c₀ (|approxJump u₁ x| / 2)),
      tsum_subtype (approxJumpSet a b u₂) (fun x ↦ cohesiveF c₀ (|approxJump u₂ x| / 2))]
    refine tsum_congr fun x ↦ ?_; rw [← approxJumpSet_congr_ae_of_memBV hu₁ h]
    by_cases hx : x ∈ approxJumpSet a b u₁
    · rw [indicator_of_mem hx, indicator_of_mem hx, approxJump_congr_ae_of_memBV hu₁ h hx.1]
    · simp [hx]
  rw [cohesiveEnergyReal, cohesiveEnergyReal, bvACDeriv_congr_ae h, htsum, bvCantorPart_congr_ae h]
/-- Evaluation of `cohesiveEnergy` on `u ∈ BV(a, b)`. -/
theorem cohesiveEnergy_of_memBV {u : L1Ioo a b} (hu : MemBV volume (iooOpens a b) u) :
    cohesiveEnergy a b c₀ u = (cohesiveEnergyReal a b c₀ u : EReal) := by
  classical rw [cohesiveEnergy, ite_eq_left hu]
/-- Evaluation of `cohesiveEnergy` outside `BV(a, b)`. -/
theorem cohesiveEnergy_of_not_memBV {u : L1Ioo a b} (hu : ¬MemBV volume (iooOpens a b) u) :
    cohesiveEnergy a b c₀ u = ⊤ := by classical rw [cohesiveEnergy, ite_eq_right hu]
/-- Outside `IsApproxAdmissible`, `approxEnergyOn` takes value `⊤`. -/
theorem approxEnergyOn_of_not_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsApproxAdmissible a b K u γ) (A : Set ℝ) : approxEnergyOn a b c₀ K ε u γ A = ⊤ := by
  classical rw [approxEnergyOn, approxEnergyOnENNReal, ite_eq_right h, EReal.coe_ennreal_top]
/-- Outside `IsApproxAdmissible`, `approxEnergy` takes value `⊤`. -/
theorem approxEnergy_of_not_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsApproxAdmissible a b K u γ) : approxEnergy a b c₀ K ε u γ = ⊤ :=
  approxEnergyOn_of_not_admissible h (Ioo a b)

/-- Characterization of `IsLimitAdmissible` via `Du - γ = ξ ℒ¹` with `ξ ∈ L²(a, b)`
(`Remark L2assumptions`, `main.tex:748–750`). -/
theorem isLimitAdmissible_iff_bvDeriv_sub_density {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} :
    IsLimitAdmissible a b K u γ ↔
      MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u ∧
        ∃ ξ : ℝ → ℝ, MemLp ξ 2 (volume.restrict (Ioo a b)) ∧
          bvDeriv a b u - γ = lebesgueDensityMeasure a b ξ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  refine ⟨fun ⟨hu, hK, g, hg, hγ, hl2⟩ ↦ ⟨hu, hK, fun x ↦ bvACDeriv a b u x - g x, hl2, ?_⟩,
    fun ⟨hu, hK, ξ, hξ_l2, hsub⟩ ↦ ⟨hu, hK, fun x ↦ bvACDeriv a b u x - ξ x, ?_, ?_, ?_⟩⟩
  · have hlin := (lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u) hg).symm
    rw [bvDeriv_eq_add_singularPart u, hγ, ← hlin]; abel
  · exact (integrableOn_bvACDeriv a b u).sub (hξ_l2.integrable one_le_two)
  · have hlin :=
      (lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u) (hξ_l2.integrable one_le_two)).symm
    have hγ : γ = bvDeriv a b u - lebesgueDensityMeasure a b ξ := by
      rw [← hsub]; abel
    rw [hγ, bvDeriv_eq_add_singularPart u, ← hlin]; abel
  · exact hξ_l2.ae_eq (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Explicit integral formula for `approxEnergyOn` on admissible pairs. -/
theorem approxEnergyOn_eq_of_admissible (hc₀ : 0 ≤ c₀) (hε : 0 < ε) {u : L1Ioo a b} {g : ℝ → ℝ}
    (hu : MemW11Ioo a b u) (hK : MemLinftyLe a b K u) (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {A : Set ℝ} (hA : A ⊆ Ioo a b) :
    approxEnergyOn a b c₀ K ε u (lebesgueDensityMeasure a b g) A =
      (((∫ x in A, (bvACDeriv a b u x - g x) ^ 2) +
          ε⁻¹ * ∫ x in A, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) : ℝ) : EReal) := by
  classical
  let γ := lebesgueDensityMeasure a b g
  have hadm : IsApproxAdmissible a b K u γ := ⟨hu, hK, g, hg, rfl, hl2⟩
  have hgae := measureACDensity_lebesgueDensityMeasure_ae hg
  have h1 := lintegral_ofReal_congr_setIntegral hA
    (hgae.mono fun x hx ↦ congrArg (fun t ↦ (bvACDeriv a b u x - t) ^ 2) hx)
    (IntegrableOn.mono_set hl2.integrable_sq hA) (fun _ ↦ sq_nonneg _)
  have h2 := lintegral_ofReal_congr_setIntegral hA
    (f₁ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε (measureACDensity a b γ) x))
    (f₂ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x))
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [nonlocalAvg_congr_ae hgae x])
    (integrableOn_cohesiveF_nonlocalAvg_of_nonneg hc₀ hε.le hg hA)
    (fun x ↦ cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g x)))
  rw [approxEnergyOn, approxEnergyOnENNReal, ite_eq_left hadm]; dsimp only
  rw [h1, h2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), EReal.coe_ennreal_add,
    coe_ennreal_ofReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    coe_ennreal_ofReal_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun x ↦
      cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g x)))), EReal.coe_add]

/-- Explicit integral formula for `approxEnergy` on admissible pairs. -/
theorem approxEnergy_eq_of_admissible (hc₀ : 0 ≤ c₀) (hε : 0 < ε) {u : L1Ioo a b} {g : ℝ → ℝ}
    (hu : MemW11Ioo a b u) (hK : MemLinftyLe a b K u) (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    approxEnergy a b c₀ K ε u (lebesgueDensityMeasure a b g) =
      (((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) +
          ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) : ℝ) : EReal) :=
  approxEnergyOn_eq_of_admissible hc₀ hε hu hK hg hl2 Subset.rfl

/-- Set monotonicity of `approxEnergyOnENNReal`. -/
theorem approxEnergyOnENNReal_mono {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {U V : Set ℝ}
    (hUV : U ⊆ V) :
    approxEnergyOnENNReal a b c₀ K ε u γ U ≤ approxEnergyOnENNReal a b c₀ K ε u γ V := by
  classical
  rw [approxEnergyOnENNReal, approxEnergyOnENNReal]; split_ifs
  · have hsub : U ∩ Ioo a b ⊆ V ∩ Ioo a b := inter_subset_inter_left _ hUV
    exact add_le_add (lintegral_mono_set hsub) (mul_le_mul_right (lintegral_mono_set hsub) _)
  · exact le_rfl
/-- Set monotonicity of `approxEnergyOn`. -/
theorem approxEnergyOn_mono {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {U V : Set ℝ}
    (hUV : U ⊆ V) : approxEnergyOn a b c₀ K ε u γ U ≤ approxEnergyOn a b c₀ K ε u γ V :=
  EReal.coe_ennreal_le_coe_ennreal_iff.mpr (approxEnergyOnENNReal_mono hUV)

/-- Finite additivity of `approxEnergyOnENNReal` on disjoint sets. -/
theorem approxEnergyOnENNReal_union {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {U V : Set ℝ}
    (hV : MeasurableSet V) (hdisj : Disjoint U V) :
    approxEnergyOnENNReal a b c₀ K ε u γ (U ∪ V) =
      approxEnergyOnENNReal a b c₀ K ε u γ U + approxEnergyOnENNReal a b c₀ K ε u γ V := by
  classical
  rw [approxEnergyOnENNReal, approxEnergyOnENNReal, approxEnergyOnENNReal]; split_ifs
  · dsimp only
    have hVm : MeasurableSet (V ∩ Ioo a b) := hV.inter measurableSet_Ioo
    have hd : Disjoint (U ∩ Ioo a b) (V ∩ Ioo a b) :=
      hdisj.mono inter_subset_left inter_subset_left
    rw [union_inter_distrib_right, lintegral_union hVm hd, lintegral_union hVm hd, mul_add]; abel
  · simp
/-- Finite additivity of `approxEnergyOn` on disjoint sets. -/
theorem approxEnergyOn_union {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {U V : Set ℝ}
    (hV : MeasurableSet V) (hdisj : Disjoint U V) :
    approxEnergyOn a b c₀ K ε u γ (U ∪ V) =
      approxEnergyOn a b c₀ K ε u γ U + approxEnergyOn a b c₀ K ε u γ V := by
  rw [approxEnergyOn, approxEnergyOn, approxEnergyOn, ← EReal.coe_ennreal_add,
    approxEnergyOnENNReal_union hV hdisj]

/-- Outside `IsLimitAdmissible`, `limitEnergyOn` takes value `⊤`. -/
theorem limitEnergyOn_of_not_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsLimitAdmissible a b K u γ) (A : Set ℝ) : limitEnergyOn a b c₀ K u γ A = ⊤ := by
  classical rw [limitEnergyOn, limitEnergyOnENNReal, ite_eq_right h, EReal.coe_ennreal_top]
/-- Outside `IsLimitAdmissible`, `limitEnergy` takes value `⊤`. -/
theorem limitEnergy_of_not_admissible {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsLimitAdmissible a b K u γ) : limitEnergy a b c₀ K u γ = ⊤ :=
  limitEnergyOn_of_not_admissible h (Ioo a b)

/-- Explicit formula for `limitEnergyOn` on admissible pairs. -/
theorem limitEnergyOn_eq_of_admissible (hc₀ : 0 ≤ c₀) {u : L1Ioo a b} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {A : Set ℝ} (hA : A ⊆ Ioo a b) :
    limitEnergyOn a b c₀ K u (bvSingularPart a b u + lebesgueDensityMeasure a b g) A =
      (((∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in A, |g x|) +
          2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
            cohesiveF c₀ (|approxJump u x.1| / 2)) +
          c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A) : ℝ) :
        EReal) := by
  classical
  let γ := bvSingularPart a b u + lebesgueDensityMeasure a b g
  have hadm : IsLimitAdmissible a b K u γ := ⟨hu, hK, g, hg, rfl, hl2⟩
  have hgae := (bvSingularPart_add_lebesgueDensityMeasure_props u hg).2.1
  have h1 := lintegral_ofReal_congr_setIntegral hA
    (hgae.mono fun x hx ↦ congrArg (fun t ↦ (bvACDeriv a b u x - t) ^ 2) hx)
    (IntegrableOn.mono_set hl2.integrable_sq hA) (fun _ ↦ sq_nonneg _)
  have h2 := lintegral_ofReal_congr_setIntegral hA (hgae.mono fun _ hx ↦ congrArg abs hx)
    (IntegrableOn.mono_set hg.norm hA) (fun x ↦ abs_nonneg (g x))
  let toJump : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A} → approxJumpSet a b u :=
    fun x ↦ ⟨x.1, x.2.1⟩
  have hinj : Injective toJump := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (fun z : approxJumpSet a b u ↦ z.1) h)
  have h3 : (2 : ℝ≥0∞) * (∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))) =
      ENNReal.ofReal (2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        cohesiveF c₀ (|approxJump u x.1| / 2)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
        ((summable_cohesiveF_jump hc₀ hu).comp_injective hinj)]
  let A_ioo : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' A
  have h4 : ENNReal.ofReal c₀ * (bvCantorPart a b u).totalVariation A_ioo =
      ENNReal.ofReal (c₀ * (bvCantorPart a b u).totalVariation.real A_ioo) := by
    rw [ENNReal.ofReal_mul hc₀, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [limitEnergyOn, limitEnergyOnENNReal, ite_eq_left hadm]; dsimp only
  change ((∫⁻ x in A ∩ Ioo a b,
        ENNReal.ofReal ((bvACDeriv a b u x - measureACDensity a b γ x) ^ 2)) +
      ENNReal.ofReal c₀ * (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal |measureACDensity a b γ x|) +
      ((2 : ℝ≥0∞) * ∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))) +
      ENNReal.ofReal c₀ * (bvCantorPart a b u).totalVariation A_ioo).toEReal = _
  rw [h1, h2, ← ENNReal.ofReal_mul hc₀, h3, h4]
  have hnn1 : 0 ≤ ∫ x in A, (bvACDeriv a b u x - g x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ c₀ * ∫ x in A, |g x| := mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _)
  have hnn3 : 0 ≤ 2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
      cohesiveF c₀ (|approxJump u x.1| / 2) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
  have hnn4 : 0 ≤ c₀ * (bvCantorPart a b u).totalVariation.real A_ioo :=
    mul_nonneg hc₀ measureReal_nonneg
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    coe_ennreal_ofReal_nonneg hnn1, coe_ennreal_ofReal_nonneg hnn2,
    coe_ennreal_ofReal_nonneg hnn3, coe_ennreal_ofReal_nonneg hnn4]
  dsimp only [A_ioo]; simp only [EReal.coe_add]

/-- Explicit formula for `limitEnergy` on admissible pairs. -/
theorem limitEnergy_eq_of_admissible (hc₀ : 0 ≤ c₀) {u : L1Ioo a b} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    limitEnergy a b c₀ K u (bvSingularPart a b u + lebesgueDensityMeasure a b g) =
      (((∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in Ioo a b, |g x|) +
          2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
          c₀ * (bvCantorPart a b u).radonNorm : ℝ) : EReal) := by
  rw [limitEnergy, limitEnergyOn_eq_of_admissible hc₀ hu hK hg hl2 Subset.rfl]
  have htsum : (∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ Ioo a b},
        cohesiveF c₀ (|approxJump u x.1| / 2)) =
      ∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2) := by
    let e : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ Ioo a b} ≃ approxJumpSet a b u :=
      { toFun := fun x ↦ ⟨x.1, x.2.1⟩
        invFun := fun x ↦ ⟨x.1, x.2, x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2))
  rw [htsum, show ((↑) : Ioo a b → ℝ) ⁻¹' Ioo a b = univ by ext x; simp,
    SignedMeasure.radonNorm_def]

/-- Evaluating `limitEnergy` at `γ^{\mathrm{opt}}` recovers `cohesiveEnergy` (`main.tex:446`). -/
theorem limitEnergy_optMeasure_eq_cohesiveEnergy (hc₀ : 0 ≤ c₀) {u : L1Ioo a b}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u) :
    limitEnergy a b c₀ K u (optMeasure a b c₀ u) = cohesiveEnergy a b c₀ u := by
  have hu' := integrableOn_bvACDeriv a b u
  have hg : IntegrableOn (optDensity a b c₀ u) (Ioo a b) volume := integrableOn_gOpt hc₀ hu'
  have hfin : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  rw [optMeasure, limitEnergy_eq_of_admissible hc₀ hu hK hg
    (memLp_two_sub_gOpt hc₀ hfin hu'.aestronglyMeasurable), cohesiveEnergy_of_memBV hu,
    cohesiveEnergyReal, setIntegral_psi_eq_setIntegral_gOpt hc₀ hfin hu']
  dsimp only [optDensity]

/-- Explicit formulas for the constrained Lussardi–Vitali energies (`main.tex:466–468`). -/
theorem constrained_energies_eq (hc₀ : 0 ≤ c₀) (hε : 0 < ε) {u : L1Ioo a b}
    (hK : MemLinftyLe a b K u) :
    (MemW11Ioo a b u → constrainedApproxEnergy a b c₀ K ε u =
      ((ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε (bvACDeriv a b u) x) : ℝ) :
        EReal)) ∧
    (MemBV volume (iooOpens a b) u → constrainedLimitEnergy a b c₀ K u =
      (((c₀ * (∫ x in Ioo a b, |bvACDeriv a b u x|) +
          2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
          c₀ * (bvCantorPart a b u).radonNorm) : ℝ) : EReal)) := by
  have hu' := integrableOn_bvACDeriv a b u
  have hl2 : MemLp (fun x ↦ bvACDeriv a b u x - bvACDeriv a b u x) 2
      (volume.restrict (Ioo a b)) := by simpa only [sub_self] using MemLp.zero'
  exact ⟨fun hw ↦ by
      rw [constrainedApproxEnergy, approxEnergy_eq_of_admissible hc₀ hε hw hK hu' hl2]; simp,
    fun hbv ↦ by
      rw [constrainedLimitEnergy, bvDeriv_eq_add_singularPart, add_comm,
        limitEnergy_eq_of_admissible hc₀ hbv hK hu' hl2]; simp⟩

/-- Equivalence of `inf_{γ ∈ 𝓜} E_ε(u, γ)` and `inf_{g ∈ L¹} E_ε(u, g ℒ¹)`
(`eq. def_minimal_energy_eps`). -/
theorem minApproxEnergy_eq_iInf_density (u : L1Ioo a b) :
    minApproxEnergy a b c₀ K ε u =
      ⨅ g : L1Ioo a b, approxEnergy a b c₀ K ε u (lebesgueDensityMeasure a b g) := by
  refine le_antisymm (le_iInf fun g ↦ iInf_le _ _) (le_iInf fun γ ↦ ?_)
  by_cases hadm : IsApproxAdmissible a b K u γ
  · obtain ⟨-, -, g₀, hg₀, rfl, -⟩ := hadm
    rw [← lebesgueDensityMeasure_congr_ae (memLp_one_iff_integrable.mpr hg₀).coeFn_toLp]
    exact iInf_le _ ((memLp_one_iff_integrable.mpr hg₀).toLp g₀)
  · rw [approxEnergy_of_not_admissible hadm]; exact le_top

/-- Equivalence of `minLimitEnergy` with `inf_{γ ∈ 𝓜} E(u, γ)`. -/
theorem minLimitEnergy_eq_iInf_measure (u : L1Ioo a b) :
    minLimitEnergy a b c₀ K u = ⨅ γ : SignedMeasure (Ioo a b), limitEnergy a b c₀ K u γ := by
  refine le_antisymm (le_iInf fun γ ↦ ?_) (le_iInf fun g ↦ iInf_le _ _)
  by_cases hadm : IsLimitAdmissible a b K u γ
  · obtain ⟨-, -, g₀, hg₀, rfl, -⟩ := hadm
    rw [← lebesgueDensityMeasure_congr_ae (memLp_one_iff_integrable.mpr hg₀).coeFn_toLp]
    exact iInf_le _ ((memLp_one_iff_integrable.mpr hg₀).toLp g₀)
  · rw [limitEnergy_of_not_admissible hadm]; exact le_top

/-- Identity `Ẽ(u) = E(u, γ^{\mathrm{opt}})` (`eq. optgamma`, `main.tex:1558–1560`). -/
theorem minLimitEnergy_eq_limitEnergy_optMeasure (hc₀ : 0 ≤ c₀) (u : L1Ioo a b) :
    minLimitEnergy a b c₀ K u = limitEnergy a b c₀ K u (optMeasure a b c₀ u) := by
  by_cases hbvK : MemBV volume (iooOpens a b) u ∧ MemLinftyLe a b K u
  · obtain ⟨hu, hK⟩ := hbvK
    have hu' := integrableOn_bvACDeriv a b u
    have hg_opt : IntegrableOn (optDensity a b c₀ u) (Ioo a b) volume := integrableOn_gOpt hc₀ hu'
    let gOptLp : L1Ioo a b := (memLp_one_iff_integrable.mpr hg_opt).toLp (optDensity a b c₀ u)
    have hopt_eq : bvSingularPart a b u + lebesgueDensityMeasure a b gOptLp = optMeasure a b c₀ u :=
      congrArg (bvSingularPart a b u + ·)
        (lebesgueDensityMeasure_congr_ae (memLp_one_iff_integrable.mpr hg_opt).coeFn_toLp)
    refine le_antisymm (hopt_eq ▸ iInf_le _ gOptLp) (le_iInf fun g ↦ ?_)
    let γ := bvSingularPart a b u + lebesgueDensityMeasure a b g
    by_cases hadm : IsLimitAdmissible a b K u γ
    · obtain ⟨-, -, g₁, hg₁, hγ_eq, hl2₁⟩ := hadm
      have hg_int : IntegrableOn g (Ioo a b) volume := L1.integrable_coeFn g
      have hgg₁ := ae_eq_of_bvSingularPart_add_lebesgueDensityMeasure_eq hg_int hg₁ hγ_eq
      have hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)) :=
        hl2₁.ae_eq (hgg₁.mono fun x hx ↦ congrArg (fun t ↦ bvACDeriv a b u x - t) hx.symm)
      rw [limitEnergy_optMeasure_eq_cohesiveEnergy hc₀ hu hK, cohesiveEnergy_of_memBV hu,
        cohesiveEnergyReal, limitEnergy_eq_of_admissible hc₀ hu hK hg_int hl2]
      exact EReal.coe_le_coe_iff.mpr <| add_le_add_left
        (add_le_add_left (setIntegral_psi_le_of_integrableOn hc₀ hu' hg_int hl2.integrable_sq) _) _
    · rw [limitEnergy_of_not_admissible hadm]; exact le_top
  · have hnot : ∀ γ, ¬IsLimitAdmissible a b K u γ := fun _ h ↦ hbvK ⟨h.1, h.2.1⟩
    rw [limitEnergy_of_not_admissible (hnot _), minLimitEnergy]
    exact iInf_eq_top.mpr fun _ ↦ limitEnergy_of_not_admissible (hnot _)
end EnergiesAPI

/-! ### 4. Localized `Γ`-lower limit, `TauCeti` `Γ`-convergence bridge, and Remark 5.1 -/

/-- Joint convergence `u_n → u` in `L¹(a, b)` and `γ_n → γ` in the flat norm on `(a, b)`. -/
def TendstoL1Flat (a b : ℝ) (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) : Prop :=
  Tendsto uSeq atTop (𝓝 u) ∧ Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (γSeq n)) atTop
    (𝓝 (FlatMeasureIoo.ofSignedMeasure γ))
/-- `ℝ≥0∞`-valued localized sequential `Γ`-lower limit `E'(u, γ, A)` along `ε_n`. -/
noncomputable def seqGammaLiminfOnENNReal (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (_ : TendstoL1Flat a b uSeq γSeq u γ),
    liminf (fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) A) atTop
/-- Localized sequential `Γ`-lower limit `E'(u, γ, A)` valued in `EReal` (`main.tex:787`). -/
noncomputable def seqGammaLiminfOn (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : EReal :=
  ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (_ : TendstoL1Flat a b uSeq γSeq u γ),
    liminf (fun n ↦ approxEnergyOn a b c₀ K (ε n) (uSeq n) (γSeq n) A) atTop
/-- Global sequential `Γ`-lower limit `E'(u, γ)` on `(a, b)` (`main.tex:784`). -/
noncomputable def seqGammaLiminf (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal := seqGammaLiminfOn a b c₀ K ε u γ (Ioo a b)
/-- Global sequential `Γ`-upper limit `E''(u, γ)` on `(a, b)` (`main.tex:785`). -/
noncomputable def seqGammaLimsup (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal :=
  ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (_ : TendstoL1Flat a b uSeq γSeq u γ),
    limsup (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop
/-- Product-space wrapper for `approxEnergy` on `L1Ioo a b × FlatMeasureIoo a b`. -/
noncomputable def approxEnergyProd (a b c₀ K ε : ℝ)
    (p : L1Ioo a b × FlatMeasureIoo a b) : EReal := approxEnergy a b c₀ K ε p.1 p.2.toSignedMeasure
/-- Product-space wrapper for `limitEnergy` on `L1Ioo a b × FlatMeasureIoo a b`. -/
noncomputable def limitEnergyProd (a b c₀ K : ℝ) (p : L1Ioo a b × FlatMeasureIoo a b) : EReal :=
  limitEnergy a b c₀ K p.1 p.2.toSignedMeasure

section GammaAPI
variable {a b c₀ K : ℝ} {ε : ℕ → ℝ} {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
/-- Defining equivalence for `TendstoL1Flat`. -/
theorem tendstoL1Flat_iff (a b : ℝ) (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    TendstoL1Flat a b uSeq γSeq u γ ↔ Tendsto uSeq atTop (𝓝 u) ∧
      Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (γSeq n)) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := Iff.rfl
/-- Unfolding identity for `seqGammaLiminfOnENNReal`. -/
theorem seqGammaLiminfOnENNReal_def (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) :
    seqGammaLiminfOnENNReal a b c₀ K ε u γ A =
      ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
        (_ : TendstoL1Flat a b uSeq γSeq u γ),
        liminf (fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) A) atTop := rfl
/-- Unfolding identity for `seqGammaLiminfOn`. -/
theorem seqGammaLiminfOn_def (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) :
    seqGammaLiminfOn a b c₀ K ε u γ A =
      ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
        (_ : TendstoL1Flat a b uSeq γSeq u γ),
        liminf (fun n ↦ approxEnergyOn a b c₀ K (ε n) (uSeq n) (γSeq n) A) atTop := rfl
/-- Unfolding identity for `seqGammaLiminf`. -/
theorem seqGammaLiminf_def (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLiminf a b c₀ K ε u γ = seqGammaLiminfOn a b c₀ K ε u γ (Ioo a b) := rfl
/-- Unfolding identity for `seqGammaLimsup`. -/
theorem seqGammaLimsup_def (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsup a b c₀ K ε u γ =
      ⨅ (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
        (_ : TendstoL1Flat a b uSeq γSeq u γ),
        limsup (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop := rfl
/-- Evaluation identity for `approxEnergyProd`. -/
@[simp] theorem approxEnergyProd_apply (a b c₀ K ε : ℝ) (p : L1Ioo a b × FlatMeasureIoo a b) :
    approxEnergyProd a b c₀ K ε p = approxEnergy a b c₀ K ε p.1 p.2.toSignedMeasure := rfl
/-- Evaluation identity for `limitEnergyProd`. -/
@[simp] theorem limitEnergyProd_apply (a b c₀ K : ℝ) (p : L1Ioo a b × FlatMeasureIoo a b) :
    limitEnergyProd a b c₀ K p = limitEnergy a b c₀ K p.1 p.2.toSignedMeasure := rfl
private lemma toEReal_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    (⨅ i, f i).toEReal = ⨅ i, (f i).toEReal := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f i)) ?_
  rw [← EReal.coe_toENNReal (le_iInf fun i ↦ EReal.coe_ennreal_nonneg (f i)),
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact le_iInf fun i ↦ (EReal.toENNReal_le_toENNReal (iInf_le _ i)).trans_eq EReal.toENNReal_coe
private lemma toEReal_iSup {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    (⨆ i, f i).toEReal = ⨆ i, (f i).toEReal := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg (f i₀)).trans
    (le_iSup (fun i ↦ (f i).toEReal) i₀)), EReal.coe_ennreal_le_coe_ennreal_iff]
  exact iSup_le fun i ↦ EReal.toENNReal_coe (x := f i) ▸
    EReal.toENNReal_le_toENNReal (le_iSup (fun j ↦ (f j).toEReal) i)
private lemma toEReal_liminf_nat (f : ℕ → ℝ≥0∞) :
    (liminf f atTop).toEReal = liminf (fun n ↦ (f n).toEReal) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, toEReal_iSup]
  refine iSup_congr fun _ ↦ ?_; rw [toEReal_iInf]; exact iInf_congr fun _ ↦ toEReal_iInf _
/-- Coercion from `seqGammaLiminfOnENNReal` to `EReal` equals `seqGammaLiminfOn`. -/
theorem toEReal_seqGammaLiminfOnENNReal (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) :
    (seqGammaLiminfOnENNReal a b c₀ K ε u γ A).toEReal = seqGammaLiminfOn a b c₀ K ε u γ A := by
  rw [seqGammaLiminfOnENNReal, seqGammaLiminfOn, toEReal_iInf]
  refine iInf_congr fun _ ↦ ?_; rw [toEReal_iInf]; refine iInf_congr fun _ ↦ ?_
  rw [toEReal_iInf]; exact iInf_congr fun _ ↦ toEReal_liminf_nat _

/-- Identification of `seqGammaLiminf` with `TauCeti.gammaLiminf` on the product metric space. -/
theorem seqGammaLiminf_eq_gammaLiminf (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLiminf a b c₀ K ε u γ = TauCeti.gammaLiminf (fun n ↦ approxEnergyProd a b c₀ K (ε n))
      (u, FlatMeasureIoo.ofSignedMeasure γ) := by
  rw [seqGammaLiminf, seqGammaLiminfOn]; refine le_antisymm ?_ ?_
  · obtain ⟨pSeq, hp_tend, hp_le⟩ := TauCeti.exists_tendsto_liminf_le_gammaLiminf
      (fun n ↦ approxEnergyProd a b c₀ K (ε n)) (u, FlatMeasureIoo.ofSignedMeasure γ)
    have hconv : TendstoL1Flat a b (fun n ↦ (pSeq n).1) (fun n ↦ (pSeq n).2.1) u γ :=
      ⟨(continuous_fst.tendsto _).comp hp_tend, (continuous_snd.tendsto _).comp hp_tend⟩
    have hfun : (fun n ↦ approxEnergyProd a b c₀ K (ε n) (pSeq n)) =
        fun n ↦ approxEnergyOn a b c₀ K (ε n) (pSeq n).1 (pSeq n).2.1 (Ioo a b) := rfl
    rw [hfun] at hp_le
    refine le_trans ?_ hp_le
    exact iInf_le_of_le (fun n ↦ (pSeq n).1)
      (iInf_le_of_le (fun n ↦ (pSeq n).2.1) (iInf_le _ hconv))
  · refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun h ↦ ?_
    have hfun : (fun n ↦ approxEnergyOn a b c₀ K (ε n) (uSeq n) (γSeq n) (Ioo a b)) =
        fun n ↦ approxEnergyProd a b c₀ K (ε n) (uSeq n, FlatMeasureIoo.ofSignedMeasure (γSeq n)) :=
      rfl
    rw [hfun]; exact TauCeti.gammaLiminf_le_liminf (h.1.prodMk_nhds h.2)

/-- Identification of `seqGammaLimsup` with `TauCeti.gammaLimsup` on the product metric space. -/
theorem seqGammaLimsup_eq_gammaLimsup (a b c₀ K : ℝ) (ε : ℕ → ℝ) (u : L1Ioo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsup a b c₀ K ε u γ = TauCeti.gammaLimsup (fun n ↦ approxEnergyProd a b c₀ K (ε n))
      (u, FlatMeasureIoo.ofSignedMeasure γ) := by
  rw [seqGammaLimsup]; refine le_antisymm ?_ ?_
  · obtain ⟨pSeq, hp_tend, hp_le⟩ := TauCeti.exists_tendsto_limsup_le_gammaLimsup
      (fun n ↦ approxEnergyProd a b c₀ K (ε n)) (u, FlatMeasureIoo.ofSignedMeasure γ)
    have hconv : TendstoL1Flat a b (fun n ↦ (pSeq n).1) (fun n ↦ (pSeq n).2.1) u γ :=
      ⟨(continuous_fst.tendsto _).comp hp_tend, (continuous_snd.tendsto _).comp hp_tend⟩
    have hfun : (fun n ↦ approxEnergyProd a b c₀ K (ε n) (pSeq n)) =
        fun n ↦ approxEnergy a b c₀ K (ε n) (pSeq n).1 (pSeq n).2.1 := rfl
    rw [hfun] at hp_le
    refine le_trans ?_ hp_le
    exact iInf_le_of_le (fun n ↦ (pSeq n).1)
      (iInf_le_of_le (fun n ↦ (pSeq n).2.1) (iInf_le _ hconv))
  · refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun h ↦ ?_
    have hfun : (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) =
        fun n ↦ approxEnergyProd a b c₀ K (ε n) (uSeq n, FlatMeasureIoo.ofSignedMeasure (γSeq n)) :=
      rfl
    rw [hfun]; exact TauCeti.gammaLimsup_le_limsup (h.1.prodMk_nhds h.2)

private lemma ennreal_add_liminf_le (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun n ↦ f n + g n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat,
    ENNReal.iSup_add]
  refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun m₂ ↦ ?_
  exact ((add_le_add (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_left m₁ m₂).trans hk))
    (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_right m₁ m₂).trans hk))).trans
      (le_iInf₂ fun k hk ↦ add_le_add (iInf₂_le k hk) (iInf₂_le k hk))).trans
        (le_iSup (fun n ↦ ⨅ k ≥ n, (f k + g k)) (max m₁ m₂))

/-- Set monotonicity of `seqGammaLiminfOnENNReal` (`Remark remark_properties_lower_limit` (i)). -/
theorem seqGammaLiminfOnENNReal_mono {U V : Set ℝ} (hUV : U ⊆ V) :
    seqGammaLiminfOnENNReal a b c₀ K ε u γ U ≤ seqGammaLiminfOnENNReal a b c₀ K ε u γ V :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    liminf_le_liminf (Filter.Eventually.of_forall fun _ ↦ approxEnergyOnENNReal_mono hUV)
/-- Set monotonicity of `seqGammaLiminfOn` (`Remark remark_properties_lower_limit` (i)). -/
theorem seqGammaLiminfOn_mono {U V : Set ℝ} (hUV : U ⊆ V) :
    seqGammaLiminfOn a b c₀ K ε u γ U ≤ seqGammaLiminfOn a b c₀ K ε u γ V := by
  rw [← toEReal_seqGammaLiminfOnENNReal, ← toEReal_seqGammaLiminfOnENNReal]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (seqGammaLiminfOnENNReal_mono hUV)
/-- Superadditivity of `seqGammaLiminfOnENNReal` on disjoint sets
(`Remark remark_properties_lower_limit` (i)). -/
theorem seqGammaLiminfOnENNReal_superadditive {U V : Set ℝ} (hV : MeasurableSet V)
    (hdisj : Disjoint U V) :
    seqGammaLiminfOnENNReal a b c₀ K ε u γ U + seqGammaLiminfOnENNReal a b c₀ K ε u γ V ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ (U ∪ V) := by
  have hOn (S : Set ℝ) (uSeq : ℕ → L1Ioo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
      (h : TendstoL1Flat a b uSeq γSeq u γ) : seqGammaLiminfOnENNReal a b c₀ K ε u γ S ≤
        liminf (fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) S) atTop := by
    rw [seqGammaLiminfOnENNReal]; exact iInf_le_of_le uSeq (iInf_le_of_le γSeq (iInf_le _ h))
  refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun h ↦
    ((add_le_add (hOn U uSeq γSeq h) (hOn V uSeq γSeq h)).trans (ennreal_add_liminf_le _ _)).trans
      (le_of_eq <| liminf_congr <|
        Filter.Eventually.of_forall fun _ ↦ (approxEnergyOnENNReal_union hV hdisj).symm)
/-- Superadditivity of `seqGammaLiminfOn` on disjoint sets
(`Remark remark_properties_lower_limit` (i)). -/
theorem seqGammaLiminfOn_superadditive {U V : Set ℝ} (hV : MeasurableSet V) (hdisj : Disjoint U V) :
    seqGammaLiminfOn a b c₀ K ε u γ U + seqGammaLiminfOn a b c₀ K ε u γ V ≤
      seqGammaLiminfOn a b c₀ K ε u γ (U ∪ V) := by
  rw [← toEReal_seqGammaLiminfOnENNReal, ← toEReal_seqGammaLiminfOnENNReal,
    ← toEReal_seqGammaLiminfOnENNReal, ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (seqGammaLiminfOnENNReal_superadditive hV hdisj)
/-- Transfer of measure lower bounds on `seqGammaLiminfOnENNReal` from open intervals to arbitrary
open subsets (`Remark remark_properties_lower_limit` (ii)). -/
theorem measure_le_seqGammaLiminfOnENNReal_of_Ioo (μ : Measure ℝ)
    (hIoo : ∀ c d : ℝ, Ioo c d ⊆ Ioo a b →
      μ (Ioo c d) ≤ seqGammaLiminfOnENNReal a b c₀ K ε u γ (Ioo c d))
    {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo a b) :
    μ A ≤ seqGammaLiminfOnENNReal a b c₀ K ε u γ A :=
  open_set_lower_bound_of_Ioo (fun _ _ _ _ hUV _ ↦ seqGammaLiminfOnENNReal_mono hUV)
    (fun _ _ _ hVo _ _ hdisj ↦ seqGammaLiminfOnENNReal_superadditive hVo.measurableSet hdisj)
    μ hIoo hA hAsub
/-- Transfer of measure lower bounds on `seqGammaLiminfOn` from open intervals to arbitrary open
subsets (`Remark remark_properties_lower_limit` (ii)). -/
theorem measure_le_seqGammaLiminfOn_of_Ioo (μ : Measure ℝ)
    (hIoo : ∀ c d : ℝ, Ioo c d ⊆ Ioo a b →
      (μ (Ioo c d)).toEReal ≤ seqGammaLiminfOn a b c₀ K ε u γ (Ioo c d))
    {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo a b) :
    (μ A).toEReal ≤ seqGammaLiminfOn a b c₀ K ε u γ A := by
  rw [← toEReal_seqGammaLiminfOnENNReal, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine measure_le_seqGammaLiminfOnENNReal_of_Ioo μ (fun c d hcd ↦ ?_) hA hAsub
  have h := hIoo c d hcd
  rwa [← toEReal_seqGammaLiminfOnENNReal, EReal.coe_ennreal_le_coe_ennreal_iff] at h
end GammaAPI

end Papers.arxiv_2106_06470
