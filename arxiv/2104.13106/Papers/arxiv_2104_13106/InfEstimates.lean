module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_13106.BasicNotions
public import Papers.arxiv_2104_13106.DiffusiveModel

/-!
# Infimum-Supremum Transport Estimates and Uniform Marginal-Gap Lower Bounds

This module formalizes the first half of Section 4 of Auricchio and Veneroni (`arXiv:2104.13106v1`):
the minimal diffusive atom weight `minDiffusiveWeight`, finitely supported `essSup` and pushforward
integration APIs, the $L^1$–$L^\infty$ decomposition and inequality for diffusive models together
with a compiling negative-cost counterexample, and the cost-independent marginal-gap lower bound
`minMarginalGap` proved via bridge cuts in the acyclic bipartite support graph of a trim plan.

All declarations live in `namespace Papers.arxiv_2104_13106`.

## Main declarations

- **Minimal diffusive weight**:
  - `Papers.arxiv_2104_13106.minDiffusiveWeight`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_def`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_le_left`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_le_right`,
    `Papers.arxiv_2104_13106.le_minDiffusiveWeight`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_comm`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_dirac_zero`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_zero_dirac`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.ne_zero_or_ne_zero`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.exists_eq_minDiffusiveWeight`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.minDiffusiveWeight_pos`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.minDiffusiveWeight_ne_top`.
- **Finitely supported `essSup` and pushforward APIs**:
  - `Papers.arxiv_2104_13106.le_essSup_of_mem_atomSupport`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.essSup_eq_iSup`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.essSup_map_eq`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.eLpNormEssSup_map_eq`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.integral_map_eq_sum`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.lintegral_map_eq_sum`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.supTransportCost_edist_eq_wassersteinEDist_top`.
- **$L^1$–$L^\infty$ diffusive estimates & negative-cost counterexample**:
  - `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.integral_plan_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.lintegral_plan_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.essSup_plan_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.eLpNormEssSup_plan_eq`,
    `Papers.arxiv_2104_13106.IsTrimPlan.realTransportCost_eq_diffusive_sum`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.minDiffusiveWeight_mul_essSup_le_lintegral`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.minDiffusiveWeight_mul_sup_le_lintegral`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_mul_sup_le_transportCost`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_toReal_mul_sup_le_integral`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_toReal_mul_sup_le_realTransportCost`.
  - `Papers.arxiv_2104_13106.muCor1Err`, `Papers.arxiv_2104_13106.muCor1Err_def`,
    `Papers.arxiv_2104_13106.nuCor1Err`, `Papers.arxiv_2104_13106.nuCor1Err_def`,
    `Papers.arxiv_2104_13106.piCor1Err`, `Papers.arxiv_2104_13106.piCor1Err_def`,
    `Papers.arxiv_2104_13106.mudCor1Err`, `Papers.arxiv_2104_13106.mucCor1Err`,
    `Papers.arxiv_2104_13106.nudCor1Err`, `Papers.arxiv_2104_13106.nucCor1Err`,
    `Papers.arxiv_2104_13106.h1Cor1Err`, `Papers.arxiv_2104_13106.h2Cor1Err`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_muCor1Err`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_nuCor1Err`,
    `Papers.arxiv_2104_13106.isTrimPlan_piCor1Err`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_cor1Err`,
    `Papers.arxiv_2104_13106.atomSupport_mudCor1Err_nonempty`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight_cor1Err_eq`,
    `Papers.arxiv_2104_13106.cor1Err_integral_lt_mul_supTransportCost`,
    `Papers.arxiv_2104_13106.cor1Err_realTransportCost_lt_mul_supTransportCost`,
    `Papers.arxiv_2104_13106.cor1Err_integral_lt_mul_signedEssSup`.
- **Uniform marginal-gap lower bound via bipartite-forest bridge cuts**:
  - `Papers.arxiv_2104_13106.minMarginalGap`, `Papers.arxiv_2104_13106.minMarginalGap_def`,
    `Papers.arxiv_2104_13106.minMarginalGap_le`, `Papers.arxiv_2104_13106.le_minMarginalGap`,
    `Papers.arxiv_2104_13106.minMarginalGap_le_edist_set`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.exists_eq_minMarginalGap`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.minMarginalGap_pos`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.minMarginalGap_ne_top`,
    `Papers.arxiv_2104_13106.minMarginalGap_dirac_dirac`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.minMarginalGap_toReal_eq_sInf`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_finset_cut_eq_plan_atom`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minMarginalGap_le_plan_atom`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_minDiffusiveWeight_ge`.

## Source correspondence

- `corpeofpaper.tex` (`arXiv:2104.13106v1`, Section 4,
  lines 265–409):
  - Corollary 1 (``, `lines 270–291`):
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.integral_plan_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.eLpNormEssSup_plan_eq`,
    `Papers.arxiv_2104_13106.minDiffusiveWeight`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_mul_sup_le_transportCost`,
    `Papers.arxiv_2104_13106.IsTrimPlan.minDiffusiveWeight_toReal_mul_sup_le_realTransportCost`.
  - Corollary 2 (``, `lines 301–409`):
    `Papers.arxiv_2104_13106.minMarginalGap`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_finset_cut_eq_plan_atom`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_minDiffusiveWeight_ge`.

## Formalization Notes

1. **Corollary 1 (``, `lines 272–284`)**: The source statement allows arbitrary
   real-valued costs `c : X × X → ℝ` without requiring `c ≥ 0`. For `c ≡ -1` on `Fin 2` with
   `μ = 1/2 δ_0 + 1/2 δ_1` and `ν = 1/3 δ_0 + 2/3 δ_1`, `W_c(μ, ν) = -1` while `α = 1/6` and
   `W_c^{(∞)}(μ, ν) = 1` (or `-1` without absolute values), so `W_c < α W_c^{(∞)}`
   (`cor1Err_realTransportCost_lt_mul_supTransportCost`, `cor1Err_integral_lt_mul_signedEssSup`).
   The repaired estimate holds whenever `∀ z, 0 ≤ c z`.
2. **Proof note for Corollary 2 (`lines 380–395`)**: The theorem statement `\eqref{eq:boundonmudi}`
   holds as stated, and is proved directly via the bridge cut property of the acyclic bipartite
   support graph of `π` (`exists_finset_cut_eq_plan_atom`) rather than the iterated index-counting
   expansion in `lines 380–395`. -/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

/-! ### 1. Minimal diffusive weight -/

section MinDiffusiveWeight

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **minimal diffusive atom weight** `α` of a diffusive model `(μd, νd)`: the infimum of all
atom weights `μd {a}` (`a ∈ atomSupport μd`) and `νd {b}` (`b ∈ atomSupport νd`). -/
@[expose] def minDiffusiveWeight (μd : Measure X) (νd : Measure Y) : ℝ≥0∞ :=
  sInf ({w | ∃ a ∈ atomSupport μd, w = μd {a}} ∪ {w | ∃ b ∈ atomSupport νd, w = νd {b}})

/-- Definitional equation for `minDiffusiveWeight`. -/
theorem minDiffusiveWeight_def (μd : Measure X) (νd : Measure Y) :
    minDiffusiveWeight μd νd =
      sInf ({w | ∃ a ∈ atomSupport μd, w = μd {a}} ∪ {w | ∃ b ∈ atomSupport νd, w = νd {b}}) :=
  rfl

/-- Every left diffusive atom weight bounds `minDiffusiveWeight` from above. -/
theorem minDiffusiveWeight_le_left {μd : Measure X} (νd : Measure Y) {a : X}
    (ha : a ∈ atomSupport μd) :
    minDiffusiveWeight μd νd ≤ μd {a} :=
  sInf_le (Or.inl ⟨a, ha, rfl⟩)

/-- Every right diffusive atom weight bounds `minDiffusiveWeight` from above. -/
theorem minDiffusiveWeight_le_right (μd : Measure X) {νd : Measure Y} {b : Y}
    (hb : b ∈ atomSupport νd) :
    minDiffusiveWeight μd νd ≤ νd {b} :=
  sInf_le (Or.inr ⟨b, hb, rfl⟩)

/-- A common lower bound on all left and right diffusive atom weights bounds `minDiffusiveWeight`
from below. -/
theorem le_minDiffusiveWeight {μd : Measure X} {νd : Measure Y} {r : ℝ≥0∞}
    (h₁ : ∀ a ∈ atomSupport μd, r ≤ μd {a}) (h₂ : ∀ b ∈ atomSupport νd, r ≤ νd {b}) :
    r ≤ minDiffusiveWeight μd νd := by
  refine le_sInf fun w hw ↦ ?_
  rcases hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact h₁ a ha
  · exact h₂ b hb

/-- Exchanging the two diffusive parts leaves `minDiffusiveWeight` unchanged. -/
theorem minDiffusiveWeight_comm (μd : Measure X) (νd : Measure Y) :
    minDiffusiveWeight μd νd = minDiffusiveWeight νd μd := by
  rw [minDiffusiveWeight_def, minDiffusiveWeight_def, Set.union_comm]

/-- A single Dirac left diffusive part with zero right diffusive part has `minDiffusiveWeight`
equal to `1`. -/
@[simp]
theorem minDiffusiveWeight_dirac_zero [MeasurableSingletonClass X] (a : X) :
    minDiffusiveWeight (Measure.dirac a) (0 : Measure Y) = 1 := by
  refine le_antisymm ?_ (le_minDiffusiveWeight ?_ ?_)
  · have ha : a ∈ atomSupport (Measure.dirac a) := by simp [mem_atomSupport_iff]
    simpa using minDiffusiveWeight_le_left (0 : Measure Y) ha
  · intro a' ha'
    rw [mem_atomSupport_iff, Measure.dirac_apply' _ (measurableSet_singleton a')] at ha'
    by_cases h : a' = a
    · subst h; simp
    · exact absurd (Set.indicator_of_notMem (by simpa [eq_comm] using h) _) ha'
  · intro b hb; simp at hb

/-- A zero left diffusive part with a single Dirac right diffusive part has `minDiffusiveWeight`
equal to `1`. -/
@[simp]
theorem minDiffusiveWeight_zero_dirac [MeasurableSingletonClass Y] (b : Y) :
    minDiffusiveWeight (0 : Measure X) (Measure.dirac b) = 1 := by
  rw [minDiffusiveWeight_comm, minDiffusiveWeight_dirac_zero]

/-- In a diffusive decomposition of a coupling with nonzero left marginal, at least one of the two
diffusive parts `μd, νd` is nonzero. -/
theorem IsDiffusiveDecomposition.ne_zero_or_ne_zero {π : Measure (X × Y)}
    {μ μd μc : Measure X} {ν νd νc : Measure Y} {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hπ : TauCeti.IsCoupling π μ ν) (hμ₀ : μ ≠ 0) :
    μd ≠ 0 ∨ νd ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hπ0 : π = 0 := by
    rw [h.plan_eq, hzero.1, hzero.2, Measure.map_zero, Measure.map_zero, add_zero]
  exact hμ₀ (by rw [← hπ.fst_eq, hπ0, Measure.fst_zero])

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- When `μd` and `νd` are finitely supported and at least one is nonzero, `minDiffusiveWeight`
is attained at some atom of `μd` or `νd`. -/
theorem IsFinitelySupported.exists_eq_minDiffusiveWeight {μd : Measure X} {νd : Measure Y}
    (hμd : IsFinitelySupported μd) (hνd : IsFinitelySupported νd) (hne : μd ≠ 0 ∨ νd ≠ 0) :
    (∃ a ∈ atomSupport μd, minDiffusiveWeight μd νd = μd {a}) ∨
      (∃ b ∈ atomSupport νd, minDiffusiveWeight μd νd = νd {b}) := by
  classical
  let S : Finset ℝ≥0∞ :=
    hμd.atomSupportFinset.image (fun x ↦ μd {x}) ∪ hνd.atomSupportFinset.image (fun y ↦ νd {y})
  have hSne : S.Nonempty := by
    rcases hne with hμd₀ | hνd₀
    · obtain ⟨a, ha⟩ := hμd.nonempty_atomSupport hμd₀
      exact ⟨μd {a}, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((hμd.mem_atomSupportFinset_iff a).2 ha))⟩
    · obtain ⟨b, hb⟩ := hνd.nonempty_atomSupport hνd₀
      exact ⟨νd {b}, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((hνd.mem_atomSupportFinset_iff b).2 hb))⟩
  obtain ⟨w₀, hw₀mem, hw₀min⟩ := S.exists_min_image id hSne
  have hle : minDiffusiveWeight μd νd ≤ w₀ := by
    rcases Finset.mem_union.1 hw₀mem with hw | hw
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
      exact minDiffusiveWeight_le_left νd ((hμd.mem_atomSupportFinset_iff a).1 ha)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      exact minDiffusiveWeight_le_right μd ((hνd.mem_atomSupportFinset_iff b).1 hb)
  have hge : w₀ ≤ minDiffusiveWeight μd νd := by
    refine le_minDiffusiveWeight (fun a ha ↦ hw₀min _ ?_) (fun b hb ↦ hw₀min _ ?_)
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((hμd.mem_atomSupportFinset_iff a).2 ha))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((hνd.mem_atomSupportFinset_iff b).2 hb))
  have heq : minDiffusiveWeight μd νd = w₀ := le_antisymm hle hge
  rcases Finset.mem_union.1 hw₀mem with hw | hw
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    exact Or.inl ⟨a, (hμd.mem_atomSupportFinset_iff a).1 ha, heq⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
    exact Or.inr ⟨b, (hνd.mem_atomSupportFinset_iff b).1 hb, heq⟩

/-- When `μd` and `νd` are finitely supported and at least one is nonzero, `minDiffusiveWeight`
is strictly positive. -/
theorem IsFinitelySupported.minDiffusiveWeight_pos {μd : Measure X} {νd : Measure Y}
    (hμd : IsFinitelySupported μd) (hνd : IsFinitelySupported νd) (hne : μd ≠ 0 ∨ νd ≠ 0) :
    0 < minDiffusiveWeight μd νd := by
  rcases hμd.exists_eq_minDiffusiveWeight hνd hne with ⟨a, ha, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
  · exact pos_iff_ne_zero.2 (mem_atomSupport_iff.1 ha)
  · exact pos_iff_ne_zero.2 (mem_atomSupport_iff.1 hb)

/-- When `μd` and `νd` are finitely supported and at least one is nonzero, `minDiffusiveWeight`
is finite (`≠ ⊤`). -/
theorem IsFinitelySupported.minDiffusiveWeight_ne_top {μd : Measure X} {νd : Measure Y}
    (hμd : IsFinitelySupported μd) (hνd : IsFinitelySupported νd) (hne : μd ≠ 0 ∨ νd ≠ 0) :
    minDiffusiveWeight μd νd ≠ ⊤ := by
  have hfinμ := hμd.isFiniteMeasure
  have hfinν := hνd.isFiniteMeasure
  rcases hμd.exists_eq_minDiffusiveWeight hνd hne with ⟨a, -, h⟩ | ⟨b, -, h⟩ <;> rw [h]
  · exact measure_ne_top μd {a}
  · exact measure_ne_top νd {b}

end MinDiffusiveWeight

/-! ### 2. Finitely supported `essSup` and pushforward formulas -/

section FinitelySupportedEssSup

/-- Any point of positive mass in `atomSupport ρ` is bounded by `essSup f ρ`. -/
theorem le_essSup_of_mem_atomSupport {A : Type*} [MeasurableSpace A]
    {ρ : Measure A} {x : A} (hx : x ∈ atomSupport ρ) (f : A → ℝ≥0∞) :
    f x ≤ essSup f ρ := by
  by_contra hlt
  have hae := ENNReal.ae_le_essSup f (μ := ρ)
  rw [ae_iff] at hae
  exact (mem_atomSupport_iff.1 hx)
    (measure_mono_null (Set.singleton_subset_iff.2 hlt) hae)

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- For a finitely supported measure, `essSup f ρ` is the supremum of `f` over
`atomSupportFinset`, requiring no measurability of `f`. -/
theorem IsFinitelySupported.essSup_eq_iSup {ρ : Measure A} (hρ : IsFinitelySupported ρ)
    (f : A → ℝ≥0∞) :
    essSup f ρ = ⨆ x ∈ hρ.atomSupportFinset, f x := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦
    le_essSup_of_mem_atomSupport ((hρ.mem_atomSupportFinset_iff x).1 hx) f)
  refine essSup_le_of_ae_le _ ?_
  have hnull : ρ (hρ.atomSupportFinset : Set A)ᶜ = 0 := by
    simpa only [hρ.coe_atomSupportFinset] using hρ.measure_compl_atomSupport_eq_zero
  filter_upwards [mem_ae_iff.2 hnull] with x hx
  exact le_biSup f hx

variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- Essential supremum of `g` under the pushforward of a finitely supported measure along `f`
equals the essential supremum of `g ∘ f`, with no measurability hypotheses on `f` or `g`. -/
theorem IsFinitelySupported.essSup_map_eq
    {ρ : Measure A} (hρ : IsFinitelySupported ρ) (f : A → B) (g : B → ℝ≥0∞) :
    essSup g (ρ.map f) = essSup (fun x ↦ g (f x)) ρ := by
  rw [(hρ.map f).essSup_eq_iSup, hρ.essSup_eq_iSup]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [(hρ.map f).mem_atomSupportFinset_iff, hρ.atomSupport_map f] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact le_biSup (fun x ↦ g (f x)) ((hρ.mem_atomSupportFinset_iff a).2 ha)
  · refine le_biSup g (((hρ.map f).mem_atomSupportFinset_iff (f a)).2 ?_)
    rw [hρ.atomSupport_map f]
    exact ⟨a, (hρ.mem_atomSupportFinset_iff a).1 ha, rfl⟩

/-- `eLpNormEssSup` of `g` under the pushforward of a finitely supported measure along `f`
equals `eLpNormEssSup (g ∘ f)`, with no measurability hypotheses. -/
theorem IsFinitelySupported.eLpNormEssSup_map_eq
    {ε : Type*} [ENorm ε] {ρ : Measure A} (hρ : IsFinitelySupported ρ)
    (f : A → B) (g : B → ε) :
    eLpNormEssSup g (ρ.map f) = eLpNormEssSup (fun x ↦ g (f x)) ρ := by
  simp only [eLpNormEssSup_eq_essSup_eNorm]
  exact hρ.essSup_map_eq f fun b ↦ ‖g b‖ₑ

/-- Bochner integral of any function against a pushforward of a finitely supported measure expands
as a finite sum over `atomSupportFinset`, requiring no measurability of `f` or `c`. -/
theorem IsFinitelySupported.integral_map_eq_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : Measure A} (hρ : IsFinitelySupported ρ) (f : A → B) (c : B → E) :
    ∫ b, c b ∂(ρ.map f) = ∑ x ∈ hρ.atomSupportFinset, (ρ {x}).toReal • c (f x) := by
  have hfin : IsFiniteMeasure ρ := hρ.isFiniteMeasure
  rw [hρ.map_eq_sum_dirac f, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac]
  · intro x _
    exact (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top ρ {x})

/-- Lebesgue integral of any function against a pushforward of a finitely supported measure expands
as a finite sum over `atomSupportFinset`, requiring no measurability of `f` or `c`. -/
theorem IsFinitelySupported.lintegral_map_eq_sum
    {ρ : Measure A} (hρ : IsFinitelySupported ρ) (f : A → B) (c : B → ℝ≥0∞) :
    ∫⁻ b, c b ∂(ρ.map f) = ∑ x ∈ hρ.atomSupportFinset, ρ {x} * c (f x) := by
  rw [hρ.map_eq_sum_dirac f, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- For finitely supported measures on a space with measurable singletons, `supTransportCost` of
`edist` equals `TauCeti.wassersteinEDist ∞`, without requiring joint measurability of `edist`. -/
theorem IsFinitelySupported.supTransportCost_edist_eq_wassersteinEDist_top
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    supTransportCost (fun z : X × X ↦ edist z.1 z.2) μ ν = TauCeti.wassersteinEDist ∞ μ ν := by
  rw [supTransportCost_def]
  refine le_antisymm (TauCeti.le_wassersteinEDist fun π hπ ↦ ?_) (le_iInf₂ fun π hπ ↦ ?_)
  · refine (iInf₂_le π hπ).trans ?_
    simpa only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self] using
      (eLpNormEssSup_le_eLpNorm_top (f := fun z : X × X ↦ edist z.1 z.2) (μ := π))
  · have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ
    have hmeas : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π :=
      (hπfin.aemeasurable _).aestronglyMeasurable
    refine (TauCeti.wassersteinEDist_le hπ ∞).trans_eq ?_
    rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]

end FinitelySupportedEssSup

/-! ### 3. $L^1$–$L^\infty$ diffusive estimates -/

section Corollary1

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- **Real transport integral formula for diffusive decompositions.** Given finitely supported
`μ, ν` and a diffusive decomposition `π = (id, h₁)_# μd + (h₂, id)_# νd`, the integral `∫ c dπ`
splits as the sum over the diffusive atoms of `μd` and `νd`. -/
theorem IsDiffusiveDecomposition.integral_plan_eq
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (c : X × Y → ℝ) :
    ∫ z, c z ∂π =
      ∑ x ∈ (hμ.of_le h.left_diffusive_le).atomSupportFinset, c (x, h₁ x) * (μd {x}).toReal +
        ∑ y ∈ (hν.of_le h.right_diffusive_le).atomSupportFinset,
          c (h₂ y, y) * (νd {y}).toReal := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  conv_lhs => rw [h.plan_eq]
  rw [integral_add_measure ((hμd.map _).integrable c) ((hνd.map _).integrable c),
    hμd.integral_map_eq_sum _ c, hνd.integral_map_eq_sum _ c]
  simp only [smul_eq_mul, mul_comm]

/-- Lebesgue integral version of `IsDiffusiveDecomposition.integral_plan_eq` for `ℝ≥0∞`-valued
costs. -/
theorem IsDiffusiveDecomposition.lintegral_plan_eq
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (c : X × Y → ℝ≥0∞) :
    ∫⁻ z, c z ∂π =
      ∑ x ∈ (hμ.of_le h.left_diffusive_le).atomSupportFinset, μd {x} * c (x, h₁ x) +
        ∑ y ∈ (hν.of_le h.right_diffusive_le).atomSupportFinset, νd {y} * c (h₂ y, y) := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  conv_lhs => rw [h.plan_eq]
  rw [lintegral_add_measure, hμd.lintegral_map_eq_sum _ c, hνd.lintegral_map_eq_sum _ c]

/-- **`L^∞` plan functional formula (`ℝ≥0∞` cost).** For a diffusive decomposition
`π = (id, h₁)_# μd + (h₂, id)_# νd`, `essSup c π` equals the maximum of `essSup (c ∘ (id, h₁)) μd`
and `essSup (c ∘ (h₂, id)) νd`. -/
theorem IsDiffusiveDecomposition.essSup_plan_eq
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (c : X × Y → ℝ≥0∞) :
    essSup c π =
      max (essSup (fun x ↦ c (x, h₁ x)) μd) (essSup (fun y ↦ c (h₂ y, y)) νd) := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  rw [h.plan_eq, ← eLpNormEssSup_ennreal_eq_essSup, eLpNormEssSup_add_measure,
    eLpNormEssSup_ennreal_eq_essSup, eLpNormEssSup_ennreal_eq_essSup,
    hμd.essSup_map_eq _ c, hνd.essSup_map_eq _ c]

/-- **`L^∞` plan functional formula (real cost).** For a diffusive decomposition
`π = (id, h₁)_# μd + (h₂, id)_# νd` and any real-valued cost `c : X × Y → ℝ`,
`eLpNormEssSup c π` equals the maximum of `eLpNormEssSup (c ∘ (id, h₁)) μd` and
`eLpNormEssSup (c ∘ (h₂, id)) νd`. -/
theorem IsDiffusiveDecomposition.eLpNormEssSup_plan_eq
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (c : X × Y → ℝ) :
    eLpNormEssSup c π =
      max (eLpNormEssSup (fun x ↦ c (x, h₁ x)) μd) (eLpNormEssSup (fun y ↦ c (h₂ y, y)) νd) := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  rw [h.plan_eq, eLpNormEssSup_add_measure, hμd.eLpNormEssSup_map_eq _ c,
    hνd.eLpNormEssSup_map_eq _ c]

/-- **Plan-level $L^1$–$L^\infty$ inequality.** For any `ℝ≥0∞`-valued cost `c` and any diffusive
decomposition `π` between finitely supported marginals,
`minDiffusiveWeight μd νd * essSup c π ≤ ∫⁻ c dπ`. -/
theorem IsDiffusiveDecomposition.minDiffusiveWeight_mul_essSup_le_lintegral
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (c : X × Y → ℝ≥0∞) :
    minDiffusiveWeight μd νd * essSup c π ≤ ∫⁻ z, c z ∂π := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  rw [h.essSup_plan_eq hμ hν c, h.lintegral_plan_eq hμ hν c]
  have hleft : minDiffusiveWeight μd νd * essSup (fun x ↦ c (x, h₁ x)) μd ≤
      ∑ x ∈ hμd.atomSupportFinset, μd {x} * c (x, h₁ x) := by
    rw [hμd.essSup_eq_iSup]
    simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun x hx ↦ ?_
    have hle : minDiffusiveWeight μd νd * c (x, h₁ x) ≤ μd {x} * c (x, h₁ x) := by
      gcongr
      exact minDiffusiveWeight_le_left νd ((hμd.mem_atomSupportFinset_iff x).1 hx)
    exact hle.trans
      (Finset.single_le_sum (f := fun z ↦ μd {z} * c (z, h₁ z)) (fun _ _ ↦ zero_le) hx)
  have hright : minDiffusiveWeight μd νd * essSup (fun y ↦ c (h₂ y, y)) νd ≤
      ∑ y ∈ hνd.atomSupportFinset, νd {y} * c (h₂ y, y) := by
    rw [hνd.essSup_eq_iSup]
    simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun y hy ↦ ?_
    have hle : minDiffusiveWeight μd νd * c (h₂ y, y) ≤ νd {y} * c (h₂ y, y) := by
      gcongr
      exact minDiffusiveWeight_le_right μd ((hνd.mem_atomSupportFinset_iff y).1 hy)
    exact hle.trans
      (Finset.single_le_sum (f := fun z ↦ νd {z} * c (h₂ z, z)) (fun _ _ ↦ zero_le) hy)
  rcases le_total (essSup (fun x ↦ c (x, h₁ x)) μd) (essSup (fun y ↦ c (h₂ y, y)) νd) with
    hm | hm
  · rw [max_eq_right hm]
    exact hright.trans le_add_self
  · rw [max_eq_left hm]
    exact hleft.trans le_self_add

/-- Any diffusive decomposition of a coupling gives
`minDiffusiveWeight μd νd * supTransportCost c μ ν ≤ ∫⁻ c dπ`. -/
theorem IsDiffusiveDecomposition.minDiffusiveWeight_mul_sup_le_lintegral
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (c : X × Y → ℝ≥0∞) :
    minDiffusiveWeight μd νd * supTransportCost c μ ν ≤ ∫⁻ z, c z ∂π := by
  have hsup := supTransportCost_le_essSup hπ c
  calc
    minDiffusiveWeight μd νd * supTransportCost c μ ν
        ≤ minDiffusiveWeight μd νd * essSup c π := by gcongr
    _ ≤ ∫⁻ z, c z ∂π := h.minDiffusiveWeight_mul_essSup_le_lintegral hμ hν c

/-- **Diffusive sum formula for `realTransportCost`.** For any trim plan `π` and diffusive
decomposition of `π`, `realTransportCost c μ ν` equals the sum of `c` over the two diffusive graph
maps. -/
theorem IsTrimPlan.realTransportCost_eq_diffusive_sum
    {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ μd μc : Measure X} {ν νd νc : Measure Y} {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan c π μ ν) (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    realTransportCost c μ ν =
      ∑ x ∈ (hμ.of_le hdec.left_diffusive_le).atomSupportFinset, c (x, h₁ x) * (μd {x}).toReal +
        ∑ y ∈ (hν.of_le hdec.right_diffusive_le).atomSupportFinset,
          c (h₂ y, y) * (νd {y}).toReal := by
  rw [hπ.isRealOptimalCoupling.realTransportCost_eq, realTransportFunctional_apply,
    hdec.integral_plan_eq hμ hν c]

/-- **$L^1$–$L^\infty$ diffusive transport inequality (`ℝ≥0∞` form).** For a nonnegative cost
`c : X × Y → ℝ` (`∀ z, 0 ≤ c z`), any trim plan `π`, and any diffusive decomposition of `π`,
`α * supTransportCost (ENNReal.ofReal ∘ c) μ ν ≤ TauCeti.transportCost (ENNReal.ofReal ∘ c) μ ν`. -/
theorem IsTrimPlan.minDiffusiveWeight_mul_sup_le_transportCost
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {π : Measure (X × Y)}
    {μ μd μc : Measure X} {ν νd νc : Measure Y} {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan c π μ ν) (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    minDiffusiveWeight μd νd * supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν := by
  have hopt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν :=
    (isRealOptimalCoupling_iff_isOptimalCoupling hμ hν hc).1 hπ.isRealOptimalCoupling
  rw [← hopt.lintegral_eq]
  exact hdec.minDiffusiveWeight_mul_sup_le_lintegral hπ.isCoupling hμ hν _

/-- **$L^1$–$L^\infty$ diffusive transport inequality (integral form).** Under `∀ z, 0 ≤ c z`,
`α.toReal * (supTransportCost (ENNReal.ofReal ∘ c) μ ν).toReal ≤ ∫ c dπ`. -/
theorem IsTrimPlan.minDiffusiveWeight_toReal_mul_sup_le_integral
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {π : Measure (X × Y)}
    {μ μd μc : Measure X} {ν νd νc : Measure Y} {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan c π μ ν) (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    (minDiffusiveWeight μd νd).toReal *
        (supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal ≤
      ∫ z, c z ∂π := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  have htc : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν =
      ENNReal.ofReal (∫ z, c z ∂π) := by
    have hopt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν :=
      (isRealOptimalCoupling_iff_isOptimalCoupling hμ hν hc).1 hπ.isRealOptimalCoupling
    rw [← hopt.lintegral_eq, hπfin.lintegral_ofReal_eq hc]
  have hle := hπ.minDiffusiveWeight_mul_sup_le_transportCost hc hdec hμ hν
  rw [htc] at hle
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hc)] at hto
  exact hto

/-- **$L^1$–$L^\infty$ diffusive transport inequality (`realTransportCost` form).** Under
`∀ z, 0 ≤ c z`,
`α.toReal * (supTransportCost (ENNReal.ofReal ∘ c) μ ν).toReal ≤ realTransportCost c μ ν`. -/
theorem IsTrimPlan.minDiffusiveWeight_toReal_mul_sup_le_realTransportCost
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {π : Measure (X × Y)}
    {μ μd μc : Measure X} {ν νd νc : Measure Y} {h₁ : X → Y} {h₂ : Y → X}
    (hπ : IsTrimPlan c π μ ν) (hdec : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    (minDiffusiveWeight μd νd).toReal *
        (supTransportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal ≤
      realTransportCost c μ ν := by
  rw [hπ.isRealOptimalCoupling.realTransportCost_eq, realTransportFunctional_apply]
  exact hπ.minDiffusiveWeight_toReal_mul_sup_le_integral hc hdec hμ hν

end Corollary1

/-! ### 4. Negative-cost counterexample -/

section Cor1Erratum

/-- Source probability measure `1/2 δ_0 + 1/2 δ_1` on `Fin 2`. -/
@[expose] def muCor1Err : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equation for `muCor1Err`. -/
theorem muCor1Err_def :
    muCor1Err = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- Target probability measure `1/3 δ_0 + 2/3 δ_1` on `Fin 2`. -/
@[expose] def nuCor1Err : Measure (Fin 2) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equation for `nuCor1Err`. -/
theorem nuCor1Err_def :
    nuCor1Err = (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- Trim optimal plan `1/3 δ_{(0,0)} + 1/6 δ_{(0,1)} + 1/2 δ_{(1,1)}` on `Fin 2 × Fin 2`. -/
@[expose] def piCor1Err : Measure (Fin 2 × Fin 2) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (0, 0) + (1 / 6 : ℝ≥0∞) • Measure.dirac (0, 1) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1)

/-- Definitional equation for `piCor1Err`. -/
theorem piCor1Err_def :
    piCor1Err = (1 / 3 : ℝ≥0∞) • Measure.dirac (0, 0) + (1 / 6 : ℝ≥0∞) • Measure.dirac (0, 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1) := rfl

/-- Left diffusive part `1/2 δ_1` for `piCor1Err`. -/
@[expose] def mudCor1Err : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Left concentrating part `1/2 δ_0` for `piCor1Err`. -/
@[expose] def mucCor1Err : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0

/-- Right diffusive part `1/3 δ_0 + 1/6 δ_1` for `piCor1Err`. -/
@[expose] def nudCor1Err : Measure (Fin 2) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 6 : ℝ≥0∞) • Measure.dirac 1

/-- Right concentrating part `1/2 δ_1` for `piCor1Err`. -/
@[expose] def nucCor1Err : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Forward diffusive map `fun _ ↦ 1` for `piCor1Err`. -/
@[expose] def h1Cor1Err : Fin 2 → Fin 2 := fun _ ↦ 1

/-- Backward diffusive map `fun _ ↦ 0` for `piCor1Err`. -/
@[expose] def h2Cor1Err : Fin 2 → Fin 2 := fun _ ↦ 0

private lemma ennreal_third_add_sixth : (1 / 3 : ℝ≥0∞) + 1 / 6 = 1 / 2 := by
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp)).1 ?_
  simp only [ENNReal.toReal_add (by simp : (1 / 3 : ℝ≥0∞) ≠ ⊤) (by simp : (1 / 6 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

private lemma ennreal_sixth_add_half : (1 / 6 : ℝ≥0∞) + 1 / 2 = 2 / 3 := by
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num))).1 ?_
  simp only [ENNReal.toReal_add (by simp : (1 / 6 : ℝ≥0∞) ≠ ⊤) (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

private lemma ennreal_third_add_two_thirds : (1 / 3 : ℝ≥0∞) + 2 / 3 = 1 := by
  have h1 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h2 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (by simp)).1 ?_
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

/-- `muCor1Err` is a probability measure. -/
theorem isProbabilityMeasure_muCor1Err : IsProbabilityMeasure muCor1Err := by
  refine ⟨?_⟩
  simp only [muCor1Err_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- `nuCor1Err` is a probability measure. -/
theorem isProbabilityMeasure_nuCor1Err : IsProbabilityMeasure nuCor1Err := by
  refine ⟨?_⟩
  simp only [nuCor1Err_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ennreal_third_add_two_thirds

private lemma isCoupling_piCor1Err : TauCeti.IsCoupling piCor1Err muCor1Err nuCor1Err := by
  have hm : ∀ p : Fin 2 × Fin 2, AEMeasurable Prod.fst (Measure.dirac p) :=
    fun _ ↦ measurable_fst.aemeasurable
  have hs : ∀ p : Fin 2 × Fin 2, AEMeasurable Prod.snd (Measure.dirac p) :=
    fun _ ↦ measurable_snd.aemeasurable
  constructor
  · rw [piCor1Err_def, muCor1Err_def, Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_add _ _ measurable_fst, Measure.map_smul _ (hm _), Measure.map_smul _ (hm _),
      Measure.map_smul _ (hm _), Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, ← add_smul,
      ennreal_third_add_sixth]
  · rw [piCor1Err_def, nuCor1Err_def, Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul _ (hs _), Measure.map_smul _ (hs _),
      Measure.map_smul _ (hs _), Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd, add_assoc, ← add_smul,
      ennreal_sixth_add_half]

private lemma fin2_eq_zero_or_one : ∀ t : Fin 2, t = 0 ∨ t = 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- `piCor1Err` is a trim optimal plan for the constant negative cost `c ≡ -1`. -/
theorem isTrimPlan_piCor1Err :
    IsTrimPlan (fun _ : Fin 2 × Fin 2 ↦ (-1 : ℝ)) piCor1Err muCor1Err nuCor1Err := by
  have hprobμ := isProbabilityMeasure_muCor1Err
  have hprobν := isProbabilityMeasure_nuCor1Err
  rw [isTrimPlan_iff, isRealOptimalCoupling_iff]
  refine ⟨⟨isCoupling_piCor1Err, fun σ hσ ↦ ?_⟩, fun σ hσ ↦ ?_⟩
  · have hprobπ := isCoupling_piCor1Err.isProbabilityMeasure
    have hprobσ := hσ.isProbabilityMeasure
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      le_refl]
  · have hsupp_pi : atomSupport piCor1Err = {(0, 0), (0, 1), (1, 1)} := by
      ext ⟨a, b⟩
      rw [mem_atomSupport_iff, piCor1Err_def]
      fin_cases a <;> fin_cases b <;> simp
    have hcard_pi : (atomSupport piCor1Err).ncard = 3 := by
      rw [hsupp_pi, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    rw [hcard_pi]
    have hμfin := isFinitelySupported_of_fintype muCor1Err
    have hνfin := isFinitelySupported_of_fintype nuCor1Err
    have hσfin := hμfin.isFinitelySupported_coupling hνfin hσ.isCoupling
    have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
    have hfst0 : σ {((0 : Fin 2), 0)} + σ {((0 : Fin 2), 1)} = 1 / 2 := by
      have hm := hσ.isCoupling.measure_prod_univ (measurableSet_singleton (0 : Fin 2))
      have hunion : ({(0 : Fin 2)} : Set (Fin 2)) ×ˢ Set.univ =
          ({((0 : Fin 2), 0)} ∪ {((0 : Fin 2), 1)} : Set (Fin 2 × Fin 2)) := by
        ext ⟨x, y⟩
        exact ⟨fun ⟨hx, _⟩ ↦ by rcases fin2_eq_zero_or_one y with rfl | rfl <;> simp_all,
          fun h ↦ by rcases h with h | h <;> simp_all⟩
      rw [hunion, measure_union (by simp) (measurableSet_singleton _)] at hm
      simpa [muCor1Err_def] using hm
    have hfst1 : σ {((1 : Fin 2), 0)} + σ {((1 : Fin 2), 1)} = 1 / 2 := by
      have hm := hσ.isCoupling.measure_prod_univ (measurableSet_singleton (1 : Fin 2))
      have hunion : ({(1 : Fin 2)} : Set (Fin 2)) ×ˢ Set.univ =
          ({((1 : Fin 2), 0)} ∪ {((1 : Fin 2), 1)} : Set (Fin 2 × Fin 2)) := by
        ext ⟨x, y⟩
        exact ⟨fun ⟨hx, _⟩ ↦ by rcases fin2_eq_zero_or_one y with rfl | rfl <;> simp_all,
          fun h ↦ by rcases h with h | h <;> simp_all⟩
      rw [hunion, measure_union (by simp) (measurableSet_singleton _)] at hm
      simpa [muCor1Err_def] using hm
    have hsnd0 : σ {((0 : Fin 2), 0)} + σ {((1 : Fin 2), 0)} = 1 / 3 := by
      have hm := hσ.isCoupling.measure_univ_prod (measurableSet_singleton (0 : Fin 2))
      have hunion : (Set.univ : Set (Fin 2)) ×ˢ {(0 : Fin 2)} =
          ({((0 : Fin 2), 0)} ∪ {((1 : Fin 2), 0)} : Set (Fin 2 × Fin 2)) := by
        ext ⟨x, y⟩
        exact ⟨fun ⟨_, hy⟩ ↦ by rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp_all,
          fun h ↦ by rcases h with h | h <;> simp_all⟩
      rw [hunion, measure_union (by simp) (measurableSet_singleton _)] at hm
      simpa [nuCor1Err_def] using hm
    have hsnd1 : σ {((0 : Fin 2), 1)} + σ {((1 : Fin 2), 1)} = 2 / 3 := by
      have hm := hσ.isCoupling.measure_univ_prod (measurableSet_singleton (1 : Fin 2))
      have hunion : (Set.univ : Set (Fin 2)) ×ˢ {(1 : Fin 2)} =
          ({((0 : Fin 2), 1)} ∪ {((1 : Fin 2), 1)} : Set (Fin 2 × Fin 2)) := by
        ext ⟨x, y⟩
        exact ⟨fun ⟨_, hy⟩ ↦ by rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp_all,
          fun h ↦ by rcases h with h | h <;> simp_all⟩
      rw [hunion, measure_union (by simp) (measurableSet_singleton _)] at hm
      simpa [nuCor1Err_def] using hm
    have hto0 : (σ {((0 : Fin 2), 0)}).toReal + (σ {((0 : Fin 2), 1)}).toReal = 1 / 2 := by
      have h := congrArg ENNReal.toReal hfst0
      rwa [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    have hto1 : (σ {((1 : Fin 2), 0)}).toReal + (σ {((1 : Fin 2), 1)}).toReal = 1 / 2 := by
      have h := congrArg ENNReal.toReal hfst1
      rwa [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    have hts0 : (σ {((0 : Fin 2), 0)}).toReal + (σ {((1 : Fin 2), 0)}).toReal = 1 / 3 := by
      have h := congrArg ENNReal.toReal hsnd0
      rwa [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    have h01_ne : σ {((0 : Fin 2), 1)} ≠ 0 := by
      intro h0
      rw [h0, ENNReal.toReal_zero, add_zero] at hto0
      have hnn : 0 ≤ (σ {((1 : Fin 2), 0)}).toReal := ENNReal.toReal_nonneg
      linarith
    have h11_ne : σ {((1 : Fin 2), 1)} ≠ 0 := by
      intro h0
      rw [h0, ENNReal.toReal_zero, add_zero] at hto1
      have hnn : 0 ≤ (σ {((0 : Fin 2), 0)}).toReal := ENNReal.toReal_nonneg
      linarith
    by_cases h00 : σ {((0 : Fin 2), 0)} = 0
    · have h10_ne : σ {((1 : Fin 2), 0)} ≠ 0 := by
        intro h0
        rw [h00, h0, add_zero] at hsnd0
        have h := congrArg ENNReal.toReal hsnd0
        rw [ENNReal.toReal_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
        norm_num at h
      have hsub : ({((0 : Fin 2), 1), ((1 : Fin 2), 0), ((1 : Fin 2), 1)} :
          Set (Fin 2 × Fin 2)) ⊆ atomSupport σ := by
        rintro z (rfl | rfl | rfl) <;> simp only [mem_atomSupport_iff] <;> assumption
      have hcard3 : ({((0 : Fin 2), 1), ((1 : Fin 2), 0), ((1 : Fin 2), 1)} :
          Set (Fin 2 × Fin 2)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_singleton]
      exact hcard3 ▸ Set.ncard_le_ncard hsub hσfin.finite_atomSupport
    · have hsub : ({((0 : Fin 2), 0), ((0 : Fin 2), 1), ((1 : Fin 2), 1)} :
          Set (Fin 2 × Fin 2)) ⊆ atomSupport σ := by
        rintro z (rfl | rfl | rfl) <;> simp only [mem_atomSupport_iff] <;> assumption
      have hcard3 : ({((0 : Fin 2), 0), ((0 : Fin 2), 1), ((1 : Fin 2), 1)} :
          Set (Fin 2 × Fin 2)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_singleton]
      exact hcard3 ▸ Set.ncard_le_ncard hsub hσfin.finite_atomSupport

/-- Explicit diffusive decomposition of `piCor1Err` with both diffusive supports nonempty. -/
theorem isDiffusiveDecomposition_cor1Err :
    IsDiffusiveDecomposition piCor1Err muCor1Err mudCor1Err mucCor1Err
      nuCor1Err nudCor1Err nucCor1Err h1Cor1Err h2Cor1Err := by
  rw [isDiffusiveDecomposition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [muCor1Err_def, mudCor1Err, mucCor1Err, add_comm]
  · rw [nuCor1Err_def, nudCor1Err, nucCor1Err, add_assoc, ← add_smul, ennreal_sixth_add_half]
  · have hm1 : Measurable fun x : Fin 2 ↦ (x, h1Cor1Err x) := Measurable.of_discrete
    have hm2 : Measurable fun y : Fin 2 ↦ (h2Cor1Err y, y) := Measurable.of_discrete
    rw [piCor1Err_def, mudCor1Err, nudCor1Err, Measure.map_smul _ hm1.aemeasurable,
      Measure.map_add _ _ hm2, Measure.map_smul _ hm2.aemeasurable,
      Measure.map_smul _ hm2.aemeasurable, Measure.map_dirac' hm1, Measure.map_dirac' hm2,
      Measure.map_dirac' hm2]
    simp only [h1Cor1Err, h2Cor1Err]
    abel

/-- Both diffusive supports of `cor1Err` are nonempty (`{1}` and `{0, 1}`). -/
theorem atomSupport_mudCor1Err_nonempty :
    (atomSupport mudCor1Err).Nonempty ∧ (atomSupport nudCor1Err).Nonempty := by
  refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
  · simp [mem_atomSupport_iff, mudCor1Err]
  · simp [mem_atomSupport_iff, nudCor1Err]

/-- The minimal diffusive weight of the `cor1Err` decomposition is `1 / 6`. -/
theorem minDiffusiveWeight_cor1Err_eq :
    minDiffusiveWeight mudCor1Err nudCor1Err = 1 / 6 := by
  refine le_antisymm ?_ (le_minDiffusiveWeight ?_ ?_)
  · have h1 : (1 : Fin 2) ∈ atomSupport nudCor1Err := by
      simp [mem_atomSupport_iff, nudCor1Err]
    have hle := minDiffusiveWeight_le_right mudCor1Err h1
    simpa [nudCor1Err] using hle
  · intro a ha
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exfalso; simp [mem_atomSupport_iff, mudCor1Err] at ha
    · simp only [mudCor1Err, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
      rw [← ennreal_third_add_sixth]
      exact le_add_self
  · intro b hb
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · simp only [nudCor1Err, add_apply, smul_apply, smul_eq_mul]
      have h0 : (Measure.dirac (1 : Fin 2)) {0} = 0 := by simp
      have h1 : (Measure.dirac (0 : Fin 2)) {0} = 1 := by simp
      rw [h0, h1, mul_one, mul_zero, add_zero, ← ENNReal.toReal_le_toReal (by simp) (by simp)]
      norm_num
    · simp only [nudCor1Err, add_apply, smul_apply, smul_eq_mul]
      have h0 : (Measure.dirac (0 : Fin 2)) {1} = 0 := by simp
      have h1 : (Measure.dirac (1 : Fin 2)) {1} = 1 := by simp
      rw [h0, h1, mul_zero, mul_one, zero_add]

/-- **Negative-cost counterexample (with `|·|` norm).** For `c ≡ -1`,
`∫ c dπ = -1 < 1/6 = α * W_c^{(∞)}`. -/
theorem cor1Err_integral_lt_mul_supTransportCost :
    let c : Fin 2 × Fin 2 → ℝ := fun _ ↦ -1
    ∫ z, c z ∂piCor1Err <
      (minDiffusiveWeight mudCor1Err nudCor1Err).toReal *
        (supTransportCost (fun z ↦ ‖c z‖ₑ) muCor1Err nuCor1Err).toReal := by
  dsimp only
  have hprobμ := isProbabilityMeasure_muCor1Err
  have hprobπ := isCoupling_piCor1Err.isProbabilityMeasure
  have hint : ∫ z, (-1 : ℝ) ∂piCor1Err = -1 := by simp
  have hsup : supTransportCost (fun _ : Fin 2 × Fin 2 ↦ ‖(-1 : ℝ)‖ₑ) muCor1Err nuCor1Err = 1 := by
    refine le_antisymm ?_ (le_supTransportCost fun σ hσ ↦ ?_)
    · refine (supTransportCost_le_essSup isCoupling_piCor1Err _).trans_eq ?_
      rw [← eLpNormEssSup_eq_essSup_eNorm]
      simpa using eLpNormEssSup_const (-1 : ℝ) (IsProbabilityMeasure.ne_zero piCor1Err)
    · have hprobσ := hσ.isProbabilityMeasure
      rw [← eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_const (-1 : ℝ)
        (IsProbabilityMeasure.ne_zero σ)]
      simp
  rw [hint, minDiffusiveWeight_cor1Err_eq, hsup, ENNReal.toReal_one, mul_one,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- **Negative-cost counterexample (`realTransportCost` form).** For `c ≡ -1`,
`W_c(μ, ν) = -1 < 1/6 = α * W_c^{(∞)}(μ, ν)`. -/
theorem cor1Err_realTransportCost_lt_mul_supTransportCost :
    let c : Fin 2 × Fin 2 → ℝ := fun _ ↦ -1
    realTransportCost c muCor1Err nuCor1Err <
      (minDiffusiveWeight mudCor1Err nudCor1Err).toReal *
        (supTransportCost (fun z ↦ ‖c z‖ₑ) muCor1Err nuCor1Err).toReal := by
  dsimp only
  rw [isTrimPlan_piCor1Err.isRealOptimalCoupling.realTransportCost_eq,
    realTransportFunctional_apply]
  exact cor1Err_integral_lt_mul_supTransportCost

/-- **Negative-cost counterexample (without `|·|`).** Since `0 < α = 1/6 < 1`, even multiplying
`α` by `-1` gives `-1 < -1/6`. -/
theorem cor1Err_integral_lt_mul_signedEssSup :
    ∫ _, (-1 : ℝ) ∂piCor1Err < (minDiffusiveWeight mudCor1Err nudCor1Err).toReal * (-1 : ℝ) := by
  have hprobμ := isProbabilityMeasure_muCor1Err
  have hprobπ := isCoupling_piCor1Err.isProbabilityMeasure
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    minDiffusiveWeight_cor1Err_eq, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

end Cor1Erratum

/-! ### 5. Uniform marginal-gap lower bound via bipartite-forest bridge cuts -/

section Corollary2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **minimal nonzero marginal gap** between two measures `μ` and `ν`:
`min_{(A, B) ∈ K(μ, ν)} |μ(A) - ν(B)|`, defined as the infimum of `max (μ A - ν B) (ν B - μ A)`
over all pairs of finite subsets `(A, B)` with `μ A ≠ ν B`. -/
@[expose] def minMarginalGap (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (A : Finset X) (B : Finset Y) (_ : μ (A : Set X) ≠ ν (B : Set Y)),
    max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X))

/-- Definitional equation for `minMarginalGap`. -/
theorem minMarginalGap_def (μ : Measure X) (ν : Measure Y) :
    minMarginalGap μ ν =
      ⨅ (A : Finset X) (B : Finset Y) (_ : μ (A : Set X) ≠ ν (B : Set Y)),
        max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) := rfl

/-- Any pair of finite sets with unequal `μ`- and `ν`-measure bounds `minMarginalGap` from above. -/
theorem minMarginalGap_le {μ : Measure X} {ν : Measure Y} {A : Finset X} {B : Finset Y}
    (h : μ (A : Set X) ≠ ν (B : Set Y)) :
    minMarginalGap μ ν ≤
      max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) :=
  iInf_le_of_le A (iInf_le_of_le B (iInf_le _ h))

/-- A uniform lower bound on `max (μ A - ν B) (ν B - μ A)` across all finite sets with
`μ A ≠ ν B` bounds `minMarginalGap` from below. -/
theorem le_minMarginalGap {μ : Measure X} {ν : Measure Y} {r : ℝ≥0∞}
    (h : ∀ (A : Finset X) (B : Finset Y), μ (A : Set X) ≠ ν (B : Set Y) →
      r ≤ max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X))) :
    r ≤ minMarginalGap μ ν :=
  le_iInf₂ fun A B ↦ le_iInf (h A B)

section MarginalGapProperties

private lemma measure_finset_inter_atomSupport {A : Type*} [MeasurableSpace A]
    {ρ : Measure A} (hρ : IsFinitelySupported ρ) (S : Set A)
    [DecidablePred (· ∈ S)] :
    ρ S = ρ ((hρ.atomSupportFinset.filter (· ∈ S) : Finset A) : Set A) := by
  have hfin : IsFiniteMeasure ρ := hρ.isFiniteMeasure
  have hS : ρ S = ρ (S ∩ hρ.atomSupportFinset) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : S ⊆ (S ∩ hρ.atomSupportFinset) ∪ (hρ.atomSupportFinset : Set A)ᶜ := by
      intro x hx
      by_cases hxm : x ∈ (hρ.atomSupportFinset : Set A)
      · exact Or.inl ⟨hx, hxm⟩
      · exact Or.inr hxm
    have hnull : ρ (hρ.atomSupportFinset : Set A)ᶜ = 0 := by
      simpa only [hρ.coe_atomSupportFinset] using hρ.measure_compl_atomSupport_eq_zero
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  rw [hS]
  congr 1
  ext x
  simp [and_comm]

private lemma symDiff_pos_of_ne {a b : ℝ≥0∞} (h : a ≠ b) : 0 < max (a - b) (b - a) := by
  by_contra h0
  have heq0 : max (a - b) (b - a) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
  have h1 : a - b = 0 := nonpos_iff_eq_zero.1 ((le_max_left _ _).trans heq0.le)
  have h2 : b - a = 0 := nonpos_iff_eq_zero.1 ((le_max_right _ _).trans heq0.le)
  exact h (le_antisymm (tsub_eq_zero_iff_le.1 h1) (tsub_eq_zero_iff_le.1 h2))

private lemma symDiff_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    max (a - b) (b - a) ≠ ⊤ :=
  max_ne_top (ENNReal.sub_ne_top ha) (ENNReal.sub_ne_top hb)

private lemma symDiff_eq_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    max (a - b) (b - a) = ENNReal.ofReal |a.toReal - b.toReal| := by
  rcases le_total a b with hle | hle
  · have hsub : a - b = 0 := tsub_eq_zero_of_le hle
    rw [hsub, max_eq_right zero_le, abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb hle)),
      neg_sub, ← ENNReal.toReal_sub_of_le hle hb, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
  · have hsub : b - a = 0 := tsub_eq_zero_of_le hle
    rw [hsub, max_eq_left zero_le, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha hle)),
      ← ENNReal.toReal_sub_of_le hle ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]

/-- For finitely supported measures, `minMarginalGap μ ν` also bounds `max (μ A - ν B) (ν B - μ A)`
for arbitrary (not necessarily finite) sets `A, B` with `μ A ≠ ν B`. -/
theorem minMarginalGap_le_edist_set {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    {A : Set X} {B : Set Y} (h : μ A ≠ ν B) :
    minMarginalGap μ ν ≤ max (μ A - ν B) (ν B - μ A) := by
  classical
  rw [measure_finset_inter_atomSupport hμ A, measure_finset_inter_atomSupport hν B] at h ⊢
  exact minMarginalGap_le h

/-- For nonzero finitely supported measures, `minMarginalGap μ ν` is attained by some pair of
finite subsets `(A, B)` of the atom supports with `μ A ≠ ν B`. -/
theorem IsFinitelySupported.exists_eq_minMarginalGap {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    ∃ A : Finset X, ∃ B : Finset Y, μ (A : Set X) ≠ ν (B : Set Y) ∧
      minMarginalGap μ ν =
        max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) := by
  classical
  let P : Finset (Finset X × Finset Y) :=
    (hμ.atomSupportFinset.powerset ×ˢ hν.atomSupportFinset.powerset).filter
      fun p ↦ μ (p.1 : Set X) ≠ ν (p.2 : Set Y)
  have hPne : P.Nonempty := by
    refine ⟨(hμ.atomSupportFinset, ∅), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_powerset.2 le_rfl, Finset.mem_powerset.2 (Finset.empty_subset _)⟩, ?_⟩⟩
    have hfull : μ (hμ.atomSupportFinset : Set X) = μ Set.univ := by
      simpa using (measure_finset_inter_atomSupport hμ Set.univ).symm
    simp only [Finset.coe_empty, measure_empty, hfull, ne_eq, Measure.measure_univ_eq_zero]
    exact hμ₀
  obtain ⟨⟨A₀, B₀⟩, hmem₀, hmin₀⟩ :=
    P.exists_min_image
      (fun p ↦ max (μ (p.1 : Set X) - ν (p.2 : Set Y)) (ν (p.2 : Set Y) - μ (p.1 : Set X))) hPne
  have hne₀ : μ (A₀ : Set X) ≠ ν (B₀ : Set Y) := (Finset.mem_filter.1 hmem₀).2
  refine ⟨A₀, B₀, hne₀, le_antisymm (minMarginalGap_le hne₀) (le_minMarginalGap fun A B hne ↦ ?_)⟩
  have hA :
      μ (A : Set X) = μ ((hμ.atomSupportFinset.filter (· ∈ (A : Set X)) : Finset X) : Set X) :=
    measure_finset_inter_atomSupport hμ (A : Set X)
  have hB :
      ν (B : Set Y) = ν ((hν.atomSupportFinset.filter (· ∈ (B : Set Y)) : Finset Y) : Set Y) :=
    measure_finset_inter_atomSupport hν (B : Set Y)
  rw [hA, hB] at hne ⊢
  exact hmin₀ (hμ.atomSupportFinset.filter (· ∈ (A : Set X)),
    hν.atomSupportFinset.filter (· ∈ (B : Set Y)))
    (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_powerset.2
      (Finset.filter_subset _ _), Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, hne⟩)

/-- For nonzero finitely supported measures, `minMarginalGap μ ν` is strictly positive. -/
theorem IsFinitelySupported.minMarginalGap_pos {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    0 < minMarginalGap μ ν := by
  obtain ⟨A, B, hne, heq⟩ := hμ.exists_eq_minMarginalGap hν hμ₀
  rw [heq]
  exact symDiff_pos_of_ne hne

/-- For nonzero finitely supported measures, `minMarginalGap μ ν` is finite (`≠ ⊤`). -/
theorem IsFinitelySupported.minMarginalGap_ne_top {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hμ₀ : μ ≠ 0) :
    minMarginalGap μ ν ≠ ⊤ := by
  have hfinμ := hμ.isFiniteMeasure
  have hfinν := hν.isFiniteMeasure
  obtain ⟨A, B, -, heq⟩ := hμ.exists_eq_minMarginalGap hν hμ₀
  rw [heq]
  exact symDiff_ne_top (measure_ne_top μ _) (measure_ne_top ν _)

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- For two Dirac measures `δ_a` and `δ_b`, `minMarginalGap (δ_a) (δ_b) = 1`. -/
@[simp]
theorem minMarginalGap_dirac_dirac (a : X) (b : Y) :
    minMarginalGap (Measure.dirac a) (Measure.dirac b) = 1 := by
  refine le_antisymm ?_ (le_minMarginalGap fun A B hne ↦ ?_)
  · simpa [Measure.dirac_apply] using
      minMarginalGap_le (μ := Measure.dirac a) (ν := Measure.dirac b) (A := {a}) (B := ∅)
        (by simp)
  · classical
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;>
      simp [Measure.dirac_apply, ha, hb] at hne ⊢

/-- Real-sum characterization of `minMarginalGap`: `(minMarginalGap μ ν).toReal` equals the infimum
of `|∑ x ∈ A, (μ {x}).toReal - ∑ y ∈ B, (ν {y}).toReal|` over all finite `A, B` where this
difference is positive. -/
theorem IsFinitelySupported.minMarginalGap_toReal_eq_sInf
    {μ : Measure X} {ν : Measure Y} (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) :
    (minMarginalGap μ ν).toReal =
      sInf {r : ℝ | ∃ (A : Finset X) (B : Finset Y),
        r = |∑ x ∈ A, (μ {x}).toReal - ∑ y ∈ B, (ν {y}).toReal| ∧ 0 < r} := by
  have hfinμ := hμ.isFiniteMeasure
  have hfinν := hν.isFiniteMeasure
  have hmeasure_sum : ∀ (A : Finset X), (μ (A : Set X)).toReal = ∑ x ∈ A, (μ {x}).toReal :=
    fun A ↦ by
      have hdisj : (A : Set X) = ⋃ x ∈ A, ({x} : Set X) := by ext x; simp
      rw [hdisj, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
        (fun x _ ↦ measurableSet_singleton x),
        ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]
  have hmeasure_sum' : ∀ (B : Finset Y), (ν (B : Set Y)).toReal = ∑ y ∈ B, (ν {y}).toReal :=
    fun B ↦ by
      have hdisj : (B : Set Y) = ⋃ y ∈ B, ({y} : Set Y) := by ext y; simp
      rw [hdisj, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
        (fun y _ ↦ measurableSet_singleton y),
        ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν {y})]
  have hed : ∀ (A : Finset X) (B : Finset Y),
      max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) =
        ENNReal.ofReal |∑ x ∈ A, (μ {x}).toReal - ∑ y ∈ B, (ν {y}).toReal| := fun A B ↦ by
    rw [symDiff_eq_ofReal_abs (measure_ne_top μ _) (measure_ne_top ν _),
      hmeasure_sum A, hmeasure_sum' B]
  obtain ⟨A₀, B₀, hne₀, heq₀⟩ := hμ.exists_eq_minMarginalGap hν hμ₀
  have hpos₀ : 0 < |∑ x ∈ A₀, (μ {x}).toReal - ∑ y ∈ B₀, (ν {y}).toReal| := by
    rw [← hmeasure_sum A₀, ← hmeasure_sum' B₀, abs_pos, sub_ne_zero]
    exact fun h ↦ hne₀
      ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 h)
  have hval₀ : (minMarginalGap μ ν).toReal =
      |∑ x ∈ A₀, (μ {x}).toReal - ∑ y ∈ B₀, (ν {y}).toReal| := by
    rw [heq₀, hed A₀ B₀, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hne_set : ({r : ℝ | ∃ (A : Finset X) (B : Finset Y),
      r = |∑ x ∈ A, (μ {x}).toReal - ∑ y ∈ B, (ν {y}).toReal| ∧ 0 < r}).Nonempty :=
    ⟨|∑ x ∈ A₀, (μ {x}).toReal - ∑ y ∈ B₀, (ν {y}).toReal|, A₀, B₀, rfl, hpos₀⟩
  refine le_antisymm (le_csInf hne_set ?_) ?_
  · rintro r ⟨A, B, rfl, hpos⟩
    have hne : μ (A : Set X) ≠ ν (B : Set Y) := fun h ↦ by
      rw [← hmeasure_sum A, ← hmeasure_sum' B, h, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hle := ENNReal.toReal_mono (by rw [hed]; exact ENNReal.ofReal_ne_top)
      (minMarginalGap_le hne)
    rwa [hed, ENNReal.toReal_ofReal (abs_nonneg _)] at hle
  · rw [hval₀]
    exact csInf_le ⟨0, fun _ ⟨_, _, hr, _⟩ ↦ hr ▸ abs_nonneg _⟩ ⟨A₀, B₀, rfl, hpos₀⟩

/-- **Key bipartite-forest bridge cut lemma.** For any trim plan `π` between finitely supported
measures `μ` and `ν` and any atom `(a, b) ∈ atomSupport π`, deleting the bridge edge
`s(Sum.inl a, Sum.inr b)` from `supportBipartiteGraph π` cuts the support into subsets `A ⊆ spt(μ)`
and `B ⊆ spt(ν)` with `π {(a, b)} + ∑ y ∈ B, ν {y} = ∑ x ∈ A, μ {x}`. -/
theorem IsTrimPlan.exists_finset_cut_eq_plan_atom
    {c : X × Y → ℝ} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsTrimPlan c π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    {a : X} {b : Y} (hab : (a, b) ∈ atomSupport π) :
    ∃ A : Finset X, ∃ B : Finset Y,
      A ⊆ hμ.atomSupportFinset ∧ B ⊆ hν.atomSupportFinset ∧
        π {(a, b)} + ∑ y ∈ B, ν {y} = ∑ x ∈ A, μ {x} := by
  classical
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  let G := supportBipartiteGraph π
  let e : Sym2 (X ⊕ Y) := s(Sum.inl a, Sum.inr b)
  let G' := G.deleteEdges {e}
  have hGacyc : G.IsAcyclic := hπ.isAcyclic_supportBipartiteGraph hμ hν
  have hadj : G.Adj (Sum.inl a) (Sum.inr b) := (supportBipartiteGraph_inl_inr π a b).2 hab
  have hbridge : G.IsBridge e := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hGacyc hadj
  have hnot_reach : ¬ G'.Reachable (Sum.inl a) (Sum.inr b) := SimpleGraph.isBridge_iff.1 hbridge
  let A : Finset X := hμ.atomSupportFinset.filter fun x ↦ G'.Reachable (Sum.inl a) (Sum.inl x)
  let B : Finset Y := hν.atomSupportFinset.filter fun y ↦ G'.Reachable (Sum.inl a) (Sum.inr y)
  have hsub := atomSupport_subset_prod_of_isCoupling hπ.isCoupling
  have hab_prod := hsub hab
  have haA : a ∈ A := Finset.mem_filter.2
    ⟨(hμ.mem_atomSupportFinset_iff a).2 hab_prod.1, SimpleGraph.Reachable.rfl⟩
  have hbB : b ∉ B := fun h ↦ hnot_reach (Finset.mem_filter.1 h).2
  have hcut_iff : ∀ x y, (x, y) ∈ atomSupport π → (x, y) ≠ (a, b) → (x ∈ A ↔ y ∈ B) := by
    intro x y hxy hne
    have hxy_prod := hsub hxy
    have hadj_xy : G.Adj (Sum.inl x) (Sum.inr y) := (supportBipartiteGraph_inl_inr π x y).2 hxy
    have hne_e : s(Sum.inl x, Sum.inr y) ≠ e := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact Sum.inl_ne_inr h1
    have hadj' : G'.Adj (Sum.inl x) (Sum.inr y) := SimpleGraph.deleteEdges_adj.2 ⟨hadj_xy, hne_e⟩
    have hxS : x ∈ hμ.atomSupportFinset := (hμ.mem_atomSupportFinset_iff x).2 hxy_prod.1
    have hyT : y ∈ hν.atomSupportFinset := (hν.mem_atomSupportFinset_iff y).2 hxy_prod.2
    simp only [A, B, Finset.mem_filter, hxS, hyT, true_and]
    exact ⟨fun hr ↦ hr.trans hadj'.reachable, fun hr ↦ hr.trans hadj'.symm.reachable⟩
  have hsubST : atomSupport π ⊆ ((hμ.atomSupportFinset ×ˢ hν.atomSupportFinset :
      Finset (X × Y)) : Set (X × Y)) := hsub.trans (by simp)
  have hπeq : π = ∑ z ∈ hμ.atomSupportFinset ×ˢ hν.atomSupportFinset, π {z} • Measure.dirac z :=
    hπfin.eq_sum_dirac_of_subset hsubST
  have hμx : ∀ x : X, μ {x} = ∑ y ∈ hν.atomSupportFinset, π {(x, y)} := fun x ↦ by
    have h1 := hπ.isCoupling.measure_prod_univ (measurableSet_singleton x)
    conv_lhs => rw [← h1, hπeq, sum_apply]
    simp only [smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ ((measurableSet_singleton x).prod MeasurableSet.univ),
      Set.indicator_apply, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    have hsplit : ∀ x₁ : X,
        (∑ x₂ ∈ hν.atomSupportFinset, if x₁ = x then π {(x₁, x₂)} else 0) =
          if x₁ = x then ∑ x₂ ∈ hν.atomSupportFinset, π {(x₁, x₂)} else 0 := fun x₁ ↦ by
      split_ifs <;> simp
    simp_rw [hsplit]
    by_cases hxS : x ∈ hμ.atomSupportFinset
    · simp [Finset.sum_ite_eq', hxS]
    · simp only [Finset.sum_ite_eq', hxS, ↓reduceIte]
      exact (Finset.sum_eq_zero fun y _ ↦ not_not.1 (mt mem_atomSupport_iff.2 fun hmem ↦
        hxS ((hμ.mem_atomSupportFinset_iff x).2 (hsub hmem).1))).symm
  have hνy : ∀ y : Y, ν {y} = ∑ x ∈ hμ.atomSupportFinset, π {(x, y)} := fun y ↦ by
    have h1 := hπ.isCoupling.measure_univ_prod (measurableSet_singleton y)
    conv_lhs => rw [← h1, hπeq, sum_apply]
    simp only [smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton y)),
      Set.indicator_apply, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    have hsplit : ∀ x₂ : Y,
        (∑ x₁ ∈ hμ.atomSupportFinset, if x₂ = y then π {(x₁, x₂)} else 0) =
          if x₂ = y then ∑ x₁ ∈ hμ.atomSupportFinset, π {(x₁, x₂)} else 0 := fun x₂ ↦ by
      split_ifs <;> simp
    simp_rw [hsplit]
    by_cases hyT : y ∈ hν.atomSupportFinset
    · simp [Finset.sum_ite_eq', hyT]
    · simp only [Finset.sum_ite_eq', hyT, ↓reduceIte]
      exact (Finset.sum_eq_zero fun x _ ↦ not_not.1 (mt mem_atomSupport_iff.2 fun hmem ↦
        hyT ((hν.mem_atomSupportFinset_iff y).2 (hsub hmem).2))).symm
  have hsumA : ∑ x ∈ A, μ {x} =
      ∑ z ∈ hμ.atomSupportFinset ×ˢ hν.atomSupportFinset, if z.1 ∈ A then π {z} else 0 := by
    rw [Finset.sum_product]
    have hfilt : hμ.atomSupportFinset.filter (· ∈ A) = A := by ext x; simp [A]
    calc
      ∑ x ∈ A, μ {x}
          = ∑ x ∈ hμ.atomSupportFinset.filter (· ∈ A),
              ∑ y ∈ hν.atomSupportFinset, π {(x, y)} := by
            rw [hfilt]; exact Finset.sum_congr rfl fun x _ ↦ hμx x
      _ = ∑ x ∈ hμ.atomSupportFinset,
            if x ∈ A then ∑ y ∈ hν.atomSupportFinset, π {(x, y)} else 0 :=
          Finset.sum_filter _ _
      _ = ∑ x ∈ hμ.atomSupportFinset, ∑ y ∈ hν.atomSupportFinset,
            if x ∈ A then π {(x, y)} else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
  have hsumB : ∑ y ∈ B, ν {y} =
      ∑ z ∈ hμ.atomSupportFinset ×ˢ hν.atomSupportFinset, if z.2 ∈ B then π {z} else 0 := by
    rw [Finset.sum_product, Finset.sum_comm]
    have hfilt : hν.atomSupportFinset.filter (· ∈ B) = B := by ext y; simp [B]
    calc
      ∑ y ∈ B, ν {y}
          = ∑ y ∈ hν.atomSupportFinset.filter (· ∈ B),
              ∑ x ∈ hμ.atomSupportFinset, π {(x, y)} := by
            rw [hfilt]; exact Finset.sum_congr rfl fun y _ ↦ hνy y
      _ = ∑ y ∈ hν.atomSupportFinset,
            if y ∈ B then ∑ x ∈ hμ.atomSupportFinset, π {(x, y)} else 0 :=
          Finset.sum_filter _ _
      _ = ∑ y ∈ hν.atomSupportFinset, ∑ x ∈ hμ.atomSupportFinset,
            if y ∈ B then π {(x, y)} else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
  have hab_mem : (a, b) ∈ hμ.atomSupportFinset ×ˢ hν.atomSupportFinset :=
    Finset.mem_product.2 ⟨(hμ.mem_atomSupportFinset_iff a).2 hab_prod.1,
      (hν.mem_atomSupportFinset_iff b).2 hab_prod.2⟩
  have hpointwise : ∀ z ∈ hμ.atomSupportFinset ×ˢ hν.atomSupportFinset,
      (if z = (a, b) then π {(a, b)} else 0) + (if z.2 ∈ B then π {z} else 0) =
        if z.1 ∈ A then π {z} else 0 := by
    intro z _
    by_cases hz : z = (a, b)
    · subst hz; simp [haA, hbB]
    · simp only [hz, ↓reduceIte, zero_add]
      by_cases hzsupp : z ∈ atomSupport π
      · have hiff := hcut_iff z.1 z.2 hzsupp (by rwa [Prod.eta])
        by_cases h1 : z.1 ∈ A
        · simp [h1, hiff.1 h1]
        · simp [h1, hiff.not.1 h1]
      · have hz0 : π {z} = 0 := not_not.1 (mt mem_atomSupport_iff.2 hzsupp)
        simp [hz0]
  refine ⟨A, B, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
  rw [hsumA, hsumB, ← Finset.sum_congr rfl hpointwise, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hab_mem]

/-- Every atom weight `π {(a, b)}` of a trim plan is bounded below by `minMarginalGap μ ν`. -/
theorem IsTrimPlan.minMarginalGap_le_plan_atom
    {c : X × Y → ℝ} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsTrimPlan c π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    {a : X} {b : Y} (hab : (a, b) ∈ atomSupport π) :
    minMarginalGap μ ν ≤ π {(a, b)} := by
  have hfinμ := hμ.isFiniteMeasure
  have hfinν := hν.isFiniteMeasure
  obtain ⟨A, B, -, -, hcut⟩ := hπ.exists_finset_cut_eq_plan_atom hμ hν hab
  have hμA : μ (A : Set X) = ∑ x ∈ A, μ {x} := by
    have hdisj : (A : Set X) = ⋃ x ∈ A, ({x} : Set X) := by ext x; simp
    rw [hdisj, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  have hνB : ν (B : Set Y) = ∑ y ∈ B, ν {y} := by
    have hdisj : (B : Set Y) = ⋃ y ∈ B, ({y} : Set Y) := by ext y; simp
    rw [hdisj, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun y _ ↦ measurableSet_singleton y)]
  have hνB_top : ν (B : Set Y) ≠ ⊤ := measure_ne_top ν _
  have hdiff :
      max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) = π {(a, b)} := by
    rw [hμA, hνB, ← hcut, ENNReal.add_sub_cancel_right (hνB ▸ hνB_top),
      tsub_eq_zero_of_le le_add_self, max_eq_left zero_le]
  have hne : μ (A : Set X) ≠ ν (B : Set Y) := by
    intro heq
    have hzero :
        max (μ (A : Set X) - ν (B : Set Y)) (ν (B : Set Y) - μ (A : Set X)) = 0 := by
      simp [heq]
    rw [hdiff] at hzero
    exact (mem_atomSupport_iff.1 hab) hzero
  rw [← hdiff]
  exact minMarginalGap_le hne

/-- For any trim plan `π` between nonzero finitely supported measures `μ` and `ν`, there exists a
diffusive model decomposition `(μd, μc, νd, νc, h₁, h₂)` whose minimal diffusive weight satisfies
`minMarginalGap μ ν ≤ minDiffusiveWeight μd νd`. -/
theorem IsTrimPlan.exists_diffusiveDecomposition_minDiffusiveWeight_ge
    {c : X × Y → ℝ} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsTrimPlan c π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) :
    ∃ μd μc νd νc h₁ h₂,
      Measurable h₁ ∧ Measurable h₂ ∧
      IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ ∧
      minMarginalGap μ ν ≤ minDiffusiveWeight μd νd := by
  obtain ⟨μd, μc, νd, νc, h₁, h₂, hh₁, hh₂, hdec, hwμ, hwν⟩ :=
    hπ.exists_diffusiveDecomposition_of_eq_weights hμ hν hμ₀
  refine ⟨μd, μc, νd, νc, h₁, h₂, hh₁, hh₂, hdec, le_minDiffusiveWeight ?_ ?_⟩
  · intro a ha
    obtain ⟨hab, heq⟩ := hwμ a ha
    rw [heq]
    exact hπ.minMarginalGap_le_plan_atom hμ hν hab
  · intro b hb
    obtain ⟨hab, heq⟩ := hwν b hb
    rw [heq]
    exact hπ.minMarginalGap_le_plan_atom hμ hν hab

end MarginalGapProperties

end Corollary2

end Papers.arxiv_2104_13106
