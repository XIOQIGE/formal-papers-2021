module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.Defs
public import PaperLib.Optimization.WassersteinDRO.ConcaveDuality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact Reformulation for Distributionally Robust Joint Chance Constraints

Formalization of Section 1.1 (complement probability and indicator expectation forms of `Z_D`)
and Section 2 (exact deterministic reformulation of `Z_D`) of Yining Gu and Yanjun Wang,
*Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric*
(`arXiv:2103.04790`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.04790».violationIndicator`: violation indicator function
  `1_{∃ t, f_t(x, ξ) < 0}`, with measurability and complement/expectation equivalences
  `mem_Z_D_iff_violation_prob_le` and `mem_Z_D_iff_indicator_integral_le`.
- `Papers.«arxiv-2103.04790».lemma1_dual_reformulation` and
  `Papers.«arxiv-2103.04790».lemma1_dual_reformulation_le_iff`: Esfahani–Kuhn Wasserstein
  strong duality on `wassersteinBall` and `dualNorm`.
- `Papers.«arxiv-2103.04790».charLtZero`, `Papers.«arxiv-2103.04790».lemma2_indicator_eq_max`,
  `Papers.«arxiv-2103.04790».lemma2_indicator_eq_iSup_fin`, and
  `Papers.«arxiv-2103.04790».lemma2_neg_constituent_convex`: concave pointwise-maximum
  representation of the violation indicator.
- `Papers.«arxiv-2103.04790».sup_dotProduct_lt_zero_eq_le_zero`,
  `Papers.«arxiv-2103.04790».lagrange_duality_active_constraint`,
  `Papers.«arxiv-2103.04790».mem_Z_D_iff_mem_Z_D_exact`, and
  `Papers.«arxiv-2103.04790».theorem1_exact_reformulation`: exact reformulation
  `Z_D = Z_D_exact`.
- `Papers.«arxiv-2103.04790».remark1_G_f_integrand_concave`: concavity of the inner objective
  of `G_f` in `ξ`.
- `Papers.«arxiv-2103.04790».theorem1_nondegenerate_witness`: concrete joint non-vacuity
  witness with linear and quadratic convex constraints.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 1.1 (eqs. (2)–(4), lines 68–72): `violationIndicator`,
  `mem_Z_D_iff_violation_prob_le`, `mem_Z_D_iff_indicator_integral_le`.
- Section 2 (Lemma 1 `\label{1}`, eqs. (6a)–(6d), lines 114–126):
  `lemma1_dual_reformulation`, `lemma1_dual_reformulation_le_iff`.
- Section 2 (Lemma 2 `\label{2}`, eqs. (7a)–(7b), lines 129–145): `charLtZero`,
  `lemma2_indicator_eq_max`, `lemma2_indicator_eq_iSup_fin`, `lemma2_neg_constituent_convex`.
- Section 2 (Theorem 1 `\label{8}`, eqs. (8a)–(8d), (9)–(11), lines 148–205):
  `dotProduct_le_of_lt_iff_le_of_le`, `sup_dotProduct_lt_zero_eq_le_zero`,
  `lagrange_duality_active_constraint`, `mem_Z_D_iff_mem_Z_D_exact`,
  `theorem1_exact_reformulation`.
- Section 2 (Remark 1, lines 206–207): `remark1_G_f_integrand_concave`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### Violation indicator and equivalent formulations of `Z_D` -/

section IndicatorFormulations

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Violation indicator function `1_{∃ t, f_t(x, ξ) < 0}(ξ)` taking value `1` when at least one
constraint is strictly violated and `0` otherwise. -/
def violationIndicator (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) : (Fin m → ℝ) → ℝ :=
  Set.indicator {ξ | ∃ t : Fin T, f t x ξ < 0} (fun _ ↦ (1 : ℝ))

theorem violationIndicator_def (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    violationIndicator f x = Set.indicator {ξ | ∃ t : Fin T, f t x ξ < 0} (fun _ ↦ (1 : ℝ)) := by
  unfold violationIndicator; rfl

@[simp]
theorem violationIndicator_apply (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    violationIndicator f x ξ = Set.indicator {ξ' | ∃ t : Fin T, f t x ξ' < 0} (fun _ ↦ (1 : ℝ)) ξ :=
  congrFun (violationIndicator_def f x) ξ

/-- Value of `violationIndicator` when some constraint is strictly violated. -/
theorem violationIndicator_eq_one_of_exists {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {ξ : Fin m → ℝ} (h : ∃ t : Fin T, f t x ξ < 0) :
    violationIndicator f x ξ = 1 := by
  rw [violationIndicator_apply, Set.indicator_of_mem h]

/-- Value of `violationIndicator` when every constraint is nonnegative. -/
theorem violationIndicator_eq_zero_of_forall_nonneg {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {ξ : Fin m → ℝ} (h : ∀ t : Fin T, 0 ≤ f t x ξ) :
    violationIndicator f x ξ = 0 := by
  rw [violationIndicator_apply, Set.indicator_of_notMem]
  rintro ⟨t, ht⟩
  exact not_lt_of_ge (h t) ht

/-- Global measurability of `violationIndicator f x` when each `f t x` is continuous. -/
theorem measurable_violationIndicator {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ∀ t : Fin T, Continuous (f t x)) :
    Measurable (violationIndicator f x) := by
  rw [violationIndicator_def]
  have hopen : IsOpen {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0} := by
    have heq : {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0} =
        ⋃ t : Fin T, (f t x) ⁻¹' Set.Iio 0 := by
      ext ξ; simp
    rw [heq]
    exact isOpen_iUnion fun t ↦ isOpen_Iio.preimage (hf t)
  exact measurable_const.indicator hopen.measurableSet

/-- Measurability of the violation region restricted to a closed support `Ξ` when each
`f t x` is continuous on `Ξ`. -/
theorem measurableSet_inter_violation {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ) :
    MeasurableSet (Ξ ∩ {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0}) := by
  have hmem : ∀ t : Fin T, MeasurableSet (Ξ ∩ {ξ : Fin m → ℝ | f t x ξ < 0}) := by
    intro t
    have hopen_sub : IsOpen ((Ξ.domRestrict (f t x)) ⁻¹' Set.Iio (0 : ℝ)) :=
      isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.mp (hf_cont t))
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have heq : Ξ ∩ {ξ : Fin m → ℝ | f t x ξ < 0} = Ξ ∩ U := by
      ext ξ
      constructor
      · rintro ⟨hξ, hlt⟩
        refine ⟨hξ, ?_⟩
        have hmem_sub : (⟨ξ, hξ⟩ : Ξ) ∈ (Subtype.val : Ξ → Fin m → ℝ) ⁻¹' U := by
          rw [hU_eq]; exact hlt
        exact hmem_sub
      · rintro ⟨hξ, hU⟩
        refine ⟨hξ, ?_⟩
        have hmem_sub : (⟨ξ, hξ⟩ : Ξ) ∈ (Ξ.domRestrict (f t x)) ⁻¹' Set.Iio (0 : ℝ) := by
          rw [← hU_eq]; exact hU
        exact hmem_sub
    rw [heq]
    exact hΞ_closed.measurableSet.inter hU_open.measurableSet
  have hunion : Ξ ∩ {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0} =
      ⋃ t : Fin T, (Ξ ∩ {ξ : Fin m → ℝ | f t x ξ < 0}) := by
    ext ξ; simp
  rw [hunion]
  exact MeasurableSet.iUnion hmem

private lemma measure_eq_measure_inter_of_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S A : Set Ω} (hS : P Sᶜ = 0) : P A = P (S ∩ A) := by
  apply le_antisymm
  · calc
      P A ≤ P ((S ∩ A) ∪ Sᶜ) := measure_mono fun ω hω ↦ by
        by_cases h : ω ∈ S
        · exact Or.inl ⟨h, hω⟩
        · exact Or.inr h
      _ ≤ P (S ∩ A) + P Sᶜ := measure_union_le _ _
      _ = P (S ∩ A) := by rw [hS, add_zero]
  · exact measure_mono inter_subset_right

private lemma linearEquiv_continuous (e : E ≃ₗ[ℝ] (Fin m → ℝ)) : Continuous e := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  exact e.toLinearMap.continuous_of_finiteDimensional

private lemma measureReal_satisfied_add_violated [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ)
    {P : Measure E} [IsProbabilityMeasure P] (hP_supp : P (e.symm '' Ξ)ᶜ = 0) :
    P.real {v : E | ∀ t : Fin T, 0 ≤ f t x (e v)} +
      P.real {v : E | ∃ t : Fin T, f t x (e v) < 0} = 1 := by
  set S : Set E := e.symm '' Ξ
  set V : Set E := {v : E | ∃ t : Fin T, f t x (e v) < 0}
  set Sat : Set E := {v : E | ∀ t : Fin T, 0 ≤ f t x (e v)}
  have he_cont : Continuous e := linearEquiv_continuous e
  have hSV_eq : S ∩ V = e ⁻¹' (Ξ ∩ {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0}) := by
    ext v
    simp only [S, V, mem_inter_iff, mem_image, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ξ, hξ, rfl⟩, hlt⟩
      exact ⟨by simpa using hξ, by simpa using hlt⟩
    · rintro ⟨hξ, hlt⟩
      exact ⟨⟨e v, hξ, e.symm_apply_apply v⟩, hlt⟩
  have hSV_meas : MeasurableSet (S ∩ V) := by
    rw [hSV_eq]
    exact (measurableSet_inter_violation hΞ_closed hf_cont).preimage he_cont.measurable
  have hSat_eq : S ∩ Sat = S \ (S ∩ V) := by
    ext v
    simp only [Sat, V, mem_inter_iff, mem_sdiff, mem_ofPred_eq, not_and, not_exists, not_lt]
    constructor
    · rintro ⟨hvS, hsat⟩
      exact ⟨hvS, fun _ ↦ hsat⟩
    · rintro ⟨hvS, hnsat⟩
      exact ⟨hvS, hnsat hvS⟩
  have hP_Sat : P.real Sat = P.real (S ∩ Sat) := by
    rw [measureReal_def, measureReal_def, measure_eq_measure_inter_of_compl_eq_zero hP_supp]
  have hP_V : P.real V = P.real (S ∩ V) := by
    rw [measureReal_def, measureReal_def, measure_eq_measure_inter_of_compl_eq_zero hP_supp]
  have hP_S : P.real S = 1 := by
    have hS_eq : P S = P Set.univ := by
      have := measure_eq_measure_inter_of_compl_eq_zero (A := Set.univ) hP_supp
      simpa [inter_univ] using this.symm
    simp [measureReal_def, hS_eq]
  rw [hP_Sat, hP_V, hSat_eq, measureReal_sdiff inter_subset_left hSV_meas]
  linarith

private lemma integral_violationIndicator_eq_measureReal [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ)
    {P : Measure E} (hP_supp : P (e.symm '' Ξ)ᶜ = 0) :
    ∫ v, violationIndicator f x (e v) ∂P = P.real {v : E | ∃ t : Fin T, f t x (e v) < 0} := by
  set S : Set E := e.symm '' Ξ
  set V : Set E := {v : E | ∃ t : Fin T, f t x (e v) < 0}
  have he_cont : Continuous e := linearEquiv_continuous e
  have hSV_eq : S ∩ V = e ⁻¹' (Ξ ∩ {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0}) := by
    ext v
    simp only [S, V, mem_inter_iff, mem_image, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ξ, hξ, rfl⟩, hlt⟩
      exact ⟨by simpa using hξ, by simpa using hlt⟩
    · rintro ⟨hξ, hlt⟩
      exact ⟨⟨e v, hξ, e.symm_apply_apply v⟩, hlt⟩
  have hSV_meas : MeasurableSet (S ∩ V) := by
    rw [hSV_eq]
    exact (measurableSet_inter_violation hΞ_closed hf_cont).preimage he_cont.measurable
  have hae : (fun v ↦ violationIndicator f x (e v)) =ᵐ[P]
      Set.indicator (S ∩ V) (1 : E → ℝ) := by
    have hmemS : ∀ᵐ v ∂P, v ∈ S := by
      rwa [ae_iff]
    filter_upwards [hmemS] with v hvS
    rw [violationIndicator_apply]
    by_cases hlt : ∃ t : Fin T, f t x (e v) < 0
    · have hSV : v ∈ S ∩ V := ⟨hvS, hlt⟩
      rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hSV, Pi.one_apply]
    · have hnSV : v ∉ S ∩ V := fun h ↦ hlt h.2
      rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hnSV]
  rw [integral_congr_ae hae, integral_indicator_one hSV_meas]
  rw [measureReal_def, measureReal_def, ← measure_eq_measure_inter_of_compl_eq_zero hP_supp]

/-- Complement-probability characterization of the DRCCP feasible set `Z_D`:
`x ∈ Z_D` iff every distribution `P` in the empirical 1-Wasserstein ball assigns probability at
most `ε` to the joint violation event `{∃ t, f_t(x, ξ) < 0}`. -/
theorem mem_Z_D_iff_violation_prob_le [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ) :
    x ∈ Z_D e Ξ ζ δ f ε ↔
      ∀ P ∈ wassersteinBall e Ξ ζ δ, P.real {v : E | ∃ t : Fin T, f t x (e v) < 0} ≤ ε := by
  rw [mem_Z_D_iff]
  refine forall₂_congr fun P hP ↦ ?_
  obtain ⟨hprob, hsupp, _⟩ := mem_wassersteinBall_iff.mp hP
  have hsum := measureReal_satisfied_add_violated e hΞ_closed hf_cont hsupp
  constructor <;> intro h <;> linarith

/-- Indicator-expectation characterization of the DRCCP feasible set `Z_D`:
`x ∈ Z_D` iff every distribution `P` in the empirical 1-Wasserstein ball satisfies
`E_P[violationIndicator f x (e v)] ≤ ε`. -/
theorem mem_Z_D_iff_indicator_integral_le [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ) :
    x ∈ Z_D e Ξ ζ δ f ε ↔
      ∀ P ∈ wassersteinBall e Ξ ζ δ, ∫ v, violationIndicator f x (e v) ∂P ≤ ε := by
  rw [mem_Z_D_iff_violation_prob_le e hΞ_closed hf_cont]
  refine forall₂_congr fun P hP ↦ ?_
  obtain ⟨hprob, hsupp, _⟩ := mem_wassersteinBall_iff.mp hP
  rw [integral_violationIndicator_eq_measureReal e hΞ_closed hf_cont hsupp]

end IndicatorFormulations

/-! ### Esfahani–Kuhn Wasserstein strong duality -/

section Lemma1

variable {m N K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Optimal-value dual reformulation for a finite pointwise maximum of proper concave extended-real
constituent functions over the empirical 1-Wasserstein ball of radius `δ ≥ 0`. -/
theorem lemma1_dual_reformulation [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_conv : ∀ k, Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)})
    (hlk_lsc : ∀ k, LowerSemicontinuous (fun ξ ↦ -lk k ξ))
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hlk_ne_bot : ∀ k, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ) :
    sSup ((fun P ↦ ∫ v, l (e v) ∂P) '' wassersteinBall e Ξ ζ δ) =
      Optimization.concaveWassersteinDualVal e Ξ ζ δ lk := by
  rw [wassersteinBall_def]
  exact Optimization.esfahani_kuhn_concave_duality_eq e hΞ_closed hΞ_conv hζ hδ hl_meas
    hgrowth hlk_conv hlk_lsc hlk_top hlk_ne_bot hl_eq

/-- Feasibility form of the Esfahani–Kuhn dual reformulation for positive Wasserstein radius
`δ > 0`, expressed directly in terms of `wassersteinBall` and `dualNorm`. -/
theorem lemma1_dual_reformulation_le_iff [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} (hΞ : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_conv : ∀ k, Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)})
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hlk_ne_bot : ∀ k, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ)
    (ε : ℝ) :
    (∀ P ∈ wassersteinBall e Ξ ζ δ, ∫ v, l (e v) ∂P ≤ ε) ↔
      ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
        0 ≤ lam ∧
        lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ≤ ε ∧
        (∀ i k, dualNorm e (z i k) ≤ lam) ∧
        (∀ i k, ∀ ξ ∈ Ξ,
          ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal)) := by
  rw [wassersteinBall_def]
  simp_rw [dualNorm_def]
  exact Optimization.esfahani_kuhn_concave_duality_le_iff e hΞ hζ hδ hl_meas hgrowth
    hlk_conv hlk_top hlk_ne_bot hl_eq ε

end Lemma1

/-! ### Concave pointwise-maximum representation of the violation indicator -/

section Lemma2

variable {n m T : ℕ}

/-- Extended-real characteristic function `χ_{f_t(x, ξ) < 0}(ξ)` taking value `0` when
`f_t(x, ξ) < 0` and `⊤` otherwise. -/
def charLtZero (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) : EReal :=
  if f t x ξ < 0 then 0 else ⊤

theorem charLtZero_def (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    charLtZero f t x ξ = if f t x ξ < 0 then 0 else ⊤ := by
  unfold charLtZero; rfl

@[simp]
theorem charLtZero_of_lt {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {x : Fin n → ℝ} {ξ : Fin m → ℝ} (h : f t x ξ < 0) :
    charLtZero f t x ξ = 0 := by
  simp [charLtZero_def, h]

@[simp]
theorem charLtZero_of_nonneg {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {x : Fin n → ℝ} {ξ : Fin m → ℝ} (h : 0 ≤ f t x ξ) :
    charLtZero f t x ξ = ⊤ := by
  simp [charLtZero_def, not_lt_of_ge h]

/-- Pointwise maximum representation of the violation indicator via `charLtZero`:
`(violationIndicator f x ξ : EReal) = max (⨆ t, 1 - charLtZero f t x ξ) 0`. -/
theorem lemma2_indicator_eq_max (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    (violationIndicator f x ξ : EReal) =
      max (⨆ t : Fin T, (1 : EReal) - charLtZero f t x ξ) 0 := by
  by_cases h : ∃ t : Fin T, f t x ξ < 0
  · rw [violationIndicator_eq_one_of_exists h, EReal.coe_one]
    have hsup : (⨆ t : Fin T, (1 : EReal) - charLtZero f t x ξ) = 1 := by
      apply le_antisymm
      · refine iSup_le fun t ↦ ?_
        by_cases ht : f t x ξ < 0
        · simp [ht]
        · rw [charLtZero_of_nonneg (le_of_not_gt ht)]
          exact bot_le
      · obtain ⟨t, ht⟩ := h
        have h1 : (1 : EReal) - charLtZero f t x ξ = 1 := by simp [ht]
        calc
          (1 : EReal) = (1 : EReal) - charLtZero f t x ξ := h1.symm
          _ ≤ ⨆ t' : Fin T, (1 : EReal) - charLtZero f t' x ξ :=
            le_iSup (fun t' : Fin T ↦ (1 : EReal) - charLtZero f t' x ξ) t
    rw [hsup, max_eq_left (by exact_mod_cast (zero_le_one : (0 : ℝ) ≤ 1))]
  · push Not at h
    rw [violationIndicator_eq_zero_of_forall_nonneg h, EReal.coe_zero]
    have hsup : (⨆ t : Fin T, (1 : EReal) - charLtZero f t x ξ) ≤ 0 := by
      refine iSup_le fun t ↦ ?_
      rw [charLtZero_of_nonneg (h t)]
      exact bot_le
    rw [max_eq_right hsup]

/-- Indexed `Fin (T + 1)` supremum form of the indicator representation, matching a finite family
of concave extended-real constituent functions. -/
theorem lemma2_indicator_eq_iSup_fin (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    (violationIndicator f x ξ : EReal) =
      ⨆ k : Fin (T + 1),
        Fin.lastCases (fun _ ↦ (0 : EReal))
          (fun t ξ' ↦ (1 : EReal) - charLtZero f t x ξ') k ξ := by
  let g : Fin (T + 1) → (Fin m → ℝ) → EReal :=
    Fin.lastCases (fun _ ↦ (0 : EReal))
      (fun t ξ' ↦ (1 : EReal) - charLtZero f t x ξ')
  change (violationIndicator f x ξ : EReal) = ⨆ k : Fin (T + 1), g k ξ
  rw [lemma2_indicator_eq_max]
  apply le_antisymm
  · refine max_le (iSup_le fun t ↦ ?_) ?_
    · have ht := le_iSup (fun k : Fin (T + 1) ↦ g k ξ) t.castSucc
      simpa [g] using ht
    · have hlast := le_iSup (fun k : Fin (T + 1) ↦ g k ξ) (Fin.last T)
      simpa [g] using hlast
  · refine iSup_le fun k ↦ Fin.lastCases ?_ ?_ k
    · simp [g]
    · intro t
      simp only [g, Fin.lastCases_castSucc]
      exact le_max_of_le_left
        (le_iSup (fun t' : Fin T ↦ (1 : EReal) - charLtZero f t' x ξ) t)

/-- Convexity of the negative constituent epigraph on a convex support `Ξ` when `f t x` is
convex on `Ξ`. -/
theorem lemma2_neg_constituent_convex {Ξ : Set (Fin m → ℝ)} [DecidablePred (· ∈ Ξ)]
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {t : Fin T} {x : Fin n → ℝ}
    (hΞ : Convex ℝ Ξ) (hf : ConvexOn ℝ Ξ (f t x)) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ |
      -(if p.1 ∈ Ξ ∧ f t x p.1 < 0 then (1 : EReal) else ⊥) ≤ (p.2 : EReal)} := by
  rintro ⟨ξ₁, r₁⟩ h₁ ⟨ξ₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  have hmem₁ : ξ₁ ∈ Ξ ∧ f t x ξ₁ < 0 := by
    by_contra hc
    simp only [hc, ↓reduceIte, EReal.neg_bot] at h₁
    exact not_lt_of_ge h₁ (EReal.coe_lt_top r₁)
  have hmem₂ : ξ₂ ∈ Ξ ∧ f t x ξ₂ < 0 := by
    by_contra hc
    simp only [hc, ↓reduceIte, EReal.neg_bot] at h₂
    exact not_lt_of_ge h₂ (EReal.coe_lt_top r₂)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem₁ h] at h₁
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem₂ h] at h₂
  have hr₁ : (-1 : ℝ) ≤ r₁ := by
    rw [← EReal.coe_one, ← EReal.coe_neg] at h₁
    exact EReal.coe_le_coe_iff.mp h₁
  have hr₂ : (-1 : ℝ) ≤ r₂ := by
    rw [← EReal.coe_one, ← EReal.coe_neg] at h₂
    exact EReal.coe_le_coe_iff.mp h₂
  have hξ_mem : a • ξ₁ + b • ξ₂ ∈ Ξ := hΞ hmem₁.1 hmem₂.1 ha hb hab
  have hf_lt : f t x (a • ξ₁ + b • ξ₂) < 0 := by
    have hconv := hf.2 hmem₁.1 hmem₂.1 ha hb hab
    have hcomb : a * f t x ξ₁ + b * f t x ξ₂ < 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hmem₂.2]
      · have h1_lt : a * f t x ξ₁ < 0 := mul_neg_of_pos_of_neg ha_pos hmem₁.2
        have h2_le : b * f t x ξ₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hmem₂.2.le
        linarith
    simpa [smul_eq_mul] using hconv.trans_lt hcomb
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hξ_mem, hf_lt,
    and_self, ↓reduceIte]
  have hr : (-1 : ℝ) ≤ a • r₁ + b • r₂ := by
    simp only [smul_eq_mul]
    nlinarith
  rw [← EReal.coe_one, ← EReal.coe_neg]
  exact EReal.coe_le_coe_iff.mpr hr

/-- Global epigraph convexity of `-((1 : EReal) - charLtZero f t x ·)` when `f t x` is convex
on `Set.univ`. -/
theorem lemma2_neg_char_epigraph_convex {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {t : Fin T} {x : Fin n → ℝ} (hf : ConvexOn ℝ Set.univ (f t x)) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ |
      -((1 : EReal) - charLtZero f t x p.1) ≤ (p.2 : EReal)} := by
  have heq : {p : (Fin m → ℝ) × ℝ | -((1 : EReal) - charLtZero f t x p.1) ≤ (p.2 : EReal)} =
      {p : (Fin m → ℝ) × ℝ |
        -(if p.1 ∈ (Set.univ : Set (Fin m → ℝ)) ∧ f t x p.1 < 0 then (1 : EReal) else ⊥) ≤
          (p.2 : EReal)} := by
    ext ⟨ξ, r⟩
    by_cases h : f t x ξ < 0
    · simp [h]
    · simp [charLtZero_of_nonneg (le_of_not_gt h), h]
  rw [heq]
  exact lemma2_neg_constituent_convex convex_univ hf

end Lemma2

/-! ### Exact reformulation of `Z_D` -/

section Theorem1

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Replacing strict inequality `f_t(x, ξ) < 0` with nonstrict `f_t(x, ξ) ≤ 0` leaves linear
upper bounds unchanged when `Ξ` is convex, `f_t(x, ·)` is convex on `Ξ`, and `t ∈ activeIdx Ξ f x`
(Slater point exists). -/
theorem dotProduct_le_of_lt_iff_le_of_le {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {t : Fin T} {x : Fin n → ℝ}
    (z : Fin m → ℝ) (M : ℝ)
    (hΞ : Convex ℝ Ξ) (hf : ConvexOn ℝ Ξ (f t x)) (ht : t ∈ activeIdx Ξ f x) :
    (∀ ξ ∈ Ξ, f t x ξ < 0 → z ⬝ᵥ ξ ≤ M) ↔ (∀ ξ ∈ Ξ, f t x ξ ≤ 0 → z ⬝ᵥ ξ ≤ M) := by
  constructor
  · intro hlt ξ hξ hfξ
    obtain ⟨ξ₀, hξ₀, hfξ₀⟩ := mem_activeIdx_iff.mp ht
    by_contra hgt
    push Not at hgt
    set d : ℝ := z ⬝ᵥ ξ - M
    have hd : 0 < d := sub_pos.mpr hgt
    have hstep : ∀ θ : ℝ, 0 < θ → θ < 1 →
        (1 - θ) * (z ⬝ᵥ ξ) + θ * (z ⬝ᵥ ξ₀) ≤ M := by
      intro θ hθ0 hθ1
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
      have hcomb_mem : (1 - θ) • ξ + θ • ξ₀ ∈ Ξ := hΞ hξ hξ₀ h1θ hθ0.le (by ring)
      have hf_comb : f t x ((1 - θ) • ξ + θ • ξ₀) < 0 := by
        have hconv := hf.2 hξ hξ₀ h1θ hθ0.le (by ring)
        have h1 : (1 - θ) * f t x ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1θ hfξ
        have h2 : θ * f t x ξ₀ < 0 := mul_neg_of_pos_of_neg hθ0 hfξ₀
        simp only [smul_eq_mul] at hconv
        linarith
      have hbound := hlt _ hcomb_mem hf_comb
      simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using hbound
    set diff : ℝ := z ⬝ᵥ ξ - z ⬝ᵥ ξ₀
    by_cases hdiff : diff ≤ 0
    · have hhalf := hstep (1 / 2) (by norm_num) (by norm_num)
      linarith
    · push Not at hdiff
      set θ : ℝ := min (1 / 2) (d / (2 * diff))
      have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hd (by linarith))
      have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hθ_le : θ ≤ d / (2 * diff) := min_le_right _ _
      have hθ_mul : θ * diff ≤ d / 2 := by
        have h1 : θ * (2 * diff) ≤ d := (le_div_iff₀ (by linarith)).mp hθ_le
        linarith
      have hb := hstep θ hθ0 hθ1
      linarith
  · intro hle ξ hξ hfξ
    exact hle ξ hξ hfξ.le

/-- Extended-real supremum equality replacing strict `f_t(x, ξ) < 0` with nonstrict
`f_t(x, ξ) ≤ 0` for active constraints `t ∈ activeIdx Ξ f x`. -/
theorem sup_dotProduct_lt_zero_eq_le_zero {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {t : Fin T} {x : Fin n → ℝ}
    (z : Fin m → ℝ)
    (hΞ : Convex ℝ Ξ) (hf : ConvexOn ℝ Ξ (f t x)) (ht : t ∈ activeIdx Ξ f x) :
    (⨆ ξ ∈ {ξ ∈ Ξ | f t x ξ < 0}, ((z ⬝ᵥ ξ : ℝ) : EReal)) =
      ⨆ ξ ∈ {ξ ∈ Ξ | f t x ξ ≤ 0}, ((z ⬝ᵥ ξ : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun ξ ⟨hξ, hfξ⟩ ↦ ?_
    exact le_iSup₂ (f := fun ξ (_ : ξ ∈ {ξ ∈ Ξ | f t x ξ ≤ 0}) ↦ ((z ⬝ᵥ ξ : ℝ) : EReal))
      ξ ⟨hξ, hfξ.le⟩
  · set S : EReal := ⨆ ξ ∈ {ξ ∈ Ξ | f t x ξ < 0}, ((z ⬝ᵥ ξ : ℝ) : EReal)
    refine iSup₂_le fun ξ ⟨hξ, hfξ⟩ ↦ ?_
    induction hS : S using EReal.rec with
    | bot =>
      obtain ⟨ξ₀, hξ₀, hfξ₀⟩ := mem_activeIdx_iff.mp ht
      have hle : ((z ⬝ᵥ ξ₀ : ℝ) : EReal) ≤ S :=
        le_iSup₂ (f := fun ξ (_ : ξ ∈ {ξ ∈ Ξ | f t x ξ < 0}) ↦ ((z ⬝ᵥ ξ : ℝ) : EReal))
          ξ₀ ⟨hξ₀, hfξ₀⟩
      rw [hS] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    | coe M =>
      have hlt : ∀ ξ' ∈ Ξ, f t x ξ' < 0 → z ⬝ᵥ ξ' ≤ M := by
        intro ξ' hξ' hfξ'
        have hle : ((z ⬝ᵥ ξ' : ℝ) : EReal) ≤ S :=
          le_iSup₂ (f := fun ξ (_ : ξ ∈ {ξ ∈ Ξ | f t x ξ < 0}) ↦ ((z ⬝ᵥ ξ : ℝ) : EReal))
            ξ' ⟨hξ', hfξ'⟩
        rw [hS] at hle
        exact_mod_cast hle
      have hle := (dotProduct_le_of_lt_iff_le_of_le z M hΞ hf ht).mp hlt ξ hξ hfξ
      exact_mod_cast hle
    | top => exact le_top

private lemma concaveOn_dotProduct {Ξ : Set (Fin m → ℝ)} (hΞ : Convex ℝ Ξ) (z : Fin m → ℝ) :
    ConcaveOn ℝ Ξ (fun ξ ↦ z ⬝ᵥ ξ) := by
  refine ⟨hΞ, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ ?_⟩
  simp [dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Lagrangian strong duality for an active constraint `t ∈ activeIdx Ξ f x`:
the strict-violation inner inequality is equivalent to the existence of a nonnegative multiplier
`η ≥ 0` satisfying the `G_f` conjugate bound. -/
theorem lagrange_duality_active_constraint {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {t : Fin T} {x : Fin n → ℝ}
    (z ζ₀ : Fin m → ℝ) (s₀ : ℝ)
    (hΞ : Convex ℝ Ξ) (hf : ConvexOn ℝ Ξ (f t x)) (ht : t ∈ activeIdx Ξ f x) :
    (∀ ξ ∈ Ξ, f t x ξ < 0 → z ⬝ᵥ ξ + 1 - z ⬝ᵥ ζ₀ ≤ s₀) ↔
      ∃ η : ℝ, 0 ≤ η ∧ G_f Ξ f t z η x + ((1 - z ⬝ᵥ ζ₀ - s₀ : ℝ) : EReal) ≤ 0 := by
  constructor
  · intro hlt
    have hle_lt : ∀ ξ ∈ Ξ, f t x ξ < 0 → z ⬝ᵥ ξ ≤ s₀ + z ⬝ᵥ ζ₀ - 1 := fun ξ hξ hfξ ↦ by
      linarith [hlt ξ hξ hfξ]
    have hle : ∀ ξ ∈ Ξ, f t x ξ ≤ 0 → z ⬝ᵥ ξ ≤ s₀ + z ⬝ᵥ ζ₀ - 1 :=
      (dotProduct_le_of_lt_iff_le_of_le z _ hΞ hf ht).mp hle_lt
    obtain ⟨η, hη, hbound⟩ := Optimization.exists_lagrangeMultiplier_single_sup
      hΞ (concaveOn_dotProduct hΞ z) hf (mem_activeIdx_iff.mp ht) hle
    refine ⟨η, hη, G_f_add_coe_le_zero_iff.mpr fun ξ hξ ↦ ?_⟩
    linarith [hbound ξ hξ]
  · rintro ⟨η, hη, hG⟩ ξ hξ hfξ
    have hbound := G_f_add_coe_le_zero_iff.mp hG ξ hξ
    have hηf : η * f t x ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη hfξ.le
    linarith

/-- Pointwise exact reformulation: for any fixed decision `x`, under convexity and continuity of
`f_t(x, ·)` on the closed convex support `Ξ`, empirical centers `ζ i ∈ Ξ`, and positive radius
`0 < δ`, `x ∈ Z_D` if and only if `x ∈ Z_D_exact`. -/
theorem mem_Z_D_iff_mem_Z_D_exact [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ} {x : Fin n → ℝ}
    (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    (hζ : ∀ i : Fin N, ζ i ∈ Ξ) (hδ : 0 < δ)
    (hf_conv : ∀ t : Fin T, ConvexOn ℝ Ξ (f t x))
    (hf_cont : ∀ t : Fin T, ContinuousOn (f t x) Ξ) :
    x ∈ Z_D e Ξ ζ δ f ε ↔ x ∈ Z_D_exact e Ξ ζ δ f ε := by
  classical
  let A : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t ∈ activeIdx Ξ f x)
  let eA : Fin A.card ≃ {t : Fin T // t ∈ A} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let lΞ : (Fin m → ℝ) → ℝ :=
    Set.indicator (Ξ ∩ {ξ : Fin m → ℝ | ∃ t : Fin T, f t x ξ < 0}) (fun _ ↦ (1 : ℝ))
  let lk : Fin (A.card + 1) → (Fin m → ℝ) → EReal :=
    Fin.lastCases (fun _ ↦ (0 : EReal))
      (fun j ξ ↦ if ξ ∈ Ξ ∧ f (eA j).1 x ξ < 0 then (1 : EReal) else ⊥)
  have hlΞ_meas : Measurable lΞ :=
    measurable_const.indicator (measurableSet_inter_violation hΞ_closed hf_cont)
  have hlΞ_growth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |lΞ ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖ := by
    refine ⟨1, 0, fun ξ _ ↦ ?_⟩
    by_cases h : ξ ∈ Ξ ∩ {ξ' : Fin m → ℝ | ∃ t : Fin T, f t x ξ' < 0}
    · simp [lΞ, Set.indicator_of_mem h]
    · simp [lΞ, Set.indicator_of_notMem h]
  have hlk_conv : ∀ k : Fin (A.card + 1),
      Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)} := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · rintro ⟨ξ₁, r₁⟩ h₁ ⟨ξ₂, r₂⟩ h₂ a b ha hb hab
      simp only [lk, Fin.lastCases_last, mem_ofPred_eq, neg_zero] at h₁ h₂ ⊢
      have hr₁ : (0 : ℝ) ≤ r₁ := by exact_mod_cast h₁
      have hr₂ : (0 : ℝ) ≤ r₂ := by exact_mod_cast h₂
      have hr : (0 : ℝ) ≤ a • r₁ + b • r₂ := by
        simp only [smul_eq_mul]; nlinarith
      exact_mod_cast hr
    · intro j
      simpa only [lk, Fin.lastCases_castSucc] using
        lemma2_neg_constituent_convex hΞ_conv (hf_conv (eA j).1)
  have hlk_top : ∀ k : Fin (A.card + 1), ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤ := by
    intro k ξ _
    refine Fin.lastCases ?_ ?_ k
    · simp [lk]
    · intro j
      simp only [lk, Fin.lastCases_castSucc]
      split_ifs
      · rw [← EReal.coe_one]; exact EReal.coe_ne_top 1
      · simp
  have hlk_ne_bot : ∀ k : Fin (A.card + 1), ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥ := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · refine ⟨ζ 0, hζ 0, ?_⟩
      simp [lk]
    · intro j
      have ht : (eA j).1 ∈ activeIdx Ξ f x := (Finset.mem_filter.mp (eA j).2).2
      obtain ⟨ξ₀, hξ₀, hfξ₀⟩ := mem_activeIdx_iff.mp ht
      refine ⟨ξ₀, hξ₀, ?_⟩
      simp only [lk, Fin.lastCases_castSucc, hξ₀, hfξ₀, and_self, ↓reduceIte]
      rw [← EReal.coe_one]; exact EReal.coe_ne_bot 1
  have hl_eq : ∀ ξ ∈ Ξ, (lΞ ξ : EReal) = ⨆ k : Fin (A.card + 1), lk k ξ := by
    intro ξ hξ
    by_cases hviol : ∃ t : Fin T, f t x ξ < 0
    · have hmem : ξ ∈ Ξ ∩ {ξ' : Fin m → ℝ | ∃ t : Fin T, f t x ξ' < 0} := ⟨hξ, hviol⟩
      have hl1 : lΞ ξ = 1 := Set.indicator_of_mem hmem _
      rw [hl1, EReal.coe_one]
      apply le_antisymm
      · obtain ⟨t, ht_lt⟩ := hviol
        have htA : t ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, mem_activeIdx_iff.mpr ⟨ξ, hξ, ht_lt⟩⟩
        let j : Fin A.card := eA.symm ⟨t, htA⟩
        have hval : lk j.castSucc ξ = 1 := by
          simp [lk, j, hξ, ht_lt]
        rw [← hval]
        exact le_iSup (fun k ↦ lk k ξ) j.castSucc
      · refine iSup_le fun k ↦ Fin.lastCases ?_ ?_ k
        · simp only [lk, Fin.lastCases_last]
          exact_mod_cast (zero_le_one : (0 : ℝ) ≤ 1)
        · intro j
          simp only [lk, Fin.lastCases_castSucc]
          split_ifs
          · exact le_rfl
          · exact bot_le
    · have hnmem : ξ ∉ Ξ ∩ {ξ' : Fin m → ℝ | ∃ t : Fin T, f t x ξ' < 0} := fun h ↦ hviol h.2
      have hl0 : lΞ ξ = 0 := Set.indicator_of_notMem hnmem _
      rw [hl0, EReal.coe_zero]
      apply le_antisymm
      · have hval : lk (Fin.last A.card) ξ = 0 := by simp [lk]
        rw [← hval]
        exact le_iSup (fun k ↦ lk k ξ) (Fin.last A.card)
      · refine iSup_le fun k ↦ Fin.lastCases ?_ ?_ k
        · simp [lk]
        · intro j
          simp only [lk, Fin.lastCases_castSucc]
          have hnot : ¬(ξ ∈ Ξ ∧ f (eA j).1 x ξ < 0) := fun h ↦ hviol ⟨(eA j).1, h.2⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          exact bot_le
  have hZ_eq_lΞ : x ∈ Z_D e Ξ ζ δ f ε ↔
      ∀ P ∈ wassersteinBall e Ξ ζ δ, ∫ v, lΞ (e v) ∂P ≤ ε := by
    rw [mem_Z_D_iff_indicator_integral_le e hΞ_closed hf_cont]
    refine forall₂_congr fun P hP ↦ ?_
    obtain ⟨_, hsupp, _⟩ := mem_wassersteinBall_iff.mp hP
    have hae : (fun v ↦ violationIndicator f x (e v)) =ᵐ[P] (fun v ↦ lΞ (e v)) := by
      have hmemS : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ := by rwa [ae_iff]
      filter_upwards [hmemS] with v hvS
      obtain ⟨ξ, hξ, rfl⟩ := hvS
      simp only [LinearEquiv.apply_symm_apply, violationIndicator_apply, lΞ]
      by_cases hlt : ∃ t : Fin T, f t x ξ < 0
      · have hmem : ξ ∈ Ξ ∩ {ξ' : Fin m → ℝ | ∃ t : Fin T, f t x ξ' < 0} := ⟨hξ, hlt⟩
        rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hmem]
      · have hnmem : ξ ∉ Ξ ∩ {ξ' : Fin m → ℝ | ∃ t : Fin T, f t x ξ' < 0} := fun h ↦ hlt h.2
        rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hnmem]
    rw [integral_congr_ae hae]
  rw [hZ_eq_lΞ, lemma1_dual_reformulation_le_iff e hΞ_conv hζ hδ hlΞ_meas hlΞ_growth
    hlk_conv hlk_top hlk_ne_bot hl_eq ε, mem_Z_D_exact_iff]
  constructor
  · rintro ⟨lam, s, z, hlam, hobj, hnorm, hdual⟩
    have hs_nn : ∀ i : Fin N, 0 ≤ s i := by
      intro i
      have h0 := hdual i (Fin.last A.card) (ζ i) (hζ i)
      simp only [lk, Fin.lastCases_last, add_zero, ← EReal.coe_sub, sub_self,
        EReal.coe_zero] at h0
      exact_mod_cast h0
    let z' : Fin N → Fin T → Fin m → ℝ := fun i t ↦
      if ht : t ∈ A then z i (eA.symm ⟨t, ht⟩).castSucc else 0
    have hactive_lt : ∀ i : Fin N, ∀ t ∈ activeIdx Ξ f x,
        ∀ ξ ∈ Ξ, f t x ξ < 0 → z' i t ⬝ᵥ ξ + 1 - z' i t ⬝ᵥ ζ i ≤ s i := by
      intro i t ht ξ hξ hfξ
      have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      let j : Fin A.card := eA.symm ⟨t, htA⟩
      have hz'_eq : z' i t = z i j.castSucc := by simp only [z', htA, ↓reduceDIte, j]
      have h1 := hdual i j.castSucc ξ hξ
      have hjeq : (eA j).1 = t := by
        have := eA.apply_symm_apply ⟨t, htA⟩
        exact congrArg Subtype.val this
      simp only [lk, Fin.lastCases_castSucc, hjeq, hξ, hfξ, and_self, ↓reduceIte] at h1
      rw [hz'_eq]
      have h1' : (((z i j.castSucc ⬝ᵥ ξ + 1 - z i j.castSucc ⬝ᵥ ζ i : ℝ) : EReal)) ≤
          (s i : EReal) := by
        simpa only [EReal.coe_sub, EReal.coe_add, EReal.coe_one] using h1
      exact_mod_cast h1'
    have hex_η : ∀ (i : Fin N) (t : Fin T), ∃ η : ℝ,
        t ∈ activeIdx Ξ f x →
          0 ≤ η ∧ G_f Ξ f t (z' i t) η x + ((1 - z' i t ⬝ᵥ ζ i - s i : ℝ) : EReal) ≤ 0 := by
      intro i t
      by_cases ht : t ∈ activeIdx Ξ f x
      · obtain ⟨η, hη, hG⟩ :=
          (lagrange_duality_active_constraint (z' i t) (ζ i) (s i) hΞ_conv (hf_conv t) ht).mp
            (hactive_lt i t ht)
        exact ⟨η, fun _ ↦ ⟨hη, hG⟩⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose η hη using hex_η
    refine ⟨lam, s, z', η, isZDExactFeasible_iff.mpr ⟨hobj, ?_, ?_, hlam, ?_, hs_nn⟩⟩
    · intro i t ht
      exact (hη i t ht).2
    · intro i t ht
      have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      have hz'_eq : z' i t = z i (eA.symm ⟨t, htA⟩).castSucc := by
        simp only [z', htA, ↓reduceDIte]
      rw [hz'_eq]
      linarith [hnorm i (eA.symm ⟨t, htA⟩).castSucc]
    · intro i t ht
      exact (hη i t ht).1
  · rintro ⟨lam, s, z, η, hfeas⟩
    obtain ⟨hobj, hG, hnorm, hlam, hη, hs⟩ := isZDExactFeasible_iff.mp hfeas
    let z' : Fin N → Fin (A.card + 1) → Fin m → ℝ := fun i k ↦
      Fin.lastCases (0 : Fin m → ℝ) (fun j ↦ z i (eA j).1) k
    refine ⟨lam, s, z', hlam, hobj, ?_, ?_⟩
    · intro i k
      refine Fin.lastCases ?_ ?_ k
      · simp [z', hlam]
      · intro j
        have ht : (eA j).1 ∈ activeIdx Ξ f x := (Finset.mem_filter.mp (eA j).2).2
        simp only [z', Fin.lastCases_castSucc]
        linarith [hnorm i (eA j).1 ht]
    · intro i k ξ hξ
      refine Fin.lastCases ?_ ?_ k
      · simp only [z', lk, Fin.lastCases_last, zero_dotProduct, EReal.coe_zero, add_zero, sub_zero]
        exact_mod_cast hs i
      · intro j
        simp only [z', lk, Fin.lastCases_castSucc]
        by_cases hlt : f (eA j).1 x ξ < 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hξ, hlt⟩ h]
          have ht : (eA j).1 ∈ activeIdx Ξ f x := (Finset.mem_filter.mp (eA j).2).2
          have hbound :=
            (lagrange_duality_active_constraint (z i (eA j).1) (ζ i) (s i)
              hΞ_conv (hf_conv (eA j).1) ht).mpr
              ⟨η i (eA j).1, hη i (eA j).1 ht, hG i (eA j).1 ht⟩ ξ hξ hlt
          have hcoe : (((z i (eA j).1 ⬝ᵥ ξ + 1 - z i (eA j).1 ⬝ᵥ ζ i : ℝ) : EReal)) ≤
              (s i : EReal) := by
            exact_mod_cast hbound
          simpa only [EReal.coe_sub, EReal.coe_add, EReal.coe_one] using hcoe
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlt]
          simp [EReal.add_bot, sub_eq_add_neg, ← EReal.coe_neg]

/-- **Exact Reformulation**: under convexity and continuity of each `f_t(x, ·)` on the closed
convex support `Ξ`, empirical centers `ζ i ∈ Ξ` (`N ≥ 1`), and positive Wasserstein radius
`0 < δ`, the DRCCP feasible set `Z_D` equals the deterministic reformulation `Z_D_exact`. -/
theorem theorem1_exact_reformulation [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {ε : ℝ}
    (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    (hζ : ∀ i : Fin N, ζ i ∈ Ξ) (hδ : 0 < δ)
    (hf_conv : ∀ t : Fin T, ∀ x : Fin n → ℝ, ConvexOn ℝ Ξ (f t x))
    (hf_cont : ∀ t : Fin T, ∀ x : Fin n → ℝ, ContinuousOn (f t x) Ξ) :
    Z_D e Ξ ζ δ f ε = Z_D_exact e Ξ ζ δ f ε := by
  ext x
  exact mem_Z_D_iff_mem_Z_D_exact e hΞ_closed hΞ_conv hζ hδ
    (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x)

/-- Concavity of the inner objective `ξ ↦ z ⬝ᵥ ξ - η * f_t(x, ξ)` of `G_f` on a convex set `Ξ`
whenever `0 ≤ η` and `f_t(x, ·)` is convex on `Ξ`. -/
theorem remark1_G_f_integrand_concave {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {t : Fin T} {x : Fin n → ℝ}
    (z : Fin m → ℝ) {η : ℝ}
    (hΞ : Convex ℝ Ξ) (hf : ConvexOn ℝ Ξ (f t x)) (hη : 0 ≤ η) :
    ConcaveOn ℝ Ξ (fun ξ ↦ z ⬝ᵥ ξ - η * f t x ξ) := by
  refine ⟨hΞ, fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hconv := hf.2 h₁ h₂ ha hb hab
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hconv ⊢
  nlinarith

end Theorem1

/-! ### Concrete joint non-vacuity witness -/

section Witness

/-- Non-degenerate joint witness for `theorem1_exact_reformulation` with `m = 1, n = 1, T = 2,
N = 2, δ = 1 / 4, ε = 1 / 2`, support `Ξ = [0, 2]`, one quadratic and one affine convex constraint,
and a nontrivial proper nonempty active index set `activeIdx Ξ f x = {0}`. -/
theorem theorem1_nondegenerate_witness :
    let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    let Ξ : Set (Fin 1 → ℝ) := {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 2}
    let ζ : Fin 2 → Fin 1 → ℝ := ![![0], ![1 / 2]]
    let f : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      ![fun x ξ ↦ (ξ 0 - 2) ^ 2 + x 0 - 1, fun x ξ ↦ ξ 0 + x 0 + 1]
    let x : Fin 1 → ℝ := ![0]
    activeIdx Ξ f x = {0} ∧
      x ∈ Z_D_exact e Ξ ζ (1 / 4) f (1 / 2) ∧
      x ∈ Z_D e Ξ ζ (1 / 4) f (1 / 2) ∧
      Z_D e Ξ ζ (1 / 4) f (1 / 2) = Z_D_exact e Ξ ζ (1 / 4) f (1 / 2) := by
  intro e Ξ ζ f x
  have hΞ_closed : IsClosed Ξ :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have hΞ_conv : Convex ℝ Ξ := fun ξ₁ ⟨h10, h12⟩ ξ₂ ⟨h20, h22⟩ a b ha hb hab ↦ by
    simp only [Ξ, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hζ : ∀ i : Fin 2, ζ i ∈ Ξ := fun i ↦ by
    rcases hfin2 i with rfl | rfl
    · simp [Ξ, ζ]
    · simp [Ξ, ζ]; norm_num
  have hf_conv : ∀ t : Fin 2, ∀ y : Fin 1 → ℝ, ConvexOn ℝ Ξ (f t y) := by
    intro t y
    rcases hfin2 t with rfl | rfl
    · refine ⟨hΞ_conv, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
      simp only [f, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsq : (a * ξ₁ 0 + b * ξ₂ 0 - 2) ^ 2 ≤ a * (ξ₁ 0 - 2) ^ 2 + b * (ξ₂ 0 - 2) ^ 2 := by
        have hdiff : a * (ξ₁ 0 - 2) ^ 2 + b * (ξ₂ 0 - 2) ^ 2 - (a * ξ₁ 0 + b * ξ₂ 0 - 2) ^ 2 =
            a * b * (ξ₁ 0 - ξ₂ 0) ^ 2 := by
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (ξ₁ 0 - ξ₂ 0))]
      have hconst : a * (y 0 - 1) + b * (y 0 - 1) = y 0 - 1 := by
        rw [← add_mul, hab, one_mul]
      linarith
    · refine ⟨hΞ_conv, fun ξ₁ _ ξ₂ _ a b _ _ hab ↦ ?_⟩
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hconst : a * (y 0 + 1) + b * (y 0 + 1) = y 0 + 1 := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hf_cont : ∀ t : Fin 2, ∀ y : Fin 1 → ℝ, ContinuousOn (f t y) Ξ := by
    intro t y
    rcases hfin2 t with rfl | rfl
    · exact (((continuous_apply 0).sub continuous_const).pow 2
        |>.add continuous_const |>.sub continuous_const).continuousOn
    · exact (((continuous_apply 0).add continuous_const).add continuous_const).continuousOn
  have hactive : activeIdx Ξ f x = {0} := by
    ext t
    simp only [mem_activeIdx_iff, mem_singleton_iff]
    rcases hfin2 t with rfl | rfl
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨![2], ?_, ?_⟩⟩
      · simp [Ξ]
      · simp [f, x]
    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, iff_false, not_exists, not_and, not_lt]
      intro ξ ⟨hξ0, _⟩
      simp only [f, x, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  have hdual_neg1 : dualNorm e ![-1] = 1 := by
    rw [dualNorm_def]
    have hnorm : ‖Optimization.coordDotFunctional e ![-1]‖ = 1 := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [Optimization.coordDotFunctional_apply, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hev : e v = fun _ ↦ v := rfl
        rw [hev]
        simp [dotProduct]
      · have h1 := (Optimization.coordDotFunctional e ![-1]).le_opNorm (1 : ℝ)
        rw [Optimization.coordDotFunctional_apply, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        have he1 : e (1 : ℝ) = fun _ ↦ 1 := rfl
        rw [he1] at h1
        simpa [dotProduct, Fin.sum_univ_one] using h1
    exact hnorm
  have hmem_exact : x ∈ Z_D_exact e Ξ ζ (1 / 4) f (1 / 2) := by
    rw [mem_Z_D_exact_iff]
    refine ⟨1, ![0, 1 / 2], fun _ _ ↦ ![-1], fun _ _ ↦ 1 / 2, isZDExactFeasible_iff.mpr ?_⟩
    refine ⟨?_, ?_, ?_, by norm_num, fun _ _ _ ↦ by norm_num, ?_⟩
    · norm_num [Fin.sum_univ_two]
    · intro i t ht
      rw [hactive, mem_singleton_iff] at ht
      subst ht
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      rcases hfin2 i with rfl | rfl
      · simp only [f, x, ζ, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
        nlinarith [sq_nonneg (ξ 0 - 1)]
      · simp only [f, x, ζ, dotProduct, Fin.sum_univ_one, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        nlinarith [sq_nonneg (ξ 0 - 1)]
    · intro i t _
      rw [hdual_neg1]
      norm_num
    · intro i
      rcases hfin2 i with rfl | rfl <;> norm_num
  have hset_eq : Z_D e Ξ ζ (1 / 4) f (1 / 2) = Z_D_exact e Ξ ζ (1 / 4) f (1 / 2) :=
    theorem1_exact_reformulation e hΞ_closed hΞ_conv hζ (by norm_num) hf_conv hf_cont
  exact ⟨hactive, hmem_exact, hset_eq ▸ hmem_exact, hset_eq⟩

end Witness

end Papers.arxiv_2103_04790

end
