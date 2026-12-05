module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_13106.TrimPlan

/-!
# Diffusive Model Decomposition of Trim Optimal Plans

This module formalizes the diffusive model decomposition of trim optimal transportation plans
between discrete measures and the resulting support cardinality bound from Section 3 of Auricchio
and Veneroni (`arXiv:2104.13106v1`).

All declarations live in `namespace Papers.arxiv_2104_13106`.

## Main declarations

- **Pushforward and support APIs**:
  - `Papers.arxiv_2104_13106.IsFinitelySupported.aemeasurable`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.map_eq_sum_dirac`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.map`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.atomSupport_map`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.ncard_atomSupport_map_le`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.ncard_left_le_ncard_of_isCoupling`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.ncard_right_le_ncard_of_isCoupling`.
- **Diffusive model decomposition**:
  - `Papers.arxiv_2104_13106.IsDiffusiveDecomposition`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_def`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_iff`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.left_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.right_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.plan_eq`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.left_diffusive_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.left_concentrating_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.right_diffusive_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.right_concentrating_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.swap`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.left_concentrating_eq_map`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.right_concentrating_eq_map`.
- **Existence and support bound**:
  - `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_of_eq_weights`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_of_finite`,
    `Papers.arxiv_2104_13106.exists_trimPlan_diffusiveDecomposition_of_fintype`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.ncard_atomSupport_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.ncard_atomSupport_le_two_mul`.

## Source correspondence

- `corpeofpaper.tex` (`arXiv:2104.13106v1`, Section 3,
  lines 61–181):
  - Diffusive model (`lines 81–84`, `75–78`):
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition`.
  - Theorem 3 (``, `lines 61–79`):
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_of_eq_weights`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition`,
    `Papers.arxiv_2104_13106.IsTrimPlan.exists_diffusiveDecomposition_of_finite`,
    `Papers.arxiv_2104_13106.exists_trimPlan_diffusiveDecomposition_of_fintype`.
  - Remark 2 (``, `lines 178–181`):
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.ncard_atomSupport_le`,
    `Papers.arxiv_2104_13106.IsDiffusiveDecomposition.ncard_atomSupport_le_two_mul`.

## Formalization Notes

Theorem 3 (``) and Remark 2 hold as stated. In the two-leaf peeling case of the
source proof of Theorem 3 (`lines 159, 162`), the masses added to the concentrating parts should be
`\nu_{\underline{b}}\delta_{\underline{a}}` and `\mu_{\bar{a}}\delta_{\bar{b}}` (as written later in
`lines 335–336`) rather than `\mu_{\underline{a}}\delta_{\underline{a}}` and
`\nu_{\bar{b}}\delta_{\bar{b}}`; the formalization proceeds by single-leaf peeling induction on
the support cardinality of `\pi`. -/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

/-! ### 1. Pushforward helpers and diffusive decompositions -/

section PushforwardHelpers

private lemma map_finset_sum {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (s : Finset ι) (ρ : ι → Measure A) {f : A → B} (hf : Measurable f) :
    (∑ i ∈ s, ρ i).map f = ∑ i ∈ s, (ρ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

private lemma measurable_update {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [DecidableEq A]
    {h : A → B} (hh : Measurable h) (a : A) (b : B) :
    Measurable (Function.update h a b) := by
  classical
  intro U hU
  have hpre : Function.update h a b ⁻¹' U =
      if b ∈ U then {a} ∪ ({a}ᶜ ∩ h ⁻¹' U) else {a}ᶜ ∩ h ⁻¹' U := by
    ext x; by_cases hxa : x = a <;> by_cases hbU : b ∈ U <;> simp [hxa, hbU]
  rw [hpre]
  split_ifs
  · exact (measurableSet_singleton a).union ((measurableSet_singleton a).compl.inter (hh hU))
  · exact (measurableSet_singleton a).compl.inter (hh hU)

private lemma dirac_singleton_of_ne {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {x y : A} (h : x ≠ y) :
    Measure.dirac x {y} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa using h)]

private lemma restrict_singleton_eq_smul_dirac {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (a : A) :
    μ.restrict {a} = μ {a} • Measure.dirac a := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases ha : a ∈ s <;> simp [ha, Set.inter_singleton_eq_empty.mpr]

private lemma sum_smul_dirac_apply_singleton {A ι : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [DecidableEq A]
    (s : Finset ι) (w : ι → ℝ≥0∞) (f : ι → A) (y : A) :
    (∑ i ∈ s, w i • Measure.dirac (f i)) {y} = ∑ i ∈ s, if f i = y then w i else 0 := by
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = y <;> simp [hfi]

private lemma map_swap_singleton_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (π : Measure (X × Y)) (a : X) (b : Y) :
    (π.map Prod.swap) {(b, a)} = π {(a, b)} := by
  rw [Measure.map_apply measurable_swap (measurableSet_singleton (b, a)),
    show Prod.swap ⁻¹' {(b, a)} = ({(a, b)} : Set (X × Y)) by ext ⟨u, v⟩; simp [and_comm]]

private lemma mem_atomSupport_map_swap_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (π : Measure (X × Y)) (a : X) (b : Y) :
    (b, a) ∈ atomSupport (π.map Prod.swap) ↔ (a, b) ∈ atomSupport π := by
  simp only [mem_atomSupport_iff, map_swap_singleton_apply]

end PushforwardHelpers

section FinitelySupportedPushforward

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]

private lemma exists_measurable_ae_eq_of_isFinitelySupported {η : Measure A}
    (hη : IsFinitelySupported η) (hη₀ : η ≠ 0) (f : A → B) :
    ∃ g : A → B, Measurable g ∧ f =ᵐ[η] g ∧ ∀ a ∈ hη.atomSupportFinset, g a = f a := by
  classical
  obtain ⟨a₀, _⟩ := hη.nonempty_atomSupport hη₀
  let S := hη.atomSupportFinset
  let g : A → B := fun a ↦ if a ∈ S then f a else f a₀
  refine ⟨g, ?_, ?_, fun a ha ↦ ?_⟩
  · intro U _
    have hpre : g ⁻¹' U =
        if f a₀ ∈ U then (S.filter (fun a ↦ f a ∈ U) : Set A) ∪ (S : Set A)ᶜ
        else (S.filter (fun a ↦ f a ∈ U) : Set A) := by
      ext a; by_cases ha : a ∈ S <;> by_cases hfa : f a₀ ∈ U <;> simp [g, ha, hfa]
    rw [hpre]
    split_ifs
    · exact (S.filter _).measurableSet.union S.measurableSet.compl
    · exact (S.filter _).measurableSet
  · rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (S : Set A)ᶜ) ?_ ?_
    · intro a ha haS
      exact ha (by dsimp only [g]; exact (ite_eq_left_iff.2 fun h ↦ absurd haS h).symm)
    · simpa only [S, hη.coe_atomSupportFinset] using hη.measure_compl_atomSupport_eq_zero
  · dsimp only [g, S]
    exact ite_eq_left_iff.2 fun h ↦ absurd ha h

/-- Every function out of a space with measurable singletons is almost everywhere measurable with
respect to any finitely supported measure. -/
theorem IsFinitelySupported.aemeasurable {η : Measure A} (hη : IsFinitelySupported η)
    (f : A → B) : AEMeasurable f η := by
  by_cases h0 : η = 0
  · subst h0; exact aemeasurable_zero_measure
  · obtain ⟨g, hg, hae, _⟩ := exists_measurable_ae_eq_of_isFinitelySupported hη h0 f
    exact ⟨g, hg, hae⟩

/-- Pushing a finitely supported measure forward along any function (without measurability
hypotheses) expands as a finite weighted sum of Dirac measures over `atomSupportFinset`. -/
theorem IsFinitelySupported.map_eq_sum_dirac {η : Measure A} (hη : IsFinitelySupported η)
    (f : A → B) :
    η.map f = ∑ a ∈ hη.atomSupportFinset, η {a} • Measure.dirac (f a) := by
  by_cases h0 : η = 0
  · subst h0
    have hempty : hη.atomSupportFinset = ∅ := by
      rw [← Finset.coe_eq_empty, hη.coe_atomSupportFinset, atomSupport_zero]
    simp [hempty]
  · obtain ⟨g, hg, hae, hga⟩ := exists_measurable_ae_eq_of_isFinitelySupported hη h0 f
    rw [Measure.map_congr hae]
    conv_lhs => rw [hη.eq_sum_dirac_atomSupportFinset]
    rw [map_finset_sum _ _ hg]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, hga a ha]

variable [MeasurableSingletonClass B]

/-- Pushing forward a finitely supported measure preserves finite support. -/
theorem IsFinitelySupported.map {η : Measure A} (hη : IsFinitelySupported η) (f : A → B) :
    IsFinitelySupported (η.map f) := by
  have hfin : IsFiniteMeasure η := hη.isFiniteMeasure
  rw [hη.map_eq_sum_dirac f]
  exact isFinitelySupported_finset_sum _ _ fun a _ ↦
    (isFinitelySupported_dirac (f a)).smul (measure_ne_top η {a})

/-- The atom support of a pushforward of a finitely supported measure is the image of its atom
support. -/
theorem IsFinitelySupported.atomSupport_map {η : Measure A} (hη : IsFinitelySupported η)
    (f : A → B) :
    atomSupport (η.map f) = f '' atomSupport η := by
  classical
  ext b
  rw [hη.map_eq_sum_dirac f, mem_atomSupport_iff, sum_smul_dirac_apply_singleton]
  simp only [ne_eq, Finset.sum_eq_zero_iff, hη.mem_atomSupportFinset_iff, not_forall,
    Set.mem_image]
  constructor
  · rintro ⟨a, ha, hfa⟩
    by_cases heq : f a = b
    · exact ⟨a, ha, heq⟩
    · exfalso; exact hfa (ite_eq_right_iff.2 fun h ↦ absurd h heq)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]; exact mem_atomSupport_iff.1 ha⟩

/-- Pushing forward a finitely supported measure cannot increase the cardinality of its atom
support. -/
theorem IsFinitelySupported.ncard_atomSupport_map_le {η : Measure A}
    (hη : IsFinitelySupported η) (f : A → B) :
    (atomSupport (η.map f)).ncard ≤ (atomSupport η).ncard := by
  rw [hη.atomSupport_map f]
  exact Set.ncard_image_le hη.finite_atomSupport

/-- A coupling of finitely supported measures has at least as many atoms as its left marginal. -/
theorem IsFinitelySupported.ncard_left_le_ncard_of_isCoupling
    {π : Measure (A × B)} {μ : Measure A} {ν : Measure B}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hπ : TauCeti.IsCoupling π μ ν) :
    (atomSupport μ).ncard ≤ (atomSupport π).ncard := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ
  have hsupp : atomSupport μ = Prod.fst '' atomSupport π := by
    rw [← hπ.fst_eq, Measure.fst]; exact hπfin.atomSupport_map Prod.fst
  rw [hsupp]; exact Set.ncard_image_le hπfin.finite_atomSupport

/-- A coupling of finitely supported measures has at least as many atoms as its right marginal. -/
theorem IsFinitelySupported.ncard_right_le_ncard_of_isCoupling
    {π : Measure (A × B)} {μ : Measure A} {ν : Measure B}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hπ : TauCeti.IsCoupling π μ ν) :
    (atomSupport ν).ncard ≤ (atomSupport π).ncard := by
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ
  have hsupp : atomSupport ν = Prod.snd '' atomSupport π := by
    rw [← hπ.snd_eq, Measure.snd]; exact hπfin.atomSupport_map Prod.snd
  rw [hsupp]; exact Set.ncard_image_le hπfin.finite_atomSupport

end FinitelySupportedPushforward

section DiffusiveDecomposition

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A **diffusive model decomposition** of a transportation plan `π : Measure (X × Y)` between
`μ : Measure X` and `ν : Measure Y`: splittings `μ = μd + μc` and `ν = νd + νc` into diffusive
and concentrating parts together with maps `h₁ : X → Y` and `h₂ : Y → X` realizing `π` as the sum
of the two graph pushforwards `(id, h₁)_# μd + (h₂, id)_# νd`. -/
def IsDiffusiveDecomposition (π : Measure (X × Y)) (μ μd μc : Measure X)
    (ν νd νc : Measure Y) (h₁ : X → Y) (h₂ : Y → X) : Prop :=
  μ = μd + μc ∧ ν = νd + νc ∧
    π = μd.map (fun x ↦ (x, h₁ x)) + νd.map (fun y ↦ (h₂ y, y))

/-- Definitional equation for `IsDiffusiveDecomposition`. -/
theorem isDiffusiveDecomposition_def (π : Measure (X × Y)) (μ μd μc : Measure X)
    (ν νd νc : Measure Y) (h₁ : X → Y) (h₂ : Y → X) :
    IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ =
      (μ = μd + μc ∧ ν = νd + νc ∧
        π = μd.map (fun x ↦ (x, h₁ x)) + νd.map (fun y ↦ (h₂ y, y))) := by rfl

/-- Characterization of `IsDiffusiveDecomposition`. -/
@[simp, grind =]
theorem isDiffusiveDecomposition_iff (π : Measure (X × Y)) (μ μd μc : Measure X)
    (ν νd νc : Measure Y) (h₁ : X → Y) (h₂ : Y → X) :
    IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ ↔
      μ = μd + μc ∧ ν = νd + νc ∧
        π = μd.map (fun x ↦ (x, h₁ x)) + νd.map (fun y ↦ (h₂ y, y)) := by rfl

namespace IsDiffusiveDecomposition

variable {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
  {h₁ : X → Y} {h₂ : Y → X}

/-- The left marginal splits as the sum of its diffusive and concentrating parts. -/
theorem left_eq (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : μ = μd + μc := h.1

/-- The right marginal splits as the sum of its diffusive and concentrating parts. -/
theorem right_eq (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : ν = νd + νc := h.2.1

/-- The plan equals the sum of the two graph pushforwards of the diffusive parts. -/
theorem plan_eq (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) :
    π = μd.map (fun x ↦ (x, h₁ x)) + νd.map (fun y ↦ (h₂ y, y)) := h.2.2

/-- The left diffusive part is dominated by the left marginal. -/
theorem left_diffusive_le (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : μd ≤ μ :=
  h.left_eq ▸ Measure.le_add_right le_rfl

/-- The left concentrating part is dominated by the left marginal. -/
theorem left_concentrating_le (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : μc ≤ μ :=
  h.left_eq ▸ Measure.le_add_left le_rfl

/-- The right diffusive part is dominated by the right marginal. -/
theorem right_diffusive_le (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : νd ≤ ν :=
  h.right_eq ▸ Measure.le_add_right le_rfl

/-- The right concentrating part is dominated by the right marginal. -/
theorem right_concentrating_le (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂) : νc ≤ ν :=
  h.right_eq ▸ Measure.le_add_left le_rfl

/-- Exchanging coordinates of a diffusive decomposition yields a diffusive decomposition of the
swapped plan with `h₁` and `h₂` swapped. -/
theorem swap (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hh₁ : AEMeasurable (fun x ↦ (x, h₁ x)) μd) (hh₂ : AEMeasurable (fun y ↦ (h₂ y, y)) νd) :
    IsDiffusiveDecomposition (π.map Prod.swap) ν νd νc μ μd μc h₂ h₁ := by
  refine ⟨h.right_eq, h.left_eq, ?_⟩
  rw [h.plan_eq, Measure.map_add _ _ measurable_swap,
    AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hh₁,
    AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hh₂, add_comm]
  rfl

/-- When `π` is a coupling of finite measures with measurable singletons, the left concentrating
part equals the pushforward of the right diffusive part along `h₂`. -/
theorem left_concentrating_eq_map [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    μc = νd.map h₂ := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  have hfin : IsFiniteMeasure μd := hμd.isFiniteMeasure
  have hfst : μd + μc = μd + νd.map h₂ := by
    calc
      μd + μc = μ := h.left_eq.symm
      _ = π.fst := hπ.fst_eq.symm
      _ = (μd.map (fun x ↦ (id x, h₁ x))).fst + (νd.map (fun y ↦ (h₂ y, id y))).fst := by
            rw [h.plan_eq, Measure.fst_add]; rfl
      _ = μd + νd.map h₂ := by
            rw [(Measure.fst_map_prodMk₀ aemeasurable_id (hμd.aemeasurable h₁)).trans
              Measure.map_id, Measure.fst_map_prodMk₀ (hνd.aemeasurable h₂) aemeasurable_id]
  refine Measure.ext fun s _ ↦ ?_
  have hval := congrArg (fun η : Measure X ↦ η s) hfst
  simp only [add_apply] at hval
  exact (ENNReal.add_right_inj (measure_ne_top μd s)).1 hval

/-- When `π` is a coupling of finite measures with measurable singletons, the right concentrating
part equals the pushforward of the left diffusive part along `h₁`. -/
theorem right_concentrating_eq_map [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    νc = μd.map h₁ := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  have hfin : IsFiniteMeasure νd := hνd.isFiniteMeasure
  have hsnd : νd + νc = μd.map h₁ + νd := by
    calc
      νd + νc = ν := h.right_eq.symm
      _ = π.snd := hπ.snd_eq.symm
      _ = (μd.map (fun x ↦ (id x, h₁ x))).snd + (νd.map (fun y ↦ (h₂ y, id y))).snd := by
            rw [h.plan_eq, Measure.snd_add]; rfl
      _ = μd.map h₁ + νd := by
            rw [Measure.snd_map_prodMk₀ aemeasurable_id (hμd.aemeasurable h₁),
              (Measure.snd_map_prodMk₀ (hνd.aemeasurable h₂) aemeasurable_id).trans Measure.map_id]
  rw [add_comm (μd.map h₁) νd] at hsnd
  refine Measure.ext fun s _ ↦ ?_
  have hval := congrArg (fun η : Measure Y ↦ η s) hsnd
  simp only [add_apply] at hval
  exact (ENNReal.add_right_inj (measure_ne_top νd s)).1 hval

end IsDiffusiveDecomposition

end DiffusiveDecomposition

/-! ### 2. Existence of diffusive decompositions -/

section Theorem3

section General

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

private lemma peel_left_diffusive_step {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsTrimPlan c π μ ν)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    {a : X} {b : Y} (hab : (a, b) ∈ atomSupport π)
    (huniq : ∀ b' : Y, (a, b') ∈ atomSupport π → b' = b)
    (ih : (π.restrict {(a, b)}ᶜ).fst ≠ 0 →
      ∃ μd μc νd νc h₁ h₂,
        Measurable h₁ ∧ Measurable h₂ ∧
        IsDiffusiveDecomposition (π.restrict {(a, b)}ᶜ)
          (π.restrict {(a, b)}ᶜ).fst μd μc (π.restrict {(a, b)}ᶜ).snd νd νc h₁ h₂ ∧
        (∀ x ∈ atomSupport μd,
          (x, h₁ x) ∈ atomSupport (π.restrict {(a, b)}ᶜ) ∧
            μd {x} = (π.restrict {(a, b)}ᶜ) {(x, h₁ x)}) ∧
        (∀ y ∈ atomSupport νd,
          (h₂ y, y) ∈ atomSupport (π.restrict {(a, b)}ᶜ) ∧
            νd {y} = (π.restrict {(a, b)}ᶜ) {(h₂ y, y)})) :
    ∃ μd μc νd νc h₁ h₂,
      Measurable h₁ ∧ Measurable h₂ ∧
      IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ ∧
      (∀ x ∈ atomSupport μd, (x, h₁ x) ∈ atomSupport π ∧ μd {x} = π {(x, h₁ x)}) ∧
      (∀ y ∈ atomSupport νd, (h₂ y, y) ∈ atomSupport π ∧ νd {y} = π {(h₂ y, y)}) := by
  classical
  have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
  let π₁ : Measure (X × Y) := π.restrict {(a, b)}
  let π₂ : Measure (X × Y) := π.restrict {(a, b)}ᶜ
  have hsplit : π₁ + π₂ = π := hπfin.restrict_add_restrict_compl {(a, b)}
  have hπ₁_eq : π₁ = π {(a, b)} • Measure.dirac (a, b) :=
    restrict_singleton_eq_smul_dirac π (a, b)
  have hπ₁_fst : π₁.fst = π {(a, b)} • Measure.dirac a := by
    rw [hπ₁_eq, Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst]
  have hπ₁_snd : π₁.snd = π {(a, b)} • Measure.dirac b := by
    rw [hπ₁_eq, Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd]
  have hπ₂fin : IsFinitelySupported π₂ := hπfin.restrict {(a, b)}ᶜ
  have ha_not_fst : a ∉ atomSupport π₂.fst := by
    rw [Measure.fst, hπ₂fin.atomSupport_map Prod.fst]
    rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [atomSupport_restrict] at hxy
    have hy : y = b := huniq y hxy.1
    subst hy; exact hxy.2 (Set.mem_singleton (x, y))
  have hπ₂_fst_a : π₂.fst {a} = 0 := by simpa [mem_atomSupport_iff] using ha_not_fst
  have hμ_eq_fst : μ = π₁.fst + π₂.fst := by
    rw [← hπ.isCoupling.fst_eq, ← hsplit, Measure.fst_add]
  have hν_eq_snd : ν = π₁.snd + π₂.snd := by
    rw [← hπ.isCoupling.snd_eq, ← hsplit, Measure.snd_add]
  have hμa_eq : μ {a} = π {(a, b)} := by
    rw [hμ_eq_fst, add_apply, hπ₁_fst, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton a), mul_one, hπ₂_fst_a, add_zero]
  by_cases hrem0 : π₂.fst = 0
  · have hπ₂_zero : π₂ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Measure.fst_univ, hrem0]; simp
    have hπ_eq₁ : π = π₁ := by rw [← hsplit, hπ₂_zero, add_zero]
    have hμ_single : μ = π {(a, b)} • Measure.dirac a := by
      rw [hμ_eq_fst, hrem0, add_zero, hπ₁_fst]
    refine ⟨μ, 0, 0, ν, fun _ ↦ b, fun _ ↦ a, measurable_const, measurable_const, ?_, ?_, ?_⟩
    · refine ⟨by simp, by simp, ?_⟩
      simp only [Measure.map_zero, add_zero]
      have hm : Measurable (fun x : X ↦ (x, b)) := measurable_id.prodMk measurable_const
      rw [hπ_eq₁, hπ₁_eq, hμ_single, Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
    · intro x hx
      rw [hμ_single, mem_atomSupport_iff, smul_apply, smul_eq_mul] at hx
      have hxa : x = a := by
        by_contra hne; exact hx (by rw [dirac_singleton_of_ne (Ne.symm hne), mul_zero])
      subst hxa; exact ⟨hab, hμa_eq⟩
    · intro y hy; simp at hy
  · obtain ⟨μd', μc', νd', νc', h₁', h₂', hh₁', hh₂', hdec', hwμ', hwν'⟩ := ih hrem0
    let μd : Measure X := μd' + π {(a, b)} • Measure.dirac a
    let νc : Measure Y := νc' + π {(a, b)} • Measure.dirac b
    let h₁ : X → Y := Function.update h₁' a b
    have hh₁ : Measurable h₁ := measurable_update hh₁' a b
    have ha_not_μd' : a ∉ atomSupport μd' :=
      fun hmem ↦ ha_not_fst (atomSupport_mono hdec'.left_diffusive_le hmem)
    have hμd'_a : μd' {a} = 0 := by simpa [mem_atomSupport_iff] using ha_not_μd'
    have hae_upd : (fun x ↦ (x, h₁ x)) =ᵐ[μd'] (fun x ↦ (x, h₁' x)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hμd'_a
      by_contra hne
      exact hx (Prod.ext rfl (Function.update_of_ne (Set.mem_singleton_iff.not.1 hne) b h₁'))
    have hmap_μd : μd.map (fun x ↦ (x, h₁ x)) = μd'.map (fun x ↦ (x, h₁' x)) + π₁ := by
      have hm : Measurable (fun x ↦ (x, h₁ x)) := measurable_id.prodMk hh₁
      rw [Measure.map_add _ _ hm, Measure.map_congr hae_upd,
        Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
      dsimp only [h₁]; rw [Function.update_self, hπ₁_eq]
    refine ⟨μd, μc', νd', νc, h₁, h₂', hh₁, hh₂', ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [add_right_comm, ← hdec'.left_eq, ← hπ₁_fst, add_comm π₂.fst π₁.fst, ← hμ_eq_fst]
      · rw [← add_assoc, ← hdec'.right_eq, ← hπ₁_snd, add_comm π₂.snd π₁.snd, ← hν_eq_snd]
      · rw [hmap_μd, add_right_comm, ← hdec'.plan_eq, add_comm π₂ π₁, hsplit]
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; dsimp only [h₁]; rw [Function.update_self]
        refine ⟨hab, ?_⟩
        simp only [μd, add_apply, hμd'_a, zero_add, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
      · have hx_dirac : (π {(a, b)} • Measure.dirac a) {x} = 0 := by
          rw [smul_apply, smul_eq_mul, dirac_singleton_of_ne (Ne.symm hxa), mul_zero]
        have hx' : x ∈ atomSupport μd' := by
          rw [mem_atomSupport_iff, add_apply, hx_dirac, add_zero] at hx
          exact mem_atomSupport_iff.2 hx
        have hstep := hwμ' x hx'
        dsimp only [h₁]; rw [Function.update_of_ne hxa b h₁']; rw [atomSupport_restrict] at hstep
        refine ⟨hstep.1.1, ?_⟩
        rw [add_apply, hx_dirac, add_zero, hstep.2,
          Measure.restrict_apply (measurableSet_singleton (x, h₁' x)),
          Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hstep.1.2)]
    · intro y hy
      have hstep := hwν' y hy
      rw [atomSupport_restrict] at hstep
      refine ⟨hstep.1.1, ?_⟩
      rw [hstep.2, Measure.restrict_apply (measurableSet_singleton (h₂' y, y)),
        Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hstep.1.2)]

/-- **Diffusive model existence (general peeling form).** Every trim optimal plan `π` between
nonzero finitely supported measures `μ` and `ν` admits a diffusive model decomposition
`IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂` with measurable maps `h₁, h₂` whose graph
atoms preserve the exact edge weights of `π`. -/
theorem IsTrimPlan.exists_diffusiveDecomposition_of_eq_weights
    {c : X × Y → ℝ} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsTrimPlan c π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμ₀ : μ ≠ 0) :
    ∃ μd μc νd νc h₁ h₂,
      Measurable h₁ ∧ Measurable h₂ ∧
      IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ ∧
      (∀ a ∈ atomSupport μd, (a, h₁ a) ∈ atomSupport π ∧ μd {a} = π {(a, h₁ a)}) ∧
      (∀ b ∈ atomSupport νd, (h₂ b, b) ∈ atomSupport π ∧ νd {b} = π {(h₂ b, b)}) := by
  classical
  have hmain : ∀ n : ℕ, ∀ {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y},
      IsTrimPlan c π μ ν → IsFinitelySupported μ → IsFinitelySupported ν → μ ≠ 0 →
      (atomSupport π).ncard = n →
      ∃ μd μc νd νc h₁ h₂,
        Measurable h₁ ∧ Measurable h₂ ∧
        IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ ∧
        (∀ a ∈ atomSupport μd, (a, h₁ a) ∈ atomSupport π ∧ μd {a} = π {(a, h₁ a)}) ∧
        (∀ b ∈ atomSupport νd, (h₂ b, b) ∈ atomSupport π ∧ νd {b} = π {(h₂ b, b)}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro π μ ν hπ hμ hν hμ₀ hcard
      have hπfin : IsFinitelySupported π := hμ.isFinitelySupported_coupling hν hπ.isCoupling
      have hlt_of_mem : ∀ {p : X × Y}, p ∈ atomSupport π →
          (atomSupport (π.restrict {p}ᶜ)).ncard < n := fun {p} hp ↦ by
        rw [← hcard]; refine Set.ncard_lt_ncard ?_ hπfin.finite_atomSupport
        rw [atomSupport_restrict, Set.ssubset_iff_subset_ne]
        exact ⟨Set.inter_subset_left, fun heq ↦ (heq ▸ hp).2 (Set.mem_singleton p)⟩
      rcases hπ.exists_unique_partner hμ hν hμ₀ with
        ⟨a, _, b, hab, huniq⟩ | ⟨b, _, a, hab, huniq⟩
      · refine peel_left_diffusive_step hπ hμ hν hab huniq fun hrem0 ↦ ?_
        have hπ₂fin := hπfin.restrict {(a, b)}ᶜ
        exact ih _ (hlt_of_mem hab) (hπ.restrict hμ hν {(a, b)}ᶜ) hπ₂fin.fst hπ₂fin.snd hrem0 rfl
      · have hrestr_swap :
            (π.map Prod.swap).restrict {(b, a)}ᶜ = (π.restrict {(a, b)}ᶜ).map Prod.swap := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.restrict_apply hs,
            Measure.map_apply measurable_swap (hs.inter (measurableSet_singleton (b, a)).compl),
            Measure.map_apply measurable_swap hs, Measure.restrict_apply (measurable_swap hs)]
          congr 1; ext ⟨x, y⟩; simp [and_comm, Prod.ext_iff]
        have hstep : ∃ νd νc μd μc h₂ h₁,
            Measurable h₂ ∧ Measurable h₁ ∧
            IsDiffusiveDecomposition (π.map Prod.swap) ν νd νc μ μd μc h₂ h₁ ∧
            (∀ y ∈ atomSupport νd, (y, h₂ y) ∈ atomSupport (π.map Prod.swap) ∧
              νd {y} = (π.map Prod.swap) {(y, h₂ y)}) ∧
            (∀ x ∈ atomSupport μd, (h₁ x, x) ∈ atomSupport (π.map Prod.swap) ∧
              μd {x} = (π.map Prod.swap) {(h₁ x, x)}) := by
          refine peel_left_diffusive_step hπ.swap hν hμ
            ((mem_atomSupport_map_swap_iff π a b).2 hab)
            (fun a' ha' ↦ huniq a' ((mem_atomSupport_map_swap_iff π a' b).1 ha'))
            fun hrem0 ↦ ?_
          rw [hrestr_swap] at hrem0 ⊢
          have hπ₂fin := hπfin.restrict {(a, b)}ᶜ
          have hrem0' : (π.restrict {(a, b)}ᶜ).fst ≠ 0 := fun h0 ↦ hrem0 <| by
            rw [Measure.fst_map_swap, ← Measure.measure_univ_eq_zero, Measure.snd_univ,
              ← Measure.fst_univ, h0]; simp
          obtain ⟨μd', μc', νd', νc', h₁', h₂', hh₁', hh₂', hdec', hwμ', hwν'⟩ :=
            ih _ (hlt_of_mem hab) (hπ.restrict hμ hν {(a, b)}ᶜ) hπ₂fin.fst hπ₂fin.snd hrem0' rfl
          refine ⟨νd', νc', μd', μc', h₂', h₁', hh₂', hh₁', ?_, ?_, ?_⟩
          · rw [Measure.fst_map_swap, Measure.snd_map_swap]
            exact hdec'.swap (measurable_id.prodMk hh₁').aemeasurable
              (hh₂'.prodMk measurable_id).aemeasurable
          · intro y hy; obtain ⟨hs, he⟩ := hwν' y hy
            exact ⟨(mem_atomSupport_map_swap_iff _ (h₂' y) y).2 hs,
              he.trans (map_swap_singleton_apply _ (h₂' y) y).symm⟩
          · intro x hx; obtain ⟨hs, he⟩ := hwμ' x hx
            exact ⟨(mem_atomSupport_map_swap_iff _ x (h₁' x)).2 hs,
              he.trans (map_swap_singleton_apply _ x (h₁' x)).symm⟩
        obtain ⟨νd, νc, μd, μc, h₂, h₁, hh₂, hh₁, hdec, hwν, hwμ⟩ := hstep
        have hswap_back := hdec.swap (measurable_id.prodMk hh₂).aemeasurable
          (hh₁.prodMk measurable_id).aemeasurable
        rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
          at hswap_back
        refine ⟨μd, μc, νd, νc, h₁, h₂, hh₁, hh₂, hswap_back, ?_, ?_⟩
        · intro x hx; obtain ⟨hs, he⟩ := hwμ x hx
          exact ⟨(mem_atomSupport_map_swap_iff π x (h₁ x)).1 hs,
            he.trans (map_swap_singleton_apply π x (h₁ x))⟩
        · intro y hy; obtain ⟨hs, he⟩ := hwν y hy
          exact ⟨(mem_atomSupport_map_swap_iff π (h₂ y) y).1 hs,
            he.trans (map_swap_singleton_apply π (h₂ y) y)⟩
  exact hmain (atomSupport π).ncard hπ hμ hν hμ₀ rfl

end General

/-- **Diffusive model existence on a single space.** Any trim optimal plan `π` between finitely
supported measures `μ` and `ν` on `X` admits measurable maps `h₁, h₂ : X → X` and a diffusive
decomposition `IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂`, including the zero-measure case
via `h₁ = id, h₂ = id`. -/
theorem IsTrimPlan.exists_diffusiveDecomposition
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {c : X × X → ℝ} {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsTrimPlan c π μ ν) (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    ∃ μd μc νd νc h₁ h₂,
      Measurable h₁ ∧ Measurable h₂ ∧
      IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ := by
  by_cases hμ₀ : μ = 0
  · subst hμ₀
    have hν₀ : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← hπ.isCoupling.measure_univ_eq]; simp
    have hπ₀ : π = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← hπ.isCoupling.measure_univ_left]; simp
    subst hν₀ hπ₀
    exact ⟨0, 0, 0, 0, id, id, measurable_id, measurable_id, by simp⟩
  · obtain ⟨μd, μc, νd, νc, h₁, h₂, hh₁, hh₂, hdec, -, -⟩ :=
      hπ.exists_diffusiveDecomposition_of_eq_weights hμ hν hμ₀
    exact ⟨μd, μc, νd, νc, h₁, h₂, hh₁, hh₂, hdec⟩

/-- **Diffusive model existence on a finite space (minimal hypotheses).** Every trim optimal
plan `π` between finite measures `μ` and `ν` on a finite space `X` admits a diffusive model
decomposition. -/
theorem IsTrimPlan.exists_diffusiveDecomposition_of_finite
    {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {c : X × X → ℝ} {π : Measure (X × X)} {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hπ : IsTrimPlan c π μ ν) :
    ∃ μd μc νd νc h₁ h₂,
      Measurable h₁ ∧ Measurable h₂ ∧
      IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ :=
  hπ.exists_diffusiveDecomposition
    (isFinitelySupported_of_fintype μ) (isFinitelySupported_of_fintype ν)

/-- **Diffusive model existence on a finite space with strictly positive marginals.** Under full
support (`∀ a, μ {a} ≠ 0`, `∀ b, ν {b} ≠ 0`) and equal total mass `∑ a, μ {a} = ∑ b, ν {b}` on
a finite space `X`, both marginals have full atom support, a trim plan exists, and every trim plan
admits a diffusive model decomposition. -/
theorem exists_trimPlan_diffusiveDecomposition_of_fintype
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : X × X → ℝ) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμpos : ∀ a, μ {a} ≠ 0) (hνpos : ∀ b, ν {b} ≠ 0)
    (hmass : ∑ a : X, μ {a} = ∑ b : X, ν {b}) :
    atomSupport μ = Set.univ ∧ atomSupport ν = Set.univ ∧
      (∃ π, IsTrimPlan c π μ ν) ∧
      ∀ π, IsTrimPlan c π μ ν →
        ∃ μd μc νd νc h₁ h₂,
          Measurable h₁ ∧ Measurable h₂ ∧
          IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂ := by
  have huniv_eq : ∀ η : Measure X, η Set.univ = ∑ x : X, η {x} := fun η ↦ by
    have hU : (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) := by
      ext x; simp
    rw [hU, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
      fun x _ ↦ measurableSet_singleton x]
  have hμν : μ Set.univ = ν Set.univ := by rw [huniv_eq μ, huniv_eq ν, hmass]
  have hμfin := isFinitelySupported_of_fintype μ
  have hνfin := isFinitelySupported_of_fintype ν
  refine ⟨Set.eq_univ_iff_forall.2 fun a ↦ mem_atomSupport_iff.2 (hμpos a),
    Set.eq_univ_iff_forall.2 fun b ↦ mem_atomSupport_iff.2 (hνpos b),
    exists_isTrimPlan c hμfin hνfin hμν, fun π hπ ↦
      hπ.exists_diffusiveDecomposition hμfin hνfin⟩

end Theorem3

/-! ### 3. Support cardinality bound for diffusive decompositions -/

section Remark2

/-- **Diffusive support bound.** Any plan admitting a diffusive decomposition between finitely
supported measures `μ` and `ν` satisfies `#spt(π) ≤ #spt(μ) + #spt(ν)`. -/
theorem IsDiffusiveDecomposition.ncard_atomSupport_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    (atomSupport π).ncard ≤ (atomSupport μ).ncard + (atomSupport ν).ncard := by
  have hμd := hμ.of_le h.left_diffusive_le
  have hνd := hν.of_le h.right_diffusive_le
  have hleft : (atomSupport (μd.map fun x ↦ (x, h₁ x))).ncard ≤ (atomSupport μ).ncard :=
    (hμd.ncard_atomSupport_map_le _).trans
      (Set.ncard_le_ncard (atomSupport_mono h.left_diffusive_le) hμ.finite_atomSupport)
  have hright : (atomSupport (νd.map fun y ↦ (h₂ y, y))).ncard ≤ (atomSupport ν).ncard :=
    (hνd.ncard_atomSupport_map_le _).trans
      (Set.ncard_le_ncard (atomSupport_mono h.right_diffusive_le) hν.finite_atomSupport)
  rw [h.plan_eq, atomSupport_add]
  exact (Set.ncard_union_le _ _).trans (add_le_add hleft hright)

/-- **Equal-support diffusive bound.** When `μ` and `ν` each have `n` atoms, any diffusively
decomposable plan between them has at most `2 * n` atoms. -/
theorem IsDiffusiveDecomposition.ncard_atomSupport_le_two_mul
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} {μ μd μc : Measure X} {ν νd νc : Measure Y}
    {h₁ : X → Y} {h₂ : Y → X} {n : ℕ}
    (h : IsDiffusiveDecomposition π μ μd μc ν νd νc h₁ h₂)
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν)
    (hμn : (atomSupport μ).ncard = n) (hνn : (atomSupport ν).ncard = n) :
    (atomSupport π).ncard ≤ 2 * n := by
  simpa [hμn, hνn, two_mul] using h.ncard_atomSupport_le hμ hν

end Remark2

end Papers.arxiv_2104_13106
