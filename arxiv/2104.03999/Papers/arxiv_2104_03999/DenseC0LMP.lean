module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.OuterHomeoRat

import Mathlib.MeasureTheory.Function.Floor

/-!
# Density of $C_{\tilde\lambda,0}(\mathbb{S}^1)$ in $C_{\tilde\lambda}(\mathbb{S}^1)$
(`Lemma l:5`, `arXiv:2104.03999`)

Definitions of $\tilde{\mathcal{F}}_{\lambda,0}(\mathbb{R})$ (`Eq. e:20`) and
$C_{\tilde\lambda,0}(\mathbb{S}^1)$, surjectivity of continuous Lebesgue measure-preserving circle
maps, unconditional $L^\infty$ approximation of `outerHomeo F` by `id` from close lifts, and
Lemma `l:5` proving that $C_{\tilde\lambda,0}(\mathbb{S}^1)$ is dense in
$C_{\tilde\lambda}(\mathbb{S}^1)$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03999».InTildeFLambda0`: predicate $\tilde{\mathcal{F}}_{\lambda,0}$
  (`Eq. e:20`).
- `Papers.«arxiv-2104.03999».InC0LMP`: predicate $C_{\tilde\lambda,0}(\mathbb{S}^1)$.
- `Papers.«arxiv-2104.03999».surjective_of_measurePreserving_circleMap`: every map in
  $C_{\tilde\lambda}(\mathbb{S}^1)$ is surjective.
- `Papers.«arxiv-2104.03999».abs_outerHomeo_sub_id_le_of_lift_dist`: unconditional uniform bound
  $|h(y) - y| \le 2\delta$ for $\tilde F \in \tilde{\mathcal{F}}_0(\mathbb{R})$ within $\delta$
  of a measure-preserving lift.
- `Papers.«arxiv-2104.03999».exists_inC0LMP_dist_lt`,
  `Papers.«arxiv-2104.03999».dense_inC0LMP`: Lemma `l:5`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (`\label{e:20}`, `\label{l:5}`, `\label{a:6}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics MeasureTheory Set
open scoped ENNReal Topology

section C0LMPAndDensity

/-- Predicate characterizing $\tilde{\mathcal{F}}_{\lambda,0}(\mathbb{R})$ (`Eq. e:20`): lifts of
the form `hCompLift F` for some `F ∈ InTildeF0`. -/
def InTildeFLambda0 (G : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, InTildeF0 F ∧ G = hCompLift F

/-- Characterization of `InTildeFLambda0`. -/
@[simp, grind =]
lemma inTildeFLambda0_iff {G : ℝ → ℝ} :
    InTildeFLambda0 G ↔ ∃ F : ℝ → ℝ, InTildeF0 F ∧ G = hCompLift F :=
  Iff.rfl

/-- Definitional equality for `InTildeFLambda0`. -/
lemma inTildeFLambda0_def (G : ℝ → ℝ) :
    InTildeFLambda0 G = (∃ F : ℝ → ℝ, InTildeF0 F ∧ G = hCompLift F) :=
  propext inTildeFLambda0_iff

/-- Predicate characterizing $C_{\tilde\lambda,0}(\mathbb{S}^1)$: circle maps admitting a lift in
$\tilde{\mathcal{F}}_{\lambda,0}(\mathbb{R})$ (`Eq. e:20`). -/
def InC0LMP (g : CircleMap) : Prop :=
  ∃ G : ℝ → ℝ, InTildeFLambda0 G ∧ IsCircleMapLift G g

/-- Characterization of `InC0LMP`. -/
@[simp, grind =]
lemma inC0LMP_iff {g : CircleMap} :
    InC0LMP g ↔ ∃ G : ℝ → ℝ, InTildeFLambda0 G ∧ IsCircleMapLift G g :=
  Iff.rfl

/-- Definitional equality for `InC0LMP`. -/
lemma inC0LMP_def (g : CircleMap) :
    InC0LMP g = (∃ G : ℝ → ℝ, InTildeFLambda0 G ∧ IsCircleMapLift G g) :=
  propext inC0LMP_iff

/-- Every continuous Lebesgue measure-preserving circle map is surjective. -/
theorem surjective_of_measurePreserving_circleMap (e : CircleLMP) :
    Function.Surjective e.1 := by
  by_contra hns
  obtain ⟨z, hz⟩ := not_forall.mp hns
  have hz_not : z ∈ (Set.range e.1)ᶜ := fun ⟨w, hw⟩ ↦ hz ⟨w, hw⟩
  have hclosed_range : IsClosed (Set.range e.1) :=
    Set.image_univ.symm ▸ (isCompact_univ.image e.1.continuous).isClosed
  have hopen_compl : IsOpen (Set.range e.1)ᶜ := hclosed_range.isOpen_compl
  let x₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx₀_Ico : x₀ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hx₀_coe : (x₀ : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hopen_pre : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' (Set.range e.1)ᶜ) :=
    hopen_compl.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hopen_pre x₀ (by simpa [hx₀_coe] using hz_not)
  let δ : ℝ := min (1 / 4) (η / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hη_pos)
  have hδ_lt_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  let a : ℝ := if x₀ < 1 / 2 then x₀ else x₀ - δ
  let b : ℝ := if x₀ < 1 / 2 then x₀ + δ else x₀
  have hab_lt : a < b := by
    dsimp only [a, b]; split_ifs <;> linarith
  have hsub_Ico : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦ by
    dsimp only [a, b] at ht
    split_ifs at ht with hhalf
    · exact ⟨hx₀_Ico.1.trans ht.1.le, ht.2.trans (by linarith [hδ_le_quarter])⟩
    · have hge := not_lt.mp hhalf
      exact ⟨by linarith [ht.1, hδ_le_quarter, hge], ht.2.trans hx₀_Ico.2⟩
  have hsub_ball : Set.Ioo a b ⊆ Metric.ball x₀ η := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a, b] at ht
    split_ifs at ht <;> constructor <;> linarith [ht.1, ht.2]
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b
  have hU_meas : MeasurableSet U :=
    measurableSet_coe_image_Ico measurableSet_Ioo hsub_Ico
  have hU_sub_compl : U ⊆ (Set.range e.1)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hη_sub (hsub_ball ht)
  have hpre_empty : e.1 ⁻¹' U = ∅ := by
    ext w
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hw
    exact hU_sub_compl hw ⟨w, rfl⟩
  have hvol_eq : volume U = volume (Set.Ioo a b) :=
    measure_coe_image_Ico measurableSet_Ioo hsub_Ico
  have hvol_zero : volume U = 0 := by
    rw [← e.2.measure_preimage hU_meas.nullMeasurableSet, hpre_empty, measure_empty]
  rw [hvol_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol_zero
  linarith [hab_lt]

/-- Haar measure of an open real image `((↑) '' Ioo a b)` on `UnitAddCircle` is bounded above by
`ENNReal.ofReal (b - a)`. -/
theorem volume_coe_image_Ioo_le (a b : ℝ) :
    volume (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) ≤ ENNReal.ofReal (b - a) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba, image_empty, measure_empty]
    exact bot_le
  · rcases le_or_gt 1 (b - a) with hge | hlt
    · refine le_trans (measure_mono (subset_univ _)) ?_
      rw [show (volume (univ : Set UnitAddCircle)) = 1 by simp, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hge
    · let k : ℤ := ⌊a⌋
      let a' : ℝ := a - k
      let b' : ℝ := b - k
      have ha'_Ico : a' ∈ Set.Ico (0 : ℝ) 1 := by
        dsimp only [a', k]
        exact ⟨sub_nonneg.mpr (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩
      have heq_img : ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b =
          ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a' b' := by
        rw [← circleIoo_def, ← circleIoo_def, ← circleIoo_add_int a' b' k]
        simp only [a', b', sub_add_cancel]
      rw [heq_img]
      rcases le_or_gt b' 1 with hb'1 | hb'1
      · have hsub : Set.Ioo a' b' ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦
          ⟨ha'_Ico.1.trans hx.1.le, hx.2.trans_le hb'1⟩
        rw [measure_coe_image_Ico measurableSet_Ioo hsub, Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (by dsimp [a', b']; linarith)
      · have hb'2 : b' < 2 := by dsimp [a', b'] at *; linarith [ha'_Ico.2]
        have hsplit : Set.Ioo a' b' = Set.Ioo a' 1 ∪ Set.Ico 1 b' := by
          ext x
          simp only [mem_Ioo, mem_union, mem_Ico]
          constructor
          · intro hx
            rcases lt_or_ge x 1 with hx1 | hx1
            · exact Or.inl ⟨hx.1, hx1⟩
            · exact Or.inr ⟨hx1, hx.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hb'1⟩
            · exact ⟨ha'_Ico.2.trans_le h1, h2⟩
        have hsub1 : Set.Ioo a' 1 ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨ha'_Ico.1.trans hx.1.le, hx.2⟩
        have himg2 : ((↑) : ℝ → UnitAddCircle) '' Set.Ico 1 b' =
            ((↑) : ℝ → UnitAddCircle) '' Set.Ico (0 : ℝ) (b' - 1) := by
          ext z
          simp only [mem_image, mem_Ico]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x + 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
        have hsub0 : Set.Ico (0 : ℝ) (b' - 1) ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦
          ⟨hx.1, by linarith [hx.2]⟩
        rw [hsplit, Set.image_union, himg2]
        refine (measure_union_le _ _).trans ?_
        rw [measure_coe_image_Ico measurableSet_Ioo hsub1,
          measure_coe_image_Ico measurableSet_Ico hsub0, Real.volume_Ioo, Real.volume_Ico,
          sub_zero, ← ENNReal.ofReal_add (sub_nonneg.mpr ha'_Ico.2.le) (sub_nonneg.mpr hb'1.le)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [a', b']; linarith)

/-- Unconditional quantitative bound replacing `[Bo91]` in `Lemma l:5`: if `e : CircleLMP` has a
lift `E` and `F` satisfies `|F x - E x| < δ` (`0 < δ`), then `|outerHomeo F y - y| ≤ 2 * δ`
for every `y ∈ [0, 1]`. -/
theorem abs_outerHomeo_sub_id_le_of_lift_dist {e : CircleLMP} {E F : ℝ → ℝ}
    (hE : IsCircleMapLift E e.1) (hFcont : Continuous F) {δ : ℝ} (hδ0 : 0 < δ)
    (hdist : ∀ x : ℝ, |F x - E x| < δ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |outerHomeo F y - y| ≤ 2 * δ := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [outerHomeo_zero, sub_self, abs_zero]; linarith
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [outerHomeo_one, sub_self, abs_zero]; linarith
  have hmeas_lr : Measurable (liftRep F) := by
    have h : liftRep F = fun x ↦ Int.fract (F x) := funext fun x ↦ liftRep_def F x
    rw [h]
    exact measurable_fract.comp hFcont.measurable
  let A : Set ℝ := liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ico (0 : ℝ) 1
  have hA_meas : MeasurableSet A := (measurableSet_Ioo.preimage hmeas_lr).inter measurableSet_Ico
  have hA_sub : A ⊆ Set.Ico (0 : ℝ) 1 := inter_subset_right
  have hA_top : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono hA_sub)
  have hoh_eq : ENNReal.ofReal (outerHomeo F y) = volume A := by
    rw [outerHomeo_of_mem_Ioo F hy0 hy1, ENNReal.ofReal_toReal hA_top]
  have hupper : outerHomeo F y ≤ y + 2 * δ := by
    let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (-δ) (y + δ)
    have hU_meas : MeasurableSet U := (isOpen_circleIoo (-δ) (y + δ)).measurableSet
    have himg_sub : ((↑) : ℝ → UnitAddCircle) '' A ⊆ e.1 ⁻¹' U := by
      rintro _ ⟨x, ⟨hx_lr, _⟩, rfl⟩
      rw [mem_preimage, ← hE.semiconj x]
      let k : ℤ := ⌊F x⌋
      have hEx_mem : E x - (k : ℝ) ∈ Set.Ioo (-δ) (y + δ) := by
        have hlr_eq : F x - (k : ℝ) = liftRep F x := by rw [liftRep_def, Int.fract]
        have hFE := abs_lt.mp (hdist x)
        exact ⟨by linarith [hx_lr.1], by linarith [hx_lr.2]⟩
      refine ⟨E x - (k : ℝ), hEx_mem, ?_⟩
      exact UnitAddCircle.coe_sub_int (E x) k
    have hvol_le : ENNReal.ofReal (outerHomeo F y) ≤ ENNReal.ofReal (y + 2 * δ) := by
      calc ENNReal.ofReal (outerHomeo F y)
          = volume A := hoh_eq
        _ = volume (((↑) : ℝ → UnitAddCircle) '' A) := (measure_coe_image_Ico hA_meas hA_sub).symm
        _ ≤ volume (e.1 ⁻¹' U) := measure_mono himg_sub
        _ = volume U := e.2.measure_preimage hU_meas.nullMeasurableSet
        _ ≤ ENNReal.ofReal ((y + δ) - (-δ)) := volume_coe_image_Ioo_le (-δ) (y + δ)
        _ = ENNReal.ofReal (y + 2 * δ) := by ring_nf
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hvol_le
  have hlower : y - 2 * δ ≤ outerHomeo F y := by
    rcases le_or_gt y (2 * δ) with hle | hlt
    · have hoh_nonneg : 0 ≤ outerHomeo F y := by
        rw [outerHomeo_of_mem_Ioo F hy0 hy1]
        exact ENNReal.toReal_nonneg
      linarith
    · let V : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo δ (y - δ)
      have hV_sub_Ico : Set.Ioo δ (y - δ) ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦
        ⟨hδ0.le.trans ht.1.le, ht.2.trans_le (by linarith)⟩
      have hV_meas : MeasurableSet V := measurableSet_coe_image_Ico measurableSet_Ioo hV_sub_Ico
      have hpre_sub : e.1 ⁻¹' V ⊆ ((↑) : ℝ → UnitAddCircle) '' A := by
        intro z hz
        let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
        have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := by
          simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).2
        have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
        have hzV : e.1 (x : UnitAddCircle) ∈ V := hx_coe.symm ▸ hz
        rw [← hE.semiconj x] at hzV
        obtain ⟨u, hu_Ioo, hu_coe⟩ := hzV
        obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (E x) u).mp hu_coe.symm
        have hFE := abs_lt.mp (hdist x)
        have hFx_k : F x - (k : ℝ) ∈ Set.Ioo (0 : ℝ) y := by
          have hk' : E x - (k : ℝ) = u := by linarith
          exact ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
        have hfl : ⌊F x⌋ = k :=
          Int.floor_eq_iff.mpr ⟨by linarith [hFx_k.1], by linarith [hFx_k.2, hy1]⟩
        have hlr : liftRep F x ∈ Set.Ioo (0 : ℝ) y := by
          rwa [liftRep_def, Int.fract, hfl]
        exact ⟨x, ⟨hlr, hx_Ico⟩, hx_coe⟩
      have hvol_ge : ENNReal.ofReal (y - 2 * δ) ≤ ENNReal.ofReal (outerHomeo F y) := by
        calc ENNReal.ofReal (y - 2 * δ)
            = ENNReal.ofReal ((y - δ) - δ) := by ring_nf
          _ = volume (Set.Ioo δ (y - δ)) := (Real.volume_Ioo).symm
          _ = volume V := (measure_coe_image_Ico measurableSet_Ioo hV_sub_Ico).symm
          _ = volume (e.1 ⁻¹' V) := (e.2.measure_preimage hV_meas.nullMeasurableSet).symm
          _ ≤ volume (((↑) : ℝ → UnitAddCircle) '' A) := measure_mono hpre_sub
          _ = volume A := measure_coe_image_Ico hA_meas hA_sub
          _ = ENNReal.ofReal (outerHomeo F y) := hoh_eq.symm
      exact (ENNReal.ofReal_le_ofReal_iff (by
        rw [outerHomeo_of_mem_Ioo F hy0 hy1]; exact ENNReal.toReal_nonneg)).mp hvol_ge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantitative form of Lemma `l:5`: for every `e : CircleLMP` and `ε > 0`, there exists
`g : CircleLMP` with `InC0LMP g.1` and `dist g e < ε`. -/
theorem exists_inC0LMP_dist_lt (e : CircleLMP) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CircleLMP, InC0LMP g.1 ∧ dist g e < ε := by
  let E : ℝ → ℝ := circleMapLift e.1
  have hE : IsCircleMapLift E e.1 := isCircleMapLift_circleMapLift e.1.continuous
  have hE_onto : IsOntoCircleLift E :=
    isOntoCircleLift_iff.mpr ⟨e.1, hE, surjective_of_measurePreserving_circleMap e⟩
  let δ : ℝ := ε / 4
  have hδ0 : 0 < δ := by positivity
  obtain ⟨F, hF0, hFE, _⟩ := dense_inTildeF0 E hE_onto δ hδ0
  have hF_lmp : IsCircleLMPLift (hCompLift F) := hF0.isCircleLMPLift_hCompLift
  obtain ⟨g, hg_lift⟩ := isCircleLMPLift_iff.mp hF_lmp
  have hG_bound : ∀ x : ℝ, |hCompLift F x - E x| < 3 * δ := fun x ↦ by
    have hoh := abs_outerHomeo_sub_id_le_of_lift_dist hE
      (isPiecewiseAffineLift_iff.mp (inTildeF0_iff.mp hF0).2.1).1 hδ0
      (fun t ↦ by rw [abs_sub_comm]; exact hFE t) (Ico_subset_Icc_self (liftRep_mem_Ico F x))
    have hGF : hCompLift F x - F x = outerHomeo F (liftRep F x) - liftRep F x := by
      have hFx : F x = liftRep F x + (⌊F x⌋ : ℝ) := by rw [liftRep_def, Int.fract_add_floor]
      rw [hCompLift_eq F x]; linarith
    have h1 : |hCompLift F x - F x| ≤ 2 * δ := hGF ▸ hoh
    have h2 : |F x - E x| < δ := by rw [abs_sub_comm]; exact hFE x
    linarith [abs_sub_le (hCompLift F x) (F x) (E x)]
  have hdist_le : dist g e ≤ 3 * δ := by
    change dist g.1 e.1 ≤ 3 * δ
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [← hg_lift.semiconj x, ← hE.semiconj x]
    exact (UnitAddCircle.dist_coe_le_abs_add_int_sub (hCompLift F x) (E x) 0).trans (by
      simpa only [Int.cast_zero, add_zero] using (hG_bound x).le)
  refine ⟨g, ⟨hCompLift F, ⟨F, hF0, rfl⟩, hg_lift⟩, hdist_le.trans_lt ?_⟩
  dsimp only [δ]
  linarith

/-- **Lemma `l:5`**: $C_{\tilde\lambda,0}(\mathbb{S}^1)$ is dense in
$C_{\tilde\lambda}(\mathbb{S}^1)$. -/
theorem dense_inC0LMP : Dense {g : CircleLMP | InC0LMP g.1} :=
  Metric.dense_iff.mpr fun e _ hr ↦
    let ⟨g, hg_in, hg_dist⟩ := exists_inC0LMP_dist_lt e hr
    ⟨g, hg_dist, hg_in⟩

end C0LMPAndDensity

end Papers.arxiv_2104_03999
