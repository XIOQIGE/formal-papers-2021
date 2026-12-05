module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Shchepin, Evgeny Mychka, "On lower
   estimations of square-linear ratio for plane Peano curves", arXiv:2103.02478,
   https://arxiv.org/abs/2103.02478. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_02478.Preliminaries
public import Papers.arxiv_2103_02478.SierpinskiKnopp

/-!
# Benchmark Peano Curves, Sharp $\mathrm{SLR} = 4$ Examples, and Hypothesis Witnesses

This module connects the Sierpiński–Knopp space-filling curves to the plane geometry,
`squareLinearRatio`, and passage-moment functionals of `Preliminaries`, establishing in Lean with
standard axioms:

1. Exact evaluation $\mathrm{SLR} = 4$ and unit-square surjectivity for both the closed
   Sierpiński–Knopp loop and its $15/16$-shifted closed variant starting and ending at $(1/2, 0)$.
2. Exact first and last passage moments of both `sierpinskiKnoppSquareLoop` and
   `sierpinskiKnoppShiftedLoop` at all four unit-square corners $(0, 0)$, $(0, 1)$, $(1, 1)$,
   $(1, 0)$ and at $(1/2, 0)$, demonstrating sharpness of the unclosed-curve hypothesis for
   vertex-circulation bounds and of the opposite-sides endpoint hypothesis.
3. Construction of an explicit continuous Peano curve `oppositeSidesPeanoCurve` mapping $[0, 1]$
   surjectively onto $[0, 1]^2$ whose endpoints $(0, 0)$ and $(1, 0)$ lie on opposite vertical sides
   of the unit square, witnessing joint intended-domain consistency of all hypotheses for
   opposite-sides Peano curves.

## Main declarations

* `Papers.«arxiv-2103.02478».image_sierpinskiKnoppSquareLoop_eq_unitSquare`,
  `Papers.«arxiv-2103.02478».squareLinearRatio_sierpinskiKnoppSquareLoop`: surjectivity onto
  `unitSquare` and exact evaluation `squareLinearRatio sierpinskiKnoppSquareLoop = 4`.
* `Papers.«arxiv-2103.02478».image_sierpinskiKnoppShiftedLoop_eq_unitSquare`,
  `Papers.«arxiv-2103.02478».squareLinearRatio_sierpinskiKnoppShiftedLoop`: surjectivity onto
  `unitSquare` and exact evaluation `squareLinearRatio sierpinskiKnoppShiftedLoop = 4`.
* `Papers.«arxiv-2103.02478».firstMoment_sierpinskiKnoppShiftedLoop_pt_zero_zero` through
  `Papers.«arxiv-2103.02478».lastMoment_sierpinskiKnoppShiftedLoop_pt_half_zero`: exact first and
  last passage moments of `sierpinskiKnoppShiftedLoop` (and of `sierpinskiKnoppSquareLoop`).
* `Papers.«arxiv-2103.02478».oppositeSidesPeanoCurve`,
  `Papers.«arxiv-2103.02478».continuous_oppositeSidesPeanoCurve`,
  `Papers.«arxiv-2103.02478».image_oppositeSidesPeanoCurve_Icc`,
  `Papers.«arxiv-2103.02478».areOppositeSides_oppositeSidesPeanoCurve`: explicit continuous
  unit-square Peano curve with endpoints on opposite sides.

## Source correspondence

* Introductory benchmark $\kappa \le 4$ (`\eqref{sq-lin1}`, citing `[Sch2020]`):
  `squareLinearRatio_sierpinskiKnoppSquareLoop`, `image_sierpinskiKnoppSquareLoop_eq_unitSquare`.
* Sharpness of the unclosed-curve hypothesis in `\label{circulate}` and of the opposite-sides
  endpoint hypothesis in `\label{dif-side}`, and intended-domain witness for `\label{dif-side}`:
  `sierpinskiKnoppSquareLoop` and `sierpinskiKnoppShiftedLoop` passage-moment evaluations, and
  `oppositeSidesPeanoCurve`.

## Formalization notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2103_02478

/-! ### Exact square-linear ratio $= 4$ for the closed Sierpiński–Knopp unit-square loops -/

private lemma ofReal_le_squareLinearRatio_of_pair {f : ℝ → Plane} {t₁ t₂ c : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : t₁ < t₂)
    (hc : 0 < c) (heq : ‖f t₂ - f t₁‖ ^ 2 = c * (t₂ - t₁)) :
    ENNReal.ofReal c ≤ squareLinearRatio f := by
  by_contra! hlt_slr
  have hne_top : squareLinearRatio f ≠ ⊤ := hlt_slr.ne_top
  set κ : ℝ := (squareLinearRatio f).toReal with hκ_def
  have hκ_nn : 0 ≤ κ := ENNReal.toReal_nonneg
  have hof : ENNReal.ofReal κ = squareLinearRatio f := ENNReal.ofReal_toReal hne_top
  have hκ_lt : κ < c := (ENNReal.ofReal_lt_ofReal_iff hc).mp (hof.symm ▸ hlt_slr)
  have hbound := (squareLinearRatio_le_ofReal_iff hκ_nn).mp hof.ge ht₁ ht₂ hlt
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
  nlinarith

/-- `sierpinskiKnoppSquareLoop` maps `[0, 1]` surjectively onto `unitSquare`. -/
theorem image_sierpinskiKnoppSquareLoop_eq_unitSquare :
    sierpinskiKnoppSquareLoop '' Set.Icc (0 : ℝ) 1 = unitSquare := by
  rw [unitSquare_def, image_sierpinskiKnoppSquareLoop_Icc]

/-- `sierpinskiKnoppShiftedLoop` maps `[0, 1]` surjectively onto `unitSquare`. -/
theorem image_sierpinskiKnoppShiftedLoop_eq_unitSquare :
    sierpinskiKnoppShiftedLoop '' Set.Icc (0 : ℝ) 1 = unitSquare := by
  rw [unitSquare_def, image_sierpinskiKnoppShiftedLoop_Icc]

/-- The closed Sierpiński–Knopp unit-square Peano loop has exact square-linear ratio `4` on
`[0, 1]`. -/
theorem squareLinearRatio_sierpinskiKnoppSquareLoop :
    squareLinearRatio sierpinskiKnoppSquareLoop = 4 := by
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  rw [← h4]
  apply le_antisymm
  · rw [squareLinearRatio_le_ofReal_iff (by norm_num)]
    intro t₁ _ t₂ _ hlt
    have hb := norm_sierpinskiKnoppSquareLoop_sub_sq_le t₂ t₁
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hb
  · refine ofReal_le_squareLinearRatio_of_pair (t₁ := 0) (t₂ := 1 / 2)
      ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_
    have h := norm_sierpinskiKnoppSquareLoop_half_sub_zero_sq
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 0)] at h

/-- The `15/16`-shifted closed Sierpiński–Knopp unit-square Peano curve has exact square-linear
ratio `4` on `[0, 1]`. -/
theorem squareLinearRatio_sierpinskiKnoppShiftedLoop :
    squareLinearRatio sierpinskiKnoppShiftedLoop = 4 := by
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  rw [← h4]
  apply le_antisymm
  · rw [squareLinearRatio_le_ofReal_iff (by norm_num)]
    intro t₁ _ t₂ _ hlt
    have hb := norm_sierpinskiKnoppShiftedLoop_sub_sq_le t₂ t₁
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hb
  · refine ofReal_le_squareLinearRatio_of_pair (t₁ := 1 / 16) (t₂ := 9 / 16)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_
    have h00 : sierpinskiKnoppShiftedLoop (1 / 16) = pt 0 0 := by
      rw [pt_def]
      exact (sierpinskiKnoppShiftedLoop_eq_zero_zero_iff ⟨by norm_num, by norm_num⟩).mpr rfl
    have h11 : sierpinskiKnoppShiftedLoop (9 / 16) = pt 1 1 := by
      rw [pt_def]
      exact (sierpinskiKnoppShiftedLoop_eq_one_one_iff ⟨by norm_num, by norm_num⟩).mpr rfl
    rw [h11, h00, norm_sq_pt_sub_pt]
    norm_num

/-! ### Exact passage moments of `sierpinskiKnoppSquareLoop` and `sierpinskiKnoppShiftedLoop` -/

private lemma moments_eq_of_unique_preimage {f : ℝ → Plane} {V : Plane} {t₀ : ℝ}
    (hf : Continuous f) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (huniq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (f t = V ↔ t = t₀)) :
    firstMoment f V = t₀ ∧ lastMoment f V = t₀ := by
  have hV : V ∈ f '' Set.Icc (0 : ℝ) 1 := ⟨t₀, ht₀, (huniq ht₀).mpr rfl⟩
  exact ⟨(huniq (firstMoment_mem_Icc hf.continuousOn hV)).mp
      (apply_firstMoment hf.continuousOn hV),
    (huniq (lastMoment_mem_Icc hf.continuousOn hV)).mp
      (apply_lastMoment hf.continuousOn hV)⟩

private lemma moments_zero_one_of_endpoints {f : ℝ → Plane} {V : Plane}
    (hf : Continuous f) (h0 : f 0 = V) (h1 : f 1 = V) :
    firstMoment f V = 0 ∧ lastMoment f V = 1 := by
  have hmem : V ∈ f '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  exact ⟨le_antisymm (firstMoment_le_of_eq ⟨le_rfl, zero_le_one⟩ h0)
      (firstMoment_mem_Icc hf.continuousOn hmem).1,
    le_antisymm (lastMoment_mem_Icc hf.continuousOn hmem).2
      (le_lastMoment_of_eq ⟨zero_le_one, le_rfl⟩ h1)⟩

/-- First passage moment of `sierpinskiKnoppSquareLoop` through `(0, 0)` is `0`. -/
theorem firstMoment_sierpinskiKnoppSquareLoop_pt_zero_zero :
    firstMoment sierpinskiKnoppSquareLoop (pt 0 0) = 0 :=
  (moments_zero_one_of_endpoints continuous_sierpinskiKnoppSquareLoop
    (by rw [pt_def, sierpinskiKnoppSquareLoop_zero])
    (by rw [pt_def, sierpinskiKnoppSquareLoop_one])).1

/-- Last passage moment of `sierpinskiKnoppSquareLoop` through `(0, 0)` is `1`. -/
theorem lastMoment_sierpinskiKnoppSquareLoop_pt_zero_zero :
    lastMoment sierpinskiKnoppSquareLoop (pt 0 0) = 1 :=
  (moments_zero_one_of_endpoints continuous_sierpinskiKnoppSquareLoop
    (by rw [pt_def, sierpinskiKnoppSquareLoop_zero])
    (by rw [pt_def, sierpinskiKnoppSquareLoop_one])).2

/-- First passage moment of `sierpinskiKnoppSquareLoop` through `(0, 1)` is `1 / 4`. -/
theorem firstMoment_sierpinskiKnoppSquareLoop_pt_zero_one :
    firstMoment sierpinskiKnoppSquareLoop (pt 0 1) = 1 / 4 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 1).symm ▸ sierpinskiKnoppSquareLoop_eq_zero_one_iff ht).1

/-- Last passage moment of `sierpinskiKnoppSquareLoop` through `(0, 1)` is `1 / 4`. -/
theorem lastMoment_sierpinskiKnoppSquareLoop_pt_zero_one :
    lastMoment sierpinskiKnoppSquareLoop (pt 0 1) = 1 / 4 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 1).symm ▸ sierpinskiKnoppSquareLoop_eq_zero_one_iff ht).2

/-- First passage moment of `sierpinskiKnoppSquareLoop` through `(1, 1)` is `1 / 2`. -/
theorem firstMoment_sierpinskiKnoppSquareLoop_pt_one_one :
    firstMoment sierpinskiKnoppSquareLoop (pt 1 1) = 1 / 2 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 1).symm ▸ sierpinskiKnoppSquareLoop_eq_one_one_iff ht).1

/-- Last passage moment of `sierpinskiKnoppSquareLoop` through `(1, 1)` is `1 / 2`. -/
theorem lastMoment_sierpinskiKnoppSquareLoop_pt_one_one :
    lastMoment sierpinskiKnoppSquareLoop (pt 1 1) = 1 / 2 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 1).symm ▸ sierpinskiKnoppSquareLoop_eq_one_one_iff ht).2

/-- First passage moment of `sierpinskiKnoppSquareLoop` through `(1, 0)` is `3 / 4`. -/
theorem firstMoment_sierpinskiKnoppSquareLoop_pt_one_zero :
    firstMoment sierpinskiKnoppSquareLoop (pt 1 0) = 3 / 4 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 0).symm ▸ sierpinskiKnoppSquareLoop_eq_one_zero_iff ht).1

/-- Last passage moment of `sierpinskiKnoppSquareLoop` through `(1, 0)` is `3 / 4`. -/
theorem lastMoment_sierpinskiKnoppSquareLoop_pt_one_zero :
    lastMoment sierpinskiKnoppSquareLoop (pt 1 0) = 3 / 4 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppSquareLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 0).symm ▸ sierpinskiKnoppSquareLoop_eq_one_zero_iff ht).2

/-- First passage moment of `sierpinskiKnoppShiftedLoop` through `(0, 0)` is `1 / 16`. -/
theorem firstMoment_sierpinskiKnoppShiftedLoop_pt_zero_zero :
    firstMoment sierpinskiKnoppShiftedLoop (pt 0 0) = 1 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 0).symm ▸ sierpinskiKnoppShiftedLoop_eq_zero_zero_iff ht).1

/-- Last passage moment of `sierpinskiKnoppShiftedLoop` through `(0, 0)` is `1 / 16`. -/
theorem lastMoment_sierpinskiKnoppShiftedLoop_pt_zero_zero :
    lastMoment sierpinskiKnoppShiftedLoop (pt 0 0) = 1 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 0).symm ▸ sierpinskiKnoppShiftedLoop_eq_zero_zero_iff ht).2

/-- First passage moment of `sierpinskiKnoppShiftedLoop` through `(0, 1)` is `5 / 16`. -/
theorem firstMoment_sierpinskiKnoppShiftedLoop_pt_zero_one :
    firstMoment sierpinskiKnoppShiftedLoop (pt 0 1) = 5 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 1).symm ▸ sierpinskiKnoppShiftedLoop_eq_zero_one_iff ht).1

/-- Last passage moment of `sierpinskiKnoppShiftedLoop` through `(0, 1)` is `5 / 16`. -/
theorem lastMoment_sierpinskiKnoppShiftedLoop_pt_zero_one :
    lastMoment sierpinskiKnoppShiftedLoop (pt 0 1) = 5 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 0 1).symm ▸ sierpinskiKnoppShiftedLoop_eq_zero_one_iff ht).2

/-- First passage moment of `sierpinskiKnoppShiftedLoop` through `(1, 1)` is `9 / 16`. -/
theorem firstMoment_sierpinskiKnoppShiftedLoop_pt_one_one :
    firstMoment sierpinskiKnoppShiftedLoop (pt 1 1) = 9 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 1).symm ▸ sierpinskiKnoppShiftedLoop_eq_one_one_iff ht).1

/-- Last passage moment of `sierpinskiKnoppShiftedLoop` through `(1, 1)` is `9 / 16`. -/
theorem lastMoment_sierpinskiKnoppShiftedLoop_pt_one_one :
    lastMoment sierpinskiKnoppShiftedLoop (pt 1 1) = 9 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 1).symm ▸ sierpinskiKnoppShiftedLoop_eq_one_one_iff ht).2

/-- First passage moment of `sierpinskiKnoppShiftedLoop` through `(1, 0)` is `13 / 16`. -/
theorem firstMoment_sierpinskiKnoppShiftedLoop_pt_one_zero :
    firstMoment sierpinskiKnoppShiftedLoop (pt 1 0) = 13 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 0).symm ▸ sierpinskiKnoppShiftedLoop_eq_one_zero_iff ht).1

/-- Last passage moment of `sierpinskiKnoppShiftedLoop` through `(1, 0)` is `13 / 16`. -/
theorem lastMoment_sierpinskiKnoppShiftedLoop_pt_one_zero :
    lastMoment sierpinskiKnoppShiftedLoop (pt 1 0) = 13 / 16 :=
  (moments_eq_of_unique_preimage continuous_sierpinskiKnoppShiftedLoop ⟨by norm_num, by norm_num⟩
    fun ht ↦ (pt_def 1 0).symm ▸ sierpinskiKnoppShiftedLoop_eq_one_zero_iff ht).2

/-- First passage moment of `sierpinskiKnoppShiftedLoop` through its starting point `(1/2, 0)` is
`0`. -/
theorem firstMoment_sierpinskiKnoppShiftedLoop_pt_half_zero :
    firstMoment sierpinskiKnoppShiftedLoop (pt (1 / 2) 0) = 0 :=
  (moments_zero_one_of_endpoints continuous_sierpinskiKnoppShiftedLoop
    (by rw [pt_def, sierpinskiKnoppShiftedLoop_zero])
    (by rw [pt_def, sierpinskiKnoppShiftedLoop_one])).1

/-- Last passage moment of `sierpinskiKnoppShiftedLoop` through its terminal point `(1/2, 0)` is
`1`. -/
theorem lastMoment_sierpinskiKnoppShiftedLoop_pt_half_zero :
    lastMoment sierpinskiKnoppShiftedLoop (pt (1 / 2) 0) = 1 :=
  (moments_zero_one_of_endpoints continuous_sierpinskiKnoppShiftedLoop
    (by rw [pt_def, sierpinskiKnoppShiftedLoop_zero])
    (by rw [pt_def, sierpinskiKnoppShiftedLoop_one])).2

/-! ### Explicit Peano curve with endpoints on opposite sides of the unit square -/

/-- Explicit continuous unit-square Peano curve traversing `sierpinskiKnoppSquareLoop` on `[0, 1/2]`
and the bottom edge `[0, 1] × {0}` on `[1/2, 1]`, starting at `(0, 0) ∈ leftSide` and ending at
`(1, 0) ∈ rightSide`. -/
noncomputable def oppositeSidesPeanoCurve (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then sierpinskiKnoppSquareLoop (2 * t) else pt (2 * t - 1) 0

/-- Pointwise unfolding equation for `oppositeSidesPeanoCurve`. -/
theorem oppositeSidesPeanoCurve_def (t : ℝ) :
    oppositeSidesPeanoCurve t =
      if t ≤ 1 / 2 then sierpinskiKnoppSquareLoop (2 * t) else pt (2 * t - 1) 0 := by
  rfl

/-- `oppositeSidesPeanoCurve` is continuous on `ℝ`. -/
theorem continuous_oppositeSidesPeanoCurve : Continuous oppositeSidesPeanoCurve := by
  have hseg : Continuous (fun t : ℝ ↦ pt (2 * t - 1) 0) := by
    have heq : (fun t : ℝ ↦ pt (2 * t - 1) 0) =
        fun t : ℝ ↦ (!₂[2 * t - 1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t
      exact pt_def _ _
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun a : ℝ ↦ 2 * a - 1)
      exact (continuous_const.mul continuous_id).sub continuous_const
    · exact continuous_const
  refine Continuous.if_le
    (continuous_sierpinskiKnoppSquareLoop.comp (continuous_const.mul continuous_id))
    hseg continuous_id continuous_const ?_
  intro t ht
  subst ht
  rw [pt_def]
  norm_num

/-- `oppositeSidesPeanoCurve` maps `[0, 1]` surjectively onto `unitSquare`. -/
theorem image_oppositeSidesPeanoCurve_Icc :
    oppositeSidesPeanoCurve '' Set.Icc (0 : ℝ) 1 = unitSquare := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [oppositeSidesPeanoCurve_def]
    split_ifs with h
    · exact mem_unitSquare_iff.mpr (sierpinskiKnoppSquareLoop_mem_unitSquare (2 * t))
    · rw [mem_unitSquare_iff, pt_apply_zero, pt_apply_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
  · intro p hp
    rw [← image_sierpinskiKnoppSquareLoop_eq_unitSquare] at hp
    rcases hp with ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨u / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [oppositeSidesPeanoCurve_def]
    split_ifs with h
    · exact congrArg sierpinskiKnoppSquareLoop (by ring)
    · linarith

/-- The endpoints `oppositeSidesPeanoCurve 0 = (0, 0)` and `oppositeSidesPeanoCurve 1 = (1, 0)`
belong to opposite vertical sides (`leftSide` and `rightSide`) of `unitSquare`. -/
theorem areOppositeSides_oppositeSidesPeanoCurve :
    AreOppositeSides (oppositeSidesPeanoCurve 0) (oppositeSidesPeanoCurve 1) := by
  have h0 : oppositeSidesPeanoCurve 0 = pt 0 0 := by
    rw [oppositeSidesPeanoCurve_def]
    norm_num
    rw [pt_def]
  have h1 : oppositeSidesPeanoCurve 1 = pt 1 0 := by
    rw [oppositeSidesPeanoCurve_def]
    norm_num
  rw [h0, h1, areOppositeSides_def]
  refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
  · rw [mem_leftSide_iff, mem_unitSquare_iff, pt_apply_zero, pt_apply_one]
    exact ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  · rw [mem_rightSide_iff, mem_unitSquare_iff, pt_apply_zero, pt_apply_one]
    exact ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩

end Papers.arxiv_2103_02478
