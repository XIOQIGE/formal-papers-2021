module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Simultaneous Joint Lower and Upper Record Times, Values, and Density Kernels

Foundations for simultaneous strong lower and upper record times and values of `Y : ℕ → ℝ` (`Y 0`
is the initial observation and index `k : ℕ` is the `(k + 1)`-st record): `ℕ∞`-valued record times
and values, measurability, record-time orderings and milestone-and-gap equivalences for `n = 2` and
`n = 3`, `strictCdf`, continuous and discrete joint record kernels, and rational factorizations.

## Main declarations

- `upperNextIndices`, `upperRecordTime`, `lowerNextIndices`, `lowerRecordTime`,
  `upperRecordVal`, `lowerRecordVal`, `jointRecordVec2`, `jointRecordVec3`,
  `simultaneousRecordVec`.
- `recordTimeOrder3`, `recordTimeAtOrder3`, `card_powersetCard_two_mul_fin`,
  `card_powersetCard_two_mul_fin_one`, `card_powersetCard_two_mul_fin_two`.
- `strictCdf`, `continuousJointRecordPDF2`, `continuousRecordKernel3Term`,
  `continuousRecordKernel3`, `continuousJointRecordPDF3`, `one_div_one_sub_add_one_div`,
  `continuousRecordKernel3_eq_inv_prod`.
- `discreteJointRecordPMF2`, `discreteRecordKernel3Term`, `discreteRecordKernel3`,
  `discreteJointRecordPMF3`, `discreteRecordKernel3_eq_inv_prod`.

## Source correspondence

- Section 1 and Conclusions: `upperNextIndices`, `upperRecordTime`,
  `lowerNextIndices`, `lowerRecordTime`, `upperRecordVal`, `lowerRecordVal`, `jointRecordVec2`,
  `jointRecordVec3`, `simultaneousRecordVec`, `card_powersetCard_two_mul_fin`.
- Propositions 1–2: `continuousJointRecordPDF2`,
  `one_div_one_sub_add_one_div`, `upperRecordTime_one_and_lowerRecordTime_one_lt_top_iff`,
  `upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff`,
  `lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff`, `recordTimeOrder3`,
  `recordTimeAtOrder3`, `continuousRecordKernel3Term`, `continuousRecordKernel3`,
  `continuousJointRecordPDF3`, `continuousRecordKernel3_eq_inv_prod`.
- Propositions 3–4: `strictCdf`, `discreteJointRecordPMF2`,
  `discreteRecordKernel3Term`, `discreteRecordKernel3`, `discreteJointRecordPMF3`,
  `discreteRecordKernel3_eq_inv_prod`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 1. Strong Upper and Lower Record Sets, Times, Values, and Measurability -/

section RecordTimesAndValues
private lemma sInf_natCast_image_eq_top_iff (s : Set ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' s) = ⊤ ↔ s = ∅ := by
  refine ⟨fun htop ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne; obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact ENat.natCast_ne_top m (top_le_iff.mp (htop ▸ sInf_le ⟨m, hm, rfl⟩))
private lemma sInf_natCast_image_eq_coe_iff (s : Set ℕ) (j : ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' s) = (j : ℕ∞) ↔ j ∈ s ∧ ∀ r ∈ s, j ≤ r := by
  by_cases hs : s.Nonempty
  · rw [sInf_image, ← ENat.natCast_sInf hs, Nat.cast_inj]
    exact ⟨by rintro rfl; exact ⟨Nat.sInf_mem hs, fun r hr ↦ Nat.sInf_le hr⟩,
      fun ⟨hjs, hle⟩ ↦ le_antisymm (Nat.sInf_le hjs) (le_csInf hs hle)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hs; subst hs; simp

/-- Candidate indices strictly exceeding `t : ℕ∞` at which `Y` sets a new strict upper record. -/
def upperNextIndices (Y : ℕ → ℝ) (t : ℕ∞) : Set ℕ :=
  match t with | ⊤ => ∅ | (m : ℕ) => {j : ℕ | m < j ∧ Y m < Y j}
theorem upperNextIndices_def (Y : ℕ → ℝ) (t : ℕ∞) :
    upperNextIndices Y t = match t with | ⊤ => ∅ | (m : ℕ) => {j : ℕ | m < j ∧ Y m < Y j} := (rfl)
@[simp, grind =] theorem upperNextIndices_top (Y : ℕ → ℝ) : upperNextIndices Y ⊤ = ∅ := (rfl)
@[simp, grind =] theorem upperNextIndices_natCast (Y : ℕ → ℝ) (m : ℕ) :
    upperNextIndices Y (m : ℕ∞) = {j : ℕ | m < j ∧ Y m < Y j} := (rfl)
@[grind =] theorem mem_upperNextIndices_natCast {Y : ℕ → ℝ} {m j : ℕ} :
    j ∈ upperNextIndices Y (m : ℕ∞) ↔ m < j ∧ Y m < Y j := Iff.rfl
/-- Zero-indexed `ℕ∞`-valued strong upper record times of `Y : ℕ → ℝ`. -/
def upperRecordTime (Y : ℕ → ℝ) : ℕ → ℕ∞
  | 0 => 0 | k + 1 => sInf ((Nat.cast : ℕ → ℕ∞) '' upperNextIndices Y (upperRecordTime Y k))
@[simp, grind =] theorem upperRecordTime_zero (Y : ℕ → ℝ) : upperRecordTime Y 0 = 0 := (rfl)
theorem upperRecordTime_succ (Y : ℕ → ℝ) (k : ℕ) : upperRecordTime Y (k + 1) =
    sInf ((Nat.cast : ℕ → ℕ∞) '' upperNextIndices Y (upperRecordTime Y k)) := (rfl)
/-- Candidate indices strictly exceeding `t : ℕ∞` at which `Y` sets a new strict lower record. -/
def lowerNextIndices (Y : ℕ → ℝ) (t : ℕ∞) : Set ℕ :=
  match t with | ⊤ => ∅ | (m : ℕ) => {j : ℕ | m < j ∧ Y j < Y m}
theorem lowerNextIndices_def (Y : ℕ → ℝ) (t : ℕ∞) :
    lowerNextIndices Y t = match t with | ⊤ => ∅ | (m : ℕ) => {j : ℕ | m < j ∧ Y j < Y m} := (rfl)
@[simp, grind =] theorem lowerNextIndices_top (Y : ℕ → ℝ) : lowerNextIndices Y ⊤ = ∅ := (rfl)
@[simp, grind =] theorem lowerNextIndices_natCast (Y : ℕ → ℝ) (m : ℕ) :
    lowerNextIndices Y (m : ℕ∞) = {j : ℕ | m < j ∧ Y j < Y m} := (rfl)
@[grind =] theorem mem_lowerNextIndices_natCast {Y : ℕ → ℝ} {m j : ℕ} :
    j ∈ lowerNextIndices Y (m : ℕ∞) ↔ m < j ∧ Y j < Y m := Iff.rfl
/-- Zero-indexed `ℕ∞`-valued strong lower record times of `Y : ℕ → ℝ`. -/
def lowerRecordTime (Y : ℕ → ℝ) : ℕ → ℕ∞
  | 0 => 0 | k + 1 => sInf ((Nat.cast : ℕ → ℕ∞) '' lowerNextIndices Y (lowerRecordTime Y k))
@[simp, grind =] theorem lowerRecordTime_zero (Y : ℕ → ℝ) : lowerRecordTime Y 0 = 0 := (rfl)
theorem lowerRecordTime_succ (Y : ℕ → ℝ) (k : ℕ) : lowerRecordTime Y (k + 1) =
    sInf ((Nat.cast : ℕ → ℕ∞) '' lowerNextIndices Y (lowerRecordTime Y k)) := (rfl)

/-- Duality between lower and upper candidate record sets under pointwise negation of `Y`. -/
theorem lowerNextIndices_eq_upperNextIndices_neg (Y : ℕ → ℝ) (t : ℕ∞) :
    lowerNextIndices Y t = upperNextIndices (fun n ↦ -Y n) t := by
  cases t with | top => rfl | coe m => ext j; simp [neg_lt_neg_iff]
/-- Duality between strong lower and upper record times under pointwise negation of `Y`. -/
theorem lowerRecordTime_eq_upperRecordTime_neg (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordTime Y k = upperRecordTime (fun n ↦ -Y n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lowerRecordTime_succ, upperRecordTime_succ, ih, lowerNextIndices_eq_upperNextIndices_neg]
private lemma lowerRecordTime_neg (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordTime (fun n ↦ -Y n) k = upperRecordTime Y k := by
  rw [lowerRecordTime_eq_upperRecordTime_neg]; congr 1; ext n; exact neg_neg (Y n)
theorem upperRecordTime_succ_eq_top_iff (Y : ℕ → ℝ) (k : ℕ) :
    upperRecordTime Y (k + 1) = ⊤ ↔ upperRecordTime Y k = ⊤ ∨
      ∃ m : ℕ, upperRecordTime Y k = (m : ℕ∞) ∧ ∀ j, m < j → Y j ≤ Y m := by
  rw [upperRecordTime_succ, sInf_natCast_image_eq_top_iff]
  cases upperRecordTime Y k with
  | top => simp
  | coe m =>
    simp only [upperNextIndices_natCast, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_and, not_lt, ENat.natCast_ne_top, Nat.cast_inj, false_or]
    exact ⟨fun h ↦ ⟨m, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
theorem lowerRecordTime_succ_eq_top_iff (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordTime Y (k + 1) = ⊤ ↔ lowerRecordTime Y k = ⊤ ∨
      ∃ m : ℕ, lowerRecordTime Y k = (m : ℕ∞) ∧ ∀ j, m < j → Y m ≤ Y j := by
  simp [lowerRecordTime_eq_upperRecordTime_neg, upperRecordTime_succ_eq_top_iff]
theorem upperRecordTime_succ_eq_coe_iff (Y : ℕ → ℝ) (k j : ℕ) :
    upperRecordTime Y (k + 1) = (j : ℕ∞) ↔ ∃ m : ℕ, upperRecordTime Y k = (m : ℕ∞) ∧
      m < j ∧ Y m < Y j ∧ ∀ r, m < r → r < j → Y r ≤ Y m := by
  rw [upperRecordTime_succ, sInf_natCast_image_eq_coe_iff]
  cases upperRecordTime Y k with
  | top => simp
  | coe m =>
    simp only [mem_upperNextIndices_natCast, Nat.cast_inj]
    refine ⟨fun ⟨⟨hmj, hlt⟩, hmin⟩ ↦ ⟨m, rfl, hmj, hlt, fun r hmr hrj ↦ ?_⟩, ?_⟩
    · by_contra! hy; exact not_le_of_gt hrj (hmin r ⟨hmr, hy⟩)
    · rintro ⟨_, rfl, hmj, hlt, hle⟩; refine ⟨⟨hmj, hlt⟩, fun r ⟨hmr, hy⟩ ↦ ?_⟩
      by_contra! hrj; exact not_le_of_gt hy (hle r hmr hrj)
theorem lowerRecordTime_succ_eq_coe_iff (Y : ℕ → ℝ) (k j : ℕ) :
    lowerRecordTime Y (k + 1) = (j : ℕ∞) ↔ ∃ m : ℕ, lowerRecordTime Y k = (m : ℕ∞) ∧
      m < j ∧ Y j < Y m ∧ ∀ r, m < r → r < j → Y m ≤ Y r := by
  simp [lowerRecordTime_eq_upperRecordTime_neg, upperRecordTime_succ_eq_coe_iff]
private lemma upperRecordTime_one_eq_coe_iff (Y : ℕ → ℝ) (j : ℕ) :
    upperRecordTime Y 1 = (j : ℕ∞) ↔ 0 < j ∧ Y 0 < Y j ∧ ∀ r, 0 < r → r < j → Y r ≤ Y 0 := by
  rw [upperRecordTime_succ_eq_coe_iff]; simp only [upperRecordTime_zero]
  exact ⟨by rintro ⟨m, hm, h⟩; cases Nat.cast_injective hm.symm; exact h, fun h ↦ ⟨0, rfl, h⟩⟩
private lemma lowerRecordTime_one_eq_coe_iff (Y : ℕ → ℝ) (j : ℕ) :
    lowerRecordTime Y 1 = (j : ℕ∞) ↔ 0 < j ∧ Y j < Y 0 ∧ ∀ r, 0 < r → r < j → Y 0 ≤ Y r := by
  simp [lowerRecordTime_eq_upperRecordTime_neg, upperRecordTime_one_eq_coe_iff]
/-- Once an upper record time equals `⊤`, all subsequent upper record times equal `⊤`. -/
theorem upperRecordTime_eq_top_of_le {Y : ℕ → ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (htop : upperRecordTime Y k₁ = ⊤) : upperRecordTime Y k₂ = ⊤ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => exact htop | succ d ih => rw [Nat.add_succ, upperRecordTime_succ, ih]; simp
/-- Once a lower record time equals `⊤`, all subsequent lower record times equal `⊤`. -/
theorem lowerRecordTime_eq_top_of_le {Y : ℕ → ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (htop : lowerRecordTime Y k₁ = ⊤) : lowerRecordTime Y k₂ = ⊤ := by
  rw [lowerRecordTime_eq_upperRecordTime_neg] at htop ⊢; exact upperRecordTime_eq_top_of_le hle htop
theorem upperRecordTime_lt_top_of_le {Y : ℕ → ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hlt : upperRecordTime Y k₂ < ⊤) : upperRecordTime Y k₁ < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hlt.ne (upperRecordTime_eq_top_of_le hle htop)
theorem lowerRecordTime_lt_top_of_le {Y : ℕ → ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hlt : lowerRecordTime Y k₂ < ⊤) : lowerRecordTime Y k₁ < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hlt.ne (lowerRecordTime_eq_top_of_le hle htop)
/-- Every finite strong upper record time is strictly smaller than the next upper record time. -/
theorem upperRecordTime_lt_succ_of_lt_top {Y : ℕ → ℝ} {k : ℕ}
    (hk : upperRecordTime Y k < ⊤) : upperRecordTime Y k < upperRecordTime Y (k + 1) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hk.ne; rw [← hm]
  cases h2 : upperRecordTime Y (k + 1) with
  | top => exact ENat.natCast_lt_top m
  | coe j =>
    obtain ⟨m', hm', hmj, -, -⟩ := (upperRecordTime_succ_eq_coe_iff Y k j).mp h2
    cases Nat.cast_injective (hm.trans hm'); exact Nat.cast_lt.mpr hmj
/-- Every finite strong lower record time is strictly smaller than the next lower record time. -/
theorem lowerRecordTime_lt_succ_of_lt_top {Y : ℕ → ℝ} {k : ℕ}
    (hk : lowerRecordTime Y k < ⊤) : lowerRecordTime Y k < lowerRecordTime Y (k + 1) := by
  simp only [lowerRecordTime_eq_upperRecordTime_neg] at hk ⊢
  exact upperRecordTime_lt_succ_of_lt_top hk
/-- The `k`-th strong upper record time is always at least `(k : ℕ∞)`. -/
theorem natCast_le_upperRecordTime (Y : ℕ → ℝ) (k : ℕ) : (k : ℕ∞) ≤ upperRecordTime Y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases hk : upperRecordTime Y k with
    | top => rw [upperRecordTime_eq_top_of_le (Nat.le_succ k) hk]; exact le_top
    | coe m =>
      have hlt : (k : ℕ∞) < upperRecordTime Y (k + 1) :=
        (hk ▸ ih).trans_lt (hk ▸ upperRecordTime_lt_succ_of_lt_top (hk ▸ ENat.natCast_lt_top m))
      cases hk1 : upperRecordTime Y (k + 1) with
      | top => exact le_top
      | coe j => exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp (hk1 ▸ hlt)))
/-- The `k`-th strong lower record time is always at least `(k : ℕ∞)`. -/
theorem natCast_le_lowerRecordTime (Y : ℕ → ℝ) (k : ℕ) : (k : ℕ∞) ≤ lowerRecordTime Y k := by
  rw [lowerRecordTime_eq_upperRecordTime_neg]; exact natCast_le_upperRecordTime _ k
/-- Any finite `(k + 1)`-st strong upper record index is at least `1`. -/
theorem one_le_of_upperRecordTime_succ_eq_coe {Y : ℕ → ℝ} {k m : ℕ}
    (h : upperRecordTime Y (k + 1) = (m : ℕ∞)) : 1 ≤ m := by
  have hkm : k + 1 ≤ m := Nat.cast_le.mp (h ▸ natCast_le_upperRecordTime Y (k + 1)); omega
/-- Any finite `(k + 1)`-st strong lower record index is at least `1`. -/
theorem one_le_of_lowerRecordTime_succ_eq_coe {Y : ℕ → ℝ} {k m : ℕ}
    (h : lowerRecordTime Y (k + 1) = (m : ℕ∞)) : 1 ≤ m := by
  rw [lowerRecordTime_eq_upperRecordTime_neg] at h; exact one_le_of_upperRecordTime_succ_eq_coe h
private lemma isStrictRecord_of_upperRecordTime_eq_coe {Y : ℕ → ℝ} {k m : ℕ}
    (h : upperRecordTime Y k = (m : ℕ∞)) : IsStrictRecord Y m := by
  induction k generalizing m with
  | zero =>
    cases Nat.cast_injective ((upperRecordTime_zero Y).symm.trans h).symm
    exact isStrictRecord_zero Y
  | succ k ih =>
    obtain ⟨p, hp, -, hyp, hmid⟩ := (upperRecordTime_succ_eq_coe_iff Y k m).mp h
    refine (isStrictRecord_iff Y m).mpr fun r hrm ↦ ?_
    rcases lt_trichotomy r p with hrp | rfl | hpr
    · exact ((isStrictRecord_iff Y p).mp (ih hp) r hrp).trans hyp
    · exact hyp
    · exact (hmid r hpr hrm).trans_lt hyp
/-- Agreement of `upperRecordTime Y k` with `(nthRecordTime Y k : ℕ∞)` when infinitely many strict
records exist. -/
theorem upperRecordTime_eq_nthRecordTime {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite) (k : ℕ) :
    upperRecordTime Y k = (nthRecordTime Y k : ℕ∞) := by
  induction k with
  | zero => simp [nthRecordTime_zero]
  | succ k ih =>
    rw [upperRecordTime_succ_eq_coe_iff]
    refine ⟨nthRecordTime Y k, ih, strictMono_nthRecordTime hinf (Nat.lt_succ_self k),
      (isStrictRecord_iff Y _).mp (isStrictRecord_nthRecordTime hinf (k + 1)) _
        (strictMono_nthRecordTime hinf (Nat.lt_succ_self k)), fun r _ hrj ↦ ?_⟩
    suffices ∀ s < nthRecordTime Y (k + 1), Y s ≤ Y (nthRecordTime Y k) from this r hrj
    intro s; induction s using Nat.strong_induction_on with | ind s ihs =>
    intro hsj; rcases lt_trichotomy s (nthRecordTime Y k) with hlt | rfl | hgt
    · exact ((isStrictRecord_iff Y _).mp (isStrictRecord_nthRecordTime hinf k) s hlt).le
    · exact le_rfl
    · by_contra! hys
      obtain ⟨q, hq, -⟩ := existsUnique_nthRecordTime_eq hinf
        ((isStrictRecord_iff Y s).mpr fun q hqs ↦ (ihs q hqs (hqs.trans hsj)).trans_lt hys)
      have h1 : k < q := (strictMono_nthRecordTime hinf).lt_iff_lt.mp (hq ▸ hgt)
      have h2 : q < k + 1 := (strictMono_nthRecordTime hinf).lt_iff_lt.mp (hq ▸ hsj); omega

/-- The `k`-th strong upper record value of `Y : ℕ → ℝ` (`0` when `upperRecordTime Y k = ⊤`). -/
def upperRecordVal (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  match upperRecordTime Y k with | ⊤ => 0 | (m : ℕ) => Y m
theorem upperRecordVal_def (Y : ℕ → ℝ) (k : ℕ) :
    upperRecordVal Y k = match upperRecordTime Y k with | ⊤ => 0 | (m : ℕ) => Y m := (rfl)
@[simp, grind =] theorem upperRecordVal_zero (Y : ℕ → ℝ) : upperRecordVal Y 0 = Y 0 := (rfl)
theorem upperRecordVal_of_eq_coe {Y : ℕ → ℝ} {k m : ℕ}
    (h : upperRecordTime Y k = (m : ℕ∞)) : upperRecordVal Y k = Y m := by rw [upperRecordVal_def, h]
theorem upperRecordVal_of_eq_top {Y : ℕ → ℝ} {k : ℕ}
    (h : upperRecordTime Y k = ⊤) : upperRecordVal Y k = 0 := by rw [upperRecordVal_def, h]; rfl
/-- The `k`-th strong lower record value of `Y : ℕ → ℝ` (`0` when `lowerRecordTime Y k = ⊤`). -/
def lowerRecordVal (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  match lowerRecordTime Y k with | ⊤ => 0 | (m : ℕ) => Y m
theorem lowerRecordVal_def (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordVal Y k = match lowerRecordTime Y k with | ⊤ => 0 | (m : ℕ) => Y m := (rfl)
@[simp, grind =] theorem lowerRecordVal_zero (Y : ℕ → ℝ) : lowerRecordVal Y 0 = Y 0 := (rfl)
theorem lowerRecordVal_of_eq_coe {Y : ℕ → ℝ} {k m : ℕ}
    (h : lowerRecordTime Y k = (m : ℕ∞)) : lowerRecordVal Y k = Y m := by rw [lowerRecordVal_def, h]
theorem lowerRecordVal_of_eq_top {Y : ℕ → ℝ} {k : ℕ}
    (h : lowerRecordTime Y k = ⊤) : lowerRecordVal Y k = 0 := by rw [lowerRecordVal_def, h]; rfl
/-- Negation duality `lowerRecordVal Y k = -upperRecordVal (fun n ↦ -Y n) k`. -/
theorem lowerRecordVal_eq_neg_upperRecordVal_neg (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordVal Y k = -upperRecordVal (fun n ↦ -Y n) k := by
  have hu := (lowerRecordTime_eq_upperRecordTime_neg Y k).symm
  cases ht : lowerRecordTime Y k with
  | top => rw [lowerRecordVal_of_eq_top ht, upperRecordVal_of_eq_top (hu.trans ht), neg_zero]
  | coe m => rw [lowerRecordVal_of_eq_coe ht, upperRecordVal_of_eq_coe (hu.trans ht), neg_neg]
/-- Strict increase of consecutive strong upper record values when finite. -/
theorem upperRecordVal_lt_succ {Y : ℕ → ℝ} {k : ℕ}
    (h : upperRecordTime Y (k + 1) < ⊤) : upperRecordVal Y k < upperRecordVal Y (k + 1) := by
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp h.ne
  obtain ⟨m, hm, -, hy, -⟩ := (upperRecordTime_succ_eq_coe_iff Y k j).mp hj.symm
  rwa [upperRecordVal_of_eq_coe hm, upperRecordVal_of_eq_coe hj.symm]
/-- Every finite `(k + 1)`-st strong upper record value strictly exceeds `Y 0`. -/
theorem initial_lt_upperRecordVal_succ {Y : ℕ → ℝ} {k : ℕ}
    (h : upperRecordTime Y (k + 1) < ⊤) : Y 0 < upperRecordVal Y (k + 1) := by
  induction k with
  | zero => simpa using upperRecordVal_lt_succ h
  | succ k ih =>
    exact (ih (upperRecordTime_lt_top_of_le (Nat.le_succ _) h)).trans (upperRecordVal_lt_succ h)
/-- Strict decrease of consecutive strong lower record values when finite. -/
theorem lowerRecordVal_succ_lt {Y : ℕ → ℝ} {k : ℕ}
    (h : lowerRecordTime Y (k + 1) < ⊤) : lowerRecordVal Y (k + 1) < lowerRecordVal Y k := by
  rw [lowerRecordTime_eq_upperRecordTime_neg] at h
  simpa [lowerRecordVal_eq_neg_upperRecordVal_neg] using upperRecordVal_lt_succ h
/-- Every finite `(k + 1)`-st strong lower record value is strictly smaller than `Y 0`. -/
theorem lowerRecordVal_succ_lt_initial {Y : ℕ → ℝ} {k : ℕ}
    (h : lowerRecordTime Y (k + 1) < ⊤) : lowerRecordVal Y (k + 1) < Y 0 := by
  rw [lowerRecordTime_eq_upperRecordTime_neg] at h
  rw [lowerRecordVal_eq_neg_upperRecordVal_neg]; exact neg_lt.mp (initial_lt_upperRecordVal_succ h)
/-- Five-value strict chain when `upperRecordTime Y 2 < ⊤` and `lowerRecordTime Y 2 < ⊤`. -/
theorem jointRecordVec3_strictChain {Y : ℕ → ℝ}
    (hu : upperRecordTime Y 2 < ⊤) (hl : lowerRecordTime Y 2 < ⊤) :
    lowerRecordVal Y 2 < lowerRecordVal Y 1 ∧ lowerRecordVal Y 1 < Y 0 ∧
      Y 0 < upperRecordVal Y 1 ∧ upperRecordVal Y 1 < upperRecordVal Y 2 :=
  ⟨lowerRecordVal_succ_lt hl,
    lowerRecordVal_succ_lt_initial (lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl),
    initial_lt_upperRecordVal_succ (upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu),
    upperRecordVal_lt_succ hu⟩

/-- Simultaneous joint record triple `(Y 0, lowerRecordVal Y 1, upperRecordVal Y 1)` for `n = 2`. -/
def jointRecordVec2 (Y : ℕ → ℝ) : ℝ × ℝ × ℝ := (Y 0, lowerRecordVal Y 1, upperRecordVal Y 1)
theorem jointRecordVec2_def (Y : ℕ → ℝ) :
    jointRecordVec2 Y = (Y 0, lowerRecordVal Y 1, upperRecordVal Y 1) := (rfl)
@[simp, grind =] theorem jointRecordVec2_fst (Y : ℕ → ℝ) : (jointRecordVec2 Y).1 = Y 0 := (rfl)
@[simp, grind =] theorem jointRecordVec2_snd_fst (Y : ℕ → ℝ) :
    (jointRecordVec2 Y).2.1 = lowerRecordVal Y 1 := (rfl)
@[simp, grind =] theorem jointRecordVec2_snd_snd (Y : ℕ → ℝ) :
    (jointRecordVec2 Y).2.2 = upperRecordVal Y 1 := (rfl)
/-- Simultaneous joint record 5-tuple `(Y 0, Y_{(2)}, Y_{(3)}, Y^{(2)}, Y^{(3)})` for `n = 3`. -/
def jointRecordVec3 (Y : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (Y 0, lowerRecordVal Y 1, lowerRecordVal Y 2, upperRecordVal Y 1, upperRecordVal Y 2)
theorem jointRecordVec3_def (Y : ℕ → ℝ) : jointRecordVec3 Y =
    (Y 0, lowerRecordVal Y 1, lowerRecordVal Y 2, upperRecordVal Y 1, upperRecordVal Y 2) := (rfl)
@[simp, grind =] theorem jointRecordVec3_fst (Y : ℕ → ℝ) : (jointRecordVec3 Y).1 = Y 0 := (rfl)
@[simp, grind =] theorem jointRecordVec3_snd_fst (Y : ℕ → ℝ) :
    (jointRecordVec3 Y).2.1 = lowerRecordVal Y 1 := (rfl)
@[simp, grind =] theorem jointRecordVec3_snd_snd_fst (Y : ℕ → ℝ) :
    (jointRecordVec3 Y).2.2.1 = lowerRecordVal Y 2 := (rfl)
@[simp, grind =] theorem jointRecordVec3_snd_snd_snd_fst (Y : ℕ → ℝ) :
    (jointRecordVec3 Y).2.2.2.1 = upperRecordVal Y 1 := (rfl)
@[simp, grind =] theorem jointRecordVec3_snd_snd_snd_snd (Y : ℕ → ℝ) :
    (jointRecordVec3 Y).2.2.2.2 = upperRecordVal Y 2 := (rfl)
/-- General `(2n - 1)`-component simultaneous lower and upper record vector. -/
def simultaneousRecordVec (n : ℕ) (Y : ℕ → ℝ) : ℝ × (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) :=
  (Y 0, fun i ↦ lowerRecordVal Y (i.1 + 1), fun i ↦ upperRecordVal Y (i.1 + 1))
theorem simultaneousRecordVec_def (n : ℕ) (Y : ℕ → ℝ) : simultaneousRecordVec n Y =
    (Y 0, fun i ↦ lowerRecordVal Y (i.1 + 1), fun i ↦ upperRecordVal Y (i.1 + 1)) := (rfl)
@[simp, grind =] theorem simultaneousRecordVec_fst (n : ℕ) (Y : ℕ → ℝ) :
    (simultaneousRecordVec n Y).1 = Y 0 := (rfl)
@[simp, grind =] theorem simultaneousRecordVec_snd_fst_apply (n : ℕ) (Y : ℕ → ℝ)
    (i : Fin (n - 1)) : (simultaneousRecordVec n Y).2.1 i = lowerRecordVal Y (i.1 + 1) := (rfl)
@[simp, grind =] theorem simultaneousRecordVec_snd_snd_apply (n : ℕ) (Y : ℕ → ℝ)
    (i : Fin (n - 1)) : (simultaneousRecordVec n Y).2.2 i = upperRecordVal Y (i.1 + 1) := (rfl)
end RecordTimesAndValues

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma measurableSet_upperRecordTime_eq_coe {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) :
    ∀ k j : ℕ, MeasurableSet {ω | upperRecordTime (fun n ↦ Y n ω) k = (j : ℕ∞)}
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | k + 1, j => by
    have heq : {ω | upperRecordTime (fun n ↦ Y n ω) (k + 1) = (j : ℕ∞)} =
        ⋃ m : ℕ, {ω | upperRecordTime (fun n ↦ Y n ω) k = (m : ℕ∞)} ∩
          ({ω | m < j} ∩ {ω | Y m ω < Y j ω} ∩ ⋂ r ∈ Finset.Ioo m j, {ω | Y r ω ≤ Y m ω}) := by
      ext ω; simp [upperRecordTime_succ_eq_coe_iff, and_assoc]
    rw [heq]; exact MeasurableSet.iUnion fun m ↦
      (measurableSet_upperRecordTime_eq_coe hY k m).inter <|
        ((MeasurableSet.const (m < j)).inter (measurableSet_lt (hY m) (hY j))).inter <|
          Finset.measurableSet_biInter _ fun r _ ↦ measurableSet_le (hY r) (hY m)
/-- Level sets `{ω | upperRecordTime (Y · ω) k = t}` are measurable. -/
theorem measurableSet_upperRecordTime_eq {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (k : ℕ) (t : ℕ∞) : MeasurableSet {ω | upperRecordTime (fun n ↦ Y n ω) k = t} := by
  cases t with
  | coe j => exact measurableSet_upperRecordTime_eq_coe hY k j
  | top =>
    have heq : {ω | upperRecordTime (fun n ↦ Y n ω) k = ⊤} =
        (⋃ j : ℕ, {ω | upperRecordTime (fun n ↦ Y n ω) k = (j : ℕ∞)})ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      cases upperRecordTime (fun n ↦ Y n ω) k with
      | top => exact ⟨fun _ j h ↦ ENat.natCast_ne_top j h.symm, fun _ ↦ rfl⟩
      | coe j => exact ⟨fun h _ ↦ (ENat.natCast_ne_top j h).elim, fun h ↦ (h j rfl).elim⟩
    rw [heq]; exact (MeasurableSet.iUnion fun j ↦ measurableSet_upperRecordTime_eq_coe hY k j).compl
/-- Level sets `{ω | lowerRecordTime (Y · ω) k = t}` are measurable. -/
theorem measurableSet_lowerRecordTime_eq {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (k : ℕ) (t : ℕ∞) : MeasurableSet {ω | lowerRecordTime (fun n ↦ Y n ω) k = t} := by
  simp_rw [lowerRecordTime_eq_upperRecordTime_neg]
  exact measurableSet_upperRecordTime_eq (fun n ↦ (hY n).neg) k t
/-- The finiteness event `{ω | upperRecordTime (Y · ω) k < ⊤}` is measurable. -/
theorem measurableSet_upperRecordTime_lt_top {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (k : ℕ) : MeasurableSet {ω | upperRecordTime (fun n ↦ Y n ω) k < ⊤} := by
  have heq : {ω | upperRecordTime (fun n ↦ Y n ω) k < ⊤} =
      {ω | upperRecordTime (fun n ↦ Y n ω) k = ⊤}ᶜ := by ext ω; simp [lt_top_iff_ne_top]
  rw [heq]; exact (measurableSet_upperRecordTime_eq hY k ⊤).compl
/-- The finiteness event `{ω | lowerRecordTime (Y · ω) k < ⊤}` is measurable. -/
theorem measurableSet_lowerRecordTime_lt_top {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (k : ℕ) : MeasurableSet {ω | lowerRecordTime (fun n ↦ Y n ω) k < ⊤} := by
  simp_rw [lowerRecordTime_eq_upperRecordTime_neg]
  exact measurableSet_upperRecordTime_lt_top (fun n ↦ (hY n).neg) k
/-- `ω ↦ upperRecordVal (Y · ω) k` is measurable for every measurable sequence `Y : ℕ → Ω → ℝ`. -/
theorem measurable_upperRecordVal {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (k : ℕ) :
    Measurable (fun ω ↦ upperRecordVal (fun n ↦ Y n ω) k) := by
  intro s hs
  have hpre : (fun ω ↦ upperRecordVal (fun n ↦ Y n ω) k) ⁻¹' s =
      ({ω | upperRecordTime (fun n ↦ Y n ω) k = ⊤} ∩ {ω | (0 : ℝ) ∈ s}) ∪
        ⋃ m : ℕ, {ω | upperRecordTime (fun n ↦ Y n ω) k = (m : ℕ∞)} ∩ Y m ⁻¹' s := by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    cases ht : upperRecordTime (fun n ↦ Y n ω) k with
    | top => simp [upperRecordVal_of_eq_top ht]
    | coe m =>
      simp only [upperRecordVal_of_eq_coe ht, ENat.natCast_ne_top, false_and, Nat.cast_inj,
        false_or]
      exact ⟨fun h ↦ ⟨m, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [hpre]
  exact ((measurableSet_upperRecordTime_eq hY k ⊤).inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun m ↦ (measurableSet_upperRecordTime_eq hY k m).inter (hY m hs))
/-- `ω ↦ lowerRecordVal (Y · ω) k` is measurable for every measurable sequence `Y : ℕ → Ω → ℝ`. -/
theorem measurable_lowerRecordVal {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (k : ℕ) :
    Measurable (fun ω ↦ lowerRecordVal (fun n ↦ Y n ω) k) := by
  simp_rw [lowerRecordVal_eq_neg_upperRecordVal_neg]
  exact (measurable_upperRecordVal (fun n ↦ (hY n).neg) k).neg
/-- `ω ↦ jointRecordVec2 (Y · ω)` is measurable for every measurable sequence `Y : ℕ → Ω → ℝ`. -/
theorem measurable_jointRecordVec2 {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) :
    Measurable (fun ω ↦ jointRecordVec2 (fun n ↦ Y n ω)) := by
  simp_rw [jointRecordVec2_def]
  exact (hY 0).prodMk ((measurable_lowerRecordVal hY 1).prodMk (measurable_upperRecordVal hY 1))
/-- `ω ↦ jointRecordVec3 (Y · ω)` is measurable for every measurable sequence `Y : ℕ → Ω → ℝ`. -/
theorem measurable_jointRecordVec3 {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) :
    Measurable (fun ω ↦ jointRecordVec3 (fun n ↦ Y n ω)) := by
  simp_rw [jointRecordVec3_def]
  exact (hY 0).prodMk <| (measurable_lowerRecordVal hY 1).prodMk <|
    (measurable_lowerRecordVal hY 2).prodMk <|
      (measurable_upperRecordVal hY 1).prodMk (measurable_upperRecordVal hY 2)
/-- `ω ↦ simultaneousRecordVec n (Y · ω)` is measurable for every measurable sequence `Y`. -/
theorem measurable_simultaneousRecordVec (n : ℕ) {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) :
    Measurable (fun ω ↦ simultaneousRecordVec n (fun m ↦ Y m ω)) := by
  have hlo : Measurable (fun ω (i : Fin (n - 1)) ↦ lowerRecordVal (fun m ↦ Y m ω) (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_lowerRecordVal hY (i.1 + 1)
  have hup : Measurable (fun ω (i : Fin (n - 1)) ↦ upperRecordVal (fun m ↦ Y m ω) (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_upperRecordVal hY (i.1 + 1)
  simp_rw [simultaneousRecordVec_def]; exact (hY 0).prodMk (hlo.prodMk hup)
end Measurability

/-! ### 2. Record-Time Orderings and Milestone-and-Gap Path Equivalences (`n = 2` and `n = 3`) -/

section RecordTimeOrderings
/-- Positive-rank finite strong upper and lower record times never coincide. -/
theorem upperRecordTime_succ_ne_lowerRecordTime_succ {Y : ℕ → ℝ} {a b : ℕ}
    (ha : upperRecordTime Y (a + 1) < ⊤) :
    upperRecordTime Y (a + 1) ≠ lowerRecordTime Y (b + 1) := by
  intro heq; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ha.ne
  have hm0 : 0 < m := one_le_of_upperRecordTime_succ_eq_coe hm.symm
  have hup := (isStrictRecord_iff Y m).mp (isStrictRecord_of_upperRecordTime_eq_coe hm.symm) 0 hm0
  have hlm : upperRecordTime (fun n ↦ -Y n) (b + 1) = (m : ℕ∞) := by
    rw [← lowerRecordTime_eq_upperRecordTime_neg, ← heq, ← hm]
  have hlo := (isStrictRecord_iff _ m).mp (isStrictRecord_of_upperRecordTime_eq_coe hlm) 0 hm0
  linarith
/-- Two-way ordering partition for `n = 2` when both second record times are finite. -/
theorem upperRecordTime_one_and_lowerRecordTime_one_lt_top_iff (Y : ℕ → ℝ) :
    upperRecordTime Y 1 < ⊤ ∧ lowerRecordTime Y 1 < ⊤ ↔
      (upperRecordTime Y 1 < lowerRecordTime Y 1 ∧ lowerRecordTime Y 1 < ⊤) ∨
        (lowerRecordTime Y 1 < upperRecordTime Y 1 ∧ upperRecordTime Y 1 < ⊤) := by
  refine ⟨fun ⟨hu, hl⟩ ↦ ?_,
    by rintro (⟨h, hl⟩ | ⟨h, hu⟩); exacts [⟨h.trans hl, hl⟩, ⟨hu, h.trans hu⟩]⟩
  rcases lt_trichotomy (upperRecordTime Y 1) (lowerRecordTime Y 1) with hlt | heq | hgt
  exacts [Or.inl ⟨hlt, hl⟩,
    (upperRecordTime_succ_ne_lowerRecordTime_succ hu heq).elim, Or.inr ⟨hgt, hu⟩]
/-- Mutual exclusivity of the two `n = 2` record-time orderings. -/
theorem not_upper_lt_lower_and_lower_lt_upper_one (Y : ℕ → ℝ) :
    ¬ ((upperRecordTime Y 1 < lowerRecordTime Y 1 ∧ lowerRecordTime Y 1 < ⊤) ∧
        (lowerRecordTime Y 1 < upperRecordTime Y 1 ∧ upperRecordTime Y 1 < ⊤)) :=
  fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ lt_asymm h1 h2
/-- Exact `n = 2` milestone-and-gap equivalence when the upper record precedes the lower record. -/
theorem upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff (Y : ℕ → ℝ) (h d : ℕ) :
    upperRecordTime Y 1 = ↑(1 + h) ∧ lowerRecordTime Y 1 = ↑(2 + h + d) ↔
      (∀ r, 1 ≤ r → r ≤ h → Y r = Y 0) ∧ Y 0 < Y (1 + h) ∧
        (∀ r, 2 + h ≤ r → r < 2 + h + d → Y 0 ≤ Y r) ∧ Y (2 + h + d) < Y 0 := by
  rw [upperRecordTime_one_eq_coe_iff, lowerRecordTime_one_eq_coe_iff]
  refine ⟨fun ⟨⟨_, hyu, hle⟩, ⟨_, hyl, hge⟩⟩ ↦
    ⟨fun r hr1 hrh ↦ le_antisymm (hle r (by omega) (by omega)) (hge r (by omega) (by omega)),
      hyu, fun r hr1 hr2 ↦ hge r (by omega) hr2, hyl⟩, fun ⟨heq, hyu, hge, hyl⟩ ↦
    ⟨⟨by omega, hyu, fun r hr0 hrh ↦ (heq r (by omega) (by omega)).le⟩,
      ⟨by omega, hyl, fun r hr0 hr2 ↦ ?_⟩⟩⟩
  rcases lt_trichotomy r (1 + h) with hlt | rfl | hgt
  exacts [(heq r (by omega) (by omega)).ge, hyu.le, hge r (by omega) hr2]
/-- Exact `n = 2` milestone-and-gap equivalence when the lower record precedes the upper record. -/
theorem lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff (Y : ℕ → ℝ) (h d : ℕ) :
    lowerRecordTime Y 1 = ↑(1 + h) ∧ upperRecordTime Y 1 = ↑(2 + h + d) ↔
      (∀ r, 1 ≤ r → r ≤ h → Y r = Y 0) ∧ Y (1 + h) < Y 0 ∧
        (∀ r, 2 + h ≤ r → r < 2 + h + d → Y r ≤ Y 0) ∧ Y 0 < Y (2 + h + d) := by
  have hneg := upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff (fun n ↦ -Y n) h d
  rw [← lowerRecordTime_eq_upperRecordTime_neg, lowerRecordTime_neg] at hneg
  simpa only [neg_inj, neg_lt_neg_iff, neg_le_neg_iff] using hneg
/-- Binomial count `(2m).choose m` of admissible orderings of `m` upper and `m` lower records. -/
theorem card_powersetCard_two_mul_fin (m : ℕ) :
    #(Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))) = (2 * m).choose m := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- For `m = 1` (`n = 2`), there are `2` admissible record-time orderings. -/
theorem card_powersetCard_two_mul_fin_one :
    #(Finset.powersetCard 1 (Finset.univ : Finset (Fin (2 * 1)))) = 2 := by
  rw [card_powersetCard_two_mul_fin]; decide
/-- For `m = 2` (`n = 3`), there are `6` admissible record-time orderings. -/
theorem card_powersetCard_two_mul_fin_two :
    #(Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 * 2)))) = 6 := by
  rw [card_powersetCard_two_mul_fin]; decide

/-- The six admissible strict orderings `O₁, …, O₆` of `(u₁, u₂, l₁, l₂)`. -/
def recordTimeOrder3 (r : Fin 6) (Y : ℕ → ℝ) : Prop :=
  let u₁ := upperRecordTime Y 1; let u₂ := upperRecordTime Y 2
  let l₁ := lowerRecordTime Y 1; let l₂ := lowerRecordTime Y 2
  match r with
  | ⟨0, _⟩ => u₁ < u₂ ∧ u₂ < l₁ ∧ l₁ < l₂ ∧ l₂ < ⊤ | ⟨1, _⟩ => u₁ < l₁ ∧ l₁ < l₂ ∧ l₂ < u₂ ∧ u₂ < ⊤
  | ⟨2, _⟩ => u₁ < l₁ ∧ l₁ < u₂ ∧ u₂ < l₂ ∧ l₂ < ⊤ | ⟨3, _⟩ => l₁ < u₁ ∧ u₁ < l₂ ∧ l₂ < u₂ ∧ u₂ < ⊤
  | ⟨4, _⟩ => l₁ < u₁ ∧ u₁ < u₂ ∧ u₂ < l₂ ∧ l₂ < ⊤ | ⟨5, _⟩ => l₁ < l₂ ∧ l₂ < u₁ ∧ u₁ < u₂ ∧ u₂ < ⊤
theorem recordTimeOrder3_def (r : Fin 6) (Y : ℕ → ℝ) : recordTimeOrder3 r Y =
    let u₁ := upperRecordTime Y 1; let u₂ := upperRecordTime Y 2
    let l₁ := lowerRecordTime Y 1; let l₂ := lowerRecordTime Y 2
    match r with
    | ⟨0, _⟩ => u₁ < u₂ ∧ u₂ < l₁ ∧ l₁ < l₂ ∧ l₂ < ⊤
    | ⟨1, _⟩ => u₁ < l₁ ∧ l₁ < l₂ ∧ l₂ < u₂ ∧ u₂ < ⊤
    | ⟨2, _⟩ => u₁ < l₁ ∧ l₁ < u₂ ∧ u₂ < l₂ ∧ l₂ < ⊤
    | ⟨3, _⟩ => l₁ < u₁ ∧ u₁ < l₂ ∧ l₂ < u₂ ∧ u₂ < ⊤
    | ⟨4, _⟩ => l₁ < u₁ ∧ u₁ < u₂ ∧ u₂ < l₂ ∧ l₂ < ⊤
    | ⟨5, _⟩ => l₁ < l₂ ∧ l₂ < u₁ ∧ u₁ < u₂ ∧ u₂ < ⊤ := (rfl)
/-- Pairwise disjointness of the six record-time orderings `O₁, …, O₆`. -/
theorem recordTimeOrder3_pairwise_disjoint {r₁ r₂ : Fin 6} (hne : r₁ ≠ r₂) (Y : ℕ → ℝ) :
    ¬ (recordTimeOrder3 r₁ Y ∧ recordTimeOrder3 r₂ Y) := by
  rintro ⟨h1, h2⟩
  fin_cases r₁ <;> fin_cases r₂ <;> simp at hne <;> dsimp only [recordTimeOrder3_def] at h1 h2
  all_goals
    rcases h1 with ⟨ha1, hb1, hc1, -⟩; rcases h2 with ⟨ha2, hb2, hc2, -⟩
    first
    | exact lt_asymm ha1 ha2 | exact lt_asymm hb1 hb2 | exact lt_asymm hc1 hc2
    | exact lt_asymm (ha1.trans hb1) ha2 | exact lt_asymm ha1 (ha2.trans hb2)
    | exact lt_asymm (hb1.trans hc1) hb2 | exact lt_asymm hb1 (hb2.trans hc2)
    | exact lt_asymm hb1 (ha2.trans (hb2.trans hc2))
/-- Exhaustiveness of `O₁, …, O₆` when `upperRecordTime Y 2 < ⊤` and `lowerRecordTime Y 2 < ⊤`. -/
theorem upperRecordTime_two_and_lowerRecordTime_two_lt_top_iff (Y : ℕ → ℝ) :
    upperRecordTime Y 2 < ⊤ ∧ lowerRecordTime Y 2 < ⊤ ↔ ∃ r : Fin 6, recordTimeOrder3 r Y := by
  refine ⟨fun ⟨hu₂, hl₂⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hu₁ := upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu₂
    have hl₁ := lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl₂
    have hu₁₂ := upperRecordTime_lt_succ_of_lt_top hu₁
    have hl₁₂ := lowerRecordTime_lt_succ_of_lt_top hl₁
    rcases lt_or_gt_of_ne (upperRecordTime_succ_ne_lowerRecordTime_succ hu₁) with hu₁l₁ | hl₁u₁
    · rcases lt_or_gt_of_ne (upperRecordTime_succ_ne_lowerRecordTime_succ hu₂) with hu₂l₁ | hl₁u₂
      · exact ⟨0, hu₁₂, hu₂l₁, hl₁₂, hl₂⟩
      · rcases lt_or_gt_of_ne (upperRecordTime_succ_ne_lowerRecordTime_succ hu₂) with hu₂l₂ | hl₂u₂
        · exact ⟨2, hu₁l₁, hl₁u₂, hu₂l₂, hl₂⟩
        · exact ⟨1, hu₁l₁, hl₁₂, hl₂u₂, hu₂⟩
    · rcases lt_or_gt_of_ne (upperRecordTime_succ_ne_lowerRecordTime_succ hu₁) with hu₁l₂ | hl₂u₁
      · rcases lt_or_gt_of_ne (upperRecordTime_succ_ne_lowerRecordTime_succ hu₂) with hu₂l₂ | hl₂u₂
        · exact ⟨4, hl₁u₁, hu₁₂, hu₂l₂, hl₂⟩
        · exact ⟨3, hl₁u₁, hu₁l₂, hl₂u₂, hu₂⟩
      · exact ⟨5, hl₁₂, hl₂u₁, hu₁₂, hu₂⟩
  · fin_cases r <;> dsimp only [recordTimeOrder3_def] at hr <;> rcases hr with ⟨_, h2, h3, h4⟩ <;>
      exact ⟨by first | exact h4 | exact h3.trans h4 | exact (h2.trans h3).trans h4,
        by first | exact h4 | exact h3.trans h4 | exact (h2.trans h3).trans h4⟩
/-- Event that `(u₁, u₂, l₁, l₂)` occur at milestone indices `(t₁, t₂, t₃, t₄)` in ordering `r`. -/
def recordTimeAtOrder3 (r : Fin 6) (t₁ t₂ t₃ t₄ : ℕ) (Y : ℕ → ℝ) : Prop :=
  let u₁ := upperRecordTime Y 1; let u₂ := upperRecordTime Y 2
  let l₁ := lowerRecordTime Y 1; let l₂ := lowerRecordTime Y 2
  match r with
  | ⟨0, _⟩ => u₁ = ↑t₁ ∧ u₂ = ↑t₂ ∧ l₁ = ↑t₃ ∧ l₂ = ↑t₄
  | ⟨1, _⟩ => u₁ = ↑t₁ ∧ l₁ = ↑t₂ ∧ l₂ = ↑t₃ ∧ u₂ = ↑t₄
  | ⟨2, _⟩ => u₁ = ↑t₁ ∧ l₁ = ↑t₂ ∧ u₂ = ↑t₃ ∧ l₂ = ↑t₄
  | ⟨3, _⟩ => l₁ = ↑t₁ ∧ u₁ = ↑t₂ ∧ l₂ = ↑t₃ ∧ u₂ = ↑t₄
  | ⟨4, _⟩ => l₁ = ↑t₁ ∧ u₁ = ↑t₂ ∧ u₂ = ↑t₃ ∧ l₂ = ↑t₄
  | ⟨5, _⟩ => l₁ = ↑t₁ ∧ l₂ = ↑t₂ ∧ u₁ = ↑t₃ ∧ u₂ = ↑t₄
theorem recordTimeAtOrder3_def (r : Fin 6) (t₁ t₂ t₃ t₄ : ℕ) (Y : ℕ → ℝ) :
    recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Y =
      let u₁ := upperRecordTime Y 1; let u₂ := upperRecordTime Y 2
      let l₁ := lowerRecordTime Y 1; let l₂ := lowerRecordTime Y 2
      match r with
      | ⟨0, _⟩ => u₁ = ↑t₁ ∧ u₂ = ↑t₂ ∧ l₁ = ↑t₃ ∧ l₂ = ↑t₄
      | ⟨1, _⟩ => u₁ = ↑t₁ ∧ l₁ = ↑t₂ ∧ l₂ = ↑t₃ ∧ u₂ = ↑t₄
      | ⟨2, _⟩ => u₁ = ↑t₁ ∧ l₁ = ↑t₂ ∧ u₂ = ↑t₃ ∧ l₂ = ↑t₄
      | ⟨3, _⟩ => l₁ = ↑t₁ ∧ u₁ = ↑t₂ ∧ l₂ = ↑t₃ ∧ u₂ = ↑t₄
      | ⟨4, _⟩ => l₁ = ↑t₁ ∧ u₁ = ↑t₂ ∧ u₂ = ↑t₃ ∧ l₂ = ↑t₄
      | ⟨5, _⟩ => l₁ = ↑t₁ ∧ l₂ = ↑t₂ ∧ u₁ = ↑t₃ ∧ u₂ = ↑t₄ := (rfl)
private lemma recordTimeAtOrder3_rev_iff_neg (r : Fin 6) (t₁ t₂ t₃ t₄ : ℕ) (Y : ℕ → ℝ) :
    recordTimeAtOrder3 r.rev t₁ t₂ t₃ t₄ Y ↔
      recordTimeAtOrder3 r t₁ t₂ t₃ t₄ (fun n ↦ -Y n) := by
  have h1 := (lowerRecordTime_eq_upperRecordTime_neg Y 1).symm
  have h2 := (lowerRecordTime_eq_upperRecordTime_neg Y 2).symm
  have h3 := lowerRecordTime_neg Y 1; have h4 := lowerRecordTime_neg Y 2
  fin_cases r
  all_goals rw [recordTimeAtOrder3_def, recordTimeAtOrder3_def]; dsimp only [Fin.rev]
  all_goals rw [h1, h2, h3, h4]; exact Iff.rfl
private lemma chain4_enat_iff {a b c d : ℕ∞} (ha1 : 1 ≤ a) :
    (a < b ∧ b < c ∧ c < d ∧ d < ⊤) ↔ ∃ i₁ i₂ i₃ i₄ : ℕ, a = ↑(1 + i₁) ∧
      b = ↑(1 + i₁ + 1 + i₂) ∧ c = ↑(1 + i₁ + 1 + i₂ + 1 + i₃) ∧
      d = ↑(1 + i₁ + 1 + i₂ + 1 + i₃ + 1 + i₄) := by
  constructor
  · rintro ⟨hab, hbc, hcd, hd⟩
    obtain ⟨nd, rfl⟩ := ENat.ne_top_iff_exists.mp hd.ne
    obtain ⟨nc, rfl⟩ := ENat.ne_top_iff_exists.mp (hcd.trans hd).ne
    obtain ⟨nb, rfl⟩ := ENat.ne_top_iff_exists.mp (hbc.trans (hcd.trans hd)).ne
    obtain ⟨na, rfl⟩ := ENat.ne_top_iff_exists.mp (hab.trans (hbc.trans (hcd.trans hd))).ne
    have h1 := Nat.cast_le.mp ha1; have h2 := Nat.cast_lt.mp hab
    have h3 := Nat.cast_lt.mp hbc; have h4 := Nat.cast_lt.mp hcd
    exact ⟨na - 1, nb - na - 1, nc - nb - 1, nd - nc - 1, congrArg Nat.cast (by omega),
      congrArg Nat.cast (by omega), congrArg Nat.cast (by omega), congrArg Nat.cast (by omega)⟩
  · rintro ⟨i₁, i₂, i₃, i₄, rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega),
      Nat.cast_lt.mpr (by omega), ENat.natCast_lt_top _⟩
/-- Decomposition of `recordTimeOrder3 r Y` into inter-record gap counts `i₁, i₂, i₃, i₄`. -/
theorem recordTimeOrder3_iff_exists_gaps (r : Fin 6) (Y : ℕ → ℝ) :
    recordTimeOrder3 r Y ↔ ∃ i₁ i₂ i₃ i₄ : ℕ, recordTimeAtOrder3 r (1 + i₁)
      (1 + i₁ + 1 + i₂) (1 + i₁ + 1 + i₂ + 1 + i₃) (1 + i₁ + 1 + i₂ + 1 + i₃ + 1 + i₄) Y := by
  have hu1 := natCast_le_upperRecordTime Y 1; have hl1 := natCast_le_lowerRecordTime Y 1
  fin_cases r <;> dsimp only [recordTimeOrder3_def, recordTimeAtOrder3_def] <;>
    first | exact chain4_enat_iff hu1 | exact chain4_enat_iff hl1
/-- Uniqueness of the four milestone indices `(t₁, t₂, t₃, t₄)` in ordering `r`. -/
theorem recordTimeAtOrder3_unique {r : Fin 6} {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℕ} {Y : ℕ → ℝ}
    (ht : recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Y) (hs : recordTimeAtOrder3 r s₁ s₂ s₃ s₄ Y) :
    t₁ = s₁ ∧ t₂ = s₂ ∧ t₃ = s₃ ∧ t₄ = s₄ := by
  fin_cases r <;> dsimp only [recordTimeAtOrder3_def] at ht hs <;>
    rcases ht with ⟨h1, h2, h3, h4⟩ <;> rcases hs with ⟨g1, g2, g3, g4⟩ <;>
    exact ⟨Nat.cast_injective (h1.symm.trans g1), Nat.cast_injective (h2.symm.trans g2),
      Nat.cast_injective (h3.symm.trans g3), Nat.cast_injective (h4.symm.trans g4)⟩

private lemma upper2_given_upper1 {Y : ℕ → ℝ} {t₁ t₂ : ℕ} (hu₁ : upperRecordTime Y 1 = ↑t₁) :
    upperRecordTime Y 2 = ↑t₂ ↔ t₁ < t₂ ∧ Y t₁ < Y t₂ ∧ ∀ m, t₁ < m → m < t₂ → Y m ≤ Y t₁ := by
  rw [upperRecordTime_succ_eq_coe_iff, hu₁]; simp only [Nat.cast_inj]
  exact ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h ↦ ⟨t₁, rfl, h⟩⟩
private lemma lower2_given_lower1 {Y : ℕ → ℝ} {t₁ t₂ : ℕ} (hl₁ : lowerRecordTime Y 1 = ↑t₁) :
    lowerRecordTime Y 2 = ↑t₂ ↔ t₁ < t₂ ∧ Y t₂ < Y t₁ ∧ ∀ m, t₁ < m → m < t₂ → Y t₁ ≤ Y m := by
  rw [lowerRecordTime_succ_eq_coe_iff, hl₁]; simp only [Nat.cast_inj]
  exact ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h ↦ ⟨t₁, rfl, h⟩⟩
private lemma forall_Ioo_split {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ m, a < m → m < b → P m) (hb : P b) (h2 : ∀ m, b < m → m < c → P m) :
    ∀ m, a < m → m < c → P m := fun m ham hmc ↦ by
  rcases lt_trichotomy m b with h | rfl | h; exacts [h1 m ham h, hb, h2 m h hmc]
private lemma neg_mem_Icc_iff {x a b : ℝ} : -x ∈ Icc (-b) (-a) ↔ x ∈ Icc a b :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le_neg_iff.mp h2, neg_le_neg_iff.mp h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨neg_le_neg_iff.mpr h2, neg_le_neg_iff.mpr h1⟩⟩

/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₁` (`u₁ < u₂ < l₁ < l₂`). -/
theorem recordTimeAtOrder3_zero_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 0 t₁ t₂ t₃ t₄ Y ↔ (Y t₄ < Y t₃ ∧ Y t₃ < Y 0 ∧ Y 0 < Y t₁ ∧ Y t₁ < Y t₂) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y 0) (Y t₁)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Ici (Y 0)) ∧ (∀ m, t₃ < m → m < t₄ → Y m ∈ Ici (Y t₃)) := by
  intro t₁ t₂ t₃ t₄; rw [recordTimeAtOrder3_def]; dsimp only
  refine ⟨fun ⟨hu₁, hu₂, hl₁, hl₂⟩ ↦ ?_, fun ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩, heq0, h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨-, hyu₁, hle₁⟩ := (upperRecordTime_one_eq_coe_iff Y t₁).mp hu₁
    obtain ⟨-, hyu₂, hle₂⟩ := (upper2_given_upper1 hu₁).mp hu₂
    obtain ⟨-, hyl₁, hge₁⟩ := (lowerRecordTime_one_eq_coe_iff Y t₃).mp hl₁
    obtain ⟨-, hyl₂, hge₂⟩ := (lower2_given_lower1 hl₁).mp hl₂
    exact ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩,
      fun m hm1 hmt1 ↦ le_antisymm (hle₁ m hm1 hmt1) (hge₁ m hm1 (by omega)),
      fun m ha hb ↦ ⟨hge₁ m (by omega) (by omega), hle₂ m ha hb⟩,
      fun m ha hb ↦ hge₁ m (by omega) hb, fun m ha hb ↦ hge₂ m ha hb⟩
  · have hu₁ := (upperRecordTime_one_eq_coe_iff Y t₁).mpr
      ⟨by omega, hyu₁, fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).le⟩
    have hl₁ := (lowerRecordTime_one_eq_coe_iff Y t₃).mpr ⟨by omega, hyl₁,
      forall_Ioo_split (fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).ge) hyu₁.le
        (forall_Ioo_split (fun m ha hb ↦ (h1 m ha hb).1) (hyu₁.trans hyu₂).le h2)⟩
    exact ⟨hu₁, (upper2_given_upper1 hu₁).mpr ⟨by omega, hyu₂, fun m ha hb ↦ (h1 m ha hb).2⟩,
      hl₁, (lower2_given_lower1 hl₁).mpr ⟨by omega, hyl₂, h3⟩⟩
/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₂` (`u₁ < l₁ < l₂ < u₂`). -/
theorem recordTimeAtOrder3_one_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 1 t₁ t₂ t₃ t₄ Y ↔ (Y t₃ < Y t₂ ∧ Y t₂ < Y 0 ∧ Y 0 < Y t₁ ∧ Y t₁ < Y t₄) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y 0) (Y t₁)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Icc (Y t₂) (Y t₁)) ∧
      (∀ m, t₃ < m → m < t₄ → Y m ∈ Iic (Y t₁)) := by
  intro t₁ t₂ t₃ t₄; rw [recordTimeAtOrder3_def]; dsimp only
  refine ⟨fun ⟨hu₁, hl₁, hl₂, hu₂⟩ ↦ ?_, fun ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩, heq0, h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨-, hyu₁, hle₁⟩ := (upperRecordTime_one_eq_coe_iff Y t₁).mp hu₁
    obtain ⟨-, hyl₁, hge₁⟩ := (lowerRecordTime_one_eq_coe_iff Y t₂).mp hl₁
    obtain ⟨-, hyl₂, hge₂⟩ := (lower2_given_lower1 hl₁).mp hl₂
    obtain ⟨-, hyu₂, hle₂⟩ := (upper2_given_upper1 hu₁).mp hu₂
    exact ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩,
      fun m hm1 hmt1 ↦ le_antisymm (hle₁ m hm1 hmt1) (hge₁ m hm1 (by omega)),
      fun m ha hb ↦ ⟨hge₁ m (by omega) hb, hle₂ m ha (by omega)⟩,
      fun m ha hb ↦ ⟨hge₂ m ha hb, hle₂ m (by omega) (by omega)⟩,
      fun m ha hb ↦ hle₂ m (by omega) hb⟩
  · have hu₁ := (upperRecordTime_one_eq_coe_iff Y t₁).mpr
      ⟨by omega, hyu₁, fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).le⟩
    have hl₁ := (lowerRecordTime_one_eq_coe_iff Y t₂).mpr ⟨by omega, hyl₁,
      forall_Ioo_split (fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).ge) hyu₁.le fun m ha hb ↦ (h1 m ha hb).1⟩
    have hu₂ := (upper2_given_upper1 hu₁).mpr ⟨by omega, hyu₂,
      forall_Ioo_split (fun m ha hb ↦ (h1 m ha hb).2) (hyl₁.trans hyu₁).le
        (forall_Ioo_split (fun m ha hb ↦ (h2 m ha hb).2) ((hyl₂.trans hyl₁).trans hyu₁).le h3)⟩
    exact ⟨hu₁, hl₁,
      (lower2_given_lower1 hl₁).mpr ⟨by omega, hyl₂, fun m ha hb ↦ (h2 m ha hb).1⟩, hu₂⟩
/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₃` (`u₁ < l₁ < u₂ < l₂`). -/
theorem recordTimeAtOrder3_two_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 2 t₁ t₂ t₃ t₄ Y ↔ (Y t₄ < Y t₂ ∧ Y t₂ < Y 0 ∧ Y 0 < Y t₁ ∧ Y t₁ < Y t₃) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y 0) (Y t₁)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Icc (Y t₂) (Y t₁)) ∧
      (∀ m, t₃ < m → m < t₄ → Y m ∈ Ici (Y t₂)) := by
  intro t₁ t₂ t₃ t₄; rw [recordTimeAtOrder3_def]; dsimp only
  refine ⟨fun ⟨hu₁, hl₁, hu₂, hl₂⟩ ↦ ?_, fun ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩, heq0, h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨-, hyu₁, hle₁⟩ := (upperRecordTime_one_eq_coe_iff Y t₁).mp hu₁
    obtain ⟨-, hyl₁, hge₁⟩ := (lowerRecordTime_one_eq_coe_iff Y t₂).mp hl₁
    obtain ⟨-, hyu₂, hle₂⟩ := (upper2_given_upper1 hu₁).mp hu₂
    obtain ⟨-, hyl₂, hge₂⟩ := (lower2_given_lower1 hl₁).mp hl₂
    exact ⟨⟨hyl₂, hyl₁, hyu₁, hyu₂⟩,
      fun m hm1 hmt1 ↦ le_antisymm (hle₁ m hm1 hmt1) (hge₁ m hm1 (by omega)),
      fun m ha hb ↦ ⟨hge₁ m (by omega) hb, hle₂ m ha (by omega)⟩,
      fun m ha hb ↦ ⟨hge₂ m ha (by omega), hle₂ m (by omega) hb⟩,
      fun m ha hb ↦ hge₂ m (by omega) hb⟩
  · have hu₁ := (upperRecordTime_one_eq_coe_iff Y t₁).mpr
      ⟨by omega, hyu₁, fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).le⟩
    have hl₁ := (lowerRecordTime_one_eq_coe_iff Y t₂).mpr ⟨by omega, hyl₁,
      forall_Ioo_split (fun m hm0 hmt1 ↦ (heq0 m hm0 hmt1).ge) hyu₁.le fun m ha hb ↦ (h1 m ha hb).1⟩
    have hu₂ := (upper2_given_upper1 hu₁).mpr ⟨by omega, hyu₂,
      forall_Ioo_split (fun m ha hb ↦ (h1 m ha hb).2) (hyl₁.trans hyu₁).le
        fun m ha hb ↦ (h2 m ha hb).2⟩
    have hl₂ := (lower2_given_lower1 hl₁).mpr ⟨by omega, hyl₂,
      forall_Ioo_split (fun m ha hb ↦ (h2 m ha hb).1) ((hyl₁.trans hyu₁).trans hyu₂).le h3⟩
    exact ⟨hu₁, hl₁, hu₂, hl₂⟩
/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₄` (`l₁ < u₁ < l₂ < u₂`). -/
theorem recordTimeAtOrder3_three_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 3 t₁ t₂ t₃ t₄ Y ↔ (Y t₃ < Y t₁ ∧ Y t₁ < Y 0 ∧ Y 0 < Y t₂ ∧ Y t₂ < Y t₄) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y t₁) (Y 0)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Icc (Y t₁) (Y t₂)) ∧
      (∀ m, t₃ < m → m < t₄ → Y m ∈ Iic (Y t₂)) := by
  dsimp only; change recordTimeAtOrder3 (2 : Fin 6).rev _ _ _ _ Y ↔ _
  rw [recordTimeAtOrder3_rev_iff_neg]
  have hneg := recordTimeAtOrder3_two_iff (fun n ↦ -Y n) i₁ i₂ i₃ i₄; dsimp only at hneg; rw [hneg]
  simp only [neg_mem_Icc_iff, Set.mem_Ici, Set.mem_Iic, neg_lt_neg_iff, neg_inj, neg_le_neg_iff]
  exact ⟨fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩, fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩⟩
/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₅` (`l₁ < u₁ < u₂ < l₂`). -/
theorem recordTimeAtOrder3_four_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 4 t₁ t₂ t₃ t₄ Y ↔ (Y t₄ < Y t₁ ∧ Y t₁ < Y 0 ∧ Y 0 < Y t₂ ∧ Y t₂ < Y t₃) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y t₁) (Y 0)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Icc (Y t₁) (Y t₂)) ∧
      (∀ m, t₃ < m → m < t₄ → Y m ∈ Ici (Y t₁)) := by
  dsimp only; change recordTimeAtOrder3 (1 : Fin 6).rev _ _ _ _ Y ↔ _
  rw [recordTimeAtOrder3_rev_iff_neg]
  have hneg := recordTimeAtOrder3_one_iff (fun n ↦ -Y n) i₁ i₂ i₃ i₄; dsimp only at hneg; rw [hneg]
  simp only [neg_mem_Icc_iff, Set.mem_Ici, Set.mem_Iic, neg_lt_neg_iff, neg_inj, neg_le_neg_iff]
  exact ⟨fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩, fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩⟩
/-- Exact `n = 3` milestone-and-gap equivalence in ordering `O₆` (`l₁ < l₂ < u₁ < u₂`). -/
theorem recordTimeAtOrder3_five_iff (Y : ℕ → ℝ) (i₁ i₂ i₃ i₄ : ℕ) :
    let t₁ := 1 + i₁; let t₂ := t₁ + 1 + i₂; let t₃ := t₂ + 1 + i₃; let t₄ := t₃ + 1 + i₄
    recordTimeAtOrder3 5 t₁ t₂ t₃ t₄ Y ↔ (Y t₂ < Y t₁ ∧ Y t₁ < Y 0 ∧ Y 0 < Y t₃ ∧ Y t₃ < Y t₄) ∧
      (∀ m, 1 ≤ m → m < t₁ → Y m = Y 0) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ Icc (Y t₁) (Y 0)) ∧
      (∀ m, t₂ < m → m < t₃ → Y m ∈ Iic (Y 0)) ∧ (∀ m, t₃ < m → m < t₄ → Y m ∈ Iic (Y t₃)) := by
  dsimp only; change recordTimeAtOrder3 (0 : Fin 6).rev _ _ _ _ Y ↔ _
  rw [recordTimeAtOrder3_rev_iff_neg]
  have hneg := recordTimeAtOrder3_zero_iff (fun n ↦ -Y n) i₁ i₂ i₃ i₄; dsimp only at hneg; rw [hneg]
  simp only [neg_mem_Icc_iff, Set.mem_Ici, Set.mem_Iic, neg_lt_neg_iff, neg_inj, neg_le_neg_iff]
  exact ⟨fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩, fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨⟨d, c, b, a⟩, h⟩⟩
/-- Evaluation of `jointRecordVec3 Y` whenever `recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Y` holds. -/
theorem jointRecordVec3_of_recordTimeAtOrder3 {r : Fin 6} {t₁ t₂ t₃ t₄ : ℕ} {Y : ℕ → ℝ}
    (h : recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Y) : jointRecordVec3 Y = match r with
      | ⟨0, _⟩ => (Y 0, Y t₃, Y t₄, Y t₁, Y t₂) | ⟨1, _⟩ => (Y 0, Y t₂, Y t₃, Y t₁, Y t₄)
      | ⟨2, _⟩ => (Y 0, Y t₂, Y t₄, Y t₁, Y t₃) | ⟨3, _⟩ => (Y 0, Y t₁, Y t₃, Y t₂, Y t₄)
      | ⟨4, _⟩ => (Y 0, Y t₁, Y t₄, Y t₂, Y t₃) | ⟨5, _⟩ => (Y 0, Y t₁, Y t₂, Y t₃, Y t₄) := by
  fin_cases r <;> dsimp only [recordTimeAtOrder3_def] at h <;> rcases h with ⟨h1, h2, h3, h4⟩ <;>
    simp [jointRecordVec3_def, upperRecordVal_of_eq_coe, lowerRecordVal_of_eq_coe, h1, h2, h3, h4]
end RecordTimeOrderings

/-! ### 3. Strict CDF, Continuous and Discrete Kernels, and Telescoping Identities -/

section KernelsAndTelescoping
/-- Strict (left-continuous) cumulative distribution function `F*(y) = μ.real (Iio y)`. -/
def strictCdf (μ : Measure ℝ) (y : ℝ) : ℝ := μ.real (Iio y)
theorem strictCdf_def (μ : Measure ℝ) (y : ℝ) : strictCdf μ y = μ.real (Iio y) := (rfl)
/-- `strictCdf μ y` is always nonnegative. -/
theorem strictCdf_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ strictCdf μ y := measureReal_nonneg
/-- `strictCdf μ` is monotone for every finite measure `μ` on `ℝ`. -/
theorem monotone_strictCdf (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (strictCdf μ) :=
  fun _ _ hyz ↦ measureReal_mono (Iio_subset_Iio hyz) (measure_ne_top μ _)
/-- For a probability measure `μ`, `strictCdf μ y ≤ cdf μ y`. -/
theorem strictCdf_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    strictCdf μ y ≤ cdf μ y := by
  rw [strictCdf_def, cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self (measure_ne_top μ _)
/-- Decomposition `strictCdf μ y + μ.real {y} = cdf μ y` for a probability measure `μ`. -/
theorem strictCdf_add_measureReal_singleton_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (y : ℝ) : strictCdf μ y + μ.real {y} = cdf μ y := by
  rw [strictCdf_def, cdf_eq_real, ← Iio_union_right]
  exact (measureReal_union (disjoint_singleton_right.mpr (lt_irrefl y))
    (measurableSet_singleton y)).symm
/-- For an atomless probability measure `μ`, `strictCdf μ y = cdf μ y`. -/
theorem strictCdf_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (y : ℝ) : strictCdf μ y = cdf μ y := by
  rw [← strictCdf_add_measureReal_singleton_eq_cdf μ y, measureReal_def, measure_singleton,
    ENNReal.toReal_zero, add_zero]
theorem strictCdf_add_toReal_pmf_eq_cdf (p : PMF ℝ) (y : ℝ) :
    strictCdf p.toMeasure y + (p y).toReal = cdf p.toMeasure y := by
  rw [← strictCdf_add_measureReal_singleton_eq_cdf p.toMeasure y, measureReal_def,
    p.toMeasure_apply_singleton y (measurableSet_singleton y)]
/-- Series representation of `strictCdf p.toMeasure y` for `p : PMF ℝ`. -/
theorem strictCdf_toMeasure_eq_tsum (p : PMF ℝ) (y : ℝ) :
    strictCdf p.toMeasure y = ∑' x : ℝ, (Iio y).indicator (fun z ↦ (p z).toReal) x := by
  rw [strictCdf_def, measureReal_def, p.toMeasure_apply measurableSet_Iio,
    ENNReal.tsum_toReal_eq fun x ↦
      ne_top_of_le_ne_top (p.apply_ne_top x) (Set.indicator_le_self _ _ x)]
  refine tsum_congr fun x ↦ ?_; by_cases hx : x ∈ Iio y <;> simp [hx]

/-- Joint density of `jointRecordVec2 Y` for continuous i.i.d. data with density `f` and cdf `F`. -/
def continuousJointRecordPDF2 (f F : ℝ → ℝ) (y₁ y₂ y₃ : ℝ) : ℝ :=
  if y₂ < y₁ ∧ y₁ < y₃ then f y₁ * f y₂ * f y₃ * (1 / (1 - F y₁) + 1 / F y₁) else 0
theorem continuousJointRecordPDF2_def (f F : ℝ → ℝ) (y₁ y₂ y₃ : ℝ) :
    continuousJointRecordPDF2 f F y₁ y₂ y₃ =
      if y₂ < y₁ ∧ y₁ < y₃ then f y₁ * f y₂ * f y₃ * (1 / (1 - F y₁) + 1 / F y₁) else 0 := (rfl)
/-- Rational identity `1 / (1 - u) + 1 / u = 1 / (u * (1 - u))` for `u ≠ 0` and `1 - u ≠ 0`. -/
theorem one_div_one_sub_add_one_div {u : ℝ} (hu : u ≠ 0) (hu1 : 1 - u ≠ 0) :
    1 / (1 - u) + 1 / u = 1 / (u * (1 - u)) := by field_simp; ring
/-- Individual summand `r : Fin 6` of the continuous `n = 3` record kernel `L(x, y₁, z₁)`. -/
def continuousRecordKernel3Term (r : Fin 6) (F : ℝ → ℝ) (x y₁ z₁ : ℝ) : ℝ := match r with
  | ⟨0, _⟩ => 1 / ((1 - (F z₁ - F x)) * F x * F y₁)
  | ⟨1, _⟩ => 1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * (1 - F z₁))
  | ⟨2, _⟩ => 1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * F y₁)
  | ⟨3, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * (1 - F z₁))
  | ⟨4, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * F y₁)
  | ⟨5, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - F x) * (1 - F z₁))
theorem continuousRecordKernel3Term_def (r : Fin 6) (F : ℝ → ℝ) (x y₁ z₁ : ℝ) :
    continuousRecordKernel3Term r F x y₁ z₁ = match r with
      | ⟨0, _⟩ => 1 / ((1 - (F z₁ - F x)) * F x * F y₁)
      | ⟨1, _⟩ => 1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * (1 - F z₁))
      | ⟨2, _⟩ => 1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * F y₁)
      | ⟨3, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * (1 - F z₁))
      | ⟨4, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * F y₁)
      | ⟨5, _⟩ => 1 / ((1 - (F x - F y₁)) * (1 - F x) * (1 - F z₁)) := (rfl)
/-- Six-term kernel `L(x, y₁, z₁)` appearing in the continuous `n = 3` joint record density. -/
def continuousRecordKernel3 (F : ℝ → ℝ) (x y₁ z₁ : ℝ) : ℝ :=
  1 / ((1 - (F z₁ - F x)) * F x * F y₁) +
    1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * (1 - F z₁)) +
    1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * F y₁) +
    1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * (1 - F z₁)) +
    1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * F y₁) +
    1 / ((1 - (F x - F y₁)) * (1 - F x) * (1 - F z₁))
theorem continuousRecordKernel3_def (F : ℝ → ℝ) (x y₁ z₁ : ℝ) :
    continuousRecordKernel3 F x y₁ z₁ =
      1 / ((1 - (F z₁ - F x)) * F x * F y₁) +
        1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * (1 - F z₁)) +
        1 / ((1 - (F z₁ - F x)) * (1 - (F z₁ - F y₁)) * F y₁) +
        1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * (1 - F z₁)) +
        1 / ((1 - (F x - F y₁)) * (1 - (F z₁ - F y₁)) * F y₁) +
        1 / ((1 - (F x - F y₁)) * (1 - F x) * (1 - F z₁)) := (rfl)
/-- Identification of `continuousRecordKernel3` with `∑ r : Fin 6, continuousRecordKernel3Term`. -/
theorem continuousRecordKernel3_eq_sum (F : ℝ → ℝ) (x y₁ z₁ : ℝ) :
    continuousRecordKernel3 F x y₁ z₁ =
      ∑ r : Fin 6, continuousRecordKernel3Term r F x y₁ z₁ := by rw [Fin.sum_univ_six]; rfl
/-- Joint density of `jointRecordVec3 Y` for continuous i.i.d. data with density `f` and cdf `F`. -/
def continuousJointRecordPDF3 (f F : ℝ → ℝ) (x y₁ y₂ z₁ z₂ : ℝ) : ℝ :=
  if y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂ then
    f x * f y₁ * f y₂ * f z₁ * f z₂ * continuousRecordKernel3 F x y₁ z₁ else 0
theorem continuousJointRecordPDF3_def (f F : ℝ → ℝ) (x y₁ y₂ z₁ z₂ : ℝ) :
    continuousJointRecordPDF3 f F x y₁ y₂ z₁ z₂ = if y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂ then
      f x * f y₁ * f y₂ * f z₁ * f z₂ * continuousRecordKernel3 F x y₁ z₁ else 0 := (rfl)
/-- Positivity of all six continuous kernel terms when `0 < F y₁ ≤ F x ≤ F z₁ < 1`. -/
theorem continuousRecordKernel3Term_pos (r : Fin 6) {F : ℝ → ℝ} {x y₁ z₁ : ℝ}
    (h₁ : 0 < F y₁) (h₂ : F y₁ ≤ F x) (h₃ : F x ≤ F z₁) (h₄ : F z₁ < 1) :
    0 < continuousRecordKernel3Term r F x y₁ z₁ := by
  have hx := lt_of_lt_of_le h₁ h₂
  have ⟨hz1, hx1⟩ : 0 < 1 - F z₁ ∧ 0 < 1 - F x := ⟨by linarith, by linarith⟩
  have ⟨hzx, hzy⟩ : 0 < 1 - (F z₁ - F x) ∧ 0 < 1 - (F z₁ - F y₁) := ⟨by linarith, by linarith⟩
  have hxy : 0 < 1 - (F x - F y₁) := by linarith
  fin_cases r <;> dsimp only [continuousRecordKernel3Term_def] <;>
    refine one_div_pos.mpr (mul_pos (mul_pos ?_ ?_) ?_) <;> assumption
/-- Rational telescoping factorization of `continuousRecordKernel3`. -/
theorem continuousRecordKernel3_eq_inv_prod {F : ℝ → ℝ} {x y₁ z₁ : ℝ}
    (h₁ : 0 < F y₁) (h₂ : F y₁ ≤ F x) (h₃ : F x ≤ F z₁) (h₄ : F z₁ < 1) :
    continuousRecordKernel3 F x y₁ z₁ = 1 / (F y₁ * F x * (1 - F x) * (1 - F z₁)) := by
  have ⟨hy, hx⟩ : F y₁ ≠ 0 ∧ F x ≠ 0 := ⟨by linarith, by linarith⟩
  have ⟨hz1, hx1⟩ : 1 - F z₁ ≠ 0 ∧ 1 - F x ≠ 0 := ⟨by linarith, by linarith⟩
  have ⟨hzx, hzy⟩ : 1 - (F z₁ - F x) ≠ 0 ∧ 1 - (F z₁ - F y₁) ≠ 0 := ⟨by linarith, by linarith⟩
  have hxy : 1 - (F x - F y₁) ≠ 0 := by linarith
  rw [continuousRecordKernel3_def]; field_simp; ring

/-- Joint mass function of `jointRecordVec2 Y` for discrete i.i.d. data with mass `p : PMF ℝ`. -/
def discreteJointRecordPMF2 (p : PMF ℝ) (y₁ y₂ y₃ : ℝ) : ℝ := by
  classical exact
    if y₁ ∈ p.support ∧ y₂ ∈ p.support ∧ y₃ ∈ p.support ∧ y₂ < y₁ ∧ y₁ < y₃ then
      (p y₁).toReal * (p y₂).toReal * (p y₃).toReal /
        (strictCdf p.toMeasure y₁ * (1 - cdf p.toMeasure y₁))
    else 0
theorem discreteJointRecordPMF2_def (p : PMF ℝ) (y₁ y₂ y₃ : ℝ) :
    discreteJointRecordPMF2 p y₁ y₂ y₃ = (by
      classical exact
        if y₁ ∈ p.support ∧ y₂ ∈ p.support ∧ y₃ ∈ p.support ∧ y₂ < y₁ ∧ y₁ < y₃ then
          (p y₁).toReal * (p y₂).toReal * (p y₃).toReal /
            (strictCdf p.toMeasure y₁ * (1 - cdf p.toMeasure y₁))
        else 0) := (rfl)
/-- Individual summand `r : Fin 6` of the discrete `n = 3` record kernel `L(x, y₁, z₁)`. -/
def discreteRecordKernel3Term (r : Fin 6) (p : PMF ℝ) (x y₁ z₁ : ℝ) : ℝ :=
  let px := (p x).toReal; let Fx := cdf p.toMeasure x; let Fz₁ := cdf p.toMeasure z₁
  let Fsx := strictCdf p.toMeasure x; let Fsy₁ := strictCdf p.toMeasure y₁
  match r with
  | ⟨0, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * Fsx * Fsy₁)
  | ⟨1, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁))
  | ⟨2, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁)
  | ⟨3, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁))
  | ⟨4, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁)
  | ⟨5, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - Fx) * (1 - Fz₁))
theorem discreteRecordKernel3Term_def (r : Fin 6) (p : PMF ℝ) (x y₁ z₁ : ℝ) :
    discreteRecordKernel3Term r p x y₁ z₁ =
      let px := (p x).toReal; let Fx := cdf p.toMeasure x; let Fz₁ := cdf p.toMeasure z₁
      let Fsx := strictCdf p.toMeasure x; let Fsy₁ := strictCdf p.toMeasure y₁
      match r with
      | ⟨0, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * Fsx * Fsy₁)
      | ⟨1, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁))
      | ⟨2, _⟩ => 1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁)
      | ⟨3, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁))
      | ⟨4, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁)
      | ⟨5, _⟩ => 1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - Fx) * (1 - Fz₁)) := (rfl)
/-- Six-term discrete record kernel `L(x, y₁, z₁)` for `p : PMF ℝ`. -/
def discreteRecordKernel3 (p : PMF ℝ) (x y₁ z₁ : ℝ) : ℝ :=
  let px := (p x).toReal; let Fx := cdf p.toMeasure x; let Fz₁ := cdf p.toMeasure z₁
  let Fsx := strictCdf p.toMeasure x; let Fsy₁ := strictCdf p.toMeasure y₁
  1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * Fsx * Fsy₁) +
    1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁)) +
    1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁) +
    1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁)) +
    1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁) +
    1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - Fx) * (1 - Fz₁))
theorem discreteRecordKernel3_def (p : PMF ℝ) (x y₁ z₁ : ℝ) : discreteRecordKernel3 p x y₁ z₁ =
    let px := (p x).toReal; let Fx := cdf p.toMeasure x; let Fz₁ := cdf p.toMeasure z₁
    let Fsx := strictCdf p.toMeasure x; let Fsy₁ := strictCdf p.toMeasure y₁
    1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * Fsx * Fsy₁) +
      1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁)) +
      1 / ((1 - px) * (1 - (Fz₁ - Fsx)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁) +
      1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * (1 - Fz₁)) +
      1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - (Fz₁ - Fsy₁)) * Fsy₁) +
      1 / ((1 - px) * (1 - (Fx - Fsy₁)) * (1 - Fx) * (1 - Fz₁)) := (rfl)
/-- Identification of `discreteRecordKernel3` with `∑ r : Fin 6, discreteRecordKernel3Term`. -/
theorem discreteRecordKernel3_eq_sum (p : PMF ℝ) (x y₁ z₁ : ℝ) :
    discreteRecordKernel3 p x y₁ z₁ =
      ∑ r : Fin 6, discreteRecordKernel3Term r p x y₁ z₁ := by rw [Fin.sum_univ_six]; rfl
/-- Joint mass function of `jointRecordVec3 Y` for discrete i.i.d. data with mass `p : PMF ℝ`. -/
def discreteJointRecordPMF3 (p : PMF ℝ) (x y₁ y₂ z₁ z₂ : ℝ) : ℝ := by
  classical exact
    if x ∈ p.support ∧ y₁ ∈ p.support ∧ y₂ ∈ p.support ∧ z₁ ∈ p.support ∧ z₂ ∈ p.support ∧
        y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂ then
      (p x).toReal * (p y₁).toReal * (p y₂).toReal * (p z₁).toReal * (p z₂).toReal *
        discreteRecordKernel3 p x y₁ z₁
    else 0
theorem discreteJointRecordPMF3_def (p : PMF ℝ) (x y₁ y₂ z₁ z₂ : ℝ) :
    discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ = (by
      classical exact
        if x ∈ p.support ∧ y₁ ∈ p.support ∧ y₂ ∈ p.support ∧ z₁ ∈ p.support ∧ z₂ ∈ p.support ∧
            y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂ then
          (p x).toReal * (p y₁).toReal * (p y₂).toReal * (p z₁).toReal * (p z₂).toReal *
            discreteRecordKernel3 p x y₁ z₁
        else 0) := (rfl)
/-- Positivity of `1 - (p x).toReal` and all six discrete kernel terms under support bounds. -/
theorem discreteRecordKernel3Term_pos (r : Fin 6) {p : PMF ℝ} {x y₁ z₁ : ℝ}
    (h₁ : 0 < strictCdf p.toMeasure y₁) (h₂ : strictCdf p.toMeasure y₁ ≤ strictCdf p.toMeasure x)
    (h₃ : cdf p.toMeasure x ≤ cdf p.toMeasure z₁) (h₄ : cdf p.toMeasure z₁ < 1) :
    0 < 1 - (p x).toReal ∧ 0 < discreteRecordKernel3Term r p x y₁ z₁ := by
  have hrel := strictCdf_add_toReal_pmf_eq_cdf p x; have hsx := lt_of_lt_of_le h₁ h₂
  have hpx : 0 < 1 - (p x).toReal := by linarith
  have ⟨hz1, hx1⟩ : 0 < 1 - cdf p.toMeasure z₁ ∧ 0 < 1 - cdf p.toMeasure x :=
    ⟨by linarith, by linarith⟩
  have hzx : 0 < 1 - (cdf p.toMeasure z₁ - strictCdf p.toMeasure x) := by linarith
  have hzy : 0 < 1 - (cdf p.toMeasure z₁ - strictCdf p.toMeasure y₁) := by linarith
  have hxy : 0 < 1 - (cdf p.toMeasure x - strictCdf p.toMeasure y₁) := by linarith
  refine ⟨hpx, ?_⟩; fin_cases r <;> dsimp only [discreteRecordKernel3Term_def] <;>
    refine one_div_pos.mpr (mul_pos (mul_pos (mul_pos hpx ?_) ?_) ?_) <;> assumption
/-- Rational telescoping factorization of `discreteRecordKernel3` under support bounds. -/
theorem discreteRecordKernel3_eq_inv_prod {p : PMF ℝ} {x y₁ z₁ : ℝ}
    (h₁ : 0 < strictCdf p.toMeasure y₁) (h₂ : strictCdf p.toMeasure y₁ ≤ strictCdf p.toMeasure x)
    (h₃ : cdf p.toMeasure x ≤ cdf p.toMeasure z₁) (h₄ : cdf p.toMeasure z₁ < 1) :
    discreteRecordKernel3 p x y₁ z₁ =
      1 / (strictCdf p.toMeasure y₁ * strictCdf p.toMeasure x *
        (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁)) := by
  have hrel := strictCdf_add_toReal_pmf_eq_cdf p x
  have hp : (p x).toReal = cdf p.toMeasure x - strictCdf p.toMeasure x := by linarith
  have ⟨hsy, hsx⟩ : strictCdf p.toMeasure y₁ ≠ 0 ∧ strictCdf p.toMeasure x ≠ 0 :=
    ⟨by linarith, by linarith⟩
  have hpx : 1 - (cdf p.toMeasure x - strictCdf p.toMeasure x) ≠ 0 := by linarith
  have ⟨hz1, hx1⟩ : 1 - cdf p.toMeasure z₁ ≠ 0 ∧ 1 - cdf p.toMeasure x ≠ 0 :=
    ⟨by linarith, by linarith⟩
  have hzx : 1 - (cdf p.toMeasure z₁ - strictCdf p.toMeasure x) ≠ 0 := by linarith
  have hzy : 1 - (cdf p.toMeasure z₁ - strictCdf p.toMeasure y₁) ≠ 0 := by linarith
  have hxy : 1 - (cdf p.toMeasure x - strictCdf p.toMeasure y₁) ≠ 0 := by linarith
  rw [discreteRecordKernel3_def]; dsimp only; rw [hp]; field_simp; ring
end KernelsAndTelescoping

end Papers.arxiv_2109_04577
