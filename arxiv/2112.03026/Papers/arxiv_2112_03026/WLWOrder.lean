module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı,
   and Peide Liu, "On the algebraic structures of the space of interval-valued intuitionistic
   fuzzy numbers", arXiv:2112.03026 (v1), https://arxiv.org/abs/2112.03026. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2112_03026.IVIFN
public import Papers.arxiv_2112_03026.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Membership and Hesitation Uncertainty Indices, WLW Total Order, and Complete Chain

This module formalizes Section 4 of Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu,
*"On the algebraic structures of the space of interval-valued intuitionistic fuzzy numbers"*
(`arXiv:2112.03026v1`):

1. **Membership and hesitation uncertainty indices**: defines `Fuzzy.IVIFN.memUncertainty`
   (`T(α)`) and `Fuzzy.IVIFN.hesitationUncertainty` (`G(α)`), along with their range,
   extremal-value, and continuity properties.
2. **The WLW order `≤_WLW`**: defines the strict and non-strict ranking relations
   `Fuzzy.IVIFN.ltWLW` and `Fuzzy.IVIFN.leWLW` via the prioritized tuple `(S, H, T, G)`,
   proves transitivity, total order (`Fuzzy.IVIFN.isLinearOrder_leWLW`), extremal elements, and
   admissibility (`Fuzzy.IVIFN.isAdmissibleOrder_leWLW`).
3. **Complete chain**: proves that every subset of `IVIFN` admits a least upper bound and a
   greatest lower bound under `≤_WLW` (`Fuzzy.IVIFN.exists_isLUB_leWLW`,
   `Fuzzy.IVIFN.exists_isGLB_leWLW`) and equips `Fuzzy.IVIFNWLW` with a `CompleteLinearOrder`
   instance (`Fuzzy.IVIFNWLW.isCompleteChain`).

## Main declarations

* `Fuzzy.IVIFN.memUncertainty`, `Fuzzy.IVIFN.hesitationUncertainty`
* `Fuzzy.IVIFN.ltWLW`, `Fuzzy.IVIFN.leWLW`, `Fuzzy.IVIFN.wlwVec`
* `Fuzzy.IVIFN.leWLW_trans`, `Fuzzy.IVIFN.isLinearOrder_leWLW`,
  `Fuzzy.IVIFN.isStrictTotalOrder_ltWLW`
* `Fuzzy.IVIFN.botIVIFN_leWLW`, `Fuzzy.IVIFN.leWLW_topIVIFN`,
  `Fuzzy.IVIFN.isAdmissibleOrder_leWLW`
* `Fuzzy.IVIFN.exists_isLUB_leWLW`, `Fuzzy.IVIFN.exists_isGLB_leWLW`
* `Fuzzy.IVIFNWLW`, `Fuzzy.IVIFNWLW.instCompleteLinearOrder`, `Fuzzy.IVIFNWLW.isCompleteChain`

## Source correspondence

* Section 4, Definition 4.1: `Fuzzy.IVIFN.memUncertainty`, `Fuzzy.IVIFN.hesitationUncertainty`.
* Section 4, Definition 4.2: `Fuzzy.IVIFN.ltWLW`, `Fuzzy.IVIFN.leWLW`.
* Section 4, Remark 4: `Fuzzy.IVIFN.leWLW_trans`, `Fuzzy.IVIFN.isLinearOrder_leWLW`,
  `Fuzzy.IVIFN.isStrictTotalOrder_ltWLW`.
* Section 4, Theorem 4.1: `Fuzzy.IVIFN.exists_isLUB_leWLW`,
  `Fuzzy.IVIFN.exists_isGLB_leWLW`, `Fuzzy.IVIFNWLW.instCompleteLinearOrder`,
  `Fuzzy.IVIFNWLW.isCompleteChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Fuzzy

namespace IVIFN

section UncertaintyIndices

/-- Membership uncertainty index `T(α) = (μ^R - μ^L) - (ν^R - ν^L)`. -/
noncomputable def memUncertainty (α : IVIFN) : ℝ :=
  (α.muR - α.muL) - (α.nuR - α.nuL)

theorem memUncertainty_def (α : IVIFN) :
    α.memUncertainty = (α.muR - α.muL) - (α.nuR - α.nuL) := (rfl)

/-- Hesitation uncertainty index `G(α) = (μ^R - μ^L) + (ν^R - ν^L)`. -/
noncomputable def hesitationUncertainty (α : IVIFN) : ℝ :=
  (α.muR - α.muL) + (α.nuR - α.nuL)

theorem hesitationUncertainty_def (α : IVIFN) :
    α.hesitationUncertainty = (α.muR - α.muL) + (α.nuR - α.nuL) := (rfl)

theorem zero_le_hesitationUncertainty (α : IVIFN) : 0 ≤ α.hesitationUncertainty := by
  rw [hesitationUncertainty_def]
  linarith [α.muL_le_muR, α.nuL_le_nuR]

theorem memUncertainty_mem_Icc (α : IVIFN) : α.memUncertainty ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [memUncertainty_def]
  refine ⟨?_, ?_⟩ <;> linarith [α.zero_le_muL, α.muL_le_muR, α.muR_le_one,
    α.zero_le_nuL, α.nuL_le_nuR, α.nuR_le_one]

theorem hesitationUncertainty_mem_Icc (α : IVIFN) :
    α.hesitationUncertainty ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨α.zero_le_hesitationUncertainty, ?_⟩
  rw [hesitationUncertainty_def]
  linarith [α.zero_le_muL, α.zero_le_nuL, α.muR_add_nuR_le_one]

@[simp] theorem memUncertainty_botIVIFN : botIVIFN.memUncertainty = 0 := by
  rw [memUncertainty_def]
  norm_num

@[simp] theorem hesitationUncertainty_botIVIFN : botIVIFN.hesitationUncertainty = 0 := by
  rw [hesitationUncertainty_def]
  norm_num

@[simp] theorem memUncertainty_topIVIFN : topIVIFN.memUncertainty = 0 := by
  rw [memUncertainty_def]
  norm_num

@[simp] theorem hesitationUncertainty_topIVIFN : topIVIFN.hesitationUncertainty = 0 := by
  rw [hesitationUncertainty_def]
  norm_num

theorem continuous_memUncertainty : Continuous memUncertainty :=
  (continuous_muR.sub continuous_muL).sub (continuous_nuR.sub continuous_nuL)

theorem continuous_hesitationUncertainty : Continuous hesitationUncertainty :=
  (continuous_muR.sub continuous_muL).add (continuous_nuR.sub continuous_nuL)

end UncertaintyIndices

section WLWOrder

/-- Strict ranking relation `<_WLW` on IVIFNs comparing `(S, H, T, G)` lexicographically. -/
def ltWLW (α₁ α₂ : IVIFN) : Prop :=
  α₁.score < α₂.score ∨
    (α₁.score = α₂.score ∧
      (α₁.accuracy < α₂.accuracy ∨
        (α₁.accuracy = α₂.accuracy ∧
          (α₁.memUncertainty < α₂.memUncertainty ∨
            (α₁.memUncertainty = α₂.memUncertainty ∧
              α₁.hesitationUncertainty < α₂.hesitationUncertainty)))))

theorem ltWLW_def (α₁ α₂ : IVIFN) :
    ltWLW α₁ α₂ ↔
      α₁.score < α₂.score ∨
        (α₁.score = α₂.score ∧
          (α₁.accuracy < α₂.accuracy ∨
            (α₁.accuracy = α₂.accuracy ∧
              (α₁.memUncertainty < α₂.memUncertainty ∨
                (α₁.memUncertainty = α₂.memUncertainty ∧
                  α₁.hesitationUncertainty < α₂.hesitationUncertainty))))) :=
  Iff.rfl

/-- Non-strict ranking relation `≤_WLW` on IVIFNs: `α₁ <_WLW α₂` or `α₁ = α₂`. -/
def leWLW (α₁ α₂ : IVIFN) : Prop :=
  ltWLW α₁ α₂ ∨ α₁ = α₂

theorem leWLW_def (α₁ α₂ : IVIFN) :
    leWLW α₁ α₂ ↔ ltWLW α₁ α₂ ∨ α₁ = α₂ :=
  Iff.rfl

/-- Coordinate map `(S(α), H(α), T(α), G(α))` into `Fin 4 → ℝ` representing `≤_WLW`. -/
noncomputable def wlwVec (α : IVIFN) : Fin 4 → ℝ
  | 0 => α.score
  | 1 => α.accuracy
  | 2 => α.memUncertainty
  | 3 => α.hesitationUncertainty

@[simp] theorem wlwVec_zero (α : IVIFN) : α.wlwVec 0 = α.score := (rfl)
@[simp] theorem wlwVec_one (α : IVIFN) : α.wlwVec 1 = α.accuracy := (rfl)
@[simp] theorem wlwVec_two (α : IVIFN) : α.wlwVec 2 = α.memUncertainty := (rfl)
@[simp] theorem wlwVec_three (α : IVIFN) : α.wlwVec 3 = α.hesitationUncertainty := (rfl)

theorem continuous_wlwVec : Continuous wlwVec := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_score
  · exact continuous_accuracy
  · exact continuous_memUncertainty
  · exact continuous_hesitationUncertainty

/-- Invertibility of the linear map `(μ^L, μ^R, ν^L, ν^R) ↦ (S, H, T, G)` on IVIFNs. -/
theorem injective_wlwVec : Function.Injective wlwVec := by
  intro α₁ α₂ h
  have hs : α₁.score = α₂.score := congrFun h 0
  have hh : α₁.accuracy = α₂.accuracy := congrFun h 1
  have ht : α₁.memUncertainty = α₂.memUncertainty := congrFun h 2
  have hg : α₁.hesitationUncertainty = α₂.hesitationUncertainty := congrFun h 3
  rw [score_def, score_def] at hs
  rw [accuracy_def, accuracy_def] at hh
  rw [memUncertainty_def, memUncertainty_def] at ht
  rw [hesitationUncertainty_def, hesitationUncertainty_def] at hg
  exact IVIFN.ext (by linarith) (by linarith) (by linarith) (by linarith)

private abbrev consReal {n : ℕ} (x₀ : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) x₀ x

private lemma piLex_fin_cons_lt_iff {n : ℕ} {x₀ y₀ : ℝ} {x y : Fin n → ℝ} :
    toLex (consReal x₀ x) < toLex (consReal y₀ y) ↔
      x₀ < y₀ ∨ x₀ = y₀ ∧ toLex x < toLex y :=
  Fin.pi_lex_lt_cons_cons (α := fun _ ↦ ℝ) (fun {_} ↦ (· < ·))

private lemma piLex_fin_zero_lt_iff {x y : Fin 0 → ℝ} :
    toLex x < toLex y ↔ False := by
  refine ⟨fun h ↦ ?_, False.elim⟩
  have hxy : x = y := funext fun i ↦ Fin.elim0 i
  rw [hxy] at h
  exact lt_irrefl _ h

private lemma wlwVec_eq_cons (α : IVIFN) :
    α.wlwVec =
      consReal α.score
        (consReal α.accuracy
          (consReal α.memUncertainty (consReal α.hesitationUncertainty Fin.elim0))) := by
  ext i
  fin_cases i <;> rfl

/-- Characterization of `<_WLW` via the lexicographic order on `Fin 4 → ℝ`. -/
theorem ltWLW_iff_toLex_lt (α₁ α₂ : IVIFN) :
    ltWLW α₁ α₂ ↔ toLex (wlwVec α₁) < toLex (wlwVec α₂) := by
  rw [wlwVec_eq_cons α₁, wlwVec_eq_cons α₂, ltWLW_def]
  simp only [piLex_fin_cons_lt_iff, piLex_fin_zero_lt_iff, and_false, or_false]

/-- Characterization of `≤_WLW` via the lexicographic order on `Fin 4 → ℝ`. -/
theorem leWLW_iff_toLex_le (α₁ α₂ : IVIFN) :
    leWLW α₁ α₂ ↔ toLex (wlwVec α₁) ≤ toLex (wlwVec α₂) := by
  rw [leWLW_def, le_iff_lt_or_eq, ltWLW_iff_toLex_lt]
  exact or_congr_right ⟨fun h ↦ h ▸ rfl, fun h ↦ injective_wlwVec (congrArg ofLex h)⟩

theorem ltWLW_iff_leWLW_and_not_leWLW (α₁ α₂ : IVIFN) :
    ltWLW α₁ α₂ ↔ leWLW α₁ α₂ ∧ ¬leWLW α₂ α₁ := by
  rw [ltWLW_iff_toLex_lt, leWLW_iff_toLex_le, leWLW_iff_toLex_le]
  exact lt_iff_le_not_ge

theorem leWLW_iff_lex (α₁ α₂ : IVIFN) :
    leWLW α₁ α₂ ↔
      α₁.score < α₂.score ∨
        (α₁.score = α₂.score ∧
          (α₁.accuracy < α₂.accuracy ∨
            (α₁.accuracy = α₂.accuracy ∧
              (α₁.memUncertainty < α₂.memUncertainty ∨
                (α₁.memUncertainty = α₂.memUncertainty ∧
                  α₁.hesitationUncertainty ≤ α₂.hesitationUncertainty))))) := by
  rw [leWLW_def, ltWLW_def]
  constructor
  · rintro (h | rfl)
    · rcases h with h | ⟨hs, h | ⟨hh, h | ⟨ht, hg⟩⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hs, Or.inl h⟩
      · exact Or.inr ⟨hs, Or.inr ⟨hh, Or.inl h⟩⟩
      · exact Or.inr ⟨hs, Or.inr ⟨hh, Or.inr ⟨ht, hg.le⟩⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  · rintro (h | ⟨hs, h | ⟨hh, h | ⟨ht, hg⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hs, Or.inl h⟩)
    · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨hh, Or.inl h⟩⟩)
    · rcases lt_or_eq_of_le hg with hlt | heq
      · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨hh, Or.inr ⟨ht, hlt⟩⟩⟩)
      · refine Or.inr (injective_wlwVec ?_)
        ext i
        fin_cases i <;> assumption

theorem leWLW_refl (α : IVIFN) : leWLW α α :=
  Or.inr rfl

theorem leWLW_trans {α₁ α₂ α₃ : IVIFN} (h12 : leWLW α₁ α₂) (h23 : leWLW α₂ α₃) :
    leWLW α₁ α₃ := by
  rw [leWLW_iff_toLex_le] at h12 h23 ⊢
  exact h12.trans h23

theorem leWLW_antisymm {α₁ α₂ : IVIFN} (h12 : leWLW α₁ α₂) (h21 : leWLW α₂ α₁) :
    α₁ = α₂ := by
  rw [leWLW_iff_toLex_le] at h12 h21
  exact injective_wlwVec (congrArg ofLex (le_antisymm h12 h21))

theorem leWLW_total (α₁ α₂ : IVIFN) : leWLW α₁ α₂ ∨ leWLW α₂ α₁ := by
  rw [leWLW_iff_toLex_le, leWLW_iff_toLex_le]
  exact le_total _ _

/-- `≤_WLW` is a total order on `IVIFN`. -/
theorem isLinearOrder_leWLW : IsLinearOrder IVIFN leWLW where
  refl := leWLW_refl
  trans _ _ _ := leWLW_trans
  antisymm _ _ := leWLW_antisymm
  total := leWLW_total

/-- `<_WLW` is a strict total order on `IVIFN`. -/
theorem isStrictTotalOrder_ltWLW : IsStrictTotalOrder IVIFN ltWLW where
  irrefl α h := by
    rw [ltWLW_iff_toLex_lt] at h
    exact lt_irrefl _ h
  trans α₁ α₂ α₃ h12 h23 := by
    rw [ltWLW_iff_toLex_lt] at h12 h23 ⊢
    exact h12.trans h23
  trichotomous α₁ α₂ h12 h21 := by
    rw [ltWLW_iff_toLex_lt] at h12 h21
    rcases lt_trichotomy (toLex (wlwVec α₁)) (toLex (wlwVec α₂)) with h | h | h
    · exact absurd h h12
    · exact injective_wlwVec (congrArg ofLex h)
    · exact absurd h h21

/-- `⟨[0, 0], [1, 1]⟩` is the bottom element of `IVIFN` under `≤_WLW`. -/
theorem botIVIFN_leWLW (α : IVIFN) : leWLW botIVIFN α := by
  rw [leWLW_iff_lex]
  rcases lt_or_eq_of_le α.score_mem_Icc.1 with hlt | heq
  · exact Or.inl (by simpa using hlt)
  · have hα : α = botIVIFN := (score_eq_neg_one_iff α).mp heq.symm
    subst hα
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

/-- `⟨[1, 1], [0, 0]⟩` is the top element of `IVIFN` under `≤_WLW`. -/
theorem leWLW_topIVIFN (α : IVIFN) : leWLW α topIVIFN := by
  rw [leWLW_iff_lex]
  rcases lt_or_eq_of_le α.score_mem_Icc.2 with hlt | heq
  · exact Or.inl (by simpa using hlt)
  · have hα : α = topIVIFN := (score_eq_one_iff α).mp heq
    subst hα
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

/-- The WLW order `≤_WLW` is an admissible order on `IVIFN` (refining `⊆`). -/
theorem isAdmissibleOrder_leWLW : IsAdmissibleOrder leWLW := by
  refine ⟨isLinearOrder_leWLW, fun α β hsub ↦ ?_⟩
  rw [subset_iff] at hsub
  obtain ⟨hmuL, hmuR, hnuL, hnuR⟩ := hsub
  have hs_le : α.score ≤ β.score := by
    rw [score_def, score_def]
    linarith
  rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
  · exact Or.inl (Or.inl hs_lt)
  · have hsum_eq : α.muL + α.muR - β.muL - β.muR = α.nuL + α.nuR - β.nuL - β.nuR := by
      rw [score_def, score_def] at hs_eq
      linarith
    have hh_le : α.accuracy ≤ β.accuracy := by
      rw [accuracy_def, accuracy_def]
      linarith
    rcases lt_or_eq_of_le hh_le with hh_lt | hh_eq
    · exact Or.inl (Or.inr ⟨hs_eq, Or.inl hh_lt⟩)
    · have hmu_eq : α.muL + α.muR = β.muL + β.muR := by
        rw [accuracy_def, accuracy_def] at hh_eq
        linarith
      have hnu_eq : α.nuL + α.nuR = β.nuL + β.nuR := by
        linarith
      exact Or.inr (IVIFN.ext (by linarith) (by linarith) (by linarith) (by linarith))

/-- Every nonempty subset of `IVIFN` admits a least upper bound under `≤_WLW`. -/
theorem exists_isLUB_leWLW_of_nonempty {Ω : Set IVIFN} (hΩ : Ω.Nonempty) :
    ∃ u : IVIFN, (∀ α ∈ Ω, leWLW α u) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leWLW α v) → leWLW u v := by
  obtain ⟨u, hub, hlub⟩ :=
    Order.exists_isLUB_of_continuous_lex wlwVec continuous_wlwVec hΩ
  refine ⟨u, fun α hα ↦ (leWLW_iff_toLex_le α u).mpr (hub α hα), fun v hv ↦ ?_⟩
  exact (leWLW_iff_toLex_le u v).mpr (hlub v fun α hα ↦ (leWLW_iff_toLex_le α v).mp (hv α hα))

end WLWOrder

end IVIFN

/-- Type synonym for `IVIFN` equipped with the complete linear order `≤_WLW`. -/
def IVIFNWLW : Type := IVIFN

namespace IVIFNWLW

/-- Embed an `IVIFN` into `IVIFNWLW`. -/
def toWLW (α : IVIFN) : IVIFNWLW := α

/-- Project an element of `IVIFNWLW` back to `IVIFN`. -/
def ofWLW (α : IVIFNWLW) : IVIFN := α

@[simp] theorem toWLW_ofWLW (α : IVIFNWLW) : toWLW (ofWLW α) = α := (rfl)
@[simp] theorem ofWLW_toWLW (α : IVIFN) : ofWLW (toWLW α) = α := (rfl)

theorem toWLW_injective : Function.Injective toWLW := fun _ _ h ↦ h
theorem ofWLW_injective : Function.Injective ofWLW := fun _ _ h ↦ h

instance : Inhabited IVIFNWLW := ⟨toWLW IVIFN.botIVIFN⟩

instance : Nontrivial IVIFNWLW :=
  ⟨⟨toWLW IVIFN.botIVIFN, toWLW IVIFN.topIVIFN,
    fun h ↦ IVIFN.botIVIFN_ne_topIVIFN (toWLW_injective h)⟩⟩

noncomputable instance instLinearOrder : LinearOrder IVIFNWLW where
  le a b := IVIFN.leWLW (ofWLW a) (ofWLW b)
  lt a b := IVIFN.ltWLW (ofWLW a) (ofWLW b)
  le_refl a := IVIFN.leWLW_refl (ofWLW a)
  le_trans _ _ _ := IVIFN.leWLW_trans
  le_antisymm _ _ hab hba := ofWLW_injective (IVIFN.leWLW_antisymm hab hba)
  le_total a b := IVIFN.leWLW_total (ofWLW a) (ofWLW b)
  lt_iff_le_not_ge a b := IVIFN.ltWLW_iff_leWLW_and_not_leWLW (ofWLW a) (ofWLW b)
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

theorem le_iff (a b : IVIFNWLW) : a ≤ b ↔ IVIFN.leWLW (ofWLW a) (ofWLW b) := Iff.rfl

theorem lt_iff (a b : IVIFNWLW) : a < b ↔ IVIFN.ltWLW (ofWLW a) (ofWLW b) := Iff.rfl

instance instBoundedOrder : BoundedOrder IVIFNWLW where
  bot := toWLW IVIFN.botIVIFN
  top := toWLW IVIFN.topIVIFN
  bot_le a := IVIFN.botIVIFN_leWLW (ofWLW a)
  le_top a := IVIFN.leWLW_topIVIFN (ofWLW a)

@[simp] theorem bot_eq : (⊥ : IVIFNWLW) = toWLW IVIFN.botIVIFN := (rfl)

@[simp] theorem top_eq : (⊤ : IVIFNWLW) = toWLW IVIFN.topIVIFN := (rfl)

/-- `(IVIFNWLW, ≤_WLW)` forms a `CompleteLinearOrder`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder IVIFNWLW :=
  Order.completeLinearOrderOfExistsIsLUB fun A hA ↦ by
    obtain ⟨u, hub, hlub⟩ := IVIFN.exists_isLUB_leWLW_of_nonempty (hA.image ofWLW)
    refine ⟨toWLW u, fun a ha ↦ hub (ofWLW a) ⟨a, ha, rfl⟩, fun v hv ↦ ?_⟩
    exact hlub (ofWLW v) fun _ ⟨a, ha, heq⟩ ↦ by rw [← heq]; exact hv ha

/-- `(Θ̃, ≤_WLW)` is a complete chain. -/
theorem isCompleteChain : Order.IsCompleteChain IVIFNWLW :=
  Order.isCompleteChain_of_completeLinearOrder IVIFNWLW

end IVIFNWLW

namespace IVIFN

/-- Every subset of `IVIFN` (empty or nonempty) admits a least upper bound under `≤_WLW`. -/
theorem exists_isLUB_leWLW (Ω : Set IVIFN) :
    ∃ u : IVIFN, (∀ α ∈ Ω, leWLW α u) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leWLW α v) → leWLW u v := by
  let S : Set IVIFNWLW := IVIFNWLW.toWLW '' Ω
  refine ⟨IVIFNWLW.ofWLW (sSup S), fun α hα ↦ ?_, fun v hv ↦ ?_⟩
  · exact (isLUB_sSup S).1 ⟨α, hα, rfl⟩
  · exact (isLUB_sSup S).2 fun _ ⟨α, hα, heq⟩ ↦ by rw [← heq]; exact hv α hα

/-- Every subset of `IVIFN` (empty or nonempty) admits a greatest lower bound under `≤_WLW`. -/
theorem exists_isGLB_leWLW (Ω : Set IVIFN) :
    ∃ l : IVIFN, (∀ α ∈ Ω, leWLW l α) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leWLW v α) → leWLW v l := by
  let S : Set IVIFNWLW := IVIFNWLW.toWLW '' Ω
  refine ⟨IVIFNWLW.ofWLW (sInf S), fun α hα ↦ ?_, fun v hv ↦ ?_⟩
  · exact (isGLB_sInf S).1 ⟨α, hα, rfl⟩
  · exact (isGLB_sInf S).2 fun _ ⟨α, hα, heq⟩ ↦ by rw [← heq]; exact hv α hα

end IVIFN

end Fuzzy
