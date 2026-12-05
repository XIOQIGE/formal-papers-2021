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
# Entropy Functions, HZX Total Order, Complete Chain, and Admissibility

This module formalizes Section 3 of Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu,
*"On the algebraic structures of the space of interval-valued intuitionistic fuzzy numbers"*
(`arXiv:2112.03026v1`):

1. **Three entropy functions**: defines `Fuzzy.IVIFN.entropy1` (`E_1`), `Fuzzy.IVIFN.entropy2`
   (`E_2`), and `Fuzzy.IVIFN.entropy3` (`E_3`), establishes `E_1(α) + H(α) = 1` showing how
   `E_1` is replaced by the accuracy function `H`, and proves range and continuity properties.
2. **The HZX order `≤_HZX`**: defines the strict and non-strict ranking relations
   `Fuzzy.IVIFN.ltHZX` and `Fuzzy.IVIFN.leHZX` via the prioritized tuple `(S, H, E_2, E_3)`,
   proves that `≤_HZX` is a total order (`Fuzzy.IVIFN.isLinearOrder_leHZX`), and identifies
   `Fuzzy.IVIFN.botIVIFN` and `Fuzzy.IVIFN.topIVIFN` as its minimum and maximum elements.
3. **Complete chain and admissibility**: equips the type synonym `Fuzzy.IVIFNHZX` with a
   `CompleteLinearOrder` instance (`Fuzzy.IVIFNHZX.isCompleteChain`) and proves that `≤_HZX` is
   an admissible order refines `⊆` (`Fuzzy.IVIFN.isAdmissibleOrder_leHZX`).
4. **Decomposition theorem and Zadeh's extension principle**: establishes the level-cut
   decomposition `Fuzzy.IVIFS.decomposition_hzx` and Zadeh's extension mapping
   `Fuzzy.IVIFS.zadehExtensionHZX` for IVIFSs.

## Main declarations

* `Fuzzy.IVIFN.entropy1`, `Fuzzy.IVIFN.entropy2`, `Fuzzy.IVIFN.entropy3`
* `Fuzzy.IVIFN.entropy1_add_accuracy`, `Fuzzy.IVIFN.accuracy_lt_iff_entropy1_gt`
* `Fuzzy.IVIFN.ltHZX`, `Fuzzy.IVIFN.leHZX`, `Fuzzy.IVIFN.hzxVec`
* `Fuzzy.IVIFN.isLinearOrder_leHZX`, `Fuzzy.IVIFN.isStrictTotalOrder_ltHZX`
* `Fuzzy.IVIFN.botIVIFN_leHZX`, `Fuzzy.IVIFN.leHZX_topIVIFN`
* `Fuzzy.IVIFN.exists_isLUB_leHZX`, `Fuzzy.IVIFN.exists_isGLB_leHZX`
* `Fuzzy.IVIFN.isAdmissibleOrder_leHZX`
* `Fuzzy.IVIFNHZX`, `Fuzzy.IVIFNHZX.instCompleteLinearOrder`, `Fuzzy.IVIFNHZX.isCompleteChain`
* `Fuzzy.IVIFS.levelCutHZX`, `Fuzzy.IVIFS.decomposition_hzx`,
  `Fuzzy.IVIFS.decomposition_hzx_isLUB`, `Fuzzy.IVIFS.zadehExtensionHZX`,
  `Fuzzy.IVIFS.zadehExtensionHZX_eq_sSup`

## Source correspondence

* Section 3, Definition 3.1: `Fuzzy.IVIFN.entropy1`, `Fuzzy.IVIFN.entropy2`,
  `Fuzzy.IVIFN.entropy3`.
* Section 3, Remark 1: `Fuzzy.IVIFN.entropy1_add_accuracy`,
  `Fuzzy.IVIFN.entropy1_eq_one_sub_accuracy`, `Fuzzy.IVIFN.accuracy_lt_iff_entropy1_gt`.
* Section 3, Definition 3.2: `Fuzzy.IVIFN.ltHZX`, `Fuzzy.IVIFN.leHZX`.
* Section 3, Theorem 3.1: `Fuzzy.IVIFN.isLinearOrder_leHZX`,
  `Fuzzy.IVIFN.isStrictTotalOrder_ltHZX`.
* Section 3, Remark 2: `Fuzzy.IVIFN.botIVIFN_leHZX`,
  `Fuzzy.IVIFN.leHZX_topIVIFN`.
* Section 3, Theorem 3.2: `Fuzzy.IVIFN.exists_isLUB_leHZX`,
  `Fuzzy.IVIFN.exists_isGLB_leHZX`, `Fuzzy.IVIFNHZX.instCompleteLinearOrder`,
  `Fuzzy.IVIFNHZX.isCompleteChain`.
* Section 3, Theorem 3.3: `Fuzzy.IVIFN.isAdmissibleOrder_leHZX`.
* Section 3, Remark 3: `Fuzzy.IVIFS.levelCutHZX`, `Fuzzy.IVIFS.decomposition_hzx`,
  `Fuzzy.IVIFS.decomposition_hzx_isLUB`, `Fuzzy.IVIFS.zadehExtensionHZX`,
  `Fuzzy.IVIFS.zadehExtensionHZX_eq_sSup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Fuzzy

namespace IVIFN

section Entropy

/-- First entropy function `E_1(α) = (1 - μ^L - μ^R) / 2 + (1 - ν^L - ν^R) / 2`. -/
noncomputable def entropy1 (α : IVIFN) : ℝ :=
  (1 - α.muL - α.muR) / 2 + (1 - α.nuL - α.nuR) / 2

theorem entropy1_def (α : IVIFN) :
    α.entropy1 = (1 - α.muL - α.muR) / 2 + (1 - α.nuL - α.nuR) / 2 := (rfl)

/-- Second entropy function `E_2(α) = (μ^R - μ^L + ν^R - ν^L) / 2`. -/
noncomputable def entropy2 (α : IVIFN) : ℝ :=
  (α.muR - α.muL + α.nuR - α.nuL) / 2

theorem entropy2_def (α : IVIFN) :
    α.entropy2 = (α.muR - α.muL + α.nuR - α.nuL) / 2 := (rfl)

/-- Third entropy function `E_3(α) = μ^R - μ^L`. -/
noncomputable def entropy3 (α : IVIFN) : ℝ :=
  α.muR - α.muL

theorem entropy3_def (α : IVIFN) :
    α.entropy3 = α.muR - α.muL := (rfl)

/-- Complementarity between `E_1` and the accuracy function `H`: `E_1(α) + H(α) = 1`. -/
theorem entropy1_add_accuracy (α : IVIFN) : α.entropy1 + α.accuracy = 1 := by
  rw [entropy1_def, accuracy_def]
  ring

theorem entropy1_eq_one_sub_accuracy (α : IVIFN) : α.entropy1 = 1 - α.accuracy := by
  linarith [α.entropy1_add_accuracy]

theorem accuracy_lt_iff_entropy1_gt (α₁ α₂ : IVIFN) :
    α₁.accuracy < α₂.accuracy ↔ α₂.entropy1 < α₁.entropy1 := by
  rw [entropy1_eq_one_sub_accuracy, entropy1_eq_one_sub_accuracy]
  constructor <;> intro h <;> linarith

theorem accuracy_eq_iff_entropy1_eq (α₁ α₂ : IVIFN) :
    α₁.accuracy = α₂.accuracy ↔ α₁.entropy1 = α₂.entropy1 := by
  rw [entropy1_eq_one_sub_accuracy, entropy1_eq_one_sub_accuracy]
  constructor <;> intro h <;> linarith

theorem entropy1_mem_Icc (α : IVIFN) : α.entropy1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [entropy1_eq_one_sub_accuracy]
  obtain ⟨h0, h1⟩ := α.accuracy_mem_Icc
  exact ⟨by linarith, by linarith⟩

theorem zero_le_entropy2 (α : IVIFN) : 0 ≤ α.entropy2 := by
  rw [entropy2_def]
  linarith [α.muL_le_muR, α.nuL_le_nuR]

theorem entropy2_mem_Icc (α : IVIFN) : α.entropy2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨α.zero_le_entropy2, ?_⟩
  rw [entropy2_def]
  linarith [α.zero_le_muL, α.zero_le_nuL, α.muR_add_nuR_le_one]

theorem zero_le_entropy3 (α : IVIFN) : 0 ≤ α.entropy3 := by
  rw [entropy3_def]
  linarith [α.muL_le_muR]

theorem entropy3_mem_Icc (α : IVIFN) : α.entropy3 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨α.zero_le_entropy3, ?_⟩
  rw [entropy3_def]
  linarith [α.zero_le_muL, α.muR_le_one]

@[simp] theorem entropy2_botIVIFN : botIVIFN.entropy2 = 0 := by
  rw [entropy2_def]
  norm_num

@[simp] theorem entropy3_botIVIFN : botIVIFN.entropy3 = 0 := by
  rw [entropy3_def]
  norm_num

@[simp] theorem entropy2_topIVIFN : topIVIFN.entropy2 = 0 := by
  rw [entropy2_def]
  norm_num

@[simp] theorem entropy3_topIVIFN : topIVIFN.entropy3 = 0 := by
  rw [entropy3_def]
  norm_num

theorem continuous_entropy1 : Continuous entropy1 :=
  (((continuous_const.sub continuous_muL).sub continuous_muR).div_const 2).add
    (((continuous_const.sub continuous_nuL).sub continuous_nuR).div_const 2)

theorem continuous_entropy2 : Continuous entropy2 :=
  (((continuous_muR.sub continuous_muL).add continuous_nuR).sub continuous_nuL).div_const 2

theorem continuous_entropy3 : Continuous entropy3 :=
  continuous_muR.sub continuous_muL

end Entropy

section HZXOrder

/-- Strict ranking relation `<_HZX` on IVIFNs comparing `(S, H, E_2, E_3)` lexicographically. -/
def ltHZX (α₁ α₂ : IVIFN) : Prop :=
  α₁.score < α₂.score ∨
    (α₁.score = α₂.score ∧
      (α₁.accuracy < α₂.accuracy ∨
        (α₁.accuracy = α₂.accuracy ∧
          (α₁.entropy2 < α₂.entropy2 ∨
            (α₁.entropy2 = α₂.entropy2 ∧ α₁.entropy3 < α₂.entropy3)))))

theorem ltHZX_def (α₁ α₂ : IVIFN) :
    ltHZX α₁ α₂ ↔
      α₁.score < α₂.score ∨
        (α₁.score = α₂.score ∧
          (α₁.accuracy < α₂.accuracy ∨
            (α₁.accuracy = α₂.accuracy ∧
              (α₁.entropy2 < α₂.entropy2 ∨
                (α₁.entropy2 = α₂.entropy2 ∧ α₁.entropy3 < α₂.entropy3))))) :=
  Iff.rfl

/-- Non-strict ranking relation `≤_HZX` on IVIFNs: `α₁ <_HZX α₂` or `α₁ = α₂`. -/
def leHZX (α₁ α₂ : IVIFN) : Prop :=
  ltHZX α₁ α₂ ∨ α₁ = α₂

theorem leHZX_def (α₁ α₂ : IVIFN) :
    leHZX α₁ α₂ ↔ ltHZX α₁ α₂ ∨ α₁ = α₂ :=
  Iff.rfl

/-- Coordinate map `(S(α), H(α), E_2(α), E_3(α))` into `Fin 4 → ℝ` representing `≤_HZX`. -/
noncomputable def hzxVec (α : IVIFN) : Fin 4 → ℝ
  | 0 => α.score
  | 1 => α.accuracy
  | 2 => α.entropy2
  | 3 => α.entropy3

@[simp] theorem hzxVec_zero (α : IVIFN) : α.hzxVec 0 = α.score := (rfl)
@[simp] theorem hzxVec_one (α : IVIFN) : α.hzxVec 1 = α.accuracy := (rfl)
@[simp] theorem hzxVec_two (α : IVIFN) : α.hzxVec 2 = α.entropy2 := (rfl)
@[simp] theorem hzxVec_three (α : IVIFN) : α.hzxVec 3 = α.entropy3 := (rfl)

theorem continuous_hzxVec : Continuous hzxVec := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_score
  · exact continuous_accuracy
  · exact continuous_entropy2
  · exact continuous_entropy3

/-- Invertibility of the linear map `(μ^L, μ^R, ν^L, ν^R) ↦ (S, H, E_2, E_3)` on IVIFNs. -/
theorem injective_hzxVec : Function.Injective hzxVec := by
  intro α₁ α₂ h
  have hs : α₁.score = α₂.score := congrFun h 0
  have hh : α₁.accuracy = α₂.accuracy := congrFun h 1
  have he2 : α₁.entropy2 = α₂.entropy2 := congrFun h 2
  have he3 : α₁.entropy3 = α₂.entropy3 := congrFun h 3
  rw [score_def, score_def] at hs
  rw [accuracy_def, accuracy_def] at hh
  rw [entropy2_def, entropy2_def] at he2
  rw [entropy3_def, entropy3_def] at he3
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

private lemma hzxVec_eq_cons (α : IVIFN) :
    α.hzxVec =
      consReal α.score
        (consReal α.accuracy (consReal α.entropy2 (consReal α.entropy3 Fin.elim0))) := by
  ext i
  fin_cases i <;> rfl

/-- Characterization of `<_HZX` via the lexicographic order on `Fin 4 → ℝ`. -/
theorem ltHZX_iff_toLex_lt (α₁ α₂ : IVIFN) :
    ltHZX α₁ α₂ ↔ toLex (hzxVec α₁) < toLex (hzxVec α₂) := by
  rw [hzxVec_eq_cons α₁, hzxVec_eq_cons α₂, ltHZX_def]
  simp only [piLex_fin_cons_lt_iff, piLex_fin_zero_lt_iff, and_false, or_false]

/-- Characterization of `≤_HZX` via the lexicographic order on `Fin 4 → ℝ`. -/
theorem leHZX_iff_toLex_le (α₁ α₂ : IVIFN) :
    leHZX α₁ α₂ ↔ toLex (hzxVec α₁) ≤ toLex (hzxVec α₂) := by
  rw [leHZX_def, le_iff_lt_or_eq, ltHZX_iff_toLex_lt]
  exact or_congr_right ⟨fun h ↦ h ▸ rfl, fun h ↦ injective_hzxVec (congrArg ofLex h)⟩

theorem ltHZX_iff_leHZX_and_not_leHZX (α₁ α₂ : IVIFN) :
    ltHZX α₁ α₂ ↔ leHZX α₁ α₂ ∧ ¬leHZX α₂ α₁ := by
  rw [ltHZX_iff_toLex_lt, leHZX_iff_toLex_le, leHZX_iff_toLex_le]
  exact lt_iff_le_not_ge

theorem leHZX_iff_lex (α₁ α₂ : IVIFN) :
    leHZX α₁ α₂ ↔
      α₁.score < α₂.score ∨
        (α₁.score = α₂.score ∧
          (α₁.accuracy < α₂.accuracy ∨
            (α₁.accuracy = α₂.accuracy ∧
              (α₁.entropy2 < α₂.entropy2 ∨
                (α₁.entropy2 = α₂.entropy2 ∧ α₁.entropy3 ≤ α₂.entropy3))))) := by
  rw [leHZX_def, ltHZX_def]
  constructor
  · rintro (h | rfl)
    · rcases h with h | ⟨hs, h | ⟨hh, h | ⟨he2, he3⟩⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hs, Or.inl h⟩
      · exact Or.inr ⟨hs, Or.inr ⟨hh, Or.inl h⟩⟩
      · exact Or.inr ⟨hs, Or.inr ⟨hh, Or.inr ⟨he2, he3.le⟩⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  · rintro (h | ⟨hs, h | ⟨hh, h | ⟨he2, he3⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hs, Or.inl h⟩)
    · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨hh, Or.inl h⟩⟩)
    · rcases lt_or_eq_of_le he3 with hlt | heq
      · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨hh, Or.inr ⟨he2, hlt⟩⟩⟩)
      · refine Or.inr (injective_hzxVec ?_)
        ext i
        fin_cases i <;> assumption

theorem leHZX_refl (α : IVIFN) : leHZX α α :=
  Or.inr rfl

theorem leHZX_trans {α₁ α₂ α₃ : IVIFN} (h12 : leHZX α₁ α₂) (h23 : leHZX α₂ α₃) :
    leHZX α₁ α₃ := by
  rw [leHZX_iff_toLex_le] at h12 h23 ⊢
  exact h12.trans h23

theorem leHZX_antisymm {α₁ α₂ : IVIFN} (h12 : leHZX α₁ α₂) (h21 : leHZX α₂ α₁) :
    α₁ = α₂ := by
  rw [leHZX_iff_toLex_le] at h12 h21
  exact injective_hzxVec (congrArg ofLex (le_antisymm h12 h21))

theorem leHZX_total (α₁ α₂ : IVIFN) : leHZX α₁ α₂ ∨ leHZX α₂ α₁ := by
  rw [leHZX_iff_toLex_le, leHZX_iff_toLex_le]
  exact le_total _ _

/-- `≤_HZX` is a total order on `IVIFN`. -/
theorem isLinearOrder_leHZX : IsLinearOrder IVIFN leHZX where
  refl := leHZX_refl
  trans _ _ _ := leHZX_trans
  antisymm _ _ := leHZX_antisymm
  total := leHZX_total

/-- `<_HZX` is a strict total order on `IVIFN`. -/
theorem isStrictTotalOrder_ltHZX : IsStrictTotalOrder IVIFN ltHZX where
  irrefl α h := by
    rw [ltHZX_iff_toLex_lt] at h
    exact lt_irrefl _ h
  trans α₁ α₂ α₃ h12 h23 := by
    rw [ltHZX_iff_toLex_lt] at h12 h23 ⊢
    exact h12.trans h23
  trichotomous α₁ α₂ h12 h21 := by
    rw [ltHZX_iff_toLex_lt] at h12 h21
    rcases lt_trichotomy (toLex (hzxVec α₁)) (toLex (hzxVec α₂)) with h | h | h
    · exact absurd h h12
    · exact injective_hzxVec (congrArg ofLex h)
    · exact absurd h h21

/-- `⟨[0, 0], [1, 1]⟩` is the bottom element of `IVIFN` under `≤_HZX`. -/
theorem botIVIFN_leHZX (α : IVIFN) : leHZX botIVIFN α := by
  rw [leHZX_iff_lex]
  rcases lt_or_eq_of_le α.score_mem_Icc.1 with hlt | heq
  · exact Or.inl (by simpa using hlt)
  · have hα : α = botIVIFN := (score_eq_neg_one_iff α).mp heq.symm
    subst hα
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

/-- `⟨[1, 1], [0, 0]⟩` is the top element of `IVIFN` under `≤_HZX`. -/
theorem leHZX_topIVIFN (α : IVIFN) : leHZX α topIVIFN := by
  rw [leHZX_iff_lex]
  rcases lt_or_eq_of_le α.score_mem_Icc.2 with hlt | heq
  · exact Or.inl (by simpa using hlt)
  · have hα : α = topIVIFN := (score_eq_one_iff α).mp heq
    subst hα
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

/-- Every nonempty subset of `IVIFN` admits a least upper bound under `≤_HZX`. -/
theorem exists_isLUB_leHZX_of_nonempty {Ω : Set IVIFN} (hΩ : Ω.Nonempty) :
    ∃ u : IVIFN, (∀ α ∈ Ω, leHZX α u) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leHZX α v) → leHZX u v := by
  obtain ⟨u, hub, hlub⟩ :=
    Order.exists_isLUB_of_continuous_lex hzxVec continuous_hzxVec hΩ
  refine ⟨u, fun α hα ↦ (leHZX_iff_toLex_le α u).mpr (hub α hα), fun v hv ↦ ?_⟩
  exact (leHZX_iff_toLex_le u v).mpr (hlub v fun α hα ↦ (leHZX_iff_toLex_le α v).mp (hv α hα))

/-- The HZX order `≤_HZX` is an admissible order on `IVIFN` (refining `⊆`). -/
theorem isAdmissibleOrder_leHZX : IsAdmissibleOrder leHZX := by
  refine ⟨isLinearOrder_leHZX, fun α β hsub ↦ ?_⟩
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

end HZXOrder

end IVIFN

/-- Type synonym for `IVIFN` equipped with the complete linear order `≤_HZX`. -/
def IVIFNHZX : Type := IVIFN

namespace IVIFNHZX

/-- Embed an `IVIFN` into `IVIFNHZX`. -/
def toHZX (α : IVIFN) : IVIFNHZX := α

/-- Project an element of `IVIFNHZX` back to `IVIFN`. -/
def ofHZX (α : IVIFNHZX) : IVIFN := α

@[simp] theorem toHZX_ofHZX (α : IVIFNHZX) : toHZX (ofHZX α) = α := (rfl)
@[simp] theorem ofHZX_toHZX (α : IVIFN) : ofHZX (toHZX α) = α := (rfl)

theorem toHZX_injective : Function.Injective toHZX := fun _ _ h ↦ h
theorem ofHZX_injective : Function.Injective ofHZX := fun _ _ h ↦ h

instance : Inhabited IVIFNHZX := ⟨toHZX IVIFN.botIVIFN⟩

instance : Nontrivial IVIFNHZX :=
  ⟨⟨toHZX IVIFN.botIVIFN, toHZX IVIFN.topIVIFN,
    fun h ↦ IVIFN.botIVIFN_ne_topIVIFN (toHZX_injective h)⟩⟩

noncomputable instance instLinearOrder : LinearOrder IVIFNHZX where
  le a b := IVIFN.leHZX (ofHZX a) (ofHZX b)
  lt a b := IVIFN.ltHZX (ofHZX a) (ofHZX b)
  le_refl a := IVIFN.leHZX_refl (ofHZX a)
  le_trans _ _ _ := IVIFN.leHZX_trans
  le_antisymm _ _ hab hba := ofHZX_injective (IVIFN.leHZX_antisymm hab hba)
  le_total a b := IVIFN.leHZX_total (ofHZX a) (ofHZX b)
  lt_iff_le_not_ge a b := IVIFN.ltHZX_iff_leHZX_and_not_leHZX (ofHZX a) (ofHZX b)
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

theorem le_iff (a b : IVIFNHZX) : a ≤ b ↔ IVIFN.leHZX (ofHZX a) (ofHZX b) := Iff.rfl

theorem lt_iff (a b : IVIFNHZX) : a < b ↔ IVIFN.ltHZX (ofHZX a) (ofHZX b) := Iff.rfl

instance instBoundedOrder : BoundedOrder IVIFNHZX where
  bot := toHZX IVIFN.botIVIFN
  top := toHZX IVIFN.topIVIFN
  bot_le a := IVIFN.botIVIFN_leHZX (ofHZX a)
  le_top a := IVIFN.leHZX_topIVIFN (ofHZX a)

@[simp] theorem bot_eq : (⊥ : IVIFNHZX) = toHZX IVIFN.botIVIFN := (rfl)

@[simp] theorem top_eq : (⊤ : IVIFNHZX) = toHZX IVIFN.topIVIFN := (rfl)

/-- `(IVIFNHZX, ≤_HZX)` forms a `CompleteLinearOrder`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder IVIFNHZX :=
  Order.completeLinearOrderOfExistsIsLUB fun A hA ↦ by
    obtain ⟨u, hub, hlub⟩ := IVIFN.exists_isLUB_leHZX_of_nonempty (hA.image ofHZX)
    refine ⟨toHZX u, fun a ha ↦ hub (ofHZX a) ⟨a, ha, rfl⟩, fun v hv ↦ ?_⟩
    exact hlub (ofHZX v) fun _ ⟨a, ha, heq⟩ ↦ by rw [← heq]; exact hv ha

/-- `(Θ̃, ≤_HZX)` is a complete chain. -/
theorem isCompleteChain : Order.IsCompleteChain IVIFNHZX :=
  Order.isCompleteChain_of_completeLinearOrder IVIFNHZX

end IVIFNHZX

namespace IVIFN

/-- Every subset of `IVIFN` (empty or nonempty) admits a least upper bound under `≤_HZX`. -/
theorem exists_isLUB_leHZX (Ω : Set IVIFN) :
    ∃ u : IVIFN, (∀ α ∈ Ω, leHZX α u) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leHZX α v) → leHZX u v := by
  let S : Set IVIFNHZX := IVIFNHZX.toHZX '' Ω
  refine ⟨IVIFNHZX.ofHZX (sSup S), fun α hα ↦ ?_, fun v hv ↦ ?_⟩
  · exact (isLUB_sSup S).1 ⟨α, hα, rfl⟩
  · exact (isLUB_sSup S).2 fun _ ⟨α, hα, heq⟩ ↦ by rw [← heq]; exact hv α hα

/-- Every subset of `IVIFN` (empty or nonempty) admits a greatest lower bound under `≤_HZX`. -/
theorem exists_isGLB_leHZX (Ω : Set IVIFN) :
    ∃ l : IVIFN, (∀ α ∈ Ω, leHZX l α) ∧ ∀ v : IVIFN, (∀ α ∈ Ω, leHZX v α) → leHZX v l := by
  let S : Set IVIFNHZX := IVIFNHZX.toHZX '' Ω
  refine ⟨IVIFNHZX.ofHZX (sInf S), fun α hα ↦ ?_, fun v hv ↦ ?_⟩
  · exact (isGLB_sInf S).1 ⟨α, hα, rfl⟩
  · exact (isGLB_sInf S).2 fun _ ⟨α, hα, heq⟩ ↦ by rw [← heq]; exact hv α hα

end IVIFN

namespace IVIFS

/-- The `α`-level cut `A_α = {z ∈ X | A(z) ≥_HZX α}` of an IVIFS `A`. -/
def levelCutHZX {X : Type*} (A : IVIFS X) (α : IVIFN) : Set X :=
  {z : X | IVIFN.leHZX α (A z)}

theorem mem_levelCutHZX_iff {X : Type*} (A : IVIFS X) (α : IVIFN) (z : X) :
    z ∈ levelCutHZX A α ↔ IVIFN.leHZX α (A z) :=
  Iff.rfl

/-- `A(x)` is the least upper bound in `IVIFNHZX` of `{α | x ∈ A_α}`. -/
theorem isLUB_levelCutHZX {X : Type*} (A : IVIFS X) (x : X) :
    IsLUB {a : IVIFNHZX | x ∈ levelCutHZX A (IVIFNHZX.ofHZX a)} (IVIFNHZX.toHZX (A x)) := by
  refine ⟨fun a ha ↦ ha, fun b hb ↦ ?_⟩
  exact hb (IVIFN.leHZX_refl (A x))

/-- Decomposition theorem for IVIFSs under `≤_HZX`: `A(x) = ⋁ {α ∈ Θ̃ | x ∈ A_α}`. -/
theorem decomposition_hzx {X : Type*} (A : IVIFS X) (x : X) :
    IVIFNHZX.toHZX (A x) = sSup {a : IVIFNHZX | x ∈ levelCutHZX A (IVIFNHZX.ofHZX a)} :=
  (isLUB_levelCutHZX A x).sSup_eq.symm

/-- Unbundled least-upper-bound form of the decomposition theorem for IVIFSs under `≤_HZX`. -/
theorem decomposition_hzx_isLUB {X : Type*} (A : IVIFS X) (x : X) :
    (∀ α ∈ {α : IVIFN | x ∈ levelCutHZX A α}, IVIFN.leHZX α (A x)) ∧
      ∀ β : IVIFN, (∀ α ∈ {α : IVIFN | x ∈ levelCutHZX A α}, IVIFN.leHZX α β) →
        IVIFN.leHZX (A x) β :=
  ⟨fun _ hα ↦ hα, fun _ hβ ↦ hβ (A x) (IVIFN.leHZX_refl (A x))⟩

/-- Zadeh's extension mapping `𝔉 : Θ̃^X → Θ̃^Y` of a map `f : X → Y` with respect to
`(Θ̃, ≤_HZX)`. -/
noncomputable def zadehExtensionHZX {X Y : Type*} (f : X → Y) (A : IVIFS X) : IVIFS Y :=
  fun y ↦ by
    classical
    exact if hne : (f ⁻¹' {y}).Nonempty then
      IVIFNHZX.ofHZX (sSup ((IVIFNHZX.toHZX ∘ A) '' (f ⁻¹' {y})))
    else
      IVIFN.botIVIFN

theorem zadehExtensionHZX_eq_bot_of_preimage_empty {X Y : Type*} (f : X → Y) (A : IVIFS X)
    {y : Y} (h : f ⁻¹' {y} = ∅) :
    zadehExtensionHZX f A y = IVIFN.botIVIFN := by
  classical
  have hnot : ¬(f ⁻¹' {y}).Nonempty := by simp [h]
  simp [zadehExtensionHZX, hnot]

theorem zadehExtensionHZX_eq_sSup_of_preimage_nonempty {X Y : Type*} (f : X → Y) (A : IVIFS X)
    {y : Y} (h : (f ⁻¹' {y}).Nonempty) :
    IVIFNHZX.toHZX (zadehExtensionHZX f A y) = sSup ((IVIFNHZX.toHZX ∘ A) '' (f ⁻¹' {y})) := by
  classical
  simp [zadehExtensionHZX, h]

theorem zadehExtensionHZX_eq_sSup {X Y : Type*} (f : X → Y) (A : IVIFS X) (y : Y) :
    IVIFNHZX.toHZX (zadehExtensionHZX f A y) = sSup ((IVIFNHZX.toHZX ∘ A) '' (f ⁻¹' {y})) := by
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · exact zadehExtensionHZX_eq_sSup_of_preimage_nonempty f A hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [zadehExtensionHZX_eq_bot_of_preimage_empty f A hne, hne, Set.image_empty, sSup_empty]
    exact IVIFNHZX.bot_eq.symm

end IVIFS

end Fuzzy
