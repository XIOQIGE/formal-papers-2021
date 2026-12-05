module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.FirstOrderLanguageAPI

/-!
# Substitution Closure and Inductive Formula Hierarchy (§§3.1--3.2 of `arXiv:2105.07531`)

This module proves bound-variable closing/opening and simultaneous substitution closure
properties for two-sorted terms and formulas, and defines the inductive formula class
`Formula.IsIndPC` ($\Phi_=^{\mathcal{R}}$, `def:induc-formulas`) and
`Formula.NoRingQuantifiers`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


theorem Formula.notMem_freeIndVars_closeInd_self {R : Type*} (φ : Formula R) (k i : ℕ) :
    i ∉ (φ.closeInd k i).freeIndVars := by
  have hind : ∀ (s : IndTerm) (d : ℕ), i ∉ (s.closeInd d i).freeIndVars := by
    intro s
    induction s with
    | fvar j =>
      intro d
      by_cases hji : j = i
      · simp [IndTerm.closeInd_fvar, IndTerm.freeIndVars_bvar, hji]
      · simp [IndTerm.closeInd_fvar, IndTerm.freeIndVars_fvar, hji, Ne.symm hji]
    | bvar _ => intro _; simp [IndTerm.closeInd_bvar, IndTerm.freeIndVars_bvar]
    | app _ _ _ ih =>
      intro d hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
      exact ih j d hj
  have hrt : ∀ (t : RingTerm R) (d : ℕ), i ∉ (t.closeInd d i).freeIndVars := by
    intro t
    induction t with
    | fvar _ | bvar _ => intro _; simp [RingTerm.closeInd_fvar, RingTerm.closeInd_bvar,
      RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar]
    | oracle s => intro d; exact hind s d
    | app _ _ args =>
      intro d hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
      exact hind (args j) d hj
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d; simp [RingTerm.closeInd_add, RingTerm.closeInd_mul, RingTerm.freeIndVars_add,
        RingTerm.freeIndVars_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ bound _ ih =>
      intro d; simp [RingTerm.closeInd_bigSum, RingTerm.freeIndVars_bigSum, hind bound d,
        ih (d + 1)]
  induction φ generalizing k with
  | eqInd s₁ s₂ =>
    simp [Formula.closeInd_eqInd, Formula.freeIndVars_eqInd, hind s₁ k, hind s₂ k]
  | eqRing t₁ t₂ =>
    simp [Formula.closeInd_eqRing, Formula.freeIndVars_eqRing, hrt t₁ k, hrt t₂ k]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeInd_or, Formula.closeInd_and, Formula.freeIndVars_or,
      Formula.freeIndVars_and, ih₁ k, ih₂ k]

theorem Formula.notMem_freeRingVars_closeRing_self {R : Type*} (φ : Formula R) (k y : ℕ) :
    y ∉ (φ.closeRing k y).freeRingVars := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ), y ∉ (t.closeRing d y).freeRingVars := by
    intro t
    induction t with
    | fvar z =>
      intro d
      by_cases hzy : z = y
      · simp [RingTerm.closeRing_fvar, RingTerm.freeRingVars_bvar, hzy]
      · simp [RingTerm.closeRing_fvar, RingTerm.freeRingVars_fvar, hzy, Ne.symm hzy]
    | bvar _ | oracle _ | app _ _ _ =>
      intro _
      simp [RingTerm.closeRing_bvar, RingTerm.closeRing_oracle, RingTerm.closeRing_app,
        RingTerm.freeRingVars_bvar, RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d
      simp [RingTerm.closeRing_add, RingTerm.closeRing_mul, RingTerm.freeRingVars_add,
        RingTerm.freeRingVars_mul, ih₁ d, ih₂ d]
    | neg _ ih | bigSum _ _ _ ih => intro d; exact ih d
  induction φ generalizing k with
  | eqInd _ _ => simp [Formula.closeRing_eqInd, Formula.freeRingVars_eqInd]
  | eqRing t₁ t₂ =>
    simp [Formula.closeRing_eqRing, Formula.freeRingVars_eqRing, hrt t₁ k, hrt t₂ k]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeRing_or, Formula.closeRing_and, Formula.freeRingVars_or,
      Formula.freeRingVars_and, ih₁ k, ih₂ k]

theorem Formula.freeIndVars_openInd_subset {R : Type*} (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).freeIndVars ⊆ φ.freeIndVars ∪ u.freeIndVars := by
  have hind : ∀ (s : IndTerm) (d : ℕ),
      (s.openInd d u).freeIndVars ⊆ s.freeIndVars ∪ u.freeIndVars := by
    intro s
    induction s with
    | fvar _ => intro _; exact Finset.subset_union_left
    | bvar j =>
      intro d
      by_cases hjd : j = d
      · simp [IndTerm.openInd_bvar, hjd]
      · simp [IndTerm.openInd_bvar, hjd, IndTerm.freeIndVars_bvar]
    | app _ _ _ ih =>
      intro d v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_union.mp (ih j d hj) with h₁ | h₂
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h₁⟩)
      · exact Finset.mem_union_right _ h₂
  have hrt : ∀ (t : RingTerm R) (d : ℕ),
      (t.openInd d u).freeIndVars ⊆ t.freeIndVars ∪ u.freeIndVars := by
    intro t
    induction t with
    | fvar _ | bvar _ =>
      intro _
      simp [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.freeIndVars_fvar,
        RingTerm.freeIndVars_bvar]
    | oracle s => intro d; exact hind s d
    | app _ _ args =>
      intro d v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_union.mp (hind (args j) d hj) with h₁ | h₂
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h₁⟩)
      · exact Finset.mem_union_right _ h₂
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · rcases Finset.mem_union.mp (ih₁ d h₁) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hb
      · rcases Finset.mem_union.mp (ih₂ d h₂) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
        · exact Finset.mem_union_right _ hb
    | neg _ ih => intro d; exact ih d
    | bigSum _ bound _ ih =>
      intro d v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · rcases Finset.mem_union.mp (hind bound d h₁) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hb
      · rcases Finset.mem_union.mp (ih (d + 1) h₂) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
        · exact Finset.mem_union_right _ hb
  induction φ generalizing k with
  | eqInd s₁ s₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · rcases Finset.mem_union.mp (hind s₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (hind s₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb
  | eqRing t₁ t₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · rcases Finset.mem_union.mp (hrt t₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (hrt t₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · rcases Finset.mem_union.mp (ih₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (ih₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb

@[simp]
theorem Formula.freeRingVars_openInd_eq {R : Type*} (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).freeRingVars = φ.freeRingVars := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ), (t.openInd d u).freeRingVars = t.freeRingVars := by
    intro t
    induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d
      simp [RingTerm.openInd_add, RingTerm.openInd_mul, RingTerm.freeRingVars_add,
        RingTerm.freeRingVars_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ _ _ ih => intro d; exact ih (d + 1)
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.openInd_eqRing, Formula.freeRingVars_eqRing, hrt]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.freeRingVars_or,
      Formula.freeRingVars_and, ih₁ k, ih₂ k]

@[simp]
theorem Formula.freeRingVars_closeInd_eq {R : Type*} (φ : Formula R) (k i : ℕ) :
    (φ.closeInd k i).freeRingVars = φ.freeRingVars := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ), (t.closeInd d i).freeRingVars = t.freeRingVars := by
    intro t
    induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d
      simp [RingTerm.closeInd_add, RingTerm.closeInd_mul, RingTerm.freeRingVars_add,
        RingTerm.freeRingVars_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ _ _ ih => intro d; exact ih (d + 1)
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.closeInd_eqRing, Formula.freeRingVars_eqRing, hrt]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeInd_or, Formula.closeInd_and, Formula.freeRingVars_or,
      Formula.freeRingVars_and, ih₁ k, ih₂ k]

@[simp]
theorem Formula.freeIndVars_closeRing_eq {R : Type*} (φ : Formula R) (k y : ℕ) :
    (φ.closeRing k y).freeIndVars = φ.freeIndVars := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ), (t.closeRing d y).freeIndVars = t.freeIndVars := by
    intro t
    induction t with
    | fvar z =>
      intro d
      by_cases hzy : z = y <;>
        simp [RingTerm.closeRing_fvar, RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar, hzy]
    | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d
      simp [RingTerm.closeRing_add, RingTerm.closeRing_mul, RingTerm.freeIndVars_add,
        RingTerm.freeIndVars_mul, ih₁ d, ih₂ d]
    | neg _ ih | bigSum _ _ _ ih =>
      intro d
      simp [RingTerm.closeRing_neg, RingTerm.closeRing_bigSum, RingTerm.freeIndVars_neg,
        RingTerm.freeIndVars_bigSum, ih d]
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.closeRing_eqRing, Formula.freeIndVars_eqRing, hrt]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeRing_or, Formula.closeRing_and, Formula.freeIndVars_or,
      Formula.freeIndVars_and, ih₁ k, ih₂ k]

@[simp]
theorem RingTerm.mulDeg_openInd {R : Type*} (t : RingTerm R) (k : ℕ) (u : IndTerm) :
    (t.openInd k u).mulDeg = t.mulDeg := by
  induction t generalizing k with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    simp [RingTerm.openInd_add, RingTerm.openInd_mul, RingTerm.mulDeg_add, RingTerm.mulDeg_mul,
      ih₁, ih₂]
  | neg _ ih | bigSum _ _ _ ih =>
    simp [RingTerm.openInd_neg, RingTerm.openInd_bigSum, RingTerm.mulDeg_neg,
      RingTerm.mulDeg_bigSum, ih]

theorem RingTerm.mulDeg_openRing_le {R : Type*} (t r : RingTerm R) (k : ℕ) (hr : r.mulDeg = 0) :
    (t.openRing k r).mulDeg ≤ t.mulDeg := by
  induction t with
  | fvar _ | oracle _ | app _ _ _ => exact le_rfl
  | bvar j =>
    by_cases hjk : j = k <;> simp [RingTerm.openRing_bvar, RingTerm.mulDeg_bvar, hjk, hr]
  | add _ _ ih₁ ih₂ => exact max_le_max ih₁ ih₂
  | neg _ ih | bigSum _ _ _ ih => exact ih
  | mul _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂

@[simp]
theorem Formula.eqDeg_openInd {R : Type*} (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).eqDeg = φ.eqDeg := by
  induction φ generalizing k with
  | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => rfl
  | eqRing _ _ => simp [Formula.openInd_eqRing, Formula.eqDeg_eqRing]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.eqDeg_or, Formula.eqDeg_and, ih₁, ih₂]
  | forallInd _ _ ih | forallRing _ _ ih =>
    simp [Formula.openInd_forallInd, Formula.openInd_forallRing, Formula.eqDeg_forallInd,
      Formula.eqDeg_forallRing, ih]

theorem Formula.eqDeg_openRing_le {R : Type*} (φ : Formula R) (k : ℕ) (r : RingTerm R)
    (hr : r.mulDeg = 0) : (φ.openRing k r).eqDeg ≤ φ.eqDeg := by
  induction φ generalizing k with
  | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => exact le_rfl
  | eqRing t₁ t₂ => exact max_le_max (t₁.mulDeg_openRing_le r k hr) (t₂.mulDeg_openRing_le r k hr)
  | or _ _ ih₁ ih₂ => exact Nat.add_le_add (ih₁ k) (ih₂ k)
  | and _ _ ih₁ ih₂ => exact max_le_max (ih₁ k) (ih₂ k)
  | forallInd _ _ ih => exact ih k
  | forallRing _ _ ih => exact ih (k + 1)

@[simp]
theorem Formula.logicalSize_openInd {R : Type*} (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).logicalSize = φ.logicalSize := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih => simp [Formula.openInd_not, Formula.logicalSize_not, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.logicalSize_or,
      Formula.logicalSize_and, ih₁, ih₂]
  | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.openInd_forallInd, Formula.openInd_existsInd, Formula.openInd_forallRing,
      Formula.openInd_existsRing, Formula.logicalSize_forallInd, Formula.logicalSize_existsInd,
      Formula.logicalSize_forallRing, Formula.logicalSize_existsRing, ih]

@[simp]
theorem Formula.logicalSize_openRing {R : Type*} (φ : Formula R) (k : ℕ) (r : RingTerm R) :
    (φ.openRing k r).logicalSize = φ.logicalSize := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih => simp [Formula.openRing_not, Formula.logicalSize_not, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.logicalSize_or,
      Formula.logicalSize_and, ih₁, ih₂]
  | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.openRing_forallInd, Formula.openRing_existsInd, Formula.openRing_forallRing,
      Formula.openRing_existsRing, Formula.logicalSize_forallInd, Formula.logicalSize_existsInd,
      Formula.logicalSize_forallRing, Formula.logicalSize_existsRing, ih]

@[simp]
theorem Formula.logicalSize_psubst {R : Type*} (φ : Formula R)
    (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (φ.psubst σ_i σ_r).logicalSize = φ.logicalSize := by
  induction φ with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih => simp [Formula.psubst_not, Formula.logicalSize_not, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.psubst_or, Formula.psubst_and, Formula.logicalSize_or,
      Formula.logicalSize_and, ih₁, ih₂]
  | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.psubst_forallInd, Formula.psubst_existsInd, Formula.psubst_forallRing,
      Formula.psubst_existsRing, Formula.logicalSize_forallInd, Formula.logicalSize_existsInd,
      Formula.logicalSize_forallRing, Formula.logicalSize_existsRing, ih]

@[simp]
theorem RingTerm.isPureIndex_openInd {R : Type*} (t : RingTerm R) (k : ℕ) (u : IndTerm) :
    (t.openInd k u).isPureIndex = t.isPureIndex := by
  induction t generalizing k with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    simp [RingTerm.openInd_add, RingTerm.openInd_mul, RingTerm.isPureIndex_add,
      RingTerm.isPureIndex_mul, ih₁, ih₂]
  | neg _ ih | bigSum _ _ _ ih =>
    simp [RingTerm.openInd_neg, RingTerm.openInd_bigSum, RingTerm.isPureIndex_neg,
      RingTerm.isPureIndex_bigSum, ih]

@[simp]
theorem Formula.isPureIndex_openInd {R : Type*} (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).isPureIndex = φ.isPureIndex := by
  induction φ generalizing k with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing _ _ => simp [Formula.openInd_eqRing, Formula.isPureIndex_eqRing]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.openInd_not, Formula.openInd_forallInd, Formula.openInd_existsInd,
      Formula.isPureIndex_not, Formula.isPureIndex_forallInd, Formula.isPureIndex_existsInd, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.isPureIndex_or,
      Formula.isPureIndex_and, ih₁, ih₂]

theorem RingTerm.isPureIndex_psubst {R : Type*} {t : RingTerm R} (ht : t.isPureIndex = true)
    (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (t.psubst σ_i σ_r).isPureIndex = true := by
  induction t with
  | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_bvar,
    RingTerm.isPureIndex_oracle] at ht
  | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    simp only [RingTerm.psubst_add, RingTerm.psubst_mul, RingTerm.isPureIndex_add,
      RingTerm.isPureIndex_mul, Bool.and_eq_true] at ht ⊢
    exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | neg _ ih | bigSum _ _ _ ih => exact ih ht

theorem Formula.isPureIndex_psubst {R : Type*} {φ : Formula R} (hφ : φ.isPureIndex = true)
    (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (φ.psubst σ_i σ_r).isPureIndex = true := by
  induction φ with
  | eqInd _ _ => rfl
  | eqRing _ _ =>
    simp only [Formula.psubst_eqRing, Formula.isPureIndex_eqRing, Bool.and_eq_true] at hφ ⊢
    exact ⟨RingTerm.isPureIndex_psubst hφ.1 _ _, RingTerm.isPureIndex_psubst hφ.2 _ _⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih hφ
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp only [Formula.psubst_or, Formula.psubst_and, Formula.isPureIndex_or,
      Formula.isPureIndex_and, Bool.and_eq_true] at hφ ⊢
    exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | forallRing _ _ | existsRing _ _ =>
    simp [Formula.isPureIndex_forallRing, Formula.isPureIndex_existsRing] at hφ

@[simp]
theorem Formula.isPureIndex_psubst_ind {R : Type*} (φ : Formula R) (σ_i : ℕ → IndTerm) :
    (φ.psubst σ_i RingTerm.fvar).isPureIndex = φ.isPureIndex := by
  have hrt : ∀ t : RingTerm R, (t.psubst σ_i RingTerm.fvar).isPureIndex = t.isPureIndex := by
    intro t
    induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [RingTerm.psubst_add, RingTerm.psubst_mul,
      RingTerm.isPureIndex_add, RingTerm.isPureIndex_mul, ih₁, ih₂]
    | neg _ ih | bigSum _ _ _ ih => exact ih
  induction φ with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing _ _ => simp [Formula.psubst_eqRing, Formula.isPureIndex_eqRing, hrt]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.psubst_or, Formula.psubst_and, Formula.isPureIndex_or,
      Formula.isPureIndex_and, ih₁, ih₂]

theorem Formula.openRing_of_isPureIndex {R : Type*} {φ : Formula R}
    (hpure : φ.isPureIndex = true) (k : ℕ) (r : RingTerm R) : φ.openRing k r = φ := by
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ =>
    simp only [Formula.isPureIndex_eqRing, Bool.and_eq_true] at hpure
    have hrt : ∀ u : RingTerm R, u.isPureIndex = true → u.openRing k r = u := by
      intro u
      induction u with
      | fvar _ | bvar _ | oracle _ => intro hu; simp [RingTerm.isPureIndex_fvar,
        RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle] at hu
      | app _ _ _ => intro _; rfl
      | add _ _ ih₁ ih₂ =>
        intro hu; simp only [RingTerm.isPureIndex_add, Bool.and_eq_true] at hu
        simp [RingTerm.openRing_add, ih₁ hu.1, ih₂ hu.2]
      | neg _ ih => intro hu; simp [RingTerm.openRing_neg, ih hu]
      | mul _ _ ih₁ ih₂ =>
        intro hu; simp only [RingTerm.isPureIndex_mul, Bool.and_eq_true] at hu
        simp [RingTerm.openRing_mul, ih₁ hu.1, ih₂ hu.2]
      | bigSum _ _ _ ih => intro hu; simp [RingTerm.openRing_bigSum, ih hu]
    simp [Formula.openRing_eqRing, hrt t₁ hpure.1, hrt t₂ hpure.2]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => simp [Formula.openRing_not,
    Formula.openRing_forallInd, Formula.openRing_existsInd, ih hpure]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp only [Formula.isPureIndex_or, Formula.isPureIndex_and, Bool.and_eq_true] at hpure
    simp [Formula.openRing_or, Formula.openRing_and, ih₁ hpure.1, ih₂ hpure.2]
  | forallRing _ _ | existsRing _ _ => simp [Formula.isPureIndex_forallRing,
    Formula.isPureIndex_existsRing] at hpure

/-- The inductive formula class $\Phi_=^{\mathcal{R}}$ (`def:induc-formulas`,
`BA-SoS-full-version.tex:1298-1312`). -/
inductive Formula.IsIndPC {R : Type*} : Formula R → Prop
  | eqInd (s₁ s₂ : IndTerm) : Formula.IsIndPC (.eqInd s₁ s₂)
  | eqRing (t₁ t₂ : RingTerm R) : Formula.IsIndPC (.eqRing t₁ t₂)
  | pure {φ : Formula R} (hpure : φ.isPureIndex = true) : Formula.IsIndPC φ
  | or {φ₁ φ₂ : Formula R} (h₁ : Formula.IsIndPC φ₁) (h₂ : Formula.IsIndPC φ₂) :
      Formula.IsIndPC (.or φ₁ φ₂)
  | and {φ₁ φ₂ : Formula R} (h₁ : Formula.IsIndPC φ₁) (h₂ : Formula.IsIndPC φ₂) :
      Formula.IsIndPC (.and φ₁ φ₂)
  | forallInd (v : ℕ) {body : Formula R} (h : Formula.IsIndPC body) :
      Formula.IsIndPC (.forallInd v body)
  | forallRing (y : ℕ) {body : Formula R} (h : Formula.IsIndPC body) :
      Formula.IsIndPC (.forallRing y body)

/-- Predicate asserting that a formula contains no ring quantifiers $\forall y$ or $\exists y$
(`BA-SoS-full-version.tex:2706`, `3075`). -/
@[expose] def Formula.NoRingQuantifiers {R : Type*} : Formula R → Prop
  | .eqInd _ _ | .eqRing _ _ => True
  | .not φ => φ.NoRingQuantifiers
  | .or φ ψ | .and φ ψ => φ.NoRingQuantifiers ∧ ψ.NoRingQuantifiers
  | .forallInd _ body | .existsInd _ body => body.NoRingQuantifiers
  | .forallRing _ _ | .existsRing _ _ => False

theorem Formula.IsIndPC.openInd {R : Type*} {φ : Formula R} (h : φ.IsIndPC)
    (k : ℕ) (u : IndTerm) : (φ.openInd k u).IsIndPC := by
  induction h generalizing k with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | pure hpure => exact .pure (by simpa using hpure)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ k) (ih₂ k)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ k) (ih₂ k)
  | forallInd v _ ih => exact .forallInd v (ih (k + 1))
  | forallRing y _ ih => exact .forallRing y (ih k)

theorem Formula.IsIndPC.openRing {R : Type*} {φ : Formula R} (h : φ.IsIndPC)
    (k : ℕ) (r : RingTerm R) : (φ.openRing k r).IsIndPC := by
  induction h generalizing k with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | pure hpure =>
    rw [Formula.openRing_of_isPureIndex hpure k r]
    exact .pure hpure
  | or _ _ ih₁ ih₂ => exact .or (ih₁ k) (ih₂ k)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ k) (ih₂ k)
  | forallInd v _ ih => exact .forallInd v (ih k)
  | forallRing y _ ih => exact .forallRing y (ih (k + 1))

theorem Formula.IsIndPC.closeInd {R : Type*} {φ : Formula R} (h : φ.IsIndPC)
    (k i : ℕ) : (φ.closeInd k i).IsIndPC := by
  have hpure_close : ∀ (ψ : Formula R) (d : ℕ), ψ.isPureIndex = true →
      (ψ.closeInd d i).isPureIndex = true := by
    intro ψ
    have hrt : ∀ (t : RingTerm R) (d : ℕ), t.isPureIndex = true →
        (t.closeInd d i).isPureIndex = true := by
      intro t
      induction t with
      | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _ h; exact h
      | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
        intro d ht; simp only [RingTerm.closeInd_add, RingTerm.closeInd_mul,
          RingTerm.isPureIndex_add, RingTerm.isPureIndex_mul, Bool.and_eq_true] at ht ⊢
        exact ⟨ih₁ d ht.1, ih₂ d ht.2⟩
      | neg _ ih => intro d ht; exact ih d ht
      | bigSum _ _ _ ih => intro d ht; exact ih (d + 1) ht
    induction ψ with
    | eqInd _ _ | forallRing _ _ | existsRing _ _ => intro _ hp; exact hp
    | eqRing _ _ =>
      intro d hp; simp only [Formula.closeInd_eqRing, Formula.isPureIndex_eqRing,
        Bool.and_eq_true] at hp ⊢
      exact ⟨hrt _ d hp.1, hrt _ d hp.2⟩
    | not _ ih => intro d hp; exact ih d hp
    | forallInd _ _ ih | existsInd _ _ ih => intro d hp; exact ih (d + 1) hp
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
      intro d hp; simp only [Formula.closeInd_or, Formula.closeInd_and, Formula.isPureIndex_or,
        Formula.isPureIndex_and, Bool.and_eq_true] at hp ⊢
      exact ⟨ih₁ d hp.1, ih₂ d hp.2⟩
  induction h generalizing k with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | pure hpure => exact .pure (hpure_close _ k hpure)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ k) (ih₂ k)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ k) (ih₂ k)
  | forallInd v _ ih => exact .forallInd v (ih (k + 1))
  | forallRing y _ ih => exact .forallRing y (ih k)

theorem Formula.IsIndPC.psubst {R : Type*} {φ : Formula R} (h : φ.IsIndPC)
    (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (φ.psubst σ_i σ_r).IsIndPC := by
  induction h with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | pure hpure => exact .pure (Formula.isPureIndex_psubst hpure σ_i σ_r)
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | forallInd v _ ih => exact .forallInd v ih
  | forallRing y _ ih => exact .forallRing y ih

theorem Formula.NoRingQuantifiers.openInd {R : Type*} {φ : Formula R}
    (h : φ.NoRingQuantifiers) (k : ℕ) (u : IndTerm) : (φ.openInd k u).NoRingQuantifiers := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => trivial
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih h _
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 _, ih₂ h.2 _⟩
  | forallRing _ _ | existsRing _ _ => exact False.elim h

theorem Formula.NoRingQuantifiers.closeInd {R : Type*} {φ : Formula R}
    (h : φ.NoRingQuantifiers) (k i : ℕ) : (φ.closeInd k i).NoRingQuantifiers := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => trivial
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih h _
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 _, ih₂ h.2 _⟩
  | forallRing _ _ | existsRing _ _ => exact False.elim h

theorem Formula.NoRingQuantifiers.psubst {R : Type*} {φ : Formula R}
    (h : φ.NoRingQuantifiers) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (φ.psubst σ_i σ_r).NoRingQuantifiers := by
  induction φ with
  | eqInd _ _ | eqRing _ _ => trivial
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | forallRing _ _ | existsRing _ _ => exact False.elim h

theorem Formula.NoRingQuantifiers.of_isPureIndex {R : Type*} {φ : Formula R}
    (hpure : φ.isPureIndex = true) : φ.NoRingQuantifiers := by
  induction φ with
  | eqInd _ _ | eqRing _ _ => trivial
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih hpure
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp only [Formula.isPureIndex_or, Formula.isPureIndex_and, Bool.and_eq_true] at hpure
    exact ⟨ih₁ hpure.1, ih₂ hpure.2⟩
  | forallRing _ _ | existsRing _ _ => simp [Formula.isPureIndex_forallRing,
    Formula.isPureIndex_existsRing] at hpure

theorem Formula.isPureIndex_of_not_isIndPC {R : Type*} {φ : Formula R}
    (h : (Formula.not φ).IsIndPC) : φ.isPureIndex = true := by
  cases h with | pure hp => exact hp

theorem Formula.isIndPC_of_or {R : Type*} {φ ψ : Formula R}
    (h : (Formula.or φ ψ).IsIndPC) : φ.IsIndPC ∧ ψ.IsIndPC := by
  cases h with
  | pure hp =>
    simp only [Formula.isPureIndex_or, Bool.and_eq_true] at hp
    exact ⟨.pure hp.1, .pure hp.2⟩
  | or h₁ h₂ => exact ⟨h₁, h₂⟩

theorem Formula.isIndPC_of_and {R : Type*} {φ ψ : Formula R}
    (h : (Formula.and φ ψ).IsIndPC) : φ.IsIndPC ∧ ψ.IsIndPC := by
  cases h with
  | pure hp =>
    simp only [Formula.isPureIndex_and, Bool.and_eq_true] at hp
    exact ⟨.pure hp.1, .pure hp.2⟩
  | and h₁ h₂ => exact ⟨h₁, h₂⟩

theorem Formula.isIndPC_of_forallInd {R : Type*} {v : ℕ} {body : Formula R}
    (h : (Formula.forallInd v body).IsIndPC) : body.IsIndPC := by
  cases h with
  | pure hp => exact .pure hp
  | forallInd _ hb => exact hb

theorem Formula.isIndPC_of_forallRing {R : Type*} {y : ℕ} {body : Formula R}
    (h : (Formula.forallRing y body).IsIndPC) : body.IsIndPC := by
  cases h with
  | pure hp => simp [Formula.isPureIndex_forallRing] at hp
  | forallRing _ hb => exact hb

theorem Formula.isPureIndex_of_existsInd_isIndPC {R : Type*} {v : ℕ} {body : Formula R}
    (h : (Formula.existsInd v body).IsIndPC) : body.isPureIndex = true := by
  cases h with | pure hp => exact hp

theorem Formula.false_of_existsRing_isIndPC {R : Type*} {y : ℕ} {body : Formula R}
    (h : (Formula.existsRing y body).IsIndPC) : False := by
  cases h with | pure hp => simp [Formula.isPureIndex_existsRing] at hp

end Papers.arxiv_2105_07531
