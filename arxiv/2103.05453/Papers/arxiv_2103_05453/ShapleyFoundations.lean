module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.CoalitionInteraction
public import PaperLib.Optimization.GameTheory.CooperativeCore
public import PaperLib.Optimization.GameTheory.ShapleyUniqueness
public import PaperLib.Optimization.GameTheory.ShapleyValue
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coalitional Risk Games and Shapley Value Foundations

This module formalizes Section 2 of Hagan, Lesniewski, Skoufis, and Woodward,
*Portfolio risk allocation through Shapley value* (`arXiv:2103.05453v1`), under standard Lean
axioms on top of `CooperativeGame.IsGrounded`, `CooperativeGame.shapleyValue`, and
`GameTheory.Coalition.shapleyValue`:

1. Coalitional games (`IsCoalitionalGame`, abbreviating `CooperativeGame.IsGrounded`) and
   portfolio risk coalition games (`riskCoalitionGame`), plus compatibility
   `cooperativeGame_shapleyValue_eq`.
2. Equivalence between the combinatorial Shapley weight formula and the binomial subset sum
   (`shapleyValue_eq_binom_sum`, Eq. 2).
3. The permutation average representation (`predCoalition`, `succCoalition`,
   `card_filter_predCoalition_eq`, `shapleyValue_eq_perm_sum`, Eq. 3), together
   with a `Fin 2` counterexample (`perm_formula_literal_typo_counterexample`) to the literal
   source index expression `\pi(j) < i` in place of `\pi(j) < \pi(i)`.
4. Efficiency (`sum_shapleyValue_of_isCoalitionalGame`, Eq. 4) and Shapley's
   axiomatic uniqueness theorem (`shapleyValue_unique_of_symmetric`, `shapleyValue_unique`,
   `shapleyValue_satisfies_axioms`, cited to Maschler–Solan–Zamir 2013 via
   `CooperativeGame.eq_shapleyValue_of_axioms`).
5. Exact square-game algebraic factorization (`shapleyValue_sq_eq_sum`,
   `shapleyValue_sq_eq_mul_of_forall_add_eq`, `shapleyValue_eq_div_of_sq_eq_mul`,
   `finTwo_squareGame_exact_witness`, Eq. 5) and quantitative approximation
   bounds (`abs_shapleyValue_sq_sub_mul_le`, `abs_shapleyValue_sq_sub_mul_le_of_monotone`,
   `abs_shapleyValue_sub_div_le`).
6. Unbiasedness of the stratified subset-size Monte Carlo estimator (`mcSubsetAvg`,
   `mcShapleyMean`, `mcShapleyMean_eq_shapleyValue`) and the `N`-sample product-measure
   estimator (`mcShapleyDrawPMF`, `mcShapleySampleEstimator`,
   `integral_mcShapleySampleEstimator_eq_shapleyValue`, Section 2.2), together
   with `Fin 2` and `Fin 3` counterexamples (`mc_algo_truncated_size_bias_counterexample`,
   `mc_algo_truncated_size_bias_counterexample_finThree`) showing bias when the subset size upper
   bound is truncated to `n - i`.
-/

public section

namespace Papers.arxiv_2103_05453

open scoped ENNReal

/-! ### 1. Coalitional games and portfolio risk metrics -/

section CoalitionalRiskGames

/-- A characteristic function `v : Finset ι → ℝ` defines a coalitional game when `v ∅ = 0`
(Hagan–Lesniewski–Skoufis–Woodward, Section 2), realized via `CooperativeGame.IsGrounded`. -/
abbrev IsCoalitionalGame {ι : Type*} (v : Finset ι → ℝ) : Prop :=
  CooperativeGame.IsGrounded v

theorem isCoalitionalGame_def {ι : Type*} (v : Finset ι → ℝ) :
    IsCoalitionalGame v = (v ∅ = 0) :=
  CooperativeGame.isGrounded_def v

@[grind =]
theorem isCoalitionalGame_iff {ι : Type*} (v : Finset ι → ℝ) :
    IsCoalitionalGame v ↔ v ∅ = 0 :=
  CooperativeGame.isGrounded_iff

/-- Compatibility between `CooperativeGame.shapleyValue` and
`GameTheory.Coalition.shapleyValue`. -/
theorem cooperativeGame_shapleyValue_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    CooperativeGame.shapleyValue v i = GameTheory.Coalition.shapleyValue v i := by
  rw [CooperativeGame.shapleyValue_def, GameTheory.Coalition.shapleyValue_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [CooperativeGame.shapleyWeight_def, GameTheory.Coalition.shapleyWeight_def, Nat.cast_mul]

/-- The characteristic function `v(S) = m(∑ j ∈ S, X j)` induced by a portfolio risk metric
`m : (Ω → ℝ) → ℝ` applied to partial sums of random risk factors `X : ι → Ω → ℝ`. -/
@[expose] def riskCoalitionGame {ι Ω : Type*} (m : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ)
    (S : Finset ι) : ℝ :=
  m (fun ω ↦ ∑ j ∈ S, X j ω)

theorem riskCoalitionGame_def {ι Ω : Type*} (m : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) :
    riskCoalitionGame m X = fun S ↦ m (fun ω ↦ ∑ j ∈ S, X j ω) := rfl

@[simp, grind =]
theorem riskCoalitionGame_apply {ι Ω : Type*} (m : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ)
    (S : Finset ι) :
    riskCoalitionGame m X S = m (fun ω ↦ ∑ j ∈ S, X j ω) := rfl

/-- Any risk metric satisfying `m 0 = 0` induces a valid coalitional game
`riskCoalitionGame m X`. -/
theorem isCoalitionalGame_riskCoalitionGame {ι Ω : Type*} {m : (Ω → ℝ) → ℝ}
    (hm : m 0 = 0) (X : ι → Ω → ℝ) :
    IsCoalitionalGame (riskCoalitionGame m X) := by
  rw [isCoalitionalGame_iff, riskCoalitionGame_apply]
  simpa only [Finset.sum_empty, Pi.zero_def] using hm

end CoalitionalRiskGames

/-! ### 2. Binomial and permutation representations of the Shapley value -/

section Representations

/-- Binomial coalition-size representation of the Shapley value (Eq. 2). -/
theorem shapleyValue_eq_binom_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    GameTheory.Coalition.shapleyValue v i =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ.erase i).powerset,
          (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ * (v (insert i S) - v S) := by
  rw [← cooperativeGame_shapleyValue_eq, CooperativeGame.shapleyValue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hlt : S.card < Fintype.card ι := by
    have hle : S.card ≤ (Finset.univ.erase i).card :=
      Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have hc_ne : (((Fintype.card ι - 1).choose S.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hw := CooperativeGame.choose_pred_mul_shapleyWeight hlt
  have hw' : CooperativeGame.shapleyWeight (Fintype.card ι) S.card =
      (Fintype.card ι : ℝ)⁻¹ * (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ := by
    rw [one_div] at hw
    exact ((eq_inv_mul_iff_mul_eq₀ hc_ne).mpr hw).trans (mul_comm _ _)
  rw [hw', mul_assoc]

/-- Coalition of players preceding `i` in the ordering induced by a permutation `π`. -/
@[expose] def predCoalition {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ π j < π i)

theorem predCoalition_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predCoalition π i = Finset.univ.filter (fun j ↦ π j < π i) := rfl

@[simp, grind =]
theorem mem_predCoalition {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ predCoalition π i ↔ π j < π i := by
  simp [predCoalition_def]

/-- Coalition of players succeeding `i` in the ordering induced by a permutation `π`. -/
@[expose] def succCoalition {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ π i < π j)

theorem succCoalition_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    succCoalition π i = Finset.univ.filter (fun j ↦ π i < π j) := rfl

@[simp, grind =]
theorem mem_succCoalition {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ succCoalition π i ↔ π i < π j := by
  simp [succCoalition_def]

theorem predCoalition_subset_erase {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predCoalition π i ⊆ Finset.univ.erase i := by
  intro j hj
  refine Finset.mem_erase.mpr ⟨fun hji ↦ ?_, Finset.mem_univ j⟩
  subst hji; exact lt_irrefl _ ((mem_predCoalition π j j).mp hj)

theorem predCoalition_union_succCoalition {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predCoalition π i ∪ succCoalition π i = Finset.univ.erase i := by
  ext j
  simp only [Finset.mem_union, mem_predCoalition, mem_succCoalition, Finset.mem_erase,
    Finset.mem_univ, and_true]
  refine ⟨fun h hji ↦ by subst hji; exact h.elim (lt_irrefl _) (lt_irrefl _), fun hne ↦ ?_⟩
  rcases lt_trichotomy (π j) (π i) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact (hne (π.injective heq)).elim
  · exact Or.inr hgt

private lemma predCoalition_val_eq_card {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π i).val = (predCoalition π i).card := by
  have hbij : (predCoalition π i).card = (Finset.univ.filter (fun k : Fin n ↦ k < π i)).card :=
    Finset.card_bij (fun j _ ↦ π j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_predCoalition π i j).mp hj⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun k hk ↦ ⟨π.symm k,
        (mem_predCoalition π i (π.symm k)).mpr
          ((π.apply_symm_apply k).symm ▸ (Finset.mem_filter.mp hk).2),
        π.apply_symm_apply k⟩)
  have hfin : (Finset.univ.filter (fun k : Fin n ↦ k < π i)).card = (π i).val :=
    (Finset.card_bij
      (fun (k : Fin n) hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin (π i).val))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun m _ ↦ ⟨⟨m.val, lt_trans m.isLt (π i).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩)).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
  exact hfin.symm.trans hbij.symm

private lemma card_erase_fin_lt {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) : S.card < n := by
  have hle := Finset.card_le_card hS
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  have := Fin.pos i
  omega

private noncomputable def assemblePermFn {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) (e₁ : S ≃ Fin S.card)
    (e₂ : ↥((Finset.univ.erase i) \ S) ≃ Fin (n - S.card - 1)) (j : Fin n) : Fin n :=
  if hjS : j ∈ S then
    ⟨(e₁ ⟨j, hjS⟩).val, lt_trans (e₁ ⟨j, hjS⟩).isLt (card_erase_fin_lt i hS)⟩
  else if hji : j = i then
    ⟨S.card, card_erase_fin_lt i hS⟩
  else
    ⟨S.card + 1 + (e₂ ⟨j, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val,
      by have := (e₂ ⟨j, Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).isLt; omega⟩

private lemma assemblePermFn_mem {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) (e₁ : S ≃ Fin S.card)
    (e₂ : ↥((Finset.univ.erase i) \ S) ≃ Fin (n - S.card - 1)) {j : Fin n} (hj : j ∈ S) :
    (assemblePermFn i hS e₁ e₂ j).val = (e₁ ⟨j, hj⟩).val := by
  rw [assemblePermFn, dite_eq_left hj]

private lemma assemblePermFn_self {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) (e₁ : S ≃ Fin S.card)
    (e₂ : ↥((Finset.univ.erase i) \ S) ≃ Fin (n - S.card - 1)) :
    (assemblePermFn i hS e₁ e₂ i).val = S.card := by
  have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
  rw [assemblePermFn, dite_eq_right hiS, dite_eq_left rfl]

private lemma assemblePermFn_sdiff {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) (e₁ : S ≃ Fin S.card)
    (e₂ : ↥((Finset.univ.erase i) \ S) ≃ Fin (n - S.card - 1))
    {j : Fin n} (hj : j ∈ (Finset.univ.erase i) \ S) :
    (assemblePermFn i hS e₁ e₂ j).val = S.card + 1 + (e₂ ⟨j, hj⟩).val := by
  rcases Finset.mem_sdiff.mp hj with ⟨hje, hjS⟩
  rw [assemblePermFn, dite_eq_right hjS, dite_eq_right (Finset.mem_erase.mp hje).1]

private noncomputable def assemblePerm {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) (e₁ : S ≃ Fin S.card)
    (e₂ : ↥((Finset.univ.erase i) \ S) ≃ Fin (n - S.card - 1)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (assemblePermFn i hS e₁ e₂)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦ by
      have hval := congrArg Fin.val heq
      by_cases h1S : j₁ ∈ S <;> by_cases h2S : j₂ ∈ S
      · rw [assemblePermFn_mem hS e₁ e₂ h1S, assemblePermFn_mem hS e₁ e₂ h2S] at hval
        have he1 : e₁ ⟨j₁, h1S⟩ = e₁ ⟨j₂, h2S⟩ := Fin.ext hval
        exact congrArg Subtype.val (e₁.injective he1)
      · by_cases h2i : j₂ = i
        · rw [h2i] at hval
          rw [assemblePermFn_mem hS e₁ e₂ h1S, assemblePermFn_self hS e₁ e₂] at hval
          have := (e₁ ⟨j₁, h1S⟩).isLt; omega
        · have h2T : j₂ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2i, Finset.mem_univ j₂⟩, h2S⟩
          rw [assemblePermFn_mem hS e₁ e₂ h1S, assemblePermFn_sdiff hS e₁ e₂ h2T] at hval
          have := (e₁ ⟨j₁, h1S⟩).isLt; omega
      · by_cases h1i : j₁ = i
        · rw [h1i] at hval
          rw [assemblePermFn_self hS e₁ e₂, assemblePermFn_mem hS e₁ e₂ h2S] at hval
          have := (e₁ ⟨j₂, h2S⟩).isLt; omega
        · have h1T : j₁ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ j₁⟩, h1S⟩
          rw [assemblePermFn_sdiff hS e₁ e₂ h1T, assemblePermFn_mem hS e₁ e₂ h2S] at hval
          have := (e₁ ⟨j₂, h2S⟩).isLt; omega
      · by_cases h1i : j₁ = i <;> by_cases h2i : j₂ = i
        · exact h1i.trans h2i.symm
        · have h2T : j₂ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2i, Finset.mem_univ j₂⟩, h2S⟩
          rw [h1i] at hval
          rw [assemblePermFn_self hS e₁ e₂, assemblePermFn_sdiff hS e₁ e₂ h2T] at hval
          omega
        · have h1T : j₁ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ j₁⟩, h1S⟩
          rw [h2i] at hval
          rw [assemblePermFn_sdiff hS e₁ e₂ h1T, assemblePermFn_self hS e₁ e₂] at hval
          omega
        · have h1T : j₁ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ j₁⟩, h1S⟩
          have h2T : j₂ ∈ (Finset.univ.erase i) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2i, Finset.mem_univ j₂⟩, h2S⟩
          rw [assemblePermFn_sdiff hS e₁ e₂ h1T, assemblePermFn_sdiff hS e₁ e₂ h2T] at hval
          have he2 : e₂ ⟨j₁, h1T⟩ = e₂ ⟨j₂, h2T⟩ := Fin.ext (by omega)
          exact congrArg Subtype.val (e₂.injective he2))

/-- Exact count of permutations `π : Equiv.Perm (Fin n)` whose predecessor set `predCoalition π i`
equals a given coalition `S ⊆ Finset.univ.erase i`. -/
theorem card_filter_predCoalition_eq {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ predCoalition π i = S)).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  let T : Finset (Fin n) := (Finset.univ.erase i) \ S
  have hT_card : T.card = n - S.card - 1 := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have h_mem : ∀ e₁ e₂ {j} (hj : j ∈ S), (assemblePerm i hS e₁ e₂ j).val = (e₁ ⟨j, hj⟩).val :=
    fun _ _ _ hj ↦ by rw [assemblePerm, Equiv.ofBijective_apply, assemblePermFn_mem hS _ _ hj]
  have h_self : ∀ e₁ e₂, (assemblePerm i hS e₁ e₂ i).val = S.card :=
    fun _ _ ↦ by rw [assemblePerm, Equiv.ofBijective_apply, assemblePermFn_self]
  have h_sdiff : ∀ e₁ e₂ {j} (hj : j ∈ T),
      (assemblePerm i hS e₁ e₂ j).val = S.card + 1 + (e₂ ⟨j, hj⟩).val :=
    fun _ _ _ hj ↦ by rw [assemblePerm, Equiv.ofBijective_apply, assemblePermFn_sdiff hS _ _ hj]
  have hbij : ((Finset.univ : Finset (S ≃ Fin S.card)) ×ˢ
      (Finset.univ : Finset (T ≃ Fin (n - S.card - 1)))).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ predCoalition π i = S)).card := by
    refine Finset.card_bij (fun p _ ↦ assemblePerm i hS p.1 p.2) (fun p _ ↦ ?_) ?_ ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext j
      rw [mem_predCoalition, Fin.lt_def, h_self]
      by_cases hjS : j ∈ S
      · rw [h_mem p.1 p.2 hjS]; exact iff_of_true (p.1 ⟨j, hjS⟩).isLt hjS
      · by_cases hji : j = i
        · subst hji; rw [h_self]; exact iff_of_false (Nat.lt_irrefl _) hjS
        · have hjT : j ∈ T :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩
          rw [h_sdiff p.1 p.2 hjT]; exact iff_of_false (by omega) hjS
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (Equiv.ext fun x ↦ ?_) (Equiv.ext fun y ↦ ?_)
      · have h1 := h_mem p₁.1 p₁.2 x.2; have h2 := h_mem p₂.1 p₂.2 x.2
        rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
      · have h1 := h_sdiff p₁.1 p₁.2 y.2; have h2 := h_sdiff p₂.1 p₂.2 y.2
        rw [heq] at h1; exact Fin.ext (Nat.add_left_cancel (h1.symm.trans h2))
    · intro π hπ
      have hpred : predCoalition π i = S := (Finset.mem_filter.mp hπ).2
      have hpi_val : (π i).val = S.card := by rw [predCoalition_val_eq_card, hpred]
      have hgt_sdiff : ∀ {y : Fin n}, y ∈ T → S.card < (π y).val := by
        intro y hy; rcases Finset.mem_sdiff.mp hy with ⟨hye, hyS⟩
        rcases lt_or_gt_of_ne (fun he ↦ (Finset.mem_erase.mp hye).1 (π.injective he)) with h | h
        · exact (hyS (hpred ▸ ((mem_predCoalition π i y).mpr h))).elim
        · omega
      let e₁ : S ≃ Fin S.card := Equiv.ofBijective
        (fun x ↦ ⟨(π x.1).val, by
          have := (mem_predCoalition π i x.1).mp (hpred.symm ▸ x.2); omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ Subtype.ext (π.injective (Fin.ext (Fin.mk.inj h))), by simp⟩)
      let e₂ : T ≃ Fin (n - S.card - 1) := Equiv.ofBijective
        (fun y ↦ ⟨(π y.1).val - (S.card + 1), by
          have := hgt_sdiff y.2; have := (π y.1).isLt; omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun y₁ y₂ h ↦ by
            have := hgt_sdiff y₁.2; have := hgt_sdiff y₂.2; have := Fin.mk.inj h
            exact Subtype.ext (π.injective (Fin.ext (by omega))), by simp [hT_card]⟩)
      refine ⟨(e₁, e₂), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩; ext j
      by_cases hjS : j ∈ S
      · rw [h_mem e₁ e₂ hjS]; rfl
      · by_cases hji : j = i
        · subst hji; rw [h_self, hpi_val]
        · have hjT : j ∈ T :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩
          rw [h_sdiff e₁ e₂ hjT]; have := hgt_sdiff hjT
          change S.card + 1 + ((π j).val - (S.card + 1)) = (π j).val; omega
  rw [← hbij, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp)),
    Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hT_card]))]; simp [hT_card]

/-- Permutation-average representation of the Shapley value (Eq. 3). -/
theorem shapleyValue_eq_perm_sum {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    GameTheory.Coalition.shapleyValue v i =
      ((Nat.factorial n : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          (v (insert i (predCoalition π i)) - v (predCoalition π i)) := by
  rw [← cooperativeGame_shapleyValue_eq, CooperativeGame.shapleyValue_eq_avg_marginalVector,
    one_div]
  have hcard : ((Fintype.card (Fin n)).factorial : ℝ)⁻¹ = ((Nat.factorial n : ℝ))⁻¹ := by
    rw [Fintype.card_fin]
  rw [hcard]
  congr 1
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let e : Equiv.Perm (Fin n) ≃ (Fin (Fintype.card (Fin n)) ≃ Fin n) :=
    { toFun := fun π ↦ c.trans π.symm
      invFun := fun σ ↦ (c.symm.trans σ).symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  refine (Equiv.sum_comp e
    (fun σ : Fin (Fintype.card (Fin n)) ≃ Fin n ↦
      CooperativeGame.marginalVector v σ i)).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hpred : CooperativeGame.predecessors (e π) i = predCoalition π i := by
    ext j
    rw [CooperativeGame.mem_predecessors_iff, mem_predCoalition, Fin.lt_def, Fin.lt_def]
    rfl
  rw [CooperativeGame.marginalVector_def, hpred]

/-- Counterexample to the literal source index expression `S^i_π = {j : π(j) < i}` in
`main.tex:278`: for `n = 2`, `i = 1`, and the additive cardinality game
`v S = (S.card : ℝ)`, the literal permutation sum equals `1 / 2`, whereas the true Shapley value
`shapleyValue v 1` equals `1`. -/
theorem perm_formula_literal_typo_counterexample :
    let v : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
    let typoPred : Equiv.Perm (Fin 2) → Fin 2 → Finset (Fin 2) :=
      fun π i ↦ Finset.univ.filter (fun j : Fin 2 ↦ π j < i)
    IsCoalitionalGame v ∧
      ((Nat.factorial 2 : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin 2),
          (v (insert (1 : Fin 2) (typoPred π 1)) - v (typoPred π 1)) = 1 / 2 ∧
      GameTheory.Coalition.shapleyValue v (1 : Fin 2) = 1 ∧
      ((Nat.factorial 2 : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin 2),
          (v (insert (1 : Fin 2) (typoPred π 1)) - v (typoPred π 1)) ≠
        GameTheory.Coalition.shapleyValue v (1 : Fin 2) := by
  dsimp only
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    match h0 : π 0, h1 : π 1 with
    | 0, 0 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    | 0, 1 => left; ext x; fin_cases x <;> simp [h0, h1]
    | 1, 0 => right; ext x; fin_cases x <;> simp [h0, h1]
    | 1, 1 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  have h1 : ((Nat.factorial 2 : ℝ))⁻¹ *
      ∑ π : Equiv.Perm (Fin 2),
        (((insert (1 : Fin 2) (Finset.univ.filter (fun j : Fin 2 ↦ π j < 1))).card : ℝ) -
          ((Finset.univ.filter (fun j : Fin 2 ↦ π j < 1)).card : ℝ)) = 1 / 2 := by
    rw [huniv, Finset.sum_pair (by decide)]
    rw [show (insert (1 : Fin 2)
      (Finset.univ.filter (fun j : Fin 2 ↦ Equiv.refl (Fin 2) j < 1))).card = 2 by decide,
      show (Finset.univ.filter (fun j : Fin 2 ↦ Equiv.refl (Fin 2) j < 1)).card = 1 by decide,
      show (insert (1 : Fin 2)
        (Finset.univ.filter (fun j : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 j < 1))).card = 1 by decide,
      show (Finset.univ.filter (fun j : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 j < 1)).card = 1 by decide]
    norm_num [Nat.factorial]
  have h2 : GameTheory.Coalition.shapleyValue (fun S : Finset (Fin 2) ↦ (S.card : ℝ)) 1 = 1 := by
    rw [shapleyValue_eq_binom_sum,
      show (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} by decide,
      Finset.sum_pair (by decide)]; norm_num
  refine ⟨by simp [IsCoalitionalGame], h1, h2, ?_⟩
  rw [h1, h2]; norm_num

end Representations

/-! ### 3. Efficiency and Shapley's uniqueness theorem -/

section EfficiencyAndUniqueness

/-- Efficiency of the Shapley value on a coalitional game (Eq. 4): the sum of
all players' Shapley values equals the worth `v Finset.univ` of the grand coalition. -/
theorem sum_shapleyValue_of_isCoalitionalGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (hv : IsCoalitionalGame v) :
    ∑ i : ι, GameTheory.Coalition.shapleyValue v i = v Finset.univ := by
  rw [GameTheory.Coalition.sum_shapleyValue, (isCoalitionalGame_iff v).mp hv, sub_zero]

/-- Shapley's axiomatic uniqueness theorem (Maschler–Solan–Zamir 2013; `main.tex:280`) using the
direct swap-symmetry condition on coalitions `S` disjoint from `{i, j}`. -/
theorem shapleyValue_unique_of_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (Finset ι → ℝ) → ι → ℝ)
    (heff : ∀ v : Finset ι → ℝ, IsCoalitionalGame v → ∑ i : ι, φ v i = v Finset.univ)
    (hnull : ∀ (v : Finset ι → ℝ) (i : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → φ v i = 0)
    (hsym : ∀ (v : Finset ι → ℝ) (i j : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → φ v i = φ v j)
    (hadd : ∀ v w : Finset ι → ℝ, IsCoalitionalGame v → IsCoalitionalGame w →
      ∀ i : ι, φ (v + w) i = φ v i + φ w i)
    {v : Finset ι → ℝ} (hv : IsCoalitionalGame v) (i : ι) :
    φ v i = GameTheory.Coalition.shapleyValue v i := by
  have h := CooperativeGame.eq_shapleyValue_of_axioms φ
    (fun w hw ↦ CooperativeGame.isEfficient_iff.mpr (heff w hw))
    (fun w hw k l hkl ↦ hsym w k l hw hkl)
    (fun w hw k hk ↦ hnull w k hw hk)
    (fun u w hu hw ↦ funext fun k ↦ hadd u w hu hw k)
    hv
  exact (congrFun h i).trans (cooperativeGame_shapleyValue_eq v i)

/-- Shapley's uniqueness theorem (cited to Maschler–Solan–Zamir 2013 in `main.tex:280`): any
allocation rule `φ : (Finset ι → ℝ) → ι → ℝ` satisfying Efficiency, Null Player, Symmetry, and
Additivity on coalitional games (`IsCoalitionalGame v`) coincides with
`GameTheory.Coalition.shapleyValue`. -/
theorem shapleyValue_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (Finset ι → ℝ) → ι → ℝ)
    (heff : ∀ v : Finset ι → ℝ, IsCoalitionalGame v → ∑ i : ι, φ v i = v Finset.univ)
    (hnull : ∀ (v : Finset ι → ℝ) (i : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → φ v i = 0)
    (hsym : ∀ (v : Finset ι → ℝ) (i j : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, v (S.map (Equiv.swap i j).toEmbedding) = v S) → φ v i = φ v j)
    (hadd : ∀ v w : Finset ι → ℝ, IsCoalitionalGame v → IsCoalitionalGame w →
      ∀ i : ι, φ (v + w) i = φ v i + φ w i)
    {v : Finset ι → ℝ} (hv : IsCoalitionalGame v) (i : ι) :
    φ v i = GameTheory.Coalition.shapleyValue v i := by
  refine shapleyValue_unique_of_symmetric φ heff hnull (fun w a b hw hab ↦ ?_) hadd hv i
  refine hsym w a b hw fun S ↦ ?_
  have hmap_iff : ∀ T : Finset ι, (a ∈ T ↔ b ∈ T) →
      T.map (Equiv.swap a b).toEmbedding = T := by
    intro T hiff
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hx ↦ ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hya : y = a
      · subst hya; rw [Equiv.swap_apply_left]; exact hiff.mp hy
      · by_cases hyb : y = b
        · subst hyb; rw [Equiv.swap_apply_right]; exact hiff.mpr hy
        · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
    · by_cases hxa : x = a
      · subst hxa; rw [Equiv.swap_apply_left]; exact hiff.mp hx
      · by_cases hxb : x = b
        · subst hxb; rw [Equiv.swap_apply_right]; exact hiff.mpr hx
        · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · rw [hmap_iff S (iff_of_true ha hb)]
    · have haT : a ∉ S.erase a := Finset.notMem_erase a S
      have hbT : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
      have hS_eq : insert a (S.erase a) = S := Finset.insert_erase ha
      calc
        w (S.map (Equiv.swap a b).toEmbedding)
            = w ((insert a (S.erase a)).map (Equiv.swap a b).toEmbedding) := by rw [hS_eq]
        _ = w (insert b (S.erase a)) := by
            rw [Finset.map_insert, Function.Embedding.coeFn_mk, Equiv.swap_apply_left,
              hmap_iff (S.erase a) (iff_of_false haT hbT)]
        _ = w (insert a (S.erase a)) := (hab (S.erase a) haT hbT).symm
        _ = w S := by rw [hS_eq]
  · by_cases hb : b ∈ S
    · have haT : a ∉ S.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
      have hbT : b ∉ S.erase b := Finset.notMem_erase b S
      have hS_eq : insert b (S.erase b) = S := Finset.insert_erase hb
      calc
        w (S.map (Equiv.swap a b).toEmbedding)
            = w ((insert b (S.erase b)).map (Equiv.swap a b).toEmbedding) := by rw [hS_eq]
        _ = w (insert a (S.erase b)) := by
            rw [Finset.map_insert, Function.Embedding.coeFn_mk, Equiv.swap_apply_right,
              hmap_iff (S.erase b) (iff_of_false haT hbT)]
        _ = w (insert b (S.erase b)) := hab (S.erase b) haT hbT
        _ = w S := by rw [hS_eq]
    · rw [hmap_iff S (iff_of_false ha hb)]

/-- Non-vacuity witness for `shapleyValue_unique`: `GameTheory.Coalition.shapleyValue` satisfies
Efficiency, Null Player, Swap Symmetry, and Additivity on all coalitional games. -/
theorem shapleyValue_satisfies_axioms {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ v : Finset ι → ℝ, IsCoalitionalGame v →
      ∑ i : ι, GameTheory.Coalition.shapleyValue v i = v Finset.univ) ∧
    (∀ (v : Finset ι → ℝ) (i : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) →
      GameTheory.Coalition.shapleyValue v i = 0) ∧
    (∀ (v : Finset ι → ℝ) (i j : ι), IsCoalitionalGame v →
      (∀ S : Finset ι, v (S.map (Equiv.swap i j).toEmbedding) = v S) →
      GameTheory.Coalition.shapleyValue v i = GameTheory.Coalition.shapleyValue v j) ∧
    (∀ v w : Finset ι → ℝ, IsCoalitionalGame v → IsCoalitionalGame w →
      ∀ i : ι, GameTheory.Coalition.shapleyValue (v + w) i =
        GameTheory.Coalition.shapleyValue v i + GameTheory.Coalition.shapleyValue w i) :=
  ⟨fun _ hv ↦ sum_shapleyValue_of_isCoalitionalGame hv,
   fun _ _ _ h ↦ GameTheory.Coalition.shapleyValue_eq_zero_of_forall_insert_eq h,
   fun _ _ _ _ h ↦ GameTheory.Coalition.shapleyValue_eq_of_swap_invariant h,
   fun v w _ _ i ↦ GameTheory.Coalition.shapleyValue_add v w i⟩

end EfficiencyAndUniqueness

/-! ### 4. Square-game factorization and approximation -/

section SquareGame

/-- Exact algebraic factorization of the Shapley value of a squared characteristic function
`v(S) = σ(S)^2` (`main.tex:289`). -/
theorem shapleyValue_sq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Finset ι → ℝ) (i : ι) :
    GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ.erase i).powerset,
          (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ *
            ((σ (insert i S) - σ S) * (σ (insert i S) + σ S)) := by
  rw [shapleyValue_eq_binom_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Constant-factor specialization (`main.tex:290`): when `σ(S ∪ {i}) + σ(S) = lam` for every
`S ⊆ Finset.univ.erase i`, `Sh_i(σ^2) = Sh_i(σ) * lam`. -/
theorem shapleyValue_sq_eq_mul_of_forall_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Finset ι → ℝ} {i : ι} {lam : ℝ}
    (hlam : ∀ S ∈ (Finset.univ.erase i).powerset, σ (insert i S) + σ S = lam) :
    GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i =
      GameTheory.Coalition.shapleyValue σ i * lam := by
  rw [shapleyValue_sq_eq_sum, shapleyValue_eq_binom_sum]
  have hsum :
      (∑ S ∈ (Finset.univ.erase i).powerset,
        (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ *
          ((σ (insert i S) - σ S) * (σ (insert i S) + σ S))) =
      (∑ S ∈ (Finset.univ.erase i).powerset,
        (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ * (σ (insert i S) - σ S)) * lam := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hlam S hS]; ring
  rw [hsum]; ring

/-- Efficiency normalization of the square-game proportionality factor (Eq. 5): if
`IsCoalitionalGame σ`, `σ Finset.univ ≠ 0`, and `Sh_i(σ^2) = Sh_i(σ) * lam` for all `i`, then
`lam = σ Finset.univ` and `Sh_i(σ) = Sh_i(σ^2) / σ Finset.univ`. -/
theorem shapleyValue_eq_div_of_sq_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Finset ι → ℝ} (hσ : IsCoalitionalGame σ) (huniv : σ Finset.univ ≠ 0) {lam : ℝ}
    (hprop : ∀ i : ι, GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i =
      GameTheory.Coalition.shapleyValue σ i * lam) (i : ι) :
    GameTheory.Coalition.shapleyValue σ i =
      GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i / σ Finset.univ := by
  have hsq : IsCoalitionalGame (fun S ↦ σ S ^ 2) := by
    rw [isCoalitionalGame_iff] at hσ ⊢; simp [hσ]
  have hsum_sq := sum_shapleyValue_of_isCoalitionalGame hsq
  have hsum_σ := sum_shapleyValue_of_isCoalitionalGame hσ
  have hlam_eq : lam = σ Finset.univ := by
    have h1 : σ Finset.univ ^ 2 = σ Finset.univ * lam := by
      calc
        σ Finset.univ ^ 2 = ∑ j : ι, GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j :=
          hsum_sq.symm
        _ = ∑ j : ι, GameTheory.Coalition.shapleyValue σ j * lam :=
          Finset.sum_congr rfl fun j _ ↦ hprop j
        _ = (∑ j : ι, GameTheory.Coalition.shapleyValue σ j) * lam :=
          (Finset.sum_mul _ _ _).symm
        _ = σ Finset.univ * lam := by rw [hsum_σ]
    exact mul_left_cancel₀ huniv (by linarith [sq (σ Finset.univ)])
  rw [hprop i, hlam_eq, mul_div_cancel_right₀ _ huniv]

/-- Non-degenerate witness for `shapleyValue_eq_div_of_sq_eq_mul` (Eq. 5)
on `Fin 2` with the additive cardinality game `σ S = (S.card : ℝ)`: `IsCoalitionalGame σ`,
`σ Finset.univ = 2 ≠ 0`, `Sh_i(σ^2) = Sh_i(σ) * 2` for all `i : Fin 2`, and
`Sh_i(σ) = Sh_i(σ^2) / σ Finset.univ` for all `i : Fin 2`. -/
theorem finTwo_squareGame_exact_witness :
    let σ : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
    IsCoalitionalGame σ ∧
      σ Finset.univ = 2 ∧
      σ Finset.univ ≠ 0 ∧
      (∀ i : Fin 2,
        GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i =
          GameTheory.Coalition.shapleyValue σ i * 2) ∧
      (∀ i : Fin 2,
        GameTheory.Coalition.shapleyValue σ i =
          GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i / σ Finset.univ) := by
  dsimp only
  let σ : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
  have hσ : IsCoalitionalGame σ := by simp [IsCoalitionalGame, σ]
  have huniv_eq : σ Finset.univ = 2 := by simp [σ]
  have huniv_ne : σ Finset.univ ≠ 0 := by rw [huniv_eq]; norm_num
  have hprop : ∀ i : Fin 2,
      GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i =
        GameTheory.Coalition.shapleyValue σ i * 2 := by
    have h0 : GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) 0 =
        GameTheory.Coalition.shapleyValue σ 0 * 2 := by
      have h1 : GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) 0 = 2 := by
        rw [shapleyValue_eq_binom_sum,
          show (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} by decide,
          Finset.sum_pair (by decide)]
        norm_num [σ]
      have h2 : GameTheory.Coalition.shapleyValue σ 0 = 1 := by
        rw [shapleyValue_eq_binom_sum,
          show (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} by decide,
          Finset.sum_pair (by decide)]
        norm_num [σ]
      rw [h1, h2]
      norm_num
    have h1 : GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) 1 =
        GameTheory.Coalition.shapleyValue σ 1 * 2 := by
      have h1' : GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) 1 = 2 := by
        rw [shapleyValue_eq_binom_sum,
          show (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} by decide,
          Finset.sum_pair (by decide)]
        norm_num [σ]
      have h2' : GameTheory.Coalition.shapleyValue σ 1 = 1 := by
        rw [shapleyValue_eq_binom_sum,
          show (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} by decide,
          Finset.sum_pair (by decide)]
        norm_num [σ]
      rw [h1', h2']
      norm_num
    intro i
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨hσ, huniv_eq, huniv_ne, hprop, fun i ↦ ?_⟩
  exact shapleyValue_eq_div_of_sq_eq_mul hσ huniv_ne hprop i

/-- Quantitative error bound for the square-game linear approximation
`Sh_i(σ^2) ≈ lam * Sh_i(σ)` (`main.tex:289–296`, Eq. (5)). -/
theorem abs_shapleyValue_sq_sub_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Finset ι → ℝ} {i : ι} {lam ε : ℝ}
    (hε : ∀ S ∈ (Finset.univ.erase i).powerset, |σ (insert i S) + σ S - lam| ≤ ε) :
    |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
        lam * GameTheory.Coalition.shapleyValue σ i| ≤
      ε * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ.erase i).powerset,
          (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ * |σ (insert i S) - σ S|) := by
  have hdiff :
      GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
          lam * GameTheory.Coalition.shapleyValue σ i =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ.erase i).powerset,
            (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ *
              ((σ (insert i S) - σ S) * (σ (insert i S) + σ S - lam)) := by
    rw [shapleyValue_sq_eq_sum, shapleyValue_eq_binom_sum,
      ← mul_assoc, mul_comm lam, mul_assoc, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum_le :
      |∑ S ∈ (Finset.univ.erase i).powerset,
        (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ *
          ((σ (insert i S) - σ S) * (σ (insert i S) + σ S - lam))| ≤
      ε * ∑ S ∈ (Finset.univ.erase i).powerset,
        (((Fintype.card ι - 1).choose S.card : ℝ))⁻¹ * |σ (insert i S) - σ S| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have h1 := mul_le_mul_of_nonneg_left (hε S hS) (abs_nonneg (σ (insert i S) - σ S))
    have h2 := mul_le_mul_of_nonneg_left h1
      (inv_nonneg.mpr (Nat.cast_nonneg ((Fintype.card ι - 1).choose S.card)))
    linarith
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

/-- For a monotone characteristic function `σ`, the square-game linear approximation error
simplifies directly to `ε * Sh_i(σ)` (`main.tex:289–296`, Eq. (5)). -/
theorem abs_shapleyValue_sq_sub_mul_le_of_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Finset ι → ℝ} (hmono : Monotone σ) {i : ι} {lam ε : ℝ}
    (hε : ∀ S ∈ (Finset.univ.erase i).powerset, |σ (insert i S) + σ S - lam| ≤ ε) :
    |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
        lam * GameTheory.Coalition.shapleyValue σ i| ≤
      ε * GameTheory.Coalition.shapleyValue σ i := by
  refine (abs_shapleyValue_sq_sub_mul_le hε).trans_eq ?_
  rw [shapleyValue_eq_binom_sum]
  congr 2; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hmono (Finset.subset_insert i S)))]

/-- Quantitative error bounds for the efficiency normalization `lam ≈ σ(univ)` and the
resulting square-game approximation `Sh_i(σ) ≈ Sh_i(σ^2) / σ(univ)`
(`main.tex:293–295`, Eq. (5)). -/
theorem abs_shapleyValue_sub_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Finset ι → ℝ} (hσ : IsCoalitionalGame σ) (huniv : σ Finset.univ ≠ 0) (lam : ℝ) :
    |σ Finset.univ - lam| ≤
      (∑ j : ι, |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j -
        lam * GameTheory.Coalition.shapleyValue σ j|) / |σ Finset.univ| ∧
    ∀ i : ι,
      |GameTheory.Coalition.shapleyValue σ i -
          GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i / σ Finset.univ| ≤
        ((∑ j : ι, |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j -
            lam * GameTheory.Coalition.shapleyValue σ j|) / |σ Finset.univ| *
            |GameTheory.Coalition.shapleyValue σ i| +
          |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
            lam * GameTheory.Coalition.shapleyValue σ i|) / |σ Finset.univ| := by
  have hsq : IsCoalitionalGame (fun S ↦ σ S ^ 2) := by
    rw [isCoalitionalGame_iff] at hσ ⊢; simp [hσ]
  have hsum_sq := sum_shapleyValue_of_isCoalitionalGame hsq
  have hsum_σ := sum_shapleyValue_of_isCoalitionalGame hσ
  have hprod :
      σ Finset.univ * (σ Finset.univ - lam) =
        ∑ j : ι, (GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j -
          lam * GameTheory.Coalition.shapleyValue σ j) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_sq, hsum_σ]
    ring
  have habs :
      |σ Finset.univ| * |σ Finset.univ - lam| ≤
        ∑ j : ι, |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j -
          lam * GameTheory.Coalition.shapleyValue σ j| := by
    rw [← abs_mul, hprod]
    exact Finset.abs_sum_le_sum_abs _ _
  have hlam :
      |σ Finset.univ - lam| ≤
        (∑ j : ι, |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) j -
          lam * GameTheory.Coalition.shapleyValue σ j|) / |σ Finset.univ| :=
    (le_div_iff₀' (abs_pos.mpr huniv)).mpr habs
  refine ⟨hlam, fun i ↦ ?_⟩
  have hid :
      GameTheory.Coalition.shapleyValue σ i -
          GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i / σ Finset.univ =
        ((σ Finset.univ - lam) * GameTheory.Coalition.shapleyValue σ i -
          (GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
            lam * GameTheory.Coalition.shapleyValue σ i)) / σ Finset.univ := by
    field_simp [huniv]
    ring
  rw [hid, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have htri :
      |(σ Finset.univ - lam) * GameTheory.Coalition.shapleyValue σ i -
          (GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
            lam * GameTheory.Coalition.shapleyValue σ i)| ≤
        |σ Finset.univ - lam| * |GameTheory.Coalition.shapleyValue σ i| +
          |GameTheory.Coalition.shapleyValue (fun S ↦ σ S ^ 2) i -
            lam * GameTheory.Coalition.shapleyValue σ i| := by
    rw [← abs_mul]
    exact abs_sub _ _
  exact htri.trans (add_le_add_left (mul_le_mul_of_nonneg_right hlam (abs_nonneg _)) _)

end SquareGame

/-! ### 5. Stratified subset-size Monte Carlo estimator -/

section MonteCarlo

private lemma card_powersetCard_erase_fin {n : ℕ} (i : Fin n) (k : ℕ) :
    ((Finset.univ.erase i).powersetCard k).card = (n - 1).choose k := by
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Conditional expectation of the marginal contribution `v(S ∪ {i}) - v(S)` given that `S` is
sampled uniformly from all `k`-element subsets of `Finset.univ.erase i`. -/
@[expose] noncomputable def mcSubsetAvg {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  (((Finset.univ.erase i).powersetCard k).card : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ.erase i).powersetCard k, (v (insert i S) - v S)

theorem mcSubsetAvg_def {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (k : ℕ) :
    mcSubsetAvg v i k =
      (((Finset.univ.erase i).powersetCard k).card : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ.erase i).powersetCard k, (v (insert i S) - v S) := rfl

@[simp, grind =]
theorem mcSubsetAvg_apply {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (k : ℕ) :
    mcSubsetAvg v i k =
      (((Finset.univ.erase i).powersetCard k).card : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ.erase i).powersetCard k, (v (insert i S) - v S) := rfl

/-- Population expectation of the stratified Monte Carlo Shapley estimator drawing `k` uniformly
from `{0, ..., n - 1}` and then `S` uniformly from `k`-subsets of `Finset.univ.erase i`
(Section 2.2). -/
@[expose] noncomputable def mcShapleyMean {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, mcSubsetAvg v i k

theorem mcShapleyMean_def {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    mcShapleyMean v i = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, mcSubsetAvg v i k := rfl

@[simp, grind =]
theorem mcShapleyMean_apply {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    mcShapleyMean v i = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, mcSubsetAvg v i k := rfl

/-- Unbiasedness of the stratified subset-size Monte Carlo estimator: `mcShapleyMean v i` equals
the exact Shapley value `GameTheory.Coalition.shapleyValue v i`. -/
theorem mcShapleyMean_eq_shapleyValue {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    mcShapleyMean v i = GameTheory.Coalition.shapleyValue v i := by
  rw [shapleyValue_eq_binom_sum, mcShapleyMean_apply, Fintype.card_fin]
  have hmaps : ∀ S ∈ (Finset.univ.erase i).powerset, S.card ∈ Finset.range n := by
    intro S hS; rw [Finset.mem_range]
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have := i.isLt; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : (Finset.univ.erase i).powerset.filter (fun S : Finset (Fin n) ↦ S.card = k) =
      (Finset.univ.erase i).powersetCard k := by ext S; simp [Finset.mem_powersetCard]
  rw [mcSubsetAvg_apply, hfilt, card_powersetCard_erase_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private noncomputable def uniformFinPMF (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n))

private noncomputable def uniformPowersetCardPMF {n : ℕ} (i : Fin n) (k : Fin n) :
    PMF (Finset (Fin n)) :=
  PMF.ofFinset
    (fun S ↦ if S ∈ (Finset.univ.erase i).powersetCard k.val then
      (((Finset.univ.erase i).powersetCard k.val).card : ℝ≥0∞)⁻¹ else 0)
    ((Finset.univ.erase i).powersetCard k.val)
    (by
      have hpos : 0 < ((Finset.univ.erase i).powersetCard k.val).card := by
        rw [card_powersetCard_erase_fin]; exact Nat.choose_pos (by have := k.isLt; omega)
      rw [Finset.sum_congr rfl (fun _ hS ↦ ite_eq_left_iff.mpr fun h ↦ (h hS).elim),
        Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos))
        (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim)

/-- Single-draw probability mass function of the stratified Monte Carlo Shapley sampler
(Section 2.2): draw `k : Fin n` uniformly on `Fin n` and then draw `S`
uniformly from `(Finset.univ.erase i).powersetCard k.val`. -/
noncomputable def mcShapleyDrawPMF (n : ℕ) [NeZero n] (i : Fin n) : PMF (Finset (Fin n)) :=
  (uniformFinPMF n).bind (uniformPowersetCardPMF i)

@[simp, grind =]
theorem mcShapleyDrawPMF_apply (n : ℕ) [NeZero n] (i : Fin n) (S : Finset (Fin n)) :
    mcShapleyDrawPMF n i S =
      ∑ k : Fin n, (n : ℝ≥0∞)⁻¹ *
        if S ∈ (Finset.univ.erase i).powersetCard k.val then
          (((Finset.univ.erase i).powersetCard k.val).card : ℝ≥0∞)⁻¹
        else 0 := by
  change ((uniformFinPMF n).bind (uniformPowersetCardPMF i)) S = _
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [uniformFinPMF, PMF.ofFintype_apply, uniformPowersetCardPMF, PMF.ofFinset_apply]

/-- Single-sample unbiasedness under `(mcShapleyDrawPMF n i).toMeasure`. -/
theorem integral_marginal_mcShapleyDrawPMF {n : ℕ} [NeZero n]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (v : Finset (Fin n) → ℝ) (i : Fin n) :
    ∫ S : Finset (Fin n), (v (insert i S) - v S) ∂(mcShapleyDrawPMF n i).toMeasure =
      GameTheory.Coalition.shapleyValue v i := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite),
    ← mcShapleyMean_eq_shapleyValue, mcShapleyMean_apply]
  have hreal : ∀ S : Finset (Fin n), ((mcShapleyDrawPMF n i).toMeasure).real {S} =
      ∑ k : Fin n, (n : ℝ)⁻¹ * if S ∈ (Finset.univ.erase i).powersetCard k.val then
        (((Finset.univ.erase i).powersetCard k.val).card : ℝ)⁻¹ else 0 := by
    intro S
    rw [MeasureTheory.Measure.real_def,
      (mcShapleyDrawPMF n i).toMeasure_apply_singleton S (measurableSet_singleton S),
      mcShapleyDrawPMF_apply, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]; split_ifs <;> simp
    · intro k _
      refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))) ?_
      split_ifs
      · exact ENNReal.inv_ne_top.mpr (by
          rw [card_powersetCard_erase_fin]
          exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
            (Nat.choose_pos (by have := k.isLt; omega))))
      · exact ENNReal.zero_ne_top
  simp_rw [smul_eq_mul, hreal, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mcSubsetAvg_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_subset (s₁ := (Finset.univ.erase i).powersetCard k.val)
      (Finset.subset_univ _)
      (fun S _ hS ↦ by simp only [hS, ↓reduceIte, mul_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [hS, ↓reduceIte, mul_assoc]

/-- Sample-mean Monte Carlo estimator of player `i`'s Shapley value from `N` independent
coalition draws `samples : Fin N → Finset (Fin n)` (Section 2.2). -/
noncomputable def mcShapleySampleEstimator {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (N : ℕ)
    (samples : Fin N → Finset (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ r : Fin N, (v (insert i (samples r)) - v (samples r))

theorem mcShapleySampleEstimator_def {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (N : ℕ) :
    mcShapleySampleEstimator v i N =
      fun samples ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, (v (insert i (samples r)) - v (samples r)) := by
  ext samples
  rw [mcShapleySampleEstimator.eq_def]

@[simp, grind =]
theorem mcShapleySampleEstimator_apply {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) (N : ℕ)
    (samples : Fin N → Finset (Fin n)) :
    mcShapleySampleEstimator v i N samples =
      (N : ℝ)⁻¹ * ∑ r : Fin N, (v (insert i (samples r)) - v (samples r)) := by
  rw [mcShapleySampleEstimator.eq_def]

/-- Unbiasedness of the `N`-sample Monte Carlo Shapley estimator under the `N`-fold product
measure `Measure.pi (fun _ : Fin N ↦ (mcShapleyDrawPMF n i).toMeasure)` for `0 < N`
(Section 2.2). -/
theorem integral_mcShapleySampleEstimator_eq_shapleyValue {n : ℕ} [NeZero n]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (v : Finset (Fin n) → ℝ) (i : Fin n) {N : ℕ} (hN : 0 < N) :
    ∫ samples : Fin N → Finset (Fin n), mcShapleySampleEstimator v i N samples
      ∂(MeasureTheory.Measure.pi (fun _ : Fin N ↦ (mcShapleyDrawPMF n i).toMeasure)) =
      GameTheory.Coalition.shapleyValue v i := by
  let μ : MeasureTheory.Measure (Finset (Fin n)) := (mcShapleyDrawPMF n i).toMeasure
  let P : MeasureTheory.Measure (Fin N → Finset (Fin n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin N ↦ μ)
  have hcoord : ∀ r : Fin N,
      ∫ samples : Fin N → Finset (Fin n), (v (insert i (samples r)) - v (samples r)) ∂P =
        GameTheory.Coalition.shapleyValue v i := by
    intro r
    rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite),
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun samples : Fin N → Finset (Fin n) ↦ samples r)
        (t := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ ↦ Finset.mem_univ _),
      ← integral_marginal_mcShapleyDrawPMF v i,
      MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hset : ((Finset.univ.filter (fun s : Fin N → Finset (Fin n) ↦ s r = S) :
          Finset (Fin N → Finset (Fin n))) : Set (Fin N → Finset (Fin n))) =
        Set.univ.pi (fun q : Fin N ↦ if q = r then {S} else Set.univ) := by
      ext s; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_pi, Set.mem_univ]
      refine ⟨fun h q _ ↦ ?_, fun h ↦ by simpa using h r trivial⟩
      split_ifs with hqr
      · subst hqr; exact h
      · trivial
    have hmarg : (∑ s ∈ Finset.univ.filter (fun s : Fin N → Finset (Fin n) ↦ s r = S),
        P.real {s}) = μ.real {S} := by
      rw [← MeasureTheory.measureReal_biUnion_finset
          (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ measurableSet_singleton _),
        show (⋃ s ∈ Finset.univ.filter (fun s : Fin N → Finset (Fin n) ↦ s r = S),
            ({s} : Set (Fin N → Finset (Fin n)))) =
          ((Finset.univ.filter (fun s : Fin N → Finset (Fin n) ↦ s r = S) :
            Finset (Fin N → Finset (Fin n))) : Set (Fin N → Finset (Fin n))) by
          ext x; simp,
        hset, MeasureTheory.Measure.real_def, MeasureTheory.Measure.pi_pi,
        Finset.prod_eq_single r (fun q _ hqr ↦ by simp [hqr, MeasureTheory.measure_univ])
          (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
      simp [MeasureTheory.Measure.real_def]
    rw [← hmarg, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  have hsum_int :
      ∫ samples : Fin N → Finset (Fin n),
        (∑ r : Fin N, (v (insert i (samples r)) - v (samples r))) ∂P =
      ∑ r : Fin N,
        ∫ samples : Fin N → Finset (Fin n), (v (insert i (samples r)) - v (samples r)) ∂P := by
    simp_rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite),
      Finset.smul_sum]
    exact Finset.sum_comm
  simp only [mcShapleySampleEstimator_apply]
  rw [MeasureTheory.integral_const_mul, hsum_int]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)), one_mul]

/-- Population expectation of the truncated Monte Carlo estimator in `main.tex:319`, which draws
`k` uniformly from `Finset.range (n - i.val)` of cardinality `n - i.val`. -/
@[expose] noncomputable def truncatedMcShapleyMean {n : ℕ} (v : Finset (Fin n) → ℝ)
    (i : Fin n) : ℝ :=
  ((n - i.val : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - i.val), mcSubsetAvg v i k

theorem truncatedMcShapleyMean_def {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    truncatedMcShapleyMean v i =
      ((n - i.val : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - i.val), mcSubsetAvg v i k := rfl

@[simp, grind =]
theorem truncatedMcShapleyMean_apply {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    truncatedMcShapleyMean v i =
      ((n - i.val : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - i.val), mcSubsetAvg v i k := rfl

/-- Counterexample to the truncated subset-size range `k ∈ Finset.range (n - i.val)` in
`main.tex:319` (`randint(0, num_players - i)`): for `n = 2`, `i = 1`, and the grand-coalition
unanimity game `v S = if S = Finset.univ then 1 else 0`, the truncated mean yields `0`, whereas the
true Shapley value `shapleyValue v 1` equals `1 / 2`. -/
theorem mc_algo_truncated_size_bias_counterexample :
    let v : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
    IsCoalitionalGame v ∧ truncatedMcShapleyMean v (1 : Fin 2) = 0 ∧
      GameTheory.Coalition.shapleyValue v (1 : Fin 2) = 1 / 2 ∧
      truncatedMcShapleyMean v (1 : Fin 2) ≠ GameTheory.Coalition.shapleyValue v (1 : Fin 2) := by
  dsimp only
  have h1 : truncatedMcShapleyMean
      (fun S : Finset (Fin 2) ↦ if S = Finset.univ then 1 else 0) 1 = 0 := by
    rw [truncatedMcShapleyMean_apply, show Finset.range (2 - (1 : Fin 2).val) = {0} by decide,
      Finset.sum_singleton, mcSubsetAvg_apply,
      show (Finset.univ.erase (1 : Fin 2)).powersetCard 0 = {∅} by decide, Finset.sum_singleton]
    simp [show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide,
      show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide]
  have h2 : GameTheory.Coalition.shapleyValue
      (fun S : Finset (Fin 2) ↦ if S = Finset.univ then 1 else 0) 1 = 1 / 2 := by
    rw [shapleyValue_eq_binom_sum,
      show (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} by decide,
      Finset.sum_pair (by decide)]
    simp [show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide,
      show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide,
      show insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ by decide]
  refine ⟨by simp [IsCoalitionalGame, show (∅ : Finset (Fin 2)) ≠
    Finset.univ by decide], h1, h2, ?_⟩
  rw [h1, h2]; norm_num

/-- Three-player counterexample where `(3 - 1)⁻¹ = 1 / 2 ≠ 1 / 3`: for `n = 3`, `i = 1`, and the
2-of-3 majority game `v S = if 2 ≤ S.card then 1 else 0`, the truncated estimator
`truncatedMcShapleyMean v 1` equals `1 / 2` while `shapleyValue v 1` equals `1 / 3`. -/
theorem mc_algo_truncated_size_bias_counterexample_finThree :
    let v : Finset (Fin 3) → ℝ := fun S ↦ if 2 ≤ S.card then 1 else 0
    IsCoalitionalGame v ∧ truncatedMcShapleyMean v (1 : Fin 3) = 1 / 2 ∧
      GameTheory.Coalition.shapleyValue v (1 : Fin 3) = 1 / 3 ∧
      truncatedMcShapleyMean v (1 : Fin 3) ≠ GameTheory.Coalition.shapleyValue v (1 : Fin 3) := by
  dsimp only
  let v : Finset (Fin 3) → ℝ := fun S ↦ if 2 ≤ S.card then 1 else 0
  have ha0 : mcSubsetAvg v 1 0 = 0 := by
    rw [mcSubsetAvg_apply, show (Finset.univ.erase (1 : Fin 3)).powersetCard 0 = {∅} by decide,
      Finset.sum_singleton]; norm_num [v]
  have ha1 : mcSubsetAvg v 1 1 = 1 := by
    rw [mcSubsetAvg_apply,
      show (Finset.univ.erase (1 : Fin 3)).powersetCard 1 = {{0}, {2}} by decide,
      Finset.sum_pair (by decide)]; norm_num [v]
  have ha2 : mcSubsetAvg v 1 2 = 0 := by
    rw [mcSubsetAvg_apply,
      show (Finset.univ.erase (1 : Fin 3)).powersetCard 2 = {{0, 2}} by decide,
      Finset.sum_singleton]; norm_num [v]
  have h1 : truncatedMcShapleyMean v 1 = 1 / 2 := by
    rw [truncatedMcShapleyMean_apply, show Finset.range (3 - (1 : Fin 3).val) = {0, 1} by decide,
      Finset.sum_pair (by decide), ha0, ha1]; norm_num
  have h2 : GameTheory.Coalition.shapleyValue v 1 = 1 / 3 := by
    rw [← mcShapleyMean_eq_shapleyValue, mcShapleyMean_apply,
      show Finset.range 3 = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), ha0, ha1, ha2]; norm_num
  refine ⟨by norm_num [IsCoalitionalGame, v], h1, h2, ?_⟩
  rw [h1, h2]; norm_num

end MonteCarlo

end Papers.arxiv_2103_05453
