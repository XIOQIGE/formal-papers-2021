module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Papers.arxiv_2110_05230.Order
public import Papers.arxiv_2110_05230.RandomMatrix
public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Probability.Distributions.Uniform

/-!
# Fractional Chromatic Number and Hall Ratio Bounds on List Packing

This module formalizes the fractional chromatic number and Hall ratio upper bounds on the list
packing number `χ_ℓ⋆(G)` from Cambie, Cames van Batenburg, Davies, and Kang,
"Packing list-colourings" (`arXiv:2110.05230`), proved under standard Lean axioms:

- `th_bipartiteLogN`: every bipartite graph `G` on `n` vertices satisfies
  `χ_ℓ⋆(G) ≤ (1 + o(1)) * log₂ n` as `n → ∞`;
- `thm_fractional` and `thm_fractional_linear`: every graph `G` on `n` vertices with at least
  one edge satisfies
  `χ_ℓ⋆(G) ≤ (5 + o(1)) * log n / log (χ_f(G) / (χ_f(G) - 1)) ≤ (5 + o(1)) * χ_f(G) * log n`
  as `n → ∞`;
- `thm_fractional_bounded`, `thm_fractional_bounded_linear`, `thm_fractional_fixed_rat`, and
  `thm_fractional_fixed_rat_linear`: when `χ_f(G)` is bounded above by a constant `M` (in
  particular, fixed at a rational `m ≥ 2`), the leading constant improves to `1 + o(1)`;
- `thm_hallratio`: every graph `G` on `n` vertices satisfies
  `χ_ℓ⋆(G) ≤ (5 + o(1)) * ρ(G) * (log n) ^ 2` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory

universe u

section AnalyticHelpers

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2lt
    _ = 1 := Real.log_exp 1

private lemma exists_nat_lt_log (B : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → B < Real.log (n : ℝ) := by
  refine ⟨max 2 (Nat.ceil (Real.exp B) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hlt : Real.exp B < (n : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (Real.exp B) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    push_cast at h2
    linarith
  calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos B) hlt

private lemma exists_nat_mul_log_lt_rpow {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → C * Real.log (n : ℝ) < (n : ℝ) ^ δ := by
  set B : ℝ := 2 * C / δ + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨max 2 (Nat.ceil (B ^ (2 / δ)) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hB_lt : B ^ (2 / δ) < (n : ℝ) := by
    have h1 : B ^ (2 / δ) ≤ (Nat.ceil (B ^ (2 / δ)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (B ^ (2 / δ)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    push_cast at h2
    linarith
  have hB_rpow : B < (n : ℝ) ^ (δ / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hB_lt (by positivity : 0 < δ / 2)
    rw [← Real.rpow_mul hB_pos.le] at h1
    have hexp : (2 / δ) * (δ / 2) = 1 := by field_simp
    rwa [hexp, Real.rpow_one] at h1
  have hlog_le : (δ / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))
    rw [Real.log_rpow hn_pos (δ / 2)] at h1
    linarith
  have hstep : C * Real.log (n : ℝ) ≤ (2 * C / δ) * (n : ℝ) ^ (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * C / δ)
    have hrew : (2 * C / δ) * ((δ / 2) * Real.log (n : ℝ)) = C * Real.log (n : ℝ) := by
      field_simp
    rwa [hrew] at hmul
  have hnr_pos : 0 < (n : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hn_pos (δ / 2)
  have hstrict : (2 * C / δ) * (n : ℝ) ^ (δ / 2) < (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
    exact mul_lt_mul_of_pos_right (by linarith : 2 * C / δ < (n : ℝ) ^ (δ / 2)) hnr_pos
  have hsq : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  linarith

/-- Elementary inequality `1 / log (m / (m - 1)) ≤ m` for every real `m > 1`. -/
theorem one_div_log_div_sub_one_le {m : ℝ} (hm : 1 < m) :
    1 / Real.log (m / (m - 1)) ≤ m := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hp_pos : 0 < (m - 1) / m := div_pos hm1_pos hm_pos
  have hlog_p : Real.log ((m - 1) / m) ≤ -(1 / m) := by
    have h1 := Real.log_le_sub_one_of_pos hp_pos
    have h2 : (m - 1) / m - 1 = -(1 / m) := by field_simp; ring
    linarith
  have hlog_inv : Real.log (m / (m - 1)) = -Real.log ((m - 1) / m) := by
    rw [← Real.log_inv, inv_div]
  have hlog_ge : 1 / m ≤ Real.log (m / (m - 1)) := by linarith
  have hlog_pos : 0 < Real.log (m / (m - 1)) := lt_of_lt_of_le (by positivity) hlog_ge
  rw [div_le_iff₀ hlog_pos]
  have := mul_le_mul_of_nonneg_left hlog_ge hm_pos.le
  have hrew : m * (1 / m) = 1 := by field_simp
  linarith

private lemma log_div_sub_one_pos {m : ℝ} (hm : 2 ≤ m) : 0 < Real.log (m / (m - 1)) := by
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

private lemma log_div_sub_one_le_log_two {m : ℝ} (hm : 2 ≤ m) :
    Real.log (m / (m - 1)) ≤ Real.log 2 := by
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma pow_floor_div_log_le {m c : ℝ} {n : ℕ} (hm : 2 ≤ m) (hc : 0 < c) (hn : 1 ≤ n) :
    ((m - 1) / m) ^ Nat.floor (c * Real.log (n : ℝ) / Real.log (m / (m - 1))) ≤
      2 * (n : ℝ) ^ (-c) := by
  set p : ℝ := (m - 1) / m
  set x : ℝ := c * Real.log (n : ℝ) / Real.log (m / (m - 1))
  set k : ℕ := Nat.floor x
  have hm_pos : 0 < m := by linarith
  have hp_ge : (1 / 2 : ℝ) ≤ p := by
    simp only [p]
    rw [div_le_div_iff₀ (by norm_num) hm_pos]
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp_ge
  have hp_le1 : p ≤ 1 := by
    simp only [p]
    rw [div_le_one hm_pos]
    linarith
  have hlog_pos : 0 < Real.log (m / (m - 1)) := log_div_sub_one_pos hm
  have hx_nonneg : 0 ≤ x :=
    div_nonneg (mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast hn))) hlog_pos.le
  have hk_ge : x - 1 ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hp_rpow : p ^ k ≤ p ^ (x - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 hk_ge
  have hlog_p : Real.log p = -Real.log (m / (m - 1)) := by
    have hinv : p⁻¹ = m / (m - 1) := by simp [p, inv_div]
    rw [← hinv, Real.log_inv, neg_neg]
  have hpx : p ^ x = (n : ℝ) ^ (-c) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hn_pos, hlog_p]
    congr 1
    simp only [x]
    field_simp
  have hsub : p ^ (x - 1) = p ^ x / p := by
    rw [Real.rpow_sub hp_pos, Real.rpow_one]
  calc p ^ k ≤ p ^ (x - 1) := hp_rpow
    _ = (n : ℝ) ^ (-c) / p := by rw [hsub, hpx]
    _ ≤ (n : ℝ) ^ (-c) / (1 / 2 : ℝ) := by
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) (by norm_num) hp_ge
    _ = 2 * (n : ℝ) ^ (-c) := by ring

end AnalyticHelpers

section BipartiteLogN

private lemma uniformOfFinset_univ_isProbabilityMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := ⟨by
  rw [Measure.uniformOfFinset_apply]
  have hcard_ne : (Fintype.card α : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.card_univ, ENNReal.div_self hcard_ne (ENNReal.natCast_ne_top _)]⟩

private lemma uniformOfFinset_univ_real_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : α → Prop) [DecidablePred p] :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).real {x : α | p x} =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ]
  congr 3
  ext x
  simp

private lemma card_filter_comp_injective {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    [DecidableEq α] [DecidableEq ι]
    {φ : α → ι} (hφ : Function.Injective φ) (Q : (α → β) → Prop) [DecidablePred Q]
    [DecidablePred fun ω : ι → β ↦ Q (ω ∘ φ)] :
    (Finset.univ.filter fun ω : ι → β ↦ Q (ω ∘ φ)).card * Fintype.card (α → β) =
      (Finset.univ.filter Q).card * Fintype.card (ι → β) := by
  classical
  let eRange : α ≃ Set.range φ := Equiv.ofInjective φ hφ
  have hcount : ∀ (P : (α → β) → Prop) [DecidablePred P]
      [DecidablePred fun ω : ι → β ↦ P (ω ∘ φ)],
      (Finset.univ.filter fun ω : ι → β ↦ P (ω ∘ φ)).card =
        (Finset.univ.filter P).card *
          Fintype.card ({i : ι // i ∉ Set.range φ} → β) := by
    intro P _ _
    let e : {ω : ι → β // P (ω ∘ φ)} ≃
        {f : α → β // P f} × ({i : ι // i ∉ Set.range φ} → β) :=
      { toFun := fun ω ↦ (⟨ω.1 ∘ φ, ω.2⟩, fun i ↦ ω.1 i.1)
        invFun := fun p ↦
          ⟨fun i ↦ if h : i ∈ Set.range φ then p.1.1 (eRange.symm ⟨i, h⟩) else p.2 ⟨i, h⟩, by
            have hcomp : (fun a ↦ if h : φ a ∈ Set.range φ then
                p.1.1 (eRange.symm ⟨φ a, h⟩) else p.2 ⟨φ a, h⟩) = p.1.1 := by
              funext a
              have ha : φ a ∈ Set.range φ := ⟨a, rfl⟩
              simp only [ha, ↓reduceDIte]
              exact congrArg p.1.1 (eRange.symm_apply_apply a)
            change P (fun a ↦ if h : φ a ∈ Set.range φ then
              p.1.1 (eRange.symm ⟨φ a, h⟩) else p.2 ⟨φ a, h⟩)
            rw [hcomp]
            exact p.1.2⟩
        left_inv := fun ω ↦ by
          ext i
          by_cases h : i ∈ Set.range φ
          · simp only [h, ↓reduceDIte, Function.comp_apply]
            have hval : φ (eRange.symm ⟨i, h⟩) = i :=
              congrArg Subtype.val (eRange.apply_symm_apply ⟨i, h⟩)
            rw [hval]
          · simp [h]
        right_inv := fun p ↦ by
          ext a
          · simp only [Function.comp_apply]
            have ha : φ a ∈ Set.range φ := ⟨a, rfl⟩
            simp only [ha, ↓reduceDIte]
            exact congrArg p.1.1 (eRange.symm_apply_apply a)
          · simp [a.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype]
  have hQ := hcount Q
  have hT := hcount (fun _ ↦ True)
  simp only [Finset.filter_true, Finset.card_univ] at hT
  rw [hQ, hT]
  ring

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma hasOneTransversal_finTwo_iff_permanent_ne_zero {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (Fin 2)) :
    HasOneTransversal M ↔ (M.map Fin.val).permanent ≠ 0 := by
  have hbin : ∀ i j, (M.map Fin.val) i j = 0 ∨ (M.map Fin.val) i j = 1 := fun i j ↦ by
    simp only [Matrix.map_apply]
    have hlt := (M i j).isLt
    omega
  rw [← hasOneTransversal_iff_permanent_ne_zero hbin, hasOneTransversal_iff, hasOneTransversal_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ by simp [Matrix.map_apply, hσ i]⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ ?_⟩⟩
  have h1 := hσ i
  simp only [Matrix.map_apply] at h1
  exact Fin.ext h1

private lemma card_no_zeroTransversal_eq_card_perm_zero (k : ℕ)
    [DecidablePred fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦ ¬ HasZeroTransversal M] :
    (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
      ¬ HasZeroTransversal M).card =
      (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
        (M.map Fin.val).permanent = 0).card := by
  let flip : Matrix (Fin k) (Fin k) (Fin 2) ≃ Matrix (Fin k) (Fin k) (Fin 2) :=
    { toFun := fun M ↦ M.map fun x : Fin 2 ↦ 1 - x
      invFun := fun M ↦ M.map fun x : Fin 2 ↦ 1 - x
      left_inv := fun M ↦ by
        ext i j
        simp only [Matrix.map_apply]
        rcases fin_two_eq_zero_or_one (M i j) with h | h <;> simp [h]
      right_inv := fun M ↦ by
        ext i j
        simp only [Matrix.map_apply]
        rcases fin_two_eq_zero_or_one (M i j) with h | h <;> simp [h] }
  have hiff : ∀ M : Matrix (Fin k) (Fin k) (Fin 2),
      ¬ HasZeroTransversal M ↔ ((flip M).map Fin.val).permanent = 0 := by
    intro M
    rw [← not_ne_iff, ← hasOneTransversal_finTwo_iff_permanent_ne_zero]
    refine not_congr ?_
    simp only [hasZeroTransversal_iff, hasOneTransversal_iff, flip, Equiv.coe_fn_mk,
      Matrix.map_apply]
    refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ by simp [hσ i]⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ ?_⟩⟩
    have hi := hσ i
    rcases fin_two_eq_zero_or_one (M i (σ i)) with h | h
    · exact h
    · simp [h] at hi
  refine Finset.card_bij (fun M _ ↦ flip M) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    exact (hiff M).mp hM
  · intro M₁ _ M₂ _ heq
    exact flip.injective heq
  · intro N hN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
    refine ⟨flip.symm N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flip.apply_symm_apply N⟩
    rw [hiff, flip.apply_symm_apply]
    exact hN

private lemma isListPackable_of_bipartite_prob_lt_one {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hcol : G.Colorable 2) {k : ℕ}
    (hprob :
      (Fintype.card V : ℝ) *
        (((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
          (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2))) < 1) :
    IsListPackable G k := by
  classical
  obtain ⟨col⟩ := hcol
  rw [isListPackable_iff]
  intro L hL
  let U : Finset ℕ := Finset.univ.biUnion L
  let Ω := U × Fin k → Fin 2
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := Measure.uniformOfFinset (Finset.univ : Finset Ω)
  have _ : IsProbabilityMeasure P := uniformOfFinset_univ_isProbabilityMeasure Ω
  let e : ∀ v : V, Fin k ≃ L v := fun v ↦
    (Equiv.cast (congrArg Fin (hL v))).symm.trans (L v).equivFin.symm
  let ℓ : V → Fin k → U := fun v r ↦
    ⟨(e v r).1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (e v r).2⟩⟩
  have hℓ_inj : ∀ v : V, Function.Injective (ℓ v) := fun v r₁ r₂ h ↦ by
    have hval : (e v r₁).1 = (e v r₂).1 := congrArg (Subtype.val : U → ℕ) h
    exact (e v).injective (Subtype.ext hval)
  let Mv : V → Ω → Matrix (Fin k) (Fin k) (Fin 2) := fun v ω ↦
    Matrix.of fun r j ↦ ω (ℓ v r, j)
  let B : V → Set Ω := fun v ↦
    if col v = 1 then {ω | ¬ HasOneTransversal (Mv v ω)}
    else {ω | ¬ HasZeroTransversal (Mv v ω)}
  have hcard_mat : (Fintype.card (Matrix (Fin k) (Fin k) (Fin 2)) : ℝ) = (2 : ℝ) ^ (k ^ 2) := by
    have hc : Fintype.card (Matrix (Fin k) (Fin k) (Fin 2)) = 2 ^ (k ^ 2) := by
      rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, sq]
    exact_mod_cast hc
  have hB_prob : ∀ v : V, P.real (B v) =
      ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
        (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) := by
    intro v
    let φ : Fin k × Fin k → U × Fin k := fun p ↦ (ℓ v p.1, p.2)
    have hφ_inj : Function.Injective φ := fun ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h ↦ by
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext (hℓ_inj v h.1) h.2
    let eMat : (Fin k × Fin k → Fin 2) ≃ Matrix (Fin k) (Fin k) (Fin 2) :=
      (Equiv.curry (Fin k) (Fin k) (Fin 2)).trans Matrix.of
    have hMv_eq : ∀ ω : Ω, Mv v ω = eMat (ω ∘ φ) := fun ω ↦ by
      ext r j; rfl
    have hprob_of : ∀ (R : Matrix (Fin k) (Fin k) (Fin 2) → Prop) [DecidablePred R],
        P.real {ω : Ω | R (Mv v ω)} =
          ((Finset.univ.filter R).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) := by
      intro R _
      have hset : {ω : Ω | R (Mv v ω)} = {ω : Ω | R (eMat (ω ∘ φ))} := by
        ext ω; simp [hMv_eq]
      rw [hset]
      change (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real
        {ω : Ω | R (eMat (ω ∘ φ))} = _
      rw [uniformOfFinset_univ_real_filter]
      have hcard_mul := card_filter_comp_injective hφ_inj (fun f ↦ R (eMat f))
      have hcard_Q : (Finset.univ.filter fun f : Fin k × Fin k → Fin 2 ↦ R (eMat f)).card =
          (Finset.univ.filter R).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquiv eMat fun _ ↦ Iff.rfl)
      have hcard_dom : (Fintype.card (Fin k × Fin k → Fin 2) : ℝ) = (2 : ℝ) ^ (k ^ 2) := by
        rw [← hcard_mat]
        exact_mod_cast Fintype.card_congr eMat
      have hne_Ω : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hne_pow : ((2 : ℝ) ^ (k ^ 2)) ≠ 0 := by positivity
      rw [div_eq_div_iff hne_Ω hne_pow, ← hcard_dom, ← hcard_Q]
      exact_mod_cast hcard_mul
    by_cases hcv : col v = 1
    · simp only [B, hcv, ↓reduceIte]
      rw [hprob_of (fun M ↦ ¬ HasOneTransversal M)]
      congr 3
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        hasOneTransversal_finTwo_iff_permanent_ne_zero, not_not]
    · simp only [B, hcv, ↓reduceIte]
      rw [hprob_of (fun M ↦ ¬ HasZeroTransversal M), card_no_zeroTransversal_eq_card_perm_zero]
  have hunion_lt : P.real (⋃ v : V, B v) < 1 := by
    have hle : P.real (⋃ v : V, B v) ≤ ∑ v : V, P.real (B v) := by
      simpa using measureReal_biUnion_finset_le (μ := P) Finset.univ B
    have hsum : ∑ v : V, P.real (B v) =
        (Fintype.card V : ℝ) *
          (((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
            (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2))) := by
      simp [hB_prob, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hex_good : ∃ ω : Ω, ∀ v : V, ω ∉ B v := by
    by_contra hno
    push Not at hno
    have huniv : (⋃ v : V, B v) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact hno ω
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one] at hunion_lt
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have htrans : ∀ v : V, ∃ σ : Equiv.Perm (Fin k), ∀ r : Fin k, ω (ℓ v r, σ r) = col v := by
    intro v
    have hv := hω v
    by_cases hcv : col v = 1
    · simp only [B, hcv, ↓reduceIte, Set.mem_ofPred_eq, not_not] at hv
      obtain ⟨σ, hσ⟩ := hasOneTransversal_iff.mp hv
      exact ⟨σ, fun r ↦ by simpa [Mv, hcv] using hσ r⟩
    · have hcv0 : col v = 0 := by
        rcases fin_two_eq_zero_or_one (col v) with h | h
        · exact h
        · exact (hcv h).elim
      simp only [B, hcv, ↓reduceIte, Set.mem_ofPred_eq, not_not] at hv
      obtain ⟨σ, hσ⟩ := hasZeroTransversal_iff.mp hv
      exact ⟨σ, fun r ↦ by simpa [Mv, hcv0] using hσ r⟩
  choose σ hσ using htrans
  refine hasProperListPacking_iff.mpr ⟨fun j v ↦ (e v ((σ v).symm j)).1,
    isProperListPacking_iff.mpr ⟨fun j ↦ ⟨fun v ↦ (e v _).2, fun u v huv heq ↦ ?_⟩,
      fun v j₁ j₂ hj ↦ ?_⟩⟩
  · have hℓ_eq : ℓ u ((σ u).symm j) = ℓ v ((σ v).symm j) := Subtype.ext heq
    have hu : ω (ℓ u ((σ u).symm j), j) = col u := by
      simpa using hσ u ((σ u).symm j)
    have hv : ω (ℓ v ((σ v).symm j), j) = col v := by
      simpa using hσ v ((σ v).symm j)
    rw [hℓ_eq, hv] at hu
    exact col.valid huv hu.symm
  · exact (σ v).symm.injective ((e v).injective (Subtype.ext hj))

/-- **Theorem `th:bipartiteLogN`**: every bipartite (`2`-colorable) graph `G` on `n` vertices
satisfies `χ_ℓ⋆(G) ≤ (1 + o(1)) * log₂ n` as `n → ∞`. -/
theorem th_bipartiteLogN :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Colorable 2 → N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤ (1 + ε) * Real.logb 2 (Fintype.card V : ℝ) := by
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hES := thm_EverettSteijn_upper 1 zero_lt_one
  rw [Filter.eventually_atTop] at hES
  obtain ⟨K₁, hK₁⟩ := hES
  obtain ⟨N₁, hN₁2, hN₁⟩ := exists_nat_lt_log (max (K₁ : ℝ) (1 / δ) * Real.log 2)
  obtain ⟨N₂, hN₂2, hN₂⟩ :=
    exists_nat_mul_log_lt_rpow (C := 3 * (1 + ε) / Real.log 2) (δ := δ) (by positivity) hδ
  refine ⟨max N₁ N₂, fun {V} _ G hcol hcard ↦ ?_⟩
  set n := Fintype.card V
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hcard
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hcard
  have hn2 : 2 ≤ n := le_trans hN₁2 hn₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge := hN₁ n hn₁
  have hlogb_gt : max (K₁ : ℝ) (1 / δ) < Real.logb 2 (n : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    exact hlog_ge
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < 1 / δ) ((le_max_right _ _).trans hlogb_gt.le)
  set k : ℕ := Nat.ceil ((1 + δ) * Real.logb 2 (n : ℝ))
  have hk_ge_real : (1 + δ) * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le_real : (k : ℝ) ≤ (1 + ε) * Real.logb 2 (n : ℝ) := by
    have hceil_lt : (k : ℝ) < (1 + δ) * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : 1 ≤ δ * Real.logb 2 (n : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hlogb_gt
      have hmul := (div_lt_iff₀ hδ).mp this
      linarith
    have hε_eq : (1 + ε) * Real.logb 2 (n : ℝ) =
        (1 + δ) * Real.logb 2 (n : ℝ) + δ * Real.logb 2 (n : ℝ) := by
      simp only [δ]
      ring
    linarith
  have hk_pos : 0 < k := by
    have h1 : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_real
    exact Nat.cast_pos.mp h1
  have hk_K₁ : K₁ ≤ k := by
    have h1 : (K₁ : ℝ) ≤ (k : ℝ) := by
      have hK_lt : (K₁ : ℝ) < Real.logb 2 (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogb_gt
      nlinarith
    exact_mod_cast h1
  have hES_k : ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
      (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)) ≤
      3 * (k : ℝ) * (1 / 2 : ℝ) ^ k := by
    have h := hK₁ k hk_K₁
    linarith
  have hhalf_le : (1 / 2 : ℝ) ^ k ≤ ((n : ℝ) ^ (1 + δ))⁻¹ := by
    have hpow_le : (n : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ k := by
      have h2eq : (n : ℝ) ^ (1 + δ) = (2 : ℝ) ^ ((1 + δ) * Real.logb 2 (n : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      rw [h2eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge_real
    rw [one_div, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hpow_le
  have hprob_lt :
      (n : ℝ) * (((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
        (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2))) < 1 := by
    have hlt2 := hN₂ n hn₂
    have hdiv_lt : 3 * (1 + ε) * Real.logb 2 (n : ℝ) < (n : ℝ) ^ δ := by
      rw [Real.logb]
      have : 3 * (1 + ε) * (Real.log (n : ℝ) / Real.log 2) =
          (3 * (1 + ε) / Real.log 2) * Real.log (n : ℝ) := by ring
      rwa [this]
    have hpow_split : (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hprod_lt : (n : ℝ) * (3 * (k : ℝ) * (1 / 2 : ℝ) ^ k) < 1 := by
      calc (n : ℝ) * (3 * (k : ℝ) * (1 / 2 : ℝ) ^ k)
          ≤ (n : ℝ) * (3 * ((1 + ε) * Real.logb 2 (n : ℝ)) * ((n : ℝ) ^ (1 + δ))⁻¹) := by
              gcongr
        _ = (3 * (1 + ε) * Real.logb 2 (n : ℝ)) / (n : ℝ) ^ δ := by
              rw [hpow_split, mul_inv]
              field_simp
        _ < 1 := by
              rw [div_lt_one (Real.rpow_pos_of_pos hn_pos δ)]
              exact hdiv_lt
    calc (n : ℝ) * (((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (Fin 2) ↦
            (M.map Fin.val).permanent = 0).card : ℝ) / ((2 : ℝ) ^ (k ^ 2)))
        ≤ (n : ℝ) * (3 * (k : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hES_k (by positivity)
      _ < 1 := hprod_lt
  have hpack : IsListPackable G k := isListPackable_of_bipartite_prob_lt_one hcol hprob_lt
  exact (Nat.cast_le.mpr (listPackingNumber_le_of_isListPackable hk_pos hpack)).trans hk_le_real

end BipartiteLogN

section ExactFractionalColoring

private lemma vertexWeight_eq_sum_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets.filter (v ∈ ·), γ S := by
  rw [SimpleGraph.vertexWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [SimpleGraph.mem_indepSets_iff]

private lemma trim_vertex_fractionalColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) (γ : Finset V → ℝ)
    (hsupp : G.IsSupportedOnIndepSets γ) (hγ : G.IsFractionalColoring γ) (v : V) :
    ∃ γ' : Finset V → ℝ, G.IsSupportedOnIndepSets γ' ∧ G.IsFractionalColoring γ' ∧
      G.totalWeight γ' = G.totalWeight γ ∧ G.vertexWeight γ' v = 1 ∧
      ∀ u : V, u ≠ v → G.vertexWeight γ' u = G.vertexWeight γ u := by
  let : DecidableEq V := Classical.decEq V
  set w : ℝ := G.vertexWeight γ v
  have hw1 : 1 ≤ w := hγ.one_le_vertexWeight v
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  let γ' : Finset V → ℝ := fun S ↦
    if S ∈ G.indepSets then
      if v ∈ S then γ S / w else γ S + ((w - 1) / w) * γ (insert v S)
    else 0
  have hγ_nonneg_all : ∀ S : Finset V, 0 ≤ γ S := fun S ↦ by
    by_cases hS : S ∈ G.indepSets
    · exact hγ.nonneg hS
    · rw [hsupp S (fun hi ↦ hS (SimpleGraph.mem_indepSets_iff.mpr hi))]
  have hsupp' : G.IsSupportedOnIndepSets γ' := by
    intro S hS
    have hnot : S ∉ G.indepSets := fun h ↦ hS (SimpleGraph.mem_indepSets_iff.mp h)
    simp [γ', hnot]
  have hnonneg' : ∀ S ∈ G.indepSets, 0 ≤ γ' S := by
    intro S hS
    simp only [γ', hS, ↓reduceIte]
    split_ifs
    · exact div_nonneg (hγ.nonneg hS) hw_pos.le
    · exact add_nonneg (hγ.nonneg hS)
        (mul_nonneg (div_nonneg (by linarith) hw_pos.le) (hγ_nonneg_all _))
  have hbij_sum : ∀ (P : Finset V → Prop) [DecidablePred P],
      (∀ S : Finset V, P (insert v S) ↔ P S) →
      ∑ S ∈ (G.indepSets.filter P).filter (v ∉ ·), γ (insert v S) =
        ∑ T ∈ (G.indepSets.filter P).filter (v ∈ ·), γ T := by
    intro P _ hP
    let A := ((G.indepSets.filter P).filter (v ∉ ·)).filter fun S ↦ insert v S ∈ G.indepSets
    have hA : ∑ S ∈ (G.indepSets.filter P).filter (v ∉ ·), γ (insert v S) =
        ∑ S ∈ A, γ (insert v S) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot ↦ ?_
      have hnotI : insert v S ∉ G.indepSets := fun hi ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hi⟩)
      exact hsupp (insert v S) (fun hi ↦ hnotI (SimpleGraph.mem_indepSets_iff.mpr hi))
    rw [hA]
    refine Finset.sum_bij (fun S _ ↦ insert v S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      simp only [A, Finset.mem_filter] at hS
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hS.2, (hP S).mpr hS.1.1.2⟩, Finset.mem_insert_self v S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [A, Finset.mem_filter] at hS₁ hS₂
      have h1 : (insert v S₁).erase v = S₁ := Finset.erase_insert hS₁.1.2
      have h2 : (insert v S₂).erase v = S₂ := Finset.erase_insert hS₂.1.2
      rw [← h1, ← h2, heq]
    · intro T hT
      simp only [Finset.mem_filter] at hT
      have hT_sub : T.erase v ∈ G.indepSets :=
        SimpleGraph.mem_indepSets_of_subset (Finset.erase_subset v T) hT.1.1
      have hins : insert v (T.erase v) = T := Finset.insert_erase hT.2
      refine ⟨T.erase v, ?_, hins⟩
      simp only [A, Finset.mem_filter, Finset.notMem_erase, not_false_eq_true, hins]
      exact ⟨⟨⟨hT_sub, (hP (T.erase v)).mp (hins.symm ▸ hT.1.2)⟩, trivial⟩, hT.1.1⟩
  have hvw_v : G.vertexWeight γ' v = 1 := by
    rw [vertexWeight_eq_sum_filter]
    have hcongr : ∑ S ∈ G.indepSets.filter (v ∈ ·), γ' S =
        ∑ S ∈ G.indepSets.filter (v ∈ ·), γ S / w := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp only [Finset.mem_filter] at hS
      simp [γ', hS.1, hS.2]
    rw [hcongr, ← Finset.sum_div, ← vertexWeight_eq_sum_filter]
    exact div_self hw_pos.ne'
  have hvw_u : ∀ u : V, u ≠ v → G.vertexWeight γ' u = G.vertexWeight γ u := by
    intro u huv
    rw [vertexWeight_eq_sum_filter, vertexWeight_eq_sum_filter]
    have hsplit : ∀ f : Finset V → ℝ,
        ∑ S ∈ G.indepSets.filter (u ∈ ·), f S =
          ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∈ ·), f S +
            ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∉ ·), f S := fun f ↦
      (Finset.sum_filter_add_sum_filter_not (G.indepSets.filter (u ∈ ·)) (v ∈ ·) f).symm
    rw [hsplit γ', hsplit γ]
    set A : ℝ := ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∈ ·), γ S
    set B : ℝ := ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∉ ·), γ S
    have h1 : ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∈ ·), γ' S = A / w := by
      dsimp only [A]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp only [Finset.mem_filter] at hS
      simp [γ', hS.1.1, hS.2]
    have h2 : ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∉ ·), γ' S =
        B + ((w - 1) / w) * A := by
      have hcongr : ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∉ ·), γ' S =
          ∑ S ∈ (G.indepSets.filter (u ∈ ·)).filter (v ∉ ·),
            (γ S + ((w - 1) / w) * γ (insert v S)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [Finset.mem_filter] at hS
        simp [γ', hS.1.1, hS.2]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbij := hbij_sum (fun S ↦ u ∈ S) fun S ↦ by simp [Finset.mem_insert, huv]
      rw [hbij]
    rw [h1, h2]
    field_simp
    ring
  have htot : G.totalWeight γ' = G.totalWeight γ := by
    rw [SimpleGraph.totalWeight_def, SimpleGraph.totalWeight_def]
    have hsplit : ∀ f : Finset V → ℝ,
        ∑ S ∈ G.indepSets, f S =
          ∑ S ∈ G.indepSets.filter (v ∈ ·), f S +
            ∑ S ∈ G.indepSets.filter (v ∉ ·), f S := fun f ↦
      (Finset.sum_filter_add_sum_filter_not G.indepSets (v ∈ ·) f).symm
    rw [hsplit γ', hsplit γ]
    have h1 : ∑ S ∈ G.indepSets.filter (v ∈ ·), γ' S = 1 := by
      rw [← vertexWeight_eq_sum_filter, hvw_v]
    have h2 : ∑ S ∈ G.indepSets.filter (v ∉ ·), γ' S =
        ∑ S ∈ G.indepSets.filter (v ∉ ·), γ S + ((w - 1) / w) * w := by
      have hcongr : ∑ S ∈ G.indepSets.filter (v ∉ ·), γ' S =
          ∑ S ∈ G.indepSets.filter (v ∉ ·),
            (γ S + ((w - 1) / w) * γ (insert v S)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [Finset.mem_filter] at hS
        simp [γ', hS.1, hS.2]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbij := hbij_sum (fun _ ↦ True) fun _ ↦ Iff.rfl
      simp only [Finset.filter_true] at hbij
      rw [hbij, ← vertexWeight_eq_sum_filter]
    have hw_eq : ∑ S ∈ G.indepSets.filter (v ∈ ·), γ S = w :=
      (vertexWeight_eq_sum_filter G γ v).symm
    rw [h1, h2, hw_eq]
    field_simp
    ring
  refine ⟨γ', hsupp', ⟨hnonneg', fun u ↦ ?_⟩, htot, hvw_v, hvw_u⟩
  by_cases huv : u = v
  · subst huv; rw [hvw_v]
  · rw [hvw_u u huv]; exact hγ.one_le_vertexWeight u

private lemma exists_exact_fractionalColoring {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ γ : Finset V → ℝ, G.IsFractionalColoring γ ∧
      G.totalWeight γ = G.fractionalChromaticNumber ∧
      ∀ v : V, G.vertexWeight γ v = 1 := by
  classical
  have haux : ∀ s : Finset V, ∃ γ : Finset V → ℝ, G.IsSupportedOnIndepSets γ ∧
      G.IsFractionalColoring γ ∧ G.totalWeight γ = G.fractionalChromaticNumber ∧
      ∀ v ∈ s, G.vertexWeight γ v = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨γ₀, hγ₀, htot₀⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
      let γ : Finset V → ℝ := fun S ↦ if S ∈ G.indepSets then γ₀ S else 0
      have hagree : ∀ S ∈ G.indepSets, γ S = γ₀ S := fun S hS ↦ by simp only [γ, hS, ↓reduceIte]
      refine ⟨γ, fun S hS ↦ by simp [γ, SimpleGraph.mem_indepSets_iff, hS],
        ⟨fun S hS ↦ (hagree S hS).symm ▸ hγ₀.nonneg hS,
          fun v ↦ (SimpleGraph.vertexWeight_congr hagree v).symm ▸ hγ₀.one_le_vertexWeight v⟩,
        (SimpleGraph.totalWeight_congr hagree).trans htot₀,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a s ha ih =>
      obtain ⟨γ, hsupp, hγ, htot, hvw⟩ := ih
      obtain ⟨γ', hsupp', hγ', htot', hvw_a, hvw_ne⟩ :=
        trim_vertex_fractionalColoring G γ hsupp hγ a
      refine ⟨γ', hsupp', hγ', htot'.trans htot, fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hvw_a
      · rw [hvw_ne v (fun h ↦ ha (h ▸ hvs))]
        exact hvw v hvs
  obtain ⟨γ, _, hγ, htot, hvw⟩ := haux Finset.univ
  exact ⟨γ, hγ, htot, fun v ↦ hvw v (Finset.mem_univ v)⟩

private lemma two_le_fractionalChromaticNumber_of_exists_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hedge : ∃ u v : V, G.Adj u v) :
    2 ≤ G.fractionalChromaticNumber := by
  classical
  obtain ⟨u, v, huv⟩ := hedge
  obtain ⟨γ, hγ, htot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  have hdisj : Disjoint (G.indepSets.filter (u ∈ ·)) (G.indepSets.filter (v ∈ ·)) := by
    rw [Finset.disjoint_left]
    intro S hSu hSv
    simp only [Finset.mem_filter] at hSu hSv
    have hind := SimpleGraph.mem_indepSets_iff.mp hSu.1
    exact hind hSu.2 hSv.2 huv.ne huv
  have hsub : G.indepSets.filter (u ∈ ·) ∪ G.indepSets.filter (v ∈ ·) ⊆ G.indepSets :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le :
      ∑ S ∈ G.indepSets.filter (u ∈ ·), γ S + ∑ S ∈ G.indepSets.filter (v ∈ ·), γ S ≤
        ∑ S ∈ G.indepSets, γ S := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ hγ.nonneg hS
  rw [← vertexWeight_eq_sum_filter, ← vertexWeight_eq_sum_filter,
    ← SimpleGraph.totalWeight_def, htot] at hsum_le
  linarith [hγ.one_le_vertexWeight u, hγ.one_le_vertexWeight v]

end ExactFractionalColoring

section FiniteProductMeasure

private noncomputable def finProdMeasure {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace (ι → α)] (μ : α → ℝ) : Measure (ι → α) :=
  ∑ ω : ι → α, ENNReal.ofReal (∏ i : ι, μ (ω i)) • Measure.dirac ω

private lemma finProdMeasure_apply {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace (ι → α)] [MeasurableSingletonClass (ι → α)]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (E : Set (ι → α)) [DecidablePred (· ∈ E)] :
    (finProdMeasure μ) E =
      ENNReal.ofReal (∑ ω ∈ Finset.univ.filter (· ∈ E), ∏ i : ι, μ (ω i)) := by
  have hsum_apply : ∀ (s : Finset (ι → α)) (f : (ι → α) → Measure (ι → α)),
      (∑ ω ∈ s, f ω) E = ∑ ω ∈ s, f ω E := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
  rw [finProdMeasure, hsum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  have hterm : ∀ ω : ι → α,
      ENNReal.ofReal (∏ i : ι, μ (ω i)) * E.indicator 1 ω =
        ENNReal.ofReal (if ω ∈ E then ∏ i : ι, μ (ω i) else 0) := fun ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun i _ ↦ hμ0 _
    · exact le_rfl)]
  congr 1
  rw [Finset.sum_filter]

private lemma finProdMeasure_real {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace (ι → α)] [MeasurableSingletonClass (ι → α)]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (E : Set (ι → α)) [DecidablePred (· ∈ E)] :
    (finProdMeasure μ).real E = ∑ ω ∈ Finset.univ.filter (· ∈ E), ∏ i : ι, μ (ω i) := by
  rw [Measure.real, finProdMeasure_apply hμ0 E, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hμ0 _

private lemma isProbabilityMeasure_finProdMeasure {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [MeasurableSpace (ι → α)] [MeasurableSingletonClass (ι → α)]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a : α, μ a = 1) :
    IsProbabilityMeasure (finProdMeasure (ι := ι) μ) := ⟨by
  classical
  rw [finProdMeasure_apply hμ0 Set.univ]
  have hsum : (∑ ω ∈ Finset.univ.filter (· ∈ (Set.univ : Set (ι → α))), ∏ i : ι, μ (ω i)) = 1 := by
    simp only [Set.mem_univ, Finset.filter_true]
    rw [← Fintype.prod_sum]
    simp [hμ1]
  rw [hsum, ENNReal.ofReal_one]⟩

private lemma finProdMeasure_real_forall {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [MeasurableSpace (ι → α)] [MeasurableSingletonClass (ι → α)]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a : α, μ a = 1)
    (S : Finset ι) (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] :
    (finProdMeasure μ).real {ω : ι → α | ∀ i ∈ S, Q i (ω i)} =
      ∏ i ∈ S, ∑ a ∈ Finset.univ.filter (Q i), μ a := by
  classical
  rw [finProdMeasure_real hμ0, Finset.sum_filter]
  let g : ι → α → ℝ := fun i a ↦ if i ∈ S then (if Q i a then μ a else 0) else μ a
  have hprod_eq : ∀ ω : ι → α,
      (if ω ∈ {ω : ι → α | ∀ i ∈ S, Q i (ω i)} then ∏ i : ι, μ (ω i) else 0) =
        ∏ i : ι, g i (ω i) := by
    intro ω
    simp only [Set.mem_ofPred_eq]
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · push Not at h
      obtain ⟨i₀, hi₀S, hi₀Q⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀S, hi₀Q])
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum]
  have hinner : ∀ i : ι, ∑ a : α, g i a =
      if i ∈ S then ∑ a ∈ Finset.univ.filter (Q i), μ a else 1 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp [g, hi, Finset.sum_filter]
    · simp [g, hi, hμ1]
  simp_rw [hinner]
  simp

end FiniteProductMeasure

section FractionalBounds

private lemma isListPackable_of_fractional_threshold {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hedge : ∃ u v : V, G.Adj u v) {k : ℕ}
    (hk : 256 ≤ k)
    (hpk : (k : ℝ) ^ 5 * ((G.fractionalChromaticNumber - 1) / G.fractionalChromaticNumber) ^ k ≤
      1 / 16)
    (hprob : (Fintype.card V : ℝ) *
      (3 * (k : ℝ) * ((G.fractionalChromaticNumber - 1) / G.fractionalChromaticNumber) ^ k) < 1) :
    IsListPackable G k := by
  classical
  set m : ℝ := G.fractionalChromaticNumber
  set p : ℝ := (m - 1) / m
  have hm2 : 2 ≤ m := two_le_fractionalChromaticNumber_of_exists_adj hedge
  have hm_pos : 0 < m := by linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hm_pos.le
  have hp1 : p < 1 := by
    simp only [p]
    rw [div_lt_one hm_pos]
    linarith
  obtain ⟨γ, hγ, htot, hvw⟩ := exists_exact_fractionalColoring G
  let α := G.indepSets
  let μ : α → ℝ := fun I ↦ γ I.1 / m
  have hμ0 : ∀ I : α, 0 ≤ μ I := fun I ↦ div_nonneg (hγ.nonneg I.2) hm_pos.le
  have hμ1 : ∑ I : α, μ I = 1 := by
    simp only [μ, ← Finset.sum_div]
    rw [Finset.sum_coe_sort G.indepSets γ, ← SimpleGraph.totalWeight_def, htot, div_self hm_pos.ne']
  have hμ_notmem : ∀ v : V, ∑ I ∈ Finset.univ.filter (fun I : α ↦ v ∉ I.1), μ I = p := by
    intro v
    have hmem : ∑ I ∈ Finset.univ.filter (fun I : α ↦ v ∈ I.1), μ I = 1 / m := by
      have hsum_in :
          ∑ I ∈ Finset.univ.filter (fun I : α ↦ v ∈ I.1), γ I.1 = G.vertexWeight γ v := by
        rw [vertexWeight_eq_sum_filter]
        refine Finset.sum_bij (fun I _ ↦ I.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro I hI
          exact Finset.mem_filter.mpr ⟨I.2, (Finset.mem_filter.mp hI).2⟩
        · intro I₁ _ I₂ _ heq
          exact Subtype.ext heq
        · intro S hS
          obtain ⟨hSI, hvS⟩ := Finset.mem_filter.mp hS
          exact ⟨⟨S, hSI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, rfl⟩
      simp only [μ, ← Finset.sum_div, hsum_in, hvw v]
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun I : α ↦ v ∈ I.1) μ
    rw [hmem, hμ1] at hadd
    simp only [p]
    have hrew : 1 - 1 / m = (m - 1) / m := by field_simp
    linarith
  rw [isListPackable_iff]
  intro L hL
  let U : Finset ℕ := Finset.univ.biUnion L
  let Ω := U × Fin k → α
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := finProdMeasure μ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_finProdMeasure hμ0 hμ1
  let e : ∀ v : V, Fin k ≃ L v := fun v ↦
    (Equiv.cast (congrArg Fin (hL v))).symm.trans (L v).equivFin.symm
  let ℓ : V → Fin k → U := fun v r ↦
    ⟨(e v r).1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (e v r).2⟩⟩
  have hℓ_inj : ∀ v : V, Function.Injective (ℓ v) := fun v r₁ r₂ h ↦ by
    have hval : (e v r₁).1 = (e v r₂).1 := congrArg (Subtype.val : U → ℕ) h
    exact (e v).injective (Subtype.ext hval)
  let Av : V → Ω → Matrix (Fin k) (Fin k) ℕ := fun v ω ↦
    Matrix.of fun r j ↦ if v ∈ (ω (ℓ v r, j)).1 then 1 else 0
  have hbin : ∀ v ω r j, Av v ω r j = 0 ∨ Av v ω r j = 1 := fun v ω r j ↦ by
    simp only [Av, Matrix.of_apply]
    split_ifs <;> simp
  have hB_le : ∀ v : V, P.real {ω : Ω | (Av v ω).permanent = 0} ≤ 3 * (k : ℝ) * p ^ k := by
    intro v
    refine perm_zero_prob_upper_of_le_one_div_sixteen (P := P) (hbin v) hp0 hp1 hk hpk ?_
    intro S T _
    let Q : Finset (U × Fin k) := (S.image (ℓ v)) ×ˢ T
    have hset : {ω : Ω | ∀ r ∈ S, ∀ j ∈ T, Av v ω r j = 0} =
        {ω : Ω | ∀ q ∈ Q, v ∉ (ω q).1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Av, Matrix.of_apply, Q, Finset.mem_product, Finset.mem_image,
        Prod.forall]
      constructor
      · rintro h u j ⟨⟨r, hrS, rfl⟩, hjT⟩ hv
        have h0 := h r hrS j hjT
        simp [hv] at h0
      · intro h r hrS j hjT
        have hnot := h (ℓ v r) j ⟨⟨r, hrS, rfl⟩, hjT⟩
        simp [hnot]
    rw [hset]
    change (finProdMeasure μ).real {ω : Ω | ∀ q ∈ Q, v ∉ (ω q).1} ≤ _
    rw [finProdMeasure_real_forall hμ0 hμ1 Q (fun _ I ↦ v ∉ I.1)]
    have hcardQ : Q.card = S.card * T.card := by
      simp [Q, Finset.card_product, Finset.card_image_of_injective S (hℓ_inj v)]
    rw [Finset.prod_const, hcardQ, hμ_notmem v]
  have hunion_lt : P.real (⋃ v : V, {ω : Ω | (Av v ω).permanent = 0}) < 1 := by
    have hle : P.real (⋃ v : V, {ω : Ω | (Av v ω).permanent = 0}) ≤
        ∑ v : V, P.real {ω : Ω | (Av v ω).permanent = 0} := by
      simpa using measureReal_biUnion_finset_le (μ := P) Finset.univ
        (fun v ↦ {ω : Ω | (Av v ω).permanent = 0})
    have hsum_le : ∑ v : V, P.real {ω : Ω | (Av v ω).permanent = 0} ≤
        (Fintype.card V : ℝ) * (3 * (k : ℝ) * p ^ k) := by
      calc ∑ v : V, P.real {ω : Ω | (Av v ω).permanent = 0}
          ≤ ∑ _v : V, (3 * (k : ℝ) * p ^ k) := Finset.sum_le_sum fun v _ ↦ hB_le v
        _ = (Fintype.card V : ℝ) * (3 * (k : ℝ) * p ^ k) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hex_good : ∃ ω : Ω, ∀ v : V, (Av v ω).permanent ≠ 0 := by
    by_contra hno
    push Not at hno
    have huniv : (⋃ v : V, {ω : Ω | (Av v ω).permanent = 0}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hno ω
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one] at hunion_lt
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have htrans : ∀ v : V, ∃ σ : Equiv.Perm (Fin k), ∀ r : Fin k, v ∈ (ω (ℓ v r, σ r)).1 := by
    intro v
    have h1 := (hasOneTransversal_iff_permanent_ne_zero (hbin v ω)).mpr (hω v)
    obtain ⟨σ, hσ⟩ := hasOneTransversal_iff.mp h1
    refine ⟨σ, fun r ↦ ?_⟩
    have hr := hσ r
    simp only [Av, Matrix.of_apply] at hr
    by_cases hv : v ∈ (ω (ℓ v r, σ r)).1
    · exact hv
    · simp [hv] at hr
  choose σ hσ using htrans
  refine hasProperListPacking_iff.mpr ⟨fun j v ↦ (e v ((σ v).symm j)).1,
    isProperListPacking_iff.mpr ⟨fun j ↦ ⟨fun v ↦ (e v _).2, fun u v huv heq ↦ ?_⟩,
      fun v j₁ j₂ hj ↦ ?_⟩⟩
  · have hℓ_eq : ℓ u ((σ u).symm j) = ℓ v ((σ v).symm j) := Subtype.ext heq
    have hu : u ∈ (ω (ℓ u ((σ u).symm j), j)).1 := by simpa using hσ u ((σ u).symm j)
    have hv : v ∈ (ω (ℓ v ((σ v).symm j), j)).1 := by simpa using hσ v ((σ v).symm j)
    rw [← hℓ_eq] at hv
    have hindep : G.IsIndepSet ((ω (ℓ u ((σ u).symm j), j)).1 : Set V) :=
      SimpleGraph.mem_indepSets_iff.mp (ω (ℓ u ((σ u).symm j), j)).2
    exact hindep hu hv huv.ne huv
  · exact (σ v).symm.injective ((e v).injective (Subtype.ext hj))

/-- **Theorem `thm:fractional` / `thm:fractional_restated` (Part 1)**:
for every `ε > 0`, there exists `N₀` such that every graph `G` on `n ≥ N₀` vertices with at least
one edge satisfies `χ_ℓ⋆(G) ≤ (5 + ε) * log n / log (χ_f(G) / (χ_f(G) - 1))`. -/
theorem thm_fractional :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → N₀ ≤ Fintype.card V →
      let m : ℝ := G.fractionalChromaticNumber
      (listPackingNumber G : ℝ) ≤
        (5 + ε) * Real.log (Fintype.card V : ℝ) / Real.log (m / (m - 1)) := by
  intro ε hε
  obtain ⟨N₁, hN₁2, hN₁⟩ := exists_nat_lt_log (257 / (5 + ε))
  set N₂ : ℕ := max 2 (Nat.ceil ((32 : ℝ) ^ (1 / ε)) + 1)
  refine ⟨max N₁ N₂, fun {V} _ G hedge hcard ↦ ?_⟩
  dsimp only
  set n := Fintype.card V
  set m : ℝ := G.fractionalChromaticNumber
  set p : ℝ := (m - 1) / m
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hcard
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hcard
  have hn2 : 2 ≤ n := le_trans hN₁2 hn₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm2 : 2 ≤ m := two_le_fractionalChromaticNumber_of_exists_adj hedge
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hlogm_pos : 0 < Real.log (m / (m - 1)) := log_div_sub_one_pos hm2
  have hlogm_lt1 : Real.log (m / (m - 1)) < 1 :=
    (log_div_sub_one_le_log_two hm2).trans_lt log_two_lt_one
  set x : ℝ := (5 + ε) * Real.log (n : ℝ) / Real.log (m / (m - 1))
  set k : ℕ := Nat.floor x
  have hx_nonneg : 0 ≤ x :=
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      hlogm_pos.le
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
  by_cases hkn : n ≤ k
  · have : Nonempty V := let ⟨u, _, _⟩ := hedge; ⟨u⟩
    have hle_n : (listPackingNumber G : ℝ) ≤ (n : ℝ) := by exact_mod_cast thm_n_le G
    have hle_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    exact hle_n.trans (hle_k.trans hk_le_x)
  · push Not at hkn
    have hk_lt_n : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    have hk_ge256 : 256 ≤ k := by
      have hlog_gt := hN₁ n hn₁
      have h257 : 257 < (5 + ε) * Real.log (n : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < 5 + ε)).mp hlog_gt
        linarith
      have hx_gt : 257 < x := by
        calc (257 : ℝ) < (5 + ε) * Real.log (n : ℝ) := h257
          _ ≤ (5 + ε) * Real.log (n : ℝ) / Real.log (m / (m - 1)) :=
              le_div_self (by linarith) hlogm_pos hlogm_lt1.le
      have hlt_floor := Nat.lt_floor_add_one x
      have h256_real : (256 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h256_real
    have hpk_pow : p ^ k ≤ 2 * (n : ℝ) ^ (-(5 + ε)) :=
      pow_floor_div_log_le hm2 (by positivity) (by omega)
    have hn_eps_ge : (32 : ℝ) ≤ (n : ℝ) ^ ε := by
      have h32_le : (32 : ℝ) ^ (1 / ε) ≤ (n : ℝ) := by
        have h1 : (32 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((32 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil ((32 : ℝ) ^ (1 / ε)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_right _ _) hn₂)
        push_cast at h2
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) h32_le hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)] at hpow
      have hexp : (1 / ε) * ε = 1 := by field_simp
      rwa [hexp, Real.rpow_one] at hpow
    have hpk_le : (k : ℝ) ^ 5 * p ^ k ≤ 1 / 16 := by
      have hpow5 : (n : ℝ) ^ 5 * (n : ℝ) ^ (-(5 + ε)) = ((n : ℝ) ^ ε)⁻¹ := by
        rw [← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1
        push_cast
        ring
      calc (k : ℝ) ^ 5 * p ^ k
          ≤ (n : ℝ) ^ 5 * (2 * (n : ℝ) ^ (-(5 + ε))) := by gcongr
        _ = 2 * ((n : ℝ) ^ 5 * (n : ℝ) ^ (-(5 + ε))) := by ring
        _ = 2 * ((n : ℝ) ^ ε)⁻¹ := by rw [hpow5]
        _ ≤ 2 * (32 : ℝ)⁻¹ := by
            gcongr
        _ = 1 / 16 := by norm_num
    have hprob_lt : (n : ℝ) * (3 * (k : ℝ) * p ^ k) < 1 := by
      have hn_rpow_pos : 0 < (n : ℝ) ^ (3 + ε) := Real.rpow_pos_of_pos hn_pos (3 + ε)
      have hn3_gt : (6 : ℝ) < (n : ℝ) ^ (3 + ε) := by
        have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (n : ℝ) ^ 3 := by gcongr
        have hle_exp : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        linarith
      have hpow2 : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(5 + ε)) = ((n : ℝ) ^ (3 + ε))⁻¹ := by
        rw [← sq, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1
        push_cast
        ring
      calc (n : ℝ) * (3 * (k : ℝ) * p ^ k)
          ≤ (n : ℝ) * (3 * (n : ℝ) * (2 * (n : ℝ) ^ (-(5 + ε)))) := by gcongr
        _ = 6 * ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(5 + ε))) := by ring
        _ = 6 / (n : ℝ) ^ (3 + ε) := by rw [hpow2, div_eq_mul_inv]
        _ < 1 := (div_lt_one hn_rpow_pos).mpr hn3_gt
    have hpack := isListPackable_of_fractional_threshold hedge hk_ge256 hpk_le hprob_lt
    exact (Nat.cast_le.mpr (listPackingNumber_le_of_isListPackable (by omega) hpack)).trans hk_le_x

/-- **Theorem `thm:fractional` / `thm:fractional_restated` (Part 1, linear form)**:
for every `ε > 0`, there exists `N₀` such that every graph `G` on `n ≥ N₀` vertices with at least
one edge satisfies `χ_ℓ⋆(G) ≤ (5 + ε) * χ_f(G) * log n`. -/
theorem thm_fractional_linear :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤
        (5 + ε) * G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := thm_fractional ε hε
  refine ⟨max N₀ 1, fun {V} _ G hedge hcard ↦ ?_⟩
  have h1 := hN₀ G hedge (le_trans (le_max_left _ _) hcard)
  dsimp only at h1
  set m : ℝ := G.fractionalChromaticNumber
  have hm2 : 2 ≤ m := two_le_fractionalChromaticNumber_of_exists_adj hedge
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (le_max_right _ _) hcard)
  have hinv : 1 / Real.log (m / (m - 1)) ≤ m := one_div_log_div_sub_one_le (by linarith)
  calc (listPackingNumber G : ℝ)
      ≤ (5 + ε) * Real.log (Fintype.card V : ℝ) / Real.log (m / (m - 1)) := h1
    _ = (5 + ε) * Real.log (Fintype.card V : ℝ) * (1 / Real.log (m / (m - 1))) := by ring
    _ ≤ (5 + ε) * Real.log (Fintype.card V : ℝ) * m :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (5 + ε) * m * Real.log (Fintype.card V : ℝ) := by ring

/-- **Theorem `thm:fractional` / `thm:fractional_restated` (Part 2, bounded `χ_f`)**:
for every `M ≥ 2` and `ε > 0`, there exists `N₀` such that every graph `G` on `n ≥ N₀` vertices
with at least one edge and `χ_f(G) ≤ M` satisfies
`χ_ℓ⋆(G) ≤ (1 + ε) * log n / log (χ_f(G) / (χ_f(G) - 1))`. -/
theorem thm_fractional_bounded :
    ∀ M : ℝ, 2 ≤ M → ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → G.fractionalChromaticNumber ≤ M → N₀ ≤ Fintype.card V →
      let m : ℝ := G.fractionalChromaticNumber
      (listPackingNumber G : ℝ) ≤
        (1 + ε) * Real.log (Fintype.card V : ℝ) / Real.log (m / (m - 1)) := by
  intro M hM ε hε
  obtain ⟨N₁, hN₁2, hN₁⟩ := exists_nat_lt_log (257 / (1 + ε))
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_mul_log_lt_rpow
    (C := 2 * (1 + ε) * M) (δ := (1 + ε) / 5) (by positivity) (by positivity)
  obtain ⟨N₃, _, hN₃⟩ := exists_nat_mul_log_lt_rpow
    (C := 6 * (1 + ε) * M) (δ := ε) (by positivity) hε
  refine ⟨max N₁ (max N₂ N₃), fun {V} _ G hedge hleM hcard ↦ ?_⟩
  dsimp only
  set n := Fintype.card V
  set m : ℝ := G.fractionalChromaticNumber
  set p : ℝ := (m - 1) / m
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hcard
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcard
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcard
  have hn2 : 2 ≤ n := le_trans hN₁2 hn₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm2 : 2 ≤ m := two_le_fractionalChromaticNumber_of_exists_adj hedge
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hlogm_pos : 0 < Real.log (m / (m - 1)) := log_div_sub_one_pos hm2
  have hlogm_lt1 : Real.log (m / (m - 1)) < 1 :=
    (log_div_sub_one_le_log_two hm2).trans_lt log_two_lt_one
  set x : ℝ := (1 + ε) * Real.log (n : ℝ) / Real.log (m / (m - 1))
  set k : ℕ := Nat.floor x
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hx_nonneg : 0 ≤ x := div_nonneg (by positivity) hlogm_pos.le
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_le_M : x ≤ (1 + ε) * M * Real.log (n : ℝ) := by
    have hinv : 1 / Real.log (m / (m - 1)) ≤ M :=
      (one_div_log_div_sub_one_le (by linarith)).trans hleM
    calc x = (1 + ε) * Real.log (n : ℝ) * (1 / Real.log (m / (m - 1))) := by simp [x]; ring
      _ ≤ (1 + ε) * Real.log (n : ℝ) * M := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 + ε) * M * Real.log (n : ℝ) := by ring
  have hk_le_M : (k : ℝ) ≤ (1 + ε) * M * Real.log (n : ℝ) := hk_le_x.trans hx_le_M
  have hk_ge256 : 256 ≤ k := by
    have hlog_gt := hN₁ n hn₁
    have h257 : 257 < (1 + ε) * Real.log (n : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 1 + ε)).mp hlog_gt
      linarith
    have hx_gt : 257 < x := by
      calc (257 : ℝ) < (1 + ε) * Real.log (n : ℝ) := h257
        _ ≤ (1 + ε) * Real.log (n : ℝ) / Real.log (m / (m - 1)) :=
            le_div_self (by linarith) hlogm_pos hlogm_lt1.le
    have hlt_floor := Nat.lt_floor_add_one x
    have h256_real : (256 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h256_real
  have hpk_pow : p ^ k ≤ 2 * (n : ℝ) ^ (-(1 + ε)) :=
    pow_floor_div_log_le hm2 (by positivity) (by omega)
  have hpk_le : (k : ℝ) ^ 5 * p ^ k ≤ 1 / 16 := by
    have hlt2 := hN₂ n hn₂
    have h5_lt : (2 * (1 + ε) * M * Real.log (n : ℝ)) ^ 5 < (n : ℝ) ^ (1 + ε) := by
      have hpow := pow_lt_pow_left₀ hlt2 (by positivity) (by norm_num : 5 ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 + ε) / 5)) 5, ← Real.rpow_mul hn_pos.le] at hpow
      have hexp : (1 + ε) / 5 * (5 : ℕ) = 1 + ε := by push_cast; ring
      rwa [hexp] at hpow
    have hrew : (2 * (1 + ε) * M * Real.log (n : ℝ)) ^ 5 =
        32 * ((1 + ε) * M * Real.log (n : ℝ)) ^ 5 := by ring
    rw [hrew] at h5_lt
    have hn_rpow_pos : 0 < (n : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hn_pos (1 + ε)
    calc (k : ℝ) ^ 5 * p ^ k
        ≤ ((1 + ε) * M * Real.log (n : ℝ)) ^ 5 * (2 * (n : ℝ) ^ (-(1 + ε))) := by gcongr
      _ = (32 * ((1 + ε) * M * Real.log (n : ℝ)) ^ 5) / (n : ℝ) ^ (1 + ε) * (1 / 16) := by
            rw [Real.rpow_neg hn_pos.le]; field_simp; ring
      _ ≤ 1 * (1 / 16) := by
            gcongr
            exact (div_le_one hn_rpow_pos).mpr h5_lt.le
      _ = 1 / 16 := one_mul _
  have hprob_lt : (n : ℝ) * (3 * (k : ℝ) * p ^ k) < 1 := by
    have hlt3 := hN₃ n hn₃
    have hpow_split : (n : ℝ) * (n : ℝ) ^ (-(1 + ε)) = ((n : ℝ) ^ ε)⁻¹ := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-(1 + ε)) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + ε)) by rw [Real.rpow_one],
        ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1
      ring
    calc (n : ℝ) * (3 * (k : ℝ) * p ^ k)
        ≤ (n : ℝ) * (3 * ((1 + ε) * M * Real.log (n : ℝ)) * (2 * (n : ℝ) ^ (-(1 + ε)))) := by
            gcongr
      _ = (6 * (1 + ε) * M * Real.log (n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (-(1 + ε))) := by ring
      _ = (6 * (1 + ε) * M * Real.log (n : ℝ)) / (n : ℝ) ^ ε := by
            rw [hpow_split, div_eq_mul_inv]
      _ < 1 := (div_lt_one (Real.rpow_pos_of_pos hn_pos ε)).mpr hlt3
  have hpack := isListPackable_of_fractional_threshold hedge hk_ge256 hpk_le hprob_lt
  exact (Nat.cast_le.mpr (listPackingNumber_le_of_isListPackable (by omega) hpack)).trans hk_le_x

/-- **Theorem `thm:fractional` / `thm:fractional_restated` (Part 2, bounded `χ_f`, linear form)**:
for every `M ≥ 2` and `ε > 0`, there exists `N₀` such that every graph `G` on `n ≥ N₀` vertices
with at least one edge and `χ_f(G) ≤ M` satisfies
`χ_ℓ⋆(G) ≤ (1 + ε) * χ_f(G) * log n`. -/
theorem thm_fractional_bounded_linear :
    ∀ M : ℝ, 2 ≤ M → ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → G.fractionalChromaticNumber ≤ M → N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤
        (1 + ε) * G.fractionalChromaticNumber * Real.log (Fintype.card V : ℝ) := by
  intro M hM ε hε
  obtain ⟨N₀, hN₀⟩ := thm_fractional_bounded M hM ε hε
  refine ⟨max N₀ 1, fun {V} _ G hedge hleM hcard ↦ ?_⟩
  have h1 := hN₀ G hedge hleM (le_trans (le_max_left _ _) hcard)
  dsimp only at h1
  set m : ℝ := G.fractionalChromaticNumber
  have hm2 : 2 ≤ m := two_le_fractionalChromaticNumber_of_exists_adj hedge
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (le_max_right _ _) hcard)
  have hinv : 1 / Real.log (m / (m - 1)) ≤ m := one_div_log_div_sub_one_le (by linarith)
  calc (listPackingNumber G : ℝ)
      ≤ (1 + ε) * Real.log (Fintype.card V : ℝ) / Real.log (m / (m - 1)) := h1
    _ = (1 + ε) * Real.log (Fintype.card V : ℝ) * (1 / Real.log (m / (m - 1))) := by ring
    _ ≤ (1 + ε) * Real.log (Fintype.card V : ℝ) * m :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 + ε) * m * Real.log (Fintype.card V : ℝ) := by ring

/-- **Theorem `thm:fractional_restated` (Part 2, fixed rational `χ_f(G) = m`)**:
for every fixed rational `m ≥ 2` and every `ε > 0`, there exists `N₀` such that every graph `G`
on `n ≥ N₀` vertices with at least one edge and `χ_f(G) = m` satisfies
`χ_ℓ⋆(G) ≤ (1 + ε) * log n / log (m / (m - 1))`. -/
theorem thm_fractional_fixed_rat (m : ℚ) (hm : 2 ≤ m) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → G.fractionalChromaticNumber = (m : ℝ) → N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤
        (1 + ε) * Real.log (Fintype.card V : ℝ) / Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := thm_fractional_bounded (m : ℝ) (by exact_mod_cast hm) ε hε
  refine ⟨N₀, fun {V} _ G hedge hchi hcard ↦ ?_⟩
  have h := hN₀ G hedge hchi.le hcard
  dsimp only at h
  rwa [hchi] at h

/-- **Theorem `thm:fractional_restated` (Part 2, fixed rational `χ_f(G) = m`, linear form)**:
for every fixed rational `m ≥ 2` and every `ε > 0`, there exists `N₀` such that every graph `G`
on `n ≥ N₀` vertices with at least one edge and `χ_f(G) = m` satisfies
`χ_ℓ⋆(G) ≤ (1 + ε) * m * log n`. -/
theorem thm_fractional_fixed_rat_linear (m : ℚ) (hm : 2 ≤ m) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∃ u v : V, G.Adj u v) → G.fractionalChromaticNumber = (m : ℝ) → N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤
        (1 + ε) * (m : ℝ) * Real.log (Fintype.card V : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := thm_fractional_bounded_linear (m : ℝ) (by exact_mod_cast hm) ε hε
  refine ⟨N₀, fun {V} _ G hedge hchi hcard ↦ ?_⟩
  have h := hN₀ G hedge hchi.le hcard
  rwa [hchi] at h

end FractionalBounds

section HallRatioBound

/-- **Theorem `thm:hallratio`**: for every `ε > 0`, there exists `N₀` such that every graph `G`
on `n ≥ N₀` vertices satisfies `χ_ℓ⋆(G) ≤ (5 + ε) * ρ(G) * (log n) ^ 2`. -/
theorem thm_hallratio :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N₀ ≤ Fintype.card V →
      (listPackingNumber G : ℝ) ≤
        (5 + ε) * G.hallRatio * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := thm_fractional_linear (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂2, hN₂⟩ := exists_nat_lt_log (max 1 ((5 + ε / 2) / (ε / 2)))
  refine ⟨max N₁ N₂, fun {V} _ G hcard ↦ ?_⟩
  set n := Fintype.card V
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hcard
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hcard
  have hn2 : 2 ≤ n := le_trans hN₂2 hn₂
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlog_gt := hN₂ n hn₂
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_gt.le
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  by_cases hedge : ∃ u v : V, G.Adj u v
  · have hfrac := hN₁ G hedge hn₁
    have hhall := G.fractionalChromaticNumber_le_one_add_log_mul_hallRatio
    have hcoeff : (5 + ε / 2) * (1 + Real.log (n : ℝ)) ≤ (5 + ε) * Real.log (n : ℝ) := by
      have hdiv := lt_of_le_of_lt (le_max_right _ _) hlog_gt
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hdiv
      linarith
    have hrho_nn : 0 ≤ G.hallRatio := G.hallRatio_nonneg
    calc (listPackingNumber G : ℝ)
        ≤ (5 + ε / 2) * G.fractionalChromaticNumber * Real.log (n : ℝ) := hfrac
      _ ≤ (5 + ε / 2) * ((1 + Real.log (n : ℝ)) * G.hallRatio) * Real.log (n : ℝ) := by gcongr
      _ = ((5 + ε / 2) * (1 + Real.log (n : ℝ))) * G.hallRatio * Real.log (n : ℝ) := by ring
      _ ≤ ((5 + ε) * Real.log (n : ℝ)) * G.hallRatio * Real.log (n : ℝ) := by gcongr
      _ = (5 + ε) * G.hallRatio * (Real.log (n : ℝ)) ^ 2 := by ring
  · push Not at hedge
    have hpack1 : IsListPackable G 1 := by
      rw [isListPackable_iff]
      intro L hL
      choose f hf using fun v : V ↦ Finset.card_pos.mp (by rw [hL v]; omega)
      exact hasProperListPacking_iff.mpr ⟨fun _ ↦ f, isProperListPacking_iff.mpr
        ⟨fun _ ↦ ⟨hf, fun u v huv ↦ (hedge u v huv).elim⟩,
          fun _ i j _ ↦ Subsingleton.elim i j⟩⟩
    have hle1 : (listPackingNumber G : ℝ) ≤ 1 := by
      exact_mod_cast listPackingNumber_le_of_isListPackable Nat.one_pos hpack1
    have hrho1 : 1 ≤ G.hallRatio := G.one_le_hallRatio
    have hsq1 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hrhs : 1 ≤ (5 + ε) * G.hallRatio * (Real.log (n : ℝ)) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (5 + ε) * G.hallRatio * (Real.log (n : ℝ)) ^ 2 := by gcongr; linarith
    exact hle1.trans hrhs

end HallRatioBound

end Papers.arxiv_2110_05230
