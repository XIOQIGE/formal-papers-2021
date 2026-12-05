module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.GeneralErrorDist
public import Papers.arxiv_2111_01060.ProbBounds

import Mathlib.Analysis.SpecialFunctions.Exp
import all Papers.arxiv_2111_01060.GeneralErrorDist

/-!
# Source-Note Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module formalizes concrete counterexamples for Formalization Notes 1 and 3 and non-degenerate
intended-domain satisfiability witnesses for Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
*Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and
Deletions* (`arXiv:2111.01060`), under standard Lean axioms:

1. **Formalization Note 1 (`prop:total-error-bound`, `general-error.tex:22-27`)**:
   Refutes the unguarded second bound
   $\Pr_{D \sim \mathcal{D}(L, \mathbf{s}, \mathbf{h})}[|D| > m] \le \exp(-(1 - \delta)^2 m)$
   for $\delta = 99 / 100 \in (0, 1)$, $L = 1$, $s_0 = 2 m$, $h_0 = 1/4$, and every symbolic
   $m \ge 10^6$ (including `m = 1000000`).
2. **Formalization Note 3 (`def:InsdelLCC` and `thm:LCCtoLDCreduction`, `intro.tex:169-191`)**:
   Shows that the constant code `constZeroCode k` satisfies `IsNonAdaptiveInsdelLCC q δ (1/2)`
   for every $q, k, \delta$, refuting linear-rate LCC-to-LDC reductions without an injectivity
   assumption.
3. **Intended-Domain Non-Vacuity Witnesses (`repCode`, `repPrivKeyScheme`)**:
   Verifies joint satisfiability of `IsNonAdaptiveInsdelLDC` ($q = 1, 2, 3$), `IsInsdelLDC`,
   `IsNonAdaptiveInsdelLCC`, `IsInsdelLCC`, `IsLinearEncoding`, `Function.Injective`,
   `IsNonAdaptivePrivKeyInsdelLDCAtError` ($\mu_{\mathrm{err}} = 0$), and
   `IsNonAdaptiveChannelLDCOnAverage` on the genuine non-degenerate 2-bit repetition code of length
   $16$ (`n = 2`, `m = 16`, `δ = 1 / 32 > 0`, `ε = 1 / 3 > 0`).

## Main declarations

* `Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_counterexample`: Symbolic refutation of the
  unguarded `prop:total-error-bound` inequality for all `m ≥ 1000000` at `δ = 99 / 100`.
* `Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_counterexample_million`: Concrete instance at
  `m = 1000000`.
* `Papers.arxiv_2111_01060.constZeroCode`,
  `Papers.arxiv_2111_01060.isNonAdaptiveInsdelLCC_constZeroCode`,
  `Papers.arxiv_2111_01060.not_exists_ldc_linear_rate_of_constZeroCode`:
  Constant-code counterexample to unguarded `thm:LCCtoLDCreduction`.
* `Papers.arxiv_2111_01060.repCode`, `Papers.arxiv_2111_01060.repPrivKeyScheme`:
  Genuine `(1, 1/32, 1/3)` binary linear insdel LDC/LCC, private-key LDC, and channel-on-average
  LDC witness.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Part 1: Proposition 5 Counterexample (`prop:total-error-bound`) -/

private theorem card_inter_add_compl_inter_cx {α : Type*} [Fintype α] [DecidableEq α]
    (D S : Finset α) : (D ∩ S).card + (Dᶜ ∩ S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto

private theorem card_fin_Ico_eq_cx {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b).card = b - a :=
  (Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun y hy ↦ by
      rw [Finset.mem_Ico] at hy
      exact ⟨⟨y, lt_of_lt_of_le hy.2 hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)).trans
    (Nat.card_Ico a b)

private theorem indepDelWeight_eq_prod {N : ℕ} (p : Fin N → ℝ) (D : Finset (Fin N)) :
    indepDelWeight p D = ∏ j : Fin N, if j ∈ D then p j else 1 - p j := by
  classical
  let w (j : Fin N) (b : Bool) : ℝ := if decide (j ∈ D) = b then 1 else 0
  have hprod : ∀ D' : Finset (Fin N),
      (∏ j : Fin N, w j (decide (j ∈ D'))) = if D' = D then 1 else 0 := fun D' ↦ by
    by_cases hD : D' = D
    · subst hD; simp [w]
    · simp only [hD, ↓reduceIte]
      have hex : ∃ j : Fin N, decide (j ∈ D) ≠ decide (j ∈ D') := by
        by_contra hall; push Not at hall; apply hD; ext j
        simpa using congrArg (· = true) (hall j).symm
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hj₀])
  have hs := sum_indepDelWeight_mul_prod p w
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hs
  rw [hs]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ D <;> simp [w, hj]

private theorem intervalIntegral_finset_sum_cx {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  suffices h : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hfi.add his, by rw [intervalIntegral.integral_add hfi his, hsum]⟩

private theorem continuous_finset_sum_cx {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_indepDelWeight_const {N : ℕ} (D : Finset (Fin N)) :
    Continuous (fun q : ℝ ↦ indepDelWeight (fun _ : Fin N ↦ q) D) := by
  simp_rw [indepDelWeight_eq_prod]
  have h : ∀ s : Finset (Fin N), Continuous (fun q : ℝ ↦ ∏ j ∈ s, if j ∈ D then q else 1 - q) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      have hjc : Continuous (fun q : ℝ ↦ if j ∈ D then q else 1 - q) := by
        by_cases hjd : j ∈ D <;> simp only [hjd, ↓reduceIte] <;> fun_prop
      exact hjc.mul ih
  exact h Finset.univ

private theorem pmfUnion_pure_empty {N : ℕ} (μ : PMF (Finset (Fin N))) :
    pmfUnion μ (PMF.pure ∅) = μ := by
  ext D
  rw [← ENNReal.toReal_eq_toReal_iff' ((pmfUnion μ (PMF.pure ∅)).apply_ne_top D)
    (μ.apply_ne_top D)]
  have h := expect_pmfUnion μ (PMF.pure ∅) (fun S ↦ if S = D then (1 : ℝ) else 0)
  have hinner (D₁ : Finset (Fin N)) :
      (∑ D₂ : Finset (Fin N), ((PMF.pure (∅ : Finset (Fin N))) D₂).toReal *
        if D₁ ∪ D₂ = D then (1 : ℝ) else 0) = if D₁ = D then 1 else 0 := by
    rw [Finset.sum_eq_single ∅ (fun D₂ _ hne ↦ by simp [PMF.pure_apply, hne])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ ∅)))]
    simp
  simp_rw [hinner] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

private theorem pmfUnionFin_one_eq {N K : ℕ} (hK : K = 1)
    (μ : Fin K → PMF (Finset (Fin N))) :
    pmfUnionFin μ = μ ⟨0, by omega⟩ := by
  subst hK
  change pmfUnion (μ 0) (PMF.pure ∅) = μ 0
  exact pmfUnion_pure_empty (μ 0)

private theorem genNumBlocks_two_mul {m : ℕ} (hm : 1 ≤ m) :
    genNumBlocks m (2 * m) = 1 := by
  change (2 * m + 2 * m - 1) / (2 * m) = 1
  have hpos : 0 < 2 * m := by omega
  have heq : 2 * m + 2 * m - 1 = (2 * m) * 1 + (2 * m - 1) := by omega
  rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m), add_zero]

private theorem genBlock_two_mul_zero (m : ℕ) :
    genBlock m (2 * m) 0 = (Finset.univ : Finset (Fin (2 * m))) := by
  change (Finset.univ.filter fun j : Fin (2 * m) ↦
    0 * (2 * m) ≤ j.1 ∧ j.1 < (0 + 1) * (2 * m)) = Finset.univ
  ext j; simp

private theorem uniformRateDelPMF_congr {N : ℕ} {B₁ B₂ : Finset (Fin N)} {a₁ b₁ a₂ b₂ : ℝ}
    (hB : B₁ = B₂) (ha_eq : a₁ = a₂) (hb_eq : b₁ = b₂)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1) :
    uniformRateDelPMF B₁ ha₁ hab₁ hb₁ = uniformRateDelPMF B₂ ha₂ hab₂ hb₂ := by
  subst hB ha_eq hb_eq; rfl

private theorem genDelStep12PMF_single_block {m : ℕ} (hm : 1 ≤ m)
    (hh0 : ∀ _ : Fin 1, (0 : ℝ) ≤ 1 / 4)
    (hsum : (∑ _ : Fin 1, (1 / 4 : ℝ)) ≤ 1 / 4)
    (hδ0 : (0 : ℝ) ≤ 99 / 100) (hδ1 : (99 / 100 : ℝ) ≤ 1) :
    genDelStep12PMF m 1 (fun _ ↦ 2 * m) (fun _ ↦ 1 / 4) hh0 hsum (99 / 100) hδ0 hδ1 =
      pmfUnion
        (uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := 99 / 400)
          le_rfl (by norm_num) (by norm_num))
        (uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := 99 / 400)
          le_rfl (by norm_num) (by norm_num)) := by
  have hstep1 : genDelStep1PMF m 1 (fun _ ↦ 2 * m) (fun _ ↦ 1 / 4) hh0 hsum (99 / 100) hδ0 hδ1 =
      uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := 99 / 400)
        le_rfl (by norm_num) (by norm_num) := by
    change pmfUnionFin (fun _ : Fin 1 ↦
        pmfUnionFin fun b : Fin (genNumBlocks m (2 * m)) ↦
          uniformRateDelPMF (genBlock m (2 * m) b.1) (a := 0) (b := (1 / 4 : ℝ) * (99 / 100))
            le_rfl (by norm_num) (by norm_num)) = _
    rw [pmfUnionFin_one_eq rfl, pmfUnionFin_one_eq (genNumBlocks_two_mul hm)]
    exact uniformRateDelPMF_congr (genBlock_two_mul_zero m) rfl (by norm_num) _ _ _ _ _ _
  have hstep2 : uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m)))
      (a := 0) (b := (99 / 100 : ℝ) / 4) le_rfl (by linarith) (by linarith) =
      uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := 99 / 400)
        le_rfl (by norm_num) (by norm_num) :=
    uniformRateDelPMF_congr rfl rfl (by norm_num) _ _ _ _ _ _
  change pmfUnion (genDelStep1PMF m 1 (fun _ ↦ 2 * m) (fun _ ↦ 1 / 4) hh0 hsum (99 / 100) hδ0 hδ1)
      (uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := (99 / 100 : ℝ) / 4)
        le_rfl (by linarith) (by linarith)) = _
  rw [hstep1, hstep2]

private theorem indepDelPMF_compl_card_inter_ge {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin N)) (k : ℕ) :
    (∑ D : Finset (Fin N),
      if k ≤ (Dᶜ ∩ S).card then (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D).toReal
      else 0) =
    ∑ D : Finset (Fin N),
      if k ≤ (D ∩ S).card then
        (indepDelPMF (fun _ ↦ 1 - p) (fun _ ↦ by linarith) (fun _ ↦ by linarith) D).toReal
      else 0 := by
  refine Finset.sum_bij (fun D _ ↦ Dᶜ) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ compl_inj_iff.mp h) (fun D _ ↦ ⟨Dᶜ, Finset.mem_univ _, compl_compl D⟩)
    fun D _ ↦ ?_
  have hw : indepDelWeight (fun _ : Fin N ↦ p) D =
      indepDelWeight (fun _ : Fin N ↦ 1 - p) Dᶜ := by
    rw [indepDelWeight_eq_prod, indepDelWeight_eq_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ D <;> simp [hj]
  simp only [indepDelPMF_toReal]
  rw [hw]

private theorem indepDelPMF_card_inter_gt_ge_half {m : ℕ} (hm : 1000000 ≤ m)
    {e₂ : ℕ} (he₂_lo : (247 / 1000 : ℝ) * (m : ℝ) ≤ (e₂ : ℝ)) (he₂_hi : e₂ ≤ m)
    {p : ℝ} (hp_lo : 4326 / 10000 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) ≤ ∑ D₂ : Finset (Fin (2 * m)),
      if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂).card then
        (indepDelPMF (fun _ ↦ p) (fun _ ↦ by linarith) (fun _ ↦ hp1) D₂).toReal
      else 0 := by
  let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ e₂ ≤ j.1
  have hp0 : 0 ≤ p := by linarith
  have hP₃_card : P₃.card = e₂ := by
    have hP₃_eq : P₃ = Finset.univ.filter fun j : Fin (2 * m) ↦ 0 ≤ j.1 ∧ j.1 < e₂ := by
      ext j; simp [P₃]
    rw [hP₃_eq, card_fin_Ico_eq_cx (by omega), Nat.sub_zero]
  have hS_eq_compl : S = P₃ᶜ := by
    ext j; simp only [S, P₃, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hS_card : S.card = 2 * m - e₂ := by
    rw [hS_eq_compl, Finset.card_compl, Fintype.card_fin, hP₃_card]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; omega)
  have hunion_card : ∀ D₂ : Finset (Fin (2 * m)), (D₂ ∪ P₃).card = (D₂ ∩ S).card + e₂ := by
    intro D₂
    have hset : D₂ ∪ P₃ = (D₂ ∩ S) ∪ P₃ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_inter, S, P₃, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h1 : j ∈ D₂ <;> by_cases h2 : j.1 < e₂ <;> simp [h1, h2]; omega
    have hdisj : Disjoint (D₂ ∩ S) P₃ := Finset.disjoint_left.mpr fun j hjS hjP ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hjS).2).2
      have h2 := (Finset.mem_filter.mp hjP).2; omega
    rw [hset, Finset.card_union_of_disjoint hdisj, hP₃_card]
  let qH : ℝ := 5674 / 10000
  let tH : ℝ := (m : ℝ) - qH * (S.card : ℝ)
  have hS_card_real : (S.card : ℝ) = 2 * (m : ℝ) - (e₂ : ℝ) := by
    rw [hS_card, Nat.cast_sub (by omega : e₂ ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
  have hm_real : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_ge : (m : ℝ) / 200 ≤ tH := by dsimp only [tH, qH]; rw [hS_card_real]; linarith
  have hhoeff := indepDelPMF_card_inter_ge_le_exp (fun _ : Fin (2 * m) ↦ 1 - p)
    (fun _ ↦ by linarith) (fun _ ↦ by linarith) hS_ne (q := qH) (t := tH)
    (fun _ _ ↦ by dsimp only [qH]; linarith) (le_trans (by positivity) ht_ge)
  have hexp_le : -2 * tH ^ 2 / (S.card : ℝ) ≤ -25 := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have he₂_nn : (0 : ℝ) ≤ (e₂ : ℝ) := Nat.cast_nonneg e₂
    have hS_le : (S.card : ℝ) ≤ 2 * (m : ℝ) := by rw [hS_card_real]; linarith
    have hsq : ((m : ℝ) / 200) ^ 2 ≤ tH ^ 2 := by nlinarith
    rw [div_le_iff₀ hS_pos]; nlinarith
  have hstep1 : (∑ D₂ : Finset (Fin (2 * m)),
      if ¬ m < (D₂ ∪ P₃).card then
        (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal
      else 0) ≤
      ∑ D₂ : Finset (Fin (2 * m)),
        if m ≤ (D₂ᶜ ∩ S).card then
          (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal
        else 0 := by
    refine Finset.sum_le_sum fun D₂ _ ↦ ?_
    by_cases hlt : m < (D₂ ∪ P₃).card
    · simp only [hlt, not_true_eq_false, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · have hpart := card_inter_add_compl_inter_cx D₂ S
      have huc := hunion_card D₂
      rw [hS_card] at hpart
      have hm_le : m ≤ (D₂ᶜ ∩ S).card := by omega
      simp only [hlt, not_false_eq_true, ↓reduceIte, hm_le, le_rfl]
  have hstep2 : (∑ D₂ : Finset (Fin (2 * m)),
      if m ≤ (D₂ᶜ ∩ S).card then
        (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal
      else 0) =
      ∑ D' : Finset (Fin (2 * m)),
        if qH * (S.card : ℝ) + tH ≤ ((D' ∩ S).card : ℝ) then
          (indepDelPMF (fun _ ↦ 1 - p) (fun _ ↦ by linarith) (fun _ ↦ by linarith) D').toReal
        else 0 := by
    rw [indepDelPMF_compl_card_inter_ge]
    refine Finset.sum_congr rfl fun D' _ ↦ ?_
    rw [show qH * (S.card : ℝ) + tH = (m : ℝ) by dsimp only [tH]; ring]
    have hiff : m ≤ (D' ∩ S).card ↔ (m : ℝ) ≤ ((D' ∩ S).card : ℝ) := Nat.cast_le.symm
    by_cases h1 : m ≤ (D' ∩ S).card <;> simp [h1, hiff.mp]
  have hcompl_le : (∑ D₂ : Finset (Fin (2 * m)),
      if ¬ m < (D₂ ∪ P₃).card then
        (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal else 0) ≤
      1 / 2 := by
    have hexp25 : Real.exp (-25) ≤ 1 / 2 := by
      have hexp_ge : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_ge).trans (by norm_num)
    exact (hstep1.trans (hstep2 ▸ hhoeff.trans (Real.exp_le_exp.mpr hexp_le))).trans hexp25
  have hsplit : (∑ D₂ : Finset (Fin (2 * m)),
      if m < (D₂ ∪ P₃).card then
        (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal else 0) +
      (∑ D₂ : Finset (Fin (2 * m)),
        if ¬ m < (D₂ ∪ P₃).card then
          (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ D₂ : Finset (Fin (2 * m)),
            (indepDelPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) D₂).toReal :=
          Finset.sum_congr rfl fun D₂ _ ↦ by split_ifs <;> ring
      _ = 1 := by simp [sum_indepDelWeight]
  linarith

private theorem genDelStep12PMF_card_union_gt_ge {m : ℕ} (hm : 1000000 ≤ m)
    {e₂ : ℕ} (he₂_lo : (247 / 1000 : ℝ) * (m : ℝ) ≤ (e₂ : ℝ)) (he₂_hi : e₂ ≤ m)
    (hh0 : ∀ _ : Fin 1, (0 : ℝ) ≤ 1 / 4)
    (hsum : (∑ _ : Fin 1, (1 / 4 : ℝ)) ≤ 1 / 4)
    (hδ0 : (0 : ℝ) ≤ 99 / 100) (hδ1 : (99 / 100 : ℝ) ≤ 1) :
    (1 / 272250 : ℝ) ≤ ∑ D₂ : Finset (Fin (2 * m)),
      if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂).card then
        (genDelStep12PMF m 1 (fun _ ↦ 2 * m) (fun _ ↦ 1 / 4) hh0 hsum (99 / 100) hδ0 hδ1 D₂).toReal
      else 0 := by
  rw [genDelStep12PMF_single_block (by omega : 1 ≤ m) hh0 hsum hδ0 hδ1]
  let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂
  let f : Finset (Fin (2 * m)) → ℝ := fun D ↦ if m < (D ∪ P₃).card then 1 else 0
  let B : Finset (Fin (2 * m)) := Finset.univ
  let b : ℝ := 99 / 400
  have hb_pos : 0 < b := by norm_num
  have hb1 : b ≤ 1 := by dsimp only [b]; norm_num
  have hsum_rew : (∑ D₂ : Finset (Fin (2 * m)),
      if m < (D₂ ∪ P₃).card then
        (pmfUnion (uniformRateDelPMF B le_rfl hb_pos.le hb1)
          (uniformRateDelPMF B le_rfl hb_pos.le hb1) D₂).toReal else 0) =
      ∑ D₂ : Finset (Fin (2 * m)),
        (pmfUnion (uniformRateDelPMF B le_rfl hb_pos.le hb1)
          (uniformRateDelPMF B le_rfl hb_pos.le hb1) D₂).toReal * f D₂ :=
    Finset.sum_congr rfl fun D₂ _ ↦ by dsimp only [f]; split_ifs <;> ring
  rw [hsum_rew, expect_pmfUnion]
  have hB_simp : ∀ (q : ℝ) (D : Finset (Fin (2 * m))),
      indepDelWeight (fun j : Fin (2 * m) ↦ if j ∈ B then q else 0) D =
      indepDelWeight (fun _ : Fin (2 * m) ↦ q) D := by
    intro q D; rw [indepDelWeight_eq_prod, indepDelWeight_eq_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [B]
  let F (D₁ : Finset (Fin (2 * m))) : ℝ :=
    ∑ D₂ : Finset (Fin (2 * m)),
      (uniformRateDelPMF B le_rfl hb_pos.le hb1 D₂).toReal * f (D₁ ∪ D₂)
  have hF_eq : ∀ D₁, F D₁ = b⁻¹ * ∫ q₂ in (0 : ℝ)..b,
      ∑ D₂ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₂) D₂ * f (D₁ ∪ D₂) := by
    intro D₁; dsimp only [F]
    simp_rw [uniformRateDelPMF_toReal]
    rw [expect_uniformRateDelWeight_eq_integral B hb_pos]
    simp_rw [hB_simp, sub_zero]
  have houter : (∑ D₁ : Finset (Fin (2 * m)),
      (uniformRateDelPMF B le_rfl hb_pos.le hb1 D₁).toReal * F D₁) =
      b⁻¹ * ∫ q₁ in (0 : ℝ)..b,
        ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₁) D₁ * F D₁ := by
    simp_rw [uniformRateDelPMF_toReal]
    rw [expect_uniformRateDelWeight_eq_integral B hb_pos]
    simp_rw [hB_simp, sub_zero]
  change (∑ D₁ : Finset (Fin (2 * m)),
      (uniformRateDelPMF B le_rfl hb_pos.le hb1 D₁).toReal * F D₁) ≥ _
  rw [ge_iff_le, houter]
  let G (q₁ q₂ : ℝ) : ℝ :=
    ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₁) D₁ *
      ∑ D₂ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₂) D₂ * f (D₁ ∪ D₂)
  let H (q₁ : ℝ) : ℝ := b⁻¹ * ∫ q₂ in (0 : ℝ)..b, G q₁ q₂
  have hH_eq : ∀ q₁ : ℝ, H q₁ = ∑ D₁ : Finset (Fin (2 * m)),
      indepDelWeight (fun _ ↦ q₁) D₁ * F D₁ := by
    intro q₁; dsimp only [H, G]
    simp_rw [hF_eq, mul_left_comm _ b⁻¹ _, ← Finset.mul_sum]
    congr 1
    have hint : ∀ D₁ ∈ (Finset.univ : Finset (Finset (Fin (2 * m)))),
        IntervalIntegrable (fun q₂ : ℝ ↦ indepDelWeight (fun _ ↦ q₁) D₁ *
          ∑ D₂ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₂) D₂ * f (D₁ ∪ D₂))
          MeasureTheory.volume 0 b := fun D₁ _ ↦
      (continuous_const.mul (continuous_finset_sum_cx fun D₂ _ ↦
        (continuous_indepDelWeight_const D₂).mul continuous_const)).intervalIntegrable 0 b
    have hmul : (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₁) D₁ *
          ∫ q₂ in (0 : ℝ)..b,
            ∑ D₂ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₂) D₂ * f (D₁ ∪ D₂)) =
        ∑ D₁ : Finset (Fin (2 * m)), ∫ q₂ in (0 : ℝ)..b, indepDelWeight (fun _ ↦ q₁) D₁ *
          ∑ D₂ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ q₂) D₂ * f (D₁ ∪ D₂) :=
      Finset.sum_congr rfl fun D₁ _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hmul, ← intervalIntegral_finset_sum_cx hint]
  have hH_cont : Continuous H := by
    rw [show H = fun q₁ : ℝ ↦ ∑ D₁ : Finset (Fin (2 * m)),
      indepDelWeight (fun _ ↦ q₁) D₁ * F D₁ from funext hH_eq]
    exact continuous_finset_sum_cx fun D₁ _ ↦
      (continuous_indepDelWeight_const D₁).mul continuous_const
  have hG_eq : ∀ {q₁ q₂ : ℝ}, 0 ≤ q₁ → q₁ ≤ 1 → 0 ≤ q₂ → q₂ ≤ 1 →
      G q₁ q₂ = ∑ D₁₂ : Finset (Fin (2 * m)),
        indepDelWeight (fun _ ↦ 1 - (1 - q₁) * (1 - q₂)) D₁₂ * f D₁₂ := by
    intro q₁ q₂ hq10 hq11 hq20 hq21
    dsimp only [G]
    have h1 := expect_pmfUnion
      (indepDelPMF (fun _ : Fin (2 * m) ↦ q₁) (fun _ ↦ hq10) (fun _ ↦ hq11))
      (indepDelPMF (fun _ : Fin (2 * m) ↦ q₂) (fun _ ↦ hq20) (fun _ ↦ hq21)) f
    simp only [indepDelPMF_toReal] at h1
    rw [← h1, pmfUnion_indepDelPMF]; simp only [indepDelPMF_toReal]
  have hG_nonneg : ∀ {q₁ q₂ : ℝ}, 0 ≤ q₁ → q₁ ≤ b → 0 ≤ q₂ → q₂ ≤ b → 0 ≤ G q₁ q₂ := by
    intro q₁ q₂ hq10 hq1b hq20 hq2b
    rw [hG_eq hq10 (hq1b.trans hb1) hq20 (hq2b.trans hb1)]
    exact Finset.sum_nonneg fun D _ ↦
      mul_nonneg (indepDelWeight_nonneg (fun _ ↦ by nlinarith [hq1b.trans hb1, hq2b.trans hb1])
        (fun _ ↦ by nlinarith [hq1b.trans hb1, hq2b.trans hb1]) D)
        (by dsimp only [f]; split_ifs <;> norm_num)
  let a₁ : ℝ := 247 / 1000
  let a₂ : ℝ := 2466 / 10000
  have ha₁_box : 0 ≤ a₁ ∧ a₁ ≤ b := by dsimp only [a₁, b]; norm_num
  have ha₂_box : 0 ≤ a₂ ∧ a₂ ≤ b := by dsimp only [a₂, b]; norm_num
  have hH_nonneg : ∀ q₁ ∈ Set.Icc (0 : ℝ) b, 0 ≤ H q₁ := fun q₁ hq₁ ↦
    mul_nonneg (inv_nonneg.mpr hb_pos.le) (intervalIntegral.integral_nonneg hb_pos.le fun q₂ hq₂ ↦
      hG_nonneg hq₁.1 hq₁.2 hq₂.1 hq₂.2)
  have hH_box : ∀ q₁ ∈ Set.Icc a₁ b, b⁻¹ * ((b - a₂) * (1 / 2)) ≤ H q₁ := by
    intro q₁ hq₁; dsimp only [H]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb_pos.le)
    have hGc : Continuous (fun q₂ : ℝ ↦ G q₁ q₂) := continuous_finset_sum_cx fun D₁ _ ↦
      continuous_const.mul (continuous_finset_sum_cx fun D₂ _ ↦
        (continuous_indepDelWeight_const D₂).mul continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hGc.intervalIntegrable 0 a₂) (hGc.intervalIntegrable a₂ b)]
    have hi1 : 0 ≤ ∫ q₂ in (0 : ℝ)..a₂, G q₁ q₂ := intervalIntegral.integral_nonneg ha₂_box.1
      fun q₂ hq₂ ↦ hG_nonneg (ha₁_box.1.trans hq₁.1) hq₁.2 hq₂.1 (hq₂.2.trans ha₂_box.2)
    have hi2 : (b - a₂) * (1 / 2) ≤ ∫ q₂ in a₂..b, G q₁ q₂ := by
      rw [show (b - a₂) * (1 / 2) = ∫ _ in a₂..b, (1 / 2 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]]
      refine intervalIntegral.integral_mono_on ha₂_box.2 (continuous_const.intervalIntegrable a₂ b)
        (hGc.intervalIntegrable a₂ b) fun q₂ hq₂ ↦ ?_
      rw [hG_eq (ha₁_box.1.trans hq₁.1) (hq₁.2.trans hb1)
        (ha₂_box.1.trans hq₂.1) (hq₂.2.trans hb1)]
      have hn1 : 0 ≤ 1 - q₁ := by linarith [hq₁.2.trans hb1]
      have hn2 : 0 ≤ 1 - q₂ := by linarith [hq₂.2.trans hb1]
      have hmul : (1 - q₁) * (1 - q₂) ≤ (1 - a₁) * (1 - a₂) :=
        mul_le_mul (by linarith [hq₁.1]) (by linarith [hq₂.1]) hn2 (by dsimp only [a₁]; norm_num)
      have hp_lo : 4326 / 10000 ≤ 1 - (1 - q₁) * (1 - q₂) := by
        dsimp only [a₁, a₂] at hmul; linarith
      have hge := indepDelPMF_card_inter_gt_ge_half hm he₂_lo he₂_hi hp_lo
        (by linarith [mul_nonneg hn1 hn2])
      simp only [indepDelPMF_toReal] at hge
      exact hge.trans_eq (Finset.sum_congr rfl fun D₁₂ _ ↦ by dsimp only [f]; split_ifs <;> ring)
    exact (by linarith : (b - a₂) * (1 / 2) ≤ 0 + (b - a₂) * (1 / 2)).trans (add_le_add hi1 hi2)
  rw [intervalIntegral.integral_congr fun q₁ _ ↦ (hH_eq q₁).symm,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable 0 a₁) (hH_cont.intervalIntegrable a₁ b)]
  have hi1 : 0 ≤ ∫ q₁ in (0 : ℝ)..a₁, H q₁ := intervalIntegral.integral_nonneg ha₁_box.1
    fun q₁ hq₁ ↦ hH_nonneg q₁ ⟨hq₁.1, hq₁.2.trans ha₁_box.2⟩
  have hi2 : (b - a₁) * (b⁻¹ * ((b - a₂) * (1 / 2))) ≤ ∫ q₁ in a₁..b, H q₁ := by
    rw [show (b - a₁) * (b⁻¹ * ((b - a₂) * (1 / 2))) =
      ∫ _ in a₁..b, b⁻¹ * ((b - a₂) * (1 / 2)) by rw [intervalIntegral.integral_const, smul_eq_mul]]
    exact intervalIntegral.integral_mono_on ha₁_box.2 (continuous_const.intervalIntegrable a₁ b)
      (hH_cont.intervalIntegrable a₁ b) hH_box
  have hbox_num : (1 / 272250 : ℝ) ≤ b⁻¹ * (0 + (b - a₁) * (b⁻¹ * ((b - a₂) * (1 / 2)))) := by
    dsimp only [b, a₁, a₂]; norm_num
  exact hbox_num.trans (mul_le_mul_of_nonneg_left (add_le_add hi1 hi2) (inv_nonneg.mpr hb_pos.le))

/-- **Proposition 5 Counterexample (`prop:total-error-bound`, `general-error.tex:22-27`)**:
for `δ = 99 / 100`, `L = 1`, `s = fun _ ↦ 2 * m`, `h = fun _ ↦ 1 / 4`, and every symbolic
`m ≥ 1000000`, the unguarded bound `Pr[m < D.card] ≤ exp(-(1 - δ)^2 * m)` fails strictly. -/
theorem genDelPMF_prob_card_gt_counterexample {m : ℕ} (hm : 1000000 ≤ m) :
    let δ : ℝ := 99 / 100
    let s : Fin 1 → ℕ := fun _ ↦ 2 * m
    let h : Fin 1 → ℝ := fun _ ↦ 1 / 4
    have hh0 : ∀ ℓ, 0 ≤ h ℓ := fun _ ↦ by norm_num
    have hsum : (∑ ℓ : Fin 1, h ℓ) ≤ 1 / 4 := by simp [h]
    have hδ0 : 0 ≤ δ := by norm_num
    have hδ1 : δ ≤ 1 := by norm_num
    Real.exp (-(1 - δ) ^ 2 * (m : ℝ)) <
      ∑ D : Finset (Fin (2 * m)),
        if m < D.card then (genDelPMF m 1 s h hh0 hsum δ hδ0 hδ1 D).toReal else 0 := by
  classical
  intro δ s h hh0 hsum hδ0 hδ1
  let K : ℕ := Nat.floor (δ * (m : ℝ) / 4)
  have hm_real : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hK_lt_add : 99 * (m : ℝ) / 400 < (K : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (δ * (m : ℝ) / 4)
    dsimp only [δ, K] at h ⊢
    linarith
  have hK_le : (K : ℝ) ≤ 99 * (m : ℝ) / 400 := by
    have h := Nat.floor_le (by positivity : 0 ≤ δ * (m : ℝ) / 4)
    dsimp only [δ, K] at h ⊢
    linarith
  have hK_le_m : K ≤ m := by
    have hle : (K : ℝ) ≤ (m : ℝ) := hK_le.trans (by linarith)
    exact_mod_cast hle
  let lo : ℕ := Nat.ceil ((247 / 1000 : ℝ) * (m : ℝ))
  have hlo_lt : (lo : ℝ) < (247 / 1000 : ℝ) * (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo_le : (247 / 1000 : ℝ) * (m : ℝ) ≤ (lo : ℝ) := Nat.le_ceil _
  let E : Finset (Fin (K + 1)) := Finset.univ.filter fun e₂ : Fin (K + 1) ↦ lo ≤ e₂.1
  have hE_card : E.card = K + 1 - lo := by
    refine (Finset.card_bij (fun e₂ _ ↦ e₂.1)
      (fun e₂ he₂ ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp he₂).2, e₂.2⟩)
      (fun _ _ _ _ he ↦ Fin.ext he)
      (fun y hy ↦ by
        rw [Finset.mem_Ico] at hy
        exact ⟨⟨y, hy.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩, rfl⟩)).trans
      (Nat.card_Ico lo (K + 1))
  have hE_ratio : (1 / 1000 : ℝ) ≤ (E.card : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    have hdiff_real : (K : ℝ) + 1 - (lo : ℝ) > (5 / 10000 : ℝ) * (m : ℝ) - 1 := by linarith
    have hlo_le_K1 : lo ≤ K + 1 := by
      have h1 : (lo : ℝ) ≤ (K : ℝ) + 1 := by linarith
      exact_mod_cast h1
    have hE_real : ((E.card : ℕ) : ℝ) = (K : ℝ) + 1 - (lo : ℝ) := by
      rw [hE_card, Nat.cast_sub hlo_le_K1, Nat.cast_add, Nat.cast_one]
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hK1_pos, hE_real]
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 99 * (m : ℝ) / 400 + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    nlinarith
  rw [prob_genDelPMF_eq_avg]
  have hterm : ∀ e₂ ∈ E, (1 / 272250 : ℝ) ≤ ∑ D₂ : Finset (Fin (2 * m)),
      if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card then
        (genDelStep12PMF m 1 s h hh0 hsum δ hδ0 hδ1 D₂).toReal
      else 0 := by
    intro e₂ he₂
    have he₂_lo_nat : lo ≤ e₂.1 := (Finset.mem_filter.mp he₂).2
    have he₂_lo : (247 / 1000 : ℝ) * (m : ℝ) ≤ (e₂.1 : ℝ) :=
      hlo_le.trans (by exact_mod_cast he₂_lo_nat)
    have he₂_hi : e₂.1 ≤ m := (Nat.lt_succ_iff.mp e₂.2).trans hK_le_m
    exact genDelStep12PMF_card_union_gt_ge hm he₂_lo he₂_hi hh0 hsum hδ0 hδ1
  have hsum_ge : (1 / 272250000 : ℝ) ≤ (((K + 1 : ℕ) : ℝ))⁻¹ * ∑ e₂ : Fin (K + 1),
      ∑ D₂ : Finset (Fin (2 * m)),
        if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card then
          (genDelStep12PMF m 1 s h hh0 hsum δ hδ0 hδ1 D₂).toReal
        else 0 := by
    have hE_sum : (∑ e₂ ∈ E, (1 / 272250 : ℝ)) ≤ ∑ e₂ ∈ E,
        ∑ D₂ : Finset (Fin (2 * m)),
          if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card then
            (genDelStep12PMF m 1 s h hh0 hsum δ hδ0 hδ1 D₂).toReal
          else 0 := Finset.sum_le_sum hterm
    have hsub2 : (E.card : ℝ) * (1 / 272250 : ℝ) ≤
        ∑ e₂ : Fin (K + 1), ∑ D₂ : Finset (Fin (2 * m)),
          if m < (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card then
            (genDelStep12PMF m 1 s h hh0 hsum δ hδ0 hδ1 D₂).toReal
          else 0 := by
      calc
        (E.card : ℝ) * (1 / 272250 : ℝ) = ∑ _e₂ ∈ E, (1 / 272250 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e₂ ∈ E, _ := hE_sum
        _ ≤ ∑ e₂ : Fin (K + 1), _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) ?_
          intro e₂ _ _
          exact Finset.sum_nonneg fun D₂ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    calc
      (1 / 272250000 : ℝ) = (1 / 1000 : ℝ) * (1 / 272250 : ℝ) := by norm_num
      _ ≤ ((E.card : ℝ) / ((K + 1 : ℕ) : ℝ)) * (1 / 272250 : ℝ) :=
          mul_le_mul_of_nonneg_right hE_ratio (by norm_num)
      _ = (((K + 1 : ℕ) : ℝ))⁻¹ * ((E.card : ℝ) * (1 / 272250 : ℝ)) := by ring
      _ ≤ (((K + 1 : ℕ) : ℝ))⁻¹ * _ := mul_le_mul_of_nonneg_left hsub2 (inv_nonneg.mpr hK1_pos.le)
  have hexp_lt : Real.exp (-(1 - δ) ^ 2 * (m : ℝ)) < 1 / 272250000 := by
    have hexp_arg : -(1 - δ) ^ 2 * (m : ℝ) ≤ -100 := by
      dsimp only [δ]
      nlinarith
    have hexp_mono : Real.exp (-(1 - δ) ^ 2 * (m : ℝ)) ≤ Real.exp (-100) :=
      Real.exp_le_exp.mpr hexp_arg
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow_le : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      calc
        (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h2_le_exp 100
        _ = Real.exp ((100 : ℕ) * 1) := (Real.exp_nat_mul 1 100).symm
        _ = Real.exp 100 := by norm_num
    have h2_30_lt : (272250000 : ℝ) < (2 : ℝ) ^ 100 := by
      have h1 : (272250000 : ℝ) < (2 : ℝ) ^ 30 := by norm_num
      have h2 : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 30 ≤ 100)
      exact lt_of_lt_of_le h1 h2
    have hexp100_inv : Real.exp (-100) < 1 / 272250000 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le h2_30_lt hpow_le)
    exact lt_of_le_of_lt hexp_mono hexp100_inv
  exact lt_of_lt_of_le hexp_lt hsum_ge

/-- Concrete specialization of `genDelPMF_prob_card_gt_counterexample` at `m = 1000000`. -/
theorem genDelPMF_prob_card_gt_counterexample_million :
    ∃ m : ℕ, m = 1000000 ∧
      let δ : ℝ := 99 / 100
      let s : Fin 1 → ℕ := fun _ ↦ 2 * m
      let h : Fin 1 → ℝ := fun _ ↦ 1 / 4
      have hh0 : ∀ ℓ, 0 ≤ h ℓ := fun _ ↦ by norm_num
      have hsum : (∑ ℓ : Fin 1, h ℓ) ≤ 1 / 4 := by simp [h]
      have hδ0 : 0 ≤ δ := by norm_num
      have hδ1 : δ ≤ 1 := by norm_num
      Real.exp (-(1 - δ) ^ 2 * (m : ℝ)) <
        ∑ D : Finset (Fin (2 * m)),
          if m < D.card then (genDelPMF m 1 s h hh0 hsum δ hδ0 hδ1 D).toReal else 0 :=
  ⟨1000000, rfl, genDelPMF_prob_card_gt_counterexample le_rfl⟩

/-! ### Part 2: Non-Injective LCC Counterexample (`def:InsdelLCC` + `thm:LCCtoLDCreduction`) -/

/-- The constant all-`false` binary code `constZeroCode k : (Fin k → Bool) → (Fin 1 → Bool)`. -/
def constZeroCode (k : ℕ) : (Fin k → Bool) → (Fin 1 → Bool) :=
  fun _ _ ↦ false

theorem constZeroCode_def (k : ℕ) :
    constZeroCode k = fun _ _ ↦ false := by
  rfl

@[simp, grind =]
theorem constZeroCode_apply (k : ℕ) (x : Fin k → Bool) (i : Fin 1) :
    constZeroCode k x i = false := by
  rfl

/-- `constZeroCode k` is a non-adaptive `(q, δ, 1 / 2)`-insdel LCC for all `q, k : ℕ` and
`δ : ℝ`: the `0`-query decoder always outputs `false`, succeeding with probability `1`. -/
theorem isNonAdaptiveInsdelLCC_constZeroCode (q k : ℕ) (δ : ℝ) :
    IsNonAdaptiveInsdelLCC q δ (1 / 2) (constZeroCode k) := by
  rw [isNonAdaptiveInsdelLCC_def]
  let rule (m' : ℕ) : NonAdaptiveRule Bool Bool m' q := ⟨∅, by simp, fun _ ↦ false⟩
  refine ⟨fun m' _ ↦ PMF.pure (rule m'), fun x {m'} y _ i ↦ ?_⟩
  rw [constZeroCode_apply, nonAdaptiveDecProb_def, pmfEventProb_eq_toReal_tsum]
  have hts : (∑' r : NonAdaptiveRule Bool Bool m' q,
      if r.eval y = false then PMF.pure (rule m') r else 0) = 1 := by
    rw [tsum_eq_single (rule m')]
    · rw [NonAdaptiveRule.eval_def]
      simp [rule]
    · intro r hr
      simp [PMF.pure_apply, hr]
  rw [hts, ENNReal.toReal_one]
  norm_num

/-- `constZeroCode k` is an adaptive `(q, δ, 1 / 2)`-insdel LCC for all `q, k : ℕ` and `δ : ℝ`. -/
theorem isInsdelLCC_constZeroCode (q k : ℕ) (δ : ℝ) :
    IsInsdelLCC q δ (1 / 2) (constZeroCode k) :=
  (isNonAdaptiveInsdelLCC_constZeroCode q k δ).isInsdelLCC

/-- **Non-Injective LCC Counterexample**
(`def:InsdelLCC`, `thm:LCCtoLDCreduction`, `intro.tex:169-191`):
for any constant `c₀ > 0` and any `0 < δ < 1`, there exists `k ≥ 1` such that `constZeroCode k`
satisfies `IsNonAdaptiveInsdelLCC q δ (1 / 2) (constZeroCode k)` for every `q`, yet no code
`C' : (Fin k' → Bool) → (Fin 1 → Bool)` with `k' ≥ c₀ * (k / Real.log (1 / δ))` can be a
`(q', δ, 1 / 2)`-insdel LDC for any `q'`. -/
theorem not_exists_ldc_linear_rate_of_constZeroCode {c₀ δ : ℝ} (hc₀ : 0 < c₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ q : ℕ, IsNonAdaptiveInsdelLCC q δ (1 / 2) (constZeroCode k)) ∧
      ¬ ∃ (q' k' : ℕ) (C' : (Fin k' → Bool) → (Fin 1 → Bool)),
        c₀ * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ) ∧ IsInsdelLDC q' δ (1 / 2) C' := by
  have hinv_gt : (1 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos hinv_gt
  let k : ℕ := Nat.ceil (2 * Real.log (1 / δ) / c₀) + 1
  refine ⟨k, Nat.le_add_left 1 _, fun q ↦ isNonAdaptiveInsdelLCC_constZeroCode q k δ, ?_⟩
  rintro ⟨q', k', C', hk'_ge, hC'⟩
  have hk'_le : k' ≤ 1 := hC'.le_length hδ0.le (by norm_num)
  have hk'_real_le : (k' : ℝ) ≤ 1 := by exact_mod_cast hk'_le
  have hk_gt : 2 * Real.log (1 / δ) / c₀ < (k : ℝ) := by
    have hceil : 2 * Real.log (1 / δ) / c₀ ≤ (Nat.ceil (2 * Real.log (1 / δ) / c₀) : ℝ) :=
      Nat.le_ceil _
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hk'_gt_two : (2 : ℝ) < c₀ * ((k : ℝ) / Real.log (1 / δ)) := by
    have hmul : 2 * Real.log (1 / δ) < c₀ * (k : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hk_gt hc₀
      have heq : c₀ * (2 * Real.log (1 / δ) / c₀) = 2 * Real.log (1 / δ) := by
        field_simp [hc₀.ne']
      linarith
    calc
      (2 : ℝ) = (2 * Real.log (1 / δ)) / Real.log (1 / δ) := by field_simp [hlog_pos.ne']
      _ < (c₀ * (k : ℝ)) / Real.log (1 / δ) := div_lt_div_of_pos_right hmul hlog_pos
      _ = c₀ * ((k : ℝ) / Real.log (1 / δ)) := by ring
  linarith

/-! ### Part 3: Intended-Domain Non-Vacuity Witnesses (`repCode`) -/

/-- Binary 2-bit repetition code with block length `B = 8` (`n = 2`, `m = 16`): repeats `x 0` on
coordinates `0..7` and `x 1` on coordinates `8..15`. -/
def repCode (x : Fin 2 → Bool) : Fin 16 → Bool :=
  fun j ↦ x ⟨j.1 / 8, by omega⟩

theorem repCode_def (x : Fin 2 → Bool) :
    repCode x = fun j ↦ x ⟨j.1 / 8, by omega⟩ := by
  rfl

@[simp, grind =]
theorem repCode_apply (x : Fin 2 → Bool) (j : Fin 16) :
    repCode x j = x ⟨j.1 / 8, by omega⟩ := by
  rfl

theorem repCode_injective : Function.Injective repCode := by
  intro x₁ x₂ h
  ext i
  fin_cases i
  · exact congrFun h ⟨0, by decide⟩
  · exact congrFun h ⟨8, by decide⟩

theorem isLinearEncoding_repCode : IsLinearEncoding repCode := by
  rw [isLinearEncoding_def]
  refine ⟨{ toFun := fun v j ↦ v ⟨j.1 / 8, by omega⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }, fun x ↦ ?_⟩
  ext j
  simp [vecToZMod2_apply, repCode_apply]

private theorem singleInsdelStep_length_ne {α : Type*} :
    ∀ {u v : List α}, SingleInsdelStep u v → u.length ≠ v.length
  | _ :: _, _, .delete _ _ => by simp
  | _, _, .insert _ _ => by simp
  | _ :: _, _ :: _, .cons _ h => by
    intro heq
    simp only [List.length_cons, Nat.succ.injEq] at heq
    exact singleInsdelStep_length_ne h heq

private theorem singleInsdelStep_delete_idx_map {α : Type*} :
    ∀ {u v : List α}, SingleInsdelStep u v → v.length + 1 = u.length →
      ∀ j : ℕ, j < v.length →
        ∃ k : ℕ, k < u.length ∧ v[j]? = u[k]? ∧ (k = j ∨ k = j + 1)
  | _ :: u, _, .delete _ _, _, j, hj =>
      ⟨j + 1, Nat.succ_lt_succ hj, by simp, Or.inr rfl⟩
  | u, _, .insert _ _, hlen, _, _ => by
      simp only [List.length_cons] at hlen
      omega
  | _ :: _, _ :: _, .cons _ _, _, 0, _ =>
      ⟨0, Nat.succ_pos _, by simp, Or.inl rfl⟩
  | _ :: u, _ :: v, .cons _ h, hlen, j + 1, hj => by
      simp only [List.length_cons] at hlen hj
      obtain ⟨k, hk, heq, hkj⟩ :=
        singleInsdelStep_delete_idx_map h (by omega) j (Nat.lt_of_succ_lt_succ hj)
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
      · simpa using heq
      · rcases hkj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem singleInsdelStep_insert_idx_map {α : Type*} :
    ∀ {u v : List α}, SingleInsdelStep u v → v.length = u.length + 1 →
      ∃ p : ℕ, ∀ j : ℕ, j < v.length → j ≠ p →
        ∃ k : ℕ, k < u.length ∧ v[j]? = u[k]? ∧ (k = j ∨ k + 1 = j)
  | _ :: _, _, .delete _ _, hlen => by
      simp only [List.length_cons] at hlen
      omega
  | u, _, .insert _ _, _ =>
      ⟨0, fun j hj hne ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp only [List.length_cons] at hj
        exact ⟨k, Nat.lt_of_succ_lt_succ hj, by simp, Or.inr rfl⟩⟩
  | _ :: u, _ :: v, .cons _ h, hlen => by
      simp only [List.length_cons] at hlen
      obtain ⟨p, hp⟩ := singleInsdelStep_insert_idx_map h (by omega)
      refine ⟨p + 1, fun j hj hne ↦ ?_⟩
      cases j with
      | zero => exact ⟨0, Nat.succ_pos _, by simp, Or.inl rfl⟩
      | succ j =>
        simp only [List.length_cons] at hj
        obtain ⟨k, hk, heq, hkj⟩ := hp j (Nat.lt_of_succ_lt_succ hj) (by omega)
        refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
        · simpa using heq
        · rcases hkj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem insdelDist_le_one_witness {α : Type*} [DecidableEq α] {u v : List α}
    (h : insdelDist u v ≤ 1) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 ∧
      ∃ p : ℕ, ∀ j : ℕ, j < v.length → j ≠ p →
        ∃ k : ℕ, k < u.length ∧ v[j]? = u[k]? ∧ k ≤ j + 1 ∧ j ≤ k + 1 := by
  have hseq := hasInsdelSeq_insdelDist u v
  have hlen := hseq.length_sub_le
  refine ⟨by omega, by omega, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hd0 | hd1
  · rw [hd0, hasInsdelSeq_zero_iff] at hseq
    rw [← hseq]
    exact ⟨u.length, fun j hj _ ↦ ⟨j, hj, rfl, by omega, by omega⟩⟩
  · rw [hd1, hasInsdelSeq_succ_iff] at hseq
    rcases hseq with ⟨w, hstep, hw⟩
    rw [hasInsdelSeq_zero_iff] at hw
    rw [hw] at hstep
    have hstep_len := hstep.length_sub_le
    rcases Nat.lt_trichotomy v.length u.length with hlt | heq | hgt
    · have hlen_del : v.length + 1 = u.length := by omega
      refine ⟨v.length, fun j hj _ ↦ ?_⟩
      obtain ⟨k, hk, heq, hkj⟩ := singleInsdelStep_delete_idx_map hstep hlen_del j hj
      exact ⟨k, hk, heq, by omega, by omega⟩
    · exact False.elim (singleInsdelStep_length_ne hstep heq.symm)
    · have hlen_ins : v.length = u.length + 1 := by omega
      obtain ⟨p, hp⟩ := singleInsdelStep_insert_idx_map hstep hlen_ins
      refine ⟨p, fun j hj hne ↦ ?_⟩
      obtain ⟨k, hk, heq, hkj⟩ := hp j hj hne
      exact ⟨k, hk, heq, by omega, by omega⟩

/-- Randomized 1-query non-adaptive decoder for `repCode`: queries a uniformly random interior
index in `{1, ..., 6}` (for `i = 0`) or `{9, ..., 14}` (for `i = 1`) whenever `15 ≤ m'`. -/
noncomputable def repDecoder : NonAdaptiveDecoder Bool Bool 2 1 :=
  fun m' i ↦
    if _hm' : 15 ≤ m' then
      let offset : ℕ := if i.1 = 0 then 1 else 9
      (uniformFintype (Fin 6)).map fun r : Fin 6 ↦
        let idx : Fin m' := ⟨offset + r.1, by
          dsimp only [offset]
          split_ifs <;> omega⟩
        NonAdaptiveRule.mk {idx} (by simp) fun v ↦ v ⟨idx, Finset.mem_singleton_self idx⟩
    else
      PMF.pure (NonAdaptiveRule.mk ∅ (by simp) fun _ ↦ false)

private theorem repDecoder_correct (x : Fin 2 → Bool) {m' : ℕ} (y : Fin m' → Bool)
    (hy : (insdelDist (List.ofFn (repCode x)) (List.ofFn y) : ℝ) ≤
      (1 / 32 : ℝ) * (2 * (16 : ℝ)))
    (i : Fin 2) :
    (1 / 2 + 1 / 3 : ℝ) ≤ nonAdaptiveDecProb (repDecoder m' i) y (x i) := by
  have hdist : insdelDist (List.ofFn (repCode x)) (List.ofFn y) ≤ 1 := by
    have hcast : ((insdelDist (List.ofFn (repCode x)) (List.ofFn y) : ℕ) : ℝ) ≤
        (1 : ℝ) := by linarith
    exact_mod_cast hcast
  obtain ⟨h16_le, _, p, hp⟩ := insdelDist_le_one_witness hdist
  rw [List.length_ofFn, List.length_ofFn] at h16_le
  have hm' : 15 ≤ m' := by omega
  let offset : ℕ := if i.1 = 0 then 1 else 9
  let idx (r : Fin 6) : Fin m' := ⟨offset + r.1, by dsimp only [offset]; split_ifs <;> omega⟩
  let rule (r : Fin 6) : NonAdaptiveRule Bool Bool m' 1 :=
    NonAdaptiveRule.mk {idx r} (by simp) fun v ↦ v ⟨idx r, Finset.mem_singleton_self (idx r)⟩
  have hdec_eq : repDecoder m' i = (uniformFintype (Fin 6)).map rule := by
    dsimp only [repDecoder]
    simp only [hm', ↓reduceDIte]
    rfl
  rw [hdec_eq, nonAdaptiveDecProb_def, pmfEventProb_map, pmfEventProb_eq_toReal_tsum, tsum_fintype,
    ENNReal.toReal_sum (fun r _ ↦ by
      split_ifs <;> [exact (uniformFintype _).apply_ne_top r; exact ENNReal.zero_ne_top])]
  have hterm_eq : ∀ r : Fin 6,
      (if (rule r).eval y = x i then uniformFintype (Fin 6) r else 0).toReal =
        if y (idx r) = x i then (1 / 6 : ℝ) else 0 := by
    intro r
    have heval : (rule r).eval y = y (idx r) := by
      dsimp only [rule]
      rw [NonAdaptiveRule.eval_mk]
    rw [heval]
    by_cases h : y (idx r) = x i
    · simp [h, Fintype.card_fin]
    · simp [h]
  simp_rw [hterm_eq]
  have hmatch : ∀ r : Fin 6, (idx r).1 ≠ p → y (idx r) = x i := by
    intro r hrp
    have hlt : (idx r).1 < (List.ofFn y).length := by rw [List.length_ofFn]; exact (idx r).2
    obtain ⟨k, hk, heq, hk_lo, hk_hi⟩ := hp (idx r).1 hlt hrp
    rw [List.length_ofFn] at hk
    have hget_y : (List.ofFn y)[(idx r).1]? = some (y (idx r)) := by
      rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
    have hget_c : (List.ofFn (repCode x))[k]? = some (repCode x ⟨k, hk⟩) := by
      have hk' : k < (List.ofFn (repCode x)).length := by rw [List.length_ofFn]; exact hk
      rw [List.getElem?_eq_getElem hk', List.getElem_ofFn]
    rw [hget_y, hget_c] at heq
    have hyk : y (idx r) = repCode x ⟨k, hk⟩ := Option.some.inj heq
    rw [hyk, repCode_apply]
    congr 1
    ext
    dsimp only [idx, offset] at hk_lo hk_hi ⊢
    fin_cases i
    · rw [show (if (0 : ℕ) = 0 then 1 else 9) = 1 from rfl] at hk_lo hk_hi
      change k / 8 = 0
      omega
    · rw [show (if (1 : ℕ) = 0 then 1 else 9) = 9 from rfl] at hk_lo hk_hi
      change k / 8 = 1
      omega
  have hsum_ge : (5 / 6 : ℝ) ≤ ∑ r : Fin 6, if y (idx r) = x i then (1 / 6 : ℝ) else 0 := by
    by_cases hex : ∃ r₀ : Fin 6, (idx r₀).1 = p
    · rcases hex with ⟨r₀, hr₀⟩
      rw [← Finset.add_sum_erase Finset.univ
        (fun r : Fin 6 ↦ if y (idx r) = x i then (1 / 6 : ℝ) else 0) (Finset.mem_univ r₀)]
      have hr₀_nn : (0 : ℝ) ≤ if y (idx r₀) = x i then (1 / 6 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have hrest : (∑ r ∈ Finset.univ.erase r₀, if y (idx r) = x i then (1 / 6 : ℝ) else 0) =
          5 / 6 := by
        have hconst : ∀ r ∈ Finset.univ.erase r₀,
            (if y (idx r) = x i then (1 / 6 : ℝ) else 0) = 1 / 6 := by
          intro r hr
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          have hval_ne : (idx r).1 ≠ p := by
            intro heq
            apply hne
            ext
            dsimp only [idx] at heq hr₀
            omega
          simp [hmatch r hval_ne]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
      linarith
    · push Not at hex
      have hconst : ∀ r : Fin 6, (if y (idx r) = x i then (1 / 6 : ℝ) else 0) = 1 / 6 := by
        intro r
        simp [hmatch r (hex r)]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
  linarith

private theorem isNonAdaptiveInsdelLDC_mono_query {q₁ q₂ n m : ℕ} {δ ε : ℝ} {α : Type*}
    [DecidableEq α] {C : (Fin n → Bool) → (Fin m → α)} (hq : q₁ ≤ q₂)
    (h : IsNonAdaptiveInsdelLDC q₁ δ ε C) :
    IsNonAdaptiveInsdelLDC q₂ δ ε C := by
  rw [isNonAdaptiveInsdelLDC_def] at h ⊢
  obtain ⟨Dec, hDec⟩ := h
  let lift (m' : ℕ) (r : NonAdaptiveRule α Bool m' q₁) : NonAdaptiveRule α Bool m' q₂ :=
    ⟨r.queries, r.card_le.trans hq, r.combine⟩
  refine ⟨fun m' i ↦ (Dec m' i).map (lift m'), fun x {m'} y hy i ↦ ?_⟩
  rw [nonAdaptiveDecProb_def, pmfEventProb_map]
  have heval : (fun r : NonAdaptiveRule α Bool m' q₁ ↦ (lift m' r).eval y) =
      fun r ↦ r.eval y := by
    funext r
    rw [NonAdaptiveRule.eval_def, NonAdaptiveRule.eval_def]
  rw [heval, ← nonAdaptiveDecProb_def]
  exact hDec x y hy i

/-- `repCode` is a non-adaptive `(1, 1 / 32, 1 / 3)`-insdel LDC (`n = 2`, `m = 16`). -/
theorem isNonAdaptiveInsdelLDC_repCode_one :
    IsNonAdaptiveInsdelLDC 1 (1 / 32) (1 / 3) repCode :=
  (isNonAdaptiveInsdelLDC_def 1 (1 / 32) (1 / 3) repCode).mpr
    ⟨repDecoder, fun x {_} y hy i ↦ repDecoder_correct x y hy i⟩

/-- `repCode` is a non-adaptive `(2, 1 / 32, 1 / 3)`-insdel LDC (`n = 2`, `m = 16`). -/
theorem isNonAdaptiveInsdelLDC_repCode_two :
    IsNonAdaptiveInsdelLDC 2 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLDC_mono_query (by decide) isNonAdaptiveInsdelLDC_repCode_one

/-- `repCode` is a non-adaptive `(3, 1 / 32, 1 / 3)`-insdel LDC (`n = 2`, `m = 16`). -/
theorem isNonAdaptiveInsdelLDC_repCode_three :
    IsNonAdaptiveInsdelLDC 3 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLDC_mono_query (by decide) isNonAdaptiveInsdelLDC_repCode_one

/-- `repCode` is an adaptive `(1, 1 / 32, 1 / 3)`-insdel LDC. -/
theorem isInsdelLDC_repCode_one : IsInsdelLDC 1 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLDC_repCode_one.isInsdelLDC

/-- `repCode` is an adaptive `(2, 1 / 32, 1 / 3)`-insdel LDC. -/
theorem isInsdelLDC_repCode_two : IsInsdelLDC 2 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLDC_repCode_two.isInsdelLDC

/-- `repCode` is an adaptive `(3, 1 / 32, 1 / 3)`-insdel LDC. -/
theorem isInsdelLDC_repCode_three : IsInsdelLDC 3 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLDC_repCode_three.isInsdelLDC

/-- `repCode` is a non-adaptive `(1, 1 / 32, 1 / 3)`-insdel LCC (`n = 2`, `m = 16`). -/
theorem isNonAdaptiveInsdelLCC_repCode :
    IsNonAdaptiveInsdelLCC 1 (1 / 32) (1 / 3) repCode := by
  rw [isNonAdaptiveInsdelLCC_def]
  refine ⟨fun m' j ↦ repDecoder m' ⟨j.1 / 8, by omega⟩, fun x {m'} y hy j ↦ ?_⟩
  rw [repCode_apply]
  exact repDecoder_correct x y hy ⟨j.1 / 8, by omega⟩

/-- `repCode` is an adaptive `(1, 1 / 32, 1 / 3)`-insdel LCC. -/
theorem isInsdelLCC_repCode : IsInsdelLCC 1 (1 / 32) (1 / 3) repCode :=
  isNonAdaptiveInsdelLCC_repCode.isInsdelLCC

/-- Non-adaptive private-key insdel LDC scheme obtained by wrapping `repCode` with a trivial key
`Unit`. -/
noncomputable def repPrivKeyScheme : NonAdaptivePrivKeyScheme Unit Bool 2 16 1 where
  keyDist := PMF.pure ()
  enc _ := repCode
  dec _ := repDecoder

theorem repPrivKeyScheme_keyDist : repPrivKeyScheme.keyDist = PMF.pure () := by rfl

theorem repPrivKeyScheme_enc (r : Unit) : repPrivKeyScheme.enc r = repCode := by rfl

theorem repPrivKeyScheme_dec (r : Unit) : repPrivKeyScheme.dec r = repDecoder := by rfl

/-- `repPrivKeyScheme` achieves quantitative private-key `(1, 1 / 32, 1 / 3)`-insdel LDC
security with fooling probability `μ_err = 0`. -/
theorem isNonAdaptivePrivKeyInsdelLDCAtError_repPrivKeyScheme :
    IsNonAdaptivePrivKeyInsdelLDCAtError repPrivKeyScheme (1 / 32) (1 / 3) 0 := by
  classical
  rw [isNonAdaptivePrivKeyInsdelLDCAtError_def, isPrivKeyInsdelLDCAtError_def]
  intro A x
  rw [privKeyFoolProb_def]
  rw [repPrivKeyScheme.toPrivKeyScheme_keyDist, repPrivKeyScheme_keyDist, PMF.pure_bind,
    repPrivKeyScheme.toPrivKeyScheme_enc, repPrivKeyScheme_enc]
  have hnot : ∀ w : Σ m' : ℕ, Fin m' → Bool,
      ¬ IsFoolingWord repPrivKeyScheme.toPrivKeyScheme (1 / 32) (1 / 3) x () w := by
    intro ⟨m', y⟩ hfool
    rw [isFoolingWord_def] at hfool
    rcases hfool with ⟨hd, i, hbad⟩
    rw [repPrivKeyScheme.toPrivKeyScheme_enc, repPrivKeyScheme_enc] at hd
    rw [repPrivKeyScheme.toPrivKeyScheme_dec, repPrivKeyScheme_dec, treeDecProb_toAdaptive] at hbad
    exact (not_lt_of_ge (repDecoder_correct x y hd i)) hbad
  have hmap : ((A x (repCode x)).map fun w ↦
      decide (IsFoolingWord repPrivKeyScheme.toPrivKeyScheme (1 / 32) (1 / 3) x () w)) true =
      0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro w
    rw [decide_eq_false (hnot w)]
    simp
  rw [hmap, ENNReal.toReal_zero]

/-- Adaptive private-key `(1, 1 / 32, 1 / 3)`-insdel LDC security for
`repPrivKeyScheme.toPrivKeyScheme` at `μ_err = 0`. -/
theorem isPrivKeyInsdelLDCAtError_repPrivKeyScheme :
    IsPrivKeyInsdelLDCAtError repPrivKeyScheme.toPrivKeyScheme (1 / 32) (1 / 3) 0 :=
  (isNonAdaptivePrivKeyInsdelLDCAtError_def _ _ _ _).mp
    isNonAdaptivePrivKeyInsdelLDCAtError_repPrivKeyScheme

/-- `repCode` is a non-adaptive `(1, 1 / 3)`-channel LDC on average for the noiseless identity
channel `fun s ↦ PMF.pure s`. -/
theorem isNonAdaptiveChannelLDCOnAverage_repCode :
    IsNonAdaptiveChannelLDCOnAverage 1 (1 / 3) (fun s : Fin 16 → Bool ↦ PMF.pure s) repCode := by
  rw [isNonAdaptiveChannelLDCOnAverage_def]
  refine ⟨repDecoder, fun i ↦ ?_⟩
  have hterm : ∀ x : Fin 2 → Bool,
      (∑ y : Fin 16 → Bool,
        (PMF.pure (repCode x) y).toReal * nonAdaptiveDecProb (repDecoder 16 i) y (x i)) ≥
        1 / 2 + 1 / 3 := by
    intro x
    rw [Finset.sum_eq_single (repCode x)]
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
      have hd0 : (insdelDist (List.ofFn (repCode x)) (List.ofFn (repCode x)) : ℝ) ≤
          (1 / 32 : ℝ) * (2 * (16 : ℝ)) := by
        rw [insdelDist_self, Nat.cast_zero]
        norm_num
      exact repDecoder_correct x (repCode x) hd0 i
    · intro y _ hne
      simp [PMF.pure_apply, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ (repCode x)))
  calc
    ((2 : ℝ) ^ 2)⁻¹ *
        ∑ x : Fin 2 → Bool, ∑ y : Fin 16 → Bool,
          (PMF.pure (repCode x) y).toReal * nonAdaptiveDecProb (repDecoder 16 i) y (x i)
      ≥ ((2 : ℝ) ^ 2)⁻¹ * ∑ _x : Fin 2 → Bool, (1 / 2 + 1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x) (by norm_num)
    _ = 1 / 2 + 1 / 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        norm_num

/-- `repCode` is an adaptive `(1, 1 / 3)`-channel LDC on average for the noiseless identity
channel. -/
theorem isChannelLDCOnAverage_repCode :
    IsChannelLDCOnAverage 1 (1 / 3) (fun s : Fin 16 → Bool ↦ PMF.pure s) repCode :=
  isNonAdaptiveChannelLDCOnAverage_repCode.isChannelLDCOnAverage

end Papers.arxiv_2111_01060
