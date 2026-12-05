module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.MeanFieldFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Partial-Derivative Sensitivity Bounds for the Mean-Field Flow (Lemma E.1)

Formalization of **Lemma E.1** (`\label{lemma:properties_phi}`, Appendix E.1, `draft.tex:1250–1525`)
of Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms via the two-stage
Grönwall argument at orders $m = 1, 2, 3, 4$.

## Main declarations

* `gronwall_le_of_le_integral`: continuous scalar integral Grönwall inequality on `[0, T]`.
* `phiDerivConst1`..`phiDerivConst4`: population-size-independent sensitivity constants.
* `HeterogeneousPopulation.sum_abs_coordPartial_meanFieldFlow_le`..`4_le` and pointwise
  `HeterogeneousPopulation.abs_coordPartial*_meanFieldFlow_le`: unified `interactionWeight`
  sensitivity bounds of orders 1–4.
* `HeterogeneousPopulation.properties_phi_a1`..`a4` and `properties_phi_b1`..`b4`: all eight
  explicit cases `(a.1)–(a.4)` and `(b.1)–(b.4)` of Lemma E.1.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Integral Grönwall Lemma and Drift-Kernel Contraction Estimates -/

/-- Continuous scalar integral Grönwall lemma on `[0, T]` (Appendix E.1). -/
theorem gronwall_le_of_le_integral {u : ℝ → ℝ} {T A B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_le : ∀ t ∈ Icc 0 T, u t ≤ A + B * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ A * Real.exp (B * t) := by
  let uExt := fun r ↦ u (projIcc 0 T hT r)
  have huExt : Continuous uExt := hu_cont.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := hT))) fun r ↦ (projIcc 0 T hT r).2
  let J := fun r ↦ A + B * ∫ s in (0 : ℝ)..r, uExt s
  let W := fun r ↦ J r * Real.exp (-(B * r))
  have hJ : ∀ r, HasDerivAt J (B * uExt r) r := fun r ↦
    ((huExt.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul B).const_add A
  have hW : ∀ r, HasDerivAt W (B * (uExt r - J r) * Real.exp (-(B * r))) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(B * s)) (-B) r := by
      simpa using ((hasDerivAt_id' r).const_mul B).fun_neg
    convert (hJ r).fun_mul hlin.exp using 1; ring
  have hJ_eq : ∀ r ∈ Icc 0 T, J r = A + B * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    dsimp only [J, uExt]; congr 2
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hr hs)]
  have hAnti : AntitoneOn W (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun r _ ↦ (hW r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hW r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
      have hrm := interior_subset hr; rw [(hW r).deriv]
      have hd : uExt r - J r ≤ 0 := by
        dsimp only [uExt]; rw [projIcc_of_mem hT hrm, hJ_eq r hrm]
        exact sub_nonpos.mpr (hu_le r hrm)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB hd) (exp_pos _).le
  intro t ht
  have hm := mul_le_mul_of_nonneg_right
    (by simpa [W, J] using hAnti ⟨le_rfl, hT⟩ ht ht.1 : W t ≤ A) (exp_pos (B * t)).le
  dsimp only [W] at hm
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
  exact (hu_le t ht).trans ((hJ_eq t ht).symm ▸ hm)

private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun r ↦ ∑ a ∈ s, f a r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a u ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self _ _)).fun_add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem sum_abs_le_sum_abs_zero_add_integral {ι : Type*} (s : Finset ι)
    {g g' : ι → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg_cont : ∀ a ∈ s, Continuous (g' a))
    (hg_deriv : ∀ a ∈ s, ∀ r ∈ Icc 0 t, HasDerivAt (g a) (g' a r) r) :
    ∑ a ∈ s, |g a t| ≤ (∑ a ∈ s, |g a 0|) + ∫ r in (0 : ℝ)..t, ∑ a ∈ s, |g' a r| := by
  classical
  have hint_sum : ∀ u : Finset ι, (∀ a ∈ u, Continuous (g' a)) →
      ∫ r in (0 : ℝ)..t, ∑ a ∈ u, |g' a r| = ∑ a ∈ u, ∫ r in (0 : ℝ)..t, |g' a r| := by
    intro u; induction u using Finset.induction with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hcu; simp only [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add ((hcu a (Finset.mem_insert_self _ _)).abs.intervalIntegrable
        0 t) ((continuous_finset_sum_real u fun b hb ↦
          (hcu b (Finset.mem_insert_of_mem hb)).abs).intervalIntegrable 0 t),
        ih fun b hb ↦ hcu b (Finset.mem_insert_of_mem hb)]
  rw [hint_sum s hg_cont, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hftc : g a t - g a 0 = ∫ r in (0 : ℝ)..t, g' a r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hg_deriv a ha r (by rwa [uIcc_of_le ht] at hr))
      ((hg_cont a ha).intervalIntegrable 0 t)).symm
  exact (by simpa [add_sub_cancel] using abs_add_le (g a 0) (g a t - g a 0) :
    |g a t| ≤ |g a 0| + |g a t - g a 0|).trans
    (hftc ▸ add_le_add_right (intervalIntegral.abs_integral_le_integral_abs ht) _)

private theorem sum_abs_drift1_mul_le {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k : Fin n) (s₀ : S) {y : Fin n × S → ℝ} (hy : y ∈ simplexHull n S)
    (D : Fin n × S → ℝ) :
    ∑ u, |coordPartial u (fun z ↦ M.drift z (k, s₀)) y * D u| ≤
      driftDerivConst S dMax rBar 1 * ∑ u, interactionWeight k u.1 * |D u| := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (M.abs_coordPartial_drift_le hM hrBar k s₀ u hy) (abs_nonneg _)

private theorem sum_object_interactionWeight_mul_le {n : ℕ} {S : Type*} [Fintype S]
    (D : Fin n × S → ℝ) :
    ∑ k : Fin n, ∑ u : Fin n × S, interactionWeight k u.1 * |D u| ≤
      2 * ∑ s' : S, ∑ k₁ : Fin n, |D (k₁, s')| := by
  calc ∑ k : Fin n, ∑ u : Fin n × S, interactionWeight k u.1 * |D u|
      = ∑ u : Fin n × S, (∑ k : Fin n, interactionWeight k u.1) * |D u| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ u : Fin n × S, 2 * |D u| := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (sum_interactionWeight_left_le_two u.1) (abs_nonneg _)
    _ = 2 * ∑ s' : S, ∑ k₁ : Fin n, |D (k₁, s')| := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

private theorem sum_interactionWeight_split_le {n : ℕ} {S : Type*} [Fintype S]
    (k : Fin n) (D : Fin n × S → ℝ) :
    ∑ u : Fin n × S, interactionWeight k u.1 * |D u| ≤
      (∑ s' : S, |D (k, s')|) + (1 / (n : ℝ)) * ∑ s' : S, ∑ k₁ : Fin n, |D (k₁, s')| := by
  have hle : ∀ k₁ : Fin n, interactionWeight k k₁ ≤
      (if k₁ = k then (1 : ℝ) else 0) + 1 / (n : ℝ) := fun k₁ ↦ by
    rw [interactionWeight_def]; by_cases hk : k = k₁
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  calc ∑ u : Fin n × S, interactionWeight k u.1 * |D u|
      = ∑ s' : S, ∑ k₁ : Fin n, interactionWeight k k₁ * |D (k₁, s')| := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ s' : S, ∑ k₁ : Fin n, (((if k₁ = k then (1 : ℝ) else 0) + 1 / (n : ℝ)) * |D (k₁, s')|) :=
        Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun k₁ _ ↦
          mul_le_mul_of_nonneg_right (hle k₁) (abs_nonneg _)
    _ = (∑ s' : S, |D (k, s')|) + (1 / (n : ℝ)) * ∑ s' : S, ∑ k₁ : Fin n, |D (k₁, s')| := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

private theorem sum_indicator_mul_eq_slice {n : ℕ} {S : Type*} [Fintype S] (k : Fin n)
    (F : Fin n × S → ℝ) :
    ∑ u : Fin n × S, (if u.1 = k then (1 : ℝ) else 0) * F u = ∑ s' : S, F (k, s') := by
  rw [Fintype.sum_prod_type]; simp [ite_mul]

private theorem abs_add_le3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private theorem abs_add_le6 (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have := abs_add_le3 a b c; have := abs_add_le (a + b + c) d
  have := abs_add_le (a + b + c + d) e; have := abs_add_le (a + b + c + d + e) f; linarith

private theorem abs_add_le7 (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le6 _ _ _ _ _ _) le_rfl)

private theorem sum_abs_nonneg {ι : Type*} [Fintype ι] (F : ι → ℝ) :
    0 ≤ ∑ x : ι, |F x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem drift2_pair_contraction_le {n a b : ℕ} {S : Type*} [Fintype S]
    (k : Fin n) {A B : Fin n × S → ℝ} {CA CB WA WB aLen bLen : ℝ}
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (haLen : 0 < aLen) (hbLen : 0 < bLen)
    (hWA_lb : aLen / (n : ℝ) ≤ WA) (hWB_lb : bLen / (n : ℝ) ≤ WB)
    (hA_s : ∑ s' : S, |A (k, s')| ≤ (CA / (n : ℝ) ^ a) * WA)
    (hA_u : ∑ u, |A u| ≤ 2 * aLen * CA / (n : ℝ) ^ a)
    (hB_s : ∑ s' : S, |B (k, s')| ≤ (CB / (n : ℝ) ^ b) * WB)
    (hB_u : ∑ v, |B v| ≤ 2 * bLen * CB / (n : ℝ) ^ b) :
    ∑ u, ∑ v, (if u.1 = k ∨ v.1 = k then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) * |A u| * |B v| ≤
      (4 * bLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WA +
        (4 * aLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WB := by
  let IA := fun u : Fin n × S ↦ (if u.1 = k then (1 : ℝ) else 0) * |A u|
  let IB := fun v : Fin n × S ↦ (if v.1 = k then (1 : ℝ) else 0) * |B v|
  have hsplit := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ show
      (if u.1 = k ∨ v.1 = k then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) * |A u| * |B v| ≤
      (1 / (n : ℝ)) * (IA u * |B v|) + (1 / (n : ℝ)) * (|A u| * IB v) +
        (1 / (n : ℝ) ^ 2) * (|A u| * |B v|) from by
    have hker : (if u.1 = k ∨ v.1 = k then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) ≤
        (1 / (n : ℝ)) * (if u.1 = k then 1 else 0) +
          (1 / (n : ℝ)) * (if v.1 = k then 1 else 0) + 1 / (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      by_cases hu : u.1 = k <;> by_cases hv : v.1 = k <;> simp only [hu, hv, or_self, or_true,
        or_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;> linarith
    exact (by gcongr : _ ≤ (_ + _ + _) * |A u| * |B v|).trans_eq (by dsimp [IA, IB]; ring)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_add,
    IA, IB, sum_indicator_mul_eq_slice] at hsplit
  have := (div_nonneg haLen.le (Nat.cast_nonneg n)).trans hWA_lb
  have := (div_nonneg hbLen.le (Nat.cast_nonneg n)).trans hWB_lb
  have := sum_abs_nonneg fun s' : S ↦ A (k, s'); have := sum_abs_nonneg A
  have := sum_abs_nonneg fun s' : S ↦ B (k, s'); have := sum_abs_nonneg B
  have h1 : _ ≤ (2 * bLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WA +
      (2 * aLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WB :=
    (by gcongr : (1 / (n : ℝ)) * ((∑ s' : S, |A (k, s')|) * (∑ v, |B v|) +
      (∑ u, |A u|) * (∑ s' : S, |B (k, s')|)) ≤
      (1 / (n : ℝ)) * (((CA / (n : ℝ) ^ a) * WA) * (2 * bLen * CB / (n : ℝ) ^ b) +
        (2 * aLen * CA / (n : ℝ) ^ a) * ((CB / (n : ℝ) ^ b) * WB))).trans_eq
      (by rw [pow_add, pow_add, pow_one]; ring)
  have h2 : _ ≤ (2 * bLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WA +
      (2 * aLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WB :=
    (by gcongr : (1 / (n : ℝ) ^ 2) * ((∑ u, |A u|) * (∑ v, |B v|)) ≤
      (1 / (n : ℝ) ^ 2) * ((2 * aLen * CA / (n : ℝ) ^ a) * (2 * bLen * CB / (n : ℝ) ^ b))).trans
      ((le_of_eq (by rw [pow_add, pow_add, pow_one]; ring)).trans
        (by gcongr : (2 * bLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * (aLen / (n : ℝ)) +
          (2 * aLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * (bLen / (n : ℝ)) ≤ _))
  exact (hsplit.trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem drift3_triple_contraction_le {n a : ℕ} {S : Type*} [Fintype S]
    (k : Fin n) {A B C : Fin n × S → ℝ} {CA K₁ WA WB WC aLen : ℝ}
    (hCA : 0 ≤ CA) (hK₁ : 0 ≤ K₁) (haLen : 0 < aLen)
    (hWA_lb : aLen / (n : ℝ) ≤ WA) (hWB_lb : 1 / (n : ℝ) ≤ WB) (hWC_lb : 1 / (n : ℝ) ≤ WC)
    (hA_s : ∑ s' : S, |A (k, s')| ≤ (CA / (n : ℝ) ^ a) * WA)
    (hA_u : ∑ u, |A u| ≤ 2 * aLen * CA / (n : ℝ) ^ a)
    (hB_s : ∑ s' : S, |B (k, s')| ≤ K₁ * WB) (hB_u : ∑ v, |B v| ≤ 2 * K₁)
    (hC_s : ∑ s' : S, |C (k, s')| ≤ K₁ * WC) (hC_u : ∑ o, |C o| ≤ 2 * K₁) :
    ∑ u, ∑ v, ∑ o,
      (if u.1 = k ∨ v.1 = k ∨ o.1 = k then 1 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 3) *
        |A u| * |B v| * |C o| ≤
      (8 * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * WA +
        (6 * aLen * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (WB + WC) := by
  let IA := fun u : Fin n × S ↦ (if u.1 = k then (1 : ℝ) else 0) * |A u|
  let IB := fun v : Fin n × S ↦ (if v.1 = k then (1 : ℝ) else 0) * |B v|
  let IC := fun o : Fin n × S ↦ (if o.1 = k then (1 : ℝ) else 0) * |C o|
  have hsplit := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) ↦ show
        (if u.1 = k ∨ v.1 = k ∨ o.1 = k then 1 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 3) *
          |A u| * |B v| * |C o| ≤
        (1 / (n : ℝ) ^ 2) * (IA u * |B v| * |C o|) + (1 / (n : ℝ) ^ 2) * (|A u| * IB v * |C o|) +
          (1 / (n : ℝ) ^ 2) * (|A u| * |B v| * IC o) +
          (1 / (n : ℝ) ^ 3) * (|A u| * |B v| * |C o|) from by
    have hker : (if u.1 = k ∨ v.1 = k ∨ o.1 = k then 1 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 3) ≤
        (1 / (n : ℝ) ^ 2) * (if u.1 = k then 1 else 0) +
          (1 / (n : ℝ) ^ 2) * (if v.1 = k then 1 else 0) +
          (1 / (n : ℝ) ^ 2) * (if o.1 = k then 1 else 0) + 1 / (n : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
      by_cases hu : u.1 = k <;> by_cases hv : v.1 = k <;> by_cases ho : o.1 = k <;>
        simp only [hu, hv, ho, or_self, or_true, or_false, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] <;> linarith
    exact (by gcongr : _ ≤ (_ + _ + _ + _) * |A u| * |B v| * |C o|).trans_eq
      (by dsimp [IA, IB, IC]; ring)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_add,
    IA, IB, IC, sum_indicator_mul_eq_slice] at hsplit
  have := (div_nonneg haLen.le (Nat.cast_nonneg n)).trans hWA_lb
  have := (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans hWB_lb
  have := (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans hWC_lb
  have := sum_abs_nonneg fun s' : S ↦ A (k, s'); have := sum_abs_nonneg A
  have := sum_abs_nonneg fun s' : S ↦ B (k, s'); have := sum_abs_nonneg B
  have := sum_abs_nonneg fun s' : S ↦ C (k, s'); have := sum_abs_nonneg C
  have h1 : _ ≤ (4 * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * WA +
      (4 * aLen * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (WB + WC) :=
    (by gcongr : (1 / (n : ℝ) ^ 2) * ((∑ s' : S, |A (k, s')|) * (∑ v, |B v|) * (∑ o, |C o|) +
      (∑ u, |A u|) * (∑ s' : S, |B (k, s')|) * (∑ o, |C o|) +
      (∑ u, |A u|) * (∑ v, |B v|) * (∑ s' : S, |C (k, s')|)) ≤
      (1 / (n : ℝ) ^ 2) * (((CA / (n : ℝ) ^ a) * WA) * (2 * K₁) * (2 * K₁) +
        (2 * aLen * CA / (n : ℝ) ^ a) * (K₁ * WB) * (2 * K₁) +
        (2 * aLen * CA / (n : ℝ) ^ a) * (2 * K₁) * (K₁ * WC))).trans_eq (by rw [pow_add]; ring)
  have hBC : 2 / (n : ℝ) ≤ WB + WC := by
    linarith [show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
  have h2 : _ ≤ (4 * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * WA +
      (2 * aLen * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (WB + WC) :=
    (by gcongr : (1 / (n : ℝ) ^ 3) * ((∑ u, |A u|) * (∑ v, |B v|) * (∑ o, |C o|)) ≤
      (1 / (n : ℝ) ^ 3) * ((2 * aLen * CA / (n : ℝ) ^ a) * (2 * K₁) * (2 * K₁))).trans
      ((le_of_eq (by rw [pow_add]; ring)).trans
        (by gcongr : (4 * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (aLen / (n : ℝ)) +
          (2 * aLen * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (2 / (n : ℝ)) ≤ _))
  exact (hsplit.trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem drift4_quad_contraction_le {n : ℕ} {S : Type*} [Fintype S]
    (k : Fin n) {A B C D : Fin n × S → ℝ} {K₁ WA WB WC WD : ℝ} (hK₁ : 0 ≤ K₁)
    (hWA : 1 / (n : ℝ) ≤ WA) (hWB : 1 / (n : ℝ) ≤ WB)
    (hWC : 1 / (n : ℝ) ≤ WC) (hWD : 1 / (n : ℝ) ≤ WD)
    (hAs : ∑ s' : S, |A (k, s')| ≤ K₁ * WA) (hAu : ∑ u, |A u| ≤ 2 * K₁)
    (hBs : ∑ s' : S, |B (k, s')| ≤ K₁ * WB) (hBu : ∑ v, |B v| ≤ 2 * K₁)
    (hCs : ∑ s' : S, |C (k, s')| ≤ K₁ * WC) (hCu : ∑ o, |C o| ≤ 2 * K₁)
    (hDs : ∑ s' : S, |D (k, s')| ≤ K₁ * WD) (hDu : ∑ q, |D q| ≤ 2 * K₁) :
    ∑ u, ∑ v, ∑ o, ∑ q,
      (if u.1 = k ∨ v.1 = k ∨ o.1 = k ∨ q.1 = k then 1 / (n : ℝ) ^ 3 else 1 / (n : ℝ) ^ 4) *
        |A u| * |B v| * |C o| * |D q| ≤
      (12 * K₁ ^ 4 / (n : ℝ) ^ 3) * (WA + WB + WC + WD) := by
  let IA := fun u : Fin n × S ↦ (if u.1 = k then (1 : ℝ) else 0) * |A u|
  let IB := fun v : Fin n × S ↦ (if v.1 = k then (1 : ℝ) else 0) * |B v|
  let IC := fun o : Fin n × S ↦ (if o.1 = k then (1 : ℝ) else 0) * |C o|
  let ID := fun q : Fin n × S ↦ (if q.1 = k then (1 : ℝ) else 0) * |D q|
  have hsplit := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) ↦
        Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ show
          (if u.1 = k ∨ v.1 = k ∨ o.1 = k ∨ q.1 = k then 1 / (n : ℝ) ^ 3 else 1 / (n : ℝ) ^ 4) *
            |A u| * |B v| * |C o| * |D q| ≤
          (1 / (n : ℝ) ^ 3) * (IA u * |B v| * |C o| * |D q|) +
            (1 / (n : ℝ) ^ 3) * (|A u| * IB v * |C o| * |D q|) +
            (1 / (n : ℝ) ^ 3) * (|A u| * |B v| * IC o * |D q|) +
            (1 / (n : ℝ) ^ 3) * (|A u| * |B v| * |C o| * ID q) +
            (1 / (n : ℝ) ^ 4) * (|A u| * |B v| * |C o| * |D q|) from by
    have hker : (if u.1 = k ∨ v.1 = k ∨ o.1 = k ∨ q.1 = k
          then 1 / (n : ℝ) ^ 3 else 1 / (n : ℝ) ^ 4) ≤
        (1 / (n : ℝ) ^ 3) * (if u.1 = k then 1 else 0) +
          (1 / (n : ℝ) ^ 3) * (if v.1 = k then 1 else 0) +
          (1 / (n : ℝ) ^ 3) * (if o.1 = k then 1 else 0) +
          (1 / (n : ℝ) ^ 3) * (if q.1 = k then 1 else 0) + 1 / (n : ℝ) ^ 4 := by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
      have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 4 := by positivity
      by_cases hu : u.1 = k <;> by_cases hv : v.1 = k <;> by_cases ho : o.1 = k <;>
        by_cases hq : q.1 = k <;> simp only [hu, hv, ho, hq, or_self, or_true, or_false,
          ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;> linarith
    exact (by gcongr : _ ≤ (_ + _ + _ + _ + _) * |A u| * |B v| * |C o| * |D q|).trans_eq
      (by dsimp [IA, IB, IC, ID]; ring)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_add,
    IA, IB, IC, ID, sum_indicator_mul_eq_slice] at hsplit
  have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have := h1n.trans hWA; have := h1n.trans hWB; have := h1n.trans hWC; have := h1n.trans hWD
  have := sum_abs_nonneg fun s' : S ↦ A (k, s'); have := sum_abs_nonneg A
  have := sum_abs_nonneg fun s' : S ↦ B (k, s'); have := sum_abs_nonneg B
  have := sum_abs_nonneg fun s' : S ↦ C (k, s'); have := sum_abs_nonneg C
  have := sum_abs_nonneg fun s' : S ↦ D (k, s'); have := sum_abs_nonneg D
  have h1 : _ ≤ (8 * K₁ ^ 4 / (n : ℝ) ^ 3) * (WA + WB + WC + WD) :=
    (by gcongr : (1 / (n : ℝ) ^ 3) *
      ((∑ s' : S, |A (k, s')|) * (∑ v, |B v|) * (∑ o, |C o|) * (∑ q, |D q|) +
        (∑ u, |A u|) * (∑ s' : S, |B (k, s')|) * (∑ o, |C o|) * (∑ q, |D q|) +
        (∑ u, |A u|) * (∑ v, |B v|) * (∑ s' : S, |C (k, s')|) * (∑ q, |D q|) +
        (∑ u, |A u|) * (∑ v, |B v|) * (∑ o, |C o|) * (∑ s' : S, |D (k, s')|)) ≤
      (1 / (n : ℝ) ^ 3) * ((K₁ * WA) * (2 * K₁) * (2 * K₁) * (2 * K₁) +
        (2 * K₁) * (K₁ * WB) * (2 * K₁) * (2 * K₁) + (2 * K₁) * (2 * K₁) * (K₁ * WC) * (2 * K₁) +
        (2 * K₁) * (2 * K₁) * (2 * K₁) * (K₁ * WD))).trans_eq (by ring)
  have hWsum : 4 / (n : ℝ) ≤ WA + WB + WC + WD := by
    linarith [show (4 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ)
      by ring]
  have h2 : _ ≤ (4 * K₁ ^ 4 / (n : ℝ) ^ 3) * (WA + WB + WC + WD) :=
    (by gcongr : (1 / (n : ℝ) ^ 4) * ((∑ u, |A u|) * (∑ v, |B v|) * (∑ o, |C o|) * (∑ q, |D q|)) ≤
      (1 / (n : ℝ) ^ 4) * ((2 * K₁) * (2 * K₁) * (2 * K₁) * (2 * K₁))).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hWsum (by positivity)))
  exact (hsplit.trans (add_le_add h1 h2)).trans_eq (by ring)

/-! ### 2. Population-Size-Independent Sensitivity Constants (`phiDerivConst1`–`phiDerivConst4`) -/

/-- Population-size-independent drift derivative bound parameterized by `cardS : ℕ`. -/
def driftConstNat (cardS dMax : ℕ) (rBar : ℝ) (m : ℕ) : ℝ :=
  rBar * (dMax : ℝ) ^ (m + 2) * (cardS : ℝ) ^ (2 * dMax)

theorem driftConstNat_eq (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) :
    driftConstNat (Fintype.card S) dMax rBar m = driftDerivConst S dMax rBar m :=
  (driftDerivConst_def S dMax rBar m).symm

theorem driftConstNat_nonneg {cardS dMax : ℕ} {rBar : ℝ} (hrBar : 0 ≤ rBar) (m : ℕ) :
    0 ≤ driftConstNat cardS dMax rBar m := by dsimp [driftConstNat]; positivity

/-- Common Grönwall amplification factor for higher-order sensitivity bounds (`m = 2, 3, 4`). -/
def higherGronwallFactor (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  max t 0 * (cardS : ℝ) * (1 + 2 * driftConstNat cardS dMax rBar 1 * (cardS : ℝ) ^ 2 * max t 0) *
    Real.exp (3 * driftConstNat cardS dMax rBar 1 * (cardS : ℝ) * max t 0)

theorem higherGronwallFactor_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ higherGronwallFactor cardS dMax rBar t := by
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  dsimp [higherGronwallFactor]; positivity

theorem higherGronwallFactor_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    higherGronwallFactor cardS dMax rBar t₁ ≤ higherGronwallFactor cardS dMax rBar t₂ := by
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := max_le_max_right 0 ht; dsimp [higherGronwallFactor]; gcongr

/-- First-order sensitivity constant (`\label{lemma:properties_phi}`, `(a.1)` and `(b.1)`). -/
def phiDerivConst1 (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  (1 + driftConstNat cardS dMax rBar 1 * (cardS : ℝ) ^ 2 * max t 0) *
    Real.exp (3 * driftConstNat cardS dMax rBar 1 * (cardS : ℝ) * max t 0)

theorem phiDerivConst1_def (cardS dMax : ℕ) (rBar t : ℝ) :
    phiDerivConst1 cardS dMax rBar t =
      (1 + (rBar * (dMax : ℝ) ^ 3 * (cardS : ℝ) ^ (2 * dMax)) * (cardS : ℝ) ^ 2 * max t 0) *
        Real.exp (3 * (rBar * (dMax : ℝ) ^ 3 * (cardS : ℝ) ^ (2 * dMax)) *
          (cardS : ℝ) * max t 0) := rfl

theorem phiDerivConst1_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ phiDerivConst1 cardS dMax rBar t := by
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  dsimp [phiDerivConst1]; positivity

theorem phiDerivConst1_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : phiDerivConst1 cardS dMax rBar t₁ ≤ phiDerivConst1 cardS dMax rBar t₂ := by
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := max_le_max_right 0 ht; dsimp [phiDerivConst1]; gcongr

/-- Second-order sensitivity constant (`\label{lemma:properties_phi}`, `(a.2)` and `(b.2)`). -/
def phiDerivConst2 (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  higherGronwallFactor cardS dMax rBar t *
    (4 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t ^ 2)

theorem phiDerivConst2_def (cardS dMax : ℕ) (rBar t : ℝ) :
    phiDerivConst2 cardS dMax rBar t = higherGronwallFactor cardS dMax rBar t *
      (4 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t ^ 2) := rfl

theorem phiDerivConst2_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ phiDerivConst2 cardS dMax rBar t := by
  have := higherGronwallFactor_nonneg cardS dMax hrBar t
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  dsimp [phiDerivConst2]; positivity

theorem phiDerivConst2_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : phiDerivConst2 cardS dMax rBar t₁ ≤ phiDerivConst2 cardS dMax rBar t₂ := by
  have := higherGronwallFactor_mono cardS dMax hrBar ht
  have := higherGronwallFactor_nonneg cardS dMax hrBar t₂
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁; dsimp [phiDerivConst2]; gcongr

/-- Third-order sensitivity constant (`\label{lemma:properties_phi}`, `(a.3)` and `(b.3)`). -/
def phiDerivConst3 (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  higherGronwallFactor cardS dMax rBar t *
    (8 * driftConstNat cardS dMax rBar 3 * phiDerivConst1 cardS dMax rBar t ^ 3 +
      24 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t *
        phiDerivConst2 cardS dMax rBar t)

theorem phiDerivConst3_def (cardS dMax : ℕ) (rBar t : ℝ) :
    phiDerivConst3 cardS dMax rBar t = higherGronwallFactor cardS dMax rBar t *
      (8 * driftConstNat cardS dMax rBar 3 * phiDerivConst1 cardS dMax rBar t ^ 3 +
        24 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t *
          phiDerivConst2 cardS dMax rBar t) := rfl

theorem phiDerivConst3_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ phiDerivConst3 cardS dMax rBar t := by
  have := higherGronwallFactor_nonneg cardS dMax hrBar t
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 3
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_nonneg cardS dMax hrBar t; have := phiDerivConst2_nonneg cardS dMax hrBar t
  dsimp [phiDerivConst3]; positivity

theorem phiDerivConst3_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : phiDerivConst3 cardS dMax rBar t₁ ≤ phiDerivConst3 cardS dMax rBar t₂ := by
  have := higherGronwallFactor_mono cardS dMax hrBar ht
  have := higherGronwallFactor_nonneg cardS dMax hrBar t₂
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 3
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_mono cardS dMax hrBar ht; have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_nonneg cardS dMax hrBar t₂; have := phiDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁; dsimp [phiDerivConst3]; gcongr

/-- Fourth-order sensitivity constant (`\label{lemma:properties_phi}`, `(a.4)` and `(b.4)`). -/
def phiDerivConst4 (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  higherGronwallFactor cardS dMax rBar t *
    (12 * driftConstNat cardS dMax rBar 4 * phiDerivConst1 cardS dMax rBar t ^ 4 +
      72 * driftConstNat cardS dMax rBar 3 * phiDerivConst1 cardS dMax rBar t ^ 2 *
        phiDerivConst2 cardS dMax rBar t +
      48 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t *
        phiDerivConst3 cardS dMax rBar t +
      24 * driftConstNat cardS dMax rBar 2 * phiDerivConst2 cardS dMax rBar t ^ 2)

theorem phiDerivConst4_def (cardS dMax : ℕ) (rBar t : ℝ) :
    phiDerivConst4 cardS dMax rBar t = higherGronwallFactor cardS dMax rBar t *
      (12 * driftConstNat cardS dMax rBar 4 * phiDerivConst1 cardS dMax rBar t ^ 4 +
        72 * driftConstNat cardS dMax rBar 3 * phiDerivConst1 cardS dMax rBar t ^ 2 *
          phiDerivConst2 cardS dMax rBar t +
        48 * driftConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t *
          phiDerivConst3 cardS dMax rBar t +
        24 * driftConstNat cardS dMax rBar 2 * phiDerivConst2 cardS dMax rBar t ^ 2) := rfl

theorem phiDerivConst4_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ phiDerivConst4 cardS dMax rBar t := by
  have := higherGronwallFactor_nonneg cardS dMax hrBar t
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 4
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 3
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_nonneg cardS dMax hrBar t; have := phiDerivConst2_nonneg cardS dMax hrBar t
  have := phiDerivConst3_nonneg cardS dMax hrBar t; dsimp [phiDerivConst4]; positivity

theorem phiDerivConst4_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : phiDerivConst4 cardS dMax rBar t₁ ≤ phiDerivConst4 cardS dMax rBar t₂ := by
  have := higherGronwallFactor_mono cardS dMax hrBar ht
  have := higherGronwallFactor_nonneg cardS dMax hrBar t₂
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 4
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 3
  have := driftConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_mono cardS dMax hrBar ht; have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_nonneg cardS dMax hrBar t₂; have := phiDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁; have := phiDerivConst3_mono cardS dMax hrBar ht
  have := phiDerivConst3_nonneg cardS dMax hrBar t₁; dsimp [phiDerivConst4]; gcongr

/-! ### 3. Unified Two-Stage Grönwall Engine (`m = 1, 2, 3, 4`) -/

private theorem integral_const_add_const_mul {f : ℝ → ℝ} (hf : Continuous f) (a b r : ℝ) :
    ∫ τ in (0 : ℝ)..r, (a + b * f τ) = r * a + b * ∫ τ in (0 : ℝ)..r, f τ := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 r := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun τ : ℝ ↦ b * f τ) volume 0 r :=
    (continuous_const.mul hf).intervalIntegrable 0 r
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, intervalIntegral.integral_const_mul]

private theorem two_stage_gronwall {n dMax m : ℕ} {S : Type*} [Fintype S]
    {rBar T : ℝ} (hrBar : 0 ≤ rBar) (hT : 0 ≤ T) (hm1 : 1 ≤ m)
    {D D' : Fin n × S → ℝ → ℝ} {W : Fin n → ℝ} {c₀ C_src : ℝ} (hc₀ : 0 ≤ c₀) (hC_src : 0 ≤ C_src)
    (hD0_univ : ∑ p : Fin n × S, |D p 0| ≤ c₀)
    (hD0_slice : ∀ k : Fin n, ∑ s : S, |D (k, s) 0| ≤ c₀ * W k)
    (hD_cont : ∀ p, Continuous (D p)) (hD'_cont : ∀ p, Continuous (D' p))
    (hD_deriv : ∀ p, ∀ r ∈ Icc 0 T, HasDerivAt (D p) (D' p r) r)
    (hW_sum : ∑ k : Fin n, W k ≤ 2 * (m : ℝ))
    (hW_lb : ∀ k : Fin n, (m : ℝ) / (n : ℝ) ≤ W k) (hW_nn : ∀ k : Fin n, 0 ≤ W k)
    (hbound : ∀ k : Fin n, ∀ s : S, ∀ r ∈ Icc 0 T,
      |D' (k, s) r| ≤ (C_src / (n : ℝ) ^ (m - 1)) * W k +
        driftDerivConst S dMax rBar 1 * ∑ u : Fin n × S, interactionWeight k u.1 * |D u r|) :
    ∀ k : Fin n, ∑ s : S, |D (k, s) T| ≤
      (c₀ * (1 + driftDerivConst S dMax rBar 1 * (Fintype.card S : ℝ) ^ 2 * T) *
          Real.exp (3 * driftDerivConst S dMax rBar 1 * (Fintype.card S : ℝ) * T) +
        higherGronwallFactor (Fintype.card S) dMax rBar T * C_src / (n : ℝ) ^ (m - 1)) * W k := by
  intro k₀
  let L₁ := driftDerivConst S dMax rBar 1; let cS : ℝ := (Fintype.card S : ℝ)
  have hL₁ : 0 ≤ L₁ := driftDerivConst_nonneg S dMax hrBar 1
  let U : ℝ → ℝ := fun r ↦ ∑ s' : S, ∑ k₁ : Fin n, |D (k₁, s') r|
  have hU_cont : Continuous U := continuous_finset_sum_real _ fun s' _ ↦
    continuous_finset_sum_real _ fun k₁ _ ↦ (hD_cont (k₁, s')).abs
  let b₁ : ℝ := 2 * (m : ℝ) * cS * C_src / (n : ℝ) ^ (m - 1)
  have hStage1 : ∀ r ∈ Icc 0 T, U r ≤ (c₀ + T * b₁) * Real.exp (2 * L₁ * cS * r) := by
    refine gronwall_le_of_le_integral hT (by positivity) hU_cont.continuousOn fun r hr ↦ ?_
    have hftc : U r ≤ (∑ p, |D p 0|) + ∫ τ in (0 : ℝ)..r, ∑ p, |D' p τ| := by
      have h := sum_abs_le_sum_abs_zero_add_integral (Finset.univ : Finset (Fin n × S)) hr.1
        (fun p _ ↦ hD'_cont p) (fun p _ τ hτ ↦ hD_deriv p τ ⟨hτ.1, hτ.2.trans hr.2⟩)
      rwa [show (∑ p, |D p r|) = U r by dsimp [U]; rw [Fintype.sum_prod_type, Finset.sum_comm]] at h
    have hint_le : ∫ τ in (0 : ℝ)..r, ∑ p, |D' p τ| ≤
        r * b₁ + (2 * L₁ * cS) * ∫ τ in (0 : ℝ)..r, U τ := by
      refine (intervalIntegral.integral_mono_on hr.1
        ((continuous_finset_sum_real _ fun p _ ↦ (hD'_cont p).abs).intervalIntegrable 0 r)
        ((continuous_const.add (continuous_const.mul hU_cont)).intervalIntegrable 0 r)
        fun τ hτ ↦ ?_).trans_eq (integral_const_add_const_mul hU_cont _ _ r)
      calc ∑ p, |D' p τ| = ∑ s : S, ∑ k : Fin n, |D' (k, s) τ| := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ ≤ ∑ s : S, ∑ k : Fin n, ((C_src / (n : ℝ) ^ (m - 1)) * W k +
              L₁ * ∑ u, interactionWeight k u.1 * |D u τ|) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun k _ ↦
              hbound k s τ ⟨hτ.1, hτ.2.trans hr.2⟩
        _ ≤ ∑ _s : S, ((C_src / (n : ℝ) ^ (m - 1)) * (2 * (m : ℝ)) + L₁ * (2 * U τ)) :=
            Finset.sum_le_sum fun _ _ ↦ by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              exact add_le_add (mul_le_mul_of_nonneg_left hW_sum (by positivity))
                (mul_le_mul_of_nonneg_left (sum_object_interactionWeight_mul_le (D · τ)) hL₁)
        _ = b₁ + (2 * L₁ * cS) * U τ := by dsimp [b₁, cS]; simp; ring
    have := mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ b₁ by dsimp [b₁, cS]; positivity)
    linarith [hftc.trans (add_le_add hD0_univ hint_le)]
  let V : ℝ → ℝ := fun r ↦ ∑ s : S, |D (k₀, s) r|
  have hV_cont : Continuous V := continuous_finset_sum_real _ fun s _ ↦ (hD_cont (k₀, s)).abs
  let E₂ : ℝ := Real.exp (2 * L₁ * cS * T)
  let c₂ : ℝ := cS * ((C_src / (n : ℝ) ^ (m - 1)) +
    L₁ * (c₀ + 2 * cS * T * C_src / (n : ℝ) ^ (m - 1)) * E₂) * W k₀
  have hStage2 : ∀ r ∈ Icc 0 T, V r ≤ (c₀ * W k₀ + T * c₂) * Real.exp (L₁ * cS * r) := by
    have hc₂ : 0 ≤ c₂ := mul_nonneg (by dsimp [c₂, E₂, cS]; positivity) (hW_nn k₀)
    refine gronwall_le_of_le_integral hT (by positivity) hV_cont.continuousOn fun r hr ↦ ?_
    have hftc : V r ≤ (∑ s : S, |D (k₀, s) 0|) + ∫ τ in (0 : ℝ)..r, ∑ s : S, |D' (k₀, s) τ| :=
      sum_abs_le_sum_abs_zero_add_integral Finset.univ hr.1
        (fun s _ ↦ hD'_cont (k₀, s)) (fun s _ τ hτ ↦ hD_deriv (k₀, s) τ ⟨hτ.1, hτ.2.trans hr.2⟩)
    have hint_le : ∫ τ in (0 : ℝ)..r, ∑ s : S, |D' (k₀, s) τ| ≤
        r * c₂ + (L₁ * cS) * ∫ τ in (0 : ℝ)..r, V τ := by
      refine (intervalIntegral.integral_mono_on hr.1
        ((continuous_finset_sum_real _ fun s _ ↦ (hD'_cont (k₀, s)).abs).intervalIntegrable 0 r)
        ((continuous_const.add (continuous_const.mul hV_cont)).intervalIntegrable 0 r)
        fun τ hτ ↦ ?_).trans_eq (integral_const_add_const_mul hV_cont _ _ r)
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
      have hU_τ : (1 / (n : ℝ)) * U τ ≤
          (c₀ + 2 * cS * T * C_src / (n : ℝ) ^ (m - 1)) * E₂ * W k₀ := by
        have hexp : Real.exp (2 * L₁ * cS * τ) ≤ E₂ := by have := hτT.2; dsimp [E₂, cS]; gcongr
        have h1W : 1 / (n : ℝ) ≤ W k₀ :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hm1) (Nat.cast_nonneg n))
            (hW_lb k₀)
        have hmW := hW_lb k₀; have hE₂ : 0 ≤ E₂ := (exp_pos _).le
        exact (mul_le_mul_of_nonneg_left ((hStage1 τ hτT).trans (mul_le_mul_of_nonneg_left hexp
          (by dsimp [b₁, cS]; positivity))) (by positivity)).trans
          ((le_of_eq (by dsimp [b₁]; ring)).trans
            ((by gcongr : (c₀ * E₂) * (1 / (n : ℝ)) +
              (2 * cS * T * C_src / (n : ℝ) ^ (m - 1) * E₂) * ((m : ℝ) / (n : ℝ)) ≤
              (c₀ * E₂) * W k₀ +
                (2 * cS * T * C_src / (n : ℝ) ^ (m - 1) * E₂) * W k₀).trans_eq (by ring)))
      calc ∑ s : S, |D' (k₀, s) τ|
          ≤ ∑ _s : S, ((C_src / (n : ℝ) ^ (m - 1)) * W k₀ + L₁ * (V τ + (1 / (n : ℝ)) * U τ)) :=
            Finset.sum_le_sum fun s _ ↦ (hbound k₀ s τ hτT).trans (add_le_add_right
              (mul_le_mul_of_nonneg_left (sum_interactionWeight_split_le k₀ (D · τ)) hL₁) _)
        _ = cS * ((C_src / (n : ℝ) ^ (m - 1)) * W k₀ + L₁ * ((1 / (n : ℝ)) * U τ)) +
              (L₁ * cS) * V τ := by dsimp [cS]; simp; ring
        _ ≤ c₂ + (L₁ * cS) * V τ := by
            have := mul_le_mul_of_nonneg_left hU_τ hL₁
            have : (0 : ℝ) ≤ cS := Nat.cast_nonneg _; dsimp [c₂]; nlinarith
    have := mul_le_mul_of_nonneg_right hr.2 hc₂
    linarith [hftc.trans (add_le_add (hD0_slice k₀) hint_le)]
  refine (hStage2 T ⟨hT, le_rfl⟩).trans ?_
  dsimp [c₂, higherGronwallFactor]; rw [max_eq_left hT, driftConstNat_eq]
  change _ ≤ (c₀ * (1 + L₁ * cS ^ 2 * T) * Real.exp (3 * L₁ * cS * T) +
    T * cS * (1 + 2 * L₁ * cS ^ 2 * T) * Real.exp (3 * L₁ * cS * T) * C_src / (n : ℝ) ^ (m - 1)) *
      W k₀
  have h1S : cS ≤ cS ^ 2 := by
    dsimp [cS]; exact_mod_cast (show Fintype.card S ≤ Fintype.card S ^ 2 by nlinarith)
  have hE₂_ge : 1 ≤ E₂ := Real.one_le_exp (by dsimp [cS]; positivity)
  have hexp_mul : E₂ * Real.exp (L₁ * cS * T) = Real.exp (3 * L₁ * cS * T) := by
    dsimp [E₂]; rw [← Real.exp_add]; congr 1; ring
  have hLTe : 0 ≤ L₁ * T * E₂ := by dsimp [E₂]; positivity
  have hS_sq : L₁ * cS * T * E₂ ≤ L₁ * cS ^ 2 * T * E₂ := by nlinarith
  have hbr1 : c₀ * (1 + L₁ * cS * T * E₂) ≤ c₀ * (1 + L₁ * cS ^ 2 * T) * E₂ := by nlinarith
  have hbr2 : T * cS * (1 + 2 * L₁ * cS * T * E₂) * (C_src / (n : ℝ) ^ (m - 1)) ≤
      T * cS * (1 + 2 * L₁ * cS ^ 2 * T) * E₂ * (C_src / (n : ℝ) ^ (m - 1)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith : 1 + 2 * L₁ * cS * T * E₂ ≤ (1 + 2 * L₁ * cS ^ 2 * T) * E₂)
      (by dsimp [cS]; positivity : 0 ≤ T * cS)) (by positivity)).trans_eq (by ring)
  have hA2_le : c₀ * W k₀ + T * (cS * ((C_src / (n : ℝ) ^ (m - 1)) +
      L₁ * (c₀ + 2 * cS * T * C_src / (n : ℝ) ^ (m - 1)) * E₂) * W k₀) ≤
      (c₀ * (1 + L₁ * cS ^ 2 * T) * E₂ +
        T * cS * (1 + 2 * L₁ * cS ^ 2 * T) * E₂ * (C_src / (n : ℝ) ^ (m - 1))) * W k₀ :=
    (le_of_eq (by ring : _ = (c₀ * (1 + L₁ * cS * T * E₂) +
      T * cS * (1 + 2 * L₁ * cS * T * E₂) * (C_src / (n : ℝ) ^ (m - 1))) * W k₀)).trans
      (mul_le_mul_of_nonneg_right (add_le_add hbr1 hbr2) (hW_nn k₀))
  exact (mul_le_mul_of_nonneg_right hA2_le (exp_pos _).le).trans_eq (by rw [← hexp_mul]; ring)

/-! ### 4. Unified Sensitivity Bounds of Orders 1–4 (`interactionWeight` Form) -/

namespace HeterogeneousPopulation

section SensitivityBounds

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

private theorem flow_higher_order_gronwall (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm2 : 2 ≤ m) {is : List (Fin n × S)} (his : is.length = m)
    {W : Fin n → ℝ} {C_src : ℝ} (hC_src : 0 ≤ C_src)
    (hW_sum : ∑ k : Fin n, W k ≤ 2 * (m : ℝ))
    (hW_lb : ∀ k : Fin n, (m : ℝ) / (n : ℝ) ≤ W k) (hW_nn : ∀ k : Fin n, 0 ≤ W k)
    (hbound : ∀ k : Fin n, ∀ s : S, ∀ r ∈ Icc 0 t,
      |iteratedCoordPartial is (fun y ↦ M.drift (M.meanFieldFlow y r) (k, s)) x| ≤
        (C_src / (n : ℝ) ^ (m - 1)) * W k +
          driftDerivConst S dMax rBar 1 * ∑ u : Fin n × S, interactionWeight k u.1 *
            |iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y r u) x|) :
    ∀ k : Fin n, ∑ s : S, |iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y t (k, s)) x| ≤
      (higherGronwallFactor (Fintype.card S) dMax rBar t * C_src / (n : ℝ) ^ (m - 1)) * W k := by
  have h0 : ∀ p, iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y 0 p) x = 0 :=
    fun p ↦ M.iteratedCoordPartial_meanFieldFlow_zero_of_two_le (his ▸ hm2) p x
  have h := two_stage_gronwall (dMax := dMax) (m := m) hrBar ht (by omega)
    (D := fun p r ↦ iteratedCoordPartial is (fun y ↦ M.meanFieldFlow y r p) x)
    (D' := fun p r ↦ iteratedCoordPartial is (fun y ↦ M.drift (M.meanFieldFlow y r) p) x)
    (W := W) (c₀ := 0) (C_src := C_src) le_rfl hC_src
    (by simp_rw [h0, abs_zero, Finset.sum_const_zero]; rfl)
    (fun k₁ ↦ by simp_rw [h0, abs_zero, Finset.sum_const_zero, zero_mul]; rfl)
    (fun p ↦ ((ContDiff.iteratedCoordPartial_fst (is := is) (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).comp
      (contDiff_const.prodMk contDiff_id)).continuous)
    (fun p ↦ ((ContDiff.iteratedCoordPartial_fst (is := is)
      (Φ := fun y r ↦ M.drift (M.meanFieldFlow y r) p)
      ((M.contDiff_drift_apply p).comp M.contDiff_meanFieldFlow_uncurry)).comp
      (contDiff_const.prodMk contDiff_id)).continuous)
    (fun p r hr ↦ M.hasDerivAt_iteratedCoordPartial_meanFieldFlow is p hx hr.1)
    hW_sum hW_lb hW_nn hbound
  intro k; simpa using h k

private theorem sum_abs_mul_le_of_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} {c : ℝ}
    (h : ∀ x, |f x| ≤ c * g x) : |∑ x, f x| ≤ c * ∑ x, g x := by
  rw [Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ h x)

private theorem drift2_contraction_of_bounds (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) (k : Fin n) (s : S)
    {y : Fin n × S → ℝ} (hy : y ∈ simplexHull n S)
    {a b : ℕ} (A B : Fin n × S → ℝ) {CA CB WA WB aLen bLen C : ℝ}
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (haLen : 0 < aLen) (hbLen : 0 < bLen)
    (hWA_lb : aLen / (n : ℝ) ≤ WA) (hWB_lb : bLen / (n : ℝ) ≤ WB)
    (hA_s : ∑ s' : S, |A (k, s')| ≤ (CA / (n : ℝ) ^ a) * WA)
    (hA_u : ∑ u, |A u| ≤ 2 * aLen * CA / (n : ℝ) ^ a)
    (hB_s : ∑ s' : S, |B (k, s')| ≤ (CB / (n : ℝ) ^ b) * WB)
    (hB_u : ∑ v, |B v| ≤ 2 * bLen * CB / (n : ℝ) ^ b)
    (hC1 : 4 * bLen * CA * CB ≤ C) (hC2 : 4 * aLen * CA * CB ≤ C) :
    |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) y * A u * B v| ≤
      (driftDerivConst S dMax rBar 2 * C / (n : ℝ) ^ (a + b + 1)) * (WA + WB) := by
  have habs :
      |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) y * A u * B v| ≤
        driftDerivConst S dMax rBar 2 * ∑ u, ∑ v,
          (if u.1 = k ∨ v.1 = k then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) * |A u| * |B v| :=
    sum_abs_mul_le_of_le fun u ↦ sum_abs_mul_le_of_le fun v ↦ by
      rw [abs_mul, abs_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (M.abs_coordPartial2_drift_le hM hrBar k s u v hy) (abs_nonneg (A u))) (abs_nonneg (B v))
  have hpair := drift2_pair_contraction_le (a := a) (b := b) k hCA hCB haLen hbLen
    hWA_lb hWB_lb hA_s hA_u hB_s hB_u
  have hmono : (4 * bLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WA +
      (4 * aLen * CA * CB / (n : ℝ) ^ (a + b + 1)) * WB ≤
      (C / (n : ℝ) ^ (a + b + 1)) * (WA + WB) :=
    (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1 (by positivity))
        ((div_nonneg haLen.le (Nat.cast_nonneg n)).trans hWA_lb))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC2 (by positivity))
        ((div_nonneg hbLen.le (Nat.cast_nonneg n)).trans hWB_lb))).trans_eq (by ring)
  exact (habs.trans (mul_le_mul_of_nonneg_left (hpair.trans hmono)
    (driftDerivConst_nonneg S dMax hrBar 2))).trans_eq (by ring)

private theorem drift3_contraction_of_bounds (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) (k : Fin n) (s : S)
    {y : Fin n × S → ℝ} (hy : y ∈ simplexHull n S)
    {a : ℕ} (A B C : Fin n × S → ℝ) {CA K₁ WA WB WC aLen K : ℝ}
    (hCA : 0 ≤ CA) (hK₁ : 0 ≤ K₁) (haLen : 0 < aLen)
    (hWA_lb : aLen / (n : ℝ) ≤ WA) (hWB_lb : 1 / (n : ℝ) ≤ WB) (hWC_lb : 1 / (n : ℝ) ≤ WC)
    (hA_s : ∑ s' : S, |A (k, s')| ≤ (CA / (n : ℝ) ^ a) * WA)
    (hA_u : ∑ u, |A u| ≤ 2 * aLen * CA / (n : ℝ) ^ a)
    (hB_s : ∑ s' : S, |B (k, s')| ≤ K₁ * WB) (hB_u : ∑ v, |B v| ≤ 2 * K₁)
    (hC_s : ∑ s' : S, |C (k, s')| ≤ K₁ * WC) (hC_u : ∑ o, |C o| ≤ 2 * K₁)
    (hK1 : 8 * CA * K₁ ^ 2 ≤ K) (hK2 : 6 * aLen * CA * K₁ ^ 2 ≤ K) :
    |∑ u, ∑ v, ∑ o,
        coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s)))) y *
          A u * B v * C o| ≤
      (driftDerivConst S dMax rBar 3 * K / (n : ℝ) ^ (a + 2)) * (WA + WB + WC) := by
  have habs : |∑ u, ∑ v, ∑ o,
      coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s)))) y *
        A u * B v * C o| ≤
      driftDerivConst S dMax rBar 3 * ∑ u, ∑ v, ∑ o,
        (if u.1 = k ∨ v.1 = k ∨ o.1 = k then 1 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 3) *
          |A u| * |B v| * |C o| :=
    sum_abs_mul_le_of_le fun u ↦ sum_abs_mul_le_of_le fun v ↦
      sum_abs_mul_le_of_le fun o ↦ by
        rw [abs_mul, abs_mul, abs_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (M.abs_coordPartial3_drift_le hM hrBar k s u v o hy) (abs_nonneg (A u)))
          (abs_nonneg (B v))) (abs_nonneg (C o))
  have htri := drift3_triple_contraction_le (a := a) k hCA hK₁ haLen
    hWA_lb hWB_lb hWC_lb hA_s hA_u hB_s hB_u hC_s hC_u
  have hmono : (8 * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * WA +
      (6 * aLen * CA * K₁ ^ 2 / (n : ℝ) ^ (a + 2)) * (WB + WC) ≤
      (K / (n : ℝ) ^ (a + 2)) * (WA + WB + WC) :=
    (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK1 (by positivity))
        ((div_nonneg haLen.le (Nat.cast_nonneg n)).trans hWA_lb))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK2 (by positivity)) (add_nonneg
        ((by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans hWB_lb)
        ((by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans hWC_lb)))).trans_eq (by ring)
  exact (habs.trans (mul_le_mul_of_nonneg_left (htri.trans hmono)
    (driftDerivConst_nonneg S dMax hrBar 3))).trans_eq (by ring)

/-- Unified first-order sensitivity bound (`\label{lemma:properties_phi}`, `(a.1)` and `(b.1)`). -/
theorem sum_abs_coordPartial_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (i : Fin n × S) :
    ∑ s : S, |coordPartial i (fun y ↦ M.meanFieldFlow y t (k, s)) x| ≤
      phiDerivConst1 (Fintype.card S) dMax rBar t * interactionWeight k i.1 := by
  have hmain := two_stage_gronwall (dMax := dMax) (m := 1) hrBar ht le_rfl
    (D := fun p r ↦ coordPartial i (fun y ↦ M.meanFieldFlow y r p) x)
    (D' := fun p r ↦ iteratedCoordPartial [i] (fun y ↦ M.drift (M.meanFieldFlow y r) p) x)
    (W := fun k₁ ↦ interactionWeight k₁ i.1) (c₀ := 1) (C_src := 0) zero_le_one le_rfl
    (by simp [coordPartial_eval, apply_ite abs])
    (fun k₁ ↦ by
      rw [one_mul]; by_cases hki : k₁ = i.1
      · calc ∑ s : S, |coordPartial i (fun y ↦ M.meanFieldFlow y 0 (k₁, s)) x|
            = ∑ s : S, if s = i.2 then (1 : ℝ) else 0 := Finset.sum_congr rfl fun s _ ↦ by
              rcases i with ⟨i₁, i₂⟩; dsimp at hki; subst hki
              simp [coordPartial_eval]; split_ifs <;> norm_num
          _ ≤ interactionWeight k₁ i.1 := by simp [hki]
      · rw [Finset.sum_eq_zero fun s _ ↦ by
          have hne : (k₁, s) ≠ i := fun h ↦ hki (congrArg Prod.fst h)
          simp [coordPartial_eval, hne]]; exact interactionWeight_nonneg k₁ i.1)
    (fun p ↦ ((ContDiff.iteratedCoordPartial_fst (is := [i]) (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).comp
      (contDiff_const.prodMk contDiff_id)).continuous)
    (fun p ↦ ((ContDiff.iteratedCoordPartial_fst (is := [i])
      (Φ := fun y r ↦ M.drift (M.meanFieldFlow y r) p)
      ((M.contDiff_drift_apply p).comp M.contDiff_meanFieldFlow_uncurry)).comp
      (contDiff_const.prodMk contDiff_id)).continuous)
    (fun p r hr ↦ M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i] p hx hr.1)
    (by simpa using sum_interactionWeight_left_le_two i.1)
    (fun k₁ ↦ by simpa using one_div_le_interactionWeight k₁ i.1)
    (fun k₁ ↦ interactionWeight_nonneg k₁ i.1)
    (fun k₁ s r hr ↦ by
      rw [← (M.hasDerivAt_coordPartial_meanFieldFlow i (k₁, s) hx hr.1).unique
        (M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i] (k₁, s) hx hr.1), zero_div, zero_mul,
        zero_add]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_abs_drift1_mul_le M hM hrBar k₁ s (M.meanFieldFlow_mem_simplexHull hx hr.1) _)) k
  simpa [phiDerivConst1, driftConstNat_eq, max_eq_left ht] using hmain

theorem abs_coordPartial_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) (i : Fin n × S) :
    |coordPartial i (fun y ↦ M.meanFieldFlow y t (k, s)) x| ≤
      phiDerivConst1 (Fintype.card S) dMax rBar t * interactionWeight k i.1 :=
  (Finset.single_le_sum (f := fun s' : S ↦ |coordPartial i (fun y ↦ M.meanFieldFlow y t (k, s')) x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
    (M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hx ht k i)

theorem sum_univ_abs_coordPartial_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (i : Fin n × S) :
    ∑ u : Fin n × S, |coordPartial i (fun y ↦ M.meanFieldFlow y t u) x| ≤
      2 * phiDerivConst1 (Fintype.card S) dMax rBar t := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun k _ ↦
    M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hx ht k i).trans ?_
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_interactionWeight_left_le_two i.1)
    (phiDerivConst1_nonneg _ dMax hrBar t)).trans_eq (mul_comm _ _)

private theorem ord1_slice_le_at (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (k : Fin n) (i : Fin n × S) :
    ∑ s : S, |coordPartial i (fun y ↦ M.meanFieldFlow y r (k, s)) x| ≤
      phiDerivConst1 (Fintype.card S) dMax rBar t * interactionWeight k i.1 :=
  (M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hx hr0 k i).trans
    (mul_le_mul_of_nonneg_right (phiDerivConst1_mono _ dMax hrBar hrt)
      (interactionWeight_nonneg _ _))

private theorem ord1_univ_le_at (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (i : Fin n × S) :
    ∑ u : Fin n × S, |coordPartial i (fun y ↦ M.meanFieldFlow y r u) x| ≤
      2 * phiDerivConst1 (Fintype.card S) dMax rBar t :=
  (M.sum_univ_abs_coordPartial_meanFieldFlow_le hM hrBar hx hr0 i).trans
    (mul_le_mul_of_nonneg_left (phiDerivConst1_mono _ dMax hrBar hrt) zero_le_two)

/-- Unified second-order sensitivity bound (`\label{lemma:properties_phi}`, `(a.2)` and `(b.2)`). -/
theorem sum_abs_coordPartial2_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (i j : Fin n × S) :
    ∑ s : S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t (k, s))) x| ≤
      (phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ)) *
        (interactionWeight k i.1 + interactionWeight k j.1) := by
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t; let L₂ := driftDerivConst S dMax rBar 2
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hL₂ := driftDerivConst_nonneg S dMax hrBar 2
  have hmain := M.flow_higher_order_gronwall hrBar hx ht (m := 2) (is := [i, j]) le_rfl rfl
    (W := fun k₁ ↦ interactionWeight k₁ i.1 + interactionWeight k₁ j.1) (C_src := 4 * L₂ * K₁ ^ 2)
    (by positivity)
    (by rw [Finset.sum_add_distrib]; norm_num; linarith [sum_interactionWeight_left_le_two i.1,
      sum_interactionWeight_left_le_two j.1])
    (fun k₁ ↦ by
      push_cast; linarith [one_div_le_interactionWeight k₁ i.1, one_div_le_interactionWeight k₁ j.1,
        show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (fun k₁ ↦ add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
    (fun k₁ s r hr ↦ by
      rw [← (M.hasDerivAt_coordPartial2_meanFieldFlow i j (k₁, s) hx hr.1).unique
        (M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i, j] (k₁, s) hx hr.1)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (sum_abs_drift1_mul_le M hM hrBar k₁ s (M.meanFieldFlow_mem_simplexHull hx hr.1) _)))
      exact (M.drift2_contraction_of_bounds hM hrBar k₁ s (M.meanFieldFlow_mem_simplexHull hx hr.1)
        (a := 0) (b := 0) (fun u ↦ coordPartial j (fun y ↦ M.meanFieldFlow y r u) x)
        (fun v ↦ coordPartial i (fun y ↦ M.meanFieldFlow y r v) x) (C := 4 * K₁ ^ 2)
        hK₁ hK₁ zero_lt_one zero_lt_one
        (one_div_le_interactionWeight k₁ j.1) (one_div_le_interactionWeight k₁ i.1)
        (by simpa using M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ j)
        (by simpa using M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 j)
        (by simpa using M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ i)
        (by simpa using M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 i)
        (le_of_eq (by dsimp [K₁]; ring)) (le_of_eq (by dsimp [K₁]; ring))).trans_eq
        (by simp only [Nat.zero_add, pow_one]; dsimp [L₂]; ring)) k
  simpa [phiDerivConst2, driftConstNat_eq, L₂, K₁] using hmain

theorem abs_coordPartial2_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) (i j : Fin n × S) :
    |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t (k, s))) x| ≤
      (phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ)) *
        (interactionWeight k i.1 + interactionWeight k j.1) :=
  (Finset.single_le_sum
    (f := fun s' : S ↦ |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t (k, s'))) x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
    (M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hx ht k i j)

theorem sum_univ_abs_coordPartial2_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n × S) :
    ∑ u : Fin n × S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t u)) x| ≤
      4 * phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) := by
  rw [Fintype.sum_prod_type]; have := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  refine (Finset.sum_le_sum fun k _ ↦
    M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hx ht k i j).trans ?_
  rw [← Finset.mul_sum]
  have hw : ∑ k : Fin n, (interactionWeight k i.1 + interactionWeight k j.1) ≤ 4 := by
    rw [Finset.sum_add_distrib]
    linarith [sum_interactionWeight_left_le_two i.1, sum_interactionWeight_left_le_two j.1]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

private theorem ord2_slice_le_at (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (k : Fin n) (i j : Fin n × S) :
    ∑ s : S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y r (k, s))) x| ≤
      (phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 1) *
        (interactionWeight k i.1 + interactionWeight k j.1) := by
  rw [pow_one]; exact (M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hx hr0 k i j).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (phiDerivConst2_mono _ dMax hrBar hrt) (Nat.cast_nonneg n))
      (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)))

private theorem ord2_univ_le_at (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (i j : Fin n × S) :
    ∑ u : Fin n × S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y r u)) x| ≤
      2 * 2 * phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 1 := by
  rw [pow_one]; exact (M.sum_univ_abs_coordPartial2_meanFieldFlow_le hM hrBar hx hr0 i j).trans
    (div_le_div_of_nonneg_right (by linarith [phiDerivConst2_mono (Fintype.card S) dMax hrBar hrt])
      (Nat.cast_nonneg n))

private theorem drift2_swap (M : HeterogeneousPopulation n S dMax)
    (k : Fin n) (s : S) (y : Fin n × S → ℝ) (A B : Fin n × S → ℝ) :
    (∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) y * A u * B v) =
      ∑ v, ∑ u, coordPartial u (coordPartial v (fun z ↦ M.drift z (k, s))) y * B v * A u := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coordPartial_comm (M.contDiff_drift_apply (k, s)) v u y]; ring

private theorem drift2_ord2_ord1_bound (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (k : Fin n) (s : S) (a b c : Fin n × S) :
    |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) (M.meanFieldFlow x r) *
        coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x *
        coordPartial c (fun y ↦ M.meanFieldFlow y r v) x| ≤
      (8 * driftDerivConst S dMax rBar 2 * phiDerivConst1 (Fintype.card S) dMax rBar t *
        phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2) *
        (interactionWeight k a.1 + interactionWeight k b.1 + interactionWeight k c.1) := by
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  exact (M.drift2_contraction_of_bounds hM hrBar k s (M.meanFieldFlow_mem_simplexHull hx hr0)
    (a := 1) (b := 0) (fun u ↦ coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x)
    (fun v ↦ coordPartial c (fun y ↦ M.meanFieldFlow y r v) x)
    (C := 8 * phiDerivConst1 (Fintype.card S) dMax rBar t *
      phiDerivConst2 (Fintype.card S) dMax rBar t) hK₂ hK₁ (by norm_num : (0 : ℝ) < 2) zero_lt_one
    (by linarith [one_div_le_interactionWeight k a.1, one_div_le_interactionWeight k b.1,
      show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (one_div_le_interactionWeight k c.1)
    (M.ord2_slice_le_at hM hrBar hx hr0 hrt k a b) (M.ord2_univ_le_at hM hrBar hx hr0 hrt a b)
    (by simpa using M.ord1_slice_le_at hM hrBar hx hr0 hrt k c)
    (by simpa using M.ord1_univ_le_at hM hrBar hx hr0 hrt c)
    (by nlinarith) (by nlinarith)).trans_eq (by ring)

/-- Unified third-order sensitivity bound (`\label{lemma:properties_phi}`, `(a.3)` and `(b.3)`). -/
theorem sum_abs_coordPartial3_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (i j w : Fin n × S) :
    ∑ s : S,
      |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t (k, s)))) x| ≤
      (phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k w.1) := by
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar t
  let L₂ := driftDerivConst S dMax rBar 2; let L₃ := driftDerivConst S dMax rBar 3
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  have hL₂ := driftDerivConst_nonneg S dMax hrBar 2
  have hL₃ := driftDerivConst_nonneg S dMax hrBar 3
  have hmain := M.flow_higher_order_gronwall hrBar hx ht (m := 3) (is := [i, j, w]) (by omega) rfl
    (W := fun k₁ ↦ interactionWeight k₁ i.1 + interactionWeight k₁ j.1 + interactionWeight k₁ w.1)
    (C_src := 8 * L₃ * K₁ ^ 3 + 24 * L₂ * K₁ * K₂) (by positivity)
    (by simp only [Finset.sum_add_distrib]; norm_num
        linarith [sum_interactionWeight_left_le_two i.1, sum_interactionWeight_left_le_two j.1,
          sum_interactionWeight_left_le_two w.1])
    (fun k₁ ↦ by
      push_cast; linarith [one_div_le_interactionWeight k₁ i.1, one_div_le_interactionWeight k₁ j.1,
        one_div_le_interactionWeight k₁ w.1,
        show (3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (fun k₁ ↦ by linarith [interactionWeight_nonneg k₁ i.1, interactionWeight_nonneg k₁ j.1,
      interactionWeight_nonneg k₁ w.1])
    (fun k₁ s r hr ↦ by
      rw [← (M.hasDerivAt_coordPartial3_meanFieldFlow i j w (k₁, s) hx hr.1).unique
        (M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i, j, w] (k₁, s) hx hr.1)]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (sum_abs_drift1_mul_le M hM hrBar k₁ s (M.meanFieldFlow_mem_simplexHull hx hr.1) _)))
      let d1 := fun a u ↦ coordPartial a (fun y ↦ M.meanFieldFlow y r u) x
      let d2 := fun a b u ↦ coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x
      have hT3 := M.drift3_contraction_of_bounds hM hrBar k₁ s
        (M.meanFieldFlow_mem_simplexHull hx hr.1) (a := 0) (d1 w) (d1 j) (d1 i) (K := 8 * K₁ ^ 3)
        hK₁ hK₁ zero_lt_one (one_div_le_interactionWeight k₁ w.1)
        (one_div_le_interactionWeight k₁ j.1) (one_div_le_interactionWeight k₁ i.1)
        (by simpa using M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ w)
        (by simpa using M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 w)
        (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ j)
        (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 j)
        (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ i)
        (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 i)
        (le_of_eq (by dsimp [K₁]; ring)) (by dsimp [K₁]; nlinarith [pow_nonneg hK₁ 2])
      have hb1 := M.drift2_ord2_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i w j
      have hb2 := M.drift2_ord2_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i j w
      have hb3 := M.drift2_ord2_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s j w i
      rw [← M.drift2_swap k₁ s (M.meanFieldFlow x r)] at hb2
      have hT2 : |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k₁, s)))
          (M.meanFieldFlow x r) * (d2 i w u * d1 j v + d1 w u * d2 i j v + d2 j w u * d1 i v)| ≤
          (24 * L₂ * K₁ * K₂ / (n : ℝ) ^ 2) *
            (interactionWeight k₁ i.1 + interactionWeight k₁ j.1 + interactionWeight k₁ w.1) := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        exact (abs_add_le3 _ _ _).trans
          ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by dsimp [L₂, K₁, K₂]; ring))
      exact (add_le_add hT3 hT2).trans_eq (by dsimp [L₃]; ring)) k
  simpa [phiDerivConst3, driftConstNat_eq, L₂, L₃, K₁, K₂] using hmain

theorem abs_coordPartial3_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) (i j w : Fin n × S) :
    |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t (k, s)))) x| ≤
      (phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k w.1) :=
  (Finset.single_le_sum (f := fun s' : S ↦
    |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t (k, s')))) x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
    (M.sum_abs_coordPartial3_meanFieldFlow_le hM hrBar hx ht k i j w)

theorem sum_univ_abs_coordPartial3_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t) (i j w : Fin n × S) :
    ∑ u : Fin n × S,
      |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t u))) x| ≤
      6 * phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]; have := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar t
  refine (Finset.sum_le_sum fun k _ ↦
    M.sum_abs_coordPartial3_meanFieldFlow_le hM hrBar hx ht k i j w).trans ?_
  rw [← Finset.mul_sum]
  have hw : ∑ k : Fin n,
      (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k w.1) ≤ 6 := by
    simp only [Finset.sum_add_distrib]
    linarith [sum_interactionWeight_left_le_two i.1, sum_interactionWeight_left_le_two j.1,
      sum_interactionWeight_left_le_two w.1]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

private theorem drift3_ord2_ord1_ord1_bound (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (k : Fin n) (s : S) (a b c d : Fin n × S) :
    |∑ u, ∑ v, ∑ o,
        coordPartial o (coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))))
          (M.meanFieldFlow x r) *
          coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x *
          coordPartial c (fun y ↦ M.meanFieldFlow y r v) x *
          coordPartial d (fun y ↦ M.meanFieldFlow y r o) x| ≤
      (12 * driftDerivConst S dMax rBar 3 * phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
        phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3) *
        (interactionWeight k a.1 + interactionWeight k b.1 +
          interactionWeight k c.1 + interactionWeight k d.1) := by
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  exact (M.drift3_contraction_of_bounds hM hrBar k s (M.meanFieldFlow_mem_simplexHull hx hr0)
    (a := 1) (fun u ↦ coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x)
    (fun v ↦ coordPartial c (fun y ↦ M.meanFieldFlow y r v) x)
    (fun o ↦ coordPartial d (fun y ↦ M.meanFieldFlow y r o) x)
    (K := 12 * phiDerivConst1 (Fintype.card S) dMax rBar t ^ 2 *
      phiDerivConst2 (Fintype.card S) dMax rBar t) hK₂ hK₁ (by norm_num : (0 : ℝ) < 2)
    (by linarith [one_div_le_interactionWeight k a.1, one_div_le_interactionWeight k b.1,
      show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (one_div_le_interactionWeight k c.1) (one_div_le_interactionWeight k d.1)
    (M.ord2_slice_le_at hM hrBar hx hr0 hrt k a b) (M.ord2_univ_le_at hM hrBar hx hr0 hrt a b)
    (M.ord1_slice_le_at hM hrBar hx hr0 hrt k c) (M.ord1_univ_le_at hM hrBar hx hr0 hrt c)
    (M.ord1_slice_le_at hM hrBar hx hr0 hrt k d) (M.ord1_univ_le_at hM hrBar hx hr0 hrt d)
    (by nlinarith [pow_nonneg hK₁ 2]) (by nlinarith [pow_nonneg hK₁ 2])).trans_eq (by ring)

private theorem drift2_ord3_ord1_bound (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (k : Fin n) (s : S) (a b c d : Fin n × S) :
    |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) (M.meanFieldFlow x r) *
        coordPartial a (coordPartial b (coordPartial c (fun y ↦ M.meanFieldFlow y r u))) x *
        coordPartial d (fun y ↦ M.meanFieldFlow y r v) x| ≤
      (12 * driftDerivConst S dMax rBar 2 * phiDerivConst1 (Fintype.card S) dMax rBar t *
        phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3) *
        (interactionWeight k a.1 + interactionWeight k b.1 +
          interactionWeight k c.1 + interactionWeight k d.1) := by
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar t
  have hK₃r := phiDerivConst3_mono (Fintype.card S) dMax hrBar hrt
  have hw : 0 ≤ interactionWeight k a.1 + interactionWeight k b.1 + interactionWeight k c.1 := by
    linarith [interactionWeight_nonneg k a.1, interactionWeight_nonneg k b.1,
      interactionWeight_nonneg k c.1]
  exact (M.drift2_contraction_of_bounds hM hrBar k s (M.meanFieldFlow_mem_simplexHull hx hr0)
    (a := 2) (b := 0)
    (fun u ↦ coordPartial a (coordPartial b (coordPartial c (fun y ↦ M.meanFieldFlow y r u))) x)
    (fun v ↦ coordPartial d (fun y ↦ M.meanFieldFlow y r v) x)
    (C := 12 * phiDerivConst1 (Fintype.card S) dMax rBar t *
      phiDerivConst3 (Fintype.card S) dMax rBar t) hK₃ hK₁ (by norm_num : (0 : ℝ) < 3) zero_lt_one
    (by linarith [one_div_le_interactionWeight k a.1, one_div_le_interactionWeight k b.1,
      one_div_le_interactionWeight k c.1,
      show (3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (one_div_le_interactionWeight k d.1)
    ((M.sum_abs_coordPartial3_meanFieldFlow_le hM hrBar hx hr0 k a b c).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK₃r (by positivity)) hw))
    ((M.sum_univ_abs_coordPartial3_meanFieldFlow_le hM hrBar hx hr0 a b c).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (by simpa using M.ord1_slice_le_at hM hrBar hx hr0 hrt k d)
    (by simpa using M.ord1_univ_le_at hM hrBar hx hr0 hrt d)
    (by nlinarith) (by nlinarith)).trans_eq (by ring)

private theorem drift2_ord2_ord2_bound (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ}
    (hx : x ∈ simplexHull n S) {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (k : Fin n) (s : S) (a b c d : Fin n × S) :
    |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k, s))) (M.meanFieldFlow x r) *
        coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x *
        coordPartial c (coordPartial d (fun y ↦ M.meanFieldFlow y r v)) x| ≤
      (8 * driftDerivConst S dMax rBar 2 * phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2 /
        (n : ℝ) ^ 3) *
        (interactionWeight k a.1 + interactionWeight k b.1 +
          interactionWeight k c.1 + interactionWeight k d.1) := by
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  exact (M.drift2_contraction_of_bounds hM hrBar k s (M.meanFieldFlow_mem_simplexHull hx hr0)
    (a := 1) (b := 1) (fun u ↦ coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x)
    (fun v ↦ coordPartial c (coordPartial d (fun y ↦ M.meanFieldFlow y r v)) x)
    (C := 8 * phiDerivConst2 (Fintype.card S) dMax rBar t ^ 2)
    hK₂ hK₂ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by linarith [one_div_le_interactionWeight k a.1, one_div_le_interactionWeight k b.1,
      show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (by linarith [one_div_le_interactionWeight k c.1, one_div_le_interactionWeight k d.1,
      show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (M.ord2_slice_le_at hM hrBar hx hr0 hrt k a b) (M.ord2_univ_le_at hM hrBar hx hr0 hrt a b)
    (M.ord2_slice_le_at hM hrBar hx hr0 hrt k c d) (M.ord2_univ_le_at hM hrBar hx hr0 hrt c d)
    (le_of_eq (by ring)) (le_of_eq (by ring))).trans_eq (by ring)

/-- Unified fourth-order sensitivity bound (`\label{lemma:properties_phi}`, `(a.4)` and `(b.4)`). -/
theorem sum_abs_coordPartial4_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (i j w l : Fin n × S) :
    ∑ s : S, |coordPartial i (coordPartial j (coordPartial w (coordPartial l
        (fun y ↦ M.meanFieldFlow y t (k, s))))) x| ≤
      (phiDerivConst4 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3) *
        (interactionWeight k i.1 + interactionWeight k j.1 +
          interactionWeight k w.1 + interactionWeight k l.1) := by
  let K₁ := phiDerivConst1 (Fintype.card S) dMax rBar t
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar t
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar t
  let L₂ := driftDerivConst S dMax rBar 2; let L₃ := driftDerivConst S dMax rBar 3
  let L₄ := driftDerivConst S dMax rBar 4
  have hK₁ := phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar t
  have hL₂ := driftDerivConst_nonneg S dMax hrBar 2
  have hL₃ := driftDerivConst_nonneg S dMax hrBar 3
  have hL₄ := driftDerivConst_nonneg S dMax hrBar 4
  let C4 : ℝ := 12 * L₄ * K₁ ^ 4 + 72 * L₃ * K₁ ^ 2 * K₂ + 48 * L₂ * K₁ * K₃ + 24 * L₂ * K₂ ^ 2
  have hmain := M.flow_higher_order_gronwall hrBar hx ht (m := 4) (is := [i, j, w, l]) (by omega)
    rfl (W := fun k₁ ↦ interactionWeight k₁ i.1 + interactionWeight k₁ j.1 +
      interactionWeight k₁ w.1 + interactionWeight k₁ l.1) (C_src := C4) (by dsimp [C4]; positivity)
    (by simp only [Finset.sum_add_distrib]; norm_num
        linarith [sum_interactionWeight_left_le_two i.1, sum_interactionWeight_left_le_two j.1,
          sum_interactionWeight_left_le_two w.1, sum_interactionWeight_left_le_two l.1])
    (fun k₁ ↦ by
      push_cast; linarith [one_div_le_interactionWeight k₁ i.1, one_div_le_interactionWeight k₁ j.1,
        one_div_le_interactionWeight k₁ w.1, one_div_le_interactionWeight k₁ l.1,
        show (4 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) by ring])
    (fun k₁ ↦ by linarith [interactionWeight_nonneg k₁ i.1, interactionWeight_nonneg k₁ j.1,
      interactionWeight_nonneg k₁ w.1, interactionWeight_nonneg k₁ l.1])
    (fun k₁ s r hr ↦ by
      rw [← (M.hasDerivAt_coordPartial4_meanFieldFlow i j w l (k₁, s) hx hr.1).unique
        (M.hasDerivAt_iteratedCoordPartial_meanFieldFlow [i, j, w, l] (k₁, s) hx hr.1)]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le3 _ _ _).trans ?_)
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (sum_abs_drift1_mul_le M hM hrBar k₁ s (M.meanFieldFlow_mem_simplexHull hx hr.1) _)))
      let Wk := interactionWeight k₁ i.1 + interactionWeight k₁ j.1 +
        interactionWeight k₁ w.1 + interactionWeight k₁ l.1
      let d1 := fun a u ↦ coordPartial a (fun y ↦ M.meanFieldFlow y r u) x
      let d2 := fun a b u ↦ coordPartial a (coordPartial b (fun y ↦ M.meanFieldFlow y r u)) x
      let d3 := fun a b c u ↦
        coordPartial a (coordPartial b (coordPartial c (fun y ↦ M.meanFieldFlow y r u))) x
      have hT4 : |∑ u, ∑ v, ∑ o, ∑ q, coordPartial q (coordPartial o (coordPartial v (coordPartial u
          (fun z ↦ M.drift z (k₁, s))))) (M.meanFieldFlow x r) *
          d1 l u * d1 w v * d1 j o * d1 i q| ≤ (12 * L₄ * K₁ ^ 4 / (n : ℝ) ^ 3) * Wk := by
        have habs4 : |∑ u, ∑ v, ∑ o, ∑ q, coordPartial q (coordPartial o (coordPartial v
            (coordPartial u (fun z ↦ M.drift z (k₁, s))))) (M.meanFieldFlow x r) *
            d1 l u * d1 w v * d1 j o * d1 i q| ≤
            L₄ * ∑ u, ∑ v, ∑ o, ∑ q,
              (if u.1 = k₁ ∨ v.1 = k₁ ∨ o.1 = k₁ ∨ q.1 = k₁ then 1 / (n : ℝ) ^ 3
               else 1 / (n : ℝ) ^ 4) * |d1 l u| * |d1 w v| * |d1 j o| * |d1 i q| :=
          sum_abs_mul_le_of_le fun u ↦ sum_abs_mul_le_of_le fun v ↦
            sum_abs_mul_le_of_le fun o ↦ sum_abs_mul_le_of_le fun q ↦ by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (M.abs_coordPartial4_drift_le hM hrBar k₁ s u v o q
                    (M.meanFieldFlow_mem_simplexHull hx hr.1)) (abs_nonneg (d1 l u)))
                  (abs_nonneg (d1 w v))) (abs_nonneg (d1 j o))) (abs_nonneg (d1 i q))
        have hq := drift4_quad_contraction_le k₁ (A := d1 l) (B := d1 w) (C := d1 j) (D := d1 i)
          hK₁ (one_div_le_interactionWeight k₁ l.1) (one_div_le_interactionWeight k₁ w.1)
          (one_div_le_interactionWeight k₁ j.1) (one_div_le_interactionWeight k₁ i.1)
          (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ l)
          (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 l)
          (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ w)
          (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 w)
          (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ j)
          (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 j)
          (M.ord1_slice_le_at hM hrBar hx hr.1 hr.2 k₁ i)
          (M.ord1_univ_le_at hM hrBar hx hr.1 hr.2 i)
        exact (habs4.trans (mul_le_mul_of_nonneg_left hq hL₄)).trans_eq (by dsimp [Wk, L₄]; ring)
      have hT3 : |∑ u, ∑ v, ∑ o, coordPartial o (coordPartial v (coordPartial u
          (fun z ↦ M.drift z (k₁, s)))) (M.meanFieldFlow x r) *
          (d2 i l u * d1 w v * d1 j o + d1 l u * d2 i w v * d1 j o + d1 l u * d1 w v * d2 i j o +
           d2 j l u * d1 w v * d1 i o + d1 l u * d2 j w v * d1 i o +
           d2 w l u * d1 j v * d1 i o)| ≤ (72 * L₃ * K₁ ^ 2 * K₂ / (n : ℝ) ^ 3) * Wk := by
        let hf := M.contDiff_drift_apply (k₁, s)
        have hswap2 : ∀ A B C : Fin n × S → ℝ,
            (∑ u, ∑ v, ∑ o, coordPartial o (coordPartial v (coordPartial u
              (fun z ↦ M.drift z (k₁, s)))) (M.meanFieldFlow x r) * A u * B v * C o) =
            ∑ v, ∑ u, ∑ o, coordPartial o (coordPartial u (coordPartial v
              (fun z ↦ M.drift z (k₁, s)))) (M.meanFieldFlow x r) * B v * A u * C o :=
          fun A B C ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
            rw [show coordPartial v (coordPartial u (fun z ↦ M.drift z (k₁, s))) =
              coordPartial u (coordPartial v (fun z ↦ M.drift z (k₁, s))) from
              funext fun z ↦ coordPartial_comm hf v u z]; ring
        have hswap3 : ∀ A B C : Fin n × S → ℝ,
            (∑ u, ∑ v, ∑ o, coordPartial o (coordPartial v (coordPartial u
              (fun z ↦ M.drift z (k₁, s)))) (M.meanFieldFlow x r) * A u * B v * C o) =
            ∑ o, ∑ v, ∑ u, coordPartial u (coordPartial v (coordPartial o
              (fun z ↦ M.drift z (k₁, s)))) (M.meanFieldFlow x r) * C o * B v * A u :=
          fun A B C ↦ by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [coordPartial_comm (ContDiff.coordPartial hf) o v _,
              show coordPartial o (coordPartial u (fun z ↦ M.drift z (k₁, s))) =
                coordPartial u (coordPartial o (fun z ↦ M.drift z (k₁, s))) from
                funext fun z ↦ coordPartial_comm hf o u z,
              coordPartial_comm (ContDiff.coordPartial hf) v u _]; ring
        have h1 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i l w j
        have h2 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i w l j
        have h3 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i j w l
        have h4 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s j l w i
        have h5 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s j w l i
        have h6 := M.drift3_ord2_ord1_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s w l j i
        rw [← hswap2] at h2 h5; rw [← hswap3] at h3
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        exact (abs_add_le6 _ _ _ _ _ _).trans
          ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
            h6).trans_eq (by dsimp [Wk, L₃, K₁, K₂]; ring))
      have hT2 : |∑ u, ∑ v, coordPartial v (coordPartial u (fun z ↦ M.drift z (k₁, s)))
          (M.meanFieldFlow x r) *
          (d3 i j l u * d1 w v + d2 j l u * d2 i w v + d2 i l u * d2 j w v + d1 l u * d3 i j w v +
           d3 i w l u * d1 j v + d2 w l u * d2 i j v + d3 j w l u * d1 i v)| ≤
          ((48 * L₂ * K₁ * K₃ + 24 * L₂ * K₂ ^ 2) / (n : ℝ) ^ 3) * Wk := by
        have h1 := M.drift2_ord3_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i j l w
        have h2 := M.drift2_ord2_ord2_bound hM hrBar hx hr.1 hr.2 k₁ s j l i w
        have h3 := M.drift2_ord2_ord2_bound hM hrBar hx hr.1 hr.2 k₁ s i l j w
        have h4 := M.drift2_ord3_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i j w l
        have h5 := M.drift2_ord3_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s i w l j
        have h6 := M.drift2_ord2_ord2_bound hM hrBar hx hr.1 hr.2 k₁ s w l i j
        have h7 := M.drift2_ord3_ord1_bound hM hrBar hx hr.1 hr.2 k₁ s j w l i
        rw [← M.drift2_swap k₁ s (M.meanFieldFlow x r)] at h4
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        exact (abs_add_le7 _ _ _ _ _ _ _).trans
          ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
            h5) h6) h7).trans_eq (by dsimp [Wk, L₂, K₁, K₂, K₃]; ring))
      exact (add_le_add (add_le_add hT4 hT3) hT2).trans_eq (by dsimp [C4, Wk]; ring)) k
  simpa [phiDerivConst4, driftConstNat_eq, C4, L₂, L₃, L₄, K₁, K₂, K₃] using hmain

theorem abs_coordPartial4_meanFieldFlow_le (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) (i j w l : Fin n × S) :
    |coordPartial i (coordPartial j (coordPartial w (coordPartial l
        (fun y ↦ M.meanFieldFlow y t (k, s))))) x| ≤
      (phiDerivConst4 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3) *
        (interactionWeight k i.1 + interactionWeight k j.1 +
          interactionWeight k w.1 + interactionWeight k l.1) :=
  (Finset.single_le_sum (f := fun s' : S ↦ |coordPartial i (coordPartial j (coordPartial w
    (coordPartial l (fun y ↦ M.meanFieldFlow y t (k, s'))))) x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
    (M.sum_abs_coordPartial4_meanFieldFlow_le hM hrBar hx ht k i j w l)

/-! ### 5. Explicit Lemma E.1 Corollaries (`(a.1)–(a.4)` and `(b.1)–(b.4)`) -/

/-- Lemma E.1 `(a.1)`: `i.1 ≠ k`. -/
theorem properties_phi_a1 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i : Fin n × S) (hi : i.1 ≠ k) :
    ∑ s : S, |coordPartial i (fun y ↦ M.meanFieldFlow y t (k, s)) x| ≤
      phiDerivConst1 (Fintype.card S) dMax rBar t / (n : ℝ) := by
  have h := M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hx ht k i
  rwa [interactionWeight_of_ne (Ne.symm hi), mul_one_div] at h

/-- Lemma E.1 `(a.2)`: `i.1 ≠ k`, `j.1 ≠ k`. -/
theorem properties_phi_a2 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j : Fin n × S) (hi : i.1 ≠ k) (hj : j.1 ≠ k) :
    ∑ s : S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t (k, s))) x| ≤
      2 * phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 :=
  (M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hx ht k i j).trans_eq (by
    rw [interactionWeight_of_ne (Ne.symm hi), interactionWeight_of_ne (Ne.symm hj)]; ring)

/-- Lemma E.1 `(a.3)`: `i.1, j.1, w.1 ≠ k`. -/
theorem properties_phi_a3 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j w : Fin n × S)
    (hi : i.1 ≠ k) (hj : j.1 ≠ k) (hw : w.1 ≠ k) :
    ∑ s : S,
      |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t (k, s)))) x| ≤
      3 * phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3 :=
  (M.sum_abs_coordPartial3_meanFieldFlow_le hM hrBar hx ht k i j w).trans_eq (by
    rw [interactionWeight_of_ne (Ne.symm hi), interactionWeight_of_ne (Ne.symm hj),
      interactionWeight_of_ne (Ne.symm hw)]; ring)

/-- Lemma E.1 `(a.4)`: `i.1, j.1, w.1, l.1 ≠ k`. -/
theorem properties_phi_a4 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j w l : Fin n × S)
    (hi : i.1 ≠ k) (hj : j.1 ≠ k) (hw : w.1 ≠ k) (hl : l.1 ≠ k) :
    ∑ s : S, |coordPartial i (coordPartial j (coordPartial w (coordPartial l
        (fun y ↦ M.meanFieldFlow y t (k, s))))) x| ≤
      4 * phiDerivConst4 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 4 :=
  (M.sum_abs_coordPartial4_meanFieldFlow_le hM hrBar hx ht k i j w l).trans_eq (by
    rw [interactionWeight_of_ne (Ne.symm hi), interactionWeight_of_ne (Ne.symm hj),
      interactionWeight_of_ne (Ne.symm hw), interactionWeight_of_ne (Ne.symm hl)]; ring)

/-- Lemma E.1 `(b.1)`: arbitrary `i` (including `i.1 = k`). -/
theorem properties_phi_b1 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i : Fin n × S) :
    ∑ s : S, |coordPartial i (fun y ↦ M.meanFieldFlow y t (k, s)) x| ≤
      phiDerivConst1 (Fintype.card S) dMax rBar t :=
  (M.sum_abs_coordPartial_meanFieldFlow_le hM hrBar hx ht k i).trans (by
    simpa using mul_le_mul_of_nonneg_left (interactionWeight_le_one k i.1)
      (phiDerivConst1_nonneg (Fintype.card S) dMax hrBar t))

/-- Lemma E.1 `(b.2)`: arbitrary `i, j`. -/
theorem properties_phi_b2 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j : Fin n × S) :
    ∑ s : S, |coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y t (k, s))) x| ≤
      2 * phiDerivConst2 (Fintype.card S) dMax rBar t / (n : ℝ) := by
  have := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar t
  have hle : interactionWeight k i.1 + interactionWeight k j.1 ≤ 2 := by
    linarith [interactionWeight_le_one k i.1, interactionWeight_le_one k j.1]
  exact (M.sum_abs_coordPartial2_meanFieldFlow_le hM hrBar hx ht k i j).trans
    ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring))

/-- Lemma E.1 `(b.3)`: arbitrary `i, j, w`. -/
theorem properties_phi_b3 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j w : Fin n × S) :
    ∑ s : S,
      |coordPartial i (coordPartial j (coordPartial w (fun y ↦ M.meanFieldFlow y t (k, s)))) x| ≤
      3 * phiDerivConst3 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2 := by
  have := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar t
  have hle : interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k w.1 ≤ 3 := by
    linarith [interactionWeight_le_one k i.1, interactionWeight_le_one k j.1,
      interactionWeight_le_one k w.1]
  exact (M.sum_abs_coordPartial3_meanFieldFlow_le hM hrBar hx ht k i j w).trans
    ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring))

/-- Lemma E.1 `(b.4)`: arbitrary `i, j, w, l`. -/
theorem properties_phi_b4 (M : HeterogeneousPopulation n S dMax) {rBar : ℝ}
    (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (i j w l : Fin n × S) :
    ∑ s : S, |coordPartial i (coordPartial j (coordPartial w (coordPartial l
        (fun y ↦ M.meanFieldFlow y t (k, s))))) x| ≤
      4 * phiDerivConst4 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 3 := by
  have := phiDerivConst4_nonneg (Fintype.card S) dMax hrBar t
  have hle : interactionWeight k i.1 + interactionWeight k j.1 +
      interactionWeight k w.1 + interactionWeight k l.1 ≤ 4 := by
    linarith [interactionWeight_le_one k i.1, interactionWeight_le_one k j.1,
      interactionWeight_le_one k w.1, interactionWeight_le_one k l.1]
  exact (M.sum_abs_coordPartial4_meanFieldFlow_le hM hrBar hx ht k i j w l).trans
    ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring))

end SensitivityBounds

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
