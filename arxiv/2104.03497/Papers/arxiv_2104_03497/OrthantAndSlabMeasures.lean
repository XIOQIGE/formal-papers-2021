module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03497.RectangleExtremals
public import Papers.arxiv_2104_03497.LevelSetMeasure

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Exact Orthant Formulas and Exterior / Boundary-Slab Level-Set Volumes

This module proves the sign-reflection invariance of `strongMaximal`, `centeredStrongMaximal`, and
`multilinearStrongMaximal`, the exact orthant evaluations on `E'`, the exact exterior level-set
volumes (`eq22s31`, `eq38`), and the boundary-slab upper bounds (`eq22s32`, `eq22s33`) from
Qin–Wu–Xue (`arXiv:2104.03497`, v1, `QWX-210408-2.tex`:326–337, 358–375, 407–427, 615–625)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma f1_nonneg' {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε : ℝ}
    (hrε : 1 < rε) (hε : 0 < ε) (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (y : Fin n → ℝ) :
    0 ≤ f₁ y := by
  by_cases hy : y ∈ cubeBox n rε
  · exact le_trans (by positivity) (hf₁_bd y hy).1
  · rw [hf₁_out y hy]

private def signReflect {n : ℕ} (σ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ σ k * x k

private def signReflectEquiv {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := signReflect σ; invFun := signReflect σ
  left_inv y := funext fun k ↦ by rcases hσ k with h | h <;> simp [signReflect, h]
  right_inv y := funext fun k ↦ by rcases hσ k with h | h <;> simp [signReflect, h]
  measurable_toFun := measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)

private lemma signReflect_idem {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (y : Fin n → ℝ) : signReflect σ (signReflect σ y) = y := (signReflectEquiv σ hσ).left_inv y

private lemma measurePreserving_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    MeasurePreserving (signReflect σ) (volume : Measure (Fin n → ℝ)) volume := by
  refine volume_preserving_pi fun k ↦ ⟨measurable_const.mul measurable_id, ?_⟩
  rcases hσ k with hk | hk
  · rw [show HMul.hMul (σ k) = id from funext fun t ↦ by simp [hk], Measure.map_id]
  · rw [Real.map_volume_mul_left (by rw [hk]; norm_num), hk]; simp

private lemma isAxisParallelRect_preimage_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {R : Set (Fin n → ℝ)} (hR : IsAxisParallelRect n R) :
    IsAxisParallelRect n (signReflect σ ⁻¹' R) := by
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  rw [show signReflect σ ⁻¹' Set.univ.pi I = Set.univ.pi (fun k ↦ (fun t ↦ σ k * t) ⁻¹' I k) by
    ext x; simp [signReflect]]
  refine isAxisParallelRect_iff_Ioo_Icc.mpr ⟨_, fun k ↦ if σ k = 1 then a k else -b k,
    fun k ↦ if σ k = 1 then b k else -a k, fun k ↦ ?_, rfl⟩
  rcases hσ k with hk | hk
  · simpa [hk] using hab k
  · simp only [hk, show (-1 : ℝ) ≠ 1 by norm_num, ite_false, neg_mul, one_mul]
    exact ⟨by linarith [(hab k).1], fun t ht ↦ (hab k).2.1 ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun t ht ↦ by have h := (hab k).2.2 ht; exact ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private lemma setLAverage_preimage_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (u : (Fin n → ℝ) → ℝ) {R : Set (Fin n → ℝ)}
    (hR : MeasurableSet R) :
    ⨍⁻ y in R, ‖u y‖ₑ ∂volume =
      ⨍⁻ z in signReflect σ ⁻¹' R, ‖u (signReflect σ z)‖ₑ ∂volume := by
  let e := signReflectEquiv σ hσ
  have he : MeasurePreserving (⇑e) volume volume := measurePreserving_signReflect hσ
  have hint : ∫⁻ y in R, ‖u y‖ₑ ∂volume = ∫⁻ z in e ⁻¹' R, ‖u (e z)‖ₑ ∂volume := by
    rw [← lintegral_indicator hR, ← lintegral_indicator (hR.preimage e.measurable),
      ← he.lintegral_comp_emb e.measurableEmbedding (R.indicator fun y ↦ ‖u y‖ₑ)]
    refine lintegral_congr fun z ↦ ?_; by_cases hz : e z ∈ R <;> simp [hz]
  rw [setLAverage_eq, setLAverage_eq, show signReflect σ ⁻¹' R = e ⁻¹' R from rfl,
    hint, he.measure_preimage hR.nullMeasurableSet]; rfl

private lemma strongMaximal_comp_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    strongMaximal u x = strongMaximal (u ∘ signReflect σ) (signReflect σ x) := by
  have hineq (v : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
      strongMaximal v z ≤ strongMaximal (v ∘ signReflect σ) (signReflect σ z) :=
    strongMaximal_le fun R hR hzR ↦ by
      rw [setLAverage_preimage_signReflect hσ v hR.measurableSet]
      exact setLAverage_le_strongMaximal (v ∘ signReflect σ)
        (isAxisParallelRect_preimage_signReflect hσ hR)
        (by rw [Set.mem_preimage, signReflect_idem hσ z]; exact hzR)
  have hinv : (u ∘ signReflect σ) ∘ signReflect σ = u :=
    funext fun y ↦ congrArg u (signReflect_idem hσ y)
  exact le_antisymm (hineq u x)
    (by simpa [hinv, signReflect_idem hσ x] using hineq (u ∘ signReflect σ) (signReflect σ x))

private lemma centeredStrongMaximal_comp_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    centeredStrongMaximal u x = centeredStrongMaximal (u ∘ signReflect σ) (signReflect σ x) := by
  have hpre (z r : Fin n → ℝ) :
      signReflect σ ⁻¹' (Set.univ.pi fun k ↦ Set.Ioo (z k - r k) (z k + r k)) =
        Set.univ.pi fun k ↦ Set.Ioo (signReflect σ z k - r k) (signReflect σ z k + r k) := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, signReflect]
    refine forall_congr' fun k ↦ ?_; rcases hσ k with hk | hk
    · simp only [hk, one_mul]
    · simp only [hk, neg_mul, one_mul]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hineq (v : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
      centeredStrongMaximal v z ≤ centeredStrongMaximal (v ∘ signReflect σ) (signReflect σ z) :=
    centeredStrongMaximal_le fun r hr ↦ by
      rw [setLAverage_preimage_signReflect hσ v (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
        hpre z r]
      exact setLAverage_centeredOpenBox_le_centeredStrongMaximal (v ∘ signReflect σ) hr
  have hinv : (u ∘ signReflect σ) ∘ signReflect σ = u :=
    funext fun y ↦ congrArg u (signReflect_idem hσ y)
  exact le_antisymm (hineq u x)
    (by simpa [hinv, signReflect_idem hσ x] using hineq (u ∘ signReflect σ) (signReflect σ x))

private lemma multilinearStrongMaximal_comp_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (u v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multilinearStrongMaximal ![u, v] x =
      multilinearStrongMaximal ![u ∘ signReflect σ, v ∘ signReflect σ] (signReflect σ x) := by
  have hineq (a b : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : multilinearStrongMaximal ![a, b] z ≤
      multilinearStrongMaximal ![a ∘ signReflect σ, b ∘ signReflect σ] (signReflect σ z) :=
    multilinearStrongMaximal_le fun R hR hzR ↦ by
      have hp :=
        prod_setLAverage_le_multilinearStrongMaximal ![a ∘ signReflect σ, b ∘ signReflect σ]
          (isAxisParallelRect_preimage_signReflect hσ hR)
          (by rw [Set.mem_preimage, signReflect_idem hσ z]; exact hzR)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
      rwa [setLAverage_preimage_signReflect hσ a hR.measurableSet,
        setLAverage_preimage_signReflect hσ b hR.measurableSet]
  have ha : (u ∘ signReflect σ) ∘ signReflect σ = u :=
    funext fun y ↦ congrArg u (signReflect_idem hσ y)
  have hb : (v ∘ signReflect σ) ∘ signReflect σ = v :=
    funext fun y ↦ congrArg v (signReflect_idem hσ y)
  exact le_antisymm (hineq u v x) (by
    simpa [ha, hb, signReflect_idem hσ x] using
      hineq (u ∘ signReflect σ) (v ∘ signReflect σ) (signReflect σ x))

private lemma cubeBox_mem_signReflect {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {rε : ℝ} (y : Fin n → ℝ) :
    signReflect σ y ∈ cubeBox n rε ↔ y ∈ cubeBox n rε := by
  simp only [mem_cubeBox, signReflect]
  refine forall_congr' fun k ↦ ?_; rcases hσ k with hk | hk
  · simp only [hk, one_mul]
  · simp only [hk, neg_mul, one_mul]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma signReflect_box_preserve {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε : ℝ}
    {σ : Fin n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) :
    Integrable (f₁ ∘ signReflect σ) volume ∧ (∀ y ∉ cubeBox n rε, (f₁ ∘ signReflect σ) y = 0) ∧
      (∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ (f₁ ∘ signReflect σ) y ∧
        (f₁ ∘ signReflect σ) y ≤ Aε) ∧ ∫ y, (f₁ ∘ signReflect σ) y = ∫ y, f₁ y :=
  let he := measurePreserving_signReflect hσ
  ⟨he.integrable_comp_of_integrable hf₁_int,
    fun y hy ↦ hf₁_out _ ((cubeBox_mem_signReflect hσ y).not.mpr hy),
    fun y hy ↦ hf₁_bd _ ((cubeBox_mem_signReflect hσ y).mpr hy),
    he.integral_comp' (f := signReflectEquiv σ hσ) f₁⟩

private lemma strongMaximal_f1_posOrthant {n : ℕ} (hn : 1 ≤ n) {f₁ : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    {x : Fin n → ℝ} (hx : ∀ k, Rε < x k) :
    strongMaximal f₁ x = ENNReal.ofReal ((∫ y, f₁ y) / ∏ k, (x k + rε)) := by
  have hf₁_out' : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hf₁_nn := f1_nonneg' hrε hε hf₁_out hf₁_bd
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hrx : ∀ k, -rε < x k := fun k ↦ by linarith [hx k, hrR]
  have heq : rectAvg f₁ (fun _ ↦ -rε) x = (∫ y, f₁ y) / ∏ k, (x k + rε) := by
    rw [rectAvg_def, integral_f1_eq_box hf₁_out fun k ↦ (hrR.trans (hx k)).le]
    simp_rw [sub_neg_eq_add, inv_mul_eq_div]
  refine le_antisymm (strongMaximal_le fun R hR hxR ↦ ?_) ?_
  · obtain ⟨a, b, hab_lt, hab_x, havg⟩ := setLAverage_rect_eq_rectAvg hf₁_nn hf₁_int hR
    rw [havg, ← heq]
    exact ENNReal.ofReal_le_ofReal (claim_1_uncentered hn hrε hε hAε hRε hf₁_int hf₁_out' hf₁_bd'
      hx fun k ↦ ⟨(hab_x x hxR k).1, (hab_x x hxR k).2, hab_lt k⟩)
  · rw [← heq, ← setLAverage_pi_Icc_eq_ofReal_rectAvg hf₁_nn hf₁_int hrx]
    exact setLAverage_le_strongMaximal f₁ (isAxisParallelRect_pi_Icc hrx)
      fun k _ ↦ ⟨(hrx k).le, le_rfl⟩

/-- Exact formula for `strongMaximal f₁` on each sign orthant of `E'`. -/
theorem strongMaximal_f1_on_orthant {n : ℕ} (hn : 1 ≤ n) {f₁ : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    {σ x : Fin n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hx : ∀ k, Rε < σ k * x k) :
    strongMaximal f₁ x = ENNReal.ofReal ((∫ y, f₁ y) / ∏ k, (σ k * x k + rε)) := by
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  obtain ⟨hi, ho, hb, hint⟩ := signReflect_box_preserve hσ hf₁_int hf₁_out' hf₁_bd'
  rw [strongMaximal_comp_signReflect hσ f₁ x,
    strongMaximal_f1_posOrthant hn hrε hε hAε hRε hi ho hb (x := signReflect σ x) hx, hint]; rfl

private lemma centeredStrongMaximal_f1_posOrthant {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hg_int : Integrable g volume)
    (hg_out : ∀ y ∉ cubeBox n rε, g y = 0)
    (hg_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ g y ∧ g y ≤ Aε)
    {z : Fin n → ℝ} (hz : ∀ k, Rε < z k) :
    centeredStrongMaximal g z = ENNReal.ofReal ((∫ y, g y) / (2 ^ n * ∏ k, (z k + rε))) := by
  have hg_out' : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g y = 0 := fun y hy ↦
    hg_out y (by simpa only [cubeBox_def] using hy)
  have hg_bd' : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g y ∧ g y ≤ Aε := fun y hy ↦
    hg_bd y (by simpa only [cubeBox_def] using hy)
  have hg_nn := f1_nonneg' hrε hε hg_out hg_bd
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hrz : ∀ k, -rε < z k := fun k ↦ by linarith [hz k, hrR]
  have heq_main : rectAvg g (fun _ ↦ -rε) z = (∫ y, g y) / ∏ k, (z k + rε) := by
    rw [rectAvg_def, integral_f1_eq_box hg_out fun k ↦ (hrR.trans (hz k)).le]
    simp_rw [sub_neg_eq_add, inv_mul_eq_div]
  refine le_antisymm (centeredStrongMaximal_le fun rad hrad ↦ ?_) ?_
  · rw [← setLAverage_centeredClosedBox_eq_openBox g hrad,
      setLAverage_pi_Icc_eq_ofReal_rectAvg hg_nn hg_int fun k ↦ by linarith [hrad k]]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_half := setIntegral_pi_Icc_truncate_upper (a := fun k ↦ z k - rad k)
      (b := fun k ↦ z k + rad k) (x := z) hg_out (fun k ↦ (hrR.trans (hz k)).le)
      fun k ↦ by linarith [hrad k]
    have hprod_half : ∏ k, ((z k + rad k) - (z k - rad k)) =
        2 ^ n * ∏ k, (z k - (z k - rad k)) := by
      rw [show (fun k ↦ (z k + rad k) - (z k - rad k)) = fun k ↦ 2 * (z k - (z k - rad k)) by
        ext k; ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have havg_eq : rectAvg g (fun k ↦ z k - rad k) (fun k ↦ z k + rad k) =
        (2 ^ n)⁻¹ * rectAvg g (fun k ↦ z k - rad k) z := by
      rw [rectAvg_def, rectAvg_def, hint_half, hprod_half, mul_inv, mul_assoc]
    have hcl := claim_1_uncentered hn hrε hε hAε hRε hg_int hg_out' hg_bd' hz
      (a := fun k ↦ z k - rad k) (b := z)
      fun k ↦ ⟨by linarith [hrad k], le_rfl, by linarith [hrad k]⟩
    rw [havg_eq]
    calc (2 ^ n)⁻¹ * rectAvg g (fun k ↦ z k - rad k) z
        ≤ (2 ^ n)⁻¹ * rectAvg g (fun _ ↦ -rε) z := mul_le_mul_of_nonneg_left hcl (by positivity)
      _ = (∫ y, g y) / (2 ^ n * ∏ k, (z k + rε)) := by rw [heq_main]; ring
  · let rad₀ : Fin n → ℝ := fun k ↦ z k + rε
    have hrad₀ : ∀ k, 0 < rad₀ k := fun k ↦ by linarith [hrz k]
    have hint_eq : ∫ y in Set.univ.pi (fun k ↦ Set.Icc (z k - rad₀ k) (z k + rad₀ k)), g y =
        ∫ y, g y := by
      simpa [show ∀ k, z k - rad₀ k = -rε from fun k ↦ by dsimp [rad₀]; ring] using
        integral_f1_eq_box hg_out (x := fun k ↦ z k + rad₀ k) fun k ↦ by
          dsimp [rad₀]; linarith [hrR.trans (hz k)]
    have hprod_eq : ∏ k, ((z k + rad₀ k) - (z k - rad₀ k)) = 2 ^ n * ∏ k, (z k + rε) := by
      rw [show (fun k ↦ (z k + rad₀ k) - (z k - rad₀ k)) = fun k ↦ 2 * (z k + rε) by
        ext k; dsimp [rad₀]; ring, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have havg_test : rectAvg g (fun k ↦ z k - rad₀ k) (fun k ↦ z k + rad₀ k) =
        (∫ y, g y) / (2 ^ n * ∏ k, (z k + rε)) := by
      rw [rectAvg_def, hint_eq, hprod_eq, inv_mul_eq_div]
    rw [← havg_test,
      ← setLAverage_pi_Icc_eq_ofReal_rectAvg hg_nn hg_int fun k ↦ by linarith [hrad₀ k]]
    exact setLAverage_centeredClosedBox_le_centeredStrongMaximal g hrad₀

/-- Exact formula for `centeredStrongMaximal f₁` on each sign orthant of `E'`. -/
theorem centeredStrongMaximal_f1_on_orthant {n : ℕ} (hn : 1 ≤ n) {f₁ : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    {σ x : Fin n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hx : ∀ k, Rε < σ k * x k) :
    centeredStrongMaximal f₁ x =
      ENNReal.ofReal ((∫ y, f₁ y) / (2 ^ n * ∏ k, (σ k * x k + rε))) := by
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  obtain ⟨hi, ho, hb, hint⟩ := signReflect_box_preserve hσ hf₁_int hf₁_out' hf₁_bd'
  rw [centeredStrongMaximal_comp_signReflect hσ f₁ x,
    centeredStrongMaximal_f1_posOrthant hn hrε hε hAε hRε hi ho hb (z := signReflect σ x) hx, hint]
  rfl

private lemma bilinearStrongMaximal_f1_g1_posOrthant {n : ℕ} (hn : 1 ≤ n)
    {fσ gσ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hi₁ : Integrable fσ volume)
    (ho₁ : ∀ y ∉ cubeBox n rε, fσ y = 0)
    (hb₁ : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ fσ y ∧ fσ y ≤ Aε) (hi₂ : Integrable gσ volume)
    (ho₂ : ∀ y ∉ cubeBox n rε, gσ y = 0)
    (hb₂ : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ gσ y ∧ gσ y ≤ Aε)
    {z : Fin n → ℝ} (hz : ∀ k, Rε < z k) :
    multilinearStrongMaximal ![fσ, gσ] z =
      ENNReal.ofReal (((∫ y, fσ y) * (∫ y, gσ y)) / (∏ k, (z k + rε)) ^ 2) := by
  have hf_nn := f1_nonneg' hrε hε ho₁ hb₁; have hg_nn := f1_nonneg' hrε hε ho₂ hb₂
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hrz : ∀ k, -rε < z k := fun k ↦ by linarith [hz k, hrR]
  have hP_pos : 0 < ∏ k, (z k + rε) := Finset.prod_pos fun k _ ↦ by linarith [hrz k]
  refine le_antisymm ?_ ?_
  · refine (multilinearStrongMaximal_two_le_mul fσ gσ z).trans_eq ?_
    rw [strongMaximal_f1_posOrthant hn hrε hε hAε hRε hi₁ ho₁ hb₁ hz,
      strongMaximal_f1_posOrthant hn hrε hε hAε hRε hi₂ ho₂ hb₂ hz,
      ← ENNReal.ofReal_mul (div_nonneg (integral_nonneg hf_nn) hP_pos.le)]
    congr 1; ring
  · let R₀ := Set.univ.pi fun k ↦ Set.Icc (-rε) (z k)
    have havg {u : (Fin n → ℝ) → ℝ} (hu_nn : ∀ y, 0 ≤ u y) (hu_int : Integrable u volume)
        (hu_out : ∀ y ∉ cubeBox n rε, u y = 0) :
        ⨍⁻ y in R₀, ‖u y‖ₑ ∂volume = ENNReal.ofReal ((∫ y, u y) / ∏ k, (z k + rε)) := by
      rw [setLAverage_pi_Icc_eq_ofReal_rectAvg hu_nn hu_int hrz, rectAvg_def,
        integral_f1_eq_box hu_out fun k ↦ (hrR.trans (hz k)).le]
      simp_rw [sub_neg_eq_add, inv_mul_eq_div]
    rw [show ENNReal.ofReal (((∫ y, fσ y) * (∫ y, gσ y)) / (∏ k, (z k + rε)) ^ 2) =
        ∏ j : Fin 2, ⨍⁻ y in R₀, ‖![fσ, gσ] j y‖ₑ ∂volume by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [havg hf_nn hi₁ ho₁, havg hg_nn hi₂ ho₂,
        ← ENNReal.ofReal_mul (div_nonneg (integral_nonneg hf_nn) hP_pos.le)]
      congr 1; ring]
    exact prod_setLAverage_le_multilinearStrongMaximal ![fσ, gσ]
      (isAxisParallelRect_pi_Icc hrz) fun k _ ↦ ⟨(hrz k).le, le_rfl⟩

/-- Exact formula for `multilinearStrongMaximal ![f₁, g₁]` on each sign orthant of `E'`. -/
theorem bilinearStrongMaximal_f1_g1_on_orthant {n : ℕ} (hn : 1 ≤ n)
    {f₁ g₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (hg₁_int : Integrable g₁ volume)
    (hg₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g₁ y = 0)
    (hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε)
    {σ x : Fin n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hx : ∀ k, Rε < σ k * x k) :
    multilinearStrongMaximal ![f₁, g₁] x =
      ENNReal.ofReal (((∫ y, f₁ y) * (∫ y, g₁ y)) / (∏ k, (σ k * x k + rε)) ^ 2) := by
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hg₁_out' : ∀ y ∉ cubeBox n rε, g₁ y = 0 := fun y hy ↦
    hg₁_out y (by simpa only [cubeBox_def] using hy)
  have hg₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε := fun y hy ↦
    hg₁_bd y (by simpa only [cubeBox_def] using hy)
  obtain ⟨hi₁, ho₁, hb₁, hint₁⟩ := signReflect_box_preserve hσ hf₁_int hf₁_out' hf₁_bd'
  obtain ⟨hi₂, ho₂, hb₂, hint₂⟩ := signReflect_box_preserve hσ hg₁_int hg₁_out' hg₁_bd'
  rw [multilinearStrongMaximal_comp_signReflect hσ f₁ g₁ x,
    bilinearStrongMaximal_f1_g1_posOrthant hn hrε hε hAε hRε hi₁ ho₁ hb₁ hi₂ ho₂ hb₂
      (z := signReflect σ x) hx, hint₁, hint₂]; rfl

private noncomputable def orthantSign {n : ℕ} (b : Fin n → Bool) (k : Fin n) : ℝ :=
  if b k then 1 else -1

private lemma orthantSign_spec {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    orthantSign b k = 1 ∨ orthantSign b k = -1 := by
  dsimp [orthantSign]; cases b k <;> simp

private lemma measurableSet_orthant {n : ℕ} (b : Fin n → Bool) (R : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k, R < orthantSign b k * x k} := by
  rw [show {x : Fin n → ℝ | ∀ k, R < orthantSign b k * x k} =
    ⋂ k : Fin n, (fun x : Fin n → ℝ ↦ orthantSign b k * x k) ⁻¹' Set.Ioi R by ext x; simp]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ioi.preimage (measurable_const.mul (measurable_pi_apply k))

private lemma measure_exterior_inter_eq_two_pow_mul {n : ℕ} {M : (Fin n → ℝ) → ℝ≥0∞}
    (hM : Measurable M) {Rε rε t c : ℝ} (hR : 0 < Rε)
    (hiff : ∀ (b : Fin n → Bool) (x : Fin n → ℝ), (∀ k, Rε < orthantSign b k * x k) →
      (ENNReal.ofReal t < M x ↔ ∏ k, (orthantSign b k * x k + rε) < c)) :
    volume ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal t < M x}) =
      (2 : ℝ≥0∞) ^ n * volume (hyperbolicSet n Rε rε c) := by
  have hext : {x : Fin n → ℝ | ∀ k, Rε < |x k|} =
      ⋃ b : Fin n → Bool, {x | ∀ k, Rε < orthantSign b k * x k} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · intro hx; refine ⟨fun k ↦ decide (0 ≤ x k), fun k ↦ ?_⟩
      dsimp [orthantSign]; by_cases hxk : 0 ≤ x k
      · simp only [hxk, decide_true, ↓reduceIte, one_mul]; simpa [abs_of_nonneg hxk] using hx k
      · simp only [hxk, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        simpa [abs_of_neg (not_le.mp hxk)] using hx k
    · rintro ⟨b, hx⟩ k; rcases orthantSign_spec b k with h1 | h1
      · exact (hx k).trans_le (by rw [h1, one_mul]; exact le_abs_self _)
      · exact (hx k).trans_le (by rw [h1, neg_mul, one_mul]; exact neg_le_abs _)
  have hdisj : Pairwise (Disjoint on fun b : Fin n → Bool ↦
      {x : Fin n → ℝ | ∀ k, Rε < orthantSign b k * x k}) := fun b₁ b₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨k, hk⟩ : ∃ k, b₁ k ≠ b₂ k := by by_contra h; push Not at h; exact hne (funext h)
    have h1 := hx₁ k; have h2 := hx₂ k; dsimp [orthantSign] at h1 h2
    cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> simp_all <;> linarith
  rw [hext, Set.iUnion_inter, measure_iUnion
    (hdisj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left)
    fun b ↦ (measurableSet_orthant b Rε).inter (measurableSet_lt measurable_const hM)]
  have hterm : ∀ b : Fin n → Bool,
      volume ({x | ∀ k, Rε < orthantSign b k * x k} ∩ {x | ENNReal.ofReal t < M x}) =
        volume (hyperbolicSet n Rε rε c) := fun b ↦ by
    rw [show ({x | ∀ k, Rε < orthantSign b k * x k} ∩ {x | ENNReal.ofReal t < M x}) =
        {x | (∀ k, Rε < orthantSign b k * x k) ∧ ∏ k, (orthantSign b k * x k + rε) < c} by
      ext x; exact and_congr_right (hiff b x)]
    exact volume_hyperbolicSet_eq_volume_sign (orthantSign_spec b)
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact volume of `E' ∩ {x | strongMaximal f₁ x > t}` for `t > 0`. -/
theorem measure_strongMaximal_f1_inter_exterior {n : ℕ} (hn : 1 ≤ n) {f₁ : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε t : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (ht : 0 < t) :
    volume ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) =
      (2 : ℝ≥0∞) ^ n * volume (hyperbolicSet n Rε rε ((∫ y, f₁ y) / t)) := by
  have hR_pos : 0 < Rε := by rw [hRε]; positivity
  refine measure_exterior_inter_eq_two_pow_mul (measurable_strongMaximal f₁) hR_pos fun b x hx ↦ ?_
  rw [strongMaximal_f1_on_orthant hn hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    (orthantSign_spec b) hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le,
    lt_div_iff₀ (Finset.prod_pos fun k _ ↦ by linarith [hx k, hR_pos, hrε]), lt_div_iff₀ ht,
    mul_comm]

/-- Exact volume of `E' ∩ {x | centeredStrongMaximal f₁ x > t}` for `t > 0`. -/
theorem measure_centeredStrongMaximal_f1_inter_exterior {n : ℕ} (hn : 1 ≤ n)
    {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε t : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (ht : 0 < t) :
    volume ({x | ∀ k, Rε < |x k|} ∩ {x | ENNReal.ofReal t < centeredStrongMaximal f₁ x}) =
      (2 : ℝ≥0∞) ^ n * volume (hyperbolicSet n Rε rε ((∫ y, f₁ y) / (2 ^ n * t))) := by
  have hR_pos : 0 < Rε := by rw [hRε]; positivity
  refine measure_exterior_inter_eq_two_pow_mul (measurable_centeredStrongMaximal f₁)
    hR_pos fun b x hx ↦ ?_
  rw [centeredStrongMaximal_f1_on_orthant hn hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    (orthantSign_spec b) hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hP : 0 < ∏ k, (orthantSign b k * x k + rε) :=
    Finset.prod_pos fun k _ ↦ by linarith [hx k, hR_pos, hrε]
  rw [lt_div_iff₀ (mul_pos (by positivity) hP), lt_div_iff₀ (mul_pos (by positivity) ht)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact volume of `E' ∩ {x | multilinearStrongMaximal ![f₁, g₁] x > t}` for `t > 0`. -/
theorem measure_bilinearStrongMaximal_f1_g1_inter_exterior {n : ℕ} (hn : 1 ≤ n)
    {f₁ g₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε t : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (hg₁_int : Integrable g₁ volume)
    (hg₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), g₁ y = 0)
    (hg₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε) (ht : 0 < t) :
    volume ({x | ∀ k, Rε < |x k|} ∩
        {x | ENNReal.ofReal t < multilinearStrongMaximal ![f₁, g₁] x}) =
      (2 : ℝ≥0∞) ^ n *
        volume (hyperbolicSet n Rε rε (Real.sqrt (((∫ y, f₁ y) * (∫ y, g₁ y)) / t))) := by
  have hR_pos : 0 < Rε := by rw [hRε]; positivity
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hg₁_out' : ∀ y ∉ cubeBox n rε, g₁ y = 0 := fun y hy ↦
    hg₁_out y (by simpa only [cubeBox_def] using hy)
  have hg₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ g₁ y ∧ g₁ y ≤ Aε := fun y hy ↦
    hg₁_bd y (by simpa only [cubeBox_def] using hy)
  have hf_pos := integral_f1_pos hrε hε hf₁_int hf₁_out' hf₁_bd'
  have hg_pos := integral_f1_pos hrε hε hg₁_int hg₁_out' hg₁_bd'
  refine measure_exterior_inter_eq_two_pow_mul (measurable_multilinearStrongMaximal ![f₁, g₁])
    hR_pos fun b x hx ↦ ?_
  rw [bilinearStrongMaximal_f1_g1_on_orthant hn hrε hε hAε hRε hf₁_int hf₁_out hf₁_bd
    hg₁_int hg₁_out hg₁_bd (orthantSign_spec b) hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hP : 0 < ∏ k, (orthantSign b k * x k + rε) :=
    Finset.prod_pos fun k _ ↦ by linarith [hx k, hR_pos, hrε]
  rw [lt_div_iff₀ (pow_pos hP 2), mul_comm t, ← lt_div_iff₀ ht]
  exact ⟨Real.lt_sqrt_of_sq_lt,
    fun h ↦ (pow_lt_pow_left₀ h hP.le two_ne_zero).trans_eq (Real.sq_sqrt (by positivity))⟩

private lemma strongMaximal_slabDomFun_le {n : ℕ} {rε Rε Aε : ℝ} (hrε : 0 < rε) (hrR : rε < Rε)
    (hAε : 0 ≤ Aε) (S : Finset (Fin n)) {x : Fin n → ℝ} (hx : ∀ k ∉ S, Rε < x k) :
    strongMaximal (slabDomFun rε Rε Aε S) x ≤
      ENNReal.ofReal (Aε * (2 * rε) ^ (n - S.card) / ∏ k ∈ Finset.univ \ S, (x k + rε)) := by
  refine strongMaximal_le fun R hR hxR ↦ ?_
  obtain ⟨a, b, hab_lt, hab_x, havg⟩ := setLAverage_rect_eq_rectAvg (g := slabDomFun rε Rε Aε S)
    (fun y ↦ by rw [slabDomFun_def]; exact Set.indicator_nonneg (fun _ _ ↦ hAε) y)
    (by
      have heq : slabDomFun rε Rε Aε S = _ := funext (slabDomFun_def rε Rε Aε S)
      rw [heq]; exact (MemLPhi.indicator_box _ _ Aε).integrable) hR
  rw [havg]
  exact ENNReal.ofReal_le_ofReal
    (claim_2 hrε hrR hAε S hx fun k ↦ ⟨(hab_x x hxR k).1, (hab_x x hxR k).2, hab_lt k⟩)

private noncomputable def complEquivFin {n : ℕ} (S : Finset (Fin n)) :
    Fin (n - S.card) ≃ {k : Fin n // ¬(decide (k ∈ S) = true)} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_of_subtype (Finset.univ \ S) (fun _ ↦ by simp),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin])).symm

private noncomputable def memSetEquivFin {n : ℕ} (S : Finset (Fin n)) :
    Fin S.card ≃ {k : Fin n // decide (k ∈ S) = true} :=
  (Fintype.equivFinOfCardEq (Fintype.card_of_subtype S fun _ ↦ by simp)).symm

/-- Upper bound on the boundary-slab level-set measure
`|{x | ∃ k, |x_k| ≤ R_ε} ∩ {x | M_S(f₁)(x) > t}|` (`eq22s32`, `eq22s33`). -/
theorem measure_strongMaximal_f1_sdiff_exterior_le {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ}
    {rε ε Aε Rε t : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (ht : 0 < t) :
    volume ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) ≤
      ENNReal.ofReal ((2 * Rε) ^ n) +
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦
            1 ≤ S.card ∧ S.card ≤ n - 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
            volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)) := by
  have hf₁_out' : ∀ y ∉ cubeBox n rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε := fun y hy ↦
    hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hR_pos : 0 < Rε := (by linarith : 0 < rε).trans hrR
  let FS := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ n - 1)
  let piece : (S : Finset (Fin n)) → (Fin (n - S.card) → Bool) → Set (Fin n → ℝ) :=
    fun S b ↦ {x | (∀ k ∈ S, |x k| ≤ Rε) ∧ ∀ k (hk : ¬(decide (k ∈ S) = true)),
      Rε < orthantSign b ((complEquivFin S).symm ⟨k, hk⟩) * x k}
  have hcover : ({x : Fin n → ℝ | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) ⊆
      cubeBox n Rε ∪ ⋃ S ∈ FS, ⋃ b : Fin (n - S.card) → Bool,
        (piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) := by
    intro x ⟨⟨k₀, hk₀⟩, hx_t⟩; by_cases hall : ∀ k, |x k| ≤ Rε
    · exact Or.inl (mem_cubeBox.mpr fun k ↦ abs_le.mp (hall k))
    · refine Or.inr ?_; let S := Finset.univ.filter fun k ↦ |x k| ≤ Rε
      have hS_lt : S.card < n := by
        by_contra hge
        have hSuniv := Finset.eq_univ_of_card S
          (le_antisymm (Finset.card_le_univ S) (by simpa [Fintype.card_fin] using not_lt.mp hge))
        exact hall fun k ↦ (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp hSuniv k)).2
      have hS_mem : S ∈ FS := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩,
        Nat.le_sub_one_of_lt hS_lt⟩
      let b : Fin (n - S.card) → Bool := fun j ↦ decide (0 ≤ x (complEquivFin S j).1)
      refine Set.mem_iUnion₂.mpr ⟨S, hS_mem, Set.mem_iUnion.mpr ⟨b, ⟨fun k hk ↦
        (Finset.mem_filter.mp hk).2, fun k hk ↦ ?_⟩, hx_t⟩⟩
      have hgt : Rε < |x k| := lt_of_not_ge fun hle ↦
        (by simpa using hk : k ∉ S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have heq : (complEquivFin S ((complEquivFin S).symm ⟨k, hk⟩)).1 = k :=
        congrArg Subtype.val ((complEquivFin S).apply_symm_apply ⟨k, hk⟩)
      dsimp only [orthantSign, b]; simp only [heq]
      by_cases hxk : 0 ≤ x k
      · simp only [hxk, decide_true, ↓reduceIte, one_mul]; rwa [abs_of_nonneg hxk] at hgt
      · simp only [hxk, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        rwa [abs_of_neg (not_le.mp hxk)] at hgt
  have hpiece_bound : ∀ S ∈ FS, ∀ b : Fin (n - S.card) → Bool,
      volume (piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) ≤
        ENNReal.ofReal ((2 * Rε) ^ S.card) *
          volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)) := by
    intro S _ b; let eS := memSetEquivFin S; let eSc := complEquivFin S
    let σ : Fin n → ℝ := fun k ↦
      if hk : decide (k ∈ S) = true then 1 else orthantSign b (eSc.symm ⟨k, hk⟩)
    have hσ : ∀ k, σ k = 1 ∨ σ k = -1 := fun k ↦ by
      dsimp only [σ]; split_ifs <;> [exact Or.inl rfl; exact orthantSign_spec b _]
    have hσ_out : ∀ k (hk : ¬(decide (k ∈ S) = true)),
        σ k = orthantSign b (eSc.symm ⟨k, hk⟩) := fun k hk ↦ by
      dsimp only [σ]; split_ifs; rfl
    have hf₁_le_slab : ∀ y, ‖(f₁ ∘ signReflect σ) y‖ₑ ≤ ‖slabDomFun rε Rε Aε S y‖ₑ := fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy : y ∈ cubeBox n rε
      · have hyσ := (cubeBox_mem_signReflect hσ y).mpr hy
        rw [mem_cubeBox] at hy
        rw [Function.comp_apply, abs_of_nonneg (f1_nonneg' hrε hε hf₁_out' hf₁_bd' _),
          slabDomFun_def, Set.indicator_of_mem fun k _ ↦ by
            have hk := hy k; rw [Set.mem_Icc]
            split_ifs <;> constructor <;> linarith,
          abs_of_nonneg hAε.le]
        exact (hf₁_bd' _ hyσ).2
      · rw [Function.comp_apply, hf₁_out' _ ((cubeBox_mem_signReflect hσ y).not.mpr hy), abs_zero]
        exact abs_nonneg _
    let Hset : Set (Fin (n - S.card) → ℝ) :=
      {u | (∀ j, Rε < orthantSign b j * u j) ∧
        ∏ j, (orthantSign b j * u j + rε) < Aε * (2 * rε) ^ (n - S.card) / t}
    let pS : Fin n → Prop := fun k ↦ decide (k ∈ S) = true
    let Φ : (Fin n → ℝ) ≃ᵐ (Fin S.card → ℝ) × (Fin (n - S.card) → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) pS).trans
        (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eS).symm).prodCongr
          ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSc).symm))
    have hmpΦ : MeasurePreserving Φ volume volume :=
      (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eS).symm).prod
        ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eSc).symm)).comp
          (volume_preserving_piEquivPiSubtypeProd (fun _ ↦ ℝ) pS)
    have hsub : piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x} ⊆
        Φ ⁻¹' (cubeBox S.card Rε ×ˢ Hset) := by
      intro x ⟨⟨hxS, hxSc⟩, hxt⟩
      have hx' : ∀ k ∉ S, Rε < signReflect σ x k := fun k hk ↦ by
        have hk' : ¬(decide (k ∈ S) = true) := by simpa using hk
        rw [signReflect, hσ_out k hk']; exact hxSc k hk'
      have hmax_le : strongMaximal f₁ x ≤ ENNReal.ofReal (Aε * (2 * rε) ^ (n - S.card) /
            ∏ k ∈ Finset.univ \ S, (signReflect σ x k + rε)) := by
        rw [strongMaximal_comp_signReflect hσ f₁ x]
        exact (strongMaximal_mono_ae (.of_forall hf₁_le_slab) (signReflect σ x)).trans
          (strongMaximal_slabDomFun_le (by linarith) hrR hAε.le S hx')
      have hlt_real := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp (hxt.trans_le hmax_le)
      have hP_pos : 0 < ∏ k ∈ Finset.univ \ S, (signReflect σ x k + rε) :=
        Finset.prod_pos fun k hk ↦ by linarith [hx' k (Finset.mem_sdiff.mp hk).2]
      have hP_lt : ∏ k ∈ Finset.univ \ S, (signReflect σ x k + rε) <
          Aε * (2 * rε) ^ (n - S.card) / t := by
        rw [lt_div_iff₀ ht, mul_comm]; exact (lt_div_iff₀ hP_pos).mp hlt_real
      have hP_eq : ∏ k ∈ Finset.univ \ S, (signReflect σ x k + rε) =
          ∏ j : Fin (n - S.card), (orthantSign b j * (Φ x).2 j + rε) := by
        have hs : (Finset.univ \ S).attach.prod (fun k ↦ signReflect σ x k.1 + rε) =
            ∏ k : {k : Fin n // ¬(decide (k ∈ S) = true)}, (signReflect σ x k.1 + rε) :=
          Finset.prod_bij (fun k _ ↦ ⟨k.1, by simpa using (Finset.mem_sdiff.mp k.2).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext
              (congrArg (Subtype.val : {k // ¬(decide (k ∈ S) = true)} → Fin n) h))
            (fun k _ ↦ ⟨⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using k.2⟩⟩,
              Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [← Finset.prod_attach (Finset.univ \ S), hs, ← eSc.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [signReflect, hσ_out (eSc j).1 (eSc j).2, Subtype.coe_eta, eSc.symm_apply_apply]; rfl
      refine ⟨mem_cubeBox.mpr fun j ↦ abs_le.mp (hxS (eS j).1 (by simpa using (eS j).2)),
        fun j ↦ ?_, hP_eq ▸ hP_lt⟩
      change Rε < orthantSign b j * x (eSc j).1
      have h1 := hxSc (eSc j).1 (eSc j).2
      rwa [Subtype.coe_eta, eSc.symm_apply_apply] at h1
    have hH_meas : MeasurableSet Hset := (measurableSet_orthant b Rε).inter
      (measurableSet_lt (Finset.univ.measurable_prod fun j _ ↦
        (measurable_const.mul (measurable_pi_apply j)).add measurable_const) measurable_const)
    calc volume (piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x})
        ≤ volume (Φ ⁻¹' (cubeBox S.card Rε ×ˢ Hset)) := measure_mono hsub
      _ = ENNReal.ofReal ((2 * Rε) ^ S.card) *
            volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)) := by
          rw [hmpΦ.measure_preimage
              ((measurableSet_cubeBox S.card Rε).prod hH_meas).nullMeasurableSet,
            Measure.volume_eq_prod, Measure.prod_prod, volume_cubeBox S.card hR_pos.le,
            volume_hyperbolicSet_eq_volume_sign (orthantSign_spec b)]
  calc volume ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x})
      ≤ volume (cubeBox n Rε) + volume (⋃ S ∈ FS, ⋃ b : Fin (n - S.card) → Bool,
          (piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x})) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((2 * Rε) ^ n) + ∑ S ∈ FS, ∑ b : Fin (n - S.card) → Bool,
          volume (piece S b ∩ {x | ENNReal.ofReal t < strongMaximal f₁ x}) := by
        rw [volume_cubeBox n hR_pos.le]
        exact add_le_add le_rfl ((measure_biUnion_finset_le FS _).trans
          (Finset.sum_le_sum fun S _ ↦ measure_iUnion_fintype_le (μ := volume) _))
    _ ≤ ENNReal.ofReal ((2 * Rε) ^ n) +
          ∑ S ∈ FS, ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
            volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun S hS ↦ ?_)
        refine (Finset.sum_le_sum fun b _ ↦ hpiece_bound S hS b).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow,
          Nat.cast_ofNat]

/-- Upper bound on the boundary-slab level-set measure for `centeredStrongMaximal`
(`eq22s33` analogue). -/
theorem measure_centeredStrongMaximal_f1_sdiff_exterior_le {n : ℕ}
    {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε t : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (ht : 0 < t) :
    volume ({x | ∃ k, |x k| ≤ Rε} ∩ {x | ENNReal.ofReal t < centeredStrongMaximal f₁ x}) ≤
      ENNReal.ofReal ((2 * Rε) ^ n) +
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦
            1 ≤ S.card ∧ S.card ≤ n - 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n - S.card) * (2 * Rε) ^ S.card) *
            volume (hyperbolicSet (n - S.card) Rε rε (Aε * (2 * rε) ^ (n - S.card) / t)) := by
  refine (measure_mono fun x hx ↦ ?_).trans
    (measure_strongMaximal_f1_sdiff_exterior_le hrε hε hAε hRε hf₁_out hf₁_bd ht)
  exact ⟨hx.1, hx.2.trans_le (centeredStrongMaximal_le_strongMaximal f₁ x)⟩

end Papers.arxiv_2104_03497
