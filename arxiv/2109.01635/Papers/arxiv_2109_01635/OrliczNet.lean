module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2109_01635.OrliczDefs
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlicz `ε`-Nets, Modular-to-Norm Preservation, and Subspace Chaining

Formalizes the finite `PMF.toOuterMeasure` union bound, modular-to-norm preservation,
volumetric Orlicz `ε`-nets of size `(3 / γ)^d`, and net-to-subspace chaining (`main.tex:521-533`)
for Braverman–Wei–Zhou (`arXiv:2109.01635`).

## Main definitions

- `Papers.arxiv_2109_01635.IsOrliczEpsNet`: `γ`-net for the weighted Orlicz unit sphere of `A`.

## Main results

- `Papers.arxiv_2109_01635.toOuterMeasure_biUnion_toReal_le`: finite union bound in `ℝ`.
- `Papers.arxiv_2109_01635.weightedOrliczNorm_approx_of_modular`: modular-to-norm preservation.
- `Papers.arxiv_2109_01635.exists_orlicz_epsNet`: `(3 / γ)^d`-sized Orlicz `γ`-net via
  `Cslib.Metric.packingNumber_closedBall_toNat_le`.
- `Papers.arxiv_2109_01635.orlicz_subspace_of_net`: net-to-subspace chaining (`main.tex:526-533`).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Metric Cslib.Probability Finset MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### Finite union bound -/

/-- Finite union bound on `PMF.toOuterMeasure` in `ℝ`. -/
theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α)
    (I : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ I, E i)).toReal ≤ ∑ i ∈ I, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := measure_union_le (μ := p.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    have htop : p.toOuterMeasure (E a) + p.toOuterMeasure (⋃ i ∈ s, E i) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
    have h2 := (ENNReal.toReal_mono htop h1).trans_eq
      (ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _))
    linarith

/-! ### Modular-to-norm preservation, Orlicz `ε`-nets, and chaining (`main.tex:521-533`) -/

/-- Modular-to-norm preservation without any `C_G` factor:
if `‖y‖_{G, w₀} = 1` and `|∑ w_i G(|y_i|) - ∑ w₀_i G(|y_i|)| ≤ δ < 1`, then
`|‖y‖_{G, w} - 1| ≤ δ`. -/
theorem weightedOrliczNorm_approx_of_modular {m : ℕ} (G : OrliczFunction) {w₀ w y : Fin m → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw : ∀ i, 0 ≤ w i) (hy : weightedOrliczNorm G w₀ y = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hmod : |weightedOrliczModular G w y 1 - weightedOrliczModular G w₀ y 1| ≤ δ) :
    |weightedOrliczNorm G w y - 1| ≤ δ := by
  have hne0 : ∃ i : Fin m, 0 < w₀ i ∧ y i ≠ 0 := by
    by_contra h
    have hz := weightedOrliczNorm_eq_zero_of_not_exists G h
    linarith
  have hmod0 : weightedOrliczModular G w₀ y 1 = 1 := by
    simpa [hy] using (weightedOrliczNorm_spec G hw₀ hne0).2.1
  rw [hmod0, abs_le] at hmod
  have hsum_lo : 1 - δ ≤ weightedOrliczModular G w y 1 := by linarith
  have hsum_hi : weightedOrliczModular G w y 1 ≤ 1 + δ := by linarith
  rw [abs_le]
  constructor
  · have h1m_pos : 0 < 1 - δ := by linarith
    have hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0 := by
      by_contra h
      have h0 : weightedOrliczModular G w y 1 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hwi : 0 < w i
        · have hyi : y i = 0 := by by_contra hne'; exact h ⟨i, hwi, hne'⟩
          simp [hyi]
        · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
          simp [hwi0]
      linarith
    obtain ⟨hα_pos, hα_eq, _⟩ := weightedOrliczNorm_spec G hw hne
    by_contra hlt
    push Not at hlt
    have hα_lt : weightedOrliczNorm G w y < 1 - δ := by linarith
    have hanti := weightedOrliczModular_strictAntiOn G hw hne hα_pos h1m_pos hα_lt
    have hmod_ge : 1 ≤ weightedOrliczModular G w y (1 - δ) := by
      have ht1 : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ h1m_pos |>.mpr (by linarith)
      have hstep : (1 - δ)⁻¹ * weightedOrliczModular G w y 1 ≤
          weightedOrliczModular G w y (1 - δ) := by
        rw [weightedOrliczModular_eq, weightedOrliczModular_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hGi : (1 - δ)⁻¹ * G (|y i| / 1) ≤ G ((1 - δ)⁻¹ * |y i|) := by
          rw [div_one]; exact G.mul_map_le_of_one_le ht1 (abs_nonneg _)
        rw [show |y i| / (1 - δ) = (1 - δ)⁻¹ * |y i| by rw [div_eq_inv_mul]]
        calc (1 - δ)⁻¹ * (w i * G (|y i| / 1))
            = w i * ((1 - δ)⁻¹ * G (|y i| / 1)) := by ring
          _ ≤ w i * G ((1 - δ)⁻¹ * |y i|) := mul_le_mul_of_nonneg_left hGi (hw i)
      have hmul : 1 ≤ (1 - δ)⁻¹ * weightedOrliczModular G w y 1 := by
        have := mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr h1m_pos.le)
        rwa [inv_mul_cancel₀ h1m_pos.ne'] at this
      exact hmul.trans hstep
    linarith
  · have h1p_pos : 0 < 1 + δ := by linarith
    have hle : weightedOrliczNorm G w y ≤ 1 + δ := by
      rw [weightedOrliczNorm_le_iff G hw h1p_pos]
      have ht0 : 0 ≤ (1 + δ)⁻¹ := inv_nonneg.mpr h1p_pos.le
      have ht1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hstep : weightedOrliczModular G w y (1 + δ) ≤
          (1 + δ)⁻¹ * weightedOrliczModular G w y 1 := by
        rw [weightedOrliczModular_eq, weightedOrliczModular_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hGi : G ((1 + δ)⁻¹ * |y i|) ≤ (1 + δ)⁻¹ * G (|y i| / 1) := by
          rw [div_one]; exact G.map_mul_le_of_le_one ht0 ht1 (abs_nonneg _)
        rw [show |y i| / (1 + δ) = (1 + δ)⁻¹ * |y i| by rw [div_eq_inv_mul]]
        calc w i * G ((1 + δ)⁻¹ * |y i|)
            ≤ w i * ((1 + δ)⁻¹ * G (|y i| / 1)) := mul_le_mul_of_nonneg_left hGi (hw i)
          _ = (1 + δ)⁻¹ * (w i * G (|y i| / 1)) := by ring
      have hmul : (1 + δ)⁻¹ * weightedOrliczModular G w y 1 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hsum_hi ht0
        rwa [inv_mul_cancel₀ h1p_pos.ne'] at this
      exact hstep.trans hmul
    linarith

theorem weightedOrliczNorm_le_mul_of_weights_le {m : ℕ} (G : OrliczFunction) {w₀ w y : Fin m → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 1 ≤ C)
    (hle : ∀ i, w i ≤ C * w₀ i) :
    weightedOrliczNorm G w y ≤ C * weightedOrliczNorm G w₀ y := by
  classical
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  by_cases hne0 : ∃ i : Fin m, 0 < w₀ i ∧ y i ≠ 0
  · obtain ⟨hα_pos, hα_eq, _⟩ := weightedOrliczNorm_spec G hw₀ hne0
    set α := weightedOrliczNorm G w₀ y
    rw [weightedOrliczNorm_le_iff G hw (mul_pos hC_pos hα_pos)]
    have hstep : weightedOrliczModular G w y (C * α) ≤ weightedOrliczModular G w₀ y α := by
      rw [weightedOrliczModular_eq, weightedOrliczModular_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hGi : G (|y i| / (C * α)) ≤ C⁻¹ * G (|y i| / α) := by
        rw [show |y i| / (C * α) = C⁻¹ * (|y i| / α) by field_simp [hC_pos.ne', hα_pos.ne']]
        exact G.map_mul_le_of_le_one (inv_nonneg.mpr hC_pos.le) (inv_le_one_of_one_le₀ hC)
          (div_nonneg (abs_nonneg _) hα_pos.le)
      calc w i * G (|y i| / (C * α))
          ≤ (C * w₀ i) * (C⁻¹ * G (|y i| / α)) :=
            mul_le_mul (hle i) hGi (G.apply_nonneg _) (mul_nonneg hC_pos.le (hw₀ i))
        _ = w₀ i * G (|y i| / α) := by field_simp [hC_pos.ne']
    exact hstep.trans hα_eq.le
  · have hne : ¬∃ i : Fin m, 0 < w i ∧ y i ≠ 0 := by
      rintro ⟨i, hwi, hyi⟩
      have h0 : w₀ i = 0 := by
        by_contra h
        exact hne0 ⟨i, lt_of_le_of_ne (hw₀ i) (Ne.symm h), hyi⟩
      have := hle i
      rw [h0, mul_zero] at this
      linarith
    rw [weightedOrliczNorm_eq_zero_of_not_exists G hne,
      weightedOrliczNorm_eq_zero_of_not_exists G hne0, mul_zero]

theorem weightedOrliczNorm_neg {m : ℕ} (G : OrliczFunction) (w y : Fin m → ℝ) :
    weightedOrliczNorm G w (-y) = weightedOrliczNorm G w y := by
  have hmod : ∀ α, weightedOrliczModular G w (-y) α = weightedOrliczModular G w y α := fun α ↦ by
    rw [weightedOrliczModular_eq, weightedOrliczModular_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hex : (∃ i : Fin m, 0 < w i ∧ (-y) i ≠ 0) ↔ (∃ i : Fin m, 0 < w i ∧ y i ≠ 0) := by
    simp
  exact weightedOrliczNorm_congr G hmod hex

theorem weightedOrliczNorm_eq_zero_iff {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    weightedOrliczNorm G w y = 0 ↔ ∀ i : Fin m, 0 < w i → y i = 0 := by
  by_cases hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
  · constructor
    · intro h0; linarith [(weightedOrliczNorm_spec G hw hne).1]
    · intro hall; obtain ⟨i, hwi, hyi⟩ := hne; exact absurd (hall i hwi) hyi
  · constructor
    · intro _ i hwi; by_contra hyi; exact hne ⟨i, hwi, hyi⟩
    · intro _; exact weightedOrliczNorm_eq_zero_of_not_exists G hne

end Papers.arxiv_2109_01635

end

/-! ### Private finite-dimensional normed carrier for `Cslib.Metric` volumetric nets -/

namespace Papers.arxiv_2109_01635

open Cslib.Metric Cslib.Probability Finset MeasureTheory
open scoped BigOperators ENNReal Matrix

private structure OrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) where
  toFun : {i : Fin n // 0 < w₀ i} → ℝ

private theorem OrliczCarrier.toFun_injective {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ} :
    Function.Injective (OrliczCarrier.toFun (n := n) (G := G) (w₀ := w₀)) := by
  rintro ⟨f⟩ ⟨g⟩ h; cases h; rfl

private noncomputable def orliczCarrierEmbed {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ}
    (x : OrliczCarrier n G w₀) : Fin n → ℝ :=
  fun i ↦ if h : 0 < w₀ i then x.toFun ⟨i, h⟩ else 0

private def orliczWPos {n : ℕ} (w₀ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (w₀ i)

private theorem orliczWPos_nonneg {n : ℕ} (w₀ : Fin n → ℝ) (i : Fin n) : 0 ≤ orliczWPos w₀ i :=
  le_max_left 0 _

private theorem orliczWPos_pos_iff {n : ℕ} (w₀ : Fin n → ℝ) (i : Fin n) :
    0 < orliczWPos w₀ i ↔ 0 < w₀ i := by
  simp [orliczWPos]

private theorem orliczWPos_eq_of_nonneg {n : ℕ} {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) :
    orliczWPos w₀ = w₀ := by
  ext i; exact max_eq_right (hw₀ i)

local instance instAddCommGroupOrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    AddCommGroup (OrliczCarrier n G w₀) where
  add x y := ⟨x.toFun + y.toFun⟩
  add_assoc _ _ _ := OrliczCarrier.toFun_injective (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := OrliczCarrier.toFun_injective (zero_add _)
  add_zero _ := OrliczCarrier.toFun_injective (add_zero _)
  nsmul k x := ⟨k • x.toFun⟩
  nsmul_zero _ := OrliczCarrier.toFun_injective (zero_nsmul _)
  nsmul_succ _ _ := OrliczCarrier.toFun_injective (succ_nsmul _ _)
  neg x := ⟨-x.toFun⟩
  zsmul k x := ⟨k • x.toFun⟩
  zsmul_zero' _ := OrliczCarrier.toFun_injective (zero_zsmul _)
  zsmul_succ' k x := OrliczCarrier.toFun_injective (by
    change ((k + 1 : ℕ) : ℤ) • x.toFun = (k : ℤ) • x.toFun + x.toFun
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' k x := OrliczCarrier.toFun_injective (negSucc_zsmul x.toFun k)
  sub x y := ⟨x.toFun - y.toFun⟩
  sub_eq_add_neg _ _ := OrliczCarrier.toFun_injective (sub_eq_add_neg _ _)
  neg_add_cancel _ := OrliczCarrier.toFun_injective (neg_add_cancel _)
  add_comm _ _ := OrliczCarrier.toFun_injective (add_comm _ _)

local instance instModuleOrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    Module ℝ (OrliczCarrier n G w₀) where
  smul c x := ⟨c • x.toFun⟩
  one_smul _ := OrliczCarrier.toFun_injective (one_smul ℝ _)
  mul_smul _ _ _ := OrliczCarrier.toFun_injective (mul_smul _ _ _)
  smul_zero _ := OrliczCarrier.toFun_injective (smul_zero _)
  smul_add _ _ _ := OrliczCarrier.toFun_injective (smul_add _ _ _)
  add_smul _ _ _ := OrliczCarrier.toFun_injective (add_smul _ _ _)
  zero_smul _ := OrliczCarrier.toFun_injective (zero_smul ℝ _)

private theorem orliczCarrierEmbed_add {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ}
    (x y : OrliczCarrier n G w₀) :
    orliczCarrierEmbed (x + y) = orliczCarrierEmbed x + orliczCarrierEmbed y := by
  ext i; simp only [orliczCarrierEmbed, Pi.add_apply]; split_ifs
  · rfl
  · simp

private theorem orliczCarrierEmbed_neg {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ}
    (x : OrliczCarrier n G w₀) :
    orliczCarrierEmbed (-x) = -orliczCarrierEmbed x := by
  ext i; simp only [orliczCarrierEmbed, Pi.neg_apply]; split_ifs
  · rfl
  · simp

private theorem orliczCarrierEmbed_smul {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ}
    (c : ℝ) (x : OrliczCarrier n G w₀) :
    orliczCarrierEmbed (c • x) = c • orliczCarrierEmbed x := by
  ext i
  simp only [orliczCarrierEmbed, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

private theorem orliczCarrierEmbed_sub {n : ℕ} {G : OrliczFunction} {w₀ : Fin n → ℝ}
    (x y : OrliczCarrier n G w₀) :
    orliczCarrierEmbed (x - y) = orliczCarrierEmbed x - orliczCarrierEmbed y := by
  ext i; simp only [orliczCarrierEmbed, Pi.sub_apply]; split_ifs
  · rfl
  · simp

noncomputable local instance instNormedAddCommGroupOrliczCarrier
    (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    NormedAddCommGroup (OrliczCarrier n G w₀) where
  norm x := weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed x)
  dist x y := weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed (x - y))
  dist_self x := by
    rw [sub_self, weightedOrliczNorm_eq_zero_iff G (orliczWPos_nonneg w₀)]
    intro i hi
    simp [orliczCarrierEmbed, (orliczWPos_pos_iff w₀ i).mp hi]
    rfl
  dist_comm x y := by
    have hneg : orliczCarrierEmbed (x - y) = -orliczCarrierEmbed (y - x) := by
      rw [orliczCarrierEmbed_sub, orliczCarrierEmbed_sub, neg_sub]
    rw [hneg, weightedOrliczNorm_neg]
  dist_triangle x y z := by
    have hsum : orliczCarrierEmbed (x - z) =
        orliczCarrierEmbed (x - y) + orliczCarrierEmbed (y - z) := by
      rw [← orliczCarrierEmbed_add, sub_add_sub_cancel]
    rw [hsum]
    exact weightedOrliczNorm_add_le G (orliczWPos_nonneg w₀) _ _
  eq_of_dist_eq_zero {x y} h := by
    rw [weightedOrliczNorm_eq_zero_iff G (orliczWPos_nonneg w₀)] at h
    apply OrliczCarrier.toFun_injective
    ext ⟨i, hi⟩
    have h1 := h i ((orliczWPos_pos_iff w₀ i).mpr hi)
    have hsub : x.toFun ⟨i, hi⟩ - y.toFun ⟨i, hi⟩ = 0 := by
      change (x - y).toFun ⟨i, hi⟩ = 0
      simpa [orliczCarrierEmbed, hi] using h1
    linarith
  dist_eq x y := by
    have heq : x - y = -(-x + y) := by abel
    rw [heq, orliczCarrierEmbed_neg, weightedOrliczNorm_neg]

local instance instNormedSpaceOrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    NormedSpace ℝ (OrliczCarrier n G w₀) where
  toModule := instModuleOrliczCarrier n G w₀
  norm_smul_le c x := by
    change weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed (c • x)) ≤
      ‖c‖ * weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed x)
    rw [orliczCarrierEmbed_smul, weightedOrliczNorm_smul G (orliczWPos_nonneg w₀),
      Real.norm_eq_abs]

private def equivPiOrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    OrliczCarrier n G w₀ ≃ₗ[ℝ] ({i : Fin n // 0 < w₀ i} → ℝ) where
  toFun := OrliczCarrier.toFun
  invFun := OrliczCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance instFiniteDimensionalOrliczCarrier (n : ℕ) (G : OrliczFunction) (w₀ : Fin n → ℝ) :
    FiniteDimensional ℝ (OrliczCarrier n G w₀) :=
  Module.Finite.equiv (equivPiOrliczCarrier n G w₀).symm

public section

/-- A `γ`-net `𝒩` for the unit sphere `{A *ᵥ x | ‖A *ᵥ x‖_{G, w₀} = 1}` (`main.tex:466, 521-524`).
-/
@[expose]
def IsOrliczEpsNet {n d : ℕ} (G : OrliczFunction) (w₀ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (γ : ℝ) (𝒩 : Finset (Fin d → ℝ)) : Prop :=
  (∀ x ∈ 𝒩, weightedOrliczNorm G w₀ (A *ᵥ x) = 1) ∧
    ∀ x : Fin d → ℝ, weightedOrliczNorm G w₀ (A *ᵥ x) = 1 →
      ∃ y ∈ 𝒩, weightedOrliczNorm G w₀ (A *ᵥ (x - y)) ≤ γ

/-- Existence of an Orlicz `γ`-net of cardinality `≤ (3 / γ) ^ d` (`main.tex:521-524`), proved via
`Cslib.Metric.packingNumber_closedBall_toNat_le` on the `≤ d`-dimensional column space. -/
theorem exists_orlicz_epsNet {n d : ℕ} (G : OrliczFunction) {w₀ : Fin n → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (A : Matrix (Fin n) (Fin d) ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (3 / γ) ^ d ∧ IsOrliczEpsNet G w₀ A γ 𝒩 := by
  classical
  let L : (Fin d → ℝ) →ₗ[ℝ] OrliczCarrier n G w₀ :=
    { toFun := fun x ↦ ⟨fun i ↦ (A *ᵥ x) i.val⟩
      map_add' := fun x y ↦ by
        congr 1; ext ⟨i, _⟩; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        congr 1; ext ⟨i, _⟩; simp [Matrix.mulVec_smul] }
  have hnorm_L : ∀ x : Fin d → ℝ, ‖L x‖ = weightedOrliczNorm G w₀ (A *ᵥ x) := by
    intro x
    change weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed (L x)) = _
    rw [orliczWPos_eq_of_nonneg hw₀]
    have hmod : ∀ α, weightedOrliczModular G w₀ (orliczCarrierEmbed (L x)) α =
        weightedOrliczModular G w₀ (A *ᵥ x) α := fun α ↦ by
      rw [weightedOrliczModular_eq, weightedOrliczModular_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < w₀ i
      · simp [orliczCarrierEmbed, hi, L]
      · have h0 : w₀ i = 0 := le_antisymm (not_lt.mp hi) (hw₀ i)
        simp [h0]
    have hex : (∃ i : Fin n, 0 < w₀ i ∧ orliczCarrierEmbed (L x) i ≠ 0) ↔
        (∃ i : Fin n, 0 < w₀ i ∧ (A *ᵥ x) i ≠ 0) := by
      constructor <;> rintro ⟨i, hi, hne⟩ <;>
        exact ⟨i, hi, by simpa [orliczCarrierEmbed, hi, L] using hne⟩
    exact weightedOrliczNorm_congr G hmod hex
  let V := LinearMap.range L
  have hfin_V : Module.finrank ℝ V ≤ d :=
    (LinearMap.finrank_range_le L).trans_eq (Module.finrank_fin_fun ℝ)
  let S : Set V := Metric.sphere (0 : V) 1
  have hS_sub : S ⊆ Metric.closedBall (0 : V) 1 := Metric.sphere_subset_closedBall
  have hlt : internalCoveringNumber S γ < ⊤ :=
    (internalCoveringNumber_le_packingNumber S hγ0.le).trans_lt <|
      (packingNumber_mono hS_sub γ).trans_lt
        (packingNumber_closedBall_lt_top (0 : V) zero_le_one hγ0)
  obtain ⟨T, hT_card, hT_mem, hT_cov⟩ := exists_internalCover_of_lt_top hlt
  have hT_le : (T.card : ℝ) ≤ (3 / γ) ^ d := by
    have h1 : internalCoveringNumber S γ ≤ packingNumber (Metric.closedBall (0 : V) 1) γ :=
      (internalCoveringNumber_le_packingNumber S hγ0.le).trans (packingNumber_mono hS_sub γ)
    have h2 : T.card ≤ (packingNumber (Metric.closedBall (0 : V) 1) γ).toNat := by
      have hcard_eq : T.card = (internalCoveringNumber S γ).toNat := by
        rw [← hT_card, ENat.toNat_natCast]
      rw [hcard_eq]
      exact ENat.toNat_le_toNat h1 (packingNumber_closedBall_lt_top (0 : V) zero_le_one hγ0).ne
    have h3 : (T.card : ℝ) ≤ (1 + 2 * 1 / γ) ^ Module.finrank ℝ V :=
      (Nat.cast_le.mpr h2).trans (packingNumber_closedBall_toNat_le (0 : V) zero_le_one hγ0)
    have hbase_le : 1 + 2 * 1 / γ ≤ 3 / γ := by
      have : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
      linarith [show 2 * 1 / γ = 2 * (1 / γ) by ring, show 3 / γ = 3 * (1 / γ) by ring]
    have hbase_ge1 : 1 ≤ 3 / γ := by
      have : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
      linarith [show 3 / γ = 3 * (1 / γ) by ring]
    exact h3.trans <|
      (pow_le_pow_left₀ (by positivity) hbase_le _).trans (pow_le_pow_right₀ hbase_ge1 hfin_V)
  let pre (v : V) : Fin d → ℝ := Classical.choose v.property
  have hpre : ∀ v : V, L (pre v) = v.val := fun v ↦ Classical.choose_spec v.property
  let 𝒩 : Finset (Fin d → ℝ) := T.image pre
  refine ⟨𝒩, (Nat.cast_le.mpr Finset.card_image_le).trans hT_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [← hnorm_L, hpre v]
    have hvS := hT_mem v hv
    simpa [S, Metric.mem_sphere, dist_zero_right] using hvS
  · intro x hx
    let v : V := ⟨L x, ⟨x, rfl⟩⟩
    have hvS : v ∈ S := by
      simp [S, v, hnorm_L x, hx]
    obtain ⟨u, huT, hdist⟩ := hT_cov v hvS
    refine ⟨pre u, Finset.mem_image_of_mem pre huT, ?_⟩
    rw [← hnorm_L, map_sub, hpre u]
    simpa [dist_eq_norm, v] using hdist

/-- **Net-to-subspace chaining (`main.tex:526-533`)**:
if `w` preserves `weightedOrliczNorm G` on a `γ`-net `𝒩` within `± δ` (`γ ∈ (0, 1)`)
and `supp(w) ⊆ supp(w₀)`, then `w` preserves `weightedOrliczNorm G` on the ENTIRE column space of
`A` with upper factor `(1 + δ) / (1 - γ)` and lower factor `(1 - δ) - γ * (1 + δ) / (1 - γ)`. -/
theorem orlicz_subspace_of_net {n d : ℕ} (G : OrliczFunction) {w₀ w : Fin n → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw : ∀ i, 0 ≤ w i) (hsupp : ∀ i, w₀ i = 0 → w i = 0)
    (A : Matrix (Fin n) (Fin d) ℝ) {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 ≤ δ) {𝒩 : Finset (Fin d → ℝ)} (hnet : IsOrliczEpsNet G w₀ A γ 𝒩)
    (hacc : ∀ y ∈ 𝒩, |weightedOrliczNorm G w (A *ᵥ y) - 1| ≤ δ) (x : Fin d → ℝ) :
    ((1 - δ) - γ * ((1 + δ) / (1 - γ))) * weightedOrliczNorm G w₀ (A *ᵥ x) ≤
      weightedOrliczNorm G w (A *ᵥ x) ∧
    weightedOrliczNorm G w (A *ᵥ x) ≤
      ((1 + δ) / (1 - γ)) * weightedOrliczNorm G w₀ (A *ᵥ x) := by
  classical
  let L : (Fin d → ℝ) →ₗ[ℝ] OrliczCarrier n G w₀ :=
    { toFun := fun z ↦ ⟨fun i ↦ (A *ᵥ z) i.val⟩
      map_add' := fun u v ↦ by congr 1; ext ⟨i, _⟩; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by congr 1; ext ⟨i, _⟩; simp [Matrix.mulVec_smul] }
  have hnorm_L : ∀ z : Fin d → ℝ, ‖L z‖ = weightedOrliczNorm G w₀ (A *ᵥ z) := by
    intro z
    change weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed (L z)) = _
    rw [orliczWPos_eq_of_nonneg hw₀]
    have hmod : ∀ α, weightedOrliczModular G w₀ (orliczCarrierEmbed (L z)) α =
        weightedOrliczModular G w₀ (A *ᵥ z) α := fun α ↦ by
      rw [weightedOrliczModular_eq, weightedOrliczModular_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < w₀ i
      · simp [orliczCarrierEmbed, hi, L]
      · have h0 : w₀ i = 0 := le_antisymm (not_lt.mp hi) (hw₀ i)
        simp [h0]
    have hex : (∃ i : Fin n, 0 < w₀ i ∧ orliczCarrierEmbed (L z) i ≠ 0) ↔
        (∃ i : Fin n, 0 < w₀ i ∧ (A *ᵥ z) i ≠ 0) := by
      constructor <;> rintro ⟨i, hi, hne⟩ <;>
        exact ⟨i, hi, by simpa [orliczCarrierEmbed, hi, L] using hne⟩
    exact weightedOrliczNorm_congr G hmod hex
  let V := LinearMap.range L
  let f (v : V) : ℝ := weightedOrliczNorm G w (orliczCarrierEmbed v.val)
  have hf_eq : ∀ z : Fin d → ℝ, f ⟨L z, ⟨z, rfl⟩⟩ = weightedOrliczNorm G w (A *ᵥ z) := by
    intro z
    dsimp only [f]
    have hmod : ∀ α, weightedOrliczModular G w (orliczCarrierEmbed (L z)) α =
        weightedOrliczModular G w (A *ᵥ z) α := fun α ↦ by
      rw [weightedOrliczModular_eq, weightedOrliczModular_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < w₀ i
      · simp [orliczCarrierEmbed, hi, L]
      · have h0 : w₀ i = 0 := le_antisymm (not_lt.mp hi) (hw₀ i)
        simp [hsupp i h0]
    have hex : (∃ i : Fin n, 0 < w i ∧ orliczCarrierEmbed (L z) i ≠ 0) ↔
        (∃ i : Fin n, 0 < w i ∧ (A *ᵥ z) i ≠ 0) := by
      constructor <;> rintro ⟨i, hwi, hne⟩
      · have hi : 0 < w₀ i := by
          by_contra h; exact absurd (hsupp i (le_antisymm (not_lt.mp h) (hw₀ i))) hwi.ne'
        exact ⟨i, hwi, by simpa [orliczCarrierEmbed, hi, L] using hne⟩
      · have hi : 0 < w₀ i := by
          by_contra h; exact absurd (hsupp i (le_antisymm (not_lt.mp h) (hw₀ i))) hwi.ne'
        exact ⟨i, hwi, by simpa [orliczCarrierEmbed, hi, L] using hne⟩
    exact weightedOrliczNorm_congr G hmod hex
  set C_lip : ℝ := 1 + ∑ i : Fin n, if 0 < w₀ i then w i / w₀ i else 0
  have hC_ge1 : 1 ≤ C_lip := by
    have hnn : 0 ≤ ∑ i : Fin n, if 0 < w₀ i then w i / w₀ i else 0 :=
      Finset.sum_nonneg fun i _ ↦ by
        split_ifs with h
        · exact div_nonneg (hw i) h.le
        · exact le_rfl
    linarith
  have hw_le_C : ∀ i : Fin n, w i ≤ C_lip * w₀ i := by
    intro i
    by_cases hi : 0 < w₀ i
    · have hsingle : w i / w₀ i ≤ C_lip := by
        have h1 : w i / w₀ i ≤ ∑ j : Fin n, if 0 < w₀ j then w j / w₀ j else 0 := by
          have := Finset.single_le_sum (f := fun j : Fin n ↦ if 0 < w₀ j then w j / w₀ j else 0)
            (fun j _ ↦ by
              split_ifs with h
              · exact div_nonneg (hw j) h.le
              · exact le_rfl)
            (Finset.mem_univ i)
          simpa [hi] using this
        linarith
      exact (div_le_iff₀ hi).mp hsingle
    · have h0 : w₀ i = 0 := le_antisymm (not_lt.mp hi) (hw₀ i)
      rw [h0, hsupp i h0, mul_zero]
  have hf_le_lip : ∀ v : V, f v ≤ C_lip * ‖v‖ := by
    intro v
    change weightedOrliczNorm G w (orliczCarrierEmbed v.val) ≤
      C_lip * weightedOrliczNorm G (orliczWPos w₀) (orliczCarrierEmbed v.val)
    rw [orliczWPos_eq_of_nonneg hw₀]
    exact weightedOrliczNorm_le_mul_of_weights_le G hw₀ hw hC_ge1 hw_le_C
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / C_lip, div_pos hε (by linarith), fun u hu ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff1 : f u ≤ f v + f (u - v) := by
      dsimp only [f]
      have heq : orliczCarrierEmbed u.val = orliczCarrierEmbed v.val +
          orliczCarrierEmbed (u - v).val := by
        rw [← orliczCarrierEmbed_add]; congr 1; exact (add_sub_cancel _ _).symm
      rw [heq]; exact weightedOrliczNorm_add_le G hw _ _
    have hdiff2 : f v ≤ f u + f (u - v) := by
      dsimp only [f]
      have heq : orliczCarrierEmbed v.val = orliczCarrierEmbed u.val +
          (-orliczCarrierEmbed (u - v).val) := by
        rw [← orliczCarrierEmbed_neg, ← orliczCarrierEmbed_add]
        congr 1; change v.val = u.val + -(u.val - v.val); abel
      rw [heq]
      exact (weightedOrliczNorm_add_le G hw _ _).trans_eq (by rw [weightedOrliczNorm_neg])
    have habs : |f u - f v| ≤ f (u - v) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hlip := hf_le_lip (u - v)
    rw [dist_eq_norm] at hu
    have hlt : C_lip * ‖u - v‖ < ε := by
      have := mul_lt_mul_of_pos_left hu (by linarith : 0 < C_lip)
      rwa [mul_div_cancel₀ _ (by linarith : C_lip ≠ 0)] at this
    linarith
  by_cases hx0 : weightedOrliczNorm G w₀ (A *ᵥ x) = 0
  · have hLx0 : L x = 0 := norm_eq_zero.mp (hnorm_L x ▸ hx0)
    have hfx0 : weightedOrliczNorm G w (A *ᵥ x) = 0 := by
      have h1 : f ⟨L x, ⟨x, rfl⟩⟩ ≤ C_lip * ‖(⟨L x, ⟨x, rfl⟩⟩ : V)‖ := hf_le_lip _
      rw [hf_eq x] at h1
      have hnorm0 : ‖(⟨L x, ⟨x, rfl⟩⟩ : V)‖ = 0 := by simp [hLx0]
      rw [hnorm0, mul_zero] at h1
      exact le_antisymm h1 (weightedOrliczNorm_nonneg G hw)
    rw [hx0, hfx0, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · have hx_pos : 0 < weightedOrliczNorm G w₀ (A *ᵥ x) :=
      lt_of_le_of_ne (weightedOrliczNorm_nonneg G hw₀) (Ne.symm hx0)
    have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := by
      refine ⟨(weightedOrliczNorm G w₀ (A *ᵥ x))⁻¹ • ⟨L x, ⟨x, rfl⟩⟩, ?_⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos)]
      change (weightedOrliczNorm G w₀ (A *ᵥ x))⁻¹ * ‖L x‖ = 1
      rw [hnorm_L x, inv_mul_cancel₀ hx_pos.ne']
    have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere (0 : V) 1
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
    set M : ℝ := f v₀
    have hM_ge : ∀ z : Fin d → ℝ, weightedOrliczNorm G w (A *ᵥ z) ≤
        M * weightedOrliczNorm G w₀ (A *ᵥ z) := by
      intro z
      by_cases hz0 : weightedOrliczNorm G w₀ (A *ᵥ z) = 0
      · have hLz0 : L z = 0 := norm_eq_zero.mp (hnorm_L z ▸ hz0)
        have hfz0 : weightedOrliczNorm G w (A *ᵥ z) = 0 := by
          have h1 := hf_le_lip ⟨L z, ⟨z, rfl⟩⟩
          rw [hf_eq z] at h1
          have hnorm0 : ‖(⟨L z, ⟨z, rfl⟩⟩ : V)‖ = 0 := by simp [hLz0]
          rw [hnorm0, mul_zero] at h1
          exact le_antisymm h1 (weightedOrliczNorm_nonneg G hw)
        rw [hz0, hfz0, mul_zero]
      · have hz_pos : 0 < weightedOrliczNorm G w₀ (A *ᵥ z) :=
          lt_of_le_of_ne (weightedOrliczNorm_nonneg G hw₀) (Ne.symm hz0)
        let u : V := (weightedOrliczNorm G w₀ (A *ᵥ z))⁻¹ • ⟨L z, ⟨z, rfl⟩⟩
        have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
          simp only [u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hz_pos)]
          change (weightedOrliczNorm G w₀ (A *ᵥ z))⁻¹ * ‖L z‖ = 1
          rw [hnorm_L z, inv_mul_cancel₀ hz_pos.ne']
        have hfu_le : f u ≤ M := hv₀_max hu_mem
        have hfu_eq : f u = (weightedOrliczNorm G w₀ (A *ᵥ z))⁻¹ *
            weightedOrliczNorm G w (A *ᵥ z) := by
          have hu_eq : u = ⟨L ((weightedOrliczNorm G w₀ (A *ᵥ z))⁻¹ • z),
              ⟨(weightedOrliczNorm G w₀ (A *ᵥ z))⁻¹ • z, rfl⟩⟩ := by
            ext; simp [u, map_smul]
          rw [hu_eq, hf_eq, Matrix.mulVec_smul, weightedOrliczNorm_smul G hw,
            abs_of_pos (inv_pos.mpr hz_pos)]
        rw [hfu_eq, inv_mul_le_iff₀ hz_pos] at hfu_le
        linarith
    obtain ⟨z₀, hz₀_eq⟩ := v₀.property
    have hz₀_norm : weightedOrliczNorm G w₀ (A *ᵥ z₀) = 1 := by
      rw [← hnorm_L z₀, hz₀_eq]
      simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := hnet.2 z₀ hz₀_norm
    have hM_le : M ≤ (1 + δ) / (1 - γ) := by
      have htri : M ≤ weightedOrliczNorm G w (A *ᵥ y₀) +
          weightedOrliczNorm G w (A *ᵥ (z₀ - y₀)) := by
        have h1 : M = weightedOrliczNorm G w (A *ᵥ z₀) := by
          dsimp only [M]
          have hv0_eq : v₀ = ⟨L z₀, ⟨z₀, rfl⟩⟩ := Subtype.ext hz₀_eq.symm
          rw [hv0_eq, hf_eq]
        rw [h1, show A *ᵥ z₀ = A *ᵥ y₀ + A *ᵥ (z₀ - y₀) by rw [← Matrix.mulVec_add, add_sub_cancel]]
        exact weightedOrliczNorm_add_le G hw _ _
      have hy0_ub : weightedOrliczNorm G w (A *ᵥ y₀) ≤ 1 + δ := by
        linarith [(abs_le.mp (hacc y₀ hy₀_mem)).2]
      have hdiff_ub : weightedOrliczNorm G w (A *ᵥ (z₀ - y₀)) ≤ M * γ := by
        have hM_nn : 0 ≤ M := weightedOrliczNorm_nonneg G hw
        exact (hM_ge (z₀ - y₀)).trans (mul_le_mul_of_nonneg_left hy₀_dist hM_nn)
      have h1m_pos : 0 < 1 - γ := by linarith
      rw [le_div_iff₀ h1m_pos]
      nlinarith
    let x' : Fin d → ℝ := (weightedOrliczNorm G w₀ (A *ᵥ x))⁻¹ • x
    have hx'_norm : weightedOrliczNorm G w₀ (A *ᵥ x') = 1 := by
      dsimp only [x']
      rw [Matrix.mulVec_smul, weightedOrliczNorm_smul G hw₀, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨y, hy_mem, hy_dist⟩ := hnet.2 x' hx'_norm
    have hx'_lo : (1 - δ) - γ * ((1 + δ) / (1 - γ)) ≤ weightedOrliczNorm G w (A *ᵥ x') := by
      have htri : weightedOrliczNorm G w (A *ᵥ y) ≤ weightedOrliczNorm G w (A *ᵥ x') +
          weightedOrliczNorm G w (A *ᵥ (x' - y)) := by
        rw [show A *ᵥ y = A *ᵥ x' + -(A *ᵥ (x' - y)) by
          rw [Matrix.mulVec_sub]; ext i; simp]
        exact (weightedOrliczNorm_add_le G hw _ _).trans_eq (by rw [weightedOrliczNorm_neg])
      have hy_lb : 1 - δ ≤ weightedOrliczNorm G w (A *ᵥ y) := by
        linarith [(abs_le.mp (hacc y hy_mem)).1]
      have hdiff_ub : weightedOrliczNorm G w (A *ᵥ (x' - y)) ≤ γ * ((1 + δ) / (1 - γ)) := by
        have h1 := hM_ge (x' - y)
        have h2 : M * weightedOrliczNorm G w₀ (A *ᵥ (x' - y)) ≤ ((1 + δ) / (1 - γ)) * γ :=
          mul_le_mul hM_le hy_dist (weightedOrliczNorm_nonneg G hw₀)
            (div_nonneg (by linarith) (by linarith))
        linarith
      linarith
    have hx'_eq : weightedOrliczNorm G w (A *ᵥ x') =
        (weightedOrliczNorm G w₀ (A *ᵥ x))⁻¹ * weightedOrliczNorm G w (A *ᵥ x) := by
      dsimp only [x']
      rw [Matrix.mulVec_smul, weightedOrliczNorm_smul G hw, abs_of_pos (inv_pos.mpr hx_pos)]
    constructor
    · rw [hx'_eq, le_inv_mul_iff₀ hx_pos] at hx'_lo
      linarith
    · exact (hM_ge x).trans (mul_le_mul_of_nonneg_right hM_le hx_pos.le)

end

end Papers.arxiv_2109_01635
