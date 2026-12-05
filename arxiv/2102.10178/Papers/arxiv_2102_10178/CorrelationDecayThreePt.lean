module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.GaussianSK

import Papers.arxiv_2102_10178.CorrelationDecayTwoPt

/-!
# Decay of Three-Point Correlation Functions for the SK Model ($t < \log 2$)

High-temperature $L^2$ and $L^4$ correlation decay estimates for the finite-volume
Sherrington–Kirkpatrick (SK) spin-glass three-point correlation functions $m_{ijk}^{[A, B]}$ and
conditioned two-point differences $\delta_i m_{jk}^{[A \cup \{i\}, B]}$ at $0 \le t < \log 2$,
proved uniformly in the inverse temperature $t \in [0, \log 2)$, external field $h$, removed-spin
subset $B$, and site/spin conditioning.

## Main declarations

- **Conditioned two-point difference bounds (`lm:L2bndmijk`, Remark 1)**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skDelta_skTwoPt_sq_integral_le`,
  `Papers.arxiv_2102_10178.skDelta_skTwoPt_sq_integral_le`.
- **Three-point correlation decay bounds (`lm:L2bndmijk`)**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skThreePt_sq_integral_uniform_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skThreePt_sq_integral_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skThreePt_sq_integral_le_of_hasLaw`,
  `Papers.arxiv_2102_10178.skThreePt_sq_integral_le`,
  `Papers.arxiv_2102_10178.skThreePt_pow_four_integral_rpow_le`,
  `Papers.arxiv_2102_10178.skThreePt_pow_four_integral_le`.

## Source correspondence

In `main.tex`:
- Section 3 (`lm:L2bndmijk` and Remark 1, lines 426–468):
  `exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le`,
  `exists_eps_forall_skThreePt_sq_integral_uniform_le`,
  `exists_eps_forall_skThreePt_sq_integral_le`,
  `exists_eps_forall_skThreePt_sq_integral_le_of_hasLaw`, plus $L^2$ and $L^4$ consequences.

## Formalization Notes

None. Using the row-interpolation scaling $\mu = 1/2$ in Gronwall's inequality establishes that
the constant $C_\varepsilon > 0$ is uniform in $t \in [0, \log 2)$ as stated in the prose of
`lm:L2bndmijk`, matching both $C_\varepsilon$ in the prose and $C_{t,\varepsilon}$ in the display.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology

section AlgebraicAndIntegrabilityHelpers

private lemma two_le_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma integrable_of_cont_bounded {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma integral_two_le {N : ℕ} {f : Bool → (SKBond N → ℝ) → ℝ}
    (hf : ∀ b, Integrable (f b) (skStdMeasure N)) {B : ℝ}
    (hb : ∀ b, ∫ w, f b w ∂skStdMeasure N ≤ B) :
    ∫ w, (f true w + f false w) ∂skStdMeasure N ≤ 2 * B := by
  rw [integral_add (hf true) (hf false)]; linarith [hb true, hb false]

private lemma integral_add_four_le {N : ℕ} {f₁ f₂ f₃ f₄ : (SKBond N → ℝ) → ℝ}
    (h₁ : Integrable f₁ (skStdMeasure N)) (h₂ : Integrable f₂ (skStdMeasure N))
    (h₃ : Integrable f₃ (skStdMeasure N)) (h₄ : Integrable f₄ (skStdMeasure N))
    {b₁ b₂ b₃ b₄ : ℝ} (hb₁ : ∫ w, f₁ w ∂skStdMeasure N ≤ b₁)
    (hb₂ : ∫ w, f₂ w ∂skStdMeasure N ≤ b₂) (hb₃ : ∫ w, f₃ w ∂skStdMeasure N ≤ b₃)
    (hb₄ : ∫ w, f₄ w ∂skStdMeasure N ≤ b₄) :
    ∫ w, (f₁ w + f₂ w + f₃ w + f₄ w) ∂skStdMeasure N ≤ b₁ + b₂ + b₃ + b₄ := by
  have h12 : Integrable (fun w ↦ f₁ w + f₂ w) (skStdMeasure N) := h₁.add h₂
  have h123 : Integrable (fun w ↦ f₁ w + f₂ w + f₃ w) (skStdMeasure N) := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]; linarith

private lemma skZeroRow_of_zero {N : ℕ} (s : SKBond N → ℝ) (hs : ∀ e, s e = 0)
    (w : SKBond N → ℝ) (i : Fin N) : skZeroRow (skScaledMatrix s w) i = skScaledMatrix s w := by
  have hz : skScaledMatrix s w = 0 := by
    ext x y; rw [skScaledMatrix_def, skSymMatrix_def]; split_ifs <;> simp [hs]
  ext a b; rw [hz, skZeroRow_def]; split_ifs <;> rfl

private lemma skReducedHam_zeroRow_insert_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (σ : Fin N → Bool) :
    skReducedHam (skZeroRow g i) h (insert i A) B (Function.update σ i false) =
      skReducedHam (skZeroRow g i) h (insert i A) B σ := by
  classical
  simp only [skReducedHam_def]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a < b ∧ a ∉ insert i A ∪ B ∧ b ∉ insert i A ∪ B
    · have ha : a ≠ i := by rintro rfl; exact hc.2.1 (mem_union_left B (mem_insert_self a A))
      have hb : b ≠ i := by rintro rfl; exact hc.2.2 (mem_union_left B (mem_insert_self b A))
      rw [ite_eq_left hc, ite_eq_left hc, Function.update_of_ne ha, Function.update_of_ne hb]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∉ insert i A ∪ B
    · have hai : a ≠ i := by rintro rfl; exact ha (mem_union_left B (mem_insert_self a A))
      rw [ite_eq_left ha, ite_eq_left ha, Function.update_of_ne hai]; congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_insert.mp hk with rfl | hkA
      · simp
      · have hki : k ≠ i := fun he ↦ hiA (he ▸ hkA); rw [Function.update_of_ne hki]
    · rw [ite_eq_right ha, ite_eq_right ha]

private lemma skExpect_zeroRow_insert_left_eq {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, f (Function.update σ i false) = f σ) :
    skExpect (skZeroRow g i) h (insert i A) B (Function.update τ i true) f =
      skExpect (skZeroRow g i) h (insert i A) B (Function.update τ i false) f := by
  classical
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have hmem (b₁ b₂ : Bool) {σ : Fin N → Bool}
      (hσ : σ ∈ skConfigSet (insert i A) B (Function.update τ i b₁)) :
      Function.update σ i b₂ ∈ skConfigSet (insert i A) B (Function.update τ i b₂) := by
    rw [mem_skConfigSet] at hσ ⊢
    refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp
      · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hxA)
        simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hxA)
    · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB)
      rw [Function.update_of_ne hxi]; exact hσ.2 x hxB hxA
  have hsum_eq (F : (Fin N → Bool) → ℝ) (hF : ∀ σ, F (Function.update σ i false) = F σ) :
      (∑ σ ∈ skConfigSet (insert i A) B τp, F σ) = ∑ σ ∈ skConfigSet (insert i A) B τm, F σ := by
    refine Finset.sum_bij (fun σ _ ↦ Function.update σ i false) (fun σ hσ ↦ hmem true false hσ)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_)
      (fun σ' hσ' ↦ ⟨Function.update σ' i true, hmem false true hσ', ?_⟩) (fun σ _ ↦ (hF σ).symm)
    · have h1 := (mem_skConfigSet (insert i A) B τp _).mp hσ₁ |>.1 i (mem_insert_self i A)
      have h2 := (mem_skConfigSet (insert i A) B τp _).mp hσ₂ |>.1 i (mem_insert_self i A)
      simp only [τp, Function.update_self] at h1 h2; ext x; by_cases hx : x = i
      · subst hx; exact h1.trans h2.symm
      · simpa [Function.update_of_ne hx] using congrFun heq x
    · have hs := (mem_skConfigSet (insert i A) B τm _).mp hσ' |>.1 i (mem_insert_self i A)
      simp only [τm, Function.update_self] at hs; ext x; by_cases hx : x = i <;> simp [hx, hs]
  rw [skExpect_def, skExpect_def]; apply congrArg₂ (· / ·)
  · exact hsum_eq _ fun σ ↦ by
      simp only [skWeight_def, skReducedHam_zeroRow_insert_left g h hiA σ, hf σ]
  · simp only [skPartition_def]
    exact hsum_eq _ fun σ ↦ by simp only [skWeight_def, skReducedHam_zeroRow_insert_left g h hiA σ]

private lemma skTwoPt_zeroRow_insert_left_eq {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i j k : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (hij : j ≠ i) (hik : k ≠ i) (τ : Fin N → Bool) :
    skDelta i (fun τ' ↦ skTwoPt (skZeroRow g i) h (insert i A) B τ' j k) τ = 0 := by
  rw [skDelta_def, skTwoPt_def, skTwoPt_def, skMag_def, skMag_def, skMag_def, skMag_def,
    skExpect_zeroRow_insert_left_eq g h hiA hiB τ (f := fun σ ↦ isingSpin (σ j) * isingSpin (σ k))
      (fun σ ↦ by rw [Function.update_of_ne hij, Function.update_of_ne hik]),
    skExpect_zeroRow_insert_left_eq g h hiA hiB τ (f := fun σ ↦ isingSpin (σ j))
      (fun σ ↦ by rw [Function.update_of_ne hij]),
    skExpect_zeroRow_insert_left_eq g h hiA hiB τ (f := fun σ ↦ isingSpin (σ k))
      (fun σ ↦ by rw [Function.update_of_ne hik])]
  ring

private lemma skTwoPt_bondUpdate_insert_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i l : Fin N} (hil : i ≠ l) (hl : l ∈ A ∪ B)
    (τ : Fin N → Bool) (j k : Fin N) (y : ℝ) :
    skTwoPt (skBondUpdate g i l y) h (insert i A) B τ j k =
      skTwoPt (skBondUpdate g i l 0) h (insert i A) B τ j k := by
  by_cases hlA : l ∈ A
  · have hi_in : i ∈ insert i A := mem_insert_self i A
    have hl_in : l ∈ insert i A := mem_insert_of_mem hlA
    rw [skTwoPt_def, skTwoPt_def, skMag_def, skMag_def, skMag_def, skMag_def]
    congr 1
    · exact skExpect_bondUpdate_of_mem_left g h hil hi_in hl_in τ _ y
    · congr 1 <;> exact skExpect_bondUpdate_of_mem_left g h hil hi_in hl_in τ _ y
  · have hlB : l ∈ B := (Finset.mem_union.mp hl).resolve_left hlA
    have hlBA : l ∈ B \ insert i A := Finset.mem_sdiff.mpr ⟨hlB, fun hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hlA' <;> [exact hil rfl; exact hlA hlA']⟩
    exact skTwoPt_bondUpdate_of_mem_right g h hil (Or.inr hlBA) τ j k y

private lemma skThreePt_eq_zero_of_mem_union {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hi : i ∈ A ∪ B) (τ : Fin N → Bool) (j k : Fin N) :
    skThreePt g h A B τ i j k = 0 := by
  have ⟨c, hc⟩ : ∃ c : ℝ, ∀ σ ∈ skConfigSet A B τ, isingSpin (σ i) = c := by
    by_cases hiA : i ∈ A
    · exact ⟨isingSpin (τ i), fun σ hσ ↦ by rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]⟩
    · exact ⟨1, fun σ hσ ↦ by
        rw [(mem_skConfigSet A B τ σ).mp hσ |>.2 i ((mem_union.mp hi).resolve_left hiA) hiA,
          isingSpin_true]⟩
  have hmag : skMag g h A B τ i = c := by
    rw [skMag_def, ← skExpect_const g h A B τ c]
    exact skExpect_congr_fun g h A B τ fun σ hσ ↦ hc σ hσ
  rw [skThreePt_def, ← skExpect_const g h A B τ 0]
  exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by rw [hc σ hσ, hmag, sub_self, zero_mul, zero_mul]

private lemma integrable_skDelta_skMag_rpow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w ↦ |skDelta i (fun τ' ↦
      skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| ^ (2 + ε)) (skStdMeasure N) :=
  integrable_of_cont_bounded ((((contDiff_skDelta (n := 0) i
    (fun τ' ↦ contDiff_skMag h (insert i A) B τ' j) τ).continuous.comp
    (continuous_skScaledMatrix s)).abs).rpow_const fun _ ↦ Or.inr (by linarith)) (M := 1)
    fun w ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) (abs_skDelta_le i τ
        (abs_skMag_le_one _ h (insert i A) B _ j) (abs_skMag_le_one _ h (insert i A) B _ j))
        (by linarith)

private lemma integrable_skTwoPt_rpow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w ↦ |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε)) (skStdMeasure N) :=
  integrable_of_cont_bounded ((((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.comp
    (continuous_skScaledMatrix s)).abs).rpow_const fun _ ↦ Or.inr (by linarith))
    (M := (2 : ℝ) ^ (2 + ε)) fun w ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_skTwoPt_le _ h A B τ i j) (by linarith)

private lemma pow_four_integral_rpow_le_of_rpow_integral_le {N : ℕ} {ε C M : ℝ}
    (hε2 : ε ≤ 2) (hM : 0 ≤ M) {X : (SKBond N → ℝ) → ℝ}
    (hX4 : Integrable (fun w ↦ (X w) ^ 4) (skStdMeasure N))
    (hXp : Integrable (fun w ↦ |X w| ^ (2 + ε)) (skStdMeasure N)) (hX_bd : ∀ w, |X w| ≤ M)
    (hbd : ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (X w) ^ 4 ∂skStdMeasure N ≤ (M ^ (2 - ε) * C) / (N : ℝ) ^ (1 + ε / 2) := by
  have hpt (w : SKBond N → ℝ) : (X w) ^ 4 ≤ M ^ (2 - ε) * |X w| ^ (2 + ε) := by
    rcases eq_or_ne (X w) 0 with hw | hw
    · rw [hw]; norm_num; positivity
    · have hpos : 0 < |X w| := abs_pos.mpr hw
      have h4 : (X w) ^ 4 = |X w| ^ (4 : ℝ) := by
        rw [show (X w) ^ 4 = |X w| ^ (4 : ℕ) by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs], ← Real.rpow_natCast]
        norm_num
      rw [h4, show |X w| ^ (4 : ℝ) = |X w| ^ (2 - ε) * |X w| ^ (2 + ε) by
        rw [← Real.rpow_add hpos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hX_bd w) (by linarith)) (Real.rpow_nonneg hpos.le _)
  have himono := integral_mono hX4 (hXp.const_mul _) hpt; rw [integral_const_mul] at himono
  exact himono.trans ((mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hM _)).trans_eq (by ring))

private lemma skTwoPt_pow4_rpow_le {N : ℕ} (s : SKBond N → ℝ) (h : ℝ) (A B : Finset (Fin N))
    (a b : Fin N) (τ : Fin N → Bool) {ε C : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hbd : ∫ w, |skTwoPt (skScaledMatrix s w) h A B τ a b| ^ (2 + ε) ∂skStdMeasure N ≤
      C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ a b) ^ 4 ∂skStdMeasure N ≤
      ((2 : ℝ) ^ (2 - ε) * C) / (N : ℝ) ^ (1 + ε / 2) :=
  pow_four_integral_rpow_le_of_rpow_integral_le hε2 zero_le_two
    (integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_skTwoPt h A B τ a b).pow 4))
    (integrable_skTwoPt_rpow s h A B a b τ hε0) (fun _ ↦ abs_skTwoPt_le _ h A B τ a b) hbd

private lemma skDelta_skMag_pow4_rpow_le {N : ℕ} (s : SKBond N → ℝ) (h : ℝ) (A B : Finset (Fin N))
    (l j : Fin N) (τ : Fin N → Bool) {ε C : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hbd : ∫ w, |skDelta l (fun τ' ↦ skMag (skScaledMatrix s w) h (insert l A) B τ' j) τ| ^
      (2 + ε) ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (skDelta l (fun τ' ↦ skMag (skScaledMatrix s w) h (insert l A) B τ' j) τ) ^ 4
      ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  have h4 := integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_skDelta l
    (fun τ' ↦ polyDerivBounded_skMag h (insert l A) B τ' j) τ).pow 4)
  simpa only [Real.one_rpow, one_mul] using pow_four_integral_rpow_le_of_rpow_integral_le hε2
    zero_le_one h4 (integrable_skDelta_skMag_rpow s h A B l j τ hε0)
    (fun _ ↦ abs_skDelta_le l τ (abs_skMag_le_one _ h (insert l A) B _ j)
      (abs_skMag_le_one _ h (insert l A) B _ j)) hbd

private lemma div_rpow_le_div {N : ℕ} {i j : Fin N} (hij : i ≠ j) {ε C : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C) {x : ℝ} (hx : x ≤ C / (N : ℝ) ^ (1 + ε / 2)) : x ≤ C / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 1 ≤ N)
  have hNpow : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [Real.rpow_one] at hNpow; exact hx.trans (div_le_div_of_nonneg_left hC (by positivity) hNpow)

private lemma skTwoPt_sq_integral_uniform_le :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
          ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_uniform_le
  let ε : ℝ := ε₀ / 2; have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨1 + C, by positivity, fun N h t ht s hs A B i j hij τ ↦ ?_⟩
  have hN : (0 : ℝ) < N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 0 < N)
  have hX2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skTwoPt h A B τ i j).sq)
  have hXp := integrable_skTwoPt_rpow s h A B i j τ hε.1
  have hpt (w : SKBond N → ℝ) : (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2 ≤
      1 / (N : ℝ) + (N : ℝ) ^ (ε / 2) * |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) := by
    rcases le_or_gt ((N : ℝ) * (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2) 1 with hle | hgt
    · have hx : (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2 ≤ 1 / (N : ℝ) :=
        (le_div_iff₀ hN).mpr (by linarith)
      linarith [mul_nonneg (Real.rpow_nonneg hN.le (ε / 2))
        (Real.rpow_nonneg (abs_nonneg (skTwoPt (skScaledMatrix s w) h A B τ i j)) (2 + ε))]
    · have hpow := Real.rpow_le_rpow_of_exponent_le hgt.le
        (by linarith [hε.1] : (1 : ℝ) ≤ 1 + ε / 2)
      rw [Real.rpow_one, Real.mul_rpow hN.le (sq_nonneg _), show (skTwoPt (skScaledMatrix s w)
          h A B τ i j) ^ 2 = |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 : ℝ) by
          rw [Real.rpow_two, sq_abs], ← Real.rpow_mul (abs_nonneg _),
        show (2 : ℝ) * (1 + ε / 2) = 2 + ε by ring, Real.rpow_add hN, Real.rpow_one] at hpow
      linarith [le_of_mul_le_mul_left (by simpa [mul_assoc] using hpow) hN,
        div_nonneg zero_le_one hN.le]
  have hsum : Integrable (fun w ↦ 1 / (N : ℝ) + (N : ℝ) ^ (ε / 2) *
      |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε)) (skStdMeasure N) :=
    (integrable_const _).add (hXp.const_mul _)
  have himono := integral_mono hX2 hsum hpt
  rw [integral_add (integrable_const _) (hXp.const_mul _), integral_const, integral_const_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at himono
  have hN_mul : (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) = C / (N : ℝ) := by
    rw [show (1 + ε / 2 : ℝ) = 1 + ε / 2 from rfl, Real.rpow_add hN, Real.rpow_one]
    have hNe : (N : ℝ) ^ (ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'; field_simp [hN.ne', hNe]
  calc _ ≤ 1 / (N : ℝ) + (N : ℝ) ^ (ε / 2) * ∫ w,
          |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) ∂skStdMeasure N := himono
    _ ≤ 1 / (N : ℝ) + (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) := by
          gcongr; exact hbdC N h ht hs A B hij τ
    _ = (1 + C) / (N : ℝ) := by rw [hN_mul, add_div]

private lemma offdiag_deriv_deriv_sq_le {Z mp mm T3p T3m T2jlp T2jlm T2lkp T2lkm
    Dp Dm djmjp djmjm : ℝ} (hmp : |mp| ≤ 1) (hmm : |mm| ≤ 1)
    (hT3p : T3p = (1 - mp ^ 2) * Dp - 2 * mp * T2lkp * djmjp)
    (hT3m : T3m = (1 - mm ^ 2) * Dm - 2 * mm * T2lkm * djmjm) :
    2 * ((1 / 2 : ℝ) * (T3p + T3m)) ^ 2 + 2 * Z * (-2 * ((1 / 2 : ℝ) *
        ((mp * T3p + T2jlp * T2lkp) - (mm * T3m + T2jlm * T2lkm)))) ≤
      1.01 * Z ^ 2 + 1.01 * (Dp ^ 2 + Dm ^ 2) +
        706 * (T2jlp ^ 4 + T2jlm ^ 4 + T2lkp ^ 4 + T2lkm ^ 4 + djmjp ^ 4 + djmjm ^ 4) := by
  have branch (m D T3 mlk djmj : ℝ) (hm : |m| ≤ 1)
      (hT : T3 = (1 - m ^ 2) * D - 2 * m * mlk * djmj) :
      (1 + 2 * m ^ 2) * T3 ^ 2 ≤ 1.01 * D ^ 2 + 606 * (mlk ^ 4 + djmj ^ 4) := by
    have hm2 : m ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
    let u : ℝ := (1 - m ^ 2) * D; let v : ℝ := 2 * m * mlk * djmj
    have huv : T3 ^ 2 ≤ 1.01 * u ^ 2 + 101 * v ^ 2 := by
      rw [hT]; nlinarith [sq_nonneg (0.1 * u + 10 * v)]
    have hpoly : (1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg (m ^ 2)) (by linarith only [hm2] : 0 ≤ 3 - 2 * m ^ 2),
        show 1 - (1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2 = m ^ 4 * (3 - 2 * m ^ 2) by ring]
    have ht1 : (1 + 2 * m ^ 2) * (1.01 * u ^ 2) ≤ 1.01 * D ^ 2 := by
      rw [show (1 + 2 * m ^ 2) * (1.01 * u ^ 2) =
        1.01 * ((1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2) * D ^ 2 by dsimp [u]; ring]
      nlinarith [sq_nonneg D]
    have ht2 : (1 + 2 * m ^ 2) * (101 * v ^ 2) ≤ 606 * (mlk ^ 4 + djmj ^ 4) := by
      have hm_prod : (1 + 2 * m ^ 2) * m ^ 2 ≤ 3 := by nlinarith [sq_nonneg m]
      have hsq_amgm : 2 * mlk ^ 2 * djmj ^ 2 ≤ mlk ^ 4 + djmj ^ 4 := by
        nlinarith [sq_nonneg (mlk ^ 2 - djmj ^ 2)]
      rw [show (1 + 2 * m ^ 2) * (101 * v ^ 2) =
        404 * ((1 + 2 * m ^ 2) * m ^ 2) * (mlk ^ 2 * djmj ^ 2) by dsimp [v]; ring]
      nlinarith [sq_nonneg (mlk * djmj)]
    have hmul := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 1 + 2 * m ^ 2); linarith
  have h1 : (1 / 2 : ℝ) * (T3p + T3m) ^ 2 ≤ T3p ^ 2 + T3m ^ 2 := by
    nlinarith [sq_nonneg (T3p - T3m)]
  have h2p : -2 * Z * mp * T3p ≤ (1 / 2 : ℝ) * Z ^ 2 + 2 * mp ^ 2 * T3p ^ 2 := by
    nlinarith [sq_nonneg (Z + 2 * mp * T3p)]
  have h2m : 2 * Z * mm * T3m ≤ (1 / 2 : ℝ) * Z ^ 2 + 2 * mm ^ 2 * T3m ^ 2 := by
    nlinarith [sq_nonneg (Z - 2 * mm * T3m)]
  have h3p : -2 * Z * (T2jlp * T2lkp) ≤ 0.005 * Z ^ 2 + 100 * (T2jlp ^ 4 + T2lkp ^ 4) := by
    nlinarith [sq_nonneg (Z + 200 * T2jlp * T2lkp), sq_nonneg (T2jlp ^ 2 - T2lkp ^ 2)]
  have h3m : 2 * Z * (T2jlm * T2lkm) ≤ 0.005 * Z ^ 2 + 100 * (T2jlm ^ 4 + T2lkm ^ 4) := by
    nlinarith [sq_nonneg (Z - 200 * T2jlm * T2lkm), sq_nonneg (T2jlm ^ 2 - T2lkm ^ 2)]
  have hexpand : 2 * ((1 / 2 : ℝ) * (T3p + T3m)) ^ 2 + 2 * Z * (-2 * ((1 / 2 : ℝ) *
      ((mp * T3p + T2jlp * T2lkp) - (mm * T3m + T2jlm * T2lkm)))) =
      (1 / 2 : ℝ) * (T3p + T3m) ^ 2 + (-2 * Z * mp * T3p) + (2 * Z * mm * T3m) +
        (-2 * Z * (T2jlp * T2lkp)) + (2 * Z * (T2jlm * T2lkm)) := by ring
  linarith only [hexpand, h1, h2p, h2m, h3p, h3m, branch mp Dp T3p T2lkp djmjp hmp hT3p,
    branch mm Dm T3m T2lkm djmjm hmm hT3m, show (0 : ℝ) ≤ T2jlp ^ 4 by positivity,
    show (0 : ℝ) ≤ T2jlm ^ 4 by positivity, show (0 : ℝ) ≤ djmjp ^ 4 by positivity,
    show (0 : ℝ) ≤ djmjm ^ 4 by positivity]

end AlgebraicAndIntegrabilityHelpers

section RowInterpolationAndInduction

private lemma deriv_deriv_sq_skDelta_skTwoPt_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i l : Fin N} (hil : i ≠ l) (hlAB : l ∈ A ∪ B) (τ : Fin N → Bool)
    (j k : Fin N) :
    deriv (deriv (fun y ↦
        (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ) ^ 2))
      (g i l) = 0 := by
  have hconst : (fun y ↦ (skDelta i (fun τ' ↦
      skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ) ^ 2) = fun _ ↦
      (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate g i l 0) h (insert i A) B τ' j k) τ) ^ 2 := by
    ext y; congr 2; ext τ'; exact skTwoPt_bondUpdate_insert_inactive g h hil hlAB τ' j k y
  simp [hconst]

private lemma deriv_deriv_sq_skDelta_skTwoPt_cond {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i l : Fin N}
    (hil : i ≠ l) (hlAB : l ∉ insert i A ∪ B) (τ : Fin N → Bool) (j k : Fin N) :
    deriv (deriv (fun y ↦
        (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ) ^ 2))
      (g i l) =
      2 * (skEps i (fun τ' ↦ skThreePt g h (insert i A) B τ' j k l) τ) ^ 2 +
        2 * skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ *
          (-2 * skDelta i (fun τ' ↦
            skMag g h (insert i A) B τ' l * skThreePt g h (insert i A) B τ' j k l +
              skTwoPt g h (insert i A) B τ' j l * skTwoPt g h (insert i A) B τ' k l) τ) := by
  let τp := Function.update τ i true; let τm := Function.update τ i false
  let f : ℝ → ℝ := fun y ↦ skDelta i (fun τ' ↦
    skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ
  let f' : ℝ → ℝ := fun y ↦ skEps i (fun τ' ↦
    skThreePt (skBondUpdate g i l y) h (insert i A) B τ' j k l) τ
  let f'' : ℝ → ℝ := fun y ↦ -2 * skDelta i (fun τ' ↦ skMag (skBondUpdate g i l y) h
    (insert i A) B τ' l * skThreePt (skBondUpdate g i l y) h (insert i A) B τ' j k l +
    skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j l *
      skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' k l) τ
  have hψ₁ (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id x).pow 2
  have hψ₂ (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hf₁ (y : ℝ) : HasDerivAt f (f' y) y := by
    have hp := hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_insert_self i A) hlAB τp j k y
    have hm := hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_insert_self i A) hlAB τm j k y
    rw [show isingSpin (τp i) = 1 by simp [τp], one_mul] at hp
    rw [show isingSpin (τm i) = -1 by simp [τm], neg_one_mul] at hm
    simp_rw [f, skDelta_def]
    refine ((hp.sub hm).const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp only [f', skEps_def]; ring
  have hf₂ (y : ℝ) : HasDerivAt f' (f'' y) y := by
    have hp := hasDerivAt_skThreePt_bondUpdate_cond g h hil (mem_insert_self i A) hlAB τp j k y
    have hm := hasDerivAt_skThreePt_bondUpdate_cond g h hil (mem_insert_self i A) hlAB τm j k y
    rw [show isingSpin (τp i) = 1 by simp [τp], mul_one] at hp
    rw [show isingSpin (τm i) = -1 by simp [τm], mul_neg_one] at hm
    simp_rw [f', skEps_def]
    refine ((hp.add hm).const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp only [f'', skDelta_def]; ring
  simpa only [f, f', f'', skBondUpdate_apply_self hsym i l] using
    deriv_deriv_comp_of_hasDerivAt hψ₁ hψ₂ hf₁ hf₂ (g i l)

private lemma diag_threePt_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i l j k : Fin N}
    (hil : i ≠ l) (hlAB : l ∉ insert i A ∪ B) (hljk : l = j ∨ l = k) (τ : Fin N → Bool) :
    deriv (deriv (fun y ↦
        (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ) ^ 2))
      (g i l) ≤
      8 * ((skTwoPt g h (insert i A) B (Function.update τ i true) j k) ^ 2 +
        (skTwoPt g h (insert i A) B (Function.update τ i false) j k) ^ 2) := by
  let term (τ' : Fin N → Bool) := skMag g h (insert i A) B τ' l *
    skThreePt g h (insert i A) B τ' j k l +
    skTwoPt g h (insert i A) B τ' j l * skTwoPt g h (insert i A) B τ' k l
  have h3 (τ' : Fin N → Bool) :
      |skThreePt g h (insert i A) B τ' j k l| ≤ 2 * |skTwoPt g h (insert i A) B τ' j k| := by
    have hm := abs_skMag_le_one g h (insert i A) B τ' l
    rcases hljk with rfl | rfl
    · rw [skThreePt_self_fst_thd, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two)
        (abs_nonneg _)).trans_eq (by ring)
    · rw [skThreePt_self_snd_thd, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two)
        (abs_nonneg _)).trans_eq (by ring)
  have h23 (τ' : Fin N → Bool) : |term τ'| ≤ 2 * |skTwoPt g h (insert i A) B τ' j k| := by
    have hpoly (m : ℝ) (hm : |m| ≤ 1) : |1 - 3 * m ^ 2| ≤ 2 := by
      have hm2 : m ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
    rcases hljk with rfl | rfl
    · rw [show term τ' = (1 - 3 * skMag g h (insert i A) B τ' l ^ 2) *
          skTwoPt g h (insert i A) B τ' l k by
        dsimp [term]; rw [skThreePt_self_fst_thd, skTwoPt_self,
          skTwoPt_symm g h (insert i A) B τ' l k]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hpoly _ (abs_skMag_le_one _ h (insert i A) B τ' l))
        (abs_nonneg _)
    · rw [show term τ' = (1 - 3 * skMag g h (insert i A) B τ' l ^ 2) *
          skTwoPt g h (insert i A) B τ' j l by
        dsimp [term]; rw [skThreePt_self_snd_thd, skTwoPt_self]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hpoly _ (abs_skMag_le_one _ h (insert i A) B τ' l))
        (abs_nonneg _)
  rw [deriv_deriv_sq_skDelta_skTwoPt_cond hsym h hil hlAB τ j k]
  let τp := Function.update τ i true; let τm := Function.update τ i false
  let Z := skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ
  let dZ := skEps i (fun τ' ↦ skThreePt g h (insert i A) B τ' j k l) τ
  let ddZ := -2 * skDelta i term τ
  let a := |skTwoPt g h (insert i A) B τp j k|; let b := |skTwoPt g h (insert i A) B τm j k|
  have hZ : |Z| ≤ (1 / 2 : ℝ) * (a + b) := by
    rw [show Z = (1 / 2 : ℝ) * (skTwoPt g h (insert i A) B τp j k - skTwoPt g h (insert i A) B
      τm j k) from skDelta_def _ _ _, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  have hdZ : |dZ| ≤ a + b := by
    rw [show dZ = (1 / 2 : ℝ) * (skThreePt g h (insert i A) B τp j k l +
      skThreePt g h (insert i A) B τm j k l) from skEps_def _ _ _, abs_mul,
      abs_of_nonneg (by positivity)]
    linarith [h3 τp, h3 τm, abs_add_le (skThreePt g h (insert i A) B τp j k l)
      (skThreePt g h (insert i A) B τm j k l)]
  have hddZ : |ddZ| ≤ 2 * (a + b) := by
    rw [show ddZ = -2 * ((1 / 2 : ℝ) * (term τp - term τm)) by simp only [ddZ, skDelta_def, τp,
      τm], abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_mul, abs_of_nonneg (by positivity)]
    linarith [h23 τp, h23 τm, abs_sub (term τp) (term τm)]
  have hle : 2 * dZ ^ 2 + 2 * Z * ddZ ≤ 2 * |dZ| ^ 2 + 2 * |Z| * |ddZ| := by
    rw [sq_abs]; linarith [(le_abs_self (Z * ddZ)).trans_eq (abs_mul Z ddZ)]
  have hbd_ab : 2 * |dZ| ^ 2 + 2 * |Z| * |ddZ| ≤ 8 * (a ^ 2 + b ^ 2) := by
    have : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    calc _ ≤ 2 * (a + b) ^ 2 + 2 * ((1 / 2 : ℝ) * (a + b)) * (2 * (a + b)) := by gcongr
      _ = 4 * (a + b) ^ 2 := by ring
      _ ≤ 8 * (a ^ 2 + b ^ 2) := by linarith
  change 2 * dZ ^ 2 + 2 * Z * ddZ ≤ _; rw [← sq_abs (skTwoPt _ h (insert i A) B τp j k),
    ← sq_abs (skTwoPt _ h (insert i A) B τm j k)]; linarith [hle, hbd_ab]

private lemma offdiag_threePt_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i l j k : Fin N}
    (hil : i ≠ l) (hlAB : l ∉ insert i A ∪ B) (τ : Fin N → Bool) :
    deriv (deriv (fun y ↦
        (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate g i l y) h (insert i A) B τ' j k) τ) ^ 2))
      (g i l) ≤
      1.01 * (skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ) ^ 2 +
        1.01 * ((skDelta l (fun τ'' ↦
            skTwoPt g h (insert l (insert i A)) B τ'' j k) (Function.update τ i true)) ^ 2 +
          (skDelta l (fun τ'' ↦
            skTwoPt g h (insert l (insert i A)) B τ'' j k) (Function.update τ i false)) ^ 2) +
        706 * ((skTwoPt g h (insert i A) B (Function.update τ i true) j l) ^ 4 +
          (skTwoPt g h (insert i A) B (Function.update τ i false) j l) ^ 4 +
          (skTwoPt g h (insert i A) B (Function.update τ i true) l k) ^ 4 +
          (skTwoPt g h (insert i A) B (Function.update τ i false) l k) ^ 4 +
          (skDelta l (fun τ'' ↦
            skMag g h (insert l (insert i A)) B τ'' j) (Function.update τ i true)) ^ 4 +
          (skDelta l (fun τ'' ↦
            skMag g h (insert l (insert i A)) B τ'' j) (Function.update τ i false)) ^ 4) := by
  have hlA : l ∉ insert i A := fun hm ↦ hlAB (mem_union_left B hm)
  have hlB : l ∉ B := fun hm ↦ hlAB (mem_union_right (insert i A) hm)
  rw [deriv_deriv_sq_skDelta_skTwoPt_cond hsym h hil hlAB τ j k]
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have hT3 (b : Bool) : skThreePt g h (insert i A) B (Function.update τ i b) j k l =
      (1 - (skMag g h (insert i A) B (Function.update τ i b) l) ^ 2) * skDelta l (fun τ'' ↦
        skTwoPt g h (insert l (insert i A)) B τ'' j k) (Function.update τ i b) -
      2 * skMag g h (insert i A) B (Function.update τ i b) l *
        skTwoPt g h (insert i A) B (Function.update τ i b) l k * skDelta l (fun τ'' ↦
        skMag g h (insert l (insert i A)) B τ'' j) (Function.update τ i b) := by
    rw [skThreePt_symm_snd_thd, skThreePt_symm_fst_snd]
    exact skThreePt_eq_cond hsym h hlA hlB (Function.update τ i b) j k
  rw [skEps_def]; change 2 * ((1 / 2 : ℝ) * (skThreePt g h (insert i A) B τp j k l +
        skThreePt g h (insert i A) B τm j k l)) ^ 2 +
      2 * skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ *
        (-2 * skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' l *
          skThreePt g h (insert i A) B τ' j k l +
          skTwoPt g h (insert i A) B τ' j l * skTwoPt g h (insert i A) B τ' k l) τ) ≤ _
  rw [skDelta_def i (fun τ' ↦ skMag g h (insert i A) B τ' l * _ + _) τ]
  simp_rw [skTwoPt_symm g h (insert i A) B _ l k]
  exact offdiag_deriv_deriv_sq_le (abs_skMag_le_one g h (insert i A) B τp l)
    (abs_skMag_le_one g h (insert i A) B τm l) (hT3 true) (hT3 false)

private lemma integrable_deriv_deriv_sq_skDelta_skTwoPt {N : ℕ} (h : ℝ)
    {s : SKBond N → ℝ} {A B : Finset (Fin N)} {i l : Fin N} (hil : i ≠ l) (j k : Fin N)
    (τ : Fin N → Bool) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun w ↦ deriv (deriv (fun y ↦
        (skDelta i (fun τ' ↦ skTwoPt (skBondUpdate (skRowScaledMatrix i s r w) i l y)
          h (insert i A) B τ' j k) τ) ^ 2))
      (skRowScaledMatrix i s r w i l)) (skStdMeasure N) := by
  by_cases hlAB : l ∈ A ∪ B
  · simp_rw [fun w ↦ deriv_deriv_sq_skDelta_skTwoPt_inactive
      (skRowScaledMatrix i s r w) h hil hlAB τ j k]; exact integrable_zero _ _ _
  · have hl_ins : l ∉ insert i A ∪ B := by
      simp only [mem_union, mem_insert, not_or] at hlAB ⊢; exact ⟨⟨hil.symm, hlAB.1⟩, hlAB.2⟩
    have hZ := polyDerivBounded_skDelta i (fun τ' ↦
      polyDerivBounded_skTwoPt h (insert i A) B τ' j k) τ
    have hdZ := polyDerivBounded_skEps i (fun τ' ↦
      polyDerivBounded_skThreePt h (insert i A) B τ' j k l) τ
    have hddZ := (polyDerivBounded_skDelta i (fun τ' ↦
      ((polyDerivBounded_skMag h (insert i A) B τ' l).mul
        (polyDerivBounded_skThreePt h (insert i A) B τ' j k l)).add
      ((polyDerivBounded_skTwoPt h (insert i A) B τ' j l).mul
        (polyDerivBounded_skTwoPt h (insert i A) B τ' k l))) τ).smul (-2)
    simp_rw [fun w ↦ deriv_deriv_sq_skDelta_skTwoPt_cond
      (skRowScaledMatrix_symm i s r w) h hil hl_ins τ j k,
      skRowScaledMatrix_eq_skScaledMatrix i s hr]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
      ((hdZ.sq.smul 2).add ((hZ.smul 2).mul hddZ))

private lemma skDelta_skTwoPt_offdiag_integral_le {N : ℕ} (h : ℝ) {s : SKBond N → ℝ}
    {A B : Finset (Fin N)} {i l j k : Fin N} (hli : l ≠ i) (hl_ins : l ∉ insert i A ∪ B)
    (τ : Fin N → Bool) {ε C₀ C_two4 C_delta4 : ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hIH : ∀ b : Bool, ∫ w, (skDelta l (fun τ'' ↦
      skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h (insert l (insert i A)) B τ'' j k)
        (Function.update τ i b)) ^ 2 ∂skStdMeasure N ≤ C₀ / (N : ℝ) ^ (1 + ε / 2))
    (hTwo4_jl : ∀ b : Bool, ∫ w, (skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h
      (insert i A) B (Function.update τ i b) j l) ^ 4 ∂skStdMeasure N ≤
      C_two4 / (N : ℝ) ^ (1 + ε / 2))
    (hTwo4_lk : ∀ b : Bool, ∫ w, (skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h
      (insert i A) B (Function.update τ i b) l k) ^ 4 ∂skStdMeasure N ≤
      C_two4 / (N : ℝ) ^ (1 + ε / 2))
    (hDelta4 : ∀ b : Bool, ∫ w, (skDelta l (fun τ'' ↦
      skMag (skScaledMatrix (skRowMulScale i s r) w) h (insert l (insert i A)) B τ'' j)
        (Function.update τ i b)) ^ 4 ∂skStdMeasure N ≤ C_delta4 / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, deriv (deriv (fun y ↦ (skDelta i (fun τ' ↦
        skTwoPt (skBondUpdate (skRowScaledMatrix i s r w) i l y) h (insert i A) B τ' j k) τ) ^ 2))
      (skRowScaledMatrix i s r w i l) ∂skStdMeasure N ≤
      1.01 * ∫ w, (skDelta i (fun τ' ↦
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) ^ 2 ∂skStdMeasure N +
        (2.02 * C₀ + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2) := by
  let gΦ (w : SKBond N → ℝ) := (skDelta i (fun τ' ↦
    skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) ^ 2
  let gD (b : Bool) (w : SKBond N → ℝ) := (skDelta l (fun τ'' ↦ skTwoPt
    (skRowScaledMatrix i s r w) h (insert l (insert i A)) B τ'' j k) (Function.update τ i b)) ^ 2
  let gT2 (a c : Fin N) (b : Bool) (w : SKBond N → ℝ) :=
    (skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B (Function.update τ i b) a c) ^ 4
  let gDm (b : Bool) (w : SKBond N → ℝ) := (skDelta l (fun τ'' ↦ skMag
    (skRowScaledMatrix i s r w) h (insert l (insert i A)) B τ'' j) (Function.update τ i b)) ^ 4
  have int_pow (p : ℕ) {F : (Fin N → Fin N → ℝ) → ℝ} (hF : PolyDerivBounded F) :
      Integrable (fun w ↦ (F (skRowScaledMatrix i s r w)) ^ p) (skStdMeasure N) := by
    simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r) (hF.pow p)
  have hgΦ : Integrable gΦ (skStdMeasure N) := int_pow 2 (polyDerivBounded_skDelta i (fun τ' ↦
    polyDerivBounded_skTwoPt h (insert i A) B τ' j k) τ)
  have hgD (b : Bool) : Integrable (gD b) (skStdMeasure N) := int_pow 2 (polyDerivBounded_skDelta
    l (fun τ'' ↦ polyDerivBounded_skTwoPt h (insert l (insert i A)) B τ'' j k) _)
  have hgT2 (a c : Fin N) (b : Bool) : Integrable (gT2 a c b) (skStdMeasure N) :=
    int_pow 4 (polyDerivBounded_skTwoPt h (insert i A) B _ a c)
  have hgDm (b : Bool) : Integrable (gDm b) (skStdMeasure N) := int_pow 4 (polyDerivBounded_skDelta
    l (fun τ'' ↦ polyDerivBounded_skMag h (insert l (insert i A)) B τ'' j) _)
  let fD (w : SKBond N → ℝ) := gD true w + gD false w
  let f4 (w : SKBond N → ℝ) := gT2 j l true w + gT2 j l false w + gT2 l k true w + gT2 l k false w
  let f4m (w : SKBond N → ℝ) := f4 w + gDm true w + gDm false w
  let f0 (w : SKBond N → ℝ) := 1.01 * gΦ w + 1.01 * fD w
  have hfD : Integrable fD (skStdMeasure N) := (hgD true).add (hgD false)
  have hf4 : Integrable f4 (skStdMeasure N) :=
    (((hgT2 j l true).add (hgT2 j l false)).add (hgT2 l k true)).add (hgT2 l k false)
  have hf4a : Integrable (fun w ↦ f4 w + gDm true w) (skStdMeasure N) := hf4.add (hgDm true)
  have hf4m : Integrable f4m (skStdMeasure N) := hf4a.add (hgDm false)
  have hf0 : Integrable f0 (skStdMeasure N) := (hgΦ.const_mul 1.01).add (hfD.const_mul 1.01)
  have hSum : Integrable (fun w ↦ f0 w + 706 * f4m w) (skStdMeasure N) :=
    hf0.add (hf4m.const_mul 706)
  have himono := integral_mono (integrable_deriv_deriv_sq_skDelta_skTwoPt h hli.symm j k τ hr)
    hSum fun w ↦ offdiag_threePt_branch_bound (skRowScaledMatrix_symm i s r w) h hli.symm hl_ins τ
  rw [integral_add hf0 (hf4m.const_mul 706), integral_add (hgΦ.const_mul 1.01) (hfD.const_mul 1.01),
    integral_const_mul, integral_const_mul, integral_const_mul] at himono
  simp_rw [← skRowScaledMatrix_eq_skScaledMatrix i s hr] at hIH hTwo4_jl hTwo4_lk hDelta4
  have hiD : ∫ w, fD w ∂skStdMeasure N ≤ 2 * (C₀ / (N : ℝ) ^ (1 + ε / 2)) :=
    integral_two_le hgD hIH
  have hi4 := (integral_add_four_le (hgT2 j l true) (hgT2 j l false) (hgT2 l k true)
    (hgT2 l k false) (hTwo4_jl true) (hTwo4_jl false) (hTwo4_lk true) (hTwo4_lk false)).trans_eq
    (by ring : _ = 4 * C_two4 / (N : ℝ) ^ (1 + ε / 2))
  have hiE : ∫ w, f4m w ∂skStdMeasure N ≤
      (4 * C_two4 + 2 * C_delta4) / (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [f4m]; rw [integral_add hf4a (hgDm false), integral_add hf4 (hgDm true)]
    linarith [hi4, hDelta4 true, hDelta4 false, show 4 * C_two4 / (N : ℝ) ^ (1 + ε / 2) +
      C_delta4 / (N : ℝ) ^ (1 + ε / 2) + C_delta4 / (N : ℝ) ^ (1 + ε / 2) =
      (4 * C_two4 + 2 * C_delta4) / (N : ℝ) ^ (1 + ε / 2) by ring]
  linarith [himono, hiD, hiE, show 1.01 * (2 * (C₀ / (N : ℝ) ^ (1 + ε / 2))) +
    706 * ((4 * C_two4 + 2 * C_delta4) / (N : ℝ) ^ (1 + ε / 2)) =
    (2.02 * C₀ + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2) by ring]

private lemma skDelta_skTwoPt_row_deriv_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {A B : Finset (Fin N)} {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k)
    (τ : Fin N → Bool) {ε C_two C_two4 C_delta4 : ℝ} (hε2 : ε ≤ 2)
    (hC_two : 0 ≤ C_two) (hC_two4 : 0 ≤ C_two4) (hC_delta4 : 0 ≤ C_delta4)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hTwo : ∀ b : Bool, ∫ w, (skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h
      (insert i A) B (Function.update τ i b) j k) ^ 2 ∂skStdMeasure N ≤ C_two / (N : ℝ))
    (hTwo4 : ∀ {a b : Fin N}, a ≠ b → ∀ br : Bool,
      ∫ w, (skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h (insert i A) B
        (Function.update τ i br) a b) ^ 4 ∂skStdMeasure N ≤ C_two4 / (N : ℝ) ^ (1 + ε / 2))
    (hDelta4 : ∀ {l : Fin N}, l ∉ insert i A ∪ B → l ≠ j → ∀ br : Bool,
      ∫ w, (skDelta l (fun τ'' ↦ skMag (skScaledMatrix (skRowMulScale i s r) w) h
        (insert l (insert i A)) B τ'' j) (Function.update τ i br)) ^ 4 ∂skStdMeasure N ≤
        C_delta4 / (N : ℝ) ^ (1 + ε / 2))
    (hIH : ∀ {l : Fin N}, l ∉ insert i A ∪ B → l ≠ j → l ≠ k → ∀ br : Bool,
      ∫ w, (skDelta l (fun τ'' ↦ skTwoPt (skScaledMatrix (skRowMulScale i s r) w) h
        (insert l (insert i A)) B τ'' j k) (Function.update τ i br)) ^ 2 ∂skStdMeasure N ≤
        20 * (32 * C_two + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2)) :
    let K_err : ℝ := 32 * C_two + 2824 * C_two4 + 1412 * C_delta4
    let C₀ : ℝ := 20 * K_err
    r * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (skDelta i (fun τ' ↦ skTwoPt
          (skBondUpdate (skRowScaledMatrix i s r w) i l y) h (insert i A) B τ' j k) τ) ^ 2))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N ≤
      2 * r * (0.505 * t * ∫ w, (skDelta i (fun τ' ↦
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) ^ 2 ∂skStdMeasure N +
        (1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) := by
  classical
  intro K_err C₀
  let φ_r : ℝ := ∫ w, (skDelta i (fun τ' ↦
    skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) ^ 2 ∂skStdMeasure N
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hphi_nn : 0 ≤ φ_r := integral_nonneg fun w ↦ sq_nonneg _
  have ht_nn : 0 ≤ t := (hs (skBondOfNe hij.symm)).1.trans (hs (skBondOfNe hij.symm)).2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, K_err]; positivity
  let c₁ : ℝ := t * (16 * C_two) / (N : ℝ) ^ (1 + ε / 2)
  let c₂ : ℝ := (t / N) * (1.01 * φ_r +
    (2.02 * C₀ + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2))
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hmul_sil {l : Fin N} (hli : l ≠ i) {I B₁ : ℝ} (hIB : I ≤ B₁) (hB : 0 ≤ B₁) :
      (skSymMatrix s i l / N) * I ≤ (t / N) * B₁ := by
    rw [skSymMatrix_skBondOfNe s hli]
    exact (mul_le_mul_of_nonneg_left hIB (div_nonneg (hs _).1 hNpos.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hs _).2 hNpos.le) hB)
  have hdiag_sil {l : Fin N} (hli : l ≠ i) (hl_ins : l ∉ insert i A ∪ B) (hljk : l = j ∨ l = k) :
      (skSymMatrix s i l / N) * ∫ w, deriv (deriv (fun y ↦ (skDelta i (fun τ' ↦ skTwoPt
          (skBondUpdate (skRowScaledMatrix i s r w) i l y) h (insert i A) B τ' j k) τ) ^ 2))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N ≤ c₁ := by
    let gB (b : Bool) (w : SKBond N → ℝ) :=
      (skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B (Function.update τ i b) j k) ^ 2
    have hgB (b : Bool) : Integrable (gB b) (skStdMeasure N) := by
      dsimp [gB]; simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr.1]
      exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
        ((polyDerivBounded_skTwoPt h (insert i A) B _ j k).sq)
    have hsum : Integrable (fun w ↦ 8 * (gB true w + gB false w)) (skStdMeasure N) :=
      ((hgB true).add (hgB false) : Integrable (fun w ↦ gB true w + gB false w) _).const_mul 8
    have himono := integral_mono (integrable_deriv_deriv_sq_skDelta_skTwoPt h hli.symm j k τ hr.1)
      hsum fun w ↦ diag_threePt_branch_bound (skRowScaledMatrix_symm i s r w) h hli.symm
        hl_ins hljk τ
    rw [integral_const_mul] at himono; simp_rw [← skRowScaledMatrix_eq_skScaledMatrix i s hr.1]
      at hTwo
    have hdd := himono.trans ((mul_le_mul_of_nonneg_left (integral_two_le hgB hTwo)
      (by norm_num)).trans_eq (by ring : 8 * (2 * (C_two / (N : ℝ))) = 16 * C_two / (N : ℝ)))
    have hNpow : (N : ℝ) ^ (1 + ε / 2) ≤ (N : ℝ) ^ 2 := by
      simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hN (by linarith : 1 + ε / 2 ≤ 2)
    exact ((hmul_sil hli hdd (by positivity)).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hNpow)
  have hsum_term (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
      (skSymMatrix s i l / N) * ∫ w, deriv (deriv (fun y ↦ (skDelta i (fun τ' ↦ skTwoPt
          (skBondUpdate (skRowScaledMatrix i s r w) i l y) h (insert i A) B τ' j k) τ) ^ 2))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N ≤
        (if l = j then c₁ else 0) + (if l = k then c₁ else 0) +
          (if l ∉ A ∪ B ∧ l ≠ j ∧ l ≠ k then c₂ else 0) := by
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    by_cases hlAB : l ∈ A ∪ B
    · simp_rw [fun w ↦ deriv_deriv_sq_skDelta_skTwoPt_inactive
        (skRowScaledMatrix i s r w) h hli.symm hlAB τ j k, integral_zero, mul_zero]
      split_ifs <;> positivity
    · have hl_ins : l ∉ insert i A ∪ B := by
        simp only [mem_union, mem_insert, not_or] at hlAB ⊢; exact ⟨⟨hli, hlAB.1⟩, hlAB.2⟩
      by_cases hlj : l = j
      · rw [ite_eq_left hlj, ite_eq_right (hlj ▸ hjk), ite_eq_right (fun hc ↦ hc.2.1 hlj),
          add_zero, add_zero]; exact hdiag_sil hli hl_ins (Or.inl hlj)
      · by_cases hlk : l = k
        · rw [ite_eq_right hlj, ite_eq_left hlk, ite_eq_right (fun hc ↦ hc.2.2 hlk),
            zero_add, add_zero]; exact hdiag_sil hli hl_ins (Or.inr hlk)
        · rw [ite_eq_right hlj, ite_eq_right hlk, ite_eq_left ⟨hlAB, hlj, hlk⟩, zero_add, zero_add]
          exact hmul_sil hli (skDelta_skTwoPt_offdiag_integral_le h hli hl_ins τ hr.1
            (hIH hl_ins hlj hlk) (hTwo4 (Ne.symm hlj)) (hTwo4 hlk) (hDelta4 hl_ins hlj))
            (by positivity)
  have hsum_tot := Finset.sum_le_sum hsum_term; simp_rw [Finset.sum_add_distrib] at hsum_tot
  have hsumj : (∑ l ∈ Finset.univ.erase i, if l = j then c₁ else 0) ≤ c₁ := by
    rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hc₁_nn]
  have hsumk : (∑ l ∈ Finset.univ.erase i, if l = k then c₁ else 0) ≤ c₁ := by
    rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hc₁_nn]
  have hsum_off : (∑ l ∈ Finset.univ.erase i, if l ∉ A ∪ B ∧ l ≠ j ∧ l ≠ k then c₂ else 0) ≤
      1.01 * t * φ_r + t * (2.02 * C₀ + 2824 * C_two4 + 1412 * C_delta4) /
        (N : ℝ) ^ (1 + ε / 2) := by
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
    exact ((Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact hc₂_nn]).trans
      (by simpa using mul_le_mul_of_nonneg_right hcard hc₂_nn)).trans_eq
      (by dsimp [c₂]; field_simp [hNpos.ne'])
  have hsum_all : ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (skDelta i (fun τ' ↦ skTwoPt
          (skBondUpdate (skRowScaledMatrix i s r w) i l y) h (insert i A) B τ' j k) τ) ^ 2))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N ≤
        2 * (0.505 * t * φ_r + (1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) := by
    linarith only [hsum_tot, add_le_add (add_le_add hsumj hsumk) hsum_off, show c₁ + c₁ +
      (1.01 * t * φ_r + t * (2.02 * C₀ + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2))
      = 2 * (0.505 * t * φ_r + (1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) by
      dsimp [c₁, K_err]; ring]
  exact ((mul_le_mul_of_nonneg_left hsum_all hr.1).trans_eq (by ring))

private lemma skDelta_skTwoPt_sq_integral_ind {ε C_two C_two4 C_delta4 : ℝ}
    (hε2 : ε ≤ 2) (hC_two : 0 ≤ C_two) (hC_two4 : 0 ≤ C_two4)
    (hC_delta4 : 0 ≤ C_delta4)
    (hTwo_bd : ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {a b : Fin N}, a ≠ b → ∀ (τ : Fin N → Bool),
          ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ a b) ^ 2 ∂skStdMeasure N ≤ C_two / (N : ℝ))
    (hTwo4_bd : ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {a b : Fin N}, a ≠ b → ∀ (τ : Fin N → Bool),
          ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ a b) ^ 4 ∂skStdMeasure N ≤
            C_two4 / (N : ℝ) ^ (1 + ε / 2))
    (hDelta4_bd : ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {l j : Fin N}, l ≠ j → l ∉ A → l ∉ B → ∀ (τ : Fin N → Bool),
          ∫ w, (skDelta l (fun τ'' ↦ skMag (skScaledMatrix s w) h (insert l A) B τ'' j) τ) ^ 4
            ∂skStdMeasure N ≤ C_delta4 / (N : ℝ) ^ (1 + ε / 2)) :
    ∀ (n : ℕ) (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)), (Finset.univ \ A).card ≤ n →
          ∀ {i j k : Fin N}, i ≠ j → i ≠ k → j ≠ k → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
            ∫ w, (skDelta i (fun τ' ↦ skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ) ^ 2
              ∂skStdMeasure N ≤
              20 * (32 * C_two + 2824 * C_two4 + 1412 * C_delta4) / (N : ℝ) ^ (1 + ε / 2) := by
  classical
  let K_err : ℝ := 32 * C_two + 2824 * C_two4 + 1412 * C_delta4; let C₀ : ℝ := 20 * K_err
  intro n; induction n with
  | zero =>
    intro N h t ht s hs A B hcard i j k hij hik hjk hiA hiB τ
    have := Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩⟩; omega
  | succ m ih =>
    intro N h t ht s hs A B hcard i j k hij hik hjk hiA hiB τ
    have hN1 : (1 : ℝ) ≤ N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 1 ≤ N)
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hsz : ∀ e, s e = 0 := fun e ↦ le_antisymm (hs e).2 (hs e).1
      have hzero (w : SKBond N → ℝ) :
          skDelta i (fun τ' ↦ skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ = 0 := by
        rw [← skZeroRow_of_zero s hsz w i]
        exact skTwoPt_zeroRow_insert_left_eq (skScaledMatrix s w) h hiA hiB hij.symm hik.symm τ
      simp_rw [hzero, sq, mul_zero, integral_zero]; positivity
    · let Φ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
        (skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ) ^ 2
      have hΦ : PolyDerivBounded Φ :=
        (polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skTwoPt h (insert i A) B τ' j k)
          τ).sq
      let φ : ℝ → ℝ := fun r ↦ ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N
      let φ' : ℝ → ℝ := fun r ↦ r * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i l y)))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N
      have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' r) r := fun r _ ↦
        integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun e ↦ (hs e).1) hΦ r
      have hbd : ∀ r ∈ Set.Icc (0 : ℝ) 1, φ' r ≤ 2 * r * (0.505 * t * φ r +
          (1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) := by
        intro r hr; have hs_r := skRowMulScale_mem_Icc i hs hr
        have hcard_ins : (Finset.univ \ insert i A).card ≤ m := by
          have him : i ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
          rw [show Finset.univ \ insert i A = (Finset.univ \ A).erase i by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_insert, not_or], Finset.card_erase_of_mem him]
          omega
        exact skDelta_skTwoPt_row_deriv_le hN1 h hs hij hjk τ hε2 hC_two hC_two4 hC_delta4 hr
          (fun b ↦ hTwo_bd N h ht hs_r (insert i A) B hjk (Function.update τ i b))
          (fun hab br ↦ hTwo4_bd N h ht hs_r (insert i A) B hab (Function.update τ i br))
          (fun hl_ins hlj br ↦ hDelta4_bd N h ht hs_r (insert i A) B hlj (fun hm ↦ hl_ins
            (mem_union_left B hm)) (fun hm ↦ hl_ins (mem_union_right _ hm)) _)
          (fun hl_ins hlj hlk br ↦ ih N h ht hs_r (insert i A) B hcard_ins hlj hlk hjk (fun hm ↦
            hl_ins (mem_union_left B hm)) (fun hm ↦ hl_ins (mem_union_right _ hm)) _)
      have hgron := gronwall_sq_Icc_zero_one (by positivity : 0 < 0.505 * t) hderiv hbd
      have hphi0 : φ 0 = 0 := by
        have hz (w : SKBond N → ℝ) :
            skDelta i (fun τ' ↦ skTwoPt (skRowScaledMatrix i s 0 w) h (insert i A) B τ' j k) τ = 0
            := by
          rw [skRowScaledMatrix_zero]
          exact skTwoPt_zeroRow_insert_left_eq (skScaledMatrix s w) h hiA hiB hij.symm hik.symm τ
        dsimp [φ, Φ]; simp_rw [hz, sq, mul_zero, integral_zero]
      have hexp_sub_le : Real.exp (0.505 * t) - 1 ≤ 0.47 := by
        have hlt := Real.exp_lt_exp.mpr (by linarith [ht.2] : 0.505 * t < 0.55 * Real.log 2)
        have hpow_eq : Real.exp (0.55 * Real.log 2) = (2 : ℝ) ^ (11 / 20 : ℝ) := by
          rw [show (0.55 : ℝ) = 11 / 20 by norm_num, Real.rpow_def_of_pos zero_lt_two, mul_comm]
        have hpow_lt : (2 : ℝ) ^ (11 / 20 : ℝ) < (1.47 : ℝ) := by
          rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 20),
            ← Real.rpow_mul zero_le_two]; norm_num
        linarith only [(hlt.trans_eq hpow_eq).le.trans hpow_lt.le]
      have hbeta_eq : ((1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) /
          (0.505 * t) = (2 * C₀ + K_err / 1.01) / (N : ℝ) ^ (1 + ε / 2) := by
        field_simp [ht_pos.ne']; ring
      have hbeta_nn : 0 ≤ (2 * C₀ + K_err / 1.01) / (N : ℝ) ^ (1 + ε / 2) := by
        dsimp [C₀, K_err]; positivity
      rw [show ∫ w, Φ (skScaledMatrix s w) ∂skStdMeasure N = φ 1 by
        dsimp [φ]; simp_rw [skRowScaledMatrix_one]]
      have h2 : Real.exp (0.505 * t) * φ 0 + (Real.exp (0.505 * t) - 1) *
          (((1.01 * t * C₀ + t * (K_err / 2)) / (N : ℝ) ^ (1 + ε / 2)) / (0.505 * t)) ≤
          0.47 * ((2 * C₀ + K_err / 1.01) / (N : ℝ) ^ (1 + ε / 2)) := by
        rw [hphi0, mul_zero, zero_add, hbeta_eq]
        exact mul_le_mul_of_nonneg_right hexp_sub_le hbeta_nn
      refine hgron.trans (h2.trans ?_)
      rw [show (0.47 : ℝ) * ((2 * C₀ + K_err / 1.01) / (N : ℝ) ^ (1 + ε / 2)) =
        (0.94 * C₀ + (0.47 / 1.01) * K_err) / (N : ℝ) ^ (1 + ε / 2) by ring]
      gcongr; dsimp [C₀]; nlinarith [show 0 ≤ K_err by dsimp [K_err]; positivity]

end RowInterpolationAndInduction

section CorrelationDecayBounds

/-- Uniform-in-time $L^2$ decay bound for conditioned two-point differences
$\delta_i m_{jk}^{[A \cup \{i\}, B]}$ (`lm:L2bndmijk`, Remark 1): there exists $\varepsilon_0 > 0$
such that for all $\varepsilon \in (0, \varepsilon_0)$, there is $C > 0$ independent of $N$, $h$,
$t \in [0, \log 2)$, $s_e \in [0, t]$, $A$, $B$, pairwise distinct $i, j, k$ ($i \notin A \cup B$),
and $\tau$ with
$\mathbb{E}\bigl[(\delta_i m_{jk}^{[A \cup \{i\}, B]})^2\bigr] \le C / N^{1 + \varepsilon/2}$. -/
theorem exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
        ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
          ∀ (A B : Finset (Fin N)) {i j k : Fin N},
            i ≠ j → i ≠ k → j ≠ k → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
              ∫ w, (skDelta i (fun τ' ↦
                skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ) ^ 2
                ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨C_two, hC_two, hTwo_bd⟩ := skTwoPt_sq_integral_uniform_le
  obtain ⟨ε₁, hε₁, hTwo_rpow⟩ := exists_eps_forall_skTwoPt_rpow_integral_uniform_le
  obtain ⟨ε₂, hε₂, hDelta_rpow⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le
  refine ⟨min (min ε₁ ε₂) 2, lt_min (lt_min hε₁ hε₂) zero_lt_two, fun ε hε ↦ ?_⟩
  have hε_1 : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans_le
    ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_2 : ε ∈ Set.Ioo (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C_two_r, hC_two_r, hTwo_r⟩ := hTwo_rpow ε hε_1
  obtain ⟨C_delta_r, hC_delta_r, hDelta_r⟩ := hDelta_rpow ε hε_2
  let C_two4 : ℝ := (2 : ℝ) ^ (2 - ε) * C_two_r
  have hC_two4 : 0 < C_two4 := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hC_two_r
  refine ⟨20 * (32 * C_two + 2824 * C_two4 + 1412 * C_delta_r), by positivity, ?_⟩
  intro N h t ht s hs A B i j k hij hik hjk hiA hiB τ
  exact skDelta_skTwoPt_sq_integral_ind hε2 hC_two.le hC_two4.le hC_delta_r.le hTwo_bd
    (fun N h t ht s hs A B a b hab τ ↦ skTwoPt_pow4_rpow_le s h A B a b τ hε.1 hε2
      (hTwo_r N h ht hs A B hab τ))
    (fun N h t ht s hs A B l j hlj hlA hlB τ ↦ skDelta_skMag_pow4_rpow_le s h A B l j τ hε.1 hε2
      (hDelta_r N h ht hs A B hlj hlA hlB τ))
    (Finset.univ \ A).card N h ht hs A B le_rfl hij hik hjk hiA hiB τ

/-- Fixed-$t$ $L^2$ decay bound for conditioned two-point differences
$\delta_i m_{jk}^{[A \cup \{i\}, B]}$ for any $0 \le t < \log 2$. -/
theorem exists_eps_forall_skDelta_skTwoPt_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j k : Fin N},
          i ≠ j → i ≠ k → j ≠ k → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
            ∫ w, (skDelta i (fun τ' ↦
              skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ) ^ 2
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j k hij hik hjk hiA hiB τ ↦
    hbdC N h ⟨ht0, ht1⟩ hs A B hij hik hjk hiA hiB τ⟩

/-- Uniform $L^2$ decay bound
$\mathbb{E}\bigl[(\delta_i m_{jk}^{[A \cup \{i\}, B]})^2\bigr] \le C / N$ for $0 \le t < \log 2$. -/
theorem skDelta_skTwoPt_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j k : Fin N},
        i ≠ j → i ≠ k → j ≠ k → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
          ∫ w, (skDelta i (fun τ' ↦
            skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ) ^ 2
            ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skDelta_skTwoPt_sq_integral_le ht0 ht1
  let ε : ℝ := ε₀ / 2; have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j k hij hik hjk hiA hiB τ ↦
    div_rpow_le_div hij hε.1 hC.le (hbdC N h hs A B hij hik hjk hiA hiB τ)⟩

/-- Uniform-in-time $L^2$ decay bound for three-point correlations $m_{ijk}^{[A, B]}$
(`lm:L2bndmijk`, Remark 1): there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0)$, there is $C > 0$ independent of $N$, $h$,
$t \in [0, \log 2)$, $s_e \in [0, t]$, $A$, $B$, pairwise distinct $i, j, k$, and $\tau$ with
$\mathbb{E}\bigl[(m_{ijk}^{[A, B]})^2\bigr] \le C / N^{1 + \varepsilon/2}$. -/
theorem exists_eps_forall_skThreePt_sq_integral_uniform_le :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
        ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
          ∀ (A B : Finset (Fin N)) {i j k : Fin N},
            i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
              ∫ w, (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 ∂skStdMeasure N ≤
                C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hD_bd⟩ := exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le
  obtain ⟨ε₂, hε₂, hTwo_rpow⟩ := exists_eps_forall_skTwoPt_rpow_integral_uniform_le
  obtain ⟨ε₃, hε₃, hDelta_rpow⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le
  refine ⟨min (min ε₁ ε₂) (min ε₃ 2),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ zero_lt_two), fun ε hε ↦ ?_⟩
  have hε_1 : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans_le
    ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_2 : ε ∈ Set.Ioo (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε_3 : ε ∈ Set.Ioo (0 : ℝ) ε₃ := ⟨hε.1, hε.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C_D, hC_D, hD⟩ := hD_bd ε hε_1
  obtain ⟨C_two_r, hC_two_r, hTwo_r⟩ := hTwo_rpow ε hε_2
  obtain ⟨C_delta_r, hC_delta_r, hDelta_r⟩ := hDelta_rpow ε hε_3
  let C_two4 : ℝ := (2 : ℝ) ^ (2 - ε) * C_two_r
  have hC_two4 : 0 < C_two4 := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hC_two_r
  refine ⟨2 * C_D + 4 * C_two4 + 4 * C_delta_r, by positivity, ?_⟩
  intro N h t ht s hs A B i j k hij hik hjk τ
  by_cases hi : i ∈ A ∪ B
  · have hz (w : SKBond N → ℝ) : (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 = 0 := by
      rw [skThreePt_eq_zero_of_mem_union _ h hi τ j k, sq, mul_zero]
    simp_rw [hz, integral_zero]; positivity
  · have hiA : i ∉ A := fun hm ↦ hi (mem_union_left B hm)
    have hiB : i ∉ B := fun hm ↦ hi (mem_union_right A hm)
    let gD (w : SKBond N → ℝ) :=
      (skDelta i (fun τ' ↦ skTwoPt (skScaledMatrix s w) h (insert i A) B τ' j k) τ) ^ 2
    let g2 (w : SKBond N → ℝ) := (skTwoPt (skScaledMatrix s w) h A B τ i k) ^ 4
    let gdm (w : SKBond N → ℝ) :=
      (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ) ^ 4
    have hpt (w : SKBond N → ℝ) : (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 ≤
        2 * gD w + (4 * g2 w + 4 * gdm w) := by
      let g := skScaledMatrix s w; let mi := skMag g h A B τ i
      let D := skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ
      let mik := skTwoPt g h A B τ i k
      let dmj := skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ
      have hid := skThreePt_eq_cond (skScaledMatrix_symm s w) h hiA hiB τ j k
      have hmi2 : mi ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_skMag_le_one g h A B τ i)]
      have h1mi : (1 - mi ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg mi]
      have hsq : (skThreePt g h A B τ i j k) ^ 2 ≤
          2 * ((1 - mi ^ 2) * D) ^ 2 + 2 * (2 * mi * mik * dmj) ^ 2 := by
        rw [hid]; nlinarith [sq_nonneg ((1 - mi ^ 2) * D + 2 * mi * mik * dmj)]
      have ht1 : 2 * ((1 - mi ^ 2) * D) ^ 2 ≤ 2 * D ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg D]
      have ht2 : 2 * (2 * mi * mik * dmj) ^ 2 ≤ 4 * mik ^ 4 + 4 * dmj ^ 4 := by
        have h1 : 8 * mi ^ 2 * (mik ^ 2 * dmj ^ 2) ≤ 8 * (mik ^ 2 * dmj ^ 2) := by
          nlinarith [sq_nonneg (mik * dmj)]
        have h2 : 2 * mik ^ 2 * dmj ^ 2 ≤ mik ^ 4 + dmj ^ 4 := by
          nlinarith [sq_nonneg (mik ^ 2 - dmj ^ 2)]
        linarith only [h1, h2, show 2 * (2 * mi * mik * dmj) ^ 2 =
          8 * mi ^ 2 * (mik ^ 2 * dmj ^ 2) by ring]
      change _ ≤ 2 * D ^ 2 + (4 * mik ^ 4 + 4 * dmj ^ 4); linarith [hsq, ht1, ht2]
    have h3_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_skThreePt h A B τ i j k).sq)
    have hD_int : Integrable gD (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_skDelta i
        (fun τ' ↦ polyDerivBounded_skTwoPt h (insert i A) B τ' j k) τ).sq)
    have h2_int : Integrable g2 (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded s
        ((polyDerivBounded_skTwoPt h A B τ i k).pow 4)
    have hdm_int : Integrable gdm (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_skDelta i
        (fun τ' ↦ polyDerivBounded_skMag h (insert i A) B τ' j) τ).pow 4)
    let gRest (w : SKBond N → ℝ) := 4 * g2 w + 4 * gdm w
    have hRest_int : Integrable gRest (skStdMeasure N) :=
      (h2_int.const_mul 4).add (hdm_int.const_mul 4)
    have hSum : Integrable (fun w ↦ 2 * gD w + gRest w) (skStdMeasure N) :=
      (hD_int.const_mul 2).add hRest_int
    have himono := integral_mono h3_int hSum hpt
    rw [integral_add (hD_int.const_mul 2) hRest_int,
      integral_add (h2_int.const_mul 4) (hdm_int.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul] at himono
    have hD_le := hD N h ht hs A B hij hik hjk hiA hiB τ
    have h2_le := skTwoPt_pow4_rpow_le s h A B i k τ hε.1 hε2 (hTwo_r N h ht hs A B hik τ)
    have hdm_le := skDelta_skMag_pow4_rpow_le s h A B i j τ hε.1 hε2
      (hDelta_r N h ht hs A B hij hiA hiB τ)
    exact himono.trans ((add_le_add (mul_le_mul_of_nonneg_left hD_le zero_le_two) (add_le_add
      (mul_le_mul_of_nonneg_left h2_le (by norm_num))
      (mul_le_mul_of_nonneg_left hdm_le (by norm_num)))).trans_eq (by ring))

/-- Fixed-$t$ $L^2$ decay bound for three-point correlations $m_{ijk}^{[A, B]}$ (`lm:L2bndmijk`)
for any $0 \le t < \log 2$. -/
theorem exists_eps_forall_skThreePt_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j k : Fin N},
          i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
            ∫ w, (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 ∂skStdMeasure N ≤
              C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skThreePt_sq_integral_uniform_le
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j k hij hik hjk τ ↦
    hbdC N h ⟨ht0, ht1⟩ hs A B hij hik hjk τ⟩

/-- Arbitrary-probability-space $L^2$ decay bound for three-point correlations $m_{ijk}^{[A, B]}$
(`lm:L2bndmijk`), transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem exists_eps_forall_skThreePt_sq_integral_le_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
        {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (A B : Finset (Fin N)) {i j k : Fin N},
          i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
            ∫ ω, (skThreePt (g ω) h A B τ i j k) ^ 2 ∂P ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h A B i j k hij hik hjk τ ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦ (skThreePt M h A B τ i j k) ^ 2) :=
    (contDiff_skThreePt (n := 0) h A B τ i j k).continuous.pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h (fun _ ↦ ⟨ht0, le_rfl⟩) A B hij hik hjk τ

/-- Uniform $L^2$ decay bound $\mathbb{E}[(m_{ijk}^{[A, B]})^2] \le C / N$ for
$0 \le t < \log 2$. -/
theorem skThreePt_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j k : Fin N},
        i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
          ∫ w, (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 ∂skStdMeasure N ≤
            C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  let ε : ℝ := ε₀ / 2; have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j k hij hik hjk τ ↦
    div_rpow_le_div hij hε.1 hC.le (hbdC N h hs A B hij hik hjk τ)⟩

/-- Uniform $L^4$ decay bound $\mathbb{E}[(m_{ijk}^{[A, B]})^4] \le C / N^{1 + \varepsilon/2}$ for
$0 \le t < \log 2$. -/
theorem skThreePt_pow_four_integral_rpow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j k : Fin N},
          i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
            ∫ w, (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 4 ∂skStdMeasure N ≤
              C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨64 * C, by positivity, fun N h s hs A B i j k hij hik hjk τ ↦ ?_⟩
  have h2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skThreePt h A B τ i j k).sq)
  have h4 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skThreePt h A B τ i j k).pow 4)
  have himono := integral_mono h4 (h2.const_mul 64) fun w ↦ by
    have h8 := abs_le.mp (abs_skThreePt_le (skScaledMatrix s w) h A B τ i j k)
    have hsq64 : (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 2 ≤ 64 := by
      nlinarith [h8.1, h8.2]
    nlinarith [sq_nonneg (skThreePt (skScaledMatrix s w) h A B τ i j k)]
  rw [integral_const_mul] at himono
  exact himono.trans ((mul_le_mul_of_nonneg_left (hbdC N h hs A B hij hik hjk τ)
    (by norm_num)).trans_eq (by ring))

/-- Uniform $L^4$ decay bound $\mathbb{E}[(m_{ijk}^{[A, B]})^4] \le C / N$ for
$0 \le t < \log 2$. -/
theorem skThreePt_pow_four_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j k : Fin N},
        i ≠ j → i ≠ k → j ≠ k → ∀ (τ : Fin N → Bool),
          ∫ w, (skThreePt (skScaledMatrix s w) h A B τ i j k) ^ 4 ∂skStdMeasure N ≤
            C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := skThreePt_pow_four_integral_rpow_le ht0 ht1
  let ε : ℝ := ε₀ / 2; have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j k hij hik hjk τ ↦
    div_rpow_le_div hij hε.1 hC.le (hbdC N h hs A B hij hik hjk τ)⟩

end CorrelationDecayBounds

end Papers.arxiv_2102_10178
