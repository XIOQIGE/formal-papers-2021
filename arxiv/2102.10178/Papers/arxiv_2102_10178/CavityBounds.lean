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

public import Papers.arxiv_2102_10178.CorrelationDecayTwoPt

/-!
# Cavity Removal $L^2$ Bounds, Zero-Row Conditioning, and Row-Sum Moments

Zero-row conditioning reductions, symmetric-matrix preservation, one-site cavity removal $L^2$
bounds for Sherrington–Kirkpatrick (SK) magnetizations at $0 \le t < \log 2$, and exact Gaussian
row-sum $L^2$ and $L^4$ moment identities used in proving the hierarchical and classical TAP
equations and overlap concentration.

## Main declarations

- **Zero-row conditioning reductions**:
  `Papers.arxiv_2102_10178.skExpect_zeroRow_insert_left`,
  `Papers.arxiv_2102_10178.skMag_zeroRow_insert_left`,
  `Papers.arxiv_2102_10178.skTwoPt_zeroRow_insert_left`,
  `Papers.arxiv_2102_10178.skExpect_zeroRow_of_mem_right`,
  `Papers.arxiv_2102_10178.skMag_zeroRow_of_mem_right`,
  `Papers.arxiv_2102_10178.skTwoPt_zeroRow_of_mem_right`.
- **Symmetrizer preservation and uniform $L^2$ two-point helper**:
  `Papers.arxiv_2102_10178.skSymmetrize_skScaledMatrix`,
  `Papers.arxiv_2102_10178.skSymmetrize_skRowScaledMatrix`,
  `Papers.arxiv_2102_10178.skSymmetrize_skBondUpdate_skRowScaledMatrix`,
  `Papers.arxiv_2102_10178.skRowScaledMatrix_zero_mem_profile`,
  `Papers.arxiv_2102_10178.skZeroRow_skScaledMatrix_eq`,
  `Papers.arxiv_2102_10178.skBondUpdate_zero_skScaledMatrix_eq`,
  `Papers.arxiv_2102_10178.skTwoPt_sq_integral_uniform_le`.
- **One-site cavity removal $L^2$ bounds**:
  `Papers.arxiv_2102_10178.skMag_cond_sub_removed_sq_integral_rowScale_le`,
  `Papers.arxiv_2102_10178.skMag_cond_sub_removed_sq_integral_le`,
  `Papers.arxiv_2102_10178.skMag_sub_removed_sq_integral_le`.
- **Gaussian row-sum $L^2$ and $L^4$ moment helpers**:
  `Papers.arxiv_2102_10178.integral_row_sum_sq_eq_of_nonneg`,
  `Papers.arxiv_2102_10178.integral_row_sum_pow_four_eq_of_nonneg`,
  `Papers.arxiv_2102_10178.integral_row_sum_sq_eq`,
  `Papers.arxiv_2102_10178.integral_row_sum_pow_four_eq`,
  `Papers.arxiv_2102_10178.integral_row_sum_pow_four_le`.

## Source correspondence

In `main.tex`:
- Section 3 (`eq:L2bnddimjA`, Remark 2): `skTwoPt_sq_integral_uniform_le`.
- Section 4 (`lm:hTAP1`, `lm:hTAP2`, lines 508–510 & 539):
  `skMag_cond_sub_removed_sq_integral_rowScale_le`, `skMag_cond_sub_removed_sq_integral_le`,
  `skMag_sub_removed_sq_integral_le`, `integral_row_sum_sq_eq`,
  `integral_row_sum_pow_four_le`.
- Section 6 (`prop:concentration`, lines 776 & 808): `skMag_sub_removed_sq_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology ENNReal

section ZeroRowConditioning

private lemma skReducedHam_zeroRow_insert_left_eq {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (σ : Fin N → Bool) :
    skReducedHam (skZeroRow g i) h (insert i A) B σ =
      skReducedHam g h A (insert i B) (Function.update σ i true) := by
  classical
  have hunion : insert i A ∪ B = A ∪ insert i B := by
    ext x; simp only [mem_union, mem_insert]; tauto
  simp only [skReducedHam_def, hunion]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a < b ∧ a ∉ A ∪ insert i B ∧ b ∉ A ∪ insert i B
    · have ha : a ≠ i := fun he ↦ hc.2.1 (mem_union_right A (he ▸ mem_insert_self i B))
      have hb : b ≠ i := fun he ↦ hc.2.2 (mem_union_right A (he ▸ mem_insert_self i B))
      rw [ite_eq_left hc, ite_eq_left hc, skZeroRow_of_ne g ha hb,
        Function.update_of_ne ha, Function.update_of_ne hb]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha_not : a ∉ A ∪ insert i B
    · have ha : a ≠ i := fun he ↦ ha_not (mem_union_right A (he ▸ mem_insert_self i B))
      rw [ite_eq_left ha_not, ite_eq_left ha_not, Function.update_of_ne ha,
        Finset.sum_insert hiA, skZeroRow_right, zero_mul, zero_add]
      congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
        have hjne : j ≠ i := fun he ↦ hiA (he ▸ hj)
        rw [skZeroRow_of_ne g ha hjne, Function.update_of_ne hjne]
    · rw [ite_eq_right ha_not, ite_eq_right ha_not]

/-- Conditioning on spin `i ∉ A ∪ B` when row and column `i` of `g` vanish reduces to removing
spin `i` into `B`:
$\langle f \rangle^{[A \cup \{i\}, B]}(\mathrm{skZeroRow}\, g\, i) =
\langle f \rangle^{[A, B \cup \{i\}]}(g)$ for any observable `f` independent of coordinate `i`. -/
theorem skExpect_zeroRow_insert_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ b, f (Function.update σ i b) = f σ) :
    skExpect (skZeroRow g i) h (insert i A) B τ f = skExpect g h A (insert i B) τ f := by
  classical
  have hbij (G₁ G₂ : (Fin N → Bool) → ℝ) (hG : ∀ σ, G₁ σ = G₂ (Function.update σ i true)) :
      (∑ σ ∈ skConfigSet (insert i A) B τ, G₁ σ) =
        ∑ σ' ∈ skConfigSet A (insert i B) τ, G₂ σ' := by
    refine Finset.sum_bij (fun σ _ ↦ Function.update σ i true) (fun σ hσ ↦ ?_)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_) (fun σ' hσ' ↦ ⟨Function.update σ' i (τ i), ?_, ?_⟩)
      (fun σ _ ↦ hG σ)
    · rw [mem_skConfigSet] at hσ ⊢
      refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
      · rw [Function.update_of_ne (fun he : x = i ↦ hiA (he ▸ hx))]
        exact hσ.1 x (mem_insert_of_mem hx)
      · rcases mem_insert.mp hxB with rfl | hxB'
        · simp
        · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB')
          rw [Function.update_of_ne hxi]
          exact hσ.2 x hxB' fun hm ↦ (mem_insert.mp hm).elim hxi hxA
    · have h1 := (mem_skConfigSet (insert i A) B τ _).mp hσ₁ |>.1 i (mem_insert_self i A)
      have h2 := (mem_skConfigSet (insert i A) B τ _).mp hσ₂ |>.1 i (mem_insert_self i A)
      ext x; by_cases hx : x = i
      · subst hx; exact h1.trans h2.symm
      · simpa [Function.update_of_ne hx] using congrFun heq x
    · rw [mem_skConfigSet] at hσ' ⊢
      refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hxA
        · simp
        · rw [Function.update_of_ne (fun he : x = i ↦ hiA (he ▸ hxA))]; exact hσ'.1 x hxA
      · rw [Function.update_of_ne (fun he : x = i ↦ hiB (he ▸ hxB))]
        exact hσ'.2 x (mem_insert_of_mem hxB) fun hm ↦ hxA (mem_insert_of_mem hm)
    · have ht := (mem_skConfigSet A (insert i B) τ _).mp hσ' |>.2 i (mem_insert_self i B) hiA
      ext x; by_cases hx : x = i <;> simp [hx, ht]
  rw [skExpect_def, skExpect_def, skPartition_def, skPartition_def,
    hbij _ (fun σ' ↦ skWeight g h A (insert i B) σ' * f σ') fun σ ↦ by
      simp only [skWeight_def, skReducedHam_zeroRow_insert_left_eq g h hiA σ, hf σ true],
    hbij _ (fun σ' ↦ skWeight g h A (insert i B) σ') fun σ ↦ by
      simp only [skWeight_def, skReducedHam_zeroRow_insert_left_eq g h hiA σ]]

/-- Zero-row conditioning reduction for magnetizations: for `i ∉ A ∪ B` and `k ≠ i`,
`skMag (skZeroRow g i) h (insert i A) B τ k = skMag g h A (insert i B) τ k`. -/
theorem skMag_zeroRow_insert_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (hki : k ≠ i)
    (τ : Fin N → Bool) :
    skMag (skZeroRow g i) h (insert i A) B τ k = skMag g h A (insert i B) τ k := by
  rw [skMag_def, skMag_def]
  exact skExpect_zeroRow_insert_left g h hiA hiB τ fun σ b ↦ by rw [Function.update_of_ne hki]

/-- Zero-row conditioning reduction for two-point correlations: for `i ∉ A ∪ B` and
`j ≠ i, k ≠ i`,
`skTwoPt (skZeroRow g i) h (insert i A) B τ j k = skTwoPt g h A (insert i B) τ j k`. -/
theorem skTwoPt_zeroRow_insert_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i j k : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (hji : j ≠ i) (hki : k ≠ i) (τ : Fin N → Bool) :
    skTwoPt (skZeroRow g i) h (insert i A) B τ j k = skTwoPt g h A (insert i B) τ j k := by
  rw [skTwoPt_def, skTwoPt_def, skMag_zeroRow_insert_left g h hiA hiB hji τ,
    skMag_zeroRow_insert_left g h hiA hiB hki τ]
  congr 1
  exact skExpect_zeroRow_insert_left g h hiA hiB τ fun σ b ↦ by
    rw [Function.update_of_ne hji, Function.update_of_ne hki]

private lemma skReducedHam_zeroRow_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∈ B) (σ : Fin N → Bool) :
    skReducedHam (skZeroRow g i) h A B σ = skReducedHam g h A B σ := by
  simp only [skReducedHam_def]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a < b ∧ a ∉ A ∪ B ∧ b ∉ A ∪ B
    · rw [ite_eq_left hc, ite_eq_left hc, skZeroRow_of_ne g
        (fun he : a = i ↦ hc.2.1 (mem_union_right A (he ▸ hiB)))
        (fun he : b = i ↦ hc.2.2 (mem_union_right A (he ▸ hiB)))]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha_not : a ∉ A ∪ B
    · rw [ite_eq_left ha_not, ite_eq_left ha_not]; congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [skZeroRow_of_ne g (fun he : a = i ↦ ha_not (mem_union_right A (he ▸ hiB)))
          (fun he : j = i ↦ hiA (he ▸ hj))]
    · rw [ite_eq_right ha_not, ite_eq_right ha_not]

/-- When `i ∉ A` and `i ∈ B`, `skZeroRow g i` does not alter `skExpect g h A B τ f`. -/
theorem skExpect_zeroRow_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∈ B) (τ : Fin N → Bool)
    (f : (Fin N → Bool) → ℝ) :
    skExpect (skZeroRow g i) h A B τ f = skExpect g h A B τ f := by
  simp only [skExpect_def, skPartition_def, skWeight_def,
    skReducedHam_zeroRow_of_mem_right g h hiA hiB]

/-- When `i ∉ A` and `i ∈ B`, `skZeroRow g i` does not alter `skMag g h A B τ k`. -/
theorem skMag_zeroRow_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∈ B) (τ : Fin N → Bool)
    (k : Fin N) : skMag (skZeroRow g i) h A B τ k = skMag g h A B τ k := by
  rw [skMag_def, skMag_def, skExpect_zeroRow_of_mem_right g h hiA hiB]

/-- When `i ∉ A` and `i ∈ B`, `skZeroRow g i` does not alter `skTwoPt g h A B τ j k`. -/
theorem skTwoPt_zeroRow_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∈ B) (τ : Fin N → Bool)
    (j k : Fin N) : skTwoPt (skZeroRow g i) h A B τ j k = skTwoPt g h A B τ j k := by
  rw [skTwoPt_def, skTwoPt_def, skExpect_zeroRow_of_mem_right g h hiA hiB,
    skMag_zeroRow_of_mem_right g h hiA hiB, skMag_zeroRow_of_mem_right g h hiA hiB]

end ZeroRowConditioning

section SymmetricPreservationAndTwoPtUniform

/-- `skSymmetrize` leaves `skScaledMatrix s w` invariant. -/
@[simp] theorem skSymmetrize_skScaledMatrix {N : ℕ} (s w : SKBond N → ℝ) :
    skSymmetrize (skScaledMatrix s w) = skScaledMatrix s w :=
  skSymmetrize_eq_self (skScaledMatrix_symm s w)

/-- `skSymmetrize` leaves `skRowScaledMatrix i s r w` invariant. -/
@[simp] theorem skSymmetrize_skRowScaledMatrix {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) : skSymmetrize (skRowScaledMatrix i s r w) = skRowScaledMatrix i s r w :=
  skSymmetrize_eq_self (skRowScaledMatrix_symm i s r w)

/-- `skSymmetrize` leaves single-bond updates of `skRowScaledMatrix i s r w` invariant. -/
@[simp] theorem skSymmetrize_skBondUpdate_skRowScaledMatrix {N : ℕ} (i : Fin N) (s : SKBond N → ℝ)
    (r : ℝ) (w : SKBond N → ℝ) (k : Fin N) (y : ℝ) :
    skSymmetrize (skBondUpdate (skRowScaledMatrix i s r w) i k y) =
      skBondUpdate (skRowScaledMatrix i s r w) i k y :=
  skSymmetrize_eq_self (skBondUpdate_symm (skRowScaledMatrix_symm i s r w) i k y)

/-- For `r ∈ [0, 1]` and variance profile `s e ∈ [0, t]`, `skRowScaledMatrix i s r w` equals
`skScaledMatrix (skRowMulScale i s r) w` with `skRowMulScale i s r e ∈ [0, t]`. -/
theorem skRowScaledMatrix_zero_mem_profile {N : ℕ} (i : Fin N) {s : SKBond N → ℝ} {t : ℝ}
    (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ e, skRowMulScale i s r e ∈ Set.Icc (0 : ℝ) t) ∧
      ∀ w, skRowScaledMatrix i s r w = skScaledMatrix (skRowMulScale i s r) w :=
  ⟨skRowMulScale_mem_Icc i hs hr, fun w ↦ skRowScaledMatrix_eq_skScaledMatrix i s hr.1 w⟩

/-- Zeroing row and column `i` of `skScaledMatrix s w` gives
`skScaledMatrix (skRowMulScale i s 0) w`. -/
theorem skZeroRow_skScaledMatrix_eq {N : ℕ} (s w : SKBond N → ℝ) (i : Fin N) :
    skZeroRow (skScaledMatrix s w) i = skScaledMatrix (skRowMulScale i s 0) w := by
  rw [← skRowScaledMatrix_zero i s w, skRowScaledMatrix_eq_skScaledMatrix i s le_rfl w]

/-- Setting bond `(i, k)` of `skScaledMatrix s w` to `0` gives
`skScaledMatrix (Function.update s (skBondOfNe hki) 0) w`. -/
theorem skBondUpdate_zero_skScaledMatrix_eq {N : ℕ} (s w : SKBond N → ℝ)
    {i k : Fin N} (hki : k ≠ i) : skBondUpdate (skScaledMatrix s w) i k 0 =
      skScaledMatrix (Function.update s (skBondOfNe hki) 0) w := by
  have hfun : (fun e' : SKBond N ↦ √(Function.update s (skBondOfNe hki) 0 e' / N) * w e') =
      Function.update (fun e' : SKBond N ↦ √(s e' / N) * w e') (skBondOfNe hki) 0 :=
    funext fun e' ↦ by by_cases he : e' = skBondOfNe hki <;> simp [he]
  conv_rhs => rw [skScaledMatrix_def, hfun]
  rw [skSymMatrix_update, skBondUpdate_skBondOfNe, ← skScaledMatrix_def]

private lemma sq_integral_le_of_rpow_integral_le {N : ℕ} (hN : 0 < (N : ℝ)) {ε C : ℝ}
    (hε : 0 < ε) {X : (SKBond N → ℝ) → ℝ}
    (hX2 : Integrable (fun w ↦ (X w) ^ 2) (skStdMeasure N))
    (hXp : Integrable (fun w ↦ |X w| ^ (2 + ε)) (skStdMeasure N))
    (hbd : ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (X w) ^ 2 ∂skStdMeasure N ≤ ((2 / (2 + ε)) * C + ε / (2 + ε)) / (N : ℝ) := by
  have hpt (w : SKBond N → ℝ) : (X w) ^ 2 ≤
      (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * |X w| ^ (2 + ε) + (ε / (2 + ε)) / (N : ℝ) := by
    have hp : Real.HolderConjugate ((2 + ε) / 2) ((2 + ε) / ε) :=
      ⟨by rw [inv_one]; field_simp, by positivity, by positivity⟩
    have hy := Real.young_inequality_of_nonneg (mul_nonneg hN.le (sq_nonneg (X w))) zero_le_one hp
    have hpow : ((N : ℝ) * (X w) ^ 2) ^ ((2 + ε) / 2) =
        (N : ℝ) ^ (1 + ε / 2) * |X w| ^ (2 + ε) := by
      rw [Real.mul_rpow hN.le (sq_nonneg (X w)),
        show (X w) ^ 2 = |X w| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs],
        ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * ((2 + ε) / 2) = 2 + ε by ring,
        show (1 + ε / 2 : ℝ) = (2 + ε) / 2 by ring]
    rw [hpow, Real.one_rpow, mul_one] at hy
    have hNmul : (N : ℝ) ^ (1 + ε / 2) = (N : ℝ) * (N : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_add hN, Real.rpow_one]
    calc (X w) ^ 2 = ((N : ℝ) * (X w) ^ 2) / (N : ℝ) := by field_simp [hN.ne']
      _ ≤ ((N : ℝ) ^ (1 + ε / 2) * |X w| ^ (2 + ε) / ((2 + ε) / 2) + 1 / ((2 + ε) / ε)) /
            (N : ℝ) := div_le_div_of_nonneg_right hy hN.le
      _ = _ := by rw [hNmul]; field_simp [hN.ne']
  have himono := integral_mono hX2 ((hXp.const_mul _).fun_add (integrable_const _)) hpt
  rw [integral_add (hXp.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at himono
  have hNp : (N : ℝ) ^ (ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hN_mul : (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) =
      ((2 / (2 + ε)) * C) / (N : ℝ) := by
    rw [Real.rpow_add hN, Real.rpow_one]; field_simp [hN.ne', hNp]
  exact (himono.trans (add_le_add (mul_le_mul_of_nonneg_left hbd (by positivity)) le_rfl)).trans_eq
    (by rw [hN_mul, add_div])

/-- Uniform-in-time $L^2$ decay bound $\mathbb{E}[(m_{ij}^{[A, B]})^2] \le C / N$ holding
uniformly for all $t \in [0, \log 2)$ and variance profiles $s_e \in [0, t]$. -/
theorem skTwoPt_sq_integral_uniform_le :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
          ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_uniform_le
  let ε : ℝ := ε₀ / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨(2 / (2 + ε)) * C + ε / (2 + ε), by positivity, fun N h t ht s hs A B i j hij τ ↦ ?_⟩
  have hN2 : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hX2 : Integrable (fun w ↦ (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2) (skStdMeasure N) :=
    (integrable_const (4 : ℝ)).mono' (((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.comp
      (continuous_skScaledMatrix s)).pow 2).measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTwoPt_le _ h A B τ i j) 2).trans_eq
        (by norm_num))
  have hXp : Integrable (fun w ↦ |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε))
      (skStdMeasure N) := (integrable_const ((2 : ℝ) ^ (2 + ε))).mono'
    ((((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.comp
      (continuous_skScaledMatrix s)).abs).rpow_const
      fun _ ↦ Or.inr (by linarith [hε.1])).measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_skTwoPt_le _ h A B τ i j) (by linarith [hε.1]))
  exact sq_integral_le_of_rpow_integral_le hNpos hε.1 hX2 hXp (hbdC N h ht hs A B hij τ)

end SymmetricPreservationAndTwoPtUniform

section CavityRemovalL2

private lemma integrable_of_cont_bounded_cb {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma integrable_skMag_sub_sq {N : ℕ} {G : (SKBond N → ℝ) → Fin N → Fin N → ℝ}
    (hG : Continuous G) (h : ℝ) (A₁ B₁ A₂ B₂ : Finset (Fin N))
    (τ₁ τ₂ : Fin N → Bool) (k : Fin N) :
    Integrable (fun w ↦ (skMag (G w) h A₁ B₁ τ₁ k - skMag (G w) h A₂ B₂ τ₂ k) ^ 2)
      (skStdMeasure N) := by
  refine integrable_of_cont_bounded_cb
    (((contDiff_skMag (n := 0) h A₁ B₁ τ₁ k).continuous.comp hG).sub
      ((contDiff_skMag (n := 0) h A₂ B₂ τ₂ k).continuous.comp hG) |>.pow 2) (M := 4) fun w ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := abs_le.mp (abs_skMag_le_one (G w) h A₁ B₁ τ₁ k)
  have h2 := abs_le.mp (abs_skMag_le_one (G w) h A₂ B₂ τ₂ k)
  nlinarith

private lemma abs_two_mul_neg_two_le {D m T : ℝ} (hm : |m| ≤ 1) :
    |2 * D * (-2 * m * T)| ≤ 4 * |D| * |T| := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
    show |(-2 : ℝ)| = 2 by norm_num]
  calc 2 * |D| * (2 * |m| * |T|) ≤ 2 * |D| * (2 * 1 * |T|) := by gcongr
    _ = 4 * |D| * |T| := by ring

private lemma abs_cavityDiff_formula_le {D m T M : ℝ} (hD : |D| ≤ 2)
    (hm : |m| ≤ 1) (hT : |T| ≤ M) :
    |2 * T ^ 2 + 2 * D * (-2 * m * T)| ≤ 2 * M ^ 2 + 8 * M := by
  have h1 : |2 * T ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_mul, abs_of_nonneg zero_le_two, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hT 2) zero_le_two
  have h2 : |2 * D * (-2 * m * T)| ≤ 8 * M := (abs_two_mul_neg_two_le hm).trans
    (by calc 4 * |D| * |T| ≤ 4 * 2 * M := by gcongr
          _ = 8 * M := by ring)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma cavityDiff_deriv_deriv_eq {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (τ' : Fin N → Bool) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k - skMag (skSymmetrize g') h ∅ (insert i B) τ' k
    deriv (deriv (fun y ↦ (D (skBondUpdate g i l y)) ^ 2)) (g i l) =
      2 * (skTwoPt g h {i} B τ' k l) ^ 2 +
        2 * D g * (-2 * skMag g h {i} B τ' l * skTwoPt g h {i} B τ' k l) := by
  intro D
  have hl_not : l ∉ ({i} : Finset (Fin N)) ∪ B := by simp [hil.symm, hlB]
  have hsym_upd (y : ℝ) := skSymmetrize_eq_self (skBondUpdate_symm hsym i l y)
  have hconst_rem (y : ℝ) := skMag_bondUpdate_of_mem_right g h hil
    (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k y
  let f : ℝ → ℝ := fun y ↦ D (skBondUpdate g i l y)
  let f' : ℝ → ℝ := fun y ↦ isingSpin (τ' i) * skTwoPt (skBondUpdate g i l y) h {i} B τ' k l
  let f'' : ℝ → ℝ := fun y ↦
    -2 * skMag (skBondUpdate g i l y) h {i} B τ' l * skTwoPt (skBondUpdate g i l y) h {i} B τ' k l
  have hf1 (y : ℝ) : HasDerivAt f (f' y) y := by
    have hD : f = fun y ↦ skMag (skBondUpdate g i l y) h {i} B τ' k -
        skMag (skBondUpdate g i l 0) h ∅ (insert i B) τ' k := funext fun y ↦ by
      simp only [f, D, hsym_upd, hconst_rem]
    rw [hD]
    exact (hasDerivAt_skMag_bondUpdate_cond g h hil
      (mem_singleton_self i) hl_not τ' k y).sub_const _
  have hf2 (y : ℝ) : HasDerivAt f' (f'' y) y := by
    refine ((hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_singleton_self i)
      hl_not τ' k l y).const_mul (isingSpin (τ' i))).congr_deriv ?_
    have hsq : isingSpin (τ' i) * isingSpin (τ' i) = 1 := by rw [← sq, isingSpin_sq]
    rw [skThreePt_self_snd_thd]
    linear_combination (-2 * skMag (skBondUpdate g i l y) h {i} B τ' l *
      skTwoPt (skBondUpdate g i l y) h {i} B τ' k l) * hsq
  have hcomp := deriv_deriv_comp_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2) hf1 hf2 (g i l)
  simp only [f, f', f'', skBondUpdate_apply_self hsym i l] at hcomp
  rw [hcomp, mul_pow, isingSpin_sq, one_mul]

private lemma cavityDiff_row_term_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {B : Finset (Fin N)} {i k l : Fin N} (hl : l ∈ Finset.univ.erase i)
    (τ' : Fin N → Bool) (x : ℝ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hTwoPt : l ∉ B → l ≠ k →
      ∫ w, (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) ^ 2 ∂skStdMeasure N ≤
        C₂ / (N : ℝ)) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k - skMag (skSymmetrize g') h ∅ (insert i B) τ' k
    let φ_x : ℝ := ∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N
    (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
      (if l = k then (t / N) * 10 else 0) +
        (if l ∉ B ∧ l ≠ k then (t / N) * (φ_x + 6 * C₂ / (N : ℝ)) else 0) := by
  intro D φ_x
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hli : l ≠ i := Finset.ne_of_mem_erase hl
  have hsl_nn : 0 ≤ skSymMatrix s i l / N := by
    rw [skSymMatrix_skBondOfNe s hli]; exact div_nonneg (hs _).1 hNpos.le
  have hsl_le : skSymMatrix s i l / N ≤ t / N := by
    rw [skSymMatrix_skBondOfNe s hli]; exact div_le_div_of_nonneg_right (hs _).2 hNpos.le
  have ht_nn : 0 ≤ t := (hs (skBondOfNe hli)).1.trans (hs (skBondOfNe hli)).2
  have hφ_nn : 0 ≤ φ_x := integral_nonneg fun w ↦ sq_nonneg _
  by_cases hlB : l ∈ B
  · have hzero (w : SKBond N → ℝ) :
        deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) = 0 := by
      have hconst : (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2) =
          fun _ ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l 0)) ^ 2 := funext fun y ↦ by
          dsimp only [D]
          rw [skSymmetrize_skBondUpdate_skRowScaledMatrix,
            skSymmetrize_skBondUpdate_skRowScaledMatrix,
            skMag_bondUpdate_of_mem_right _ h hli.symm
              (Or.inr (mem_sdiff.mpr ⟨hlB, by simp [hli]⟩)) τ' k y,
            skMag_bondUpdate_of_mem_right _ h hli.symm
              (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k y]
      simp [hconst]
    simp_rw [hzero, integral_zero, mul_zero]; split_ifs <;> positivity
  · have hdd_eq (w : SKBond N → ℝ) :
        deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) =
        2 * (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) ^ 2 +
          2 * D (skRowScaledMatrix i s x w) *
            (-2 * skMag (skRowScaledMatrix i s x w) h {i} B τ' l *
              skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) :=
      cavityDiff_deriv_deriv_eq (skRowScaledMatrix_symm i s x w) h hli.symm hlB τ'
    have hD_bd (w : SKBond N → ℝ) : |D (skRowScaledMatrix i s x w)| ≤ 2 := by
      dsimp only [D]
      linarith [abs_sub (skMag (skSymmetrize (skRowScaledMatrix i s x w)) h {i} B τ' k)
        (skMag (skSymmetrize (skRowScaledMatrix i s x w)) h ∅ (insert i B) τ' k),
        abs_skMag_le_one (skSymmetrize (skRowScaledMatrix i s x w)) h {i} B τ' k,
        abs_skMag_le_one (skSymmetrize (skRowScaledMatrix i s x w)) h ∅ (insert i B) τ' k]
    have hcont_rs := continuous_skRowScaledMatrix i s x
    have hint_dd : Integrable (fun w ↦ deriv (deriv (fun y ↦
        (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
        (skRowScaledMatrix i s x w i l)) (skStdMeasure N) := by
      simp_rw [hdd_eq]
      refine integrable_of_cont_bounded_cb ?_ (M := 24) fun w ↦
        (abs_cavityDiff_formula_le (hD_bd w) (abs_skMag_le_one _ h {i} B τ' l)
          (abs_skTwoPt_le _ h {i} B τ' k l)).trans_eq (by norm_num)
      have h2p := (contDiff_skTwoPt (n := 0) h {i} B τ' k l).continuous.comp hcont_rs
      have hml := (contDiff_skMag (n := 0) h {i} B τ' l).continuous.comp hcont_rs
      have hD := (((contDiff_skMag (n := 0) h {i} B τ' k).continuous.comp
        ((contDiff_skSymmetrize (n := 0) N).continuous.comp hcont_rs)).sub
        ((contDiff_skMag (n := 0) h ∅ (insert i B) τ' k).continuous.comp
        ((contDiff_skSymmetrize (n := 0) N).continuous.comp hcont_rs)))
      exact (continuous_const.mul (h2p.pow 2)).add
        ((continuous_const.mul hD).mul ((continuous_const.mul hml).mul h2p))
    by_cases hlk : l = k
    · subst hlk; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      have hpt (w : SKBond N → ℝ) : deriv (deriv (fun y ↦
          (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ≤ 10 := by
        rw [hdd_eq]
        exact (le_abs_self _).trans ((abs_cavityDiff_formula_le (hD_bd w)
          (abs_skMag_le_one _ h {i} B τ' l)
          (abs_skTwoPt_self_le_one _ h {i} B τ' l)).trans_eq (by norm_num))
      have him : ∫ w, deriv (deriv (fun y ↦
            (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤ 10 :=
        (integral_mono hint_dd (integrable_const 10) hpt).trans_eq (by simp [measureReal_def])
      exact (mul_le_mul_of_nonneg_left him hsl_nn).trans
        (mul_le_mul_of_nonneg_right hsl_le (by norm_num))
    · simp only [hlk, ↓reduceIte, hlB, not_false_eq_true, ne_eq, and_self, zero_add]
      have hD_int := integrable_skMag_sub_sq (G := fun w ↦ skSymmetrize (skRowScaledMatrix i s x w))
        ((contDiff_skSymmetrize (n := 0) N).continuous.comp hcont_rs) h {i} B ∅ (insert i B) τ' τ' k
      have hint_2p : Integrable (fun w ↦
          (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) ^ 2) (skStdMeasure N) :=
        integrable_of_cont_bounded_cb (((contDiff_skTwoPt (n := 0) h {i} B τ' k l).continuous.comp
          hcont_rs).pow 2) (M := 4) fun w ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (abs_skTwoPt_le (skRowScaledMatrix i s x w) h {i} B τ' k l)]
      have hpt (w : SKBond N → ℝ) : deriv (deriv (fun y ↦
          (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ≤ (D (skRowScaledMatrix i s x w)) ^ 2 +
            6 * (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) ^ 2 := by
        rw [hdd_eq]
        have hcross := (le_abs_self _).trans
          (abs_two_mul_neg_two_le (D := D (skRowScaledMatrix i s x w))
            (T := skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l)
            (abs_skMag_le_one (skRowScaledMatrix i s x w) h {i} B τ' l))
        nlinarith [sq_nonneg (|D (skRowScaledMatrix i s x w)| -
          2 * |skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l|),
          sq_abs (D (skRowScaledMatrix i s x w)),
          sq_abs (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l)]
      have him := integral_mono hint_dd (hD_int.fun_add (hint_2p.const_mul 6)) hpt
      rw [integral_add hD_int (hint_2p.const_mul 6), integral_const_mul] at him
      have him2 : ∫ w, deriv (deriv (fun y ↦
            (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤ φ_x + 6 * C₂ / (N : ℝ) := by
        change _ ≤ φ_x + 6 * _ at him
        have h2p := mul_le_mul_of_nonneg_left (hTwoPt hlB hlk) (by norm_num : (0 : ℝ) ≤ 6)
        exact (him.trans (add_le_add le_rfl h2p)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left him2 hsl_nn).trans
        (mul_le_mul_of_nonneg_right hsl_le (by positivity))

private lemma cavityDiff_row_deriv_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {B : Finset (Fin N)} {i k : Fin N} (hki : k ≠ i) (τ' : Fin N → Bool) (x : ℝ)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hTwoPt : ∀ l ∈ Finset.univ.erase i, l ∉ B → l ≠ k →
      ∫ w, (skTwoPt (skRowScaledMatrix i s x w) h {i} B τ' k l) ^ 2 ∂skStdMeasure N ≤
        C₂ / (N : ℝ)) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k - skMag (skSymmetrize g') h ∅ (insert i B) τ' k
    ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
      t * (∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N) +
        t * (10 + 6 * C₂) / (N : ℝ) := by
  classical
  intro D
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  let φ_x : ℝ := ∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N
  have hφ_nn : 0 ≤ φ_x := integral_nonneg fun w ↦ sq_nonneg _
  have ht_nn : 0 ≤ t := (hs (skBondOfNe hki)).1.trans (hs (skBondOfNe hki)).2
  have hsum := Finset.sum_le_sum fun l hl ↦
    cavityDiff_row_term_le hN h hs hl τ' x hC₂ (hTwoPt l hl)
  rw [Finset.sum_add_distrib] at hsum
  have hsum1 : (∑ l ∈ Finset.univ.erase i, if l = k then (t / N) * 10 else 0) ≤
      (t / N) * 10 := by rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; positivity]
  let c2 : ℝ := (t / N) * (φ_x + 6 * C₂ / (N : ℝ))
  have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
  have hsum2 : (∑ l ∈ Finset.univ.erase i, if l ∉ B ∧ l ≠ k then c2 else 0) ≤
      t * φ_x + 6 * t * C₂ / (N : ℝ) := by
    calc _ ≤ ∑ _ ∈ Finset.univ.erase i, c2 :=
          Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hc2_nn]
      _ ≤ (N : ℝ) * c2 := by simpa using mul_le_mul_of_nonneg_right hcard hc2_nn
      _ = t * φ_x + 6 * t * C₂ / (N : ℝ) := by dsimp [c2]; field_simp [hNpos.ne']
  calc _ ≤ (t / N) * 10 + (t * φ_x + 6 * t * C₂ / (N : ℝ)) :=
          hsum.trans (add_le_add hsum1 hsum2)
    _ = t * φ_x + t * (10 + 6 * C₂) / (N : ℝ) := by ring

/-- One-site cavity removal $L^2$ bound along the row-scaled interpolation matrix
`skRowScaledMatrix i s r w` for `0 ≤ t < Real.log 2` and `r ∈ [0, 1]`. -/
theorem skMag_cond_sub_removed_sq_integral_rowScale_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (B : Finset (Fin N)) {i k : Fin N}, i ∉ B → k ≠ i → k ∉ B →
        ∀ (τ' : Fin N → Bool) {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 →
          ∫ w, (skMag (skRowScaledMatrix i s r w) h {i} B τ' k -
            skMag (skRowScaledMatrix i s r w) h ∅ (insert i B) τ' k) ^ 2
            ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_uniform_le
  let C : ℝ := Real.exp ((Real.log 2 + 1) / 2) * (Real.log 2 * (10 + 6 * C₂))
  refine ⟨C, by have : 0 < Real.log 2 := Real.log_pos one_lt_two; dsimp [C]; positivity,
    fun N h s hs B i k hiB hki _ τ' r hr ↦ ?_⟩
  have hN2 : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨k, i, hki⟩)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  let D : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skMag (skSymmetrize g) h {i} B τ' k - skMag (skSymmetrize g) h ∅ (insert i B) τ' k
  let Φ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ (D g) ^ 2
  have hD_pdb : PolyDerivBounded D :=
    ((polyDerivBounded_skMag h {i} B τ' k).comp_clm (skSymmetrizeCLM N)).sub
      ((polyDerivBounded_skMag h ∅ (insert i B) τ' k).comp_clm (skSymmetrizeCLM N))
  let φ : ℝ → ℝ := fun x ↦ ∫ w, Φ (skRowScaledMatrix i s x w) ∂skStdMeasure N
  let φ' : ℝ → ℝ := fun x ↦ x * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
    ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s x w) i l y)))
      (skRowScaledMatrix i s x w i l) ∂skStdMeasure N
  have hφ_deriv (x : ℝ) : HasDerivAt φ (φ' x) x :=
    integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun e ↦ (hs e).1) hD_pdb.sq x
  let ψ : ℝ → ℝ := fun u ↦ φ (r * u); let ψ' : ℝ → ℝ := fun u ↦ φ' (r * u) * r
  let α : ℝ := (t + 1) / 2; let β : ℝ := (t * (10 + 6 * C₂) / (N : ℝ)) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hψ_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ' u ≤ 2 * u * (α * ψ u + β) := fun u hu ↦ by
    have hru : r * u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hu.1, (mul_le_of_le_one_left hu.1 hr.2).trans hu.2⟩
    have hrow := cavityDiff_row_deriv_le hN1 h hs hki τ' (r * u) hC₂.le fun l _ _ hlk ↦ by
      simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hru.1]
      exact hbd₂ N h ⟨ht0, ht1⟩ (skRowMulScale_mem_Icc i hs hru) {i} B hlk.symm τ'
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hφ_nn : 0 ≤ φ (r * u) := integral_nonneg fun w ↦ sq_nonneg _
    have hrhs_nn : 0 ≤ t * φ (r * u) + t * (10 + 6 * C₂) / (N : ℝ) := by positivity
    calc ψ' u = r ^ 2 * u * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
          ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s (r * u) w) i l y)))
            (skRowScaledMatrix i s (r * u) w i l) ∂skStdMeasure N := by dsimp [ψ', φ']; ring
      _ ≤ r ^ 2 * u * (t * φ (r * u) + t * (10 + 6 * C₂) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hrow (mul_nonneg (sq_nonneg r) hu.1)
      _ ≤ 1 * u * (t * φ (r * u) + t * (10 + 6 * C₂) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2_le hu.1) hrhs_nn
      _ ≤ 2 * u * (α * ψ u + β) := by dsimp [ψ, α, β]; nlinarith [hu.1]
  have hψ0 : ψ 0 = 0 := by
    have hzero (w : SKBond N → ℝ) : Φ (skRowScaledMatrix i s 0 w) = 0 := by
      dsimp only [Φ, D]
      rw [skRowScaledMatrix_zero, skSymmetrize_eq_self (skZeroRow_symm (skScaledMatrix_symm s w) i)]
      have h1 := skMag_zeroRow_insert_left (skScaledMatrix s w) h (notMem_empty i) hiB hki τ'
      have h2 := skMag_zeroRow_of_mem_right (skScaledMatrix s w) h
        (notMem_empty i) (mem_insert_self i B) τ' k
      simp only [insert_empty_eq] at h1; rw [h1, h2, sub_self, sq, zero_mul]
    simp only [ψ, mul_zero, φ, hzero, integral_zero]
  have hexp_le : Real.exp α - 1 ≤ Real.exp ((Real.log 2 + 1) / 2) := by
    have h1 := Real.exp_le_exp.mpr (show α ≤ (Real.log 2 + 1) / 2 by dsimp [α]; linarith)
    linarith
  have hba_le : β / α ≤ (Real.log 2 * (10 + 6 * C₂)) / (N : ℝ) := by
    dsimp [α, β]
    rw [show ((t * (10 + 6 * C₂) / (N : ℝ)) / 2) / ((t + 1) / 2) =
        (t / (t + 1)) * ((10 + 6 * C₂) / (N : ℝ)) from by
      have ht1p : t + 1 ≠ 0 := by linarith
      field_simp [ht1p, hNpos.ne']]
    exact (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left ht0 zero_lt_one
      (by linarith)).trans ((div_one t).symm ▸ ht1.le)) (by positivity)).trans_eq (by ring)
  have hψ1 : ψ 1 ≤ C / (N : ℝ) :=
    calc ψ 1 ≤ Real.exp α * ψ 0 + (Real.exp α - 1) * (β / α) := gronwall_sq_Icc_zero_one hα
          (fun u _ ↦ (hφ_deriv (r * u)).comp u (by simpa using (hasDerivAt_id u).const_mul r))
          hψ_bd
      _ = (Real.exp α - 1) * (β / α) := by rw [hψ0, mul_zero, zero_add]
      _ ≤ Real.exp ((Real.log 2 + 1) / 2) * ((Real.log 2 * (10 + 6 * C₂)) / (N : ℝ)) :=
            mul_le_mul hexp_le hba_le (by dsimp [α, β]; positivity) (Real.exp_pos _).le
      _ = C / (N : ℝ) := by dsimp [C]; ring
  simpa only [ψ, mul_one, φ, Φ, D, skSymmetrize_skRowScaledMatrix] using hψ1

/-- One-site cavity removal $L^2$ bound for conditioned magnetizations at `r = 1`:
for $0 \le t < \log 2$,
$\mathbb{E}\bigl[(m_k^{[\{i\}, B]}(\tau') - m_k^{[\emptyset, B \cup \{i\}]}(\tau'))^2\bigr]
\le C / N$. -/
theorem skMag_cond_sub_removed_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (B : Finset (Fin N)) {i k : Fin N}, i ∉ B → k ≠ i → k ∉ B →
        ∀ (τ' : Fin N → Bool),
          ∫ w, (skMag (skScaledMatrix s w) h {i} B τ' k -
            skMag (skScaledMatrix s w) h ∅ (insert i B) τ' k) ^ 2
            ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skMag_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  refine ⟨C, hC, fun N h s hs B i k hiB hki hkB τ' ↦ ?_⟩
  simpa only [skRowScaledMatrix_one] using
    hbd N h hs B hiB hki hkB τ' (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)

/-- One-site cavity removal $L^2$ bound for unconditioned magnetizations:
for $0 \le t < \log 2$,
$\mathbb{E}\bigl[(m_k^{(B)} - m_k^{(B \cup \{i\})})^2\bigr] \le C / N$. -/
theorem skMag_sub_removed_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (B : Finset (Fin N)) {i k : Fin N}, i ∉ B → k ≠ i → k ∉ B →
        ∀ (τ : Fin N → Bool),
          ∫ w, (skMag (skScaledMatrix s w) h ∅ B τ k -
            skMag (skScaledMatrix s w) h ∅ (insert i B) τ k) ^ 2
            ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skMag_cond_sub_removed_sq_integral_le ht0 ht1
  refine ⟨2 * C, by positivity, fun N h s hs B i k hiB hki hkB τ ↦ ?_⟩
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have hΔ_int (τ' : Fin N → Bool) := integrable_skMag_sub_sq
    (continuous_skScaledMatrix s) h {i} B ∅ (insert i B) τ' τ' k
  have hLHS_int := integrable_skMag_sub_sq (continuous_skScaledMatrix s) h ∅ B ∅ (insert i B) τ τ k
  have hpt (w : SKBond N → ℝ) :
      (skMag (skScaledMatrix s w) h ∅ B τ k -
        skMag (skScaledMatrix s w) h ∅ (insert i B) τ k) ^ 2 ≤
        (skMag (skScaledMatrix s w) h {i} B τp k -
          skMag (skScaledMatrix s w) h ∅ (insert i B) τp k) ^ 2 +
        (skMag (skScaledMatrix s w) h {i} B τm k -
          skMag (skScaledMatrix s w) h ∅ (insert i B) τm k) ^ 2 := by
    let g := skScaledMatrix s w
    have hcond := skExpect_eq_cond_avg (skScaledMatrix_symm s w) h
      (notMem_empty i) hiB τ (fun σ ↦ isingSpin (σ k))
    simp only [← skMag_def, insert_empty_eq] at hcond
    have hrp := (skMag_update_not_mem g h (B := insert i B) (notMem_empty i) τ true k).symm
    have hrm := (skMag_update_not_mem g h (B := insert i B) (notMem_empty i) τ false k).symm
    let a := (1 + skMag g h ∅ B τ i) / 2; let b := (1 - skMag g h ∅ B τ i) / 2
    let dp := skMag g h {i} B τp k - skMag g h ∅ (insert i B) τp k
    let dm := skMag g h {i} B τm k - skMag g h ∅ (insert i B) τm k
    have hmi := abs_le.mp (abs_skMag_le_one g h ∅ B τ i)
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hrem : a * skMag g h ∅ (insert i B) τp k + b * skMag g h ∅ (insert i B) τm k =
        skMag g h ∅ (insert i B) τ k := by
      rw [← hrp, ← hrm]; linear_combination skMag g h ∅ (insert i B) τ k * hab
    have hdiff : skMag g h ∅ B τ k - skMag g h ∅ (insert i B) τ k = a * dp + b * dm := by
      dsimp [g, a, b, dp, dm, τp, τm] at hrem ⊢; rw [hcond, ← hrem]; ring
    rw [show skMag (skScaledMatrix s w) h ∅ B τ k -
        skMag (skScaledMatrix s w) h ∅ (insert i B) τ k = a * dp + b * dm from hdiff]
    have hid : a * dp ^ 2 + b * dm ^ 2 - (a * dp + b * dm) ^ 2 =
        (a + b - 1) * (a * dp ^ 2 + b * dm ^ 2) + a * b * (dp - dm) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    have hsq : 0 ≤ a * b * (dp - dm) ^ 2 := mul_nonneg (mul_nonneg ha0 hb0) (sq_nonneg _)
    nlinarith [sq_nonneg dp, sq_nonneg dm]
  have him := integral_mono hLHS_int ((hΔ_int τp).fun_add (hΔ_int τm)) hpt
  rw [integral_add (hΔ_int τp) (hΔ_int τm)] at him
  exact (him.trans (add_le_add (hbd N h hs B hiB hki hkB τp)
    (hbd N h hs B hiB hki hkB τm))).trans_eq (by ring)

end CavityRemovalL2

section GaussianRowSumMoments

private lemma lintegral_ofReal_pow_two_mul_eq_iSup {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((f x) ^ (2 * m)) ∂μ =
      ⨆ n : ℕ, ENNReal.ofReal (∫ x, min ((f x) ^ (2 * m)) (n : ℝ) ∂μ) := by
  have hm_even (x : α) : 0 ≤ (f x) ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
  have hmin (n : ℕ) : ENNReal.ofReal (∫ x, min ((f x) ^ (2 * m)) (n : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (min ((f x) ^ (2 * m)) (n : ℝ)) ∂μ := by
    have hnn (x : α) : 0 ≤ min ((f x) ^ (2 * m)) (n : ℝ) := le_min (hm_even x) (Nat.cast_nonneg n)
    have hint : Integrable (fun x ↦ min ((f x) ^ (2 * m)) (n : ℝ)) μ :=
      (integrable_const (n : ℝ)).mono'
        ((hf.pow_const (2 * m)).min measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact min_le_right _ _)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint.aestronglyMeasurable,
      ENNReal.ofReal_toReal
        ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp hint.hasFiniteIntegral |>.ne)]
  simp_rw [hmin]
  rw [← lintegral_iSup (fun n ↦ ((hf.pow_const (2 * m)).min measurable_const).ennreal_ofReal)
    (fun a b hab x ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hab)))]
  refine lintegral_congr fun x ↦ Eq.symm (le_antisymm
    (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge ((f x) ^ (2 * m))
  exact le_iSup_of_le (f := fun n : ℕ ↦ ENNReal.ofReal (min ((f x) ^ (2 * m)) (n : ℝ))) n
    (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))

private lemma integral_fintype_sum_pow_two_mul_eq {ι : Type*} [Fintype ι] (c : ι → ℝ) (m : ℕ) :
    ∫ w : ι → ℝ, (∑ k, c k * w k) ^ (2 * m) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      ∫ z : ℝ, (√(∑ k, c k ^ 2) * z) ^ (2 * m) ∂gaussianReal 0 1 := by
  have hm_even (x : ℝ) : 0 ≤ x ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
  have hl_m : Measurable fun w : ι → ℝ ↦ ∑ k, c k * w k :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hr_m : Measurable fun z : ℝ ↦ √(∑ k, c k ^ 2) * z := measurable_const.mul measurable_id
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦ hm_even _)
      (hl_m.pow_const _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ hm_even _)
      (hr_m.pow_const _).aestronglyMeasurable,
    lintegral_ofReal_pow_two_mul_eq_iSup _ hl_m m, lintegral_ofReal_pow_two_mul_eq_iSup _ hr_m m]
  refine congrArg ENNReal.toReal (iSup_congr fun n ↦ congrArg ENNReal.ofReal ?_)
  exact integral_fintype_sum_comp_eq_sqrt c
    (continuous_pow (2 * m) |>.min continuous_const).measurable ⟨n, fun x ↦ by
      rw [abs_of_nonneg (le_min (hm_even x) (Nat.cast_nonneg n))]; exact min_le_right _ (n : ℝ)⟩

private lemma integrable_row_sum_pow {N : ℕ} (i : Fin N) (s : SKBond N → ℝ)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ} (hF_cont : Continuous F)
    {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) (m : ℕ) :
    Integrable (fun w ↦ (∑ k ∈ Finset.univ.erase i,
      skScaledMatrix s w i k * F (skScaledMatrix s w) k) ^ m) (skStdMeasure N) := by
  let C_s : ℝ := ∑ e : SKBond N, |√(s e / N)|
  have hCs_nn : 0 ≤ C_s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine integrable_of_abs_le_const_add_norm_pow (((continuous_finsetSum _ fun k _ ↦
    (((continuous_apply k).comp ((continuous_apply i).comp (continuous_skScaledMatrix s))).mul
      ((continuous_apply k).comp (hF_cont.comp (continuous_skScaledMatrix s))))).pow m).measurable
    |>.aestronglyMeasurable) (((N : ℝ) * C_s * |M|) ^ m) m fun w ↦ ?_
  have hnorm : ‖skScaledMatrix s w‖ ≤ C_s * ‖w‖ := by
    rw [skScaledMatrix_def]
    refine (norm_skSymMatrix_le _).trans
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hCs_nn (norm_nonneg w))).2 fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun e' ↦ |√(s e' / N)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)) (norm_le_pi_norm w e) (abs_nonneg _) hCs_nn
  have hterm (k : Fin N) : |skScaledMatrix s w i k * F (skScaledMatrix s w) k| ≤
      C_s * |M| * (1 + ‖w‖) := by
    rw [abs_mul]
    have hg : |skScaledMatrix s w i k| ≤ C_s * (1 + ‖w‖) :=
      ((norm_le_pi_norm (skScaledMatrix s w i) k).trans (norm_le_pi_norm _ i)).trans
        (hnorm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hCs_nn))
    exact (mul_le_mul hg ((hF_bd _ k).trans (le_abs_self M)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
  have hsum : |∑ k ∈ Finset.univ.erase i, skScaledMatrix s w i k * F (skScaledMatrix s w) k| ≤
      (N : ℝ) * C_s * |M| * (1 + ‖w‖) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hterm k).trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ C_s * |M| * (1 + ‖w‖))))
  rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hsum m).trans_eq (mul_pow _ _ m)

private lemma skScaledMatrix_indep_row {N : ℕ} (i : Fin N) (s : SKBond N → ℝ)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (w₁ : {e : SKBond N // e.1.1 = i ∨ e.1.2 = i} → ℝ)
    (w₂ : {e : SKBond N // ¬(e.1.1 = i ∨ e.1.2 = i)} → ℝ) (k : Fin N) :
    F (skScaledMatrix s (fun e ↦
        if he : e.1.1 = i ∨ e.1.2 = i then w₁ ⟨e, he⟩ else w₂ ⟨e, he⟩)) k =
      F (skScaledMatrix s (fun e ↦
        if he : e.1.1 = i ∨ e.1.2 = i then 0 else w₂ ⟨e, he⟩)) k := by
  refine hF_indep _ _ (fun a b ha hb ↦ ?_) k
  rw [skScaledMatrix_def, skScaledMatrix_def]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab]
    simp [show ¬(a = i ∨ b = i) from fun h ↦ h.elim ha hb]
  · simp
  · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba]
    simp [show ¬(b = i ∨ a = i) from fun h ↦ h.elim hb ha]

private lemma row_sum_split_identities {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (w₁ : {e : SKBond N // e.1.1 = i ∨ e.1.2 = i} → ℝ)
    (w₂ : {e : SKBond N // ¬(e.1.1 = i ∨ e.1.2 = i)} → ℝ) :
    let p : SKBond N → Prop := fun e ↦ e.1.1 = i ∨ e.1.2 = i
    let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
      fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
    let other : SKBond N → Fin N := fun e ↦ if e.1.1 = i then e.1.2 else e.1.1
    (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s (wfull w₁ w₂) i k * F (skScaledMatrix s (wfull w₁ w₂)) k) =
      (∑ e : {e : SKBond N // p e},
        (√(s e.1 / N) * F (skScaledMatrix s (wfull 0 w₂)) (other e.1)) * w₁ e) ∧
    (∑ e : {e : SKBond N // p e},
        (√(s e.1 / N) * F (skScaledMatrix s (wfull 0 w₂)) (other e.1)) ^ 2) =
      ∑ k ∈ Finset.univ.erase i,
        (skSymMatrix s i k / N) * (F (skScaledMatrix s (wfull 0 w₂)) k) ^ 2 := by
  intro p wfull other
  let fwd : ∀ k ∈ Finset.univ.erase i, {e : SKBond N // p e} := fun k hk ↦
    ⟨skBondOfNe (Finset.ne_of_mem_erase hk), skBondOfNe_touches (Finset.ne_of_mem_erase hk)⟩
  have hbwd_mem : ∀ e ∈ (Finset.univ : Finset {e : SKBond N // p e}),
      other e.1 ∈ Finset.univ.erase i := fun e _ ↦ Finset.mem_erase.mpr
    ⟨by dsimp only [other]; split_ifs with h1
        · rw [← h1]; exact e.1.2.ne'
        · exact e.2.resolve_left h1 ▸ e.1.2.ne, Finset.mem_univ _⟩
  have hleft_inv : ∀ k (hk : k ∈ Finset.univ.erase i), other (fwd k hk).1 = k := fun k hk ↦ by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    dsimp only [other, fwd]; rw [skBondOfNe_def]; by_cases hik : i < k <;> simp [hik, hki]
  have hright_inv : ∀ (e : {e : SKBond N // p e})
      (he : e ∈ (Finset.univ : Finset {e : SKBond N // p e})),
      fwd (other e.1) (hbwd_mem e he) = e := fun e _ ↦ by
    apply Subtype.ext; dsimp only [fwd, other]; split_ifs with h1
    · have hlt : i < e.1.1.2 := h1 ▸ e.1.2
      simp only [skBondOfNe_def, hlt, ↓reduceDIte]; exact Subtype.ext (Prod.ext h1.symm rfl)
    · have h2 : e.1.1.2 = i := e.2.resolve_left h1
      have hnlt : ¬(i < e.1.1.1) := h2 ▸ e.1.2.asymm
      simp only [skBondOfNe_def, hnlt, ↓reduceDIte]; exact Subtype.ext (Prod.ext rfl h2.symm)
  refine ⟨Finset.sum_bij' (fun k hk ↦ fwd k hk) (fun e _ ↦ other e.1)
      (fun _ _ ↦ Finset.mem_univ _) hbwd_mem hleft_inv hright_inv fun k hk ↦ ?_,
    Finset.sum_bij' (fun e _ ↦ other e.1) (fun k hk ↦ fwd k hk) hbwd_mem
      (fun _ _ ↦ Finset.mem_univ _) hright_inv hleft_inv fun e _ ↦ ?_⟩
  · have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have htouch : p (skBondOfNe hki) := skBondOfNe_touches hki
    have hg : skScaledMatrix s (wfull w₁ w₂) i k = √(s (skBondOfNe hki) / N) * w₁ (fwd k hk) := by
      rw [skScaledMatrix_def, skSymMatrix_skBondOfNe _ hki]
      dsimp only [wfull, fwd]; simp only [htouch, ↓reduceDIte]
    have hind : F (skScaledMatrix s (wfull w₁ w₂)) k = F (skScaledMatrix s (wfull 0 w₂)) k := by
      simpa only [wfull, Pi.zero_apply] using skScaledMatrix_indep_row i s hF_indep w₁ w₂ k
    rw [hg, hind, hleft_inv k hk]; dsimp only [fwd]; ring
  · have he_eq : skBondOfNe (Finset.ne_of_mem_erase (hbwd_mem e (Finset.mem_univ e))) = e.1 :=
      congrArg Subtype.val (hright_inv e (Finset.mem_univ e))
    have hs_eq : skSymMatrix s i (other e.1) = s e.1 := by
      rw [skSymMatrix_skBondOfNe s (Finset.ne_of_mem_erase (hbwd_mem e (Finset.mem_univ e))), he_eq]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hs e.1) (Nat.cast_nonneg N)), hs_eq]

private lemma sq_le_sq_of_abs_le {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 :=
  sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma integral_row_sum_pow_two_mul_eq_of_nonneg {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) (m : ℕ) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s w i k * F (skScaledMatrix s w) k) ^ (2 * m) ∂skStdMeasure N =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) *
        ∫ w, (∑ k ∈ Finset.univ.erase i,
          (skSymMatrix s i k / N) * (F (skScaledMatrix s w) k) ^ 2) ^ m ∂skStdMeasure N := by
  let p : SKBond N → Prop := fun e ↦ e.1.1 = i ∨ e.1.2 = i
  let μ₁ : Measure ({e : SKBond N // p e} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hR_int : Integrable (fun w ↦ (∑ k ∈ Finset.univ.erase i,
      (skSymMatrix s i k / N) * (F (skScaledMatrix s w) k) ^ 2) ^ m) (skStdMeasure N) :=
    integrable_of_cont_bounded_cb ((continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (((continuous_apply k).comp (hF_cont.comp (continuous_skScaledMatrix s))).pow 2)).pow m)
      (M := (∑ k ∈ Finset.univ.erase i, |skSymMatrix s i k / N| * M ^ 2) ^ m) fun w ↦ by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)) m
      rw [abs_mul, abs_of_nonneg (sq_nonneg (F (skScaledMatrix s w) k))]
      exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le (hF_bd _ k)) (abs_nonneg _)
  rw [skStdMeasure_def, integral_pi_gaussian_split p
      (integrable_row_sum_pow i s hF_cont hF_bd (2 * m)), integral_pi_gaussian_split p hR_int]
  have hinner (w₂ : {e // ¬ p e} → ℝ) :
      ∫ w₁ : {e // p e} → ℝ, (∑ k ∈ Finset.univ.erase i,
          skScaledMatrix s (fun e ↦ if he : p e then w₁ ⟨e, he⟩ else w₂ ⟨e, he⟩) i k *
            F (skScaledMatrix s (fun e ↦ if he : p e then w₁ ⟨e, he⟩ else w₂ ⟨e, he⟩)) k) ^
            (2 * m) ∂μ₁ =
        (Nat.doubleFactorial (2 * m - 1) : ℝ) *
          ∫ w₁ : {e // p e} → ℝ, (∑ k ∈ Finset.univ.erase i,
            (skSymMatrix s i k / N) *
              (F (skScaledMatrix s (fun e ↦ if he : p e then w₁ ⟨e, he⟩ else w₂ ⟨e, he⟩)) k) ^
                2) ^ m ∂μ₁ := by
    let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
      fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
    let c : {e : SKBond N // p e} → ℝ := fun e ↦ √(s e.1 / N) *
      F (skScaledMatrix s (wfull 0 w₂)) (if e.1.1.1 = i then e.1.1.2 else e.1.1.1)
    have hsplit (w₁ : {e // p e} → ℝ) := row_sum_split_identities i hs hF_indep w₁ w₂
    have h1 : (fun w₁ : {e // p e} → ℝ ↦ (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s (wfull w₁ w₂) i k * F (skScaledMatrix s (wfull w₁ w₂)) k) ^ (2 * m)) =
        fun w₁ ↦ (∑ e : {e : SKBond N // p e}, c e * w₁ e) ^ (2 * m) :=
      funext fun w₁ ↦ congrArg (· ^ (2 * m)) (hsplit w₁).1
    have h2 : (fun w₁ : {e // p e} → ℝ ↦ (∑ k ∈ Finset.univ.erase i,
        (skSymMatrix s i k / N) * (F (skScaledMatrix s (wfull w₁ w₂)) k) ^ 2) ^ m) =
        fun _ ↦ (∑ e : {e : SKBond N // p e}, c e ^ 2) ^ m := funext fun w₁ ↦ by
      have hcon : (∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
            (F (skScaledMatrix s (wfull w₁ w₂)) k) ^ 2) =
          ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
            (F (skScaledMatrix s (wfull 0 w₂)) k) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hind := skScaledMatrix_indep_row i s hF_indep w₁ w₂ k
          simpa only [wfull, Pi.zero_apply] using congrArg (fun z ↦ _ * z ^ 2) hind
      rw [hcon, (hsplit w₁).2]
    change ∫ w₁, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s (wfull w₁ w₂) i k * F (skScaledMatrix s (wfull w₁ w₂)) k) ^ (2 * m) ∂μ₁ =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) * ∫ w₁, (∑ k ∈ Finset.univ.erase i,
        (skSymMatrix s i k / N) * (F (skScaledMatrix s (wfull w₁ w₂)) k) ^ 2) ^ m ∂μ₁
    rw [h1, h2, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_fintype_sum_pow_two_mul_eq c m, show (fun z : ℝ ↦
        (√(∑ e : {e : SKBond N // p e}, c e ^ 2) * z) ^ (2 * m)) =
        fun z ↦ (√(∑ e : {e : SKBond N // p e}, c e ^ 2)) ^ (2 * m) * z ^ (2 * m) by
        ext z; rw [mul_pow], integral_const_mul]
    have hz := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at hz
    rw [hz, pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
  rw [integral_congr_ae (ae_of_all _ hinner), integral_const_mul]

/-- Exact Gaussian row-sum $L^2$ moment identity for general nonnegative bond variances `s`, when
`F` is continuous, bounded, and depends only on bonds not touching `i`. -/
theorem integral_row_sum_sq_eq_of_nonneg {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s w i k * F (skScaledMatrix s w) k) ^ 2 ∂skStdMeasure N =
      ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, (F (skScaledMatrix s w) k) ^ 2 ∂skStdMeasure N := by
  have heq := integral_row_sum_pow_two_mul_eq_of_nonneg i hs hF_indep hF_cont hF_bd 1
  have hdf : Nat.doubleFactorial (2 * 1 - 1) = 1 := rfl
  simp only [mul_one, pow_one, hdf, Nat.cast_one, one_mul] at heq
  have hint (k : Fin N) (_ : k ∈ Finset.univ.erase i) : Integrable
      (fun w ↦ (skSymMatrix s i k / N) * (F (skScaledMatrix s w) k) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bounded_cb (continuous_const.mul
      (((continuous_apply k).comp (hF_cont.comp (continuous_skScaledMatrix s))).pow 2))
      (M := |skSymMatrix s i k / N| * M ^ 2) fun w ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (F (skScaledMatrix s w) k))]
      exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le (hF_bd _ k)) (abs_nonneg _)
  rw [heq, integral_finsetSum _ hint]; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- Exact Gaussian row-sum $L^4$ moment identity for general nonnegative bond variances `s`, when
`F` is continuous, bounded, and depends only on bonds not touching `i`. -/
theorem integral_row_sum_pow_four_eq_of_nonneg {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s w i k * F (skScaledMatrix s w) k) ^ 4 ∂skStdMeasure N =
      3 * ∫ w, (∑ k ∈ Finset.univ.erase i,
        (skSymMatrix s i k / N) * (F (skScaledMatrix s w) k) ^ 2) ^ 2 ∂skStdMeasure N := by
  have heq := integral_row_sum_pow_two_mul_eq_of_nonneg i hs hF_indep hF_cont hF_bd 2
  have hdf : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
  simpa [hdf] using heq

/-- Exact Gaussian row-sum $L^2$ moment identity at uniform variance `t ≥ 0`:
$\mathbb{E}[(\sum_{k \neq i} g_{ik} F_k(g))^2] = \frac{t}{N}\sum_{k \neq i}\mathbb{E}[F_k(g)^2]$. -/
theorem integral_row_sum_sq_eq {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin N)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix (fun _ ↦ t) w i k * F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2 ∂skStdMeasure N =
      (t / N) * ∑ k ∈ Finset.univ.erase i,
        ∫ w, (F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2 ∂skStdMeasure N := by
  rw [integral_row_sum_sq_eq_of_nonneg i (fun _ ↦ ht) hF_indep hF_cont hF_bd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [skSymMatrix_skBondOfNe (fun _ ↦ t) (Finset.ne_of_mem_erase hk)]

/-- Exact Gaussian row-sum $L^4$ moment identity at uniform variance `t ≥ 0`:
$\mathbb{E}[(\sum_{k \neq i} g_{ik} F_k(g))^4] =
3(\frac{t}{N})^2 \mathbb{E}[(\sum_{k \neq i} F_k(g)^2)^2]$. -/
theorem integral_row_sum_pow_four_eq {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin N)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix (fun _ ↦ t) w i k * F (skScaledMatrix (fun _ ↦ t) w) k) ^ 4 ∂skStdMeasure N =
      3 * (t / N) ^ 2 * ∫ w, (∑ k ∈ Finset.univ.erase i,
        (F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2) ^ 2 ∂skStdMeasure N := by
  rw [integral_row_sum_pow_four_eq_of_nonneg i (fun _ ↦ ht) hF_indep hF_cont hF_bd]
  have hsum (w : SKBond N → ℝ) :
      (∑ k ∈ Finset.univ.erase i, (skSymMatrix (fun _ ↦ t) i k / N) *
          (F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2) ^ 2 = (t / N) ^ 2 *
          (∑ k ∈ Finset.univ.erase i, (F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2) ^ 2 := by
    rw [← mul_pow]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [skSymMatrix_skBondOfNe (fun _ ↦ t) (Finset.ne_of_mem_erase hk)]
  simp_rw [hsum, integral_const_mul]; ring

/-- Gaussian row-sum $L^4$ moment bound at uniform variance `t ≥ 0`:
$\mathbb{E}[(\sum_{k \neq i} g_{ik} F_k(g))^4] \le
3(\frac{t}{N})^2 \mathbb{E}[(\sum_{k \neq i} F_k(g)^2)^2]$. -/
theorem integral_row_sum_pow_four_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin N)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ}
    (hF_indep : ∀ g₁ g₂, (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) → ∀ k, F g₁ k = F g₂ k)
    (hF_cont : Continuous F) {M : ℝ} (hF_bd : ∀ g k, |F g k| ≤ M) :
    ∫ w, (∑ k ∈ Finset.univ.erase i,
        skScaledMatrix (fun _ ↦ t) w i k * F (skScaledMatrix (fun _ ↦ t) w) k) ^ 4
      ∂skStdMeasure N ≤
      3 * (t / N) ^ 2 * ∫ w, (∑ k ∈ Finset.univ.erase i,
        (F (skScaledMatrix (fun _ ↦ t) w) k) ^ 2) ^ 2 ∂skStdMeasure N :=
  (integral_row_sum_pow_four_eq ht i hF_indep hF_cont hF_bd).le

end GaussianRowSumMoments

end Papers.arxiv_2102_10178
