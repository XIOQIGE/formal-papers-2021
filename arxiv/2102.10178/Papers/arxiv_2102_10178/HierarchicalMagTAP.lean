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

public import Papers.arxiv_2102_10178.CavityBounds

/-!
# Hierarchical TAP Equations for SK Magnetizations ($t < \log 2$)

High-temperature $L^2$ hierarchical Thouless–Anderson–Palmer (TAP) equations for the finite-volume
Sherrington–Kirkpatrick (SK) magnetizations at $0 \le t < \log 2$, together with the log-ratio
($\mathrm{artanh}$) estimate, general variance-profile version, and arbitrary-probability-space
transfer via `HasLaw`.

## Main declarations

- **Log-ratio hierarchical TAP $L^2$ bounds**:
  `Papers.arxiv_2102_10178.artanh_skMag_sub_cavity_sq_integral_le_of_profile`,
  `Papers.arxiv_2102_10178.artanh_skMag_sub_cavity_sq_integral_le`.
- **Hierarchical magnetization TAP $L^2$ bounds (`lm:hTAP1`, `eq:hTAP1`)**:
  `Papers.arxiv_2102_10178.skMag_sub_tanh_cavity_sq_integral_le_of_profile`,
  `Papers.arxiv_2102_10178.skMag_sub_tanh_cavity_sq_integral_le`,
  `Papers.arxiv_2102_10178.skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw`.

## Source correspondence

In `main.tex`:
- Section 1 (`thm:main`, `eq:hTAP1`, lines 177–179):
  `skMag_sub_tanh_cavity_sq_integral_le`,
  `skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw`.
- Section 4 (`lm:hTAP1`, lines 481–514):
  `artanh_skMag_sub_cavity_sq_integral_le`,
  `skMag_sub_tanh_cavity_sq_integral_le`,
  `skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section TanhLipschitz

private lemma abs_tanh_sub_tanh_le (x y : ℝ) :
    |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hlt {a b : ℝ} (hab : a < b) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun z ↦ 1 / Real.cosh z ^ 2) hab Real.continuous_tanh.continuousOn
      (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hcosh : 1 ≤ Real.cosh c ^ 2 := by nlinarith [Real.one_le_cosh c]
    have hslope_nn : 0 ≤ 1 / Real.cosh c ^ 2 := by positivity
    have hslope_le : 1 / Real.cosh c ^ 2 ≤ 1 := div_le_one_of_le₀ hcosh (by positivity)
    rw [abs_sub_comm (Real.tanh a) (Real.tanh b), abs_sub_comm a b, abs_of_pos hba]
    have hdiff : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ hba.ne']
    rw [hdiff, abs_mul, abs_of_nonneg hslope_nn, abs_of_pos hba]
    exact mul_le_of_le_one_left hba.le hslope_le
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt hxy
  · simp
  · rw [abs_sub_comm (Real.tanh x) (Real.tanh y), abs_sub_comm x y]
    exact hlt hyx

end TanhLipschitz

section HierarchicalMagTAP

private noncomputable def hTapLogResidual {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  Real.artanh (skMag (skSymmetrize g) h ∅ ∅ τ i) -
    (h + ∑ j ∈ Finset.univ.erase i, g i j * skMag (skSymmetrize g) h ∅ {i} τ j)

private lemma hTapLogResidual_def {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    (g : Fin N → Fin N → ℝ) :
    hTapLogResidual h τ i g = Real.artanh (skMag (skSymmetrize g) h ∅ ∅ τ i) -
      (h + ∑ j ∈ Finset.univ.erase i, g i j * skMag (skSymmetrize g) h ∅ {i} τ j) := rfl

private lemma integrable_of_cont_bounded_hmt {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma polyDerivBounded_hTapLogResidual {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i : Fin N) :
    PolyDerivBounded (hTapLogResidual h τ i) := by
  simp_rw [funext fun g ↦ hTapLogResidual_def h τ i g]
  refine (polyDerivBounded_artanh_skMag_symmetrize h (notMem_empty i) (notMem_empty i) τ).sub
    ((polyDerivBounded_const h).add (polyDerivBounded_sum (Finset.univ.erase i) fun j _ ↦ ?_))
  exact (polyDerivBounded_entry i j).mul
    ((polyDerivBounded_skMag h ∅ {i} τ j).comp_clm (skSymmetrizeCLM N))

private lemma hTapLogResidual_zeroRow {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (τ : Fin N → Bool) (i : Fin N) (hsym : ∀ a b, g b a = g a b) :
    hTapLogResidual h τ i (skZeroRow g i) = 0 := by
  rw [hTapLogResidual_def, skSymmetrize_eq_self (skZeroRow_symm hsym i),
    skMag_zeroRow_self g h (notMem_empty i) (notMem_empty i) τ, Real.artanh_tanh]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      skZeroRow g i i j * skMag (skZeroRow g i) h ∅ {i} τ j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [skZeroRow_left, zero_mul]
  rw [hsum, add_zero, sub_self]

private lemma deriv_deriv_sq_hTapLogResidual_bondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k : Fin N} (hki : k ≠ i) (τ : Fin N → Bool) :
    deriv (deriv (fun y ↦ (hTapLogResidual h τ i (skBondUpdate g i k y)) ^ 2)) (g i k) =
      2 * (skEps i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ - skMag g h ∅ {i} τ k) ^ 2 +
        2 * hTapLogResidual h τ i g *
          (-2 * skEps i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ *
            skDelta i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ) := by
  have hsym_upd (y : ℝ) := skSymmetrize_eq_self (skBondUpdate_symm hsym i k y)
  have hrem (j : Fin N) (y : ℝ) :
      skMag (skBondUpdate g i k y) h ∅ {i} τ j = skMag g h ∅ {i} τ j := by
    have h0 := skMag_bondUpdate_of_mem_right g h hki.symm
      (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ j y
    have h1 := skMag_bondUpdate_of_mem_right g h hki.symm
      (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ j (g i k)
    rw [skBondUpdate_apply_self hsym i k] at h1
    exact h0.trans h1.symm
  let f : ℝ → ℝ := fun y ↦ hTapLogResidual h τ i (skBondUpdate g i k y)
  let f' : ℝ → ℝ := fun y ↦
    skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h {i} ∅ τ' k) τ - skMag g h ∅ {i} τ k
  let f'' : ℝ → ℝ := fun y ↦
    -2 * skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h {i} ∅ τ' k) τ *
      skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h {i} ∅ τ' k) τ
  have hf1 (y : ℝ) : HasDerivAt f (f' y) y := by
    have hf_eq : f = fun y' ↦ Real.artanh (skMag (skBondUpdate g i k y') h ∅ ∅ τ i) -
        (h + ∑ j ∈ Finset.univ.erase i,
          (skBondUpdate g i k y') i j * skMag g h ∅ {i} τ j) := funext fun y' ↦ by
      simp only [f, hTapLogResidual_def, hsym_upd, hrem]
    have h_artanh := hasDerivAt_artanh_skMag_bondUpdate hsym h hki.symm
      (notMem_empty i) (notMem_empty i) (notMem_empty k) (notMem_empty k) τ y
    rw [insert_empty_eq] at h_artanh
    have h_term (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
        HasDerivAt (fun y' ↦ (skBondUpdate g i k y') i j * skMag g h ∅ {i} τ j)
          (if j = k then skMag g h ∅ {i} τ k else 0) y := by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, skBondUpdate_self_entry]
        simpa using (hasDerivAt_id y).mul_const (skMag g h ∅ {i} τ j)
      · simp only [hjk, ↓reduceIte]
        have hconst : (fun y' ↦ (skBondUpdate g i k y') i j * skMag g h ∅ {i} τ j) =
            fun _ ↦ g i j * skMag g h ∅ {i} τ j := funext fun y' ↦ by
          rw [skBondUpdate_of_ne g y' (fun hc ↦ hjk hc.2) (fun hc ↦ hji hc.2)]
        rw [hconst]
        exact hasDerivAt_const y _
    have h_sum : HasDerivAt
        (fun y' ↦ h + ∑ j ∈ Finset.univ.erase i,
          (skBondUpdate g i k y') i j * skMag g h ∅ {i} τ j)
        (skMag g h ∅ {i} τ k) y := by
      refine ((HasDerivAt.fun_sum h_term).const_add h).congr_deriv ?_
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩]
    rw [hf_eq]
    exact h_artanh.sub h_sum
  have hf2 (y : ℝ) : HasDerivAt f' (f'' y) y := by
    let τp := Function.update τ i true
    let τm := Function.update τ i false
    have hkAB : k ∉ ({i} : Finset (Fin N)) ∪ ∅ := by simp [hki]
    have hp := hasDerivAt_skMag_bondUpdate_cond g h hki.symm (mem_singleton_self i) hkAB τp k y
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hki.symm (mem_singleton_self i) hkAB τm k y
    have hf'_eq : f' = fun y' ↦ (1 / 2 : ℝ) *
        (skMag (skBondUpdate g i k y') h {i} ∅ τp k +
          skMag (skBondUpdate g i k y') h {i} ∅ τm k) - skMag g h ∅ {i} τ k := funext fun y' ↦ by
      simp only [f', skEps_def, τp, τm]
    rw [hf'_eq]
    refine (((hp.add hm).const_mul (1 / 2 : ℝ)).sub_const _).congr_deriv ?_
    simp only [f'', skEps_def, skDelta_def, τp, τm, skTwoPt_self,
      show isingSpin (Function.update τ i true i) = 1 by simp,
      show isingSpin (Function.update τ i false i) = -1 by simp]
    ring
  have hcomp := deriv_deriv_comp_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2) hf1 hf2 (g i k)
  simp only [f, f', f'', skBondUpdate_apply_self hsym i k] at hcomp
  exact hcomp

private lemma hTapLogResidual_row_term_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {i k : Fin N} (hk : k ∈ Finset.univ.erase i) (τ : Fin N → Bool) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hRem : ∀ τ', ∫ w, (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k -
        skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' k) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ))
    (hDelta : ∫ w, (skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ) ^ 2
        ∂skStdMeasure N ≤ C₂ / (N : ℝ)) :
    let φ_r : ℝ := ∫ w, (hTapLogResidual h τ i (skRowScaledMatrix i s r w)) ^ 2 ∂skStdMeasure N
    (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦
          (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
      (t / N) * (φ_r + (2 * C₁ + 4 * C₂) / (N : ℝ)) := by
  intro φ_r
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hsk_nn : 0 ≤ skSymMatrix s i k / N := by
    rw [skSymMatrix_skBondOfNe s hki]; exact div_nonneg (hs _).1 hNpos.le
  have hsk_le : skSymMatrix s i k / N ≤ t / N := by
    rw [skSymMatrix_skBondOfNe s hki]; exact div_le_div_of_nonneg_right (hs _).2 hNpos.le
  have hdd_eq (w : SKBond N → ℝ) :
      deriv (deriv (fun y ↦
        (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
        (skRowScaledMatrix i s r w i k) =
      2 * (skEps i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ -
          skMag (skRowScaledMatrix i s r w) h ∅ {i} τ k) ^ 2 +
        2 * hTapLogResidual h τ i (skRowScaledMatrix i s r w) *
          (-2 * skEps i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ *
            skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ) :=
    deriv_deriv_sq_hTapLogResidual_bondUpdate (skRowScaledMatrix_symm i s r w) h hki τ
  let F_dd : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    2 * (skEps i (fun τ' ↦ skMag (skSymmetrize g) h {i} ∅ τ' k) τ -
        skMag (skSymmetrize g) h ∅ {i} τ k) ^ 2 +
      2 * hTapLogResidual h τ i g *
        (-2 * skEps i (fun τ' ↦ skMag (skSymmetrize g) h {i} ∅ τ' k) τ *
          skDelta i (fun τ' ↦ skMag (skSymmetrize g) h {i} ∅ τ' k) τ)
  have hF_dd_pdb : PolyDerivBounded F_dd := by
    have heps := polyDerivBounded_skEps i
      (fun τ' ↦ (polyDerivBounded_skMag h {i} ∅ τ' k).comp_clm (skSymmetrizeCLM N)) τ
    have hrem := (polyDerivBounded_skMag h ∅ {i} τ k).comp_clm (skSymmetrizeCLM N)
    have hdel := polyDerivBounded_skDelta i
      (fun τ' ↦ (polyDerivBounded_skMag h {i} ∅ τ' k).comp_clm (skSymmetrizeCLM N)) τ
    exact ((heps.sub hrem).sq.smul 2).add
      (((polyDerivBounded_hTapLogResidual h τ i).smul 2).mul ((heps.smul (-2)).mul hdel))
  have hint_dd : Integrable (fun w ↦ deriv (deriv (fun y ↦
      (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
      (skRowScaledMatrix i s r w i k)) (skStdMeasure N) := by
    have heq : (fun w ↦ deriv (deriv (fun y ↦
        (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
        (skRowScaledMatrix i s r w i k)) =
        fun w ↦ F_dd (skScaledMatrix (skRowMulScale i s r) w) := funext fun w ↦ by
      rw [hdd_eq, ← skRowScaledMatrix_eq_skScaledMatrix i s hr.1 w]
      simp only [F_dd, skSymmetrize_skRowScaledMatrix]
    rw [heq]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r) hF_dd_pdb
  have hX2_int : Integrable (fun w ↦ (hTapLogResidual h τ i (skRowScaledMatrix i s r w)) ^ 2)
      (skStdMeasure N) := by
    simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr.1]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
      (polyDerivBounded_hTapLogResidual h τ i).sq
  have hcont_rs := continuous_skRowScaledMatrix i s r
  have hRem_int (τ' : Fin N → Bool) : Integrable (fun w ↦
      (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k -
        skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' k) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bounded_hmt
      ((((contDiff_skMag (n := 0) h {i} ∅ τ' k).continuous.comp hcont_rs).sub
        ((contDiff_skMag (n := 0) h ∅ {i} τ' k).continuous.comp hcont_rs)).pow 2)
      (M := 4) fun w ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := abs_le.mp (abs_skMag_le_one (skRowScaledMatrix i s r w) h {i} ∅ τ' k)
        have h2 := abs_le.mp (abs_skMag_le_one (skRowScaledMatrix i s r w) h ∅ {i} τ' k)
        nlinarith
  have hDelta_int : Integrable (fun w ↦
      (skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ) ^ 2)
      (skStdMeasure N) :=
    integrable_of_cont_bounded_hmt
      (((contDiff_skDelta (n := 0) i
        (fun τ' ↦ contDiff_skMag h {i} ∅ τ' k) τ).continuous.comp hcont_rs).pow 2)
      (M := 1) fun w ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hd := abs_le.mp (abs_skDelta_le i
          (F := fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ
          (abs_skMag_le_one (skRowScaledMatrix i s r w) h {i} ∅ (Function.update τ i true) k)
          (abs_skMag_le_one (skRowScaledMatrix i s r w) h {i} ∅ (Function.update τ i false) k))
        nlinarith
  let τp := Function.update τ i true
  let τm := Function.update τ i false
  have hpt (w : SKBond N → ℝ) :
      deriv (deriv (fun y ↦
        (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
        (skRowScaledMatrix i s r w i k) ≤
      (hTapLogResidual h τ i (skRowScaledMatrix i s r w)) ^ 2 +
        (skMag (skRowScaledMatrix i s r w) h {i} ∅ τp k -
          skMag (skRowScaledMatrix i s r w) h ∅ {i} τp k) ^ 2 +
        (skMag (skRowScaledMatrix i s r w) h {i} ∅ τm k -
          skMag (skRowScaledMatrix i s r w) h ∅ {i} τm k) ^ 2 +
        4 * (skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ) ^ 2 := by
    rw [hdd_eq]
    let g := skRowScaledMatrix i s r w
    have hp_rem : skMag g h ∅ {i} τp k = skMag g h ∅ {i} τ k :=
      skMag_update_not_mem g h (notMem_empty i) τ true k
    have hm_rem : skMag g h ∅ {i} τm k = skMag g h ∅ {i} τ k :=
      skMag_update_not_mem g h (notMem_empty i) τ false k
    have he_bd : |skEps i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ| ≤ 1 :=
      abs_skEps_le i τ (abs_skMag_le_one g h {i} ∅ τp k) (abs_skMag_le_one g h {i} ∅ τm k)
    let X := hTapLogResidual h τ i g
    let Dp := skMag g h {i} ∅ τp k - skMag g h ∅ {i} τp k
    let Dm := skMag g h {i} ∅ τm k - skMag g h ∅ {i} τm k
    let e := skEps i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ
    let Δ := skDelta i (fun τ' ↦ skMag g h {i} ∅ τ' k) τ
    have he_diff : e - skMag g h ∅ {i} τ k = (1 / 2 : ℝ) * (Dp + Dm) := by
      dsimp [e, Dp, Dm]; rw [skEps_def, hp_rem, hm_rem]; ring
    change 2 * (e - skMag g h ∅ {i} τ k) ^ 2 + 2 * X * (-2 * e * Δ) ≤
      X ^ 2 + Dp ^ 2 + Dm ^ 2 + 4 * Δ ^ 2
    rw [he_diff]
    have h1 : 2 * ((1 / 2 : ℝ) * (Dp + Dm)) ^ 2 ≤ Dp ^ 2 + Dm ^ 2 := by
      nlinarith [sq_nonneg (Dp - Dm)]
    have he_sq : e ^ 2 ≤ 1 := by nlinarith [abs_le.mp (show |e| ≤ 1 from he_bd)]
    have h2 : 2 * X * (-2 * e * Δ) ≤ X ^ 2 + 4 * Δ ^ 2 := by
      nlinarith [sq_nonneg (X + 2 * e * Δ), mul_nonneg (sub_nonneg.mpr he_sq) (sq_nonneg Δ)]
    linarith
  have him := integral_mono hint_dd
    (((hX2_int.fun_add (hRem_int τp)).fun_add (hRem_int τm)).fun_add (hDelta_int.const_mul 4)) hpt
  rw [integral_add ((hX2_int.fun_add (hRem_int τp)).fun_add (hRem_int τm))
      (hDelta_int.const_mul 4),
    integral_add (hX2_int.fun_add (hRem_int τp)) (hRem_int τm),
    integral_add hX2_int (hRem_int τp), integral_const_mul] at him
  have him2 : ∫ w, deriv (deriv (fun y ↦
      (hTapLogResidual h τ i (skBondUpdate (skRowScaledMatrix i s r w) i k y)) ^ 2))
      (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤ φ_r + (2 * C₁ + 4 * C₂) / (N : ℝ) := by
    change _ ≤ φ_r + _ + _ + 4 * _ at him
    have h4 := mul_le_mul_of_nonneg_left hDelta (by norm_num : (0 : ℝ) ≤ 4)
    have hsum_le := add_le_add (add_le_add (add_le_add (le_refl φ_r) (hRem τp)) (hRem τm)) h4
    exact (him.trans hsum_le).trans_eq (by ring)
  have hφ_nn : 0 ≤ φ_r := integral_nonneg fun w ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ φ_r + (2 * C₁ + 4 * C₂) / (N : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left him2 hsk_nn).trans (mul_le_mul_of_nonneg_right hsk_le hrhs_nn)

/-- Log-ratio hierarchical TAP $L^2$ bound for general variance profiles $s_e \in [0, t]$ with
$0 \le t < \log 2$:
$\mathbb{E}\bigl[(\mathrm{artanh}(m_i) -
(h + \sum_{j \ne i} g_{ij} m_j^{(i)}))^2\bigr] \le C / N$. -/
theorem artanh_skMag_sub_cavity_sq_integral_le_of_profile
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (τ : Fin N → Bool) (i : Fin N),
        ∫ w, (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i) -
          (h + ∑ j ∈ Finset.univ.erase i,
            skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := skMag_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := skDelta_skMag_sq_integral_le ht0 ht1
  let C : ℝ := 2 * C₁ + 4 * C₂
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun N h s hs τ i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Fin.elim0 i
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNreal : (0 : ℝ) < N := by positivity
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hzero (w : SKBond N → ℝ) : skScaledMatrix s w = skZeroRow 0 i := by
      ext a b
      rw [skScaledMatrix_def, skZeroRow_def]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hs0 : s ⟨(a, b), hab⟩ = 0 := le_antisymm (hs _).2 (hs _).1
        rw [skSymMatrix_lt _ hab, hs0, zero_div, Real.sqrt_zero, zero_mul]
        split_ifs <;> rfl
      · simp
      · have hs0 : s ⟨(b, a), hba⟩ = 0 := le_antisymm (hs _).2 (hs _).1
        rw [skSymMatrix_gt _ hba, hs0, zero_div, Real.sqrt_zero, zero_mul]
        split_ifs <;> rfl
    have heq : (fun w ↦ (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i) -
        (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2) =
        fun _ ↦ (0 : ℝ) := funext fun w ↦ by
      have hz := hTapLogResidual_zeroRow (0 : Fin N → Fin N → ℝ) h τ i (fun _ _ ↦ rfl)
      rw [← hzero w, hTapLogResidual_def, skSymmetrize_skScaledMatrix] at hz
      rw [hz, zero_pow two_ne_zero]
    rw [heq, integral_zero]
    exact div_nonneg hC.le hNreal.le
  · let Φ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ (hTapLogResidual h τ i g) ^ 2
    let φ : ℝ → ℝ := fun r ↦ ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N
    let φ' : ℝ → ℝ := fun r ↦ r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
      ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
        (skRowScaledMatrix i s r w i k) ∂skStdMeasure N
    have hφ_deriv (r : ℝ) : HasDerivAt φ (φ' r) r :=
      integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun e ↦ (hs e).1)
        (polyDerivBounded_hTapLogResidual h τ i).sq r
    have hφ0 : φ 0 = 0 := by
      have hzero (w : SKBond N → ℝ) : Φ (skRowScaledMatrix i s 0 w) = 0 := by
        dsimp only [Φ]
        rw [skRowScaledMatrix_zero, hTapLogResidual_zeroRow _ h τ i (skScaledMatrix_symm s w),
          zero_pow two_ne_zero]
      simp only [φ, hzero, integral_zero]
    let α : ℝ := t / 2
    let β : ℝ := t * C / (2 * N)
    have hα : 0 < α := half_pos ht_pos
    have hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, φ' r ≤ 2 * r * (α * φ r + β) := fun r hr ↦ by
      have hsum : (∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
          ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
            (skRowScaledMatrix i s r w i k) ∂skStdMeasure N) ≤
          ∑ _ ∈ Finset.univ.erase i, (t / N) * (φ r + C / (N : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hRem (τ' : Fin N → Bool) := by
          simpa only [insert_empty_eq] using
            hbd₁ N h hs ∅ (notMem_empty i) hki (notMem_empty k) τ' hr
        have hDelta : ∫ w, (skDelta i (fun τ' ↦
            skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' k) τ) ^ 2 ∂skStdMeasure N ≤
            C₂ / (N : ℝ) := by
          simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr.1]
          simpa only [insert_empty_eq] using hbd₂ N h (skRowMulScale_mem_Icc i hs hr) ∅ ∅
            hki.symm (notMem_empty i) (notMem_empty i) τ
        exact hTapLogResidual_row_term_le hN1 h hs hk τ hr hC₁.le hC₂.le hRem hDelta
      have hφ_nn : 0 ≤ φ r := integral_nonneg fun w ↦ sq_nonneg _
      have hterm_nn : 0 ≤ (t / N) * (φ r + C / (N : ℝ)) := by positivity
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
      have hrow : (∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
          ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
            (skRowScaledMatrix i s r w i k) ∂skStdMeasure N) ≤ t * φ r + t * C / N := by
        calc _ ≤ ∑ _ ∈ Finset.univ.erase i, (t / N) * (φ r + C / (N : ℝ)) := hsum
          _ = ((Finset.univ.erase i).card : ℝ) * ((t / N) * (φ r + C / (N : ℝ))) := by simp
          _ ≤ (N : ℝ) * ((t / N) * (φ r + C / (N : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard hterm_nn
          _ = t * φ r + t * C / N := by field_simp [hNreal.ne']
      calc φ' r ≤ r * (t * φ r + t * C / N) := mul_le_mul_of_nonneg_left hrow hr.1
        _ = 2 * r * (α * φ r + β) := by dsimp [α, β]; ring
    have hexp_le : Real.exp α - 1 ≤ 1 := by
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hα_le : α ≤ Real.log 2 := by dsimp [α]; linarith
      have hexp := Real.exp_le_exp.mpr hα_le
      rw [Real.exp_log zero_lt_two] at hexp
      linarith
    have hba : β / α = C / (N : ℝ) := by dsimp [α, β]; field_simp [ht_pos.ne', hNreal.ne']
    have hφ1 : φ 1 ≤ C / (N : ℝ) := by
      calc φ 1 ≤ Real.exp α * φ 0 + (Real.exp α - 1) * (β / α) :=
            gronwall_sq_Icc_zero_one hα (fun r _ ↦ hφ_deriv r) hφ_bd
        _ = (Real.exp α - 1) * (C / (N : ℝ)) := by rw [hφ0, mul_zero, zero_add, hba]
        _ ≤ 1 * (C / (N : ℝ)) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = C / (N : ℝ) := one_mul _
    simpa only [φ, Φ, skRowScaledMatrix_one, hTapLogResidual_def,
      skSymmetrize_skScaledMatrix] using hφ1

/-- Log-ratio hierarchical TAP $L^2$ bound at uniform coupling variance $t \in [0, \log 2)$:
$\mathbb{E}\bigl[(\mathrm{artanh}(m_i) -
(h + \sum_{j \ne i} g_{ij} m_j^{(i)}))^2\bigr] \le C / N$. -/
theorem artanh_skMag_sub_cavity_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (Real.artanh (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i) -
        (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ j)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := artanh_skMag_sub_cavity_sq_integral_le_of_profile ht0 ht1
  exact ⟨C, hC, fun N h τ i ↦ hbd N h (fun _ ↦ ⟨ht0, le_rfl⟩) τ i⟩

/-- Hierarchical magnetization TAP $L^2$ bound (`lm:hTAP1`, `eq:hTAP1`) for general variance
profiles $s_e \in [0, t]$ with $0 \le t < \log 2$:
$\mathbb{E}\bigl[(m_i - \tanh(h + \sum_{j \ne i} g_{ij} m_j^{(i)}))^2\bigr] \le C / N$. -/
theorem skMag_sub_tanh_cavity_sq_integral_le_of_profile
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (τ : Fin N → Bool) (i : Fin N),
        ∫ w, (skMag (skScaledMatrix s w) h ∅ ∅ τ i -
          Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
            skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := artanh_skMag_sub_cavity_sq_integral_le_of_profile ht0 ht1
  refine ⟨C, hC, fun N h s hs τ i ↦ ?_⟩
  have hcont : Continuous (fun w ↦ (skMag (skScaledMatrix s w) h ∅ ∅ τ i -
      Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
        skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2) := by
    have hgs := continuous_skScaledMatrix s
    refine (((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.comp hgs).sub
      (Real.continuous_tanh.comp (continuous_const.add (continuous_finsetSum _ fun j _ ↦
        (((continuous_apply j).comp ((continuous_apply i).comp hgs)).mul
          ((contDiff_skMag (n := 0) h ∅ {i} τ j).continuous.comp hgs)))))).pow 2
  have hlhs_int : Integrable (fun w ↦ (skMag (skScaledMatrix s w) h ∅ ∅ τ i -
      Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
        skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2)
      (skStdMeasure N) :=
    integrable_of_cont_bounded_hmt hcont (M := 4) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := abs_le.mp (abs_skMag_le_one (skScaledMatrix s w) h ∅ ∅ τ i)
      have h2 : |Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)| ≤ 1 :=
        (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
      have h2' := abs_le.mp h2
      nlinarith
  have hrhs_int : Integrable (fun w ↦ (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i) -
      (h + ∑ j ∈ Finset.univ.erase i,
        skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2)
      (skStdMeasure N) := by
    have heq : (fun w ↦ (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i) -
        (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2) =
        fun w ↦ (hTapLogResidual h τ i (skScaledMatrix s w)) ^ 2 := funext fun w ↦ by
      simp only [hTapLogResidual_def, skSymmetrize_skScaledMatrix]
    rw [heq]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (polyDerivBounded_hTapLogResidual h τ i).sq
  have hpt (w : SKBond N → ℝ) :
      (skMag (skScaledMatrix s w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2 ≤
      (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i) -
        (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)) ^ 2 := by
    have hm_oo : skMag (skScaledMatrix s w) h ∅ ∅ τ i ∈ Set.Ioo (-1 : ℝ) 1 :=
      abs_lt.mp (abs_skMag_lt_one (skScaledMatrix s w) h (notMem_empty i) (notMem_empty i) τ)
    have hlip := abs_tanh_sub_tanh_le
      (Real.artanh (skMag (skScaledMatrix s w) h ∅ ∅ τ i))
      (h + ∑ j ∈ Finset.univ.erase i,
        skScaledMatrix s w i j * skMag (skScaledMatrix s w) h ∅ {i} τ j)
    rw [Real.tanh_artanh hm_oo] at hlip
    rw [← sq_abs (skMag (skScaledMatrix s w) h ∅ ∅ τ i - _), ← sq_abs (Real.artanh _ - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  exact (integral_mono hlhs_int hrhs_int hpt).trans (hbd N h hs τ i)

/-- Hierarchical magnetization TAP $L^2$ bound (`lm:hTAP1`, `eq:hTAP1`) for uniform coupling
variance $0 \le t < \log 2$:
$\mathbb{E}\bigl[(m_i - \tanh(h + \sum_{j \ne i} g_{ij} m_j^{(i)}))^2\bigr] \le C / N$. -/
theorem skMag_sub_tanh_cavity_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ j)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skMag_sub_tanh_cavity_sq_integral_le_of_profile ht0 ht1
  exact ⟨C, hC, fun N h τ i ↦ hbd N h (fun _ ↦ ⟨ht0, le_rfl⟩) τ i⟩

/-- Arbitrary-probability-space hierarchical magnetization TAP $L^2$ bound (`lm:hTAP1`,
`eq:hTAP1`), transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
      {g : Ω → Fin N → Fin N → ℝ},
      (∀ ω a b, g ω b a = g ω a b) →
      (∀ ω a, g ω a a = 0) →
      iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
      (∀ e : SKBond N,
        HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
      ∀ (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
        ∫ ω, (skMag (g ω) h ∅ ∅ τ i -
          Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
            g ω i j * skMag (g ω) h ∅ {i} τ j)) ^ 2 ∂P ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skMag_sub_tanh_cavity_sq_integral_le ht0 ht1
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦
      (skMag M h ∅ ∅ τ i - Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
        M i j * skMag M h ∅ {i} τ j)) ^ 2) := by
    refine ((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.sub
      (Real.continuous_tanh.comp (continuous_const.add (continuous_finsetSum _ fun j _ ↦
        (((by fun_prop : Continuous fun M : Fin N → Fin N → ℝ ↦ M i j)).mul
          ((contDiff_skMag (n := 0) h ∅ {i} τ j).continuous)))))).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbd N h τ i

end HierarchicalMagTAP

end Papers.arxiv_2102_10178
