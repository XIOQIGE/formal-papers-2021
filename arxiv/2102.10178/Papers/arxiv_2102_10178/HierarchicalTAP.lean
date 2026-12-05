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

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2102_10178.HierarchicalMagTAP
import Papers.arxiv_2102_10178.HierarchicalTwoPtTAP

/-!
# Hierarchical TAP Equations for the SK Model ($t < \log 2$)

High-temperature $L^2$ hierarchical Thouless–Anderson–Palmer (TAP) equations (`thm:main`,
`eq:hTAP1`, `eq:hTAP2`) for the finite-volume Sherrington–Kirkpatrick (SK) magnetizations and
two-point correlation functions at $0 \le t < \log 2$, together with the Gaussian linear-cavity
row-sum $L^2$ and $L^4$ moment bounds and arbitrary-probability-space transfer via `HasLaw`.

## Main declarations

- **Gaussian linear-cavity row-sum bounds**:
  `Papers.arxiv_2102_10178.cavity_twoPt_row_sum_sq_integral_le`,
  `Papers.arxiv_2102_10178.cavity_twoPt_row_sum_pow_four_integral_le`.
- **Hierarchical two-point $\tanh$ TAP $L^2$ bounds (`eq:hTAP2`)**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le_of_hasLaw`.
- **Combined hierarchical TAP theorem (`thm:main`)**:
  `Papers.arxiv_2102_10178.sk_hierarchical_tap_equations`,
  `Papers.arxiv_2102_10178.sk_hierarchical_tap_equations_of_hasLaw`.

## Source correspondence

In `main.tex`:
- Section 1 (`thm:main`, `eq:hTAP1`, `eq:hTAP2`, lines 177–182):
  `sk_hierarchical_tap_equations`, `sk_hierarchical_tap_equations_of_hasLaw`.
- Section 4 (`Proof of Theorem \ref{thm:main}`, lines 563–572):
  `cavity_twoPt_row_sum_pow_four_integral_le`,
  `exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le`,
  `exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le_of_hasLaw`.

## Formalization Notes

In `main.tex`, `thm:main` (`eq:hTAP2`, lines 180–182) explicitly
includes the off-diagonal condition `i ≠ j` (whereas Lemma `lm:hTAP2` omits it; see
`Papers/arxiv_2102_10178/Errata.lean`). None for `HierarchicalTAP.lean` itself.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section Helpers

private lemma two_le_of_ne_ht {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma integrable_of_cont_bounded_ht {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma skTwoPt_cavity_indep_row {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    ∀ g₁ g₂ : Fin N → Fin N → ℝ,
      (∀ a b, a ≠ i → b ≠ i → g₁ a b = g₂ a b) →
      ∀ l, skTwoPt g₁ h ∅ {i} τ l j = skTwoPt g₂ h ∅ {i} τ l j := by
  intro g₁ g₂ h_eq l
  have hzr : skZeroRow g₁ i = skZeroRow g₂ i := by
    ext a b
    simp only [skZeroRow_def]
    split_ifs with h0
    · rfl
    · push Not at h0
      exact h_eq a b h0.1 h0.2
  rw [← skTwoPt_zeroRow_of_mem_right g₁ h (Finset.notMem_empty i) (Finset.mem_singleton_self i),
    hzr, skTwoPt_zeroRow_of_mem_right g₂ h (Finset.notMem_empty i) (Finset.mem_singleton_self i)]

private lemma skTwoPt_cavity_continuous {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    Continuous (fun (g : Fin N → Fin N → ℝ) (l : Fin N) ↦ skTwoPt g h ∅ {i} τ l j) :=
  continuous_pi fun l ↦ (contDiff_skTwoPt (n := 0) h ∅ {i} τ l j).continuous

private lemma integral_mul_le_sqrt_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIf : ∫ x, f x ^ 2 ∂μ ≤ A) (hIg : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, f x * g x ∂μ ≤ √(A * B) := by
  let sA : ℝ := √A
  let sB : ℝ := √B
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA
  have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  let c : ℝ := sB / sA
  have hc_pos : 0 < c := div_pos hsB hsA
  have hpt (x : α) : f x * g x ≤ (1 / 2 : ℝ) * (c * f x ^ 2 + c⁻¹ * g x ^ 2) := by
    have hsq : 0 ≤ (sB * f x - sA * g x) ^ 2 := sq_nonneg _
    have hdiff : 0 ≤ (c * f x ^ 2 + c⁻¹ * g x ^ 2 - 2 * (f x * g x)) := by
      have hid : c * f x ^ 2 + c⁻¹ * g x ^ 2 - 2 * (f x * g x) =
          (sB * f x - sA * g x) ^ 2 / (sA * sB) := by
        dsimp [c]
        field_simp [hsA.ne', hsB.ne']
        ring
      rw [hid]
      exact div_nonneg hsq (mul_pos hsA hsB).le
    linarith
  have him := integral_mono hfg
    (((hf2.const_mul c).fun_add (hg2.const_mul c⁻¹)).const_mul (1 / 2)) hpt
  rw [integral_const_mul, integral_add (hf2.const_mul c) (hg2.const_mul c⁻¹),
    integral_const_mul, integral_const_mul] at him
  have hcA : c * A = √(A * B) := by
    rw [Real.sqrt_mul hA.le]
    calc c * A = (√B / √A) * (√A * √A) := by rw [Real.mul_self_sqrt hA.le]
      _ = √A * √B := by field_simp [hsA.ne']
  have hciB : c⁻¹ * B = √(A * B) := by
    rw [Real.sqrt_mul hA.le]
    calc c⁻¹ * B = (√A / √B) * (√B * √B) := by
          rw [show c⁻¹ = √A / √B from inv_div sB sA, Real.mul_self_sqrt hB.le]
      _ = √A * √B := by field_simp [hsB.ne']
  have hbd_sum : (1 / 2 : ℝ) * (c * ∫ x, f x ^ 2 ∂μ + c⁻¹ * ∫ x, g x ^ 2 ∂μ) ≤
      (1 / 2 : ℝ) * (c * A + c⁻¹ * B) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hIf hc_pos.le)
        (mul_le_mul_of_nonneg_left hIg (inv_nonneg.mpr hc_pos.le)))
      (by positivity)
  calc ∫ x, f x * g x ∂μ
      ≤ (1 / 2 : ℝ) * (c * ∫ x, f x ^ 2 ∂μ + c⁻¹ * ∫ x, g x ^ 2 ∂μ) := him
    _ ≤ (1 / 2 : ℝ) * (c * A + c⁻¹ * B) := hbd_sum
    _ = √(A * B) := by rw [hcA, hciB]; ring

end Helpers

section CavityRowSumMoments

/-- Gaussian linear-cavity row-sum $L^2$ moment bound for $0 \le t < \log 2$:
$$\mathbb{E}\Bigl[\Bigl(\sum_{l \ne i} g_{il} m_{lj}^{(i)}\Bigr)^2\Bigr] \le \frac{C}{N}.$$ -/
theorem cavity_twoPt_row_sum_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i j : Fin N),
      ∫ w, (∑ l ∈ Finset.univ.erase i,
        skScaledMatrix (fun _ ↦ t) w i l *
          skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N ≤
        C / (N : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_le ht0 ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := Real.log 2 * (1 + C₂)
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Fin.elim0 i
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  let F : (Fin N → Fin N → ℝ) → Fin N → ℝ := fun g l ↦ skTwoPt g h ∅ {i} τ l j
  have heq := integral_row_sum_sq_eq ht0 i (skTwoPt_cavity_indep_row h τ i j)
    (skTwoPt_cavity_continuous h τ i j) (fun g l ↦ abs_skTwoPt_le g h ∅ {i} τ l j)
  change ∫ w, (∑ l ∈ Finset.univ.erase i,
      skScaledMatrix (fun _ ↦ t) w i l * F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2
      ∂skStdMeasure N ≤ C / (N : ℝ)
  rw [heq]
  have hterm (l : Fin N) (_ : l ∈ Finset.univ.erase i) :
      ∫ w, (F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2 ∂skStdMeasure N ≤
        (if l = j then (1 : ℝ) else 0) + (if l ≠ j then C₂ / (N : ℝ) else 0) := by
    by_cases hlj : l = j
    · subst hlj
      simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]
      have hint : Integrable (fun w ↦ (F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2)
          (skStdMeasure N) :=
        integrable_of_cont_bounded_ht
          (((contDiff_skTwoPt (n := 0) h ∅ {i} τ l l).continuous.comp
            (continuous_skScaledMatrix (fun _ ↦ t))).pow 2)
          (M := 1) fun w ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [abs_le.mp (abs_skTwoPt_self_le_one
              (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l)]
      have hpt (w : SKBond N → ℝ) : (F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp (abs_skTwoPt_self_le_one
          (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l)]
      exact (integral_mono hint (integrable_const (1 : ℝ)) hpt).trans_eq
        (by simp [measureReal_def])
    · simp only [hlj, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
      exact hbd₂ N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {i} hlj τ
  have hsum_le : (∑ l ∈ Finset.univ.erase i,
        ∫ w, (F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2 ∂skStdMeasure N) ≤ 1 + C₂ := by
    have hs := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
    have hdiag : (∑ l ∈ Finset.univ.erase i, if l = j then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> linarith
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
    have hoff : (∑ l ∈ Finset.univ.erase i, if l ≠ j then C₂ / (N : ℝ) else 0) ≤ C₂ := by
      have hc : 0 ≤ C₂ / (N : ℝ) := by positivity
      calc (∑ l ∈ Finset.univ.erase i, if l ≠ j then C₂ / (N : ℝ) else 0)
          ≤ ∑ _ ∈ Finset.univ.erase i, (C₂ / (N : ℝ)) :=
            Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hc]
        _ = ((Finset.univ.erase i).card : ℝ) * (C₂ / (N : ℝ)) := by simp
        _ ≤ (N : ℝ) * (C₂ / (N : ℝ)) := mul_le_mul_of_nonneg_right hcard hc
        _ = C₂ := by field_simp [hNreal.ne']
    exact hs.trans (add_le_add hdiag hoff)
  have htN_nn : 0 ≤ t / N := div_nonneg ht0 hNreal.le
  calc (t / N) * ∑ l ∈ Finset.univ.erase i,
        ∫ w, (F (skScaledMatrix (fun _ ↦ t) w) l) ^ 2 ∂skStdMeasure N
      ≤ (t / N) * (1 + C₂) := mul_le_mul_of_nonneg_left hsum_le htN_nn
    _ ≤ (Real.log 2 / N) * (1 + C₂) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht1.le hNreal.le) (by positivity)
    _ = C / (N : ℝ) := by dsimp [C]; ring

/-- Gaussian linear-cavity row-sum $L^4$ moment bound for $0 \le t < \log 2$:
there exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$,
there is $C > 0$ with
$$\mathbb{E}\Bigl[\Bigl(\sum_{l \ne i} g_{il} m_{lj}^{(i)}\Bigr)^4\Bigr]
\le \frac{C}{N^{1 + \varepsilon/2}}$$
for all $i \ne j$. -/
theorem cavity_twoPt_row_sum_pow_four_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (∑ l ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i l *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) ^ 4 ∂skStdMeasure N ≤
          C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd₄⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  refine ⟨min ε₁ 2, lt_min hε₁ zero_lt_two, fun ε hε ↦ ?_⟩
  have hε₁' : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C₄, hC₄, h₄⟩ := hbd₄ ε hε₁'
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 6 * (Real.log 2) ^ 2 * (1 + C₄)
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  have hN2 : 2 ≤ N := two_le_of_ne_ht hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  let s : SKBond N → ℝ := fun _ ↦ t
  let F : (Fin N → Fin N → ℝ) → Fin N → ℝ := fun g l ↦ skTwoPt g h ∅ {i} τ l j
  have hrow4 := integral_row_sum_pow_four_le ht0 i (skTwoPt_cavity_indep_row h τ i j)
    (skTwoPt_cavity_continuous h τ i j) (fun g l ↦ abs_skTwoPt_le g h ∅ {i} τ l j)
  let off : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hS_cont (l : Fin N) :
      Continuous (fun w ↦ F (skScaledMatrix s w) l) :=
    (contDiff_skTwoPt (n := 0) h ∅ {i} τ l j).continuous.comp (continuous_skScaledMatrix s)
  have hLHS_int :
      Integrable (fun w ↦ (∑ l ∈ Finset.univ.erase i,
        (F (skScaledMatrix s w) l) ^ 2) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bounded_ht
      ((continuous_finsetSum _ fun l _ ↦ (hS_cont l).pow 2).pow 2)
      (M := ((N : ℝ) * 4) ^ 2) fun w ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hterm (l : Fin N) : (F (skScaledMatrix s w) l) ^ 2 ≤ 4 := by
          nlinarith [abs_le.mp (abs_skTwoPt_le (skScaledMatrix s w) h ∅ {i} τ l j)]
        have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
        have hsum : ∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2 ≤ (N : ℝ) * 4 := by
          calc ∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2
              ≤ ∑ _ ∈ Finset.univ.erase i, (4 : ℝ) :=
                Finset.sum_le_sum fun l _ ↦ hterm l
            _ = ((Finset.univ.erase i).card : ℝ) * 4 := by simp
            _ ≤ (N : ℝ) * 4 := mul_le_mul_of_nonneg_right hcard (by norm_num)
        have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2 :=
          Finset.sum_nonneg fun l _ ↦ sq_nonneg _
        exact pow_le_pow_left₀ hsum_nn hsum 2
  have hpow4_int (l : Fin N) :
      Integrable (fun w ↦ (F (skScaledMatrix s w) l) ^ 4) (skStdMeasure N) :=
    integrable_of_cont_bounded_ht ((hS_cont l).pow 4) (M := 16) fun w ↦ by
      rw [abs_pow]
      have h2 : |F (skScaledMatrix s w) l| ≤ 2 :=
        abs_skTwoPt_le (skScaledMatrix s w) h ∅ {i} τ l j
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 4).trans (by norm_num)
  have hRHS_int :
      Integrable (fun w ↦ (2 : ℝ) + 2 * (N : ℝ) *
        ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4) (skStdMeasure N) :=
    (integrable_const (2 : ℝ)).fun_add
      ((integrable_finsetSum off fun l _ ↦ hpow4_int l).const_mul (2 * (N : ℝ)))
  have hpt (w : SKBond N → ℝ) :
      (∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2) ^ 2 ≤
        2 + 2 * (N : ℝ) * ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4 := by
    have hsplit : ∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2 =
        (F (skScaledMatrix s w) j) ^ 2 +
          ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 2 :=
      (Finset.add_sum_erase (Finset.univ.erase i)
        (fun l ↦ (F (skScaledMatrix s w) l) ^ 2) hj_mem).symm
    let a := (F (skScaledMatrix s w) j) ^ 2
    let b := ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 2
    have ha_le : a ^ 2 ≤ 1 := by
      have hm := abs_le.mp (abs_skTwoPt_self_le_one (skScaledMatrix s w) h ∅ {i} τ j)
      have h1 : (F (skScaledMatrix s w) j) ^ 2 ≤ 1 := by nlinarith
      dsimp [a]
      nlinarith [sq_nonneg (F (skScaledMatrix s w) j)]
    have hcs : b ^ 2 ≤ (off.card : ℝ) * ∑ l ∈ off, ((F (skScaledMatrix s w) l) ^ 2) ^ 2 :=
      _root_.sq_sum_le_card_mul_sum_sq
    have hoff_card : (off.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ off).trans_eq (Fintype.card_fin N)
    have hb_le : b ^ 2 ≤ (N : ℝ) * ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4 := by
      have hsum4 : ∑ l ∈ off, ((F (skScaledMatrix s w) l) ^ 2) ^ 2 =
          ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4 :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum4] at hcs
      have hsum_nn : 0 ≤ ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4 :=
        Finset.sum_nonneg fun l _ ↦ by positivity
      exact hcs.trans (mul_le_mul_of_nonneg_right hoff_card hsum_nn)
    rw [hsplit]
    change (a + b) ^ 2 ≤ 2 + 2 * (N : ℝ) * ∑ l ∈ off, (F (skScaledMatrix s w) l) ^ 4
    nlinarith [sq_nonneg (a - b)]
  have him := integral_mono hLHS_int hRHS_int hpt
  rw [integral_add (integrable_const (2 : ℝ))
      ((integrable_finsetSum off fun l _ ↦ hpow4_int l).const_mul (2 * (N : ℝ))),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_finsetSum off fun l _ ↦ hpow4_int l] at him
  have hsum_off : ∑ l ∈ off, ∫ w, (F (skScaledMatrix s w) l) ^ 4 ∂skStdMeasure N ≤
      (N : ℝ) * (C₄ / (N : ℝ) ^ (1 + ε / 2)) := by
    have hterm (l : Fin N) (hl : l ∈ off) :
        ∫ w, (F (skScaledMatrix s w) l) ^ 4 ∂skStdMeasure N ≤ C₄ / (N : ℝ) ^ (1 + ε / 2) :=
      h₄ N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {i} (Finset.ne_of_mem_erase hl) τ
    have hoff_card : (off.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ off).trans_eq (Fintype.card_fin N)
    calc ∑ l ∈ off, ∫ w, (F (skScaledMatrix s w) l) ^ 4 ∂skStdMeasure N
        ≤ ∑ _ ∈ off, (C₄ / (N : ℝ) ^ (1 + ε / 2)) := Finset.sum_le_sum hterm
      _ = (off.card : ℝ) * (C₄ / (N : ℝ) ^ (1 + ε / 2)) := by simp
      _ ≤ (N : ℝ) * (C₄ / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
  have hint_sq :
      ∫ w, (∑ l ∈ Finset.univ.erase i, (F (skScaledMatrix s w) l) ^ 2) ^ 2 ∂skStdMeasure N ≤
        2 + 2 * (N : ℝ) ^ 2 * (C₄ / (N : ℝ) ^ (1 + ε / 2)) := by
    have hm := mul_le_mul_of_nonneg_left hsum_off (by positivity : 0 ≤ 2 * (N : ℝ))
    linarith [him, hm]
  have hpow_le : (N : ℝ) ^ (1 + ε / 2) ≤ (N : ℝ) ^ 2 := by
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 + ε / 2 ≤ 2)
  have ht2_le : t ^ 2 ≤ (Real.log 2) ^ 2 :=
    pow_le_pow_left₀ ht0 ht1.le 2
  have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
  calc ∫ w, (∑ l ∈ Finset.univ.erase i,
          skScaledMatrix s w i l * F (skScaledMatrix s w) l) ^ 4 ∂skStdMeasure N
      ≤ 3 * (t / N) ^ 2 * ∫ w, (∑ l ∈ Finset.univ.erase i,
          (F (skScaledMatrix s w) l) ^ 2) ^ 2 ∂skStdMeasure N := hrow4
    _ ≤ 3 * (t / N) ^ 2 * (2 + 2 * (N : ℝ) ^ 2 * (C₄ / (N : ℝ) ^ (1 + ε / 2))) :=
        mul_le_mul_of_nonneg_left hint_sq (by positivity)
    _ = 6 * t ^ 2 / (N : ℝ) ^ 2 + 6 * t ^ 2 * C₄ / (N : ℝ) ^ (1 + ε / 2) := by
        field_simp [hN2_ne]; ring
    _ ≤ 6 * t ^ 2 / (N : ℝ) ^ (1 + ε / 2) + 6 * t ^ 2 * C₄ / (N : ℝ) ^ (1 + ε / 2) :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le) le_rfl
    _ = 6 * t ^ 2 * (1 + C₄) / (N : ℝ) ^ (1 + ε / 2) := by ring
    _ ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
        dsimp [C]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2_le (by norm_num))
            (by positivity))
          (by positivity)

end CavityRowSumMoments

section HierarchicalTAP

/-- **Hierarchical two-point $\tanh$ TAP equation (`thm:main`, `eq:hTAP2`)**:
for $0 \le t < \log 2$, there exists $\varepsilon_0 > 0$ such that for every
$\varepsilon \in (0, \varepsilon_0)$ there is $C > 0$ (independent of $N, h, \tau, i, j$) with
$$\mathbb{E}\Bigl[\Bigl(m_{ij} -
\Bigl(1 - \tanh^2\Bigl(h + \sum_{k \ne i} g_{ik} m_k^{(i)}\Bigr)\Bigr)
\sum_{l \ne i} g_{il} m_{lj}^{(i)}\Bigr)^2\Bigr]
\le \frac{C}{N^{1 + \varepsilon}}$$
for all $i \ne j$. -/
theorem exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
          (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i,
            skScaledMatrix (fun _ ↦ t) w i k *
              skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ k) ^ 2) *
            ∑ l ∈ Finset.univ.erase i,
              skScaledMatrix (fun _ ↦ t) w i l *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₁, hε₁, hbd₁⟩ := exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := skMag_sub_tanh_cavity_sq_integral_le ht0 ht1
  obtain ⟨ε₃, hε₃, hbd₃⟩ := cavity_twoPt_row_sum_pow_four_integral_le ht0 ht1
  let ε₀ : ℝ := min ε₁ ε₃ / 4
  refine ⟨ε₀, by dsimp [ε₀]; positivity, fun ε hε ↦ ?_⟩
  have h4ε₁ : 4 * ε ∈ Set.Ioo (0 : ℝ) ε₁ := by
    have hlt : 4 * ε < min ε₁ ε₃ := by dsimp [ε₀] at hε; linarith [hε.2]
    exact ⟨by linarith [hε.1], hlt.trans_le (min_le_left _ _)⟩
  have h4ε₃ : 4 * ε ∈ Set.Ioo (0 : ℝ) ε₃ := by
    have hlt : 4 * ε < min ε₁ ε₃ := by dsimp [ε₀] at hε; linarith [hε.2]
    exact ⟨by linarith [hε.1], hlt.trans_le (min_le_right _ _)⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hbd₁ (4 * ε) h4ε₁
  obtain ⟨C₃, hC₃, h₃⟩ := hbd₃ (4 * ε) h4ε₃
  let C : ℝ := 2 * C₁ + 16 * √(C₂ * C₃)
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  have hN2 : 2 ≤ N := two_le_of_ne_ht hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  let s : SKBond N → ℝ := fun _ ↦ t
  let g : (SKBond N → ℝ) → Fin N → Fin N → ℝ := fun w ↦ skScaledMatrix s w
  let F_i : (Fin N → Fin N → ℝ) → ℝ := fun M ↦
    h + ∑ k ∈ Finset.univ.erase i, M i k * skMag M h ∅ {i} τ k
  let S_ij : (Fin N → Fin N → ℝ) → ℝ := fun M ↦
    ∑ l ∈ Finset.univ.erase i, M i l * skTwoPt M h ∅ {i} τ l j
  have hF_pdb : PolyDerivBounded F_i :=
    (polyDerivBounded_const h).add (polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
      (polyDerivBounded_entry i k).mul (polyDerivBounded_skMag h ∅ {i} τ k))
  have hS_pdb : PolyDerivBounded S_ij :=
    polyDerivBounded_sum (Finset.univ.erase i) fun l _ ↦
      (polyDerivBounded_entry i l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)
  have hTanh_pdb : PolyDerivBounded (fun M ↦ Real.tanh (F_i M)) :=
    polyDerivBounded_tanh.scalar_comp hF_pdb
  have hLHS_int : Integrable (fun w ↦
      (skTwoPt (g w) h ∅ ∅ τ i j - (1 - Real.tanh (F_i (g w)) ^ 2) * S_ij (g w)) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sub
        (((polyDerivBounded_const 1).sub hTanh_pdb.sq).mul hS_pdb)).sq)
  have hLin_int : Integrable (fun w ↦
      (skTwoPt (g w) h ∅ ∅ τ i j - (1 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sub
        (((polyDerivBounded_const 1).sub ((polyDerivBounded_skMag h ∅ ∅ τ i).sq)).mul
          hS_pdb)).sq)
  have hMag_int : Integrable (fun w ↦
      (skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skMag h ∅ ∅ τ i).sub hTanh_pdb).sq)
  have hS2_int : Integrable (fun w ↦ (S_ij (g w)) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hS_pdb.sq
  have hS4_int : Integrable (fun w ↦ (S_ij (g w)) ^ 4) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s (hS_pdb.pow 4)
  have hCross_int : Integrable (fun w ↦
      |skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| * (S_ij (g w)) ^ 2) (skStdMeasure N) := by
    have hcont : Continuous (fun w ↦
        |skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| * (S_ij (g w)) ^ 2) :=
      ((((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.comp
        (continuous_skScaledMatrix s)).sub
        (hTanh_pdb.continuous.comp (continuous_skScaledMatrix s))).abs).mul
        ((hS_pdb.continuous.comp (continuous_skScaledMatrix s)).pow 2)
    refine (hS2_int.const_mul 2).mono' hcont.measurable.aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have hm1 : |skMag (g w) h ∅ ∅ τ i| ≤ 1 := abs_skMag_le_one (g w) h ∅ ∅ τ i
    have ht1' : |Real.tanh (F_i (g w))| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have hdiff : |skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hS2_nn : 0 ≤ (S_ij (g w)) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg hS2_nn]
    exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
  have hpt (w : SKBond N → ℝ) :
      (skTwoPt (g w) h ∅ ∅ τ i j - (1 - Real.tanh (F_i (g w)) ^ 2) * S_ij (g w)) ^ 2 ≤
        2 * (skTwoPt (g w) h ∅ ∅ τ i j - (1 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)) ^ 2 +
          16 * (|skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| * (S_ij (g w)) ^ 2) := by
    let a := skTwoPt (g w) h ∅ ∅ τ i j - (1 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)
    let m := skMag (g w) h ∅ ∅ τ i
    let th := Real.tanh (F_i (g w))
    let b := (Real.tanh (F_i (g w)) ^ 2 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)
    have hsplit : skTwoPt (g w) h ∅ ∅ τ i j - (1 - th ^ 2) * S_ij (g w) = a + b := by
      dsimp [a, b, th]; ring
    have hm1 : |m| ≤ 1 := abs_skMag_le_one (g w) h ∅ ∅ τ i
    have hth1 : |th| ≤ 1 := (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have hadd : (m + th) ^ 2 ≤ 4 := by
      have h0 : |m + th| ≤ 2 := (abs_add_le m th).trans (by linarith)
      have h1 := abs_le.mp h0
      nlinarith
    have hdiff : |m - th| ≤ 2 := (abs_sub m th).trans (by linarith)
    have hsq_b : b ^ 2 ≤ 8 * (|m - th| * (S_ij (g w)) ^ 2) := by
      have hb_eq : b ^ 2 = (m + th) ^ 2 * (m - th) ^ 2 * (S_ij (g w)) ^ 2 := by
        dsimp [b, m, th]; ring
      have h1 : (m - th) ^ 2 ≤ 2 * |m - th| := by
        rw [← sq_abs (m - th)]
        nlinarith [abs_nonneg (m - th)]
      have h2 : (m + th) ^ 2 * (m - th) ^ 2 ≤ 8 * |m - th| := by
        calc (m + th) ^ 2 * (m - th) ^ 2
            ≤ 4 * (2 * |m - th|) := mul_le_mul hadd h1 (sq_nonneg _) (by positivity)
          _ = 8 * |m - th| := by ring
      rw [hb_eq]
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)
    rw [hsplit]
    have h2ab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    linarith
  have him := integral_mono hLHS_int ((hLin_int.const_mul 2).fun_add (hCross_int.const_mul 16)) hpt
  rw [integral_add (hLin_int.const_mul 2) (hCross_int.const_mul 16),
    integral_const_mul, integral_const_mul] at him
  have hpiece1 : ∫ w, (skTwoPt (g w) h ∅ ∅ τ i j -
      (1 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)) ^ 2 ∂skStdMeasure N ≤
      C₁ / (N : ℝ) ^ (1 + ε) := by
    have hraw := h₁ N h τ hij
    have hexp : 1 + 4 * ε / 2 = 1 + 2 * ε := by ring
    rw [hexp] at hraw
    have hpow : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (1 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.1])
    exact hraw.trans (div_le_div_of_nonneg_left hC₁.le (by positivity) hpow)
  have hpiece2 : ∫ w, |skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| * (S_ij (g w)) ^ 2
      ∂skStdMeasure N ≤ √(C₂ * C₃) / (N : ℝ) ^ (1 + ε) := by
    have hf2 : ∫ w, (|skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))|) ^ 2 ∂skStdMeasure N ≤
        C₂ / (N : ℝ) := by
      simp_rw [sq_abs]
      exact hbd₂ N h τ i
    have hg2 : ∫ w, ((S_ij (g w)) ^ 2) ^ 2 ∂skStdMeasure N ≤ C₃ / (N : ℝ) ^ (1 + 2 * ε) := by
      have hraw := h₃ N h τ hij
      have hexp : 1 + 4 * ε / 2 = 1 + 2 * ε := by ring
      rw [hexp] at hraw
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hraw
    have hf2_int : Integrable
        (fun w ↦ (|skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))|) ^ 2) (skStdMeasure N) := by
      simpa only [sq_abs] using hMag_int
    have hg2_int : Integrable (fun w ↦ ((S_ij (g w)) ^ 2) ^ 2) (skStdMeasure N) := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hS4_int
    have hcs := integral_mul_le_sqrt_of_sq_le hf2_int hg2_int hCross_int
      (by positivity : 0 < C₂ / (N : ℝ))
      (by positivity : 0 < C₃ / (N : ℝ) ^ (1 + 2 * ε)) hf2 hg2
    have hprod_eq : (C₂ / (N : ℝ)) * (C₃ / (N : ℝ) ^ (1 + 2 * ε)) =
        (C₂ * C₃) / ((N : ℝ) ^ (1 + ε)) ^ 2 := by
      have hNexp : (N : ℝ) * (N : ℝ) ^ (1 + 2 * ε) = ((N : ℝ) ^ (1 + ε)) ^ 2 := by
        have h1 : (N : ℝ) * (N : ℝ) ^ (1 + 2 * ε) = (N : ℝ) ^ (2 + 2 * ε) := by
          nth_rw 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          congr 1; ring
        have h2 : ((N : ℝ) ^ (1 + ε)) ^ 2 = (N : ℝ) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_two ((N : ℝ) ^ (1 + ε)), ← Real.rpow_mul hNpos.le]
          congr 1; ring
        exact h1.trans h2.symm
      rw [div_mul_div_comm, hNexp]
    have hsqrt_eq : √((C₂ / (N : ℝ)) * (C₃ / (N : ℝ) ^ (1 + 2 * ε))) =
        √(C₂ * C₃) / (N : ℝ) ^ (1 + ε) := by
      rw [hprod_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    exact hcs.trans_eq hsqrt_eq
  calc ∫ w, (skTwoPt (g w) h ∅ ∅ τ i j - (1 - Real.tanh (F_i (g w)) ^ 2) * S_ij (g w)) ^ 2
        ∂skStdMeasure N
      ≤ 2 * ∫ w, (skTwoPt (g w) h ∅ ∅ τ i j -
            (1 - skMag (g w) h ∅ ∅ τ i ^ 2) * S_ij (g w)) ^ 2 ∂skStdMeasure N +
          16 * ∫ w, |skMag (g w) h ∅ ∅ τ i - Real.tanh (F_i (g w))| * (S_ij (g w)) ^ 2
            ∂skStdMeasure N := him
    _ ≤ 2 * (C₁ / (N : ℝ) ^ (1 + ε)) + 16 * (√(C₂ * C₃) / (N : ℝ) ^ (1 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpiece1 zero_le_two)
          (mul_le_mul_of_nonneg_left hpiece2 (by norm_num))
    _ = C / (N : ℝ) ^ (1 + ε) := by dsimp [C]; ring

/-- Arbitrary-probability-space hierarchical two-point $\tanh$ TAP equation
(`thm:main`, `eq:hTAP2`), transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le_of_hasLaw.{u}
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
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          ∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j -
            (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i,
              g ω i k * skMag (g ω) h ∅ {i} τ k) ^ 2) *
              ∑ l ∈ Finset.univ.erase i,
                g ω i l * skTwoPt (g ω) h ∅ {i} τ l j) ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i j hij ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦
      (skTwoPt M h ∅ ∅ τ i j -
        (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i, M i k * skMag M h ∅ {i} τ k) ^ 2) *
          ∑ l ∈ Finset.univ.erase i, M i l * skTwoPt M h ∅ {i} τ l j) ^ 2) := by
    have h1 := (contDiff_skTwoPt (n := 0) h ∅ ∅ τ i j).continuous
    have h2 : Continuous (fun M : Fin N → Fin N → ℝ ↦
        1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i, M i k * skMag M h ∅ {i} τ k) ^ 2) :=
      continuous_const.sub ((Real.continuous_tanh.comp (continuous_const.add
        (continuous_finsetSum _ fun k _ ↦
          (((continuous_apply k).comp (continuous_apply i) :
            Continuous fun M : Fin N → Fin N → ℝ ↦ M i k).mul
            (contDiff_skMag (n := 0) h ∅ {i} τ k).continuous)))).pow 2)
    have h3 : Continuous (fun M : Fin N → Fin N → ℝ ↦
        ∑ l ∈ Finset.univ.erase i, M i l * skTwoPt M h ∅ {i} τ l j) :=
      continuous_finsetSum _ fun l _ ↦
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun M : Fin N → Fin N → ℝ ↦ M i l).mul
          (contDiff_skTwoPt (n := 0) h ∅ {i} τ l j).continuous)
    exact (h1.sub (h2.mul h3)).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h τ hij

/-- **Hierarchical TAP equations (`thm:main`, `eq:hTAP1` and `eq:hTAP2`)** on the canonical
standard Gaussian SK space `skStdMeasure N`: for $0 \le t < \log 2$, both the magnetization
hierarchical TAP equation (`O(N⁻¹)`) and the two-point hierarchical TAP equation
(`O(N^{-(1+\varepsilon)})` for sufficiently small $\varepsilon > 0$ and $i \ne j$) hold uniformly
in $N$, $h$, $\tau$, and the site indices. -/
theorem sk_hierarchical_tap_equations {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    (∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ j)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ)) ∧
    (∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
          (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i,
            skScaledMatrix (fun _ ↦ t) w i k *
              skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ k) ^ 2) *
            ∑ l ∈ Finset.univ.erase i,
              skScaledMatrix (fun _ ↦ t) w i l *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε)) :=
  ⟨skMag_sub_tanh_cavity_sq_integral_le ht0 ht1,
    exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le ht0 ht1⟩

/-- **Hierarchical TAP equations (`thm:main`, `eq:hTAP1` and `eq:hTAP2`)** on any probability space
carrying independent symmetric zero-diagonal $\mathcal{N}(0, t/N)$ off-diagonal couplings. -/
theorem sk_hierarchical_tap_equations_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    (∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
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
            g ω i j * skMag (g ω) h ∅ {i} τ j)) ^ 2 ∂P ≤ C / (N : ℝ)) ∧
    (∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
        {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          ∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j -
            (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i,
              g ω i k * skMag (g ω) h ∅ {i} τ k) ^ 2) *
              ∑ l ∈ Finset.univ.erase i,
                g ω i l * skTwoPt (g ω) h ∅ {i} τ l j) ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 + ε)) :=
  ⟨skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw ht0 ht1,
    exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le_of_hasLaw ht0 ht1⟩

end HierarchicalTAP

end Papers.arxiv_2102_10178
