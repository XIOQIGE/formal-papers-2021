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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CavityRemovalTwoPt
import Papers.arxiv_2102_10178.ConditionalIdentities
import Papers.arxiv_2102_10178.CorrelationDecayThreePt
import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.PolyBounds
import Papers.arxiv_2102_10178.TAPTwoPtTaylor

/-!
# Two-Point TAP Taylor Remainder Bound (`eq:TAP2pf1`)

Quadratic and zero-order decoupled Taylor remainder bounds ($T_1, T_2$) and the combined
second-order Taylor remainder $L^2$ estimate (`eq:TAP2pf1`) for the classical
Sherrington–Kirkpatrick (SK) two-point correlation TAP equations at $0 \le t < \log 2$ under
standard Lean axioms.

## Main declarations

- **Two-point TAP Taylor remainder $L^2$ bound**:
  `Papers.arxiv_2102_10178.sum_skScaledMatrix_mul_Z_sq_integral_le`.

## Source correspondence

In `main.tex` (`arXiv:2102.10178`):
- Section 5 (`eq:defZk`, `eq:TAP2pf1`, `eq:TAPpf3`, lines 658–728):
  `sum_skScaledMatrix_mul_Z_sq_integral_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section QuadraticAndZeroOrderTerms

private theorem pdbM {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a : Fin N) :
    PolyDerivBounded (fun g ↦ skMag g h A B τ a) := polyDerivBounded_skMag h A B τ a

private theorem pdb2 {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a b : Fin N) :
    PolyDerivBounded (fun g ↦ skTwoPt g h A B τ a b) := polyDerivBounded_skTwoPt h A B τ a b

private theorem pdb3 {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a b c : Fin N) :
    PolyDerivBounded (fun g ↦ skThreePt g h A B τ a b c) :=
  polyDerivBounded_skThreePt h A B τ a b c

private lemma sq_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (x * y) ^ 2 ≤ 1 := by
  have hx2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
  have hy2 : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
  rw [mul_pow, ← sq_abs x, ← sq_abs y]; nlinarith [sq_nonneg |x|, sq_nonneg |y|]

private lemma sq_one_sub_sq_le_one {x : ℝ} (hx : |x| ≤ 1) : (1 - x ^ 2) ^ 2 ≤ 1 := by
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  nlinarith [sq_nonneg x]

private lemma sq_half_sub_le (x y : ℝ) :
    ((1 / 2 : ℝ) * (x - y)) ^ 2 ≤ (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x + y)]

private lemma sq_sum_five_le {a b c d e : ℝ} :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

private lemma sq_sum_eight_le {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ} :
    (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) ^ 2 ≤
      8 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2 + a₈ ^ 2) := by
  have h2 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h4 (x y z w : ℝ) : (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
    nlinarith [h2 (x + y) (z + w), h2 x y, h2 z w]
  nlinarith [h2 (a₁ + a₂ + a₃ + a₄) (a₅ + a₆ + a₇ + a₈), h4 a₁ a₂ a₃ a₄, h4 a₅ a₆ a₇ a₈]

private lemma integral_mono_eight_le {N : ℕ}
    {f f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (SKBond N → ℝ) → ℝ}
    (hf : Integrable f (skStdMeasure N))
    (h₁ : Integrable f₁ (skStdMeasure N)) (h₂ : Integrable f₂ (skStdMeasure N))
    (h₃ : Integrable f₃ (skStdMeasure N)) (h₄ : Integrable f₄ (skStdMeasure N))
    (h₅ : Integrable f₅ (skStdMeasure N)) (h₆ : Integrable f₆ (skStdMeasure N))
    (h₇ : Integrable f₇ (skStdMeasure N)) (h₈ : Integrable f₈ (skStdMeasure N))
    (hpt : ∀ w, f w ≤ 8 * (f₁ w + f₂ w + f₃ w + f₄ w + f₅ w + f₆ w + f₇ w + f₈ w))
    {b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : ℝ}
    (hb₁ : ∫ w, f₁ w ∂skStdMeasure N ≤ b₁) (hb₂ : ∫ w, f₂ w ∂skStdMeasure N ≤ b₂)
    (hb₃ : ∫ w, f₃ w ∂skStdMeasure N ≤ b₃) (hb₄ : ∫ w, f₄ w ∂skStdMeasure N ≤ b₄)
    (hb₅ : ∫ w, f₅ w ∂skStdMeasure N ≤ b₅) (hb₆ : ∫ w, f₆ w ∂skStdMeasure N ≤ b₆)
    (hb₇ : ∫ w, f₇ w ∂skStdMeasure N ≤ b₇) (hb₈ : ∫ w, f₈ w ∂skStdMeasure N ≤ b₈) :
    ∫ w, f w ∂skStdMeasure N ≤ 8 * (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈) := by
  have h12 := h₁.fun_add h₂
  have h13 := h12.fun_add h₃
  have h14 := h13.fun_add h₄
  have h15 := h14.fun_add h₅
  have h16 := h15.fun_add h₆
  have h17 := h16.fun_add h₇
  have h18 := h17.fun_add h₈
  have him := integral_mono hf (h18.const_mul 8) hpt
  rw [integral_const_mul, integral_add h17 h₈, integral_add h16 h₇, integral_add h15 h₆,
    integral_add h14 h₅, integral_add h13 h₄, integral_add h12 h₃, integral_add h₁ h₂] at him
  linarith

private lemma term_T2_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        let off := (Finset.univ.erase i).erase j
        let g := fun w ↦ skScaledMatrix (fun _ ↦ t) w
        ∫ w, (∑ k ∈ off, -(g w i k) ^ 2 *
          (skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ i k *
            skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ j k +
            skMag (skBondUpdate (g w) i k 0) h ∅ ∅ τ k *
            skThreePt (skBondUpdate (g w) i k 0) h ∅ ∅ τ i j k)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd₂⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₃⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  obtain ⟨C₂, hC₂, h2⟩ := hbd₂ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C₃, hC₃, h3⟩ := hbd₃ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 6 * (Real.log 2) ^ 2 * (C₂ + C₃)
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  intro off g
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  let s : SKBond N → ℝ := fun _ ↦ t
  let R₂ (k : Fin N) (g' : Fin N → Fin N → ℝ) : ℝ :=
    skTwoPt g' h ∅ ∅ τ i k * skTwoPt g' h ∅ ∅ τ j k +
      skMag g' h ∅ ∅ τ k * skThreePt g' h ∅ ∅ τ i j k
  have hR2_pdb (k : Fin N) : PolyDerivBounded (R₂ k) :=
    ((pdb2 h ∅ ∅ τ i k).mul (pdb2 h ∅ ∅ τ j k)).add
      ((pdbM h ∅ ∅ τ k).mul (pdb3 h ∅ ∅ τ i j k))
  have hLHS_int : Integrable (fun w ↦
      (∑ k ∈ off, -(g w i k) ^ 2 * R₂ k (skBondUpdate (g w) i k 0)) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_sum off fun k _ ↦
        ((polyDerivBounded_entry i k).pow 2).neg.mul
          ((hR2_pdb k).comp_clm (skBondUpdateZeroCLM i k))).sq)
  have hJ_int (k : Fin N) : Integrable
      (fun w ↦ (g w i k) ^ 4 * (R₂ k (skBondUpdate (g w) i k 0)) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_entry i k).pow 4).mul
        (((hR2_pdb k).comp_clm (skBondUpdateZeroCLM i k)).sq))
  have him := integral_mono hLHS_int
    ((integrable_finsetSum off fun k _ ↦ hJ_int k).const_mul (N : ℝ)) fun w ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := off)
        (f := fun k ↦ -(g w i k) ^ 2 * R₂ k (skBondUpdate (g w) i k 0))
      have heq : ∑ k ∈ off, (-(g w i k) ^ 2 * R₂ k (skBondUpdate (g w) i k 0)) ^ 2 =
          ∑ k ∈ off, (g w i k) ^ 4 * (R₂ k (skBondUpdate (g w) i k 0)) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq] at hcs
      have hcard : (off.card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ off).trans_eq (Fintype.card_fin N)
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun k _ ↦ by positivity))
  rw [integral_const_mul, integral_finsetSum off fun k _ ↦ hJ_int k] at him
  have hterm (k : Fin N) (hk : k ∈ off) :
      ∫ w, (g w i k) ^ 4 * (R₂ k (skBondUpdate (g w) i k 0)) ^ 2 ∂skStdMeasure N ≤
        3 * (t / N) ^ 2 * (2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2)) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    let e := skBondOfNe hki; let s' := Function.update s e 0
    have hs'_mem := update_const_mem_Icc ht0 e le_rfl ht0
    have hw_int : Integrable (fun w ↦ (w e) ^ (2 * 2) *
        (R₂ k (skBondUpdate (g w) i k 0)) ^ 2) (skStdMeasure N) :=
      integrable_eval_pow_mul_of_bounded e 2
        (((hR2_pdb k).1.continuous.comp
          ((skBondUpdateZeroCLM i k).continuous.comp (continuous_skScaledMatrix s))).pow 2)
        (M := 144) fun w ↦ by
          let g₀ := skBondUpdate (g w) i k 0
          have hb1 : |skTwoPt g₀ h ∅ ∅ τ i k * skTwoPt g₀ h ∅ ∅ τ j k| ≤ 4 := by
            rw [abs_mul]
            exact (mul_le_mul (abs_skTwoPt_le g₀ h ∅ ∅ τ i k)
              (abs_skTwoPt_le g₀ h ∅ ∅ τ j k) (abs_nonneg _) zero_le_two).trans (by norm_num)
          have hb2 : |skMag g₀ h ∅ ∅ τ k * skThreePt g₀ h ∅ ∅ τ i j k| ≤ 8 := by
            rw [abs_mul]
            exact (mul_le_mul (abs_skMag_le_one g₀ h ∅ ∅ τ k)
              (abs_skThreePt_le g₀ h ∅ ∅ τ i j k) (abs_nonneg _) zero_le_one).trans (by norm_num)
          have hbR : |R₂ k g₀| ≤ 12 := by
            dsimp only [R₂]
            linarith [abs_add_le (skTwoPt g₀ h ∅ ∅ τ i k * skTwoPt g₀ h ∅ ∅ τ j k)
              (skMag g₀ h ∅ ∅ τ k * skThreePt g₀ h ∅ ∅ τ i j k)]
          rw [abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg _) hbR 2).trans (by norm_num)
    rw [show (fun w ↦ (g w i k) ^ 4 * (R₂ k (skBondUpdate (g w) i k 0)) ^ 2) =
      fun w ↦ (t / N) ^ 2 * ((w e) ^ (2 * 2) * (R₂ k (skBondUpdate (g w) i k 0)) ^ 2) from
        funext fun w ↦ by
          dsimp [g, s]; rw [show (skScaledMatrix (fun _ ↦ t) w i k) ^ 4 =
            (skScaledMatrix (fun _ ↦ t) w i k) ^ (2 * 2) by ring,
            skScaledMatrix_entry_pow_eq ht0 hki 2 w]; ring,
      integral_const_mul, integral_eval_pow_mul_of_indep e 2
        (fun w y ↦ by dsimp [g]; rw [skBondUpdate_zero_indep s hki w y]) hw_int]
    have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    rw [hdf]
    simp_rw [show ∀ w, R₂ k (skBondUpdate (g w) i k 0) = R₂ k (skScaledMatrix s' w) from fun w ↦ by
      dsimp [g, s']; rw [skBondUpdate_zero_skScaledMatrix_eq s w hki]]
    have hA_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      (((pdb2 h ∅ ∅ τ i k).sq).mul ((pdb2 h ∅ ∅ τ j k).sq))
    have hB_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s' (pdb3 h ∅ ∅ τ i j k).sq
    have himR := integral_mono
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s' (hR2_pdb k).sq)
      ((hA_int.const_mul 2).fun_add (hB_int.const_mul 2)) fun w ↦ by
      dsimp [R₂]
      have hmk : skMag (skScaledMatrix s' w) h ∅ ∅ τ k ^ 2 ≤ 1 := by
        have := abs_le.mp (abs_skMag_le_one (skScaledMatrix s' w) h ∅ ∅ τ k); nlinarith
      have h3 : (skMag (skScaledMatrix s' w) h ∅ ∅ τ k *
          skThreePt (skScaledMatrix s' w) h ∅ ∅ τ i j k) ^ 2 ≤
          (skThreePt (skScaledMatrix s' w) h ∅ ∅ τ i j k) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hmk
      nlinarith [sq_nonneg (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ i k *
        skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ j k -
        skMag (skScaledMatrix s' w) h ∅ ∅ τ k * skThreePt (skScaledMatrix s' w) h ∅ ∅ τ i j k),
        show (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ i k *
          skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ j k) ^ 2 =
          (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ i k) ^ 2 *
            (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ j k) ^ 2 by ring]
    rw [integral_add (hA_int.const_mul 2) (hB_int.const_mul 2), integral_const_mul,
      integral_const_mul] at himR
    have hcs_ab : ∫ w, (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ i k) ^ 2 *
        (skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ j k) ^ 2 ∂skStdMeasure N ≤
        C₂ / (N : ℝ) ^ (1 + ε / 2) := by
      have h2_ik : ∫ w, ((skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ i k) ^ 2) ^ 2
          ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε / 2) := by
        simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
          h2 N h hs'_mem ∅ ∅ hki.symm τ
      have h2_jk : ∫ w, ((skTwoPt (skScaledMatrix s' w) h ∅ ∅ τ j k) ^ 2) ^ 2
          ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε / 2) := by
        simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
          h2 N h hs'_mem ∅ ∅ hkj.symm τ
      have hcs := integral_mul_le_sqrt_of_sq_le
        (integrable_comp_skScaledMatrix_of_polyDerivBounded s' ((pdb2 h ∅ ∅ τ i k).sq).sq)
        (integrable_comp_skScaledMatrix_of_polyDerivBounded s' ((pdb2 h ∅ ∅ τ j k).sq).sq)
        hA_int (A := C₂ / (N : ℝ) ^ (1 + ε / 2)) (B := C₂ / (N : ℝ) ^ (1 + ε / 2))
        (by positivity) (by positivity) h2_ik h2_jk
      rwa [← sq, Real.sqrt_sq (by positivity)] at hcs
    have hb3_bd : ∫ w, (skThreePt (skScaledMatrix s' w) h ∅ ∅ τ i j k) ^ 2
        ∂skStdMeasure N ≤ C₃ / (N : ℝ) ^ (1 + ε / 2) :=
      h3 N h hs'_mem ∅ ∅ hij hki.symm hkj.symm τ
    have hR2_le : ∫ w, (R₂ k (skScaledMatrix s' w)) ^ 2 ∂skStdMeasure N ≤
        2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2) := by
      refine himR.trans ?_
      calc 2 * ∫ a, (skTwoPt (skScaledMatrix s' a) h ∅ ∅ τ i k) ^ 2 *
              (skTwoPt (skScaledMatrix s' a) h ∅ ∅ τ j k) ^ 2 ∂skStdMeasure N +
            2 * ∫ a, (skThreePt (skScaledMatrix s' a) h ∅ ∅ τ i j k) ^ 2 ∂skStdMeasure N
          ≤ 2 * (C₂ / (N : ℝ) ^ (1 + ε / 2)) + 2 * (C₃ / (N : ℝ) ^ (1 + ε / 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs_ab zero_le_two)
              (mul_le_mul_of_nonneg_left hb3_bd zero_le_two)
        _ = 2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2) := by ring
    calc (t / N) ^ 2 * (3 * ∫ w, (R₂ k (skScaledMatrix s' w)) ^ 2 ∂skStdMeasure N)
        ≤ (t / N) ^ 2 * (3 * (2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2_le (by norm_num)) (sq_nonneg _)
      _ = 3 * (t / N) ^ 2 * (2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2)) := by ring
  have ht2 : t ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ ht0 ht1.le 2
  calc ∫ w, (∑ k ∈ off, -(g w i k) ^ 2 * R₂ k (skBondUpdate (g w) i k 0)) ^ 2 ∂skStdMeasure N
      ≤ (N : ℝ) * ∑ k ∈ off, ∫ w, (g w i k) ^ 4 *
          (R₂ k (skBondUpdate (g w) i k 0)) ^ 2 ∂skStdMeasure N := him
    _ ≤ (N : ℝ) * ((N : ℝ) * (3 * (t / N) ^ 2 * (2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2)))) :=
        mul_le_mul_of_nonneg_left (finset_sum_le_nat_mul off (by positivity) hterm) hNpos.le
    _ = 6 * t ^ 2 * (C₂ + C₃) / (N : ℝ) ^ (1 + ε / 2) := by field_simp [hNpos.ne']; ring
    _ ≤ C / (N : ℝ) ^ (1 + ε / 2) := by dsimp [C]; gcongr

private noncomputable def skTwoPtBondDerivUncond {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k l j : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
  -2 * skMag g h ∅ ∅ τ l *
      (skMag g h ∅ ∅ τ i * skTwoPt g h ∅ ∅ τ k l +
        skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ i l +
        skThreePt g h ∅ ∅ τ i k l) *
      skDelta l (fun τ' ↦ skMag g h {l} ∅ τ' j) τ +
    (1 - (skMag g h ∅ ∅ τ l) ^ 2) *
      skDelta l (fun τ' ↦
        skMag g h {l} ∅ τ' i * skTwoPt g h {l} ∅ τ' k j +
          skMag g h {l} ∅ τ' k * skTwoPt g h {l} ∅ τ' i j +
          skThreePt g h {l} ∅ τ' i k j) τ

private lemma polyDerivBounded_skTwoPtBondDerivUncond {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k l j : Fin N) : PolyDerivBounded (skTwoPtBondDerivUncond h τ i k l j) := by
  have hsub1 : PolyDerivBounded (fun g ↦
      skMag g h ∅ ∅ τ i * skTwoPt g h ∅ ∅ τ k l +
        skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ i l +
        skThreePt g h ∅ ∅ τ i k l) :=
    (((pdbM h ∅ ∅ τ i).mul (pdb2 h ∅ ∅ τ k l)).add
      ((pdbM h ∅ ∅ τ k).mul (pdb2 h ∅ ∅ τ i l))).add (pdb3 h ∅ ∅ τ i k l)
  have hpart1 : PolyDerivBounded (fun g ↦
      -2 * skMag g h ∅ ∅ τ l *
        (skMag g h ∅ ∅ τ i * skTwoPt g h ∅ ∅ τ k l +
          skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ i l +
          skThreePt g h ∅ ∅ τ i k l) *
        skDelta l (fun τ' ↦ skMag g h {l} ∅ τ' j) τ) :=
    (((pdbM h ∅ ∅ τ l).smul (-2)).mul hsub1).mul
      (polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' j) τ)
  have hsub2 (τ' : Fin N → Bool) : PolyDerivBounded (fun g ↦
      skMag g h {l} ∅ τ' i * skTwoPt g h {l} ∅ τ' k j +
        skMag g h {l} ∅ τ' k * skTwoPt g h {l} ∅ τ' i j +
        skThreePt g h {l} ∅ τ' i k j) :=
    (((pdbM h {l} ∅ τ' i).mul (pdb2 h {l} ∅ τ' k j)).add
      ((pdbM h {l} ∅ τ' k).mul (pdb2 h {l} ∅ τ' i j))).add (pdb3 h {l} ∅ τ' i k j)
  have hpart2 : PolyDerivBounded (fun g ↦
      (1 - (skMag g h ∅ ∅ τ l) ^ 2) *
        skDelta l (fun τ' ↦
          skMag g h {l} ∅ τ' i * skTwoPt g h {l} ∅ τ' k j +
            skMag g h {l} ∅ τ' k * skTwoPt g h {l} ∅ τ' i j +
            skThreePt g h {l} ∅ τ' i k j) τ) :=
    ((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ l).sq)).mul
      (polyDerivBounded_skDelta l hsub2 τ)
  exact hpart1.add hpart2

private lemma skTwoPtBondDerivUncond_sq_pointwise_le {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k l j : Fin N) (g' : Fin N → Fin N → ℝ) :
    (skTwoPtBondDerivUncond h τ i k l j g') ^ 2 ≤
      8 * (4 * ((skTwoPt g' h ∅ ∅ τ k l) ^ 2 *
              (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2) +
          4 * ((skTwoPt g' h ∅ ∅ τ i l) ^ 2 *
              (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2) +
          4 * (skThreePt g' h ∅ ∅ τ i k l) ^ 2 +
          (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ) ^ 2 *
            (skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) ^ 2 +
          (skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) ^ 2 +
          (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ) ^ 2 *
            (skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) ^ 2 +
          (skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) ^ 2 +
          (1 / 2 : ℝ) * ((skThreePt g' h {l} ∅ (Function.update τ l true) i k j) ^ 2 +
            (skThreePt g' h {l} ∅ (Function.update τ l false) i k j) ^ 2)) := by
  let τp := Function.update τ l true; let τm := Function.update τ l false
  have hsplit : skTwoPtBondDerivUncond h τ i k l j g' =
      (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ i) *
        (skTwoPt g' h ∅ ∅ τ k l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) +
      (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ k) *
        (skTwoPt g' h ∅ ∅ τ i l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) +
      (-2 * skMag g' h ∅ ∅ τ l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) *
        skThreePt g' h ∅ ∅ τ i k l +
      (1 - skMag g' h ∅ ∅ τ l ^ 2) * (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ *
        skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) +
      ((1 - skMag g' h ∅ ∅ τ l ^ 2) * skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ) *
        skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ +
      (1 - skMag g' h ∅ ∅ τ l ^ 2) * (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ *
        skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) +
      ((1 - skMag g' h ∅ ∅ τ l ^ 2) * skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ) *
        skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ +
      (1 - skMag g' h ∅ ∅ τ l ^ 2) *
        skDelta l (fun τ' ↦ skThreePt g' h {l} ∅ τ' i k j) τ := by
    dsimp [skTwoPtBondDerivUncond]
    rw [show skDelta l (fun τ' ↦
        skMag g' h {l} ∅ τ' i * skTwoPt g' h {l} ∅ τ' k j +
          skMag g' h {l} ∅ τ' k * skTwoPt g' h {l} ∅ τ' i j +
          skThreePt g' h {l} ∅ τ' i k j) τ =
        skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' i * skTwoPt g' h {l} ∅ τ' k j) τ +
          skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' k * skTwoPt g' h {l} ∅ τ' i j) τ +
          skDelta l (fun τ' ↦ skThreePt g' h {l} ∅ τ' i k j) τ from by
        simp only [skDelta_def]; ring, skDelta_mul, skDelta_mul]
    ring
  have hml1 := abs_skMag_le_one g' h ∅ ∅ τ l
  have hmi1 := abs_skMag_le_one g' h ∅ ∅ τ i
  have hmk1 := abs_skMag_le_one g' h ∅ ∅ τ k
  have hdmj1 := abs_skDelta_le l τ (F := fun τ' ↦ skMag g' h {l} ∅ τ' j)
    (abs_skMag_le_one g' h {l} ∅ τp j) (abs_skMag_le_one g' h {l} ∅ τm j)
  have hei1 := abs_skEps_le l τ (F := fun τ' ↦ skMag g' h {l} ∅ τ' i)
    (abs_skMag_le_one g' h {l} ∅ τp i) (abs_skMag_le_one g' h {l} ∅ τm i)
  have hek1 := abs_skEps_le l τ (F := fun τ' ↦ skMag g' h {l} ∅ τ' k)
    (abs_skMag_le_one g' h {l} ∅ τp k) (abs_skMag_le_one g' h {l} ∅ τm k)
  have hvar := sq_one_sub_sq_le_one hml1
  have hc1 : (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ i) ^ 2 ≤ 4 := by
    have hsq := sq_mul_le_one hml1 hmi1
    have hid : (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ i) ^ 2 =
        4 * (skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ i) ^ 2 := by ring
    linarith
  have hc2 : (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ k) ^ 2 ≤ 4 := by
    have hsq := sq_mul_le_one hml1 hmk1
    have hid : (-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ k) ^ 2 =
        4 * (skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ k) ^ 2 := by ring
    linarith
  have hc3 : (-2 * skMag g' h ∅ ∅ τ l *
      skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2 ≤ 4 := by
    have hsq := sq_mul_le_one hml1 hdmj1
    have hid : (-2 * skMag g' h ∅ ∅ τ l *
        skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2 =
        4 * (skMag g' h ∅ ∅ τ l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2 := by ring
    linarith
  have hc5 : ((1 - skMag g' h ∅ ∅ τ l ^ 2) *
      skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ) ^ 2 ≤ 1 := by
    have h1 : |1 - skMag g' h ∅ ∅ τ l ^ 2| ≤ 1 := by
      have := abs_le.mp hml1; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (skMag g' h ∅ ∅ τ l)]
    exact sq_mul_le_one h1 hei1
  have hc7 : ((1 - skMag g' h ∅ ∅ τ l ^ 2) *
      skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ) ^ 2 ≤ 1 := by
    have h1 : |1 - skMag g' h ∅ ∅ τ l ^ 2| ≤ 1 := by
      have := abs_le.mp hml1; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (skMag g' h ∅ ∅ τ l)]
    exact sq_mul_le_one h1 hek1
  have hd3_sq : (skDelta l (fun τ' ↦ skThreePt g' h {l} ∅ τ' i k j) τ) ^ 2 ≤
      (1 / 2 : ℝ) * ((skThreePt g' h {l} ∅ τp i k j) ^ 2 +
        (skThreePt g' h {l} ∅ τm i k j) ^ 2) := by
    rw [skDelta_def]
    exact sq_half_sub_le _ _
  rw [hsplit]
  refine sq_sum_eight_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have t1 : ((-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ i) *
      (skTwoPt g' h ∅ ∅ τ k l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ)) ^ 2 ≤
      4 * ((skTwoPt g' h ∅ ∅ τ k l) ^ 2 *
        (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2) := by
    rw [mul_pow, mul_pow (skTwoPt g' h ∅ ∅ τ k l)]
    exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have t2 : ((-2 * skMag g' h ∅ ∅ τ l * skMag g' h ∅ ∅ τ k) *
      (skTwoPt g' h ∅ ∅ τ i l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ)) ^ 2 ≤
      4 * ((skTwoPt g' h ∅ ∅ τ i l) ^ 2 *
        (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) ^ 2) := by
    rw [mul_pow, mul_pow (skTwoPt g' h ∅ ∅ τ i l)]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  have t3 : ((-2 * skMag g' h ∅ ∅ τ l * skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' j) τ) *
      skThreePt g' h ∅ ∅ τ i k l) ^ 2 ≤ 4 * (skThreePt g' h ∅ ∅ τ i k l) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  have t4 : ((1 - skMag g' h ∅ ∅ τ l ^ 2) *
      (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ *
        skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ)) ^ 2 ≤
      (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ) ^ 2 *
        (skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_of_le_one_left (by positivity) hvar
  have t5 : (((1 - skMag g' h ∅ ∅ τ l ^ 2) *
        skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' i) τ) *
      skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) ^ 2 ≤
      (skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' k j) τ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hc5
  have t6 : ((1 - skMag g' h ∅ ∅ τ l ^ 2) *
      (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ *
        skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ)) ^ 2 ≤
      (skDelta l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ) ^ 2 *
        (skEps l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_of_le_one_left (by positivity) hvar
  have t7 : (((1 - skMag g' h ∅ ∅ τ l ^ 2) *
        skEps l (fun τ' ↦ skMag g' h {l} ∅ τ' k) τ) *
      skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) ^ 2 ≤
      (skDelta l (fun τ' ↦ skTwoPt g' h {l} ∅ τ' i j) τ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hc7
  have t8 : ((1 - skMag g' h ∅ ∅ τ l ^ 2) *
      skDelta l (fun τ' ↦ skThreePt g' h {l} ∅ τ' i k j) τ) ^ 2 ≤
      (1 / 2 : ℝ) * ((skThreePt g' h {l} ∅ τp i k j) ^ 2 +
        (skThreePt g' h {l} ∅ τm i k j) ^ 2) := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hvar).trans hd3_sq
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6) t7) t8

private lemma skTwoPtBondDerivUncond_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (τ : Fin N → Bool) {i k l j : Fin N},
          i ≠ k → i ≠ l → i ≠ j → k ≠ l → k ≠ j → l ≠ j →
          ∫ w, (skTwoPtBondDerivUncond h τ i k l j (skScaledMatrix s w)) ^ 2
            ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd2⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd_dm⟩ := skDelta_skMag_pow_four_integral_rpow_le ht0 ht1
  obtain ⟨ε₃, hε₃, hbd3⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  obtain ⟨ε₄, hε₄, hbd_dt⟩ := exists_eps_forall_skDelta_skTwoPt_sq_integral_le ht0 ht1
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun ε hε ↦ ?_⟩
  obtain ⟨C₂, hC₂, h2⟩ := hbd2 ε
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨Cdm, hCdm, hdm⟩ := hbd_dm ε
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨C₃, hC₃, h3⟩ := hbd3 ε
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨Cdt, hCdt, hdt⟩ := hbd_dt ε
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨8 * (10 * √(C₂ * Cdm) + 5 * C₃ + 2 * Cdt), by positivity,
    fun N h s hs τ i k l j hik hil hij hkl hkj hlj ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  let g (w : SKBond N → ℝ) := skScaledMatrix s w
  have hcs_2dm {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d) :
      ∫ w, (skTwoPt (g w) h ∅ ∅ τ a b) ^ 2 *
        (skDelta c (fun τ' ↦ skMag (g w) h {c} ∅ τ' d) τ) ^ 2 ∂skStdMeasure N ≤
        √(C₂ * Cdm) / (N : ℝ) ^ (1 + ε / 2) := by
    have hbd_a : ∫ w, ((skTwoPt (g w) h ∅ ∅ τ a b) ^ 2) ^ 2
        ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε / 2) := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
        h2 N h hs ∅ ∅ hab τ
    have hbd_c : ∫ w, ((skDelta c (fun τ' ↦ skMag (g w) h {c} ∅ τ' d) τ) ^ 2) ^ 2
        ∂skStdMeasure N ≤ Cdm / (N : ℝ) ^ (1 + ε / 2) := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring, insert_empty_eq] using
        hdm N h hs ∅ ∅ hcd (notMem_empty c) (notMem_empty c) τ
    have hcs := integral_mul_le_sqrt_of_sq_le
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s ((pdb2 h ∅ ∅ τ a b).sq).sq)
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s
        ((polyDerivBounded_skDelta c (fun τ' ↦ pdbM h {c} ∅ τ' d) τ).sq).sq)
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (((pdb2 h ∅ ∅ τ a b).sq).mul
          ((polyDerivBounded_skDelta c (fun τ' ↦ pdbM h {c} ∅ τ' d) τ).sq)))
      (A := C₂ / (N : ℝ) ^ (1 + ε / 2)) (B := Cdm / (N : ℝ) ^ (1 + ε / 2))
      (by positivity) (by positivity) hbd_a hbd_c
    rwa [div_mul_div_comm, ← sq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hcs
  have hcs_dm_eps {a b : Fin N} (hla : l ≠ a) (hbj : b ≠ j) :
      ∫ w, (skDelta l (fun τ' ↦ skMag (g w) h {l} ∅ τ' a) τ) ^ 2 *
        (skEps l (fun τ' ↦ skTwoPt (g w) h {l} ∅ τ' b j) τ) ^ 2 ∂skStdMeasure N ≤
        √(C₂ * Cdm) / (N : ℝ) ^ (1 + ε / 2) := by
    have hg2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_skEps l (fun τ' ↦ pdb2 h {l} ∅ τ' b j) τ).sq).sq
    have hb2 : ∫ w, ((skEps l (fun τ' ↦ skTwoPt (g w) h {l} ∅ τ' b j) τ) ^ 2) ^ 2
        ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε / 2) := by
      let τp := Function.update τ l true; let τm := Function.update τ l false
      have hp (τ' : Fin N → Bool) := integrable_comp_skScaledMatrix_of_polyDerivBounded s
        ((pdb2 h {l} ∅ τ' b j).pow 4)
      have him := integral_mono hg2 (((hp τp).fun_add (hp τm)).const_mul (1 / 2)) fun w ↦ by
        rw [skEps_def]
        set x := skTwoPt (g w) h {l} ∅ τp b j
        set y := skTwoPt (g w) h {l} ∅ τm b j
        have hxy : ((1 / 2 : ℝ) * (x + y)) ^ 2 ≤ (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) := by
          nlinarith [sq_nonneg (x - y)]
        have hxy4 := pow_le_pow_left₀ (sq_nonneg _) hxy 2
        nlinarith [hxy4, sq_nonneg (x ^ 2 - y ^ 2)]
      rw [integral_const_mul, integral_add (hp τp) (hp τm)] at him
      have hbp := h2 N h hs {l} ∅ hbj τp; have hbm := h2 N h hs {l} ∅ hbj τm
      exact him.trans (by linarith)
    have hbd_la : ∫ w, ((skDelta l (fun τ' ↦ skMag (g w) h {l} ∅ τ' a) τ) ^ 2) ^ 2
        ∂skStdMeasure N ≤ Cdm / (N : ℝ) ^ (1 + ε / 2) := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring, insert_empty_eq] using
        hdm N h hs ∅ ∅ hla (notMem_empty l) (notMem_empty l) τ
    have hcs := integral_mul_le_sqrt_of_sq_le
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s
        ((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' a) τ).sq).sq)
      hg2 (integrable_comp_skScaledMatrix_of_polyDerivBounded s
        (((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' a) τ).sq).mul
          ((polyDerivBounded_skEps l (fun τ' ↦ pdb2 h {l} ∅ τ' b j) τ).sq)))
      (A := Cdm / (N : ℝ) ^ (1 + ε / 2)) (B := C₂ / (N : ℝ) ^ (1 + ε / 2))
      (by positivity) (by positivity) hbd_la hb2
    rwa [div_mul_div_comm, mul_comm Cdm C₂, ← sq, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)] at hcs
  let τp := Function.update τ l true; let τm := Function.update τ l false
  let D := (N : ℝ) ^ (1 + ε / 2)
  have h1 := (integrable_comp_skScaledMatrix_of_polyDerivBounded s (((pdb2 h ∅ ∅ τ k l).sq).mul
    ((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' j) τ).sq))).const_mul 4
  have h2i := (integrable_comp_skScaledMatrix_of_polyDerivBounded s (((pdb2 h ∅ ∅ τ i l).sq).mul
    ((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' j) τ).sq))).const_mul 4
  have h3i := (integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (pdb3 h ∅ ∅ τ i k l).sq).const_mul 4
  have h4 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' i) τ).sq).mul
      ((polyDerivBounded_skEps l (fun τ' ↦ pdb2 h {l} ∅ τ' k j) τ).sq))
  have h5 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skDelta l (fun τ' ↦ pdb2 h {l} ∅ τ' k j) τ).sq)
  have h6 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (((polyDerivBounded_skDelta l (fun τ' ↦ pdbM h {l} ∅ τ' k) τ).sq).mul
      ((polyDerivBounded_skEps l (fun τ' ↦ pdb2 h {l} ∅ τ' i j) τ).sq))
  have h7 := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skDelta l (fun τ' ↦ pdb2 h {l} ∅ τ' i j) τ).sq)
  have h8p := integrable_comp_skScaledMatrix_of_polyDerivBounded s (pdb3 h {l} ∅ τp i k j).sq
  have h8m := integrable_comp_skScaledMatrix_of_polyDerivBounded s (pdb3 h {l} ∅ τm i k j).sq
  have h8 := (h8p.fun_add h8m).const_mul (1 / 2)
  have hb1 : ∫ w, 4 * ((skTwoPt (g w) h ∅ ∅ τ k l) ^ 2 *
      (skDelta l (fun τ' ↦ skMag (g w) h {l} ∅ τ' j) τ) ^ 2) ∂skStdMeasure N ≤
      4 * (√(C₂ * Cdm) / D) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hcs_2dm hkl hlj) (by norm_num)
  have hb2i : ∫ w, 4 * ((skTwoPt (g w) h ∅ ∅ τ i l) ^ 2 *
      (skDelta l (fun τ' ↦ skMag (g w) h {l} ∅ τ' j) τ) ^ 2) ∂skStdMeasure N ≤
      4 * (√(C₂ * Cdm) / D) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hcs_2dm hil hlj) (by norm_num)
  have hb3i : ∫ w, 4 * (skThreePt (g w) h ∅ ∅ τ i k l) ^ 2 ∂skStdMeasure N ≤
      4 * (C₃ / D) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h3 N h hs ∅ ∅ hik hil hkl τ) (by norm_num)
  have hb5 : ∫ w, (skDelta l (fun τ' ↦ skTwoPt (g w) h {l} ∅ τ' k j) τ) ^ 2
      ∂skStdMeasure N ≤ Cdt / D := by
    simpa only [insert_empty_eq] using
      hdt N h hs ∅ ∅ hkl.symm hlj hkj (notMem_empty l) (notMem_empty l) τ
  have hb7 : ∫ w, (skDelta l (fun τ' ↦ skTwoPt (g w) h {l} ∅ τ' i j) τ) ^ 2
      ∂skStdMeasure N ≤ Cdt / D := by
    simpa only [insert_empty_eq] using
      hdt N h hs ∅ ∅ hil.symm hlj hij (notMem_empty l) (notMem_empty l) τ
  have hb8 : ∫ w, (1 / 2 : ℝ) * ((skThreePt (g w) h {l} ∅ τp i k j) ^ 2 +
      (skThreePt (g w) h {l} ∅ τm i k j) ^ 2) ∂skStdMeasure N ≤ C₃ / D := by
    rw [integral_const_mul, integral_add h8p h8m]
    have b8p : ∫ w, (skThreePt (g w) h {l} ∅ τp i k j) ^ 2 ∂skStdMeasure N ≤ C₃ / D :=
      h3 N h hs {l} ∅ hik hij hkj τp
    have b8m : ∫ w, (skThreePt (g w) h {l} ∅ τm i k j) ^ 2 ∂skStdMeasure N ≤ C₃ / D :=
      h3 N h hs {l} ∅ hik hij hkj τm
    linarith
  have him := integral_mono_eight_le
    (integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (polyDerivBounded_skTwoPtBondDerivUncond h τ i k l j).sq)
    h1 h2i h3i h4 h5 h6 h7 h8
    (fun w ↦ skTwoPtBondDerivUncond_sq_pointwise_le h τ i k l j (g w))
    hb1 hb2i hb3i (hcs_dm_eps hil.symm hkj) hb5 (hcs_dm_eps hkl.symm hij) hb7 hb8
  exact him.trans_eq (by ring)

private lemma term_T1_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        let off := (Finset.univ.erase i).erase j
        let g := fun w ↦ skScaledMatrix (fun _ ↦ t) w
        ∫ w, (∑ k ∈ off, g w i k *
          (skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ k j -
            skTwoPt (skBondUpdate (g w) i k 0) h ∅ {i} τ k j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd_rem⟩ := skTwoPt_sub_removed_sq_integral_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd_du⟩ := skTwoPtBondDerivUncond_sq_integral_le ht0 ht1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  obtain ⟨C_rem, hC_rem, hrem⟩ := hbd_rem ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C_du, hC_du, hdu⟩ := hbd_du ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := Real.log 2 * C_rem + (Real.log 2) ^ 2 * C_du
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  intro off g
  let s : SKBond N → ℝ := fun _ ↦ t
  let Y (k : Fin N) (g' : Fin N → Fin N → ℝ) : ℝ :=
    skTwoPt g' h ∅ ∅ τ k j - skTwoPt g' h ∅ {i} τ k j
  let F (k : Fin N) (g' : Fin N → Fin N → ℝ) : ℝ := Y k (skBondUpdate g' i k 0)
  have hF_pdb (k : Fin N) : PolyDerivBounded (F k) :=
    ((pdb2 h ∅ ∅ τ k j).sub (pdb2 h ∅ {i} τ k j)).comp_clm (skBondUpdateZeroCLM i k)
  have hF_deriv {k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hkl : k ≠ l)
      (g' : Fin N → Fin N → ℝ) (hsym : ∀ a b, g' b a = g' a b) (y : ℝ) :
      HasDerivAt (fun z ↦ F l (skBondUpdate g' i k z))
        (skTwoPtBondDerivUncond h τ i k l j (skBondUpdate (skBondUpdate g' i l 0) i k y)) y := by
    have hfun : (fun z ↦ F l (skBondUpdate g' i k z)) =
        fun z ↦ skTwoPt (skBondUpdate (skBondUpdate g' i l 0) i k z) h ∅ ∅ τ l j -
          skTwoPt (skBondUpdate (skBondUpdate g' i l 0) i k 0) h ∅ {i} τ l j := funext fun z ↦ by
      dsimp [F, Y]; rw [skBondUpdate_zero_comm g' hkl hli z 0]
      congr 1; exact skTwoPt_bondUpdate_of_mem_right _ h hki.symm
        (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ l j z
    rw [hfun]
    have hd1 := hasDerivAt_skTwoPt_bondUpdate_uncond (skBondUpdate_symm hsym i l 0) h
      hki.symm hli hkl.symm τ j y
    simpa [skTwoPtBondDerivUncond] using
      hd1.sub_const (skTwoPt (skBondUpdate (skBondUpdate g' i l 0) i k 0) h ∅ {i} τ l j)
  have hdiag_int (k : Fin N) :
      Integrable (fun w ↦ (g w i k) ^ 2 * (F k (g w)) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_entry i k).sq).mul ((hF_pdb k).sq))
  have hoff_int (k l : Fin N) :
      Integrable (fun w ↦ (g w i k * F k (g w)) * (g w i l * F l (g w))) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_entry i k).mul (hF_pdb k)).mul
        ((polyDerivBounded_entry i l).mul (hF_pdb l)))
  have hexp (w : SKBond N → ℝ) :
      (∑ k ∈ off, g w i k * F k (g w)) ^ 2 =
        (∑ k ∈ off, (g w i k) ^ 2 * (F k (g w)) ^ 2) +
          ∑ k ∈ off, ∑ l ∈ off.erase k, (g w i k * F k (g w)) * (g w i l * F l (g w)) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.add_sum_erase off (fun l ↦ (g w i k * F k (g w)) * (g w i l * F l (g w))) hk]; ring
  change ∫ w, (∑ k ∈ off, g w i k * F k (g w)) ^ 2 ∂skStdMeasure N ≤ _
  rw [integral_congr_ae (ae_of_all _ hexp)]
  have hS1 := integrable_finsetSum off fun k _ ↦ hdiag_int k
  have hS2 := integrable_finsetSum off fun k _ ↦ integrable_finsetSum (off.erase k) fun l _ ↦
    hoff_int k l
  rw [integral_add hS1 hS2, integral_finsetSum off fun k _ ↦ hdiag_int k,
    integral_finsetSum off fun k _ ↦ integrable_finsetSum (off.erase k) fun l _ ↦ hoff_int k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hoff_int _ l]
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  have hdiag_le (k : Fin N) (hk : k ∈ off) :
      ∫ w, (g w i k) ^ 2 * (F k (g w)) ^ 2 ∂skStdMeasure N ≤
        (Real.log 2 * C_rem) / (N : ℝ) ^ (2 + ε / 2) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    let e := skBondOfNe hki; let s' := Function.update s e 0
    have hFc : Continuous (fun w ↦ (F k (g w)) ^ 2) :=
      (((hF_pdb k).1.continuous.comp (continuous_skScaledMatrix s)) :
        Continuous (fun w ↦ F k (g w))).pow 2
    have hw_int : Integrable (fun w ↦ (w e) ^ (2 * 1) * (F k (g w)) ^ 2) (skStdMeasure N) :=
      integrable_eval_pow_mul_of_bounded e 1 hFc (M := 16) fun w ↦ by
        have hbd : |F k (g w)| ≤ 4 := by
          dsimp [F, Y]; linarith [abs_sub (skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ k j)
            (skTwoPt (skBondUpdate (g w) i k 0) h ∅ {i} τ k j),
            abs_skTwoPt_le (skBondUpdate (g w) i k 0) h ∅ ∅ τ k j,
            abs_skTwoPt_le (skBondUpdate (g w) i k 0) h ∅ {i} τ k j]
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans (by norm_num)
    rw [show (fun w ↦ (g w i k) ^ 2 * (F k (g w)) ^ 2) =
      fun w ↦ (t / N) * ((w e) ^ (2 * 1) * (F k (g w)) ^ 2) from funext fun w ↦ by
        dsimp [g, s]; rw [skScaledMatrix_entry_pow_eq ht0 hki 1 w, pow_one]; ring,
      integral_const_mul, integral_eval_pow_mul_of_indep e 1 (fun w y ↦ by
        dsimp [F, g]; rw [skBondUpdate_zero_indep s hki w y]) hw_int]
    have hdf : (Nat.doubleFactorial (2 * 1 - 1) : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    rw [hdf, one_mul]
    simp_rw [show ∀ w, F k (g w) = Y k (skScaledMatrix s' w) from fun w ↦ by
      dsimp [F, g, s']; rw [skBondUpdate_zero_skScaledMatrix_eq s w hki]]
    have hrb := hrem N h (update_const_mem_Icc ht0 e le_rfl ht0)
      ∅ hki.symm hij hkj (notMem_empty i) (notMem_empty k) (notMem_empty j) τ
    simp only [insert_empty_eq] at hrb
    have hNexp : (N : ℝ) ^ (2 + ε / 2) = (N : ℝ) * (N : ℝ) ^ (1 + ε / 2) := by
      rw [show (2 + ε / 2 : ℝ) = 1 + (1 + ε / 2) by ring, Real.rpow_add hNpos, Real.rpow_one]
    calc (t / N) * ∫ w, (Y k (skScaledMatrix s' w)) ^ 2 ∂skStdMeasure N
        ≤ (Real.log 2 / N) * (C_rem / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul (by gcongr) hrb (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.log 2 * C_rem) / (N : ℝ) ^ (2 + ε / 2) := by rw [hNexp]; ring
  have hoff_le (k : Fin N) (hk : k ∈ off) (l : Fin N) (hl : l ∈ off.erase k) :
      ∫ w, (g w i k * F k (g w)) * (g w i l * F l (g w)) ∂skStdMeasure N ≤
        ((Real.log 2) ^ 2 * C_du) / (N : ℝ) ^ (3 + ε / 2) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have hli : l ≠ i := Finset.ne_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
    let D_kl (g' : Fin N → Fin N → ℝ) : ℝ :=
      skTwoPtBondDerivUncond h τ i k l j (skBondUpdate g' i l 0)
    let D_lk (g' : Fin N → Fin N → ℝ) : ℝ :=
      skTwoPtBondDerivUncond h τ i l k j (skBondUpdate g' i k 0)
    have hDkl_pdb : PolyDerivBounded D_kl :=
      (polyDerivBounded_skTwoPtBondDerivUncond h τ i k l j).comp_clm (skBondUpdateZeroCLM i l)
    have hDlk_pdb : PolyDerivBounded D_lk :=
      (polyDerivBounded_skTwoPtBondDerivUncond h τ i l k j).comp_clm (skBondUpdateZeroCLM i k)
    rw [show (fun w ↦ (g w i k * F k (g w)) * (g w i l * F l (g w))) =
      fun w ↦ skScaledMatrix s w i k *
        ((skScaledMatrix s w i l * F k (skScaledMatrix s w)) * F l (skScaledMatrix s w))
      from funext fun _ ↦ by dsimp [g]; ring]
    have hibp1 := integral_skScaledMatrix_entry_mul_of_polyDerivBounded (s := s) (fun _ ↦ ht0) hki
      (((polyDerivBounded_entry i l).mul (hF_pdb k)).mul (hF_pdb l))
    have hd1_eq (w : SKBond N → ℝ) :
        deriv (fun y ↦ (skBondUpdate (skScaledMatrix s w) i k y i l *
          F k (skBondUpdate (skScaledMatrix s w) i k y)) *
            F l (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k) =
          skScaledMatrix s w i l * (F k (skScaledMatrix s w) * D_kl (skScaledMatrix s w)) := by
      have hfn : (fun y ↦ (skBondUpdate (skScaledMatrix s w) i k y i l *
            F k (skBondUpdate (skScaledMatrix s w) i k y)) *
          F l (skBondUpdate (skScaledMatrix s w) i k y)) =
          fun y ↦ (skScaledMatrix s w i l * F k (skScaledMatrix s w)) *
            F l (skBondUpdate (skScaledMatrix s w) i k y) := funext fun y ↦ by
        have hc1 : skBondUpdate (skScaledMatrix s w) i k y i l = skScaledMatrix s w i l :=
          skBondUpdate_of_ne _ y (fun h0 ↦ hlk h0.2) (fun h0 ↦ hli h0.2)
        have hc2 : F k (skBondUpdate (skScaledMatrix s w) i k y) = F k (skScaledMatrix s w) := by
          dsimp [F]; rw [skBondUpdate_idem]
        rw [hc1, hc2]
      rw [hfn]
      have hd := (hF_deriv hki hli hlk.symm (skScaledMatrix s w) (skScaledMatrix_symm s w)
        (skScaledMatrix s w i k)).const_mul (skScaledMatrix s w i l * F k (skScaledMatrix s w))
      have heq : skBondUpdate (skBondUpdate (skScaledMatrix s w) i l 0) i k
          (skScaledMatrix s w i k) = skBondUpdate (skScaledMatrix s w) i l 0 := by
        rw [skBondUpdate_zero_comm _ hlk hki 0 (skScaledMatrix s w i k),
          skBondUpdate_apply_self (skScaledMatrix_symm s w) i k]
      rw [heq] at hd
      simpa only [mul_assoc] using hd.deriv
    simp_rw [hd1_eq] at hibp1
    have hibp2 := integral_skScaledMatrix_entry_mul_of_polyDerivBounded (s := s) (fun _ ↦ ht0) hli
      ((hF_pdb k).mul hDkl_pdb)
    have hd2_eq (w : SKBond N → ℝ) :
        deriv (fun z ↦ F k (skBondUpdate (skScaledMatrix s w) i l z) *
          D_kl (skBondUpdate (skScaledMatrix s w) i l z))
          (skScaledMatrix s w i l) = D_lk (g w) * D_kl (g w) := by
      have hfn : (fun z ↦ F k (skBondUpdate (skScaledMatrix s w) i l z) *
          D_kl (skBondUpdate (skScaledMatrix s w) i l z)) =
          fun z ↦ F k (skBondUpdate (skScaledMatrix s w) i l z) *
            D_kl (skScaledMatrix s w) := funext fun z ↦ by
        have hc : D_kl (skBondUpdate (skScaledMatrix s w) i l z) = D_kl (skScaledMatrix s w) := by
          dsimp [D_kl]; rw [skBondUpdate_idem]
        rw [hc]
      rw [hfn]
      have hd := (hF_deriv hli hki hlk (skScaledMatrix s w) (skScaledMatrix_symm s w)
        (skScaledMatrix s w i l)).mul_const (D_kl (skScaledMatrix s w))
      have heq : skBondUpdate (skBondUpdate (skScaledMatrix s w) i k 0) i l
          (skScaledMatrix s w i l) = skBondUpdate (skScaledMatrix s w) i k 0 := by
        rw [skBondUpdate_zero_comm _ hlk.symm hli 0 (skScaledMatrix s w i l),
          skBondUpdate_apply_self (skScaledMatrix_symm s w) i l]
      rw [heq] at hd; exact hd.deriv
    simp_rw [hd2_eq] at hibp2
    have hsym_val : skSymMatrix s i k / N * (skSymMatrix s i l / N) = (t / N) ^ 2 := by
      rw [skSymMatrix_skBondOfNe s hki, skSymMatrix_skBondOfNe s hli]; dsimp [s]; ring
    rw [hibp1, hibp2, ← mul_assoc, hsym_val]
    have hDlk2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s hDlk_pdb.sq
    have hDkl2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s hDkl_pdb.sq
    have ham := integral_mono (integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (hDlk_pdb.mul hDkl_pdb)) ((hDlk2.fun_add hDkl2).const_mul (1 / 2)) fun w ↦ by
      nlinarith [sq_nonneg (D_lk (g w) - D_kl (g w))]
    rw [integral_const_mul, integral_add hDlk2 hDkl2] at ham
    let sk := Function.update s (skBondOfNe hki) 0; let sl := Function.update s (skBondOfNe hli) 0
    have hb_lk : ∫ w, (D_lk (g w)) ^ 2 ∂skStdMeasure N ≤ C_du / (N : ℝ) ^ (1 + ε / 2) := by
      simp_rw [show ∀ w, D_lk (g w) = skTwoPtBondDerivUncond h τ i l k j (skScaledMatrix sk w) from
        fun w ↦ by dsimp [D_lk, g, sk]; rw [skBondUpdate_zero_skScaledMatrix_eq s w hki]]
      exact hdu N h (update_const_mem_Icc ht0 (skBondOfNe hki) le_rfl ht0)
        τ hli.symm hki.symm hij hlk hlj hkj
    have hb_kl : ∫ w, (D_kl (g w)) ^ 2 ∂skStdMeasure N ≤ C_du / (N : ℝ) ^ (1 + ε / 2) := by
      simp_rw [show ∀ w, D_kl (g w) = skTwoPtBondDerivUncond h τ i k l j (skScaledMatrix sl w) from
        fun w ↦ by dsimp [D_kl, g, sl]; rw [skBondUpdate_zero_skScaledMatrix_eq s w hli]]
      exact hdu N h (update_const_mem_Icc ht0 (skBondOfNe hli) le_rfl ht0)
        τ hki.symm hli.symm hij hlk.symm hkj hlj
    have hNexp : (N : ℝ) ^ (3 + ε / 2) = (N : ℝ) ^ 2 * (N : ℝ) ^ (1 + ε / 2) := by
      rw [show (3 + ε / 2 : ℝ) = 2 + (1 + ε / 2) by ring, Real.rpow_add hNpos, Real.rpow_two]
    have ht2 : t ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ ht0 ht1.le 2
    calc (t / N) ^ 2 * ∫ w, D_lk (g w) * D_kl (g w) ∂skStdMeasure N
        ≤ (t / N) ^ 2 * (C_du / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul_of_nonneg_left (ham.trans (by linarith)) (sq_nonneg _)
      _ ≤ ((Real.log 2) ^ 2 / (N : ℝ) ^ 2) * (C_du / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul_of_nonneg_right (by rw [div_pow]; gcongr) (by positivity)
      _ = ((Real.log 2) ^ 2 * C_du) / (N : ℝ) ^ (3 + ε / 2) := by rw [hNexp]; ring
  have hsum1 : ∑ k ∈ off, ∫ w, (g w i k) ^ 2 * (F k (g w)) ^ 2 ∂skStdMeasure N ≤
      (Real.log 2 * C_rem) / (N : ℝ) ^ (1 + ε / 2) := by
    have hNexp : (N : ℝ) ^ (2 + ε / 2) = (N : ℝ) * (N : ℝ) ^ (1 + ε / 2) := by
      rw [show (2 + ε / 2 : ℝ) = 1 + (1 + ε / 2) by ring, Real.rpow_add hNpos, Real.rpow_one]
    calc ∑ k ∈ off, ∫ w, (g w i k) ^ 2 * (F k (g w)) ^ 2 ∂skStdMeasure N
        ≤ (N : ℝ) * ((Real.log 2 * C_rem) / (N : ℝ) ^ (2 + ε / 2)) :=
          finset_sum_le_nat_mul off (by positivity) hdiag_le
      _ = (Real.log 2 * C_rem) / (N : ℝ) ^ (1 + ε / 2) := by rw [hNexp]; field_simp [hNpos.ne']
  have hsum2 : ∑ k ∈ off, ∑ l ∈ off.erase k,
      ∫ w, (g w i k * F k (g w)) * (g w i l * F l (g w)) ∂skStdMeasure N ≤
      ((Real.log 2) ^ 2 * C_du) / (N : ℝ) ^ (1 + ε / 2) := by
    have hNexp : (N : ℝ) ^ (3 + ε / 2) = (N : ℝ) ^ 2 * (N : ℝ) ^ (1 + ε / 2) := by
      rw [show (3 + ε / 2 : ℝ) = 2 + (1 + ε / 2) by ring, Real.rpow_add hNpos, Real.rpow_two]
    calc ∑ k ∈ off, ∑ l ∈ off.erase k,
          ∫ w, (g w i k * F k (g w)) * (g w i l * F l (g w)) ∂skStdMeasure N
        ≤ (N : ℝ) * ((N : ℝ) * (((Real.log 2) ^ 2 * C_du) / (N : ℝ) ^ (3 + ε / 2))) :=
          finset_sum_le_nat_mul off (by positivity) fun k hk ↦
            finset_sum_le_nat_mul (off.erase k) (by positivity) (hoff_le k hk)
      _ = ((Real.log 2) ^ 2 * C_du) / (N : ℝ) ^ (1 + ε / 2) := by rw [hNexp]; field_simp [hNpos.ne']
  exact (add_le_add hsum1 hsum2).trans_eq (by dsimp [C]; ring)

end QuadraticAndZeroOrderTerms

section TwoPointTAPRemainderBound

/-- Second-order Taylor remainder $L^2$ bound for the two-point SK TAP equations at
$0 \le t < \log 2$: for $i \ne j$,
$$\mathbb{E}\Bigl[\Bigl(\sum_{k \ne i} g_{ik} Z_k\Bigr)^2\Bigr]
  \le \frac{C}{N^{1 + \varepsilon}}.$$ -/
theorem sum_skScaledMatrix_mul_Z_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (∑ k ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i k *
            (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k j -
              skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ k j -
              skScaledMatrix (fun _ ↦ t) w i k *
                ((1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k ^ 2) *
                    skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
                  2 * skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i *
                    skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k *
                    skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k j))) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨Cj, hCj, hdiag⟩ := term_diag_j_sq_integral_le ht0 ht1
  obtain ⟨C₃, C₄, hC₃, hC₄, hrem34⟩ := term_T3_T4_sq_integral_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₂⟩ := term_T2_sq_integral_le ht0 ht1
  obtain ⟨ε₁, hε₁, hbd₁⟩ := term_T1_sq_integral_le ht0 ht1
  refine ⟨min (min (ε₁ / 2) (ε₂ / 2)) (1 / 2),
    lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) (by norm_num), fun ε hε ↦ ?_⟩
  have hε_half : ε ≤ 1 / 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C₁, hC₁, hT₁⟩ := hbd₁ (2 * ε)
    ⟨by linarith [hε.1], by linarith [hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))]⟩
  obtain ⟨C₂, hC₂, hT₂⟩ := hbd₂ (2 * ε)
    ⟨by linarith [hε.1], by linarith [hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))]⟩
  refine ⟨5 * (Cj + C₁ + C₂ + C₃ + C₄), by positivity, fun N h τ i j hij ↦ ?_⟩
  let s : SKBond N → ℝ := fun _ ↦ t; let g (w : SKBond N → ℝ) := skScaledMatrix s w
  let off := (Finset.univ.erase i).erase j
  let Z (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
    skTwoPt (g w) h ∅ ∅ τ k j - skTwoPt (g w) h ∅ {i} τ k j -
      g w i k * ((1 - skMag (g w) h ∅ ∅ τ k ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
        2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ k * skTwoPt (g w) h ∅ ∅ τ k j)
  let T₁ (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
    g w i k * (skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ k j -
      skTwoPt (skBondUpdate (g w) i k 0) h ∅ {i} τ k j)
  let T₂ (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
    -(g w i k) ^ 2 * (skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ i k *
      skTwoPt (skBondUpdate (g w) i k 0) h ∅ ∅ τ j k +
      skMag (skBondUpdate (g w) i k 0) h ∅ ∅ τ k *
      skThreePt (skBondUpdate (g w) i k 0) h ∅ ∅ τ i j k)
  let T₃ (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
    (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (-1 : ℝ) *
      skTapCoeffDeriv h τ i k j (skBondUpdate (g w) i k (s * g w i k))
  let T₄ (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
    (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) *
      deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j)) (s * g w i k)
  have hZ_split (k : Fin N) (hk : k ∈ off) (w : SKBond N → ℝ) :
      g w i k * Z k w = T₁ k w + T₂ k w + T₃ k w + T₄ k w := by
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    let φ : ℝ → ℝ := fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j
    let ψ : ℝ → ℝ := fun y' ↦
      (1 - skMag (skBondUpdate (g w) i k y') h ∅ ∅ τ k ^ 2) *
        skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ i j -
      2 * skMag (skBondUpdate (g w) i k y') h ∅ ∅ τ i *
        skMag (skBondUpdate (g w) i k y') h ∅ ∅ τ k *
        skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j
    have hφ2 : ContDiff ℝ 2 φ := (contDiff_skTwoPt h ∅ ∅ τ k j).comp (contDiff_skBondUpdate _ i k)
    have hφ_self : φ (g w i k) = skTwoPt (g w) h ∅ ∅ τ k j := by
      dsimp [φ]; rw [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k]
    have hdφ0 : deriv φ 0 = skTwoPtBondDeriv h τ i k j (skBondUpdate (g w) i k 0) :=
      (hasDerivAt_skTwoPt_bondUpdate_pair (skScaledMatrix_symm s w) h hki.symm τ j 0).deriv.trans
        (skTwoPtBondDeriv_def _ _ _ _ _ _).symm
    have htay1 := taylor_one_integral
      (fun z ↦ hasDerivAt_tapCoeff_bondUpdate (skScaledMatrix_symm s w) h hki.symm τ j z)
      ((polyDerivBounded_skTapCoeffDeriv h τ i k j).1.continuous.comp
        (contDiff_skBondUpdate (n := 1) (g w) i k).continuous) (g w i k)
    have hψ_self : ψ (g w i k) =
        (1 - skMag (g w) h ∅ ∅ τ k ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
        2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ k * skTwoPt (g w) h ∅ ∅ τ k j := by
      dsimp [ψ]; rw [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k]
    have hrem_i : skTwoPt (g w) h ∅ {i} τ k j =
        skTwoPt (skBondUpdate (g w) i k 0) h ∅ {i} τ k j := by
      have h0 := skTwoPt_bondUpdate_of_mem_right (g w) h hki.symm
        (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ k j (g w i k)
      rwa [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k] at h0
    have hI3 : (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (-1 : ℝ) *
        skTapCoeffDeriv h τ i k j (skBondUpdate (g w) i k (s * g w i k)) =
        -(g w i k) ^ 2 * (ψ (g w i k) - ψ 0) := by
      rw [intervalIntegral.integral_const_mul, htay1]; ring
    dsimp [Z, T₁, T₂, T₃, T₄]
    rw [hrem_i, hI3, ← hψ_self, ← hφ_self]
    have hφ_eq : φ (g w i k) = φ 0 + g w i k * deriv φ 0 +
        (g w i k) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv φ) (s * g w i k) := by
      linarith [taylor_two_integral hφ2 (g w i k)]
    rw [hφ_eq, hdφ0, skTwoPtBondDeriv_def]; dsimp only [φ, ψ]; ring
  have hLHS_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦ (polyDerivBounded_entry i k).mul
      (((pdb2 h ∅ ∅ τ k j).sub (pdb2 h ∅ {i} τ k j)).sub
        ((polyDerivBounded_entry i k).mul
          ((((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ k).sq)).mul (pdb2 h ∅ ∅ τ i j)).sub
            ((((pdbM h ∅ ∅ τ i).smul 2).mul (pdbM h ∅ ∅ τ k)).mul (pdb2 h ∅ ∅ τ k j)))))).sq)
  have h0_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (((polyDerivBounded_entry i j).mul
      (((pdb2 h ∅ ∅ τ j j).sub (pdb2 h ∅ {i} τ j j)).sub
        ((polyDerivBounded_entry i j).mul
          ((((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ j).sq)).mul (pdb2 h ∅ ∅ τ i j)).sub
            ((((pdbM h ∅ ∅ τ i).smul 2).mul (pdbM h ∅ ∅ τ j)).mul (pdb2 h ∅ ∅ τ j j)))))).sq)
  have h1_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_sum off fun k _ ↦ (polyDerivBounded_entry i k).mul
      (((pdb2 h ∅ ∅ τ k j).sub (pdb2 h ∅ {i} τ k j)).comp_clm (skBondUpdateZeroCLM i k))).sq)
  have h2_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_sum off fun k _ ↦ ((polyDerivBounded_entry i k).pow 2).neg.mul
      ((((pdb2 h ∅ ∅ τ i k).mul (pdb2 h ∅ ∅ τ j k)).add
        ((pdbM h ∅ ∅ τ k).mul (pdb3 h ∅ ∅ τ i j k))).comp_clm (skBondUpdateZeroCLM i k))).sq)
  obtain ⟨h3_int, hb3, h4_int, hb4⟩ := hrem34 N h τ hij
  have him := integral_mono hLHS_int
    (((((h0_int.fun_add h1_int).fun_add h2_int).fun_add h3_int).fun_add h4_int).const_mul 5)
    fun w ↦ by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hsum_eq : ∑ k ∈ Finset.univ.erase i, g w i k * Z k w =
          g w i j * Z j w + (∑ k ∈ off, T₁ k w) + (∑ k ∈ off, T₂ k w) +
            (∑ k ∈ off, T₃ k w) + (∑ k ∈ off, T₄ k w) := by
        rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ g w i k * Z k w) hj_mem]
        change g w i j * Z j w + ∑ k ∈ off, g w i k * Z k w = _
        simp_rw [Finset.sum_congr rfl fun k hk ↦ hZ_split k hk w, Finset.sum_add_distrib]; ring
      rw [hsum_eq]; exact sq_sum_five_le
  rw [integral_const_mul,
    integral_add (((h0_int.fun_add h1_int).fun_add h2_int).fun_add h3_int) h4_int,
    integral_add ((h0_int.fun_add h1_int).fun_add h2_int) h3_int,
    integral_add (h0_int.fun_add h1_int) h2_int, integral_add h0_int h1_int] at him
  have hN1 : (1 : ℝ) ≤ N := by
    have : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
    exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have b0 : ∫ w, (g w i j * Z j w) ^ 2 ∂skStdMeasure N ≤ Cj / (N : ℝ) ^ (1 + ε) :=
    (hdiag N h τ hij).trans (div_le_div_of_nonneg_left hCj.le (by positivity)
      (by simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 + ε ≤ 2)))
  have b1 : ∫ w, (∑ k ∈ off, T₁ k w) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ) ^ (1 + ε) := by
    simpa only [show 1 + (2 * ε) / 2 = 1 + ε by ring] using hT₁ N h τ hij
  have b2 : ∫ w, (∑ k ∈ off, T₂ k w) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε) := by
    simpa only [show 1 + (2 * ε) / 2 = 1 + ε by ring] using hT₂ N h τ hij
  have b3 : ∫ w, (∑ k ∈ off, T₃ k w) ^ 2 ∂skStdMeasure N ≤ C₃ / (N : ℝ) ^ (1 + ε) :=
    hb3.trans (div_le_div_of_nonneg_left hC₃.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 + ε ≤ 3 / 2)))
  have b4 : ∫ w, (∑ k ∈ off, T₄ k w) ^ 2 ∂skStdMeasure N ≤ C₄ / (N : ℝ) ^ (1 + ε) :=
    hb4.trans (div_le_div_of_nonneg_left hC₄.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 + ε ≤ 3 / 2)))
  have hsum_le :
      (∫ w, (g w i j * Z j w) ^ 2 ∂skStdMeasure N) +
        (∫ w, (∑ k ∈ off, T₁ k w) ^ 2 ∂skStdMeasure N) +
        (∫ w, (∑ k ∈ off, T₂ k w) ^ 2 ∂skStdMeasure N) +
        (∫ w, (∑ k ∈ off, T₃ k w) ^ 2 ∂skStdMeasure N) +
        (∫ w, (∑ k ∈ off, T₄ k w) ^ 2 ∂skStdMeasure N) ≤
      (Cj + C₁ + C₂ + C₃ + C₄) / (N : ℝ) ^ (1 + ε) := by
    calc _ ≤ Cj / (N : ℝ) ^ (1 + ε) + C₁ / (N : ℝ) ^ (1 + ε) + C₂ / (N : ℝ) ^ (1 + ε) +
            C₃ / (N : ℝ) ^ (1 + ε) + C₄ / (N : ℝ) ^ (1 + ε) :=
          add_le_add (add_le_add (add_le_add (add_le_add b0 b1) b2) b3) b4
      _ = (Cj + C₁ + C₂ + C₃ + C₄) / (N : ℝ) ^ (1 + ε) := by ring
  calc ∫ w, (∑ k ∈ Finset.univ.erase i, g w i k * Z k w) ^ 2 ∂skStdMeasure N
      ≤ 5 * ((∫ w, (g w i j * Z j w) ^ 2 ∂skStdMeasure N) +
          (∫ w, (∑ k ∈ off, T₁ k w) ^ 2 ∂skStdMeasure N) +
          (∫ w, (∑ k ∈ off, T₂ k w) ^ 2 ∂skStdMeasure N) +
          (∫ w, (∑ k ∈ off, T₃ k w) ^ 2 ∂skStdMeasure N) +
          (∫ w, (∑ k ∈ off, T₄ k w) ^ 2 ∂skStdMeasure N)) := him
    _ ≤ 5 * ((Cj + C₁ + C₂ + C₃ + C₄) / (N : ℝ) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = (5 * (Cj + C₁ + C₂ + C₃ + C₄)) / (N : ℝ) ^ (1 + ε) := by ring

end TwoPointTAPRemainderBound

end Papers.arxiv_2102_10178
